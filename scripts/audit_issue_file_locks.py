#!/usr/bin/env python3
"""Audit Issue file locks: exit 0 clear, 1 conflicts, 2 invalid input.

Accept GitHub Issue JSON (body), JSON ALLOWED_FILES/allowed_files arrays, or
Markdown ALLOWED_FILES headings with bullet/code-block paths. Paths are lexical,
repository-relative and case-sensitive; directories end in / or /**. Unsupported
globs and ambiguous/missing scopes fail closed. Comments are not scope overrides:
export the authoritative scope explicitly when an Issue was narrowed in comments.
"""
import argparse
import contextlib
import io
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory


def normalize(value):
    if not isinstance(value, str) or not value.strip():
        raise ValueError("locks must be nonempty strings")
    value = value.strip()
    if value.endswith('/**'):
        value = value[:-2]
    if value.startswith('/') or re.search(r'[\\:*?\[\]{}\x00-\x1f\x7f]', value):
        raise ValueError(f"unsupported or absolute lock path: {value!r}")
    parts = [part for part in value.split('/') if part not in ('', '.')]
    if not parts or '..' in parts:
        raise ValueError(f"empty or traversing lock path: {value!r}")
    return '/'.join(parts) + ('/' if value.endswith('/') else '')


def markdown(source):
    active, fence, found, values, depth = False, False, 0, [], 0
    for line in source.splitlines():
        stripped = line.strip()
        if stripped.startswith(('```', '~~~')):
            if active:
                fence = not fence
            continue
        marker = re.search(r'\bALLOWED_FILES\b', stripped, re.I)
        heading = re.match(r'^#{1,6}\s', stripped)
        if marker and not fence and (heading or stripped.lstrip('*').startswith('ALLOWED_FILES')):
            found += 1
            active = True
            depth = len(stripped) - len(stripped.lstrip('#')) if heading else 0
            tail = stripped[marker.end():].strip(' *:：')
            if tail and not tail.startswith(('(', '（')) and not re.fullmatch(r'[`）)]*', tail):
                if re.sub(r'`[^`]+`', '', tail).strip(' ,，、'):
                    raise ValueError('ambiguous inline ALLOWED_FILES scope')
                values.extend(re.findall(r'`([^`]+)`', tail))
            continue
        if not active:
            continue
        if heading and not fence:
            if len(stripped) - len(stripped.lstrip('#')) > depth:
                raise ValueError('nested headings inside ALLOWED_FILES are ambiguous')
            active = False
            continue
        if not stripped:
            continue
        item = re.sub(r'^(?:[-*+]\s+|\d+[.)]\s+)', '', stripped)
        if re.match(r'^(?:\*\*)?(?:严禁|禁止|绝对红线|FORBIDDEN|MUST NOT)', item, re.I):
            continue
        if fence:
            values.append(item)
        elif item != stripped:
            declaration = re.split(r'[（(]', item, maxsplit=1)[0]
            quoted = re.findall(r'`([^`]+)`', declaration)
            if quoted:
                if re.sub(r'`[^`]+`', '', declaration).strip(' ,，、'):
                    raise ValueError(f'unconsumed lock declaration: {line}')
                values.extend(quoted)
            elif re.fullmatch(r'[^\s（）()]+(?:\s*[（(].*[）)])?', item):
                values.append(re.split(r'\s*[（(]', item, maxsplit=1)[0])
            else:
                raise ValueError(f"cannot parse lock bullet: {line}")
        else:
            raise ValueError(f"ambiguous text in ALLOWED_FILES section: {line}")
    if found != 1 or fence:
        raise ValueError("expected one unambiguous, closed ALLOWED_FILES section")
    return values


def load(path):
    source = path.resolve().read_text(encoding='utf-8-sig')
    data = json.loads(source) if path.suffix.lower() == '.json' or source.lstrip().startswith(('{', '[')) else source
    if isinstance(data, dict):
        keys = [key for key in ('ALLOWED_FILES', 'allowed_files') if key in data]
        if len(keys) > 1:
            raise ValueError("multiple structured lock scopes")
        values = data[keys[0]] if keys else markdown(data['body'])
    elif isinstance(data, str):
        values = markdown(data)
    else:
        raise ValueError("expected an Issue JSON object or Markdown")
    if not isinstance(values, list) or not values:
        raise ValueError("ALLOWED_FILES must be a nonempty list")
    return dict(source=str(path.resolve()), allowed_files=sorted({normalize(value) for value in values}))


def overlap(left, right):
    return (left.rstrip('/') == right.rstrip('/') or
            (left.endswith('/') and right.startswith(left)) or
            (right.endswith('/') and left.startswith(right)))


def audit(issues):
    matrix = [[False] * len(issues) for _ in issues]
    conflicts = []
    for left in range(len(issues)):
        for right in range(left + 1, len(issues)):
            matches = [[first, second] for first in issues[left]['allowed_files']
                       for second in issues[right]['allowed_files'] if overlap(first, second)]
            if matches:
                matrix[left][right] = matrix[right][left] = True
                conflicts.append(dict(left=left, right=right, paths=matches))
    return dict(issues=issues, matrix=matrix, conflicts=conflicts, ok=not conflicts)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('files', nargs='*', type=Path, help='Issue JSON or Markdown files')
    parser.add_argument('--json', action='store_true', help='machine-readable report with zero-based issue indexes')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args(argv)
    if args.self_test:
        self_test()
        return 0
    if not args.files:
        parser.error('at least one Issue file is required')
    try:
        report = audit([load(path) for path in args.files])
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RecursionError) as error:
        parser.error(str(error))
    if args.json:
        print(json.dumps(report, ensure_ascii=True, indent=2))
    else:
        for index, issue in enumerate(report['issues']):
            print(f"[{index}] {json.dumps(issue['source'])}: {json.dumps(issue['allowed_files'])}")
        print('Conflict matrix (X = overlap, . = clear; diagonal = -)')
        print('     ' + ' '.join(str(index) for index in range(len(report['issues']))))
        for index, row in enumerate(report['matrix']):
            print(f'{index:>4} ' + ' '.join('-' if index == column else 'X' if cell else '.' for column, cell in enumerate(row)))
        for conflict in report['conflicts']:
            print(f"[{conflict['left']}] x [{conflict['right']}]: {json.dumps(conflict['paths'])}")
        print('CONFLICT' if report['conflicts'] else 'CLEAR')
    return int(not report['ok'])


def self_test():
    with TemporaryDirectory() as directory:
        root = Path(directory)
        def save(name, value):
            path = root / name
            path.write_text(value if isinstance(value, str) else json.dumps(value), encoding='utf-8')
            return path
        def run(*args):
            output = io.StringIO()
            with contextlib.redirect_stdout(output), contextlib.redirect_stderr(io.StringIO()):
                try:
                    code = main([str(arg) for arg in args])
                except SystemExit as error:
                    code = error.code
            return code, output.getvalue()
        first = save('a.json', {'number': 1, 'body': '## ALLOWED_FILES\n- `src/kernel/**`\n- `Cargo.toml`\n## Tests\n- `ignored.rs`'})
        second = save('b.md', '# ALLOWED_FILES\n- ./src//kernel/./nat_fast.rs (existing)\n- **严禁修改**：`Cargo.toml`\n')
        third = save('c.json', {'allowed_files': ['src/kernel_extra/a.rs', 'tests/a.rs']})
        code, output = run(first, second, third, '--json')
        report = json.loads(output)
        assert code == 1 and len(report['conflicts']) == 1 and report['matrix'][0][1]
        assert report['issues'][0]['allowed_files'] == ['Cargo.toml', 'src/kernel/']
        assert run(first, third)[0] == 0 and 'X' in run(first, second)[1]
        assert overlap('src/', 'src/nested/') and overlap('a', 'a/') and not overlap('src/', 'src2/a')
        fenced = save('f.md', '## ALLOWED_FILES\n```text\nsrc/a.rs\ntests/\n```\n')
        assert load(fenced)['allowed_files'] == ['src/a.rs', 'tests/']
        annotated = save('note.md', '## ALLOWED_FILES\n- `src/lib.rs`（仅新增 `pub mod daemon;`）\n')
        assert load(annotated)['allowed_files'] == ['src/lib.rs']
        for ambiguous in ('## ALLOWED_FILES\n- `src/a.rs`, src/b.rs', '## ALLOWED_FILES: src/b.rs\n- `src/a.rs`', '## ALLOWED_FILES\n- `src/a.rs`\n### Tests\n- `src/b.rs`'):
            assert run(save('ambiguous.md', ambiguous))[0] == 2
        assert run(first, first)[0] == 1
        for invalid in ('../x', '/root/a', 'a/../../b', 'a/*.rs', '.', 'a\\b', 'a\ntext', ''):
            assert run(save('bad.json', {'ALLOWED_FILES': [invalid]}))[0] == 2
        for invalid in ({}, [], {'body': None}, {'ALLOWED_FILES': []}, {'ALLOWED_FILES': 'a'}, {'ALLOWED_FILES': ['a'], 'allowed_files': ['b']}):
            assert run(save('bad.json', invalid))[0] == 2
        for invalid in ('no scope', '## ALLOWED_FILES\n', '## ALLOWED_FILES\n- `a`\n## ALLOWED_FILES\n- `b`', '## ALLOWED_FILES\n```\na', '## ALLOWED_FILES\nunclear prose'):
            assert run(save('bad.md', invalid))[0] == 2
        assert run(root / 'missing.json')[0] == 2 and run()[0] == 2
        assert run(save('broken.json', '{'))[0] == 2
    print('self-test passed: JSON/Markdown scopes, normalization, prefix matrix, malformed inputs, exit 0/1/2')


if __name__ == '__main__':
    sys.exit(main())
