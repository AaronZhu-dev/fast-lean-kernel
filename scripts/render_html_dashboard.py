#!/usr/bin/env python3
"""Render an offline, dependency-free performance and soundness dashboard.

Python 3.10+. Repeated --profile/--perf arguments retain their supplied order;
latest means the last supplied profile or last history record. Exit 2 reports
invalid arguments, unreadable inputs, invalid data, or an unwritable output.
"""

import argparse
import contextlib
import html
from html.parser import HTMLParser
import io
import json
import math
from pathlib import Path
import sys
from tempfile import TemporaryDirectory


TITLE = "fast-lean-kernel Performance & Soundness Flywheel"
COLORS = ("#38bdf8", "#a78bfa", "#fb923c", "#34d399", "#f472b6")
STYLE = """
:root{color-scheme:dark;--bg:#0b1220;--panel:#141f32;--fg:#e7eef9;--muted:#a9b7ce;--line:#334155}
:root[data-theme=light]{color-scheme:light;--bg:#eef3f9;--panel:#fff;--fg:#17253a;--muted:#475569;--line:#cbd5e1}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--fg);font:15px/1.5 system-ui,sans-serif}
main{max-width:1450px;margin:auto;padding:28px}header{display:flex;align-items:center;justify-content:space-between;gap:20px}
h1{font-size:clamp(1.4rem,3vw,2.1rem);margin-bottom:4px}h2{font-size:1.2rem}h3{font-size:1rem}
p,.muted{color:var(--muted)}section,.card{background:var(--panel);border:1px solid var(--line);border-radius:14px;padding:20px;margin:16px 0}
.kpis,.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(240px,1fr));gap:16px}.kpis .card{margin:12px 0}
.value{font-size:1.65rem;font-weight:750;display:block}.good{color:#22c55e}.bad{color:#f87171}.unknown{color:#eab308}
button,input,select{font:inherit;background:var(--bg);color:var(--fg);border:1px solid var(--line);border-radius:7px;padding:8px}
button{cursor:pointer}button:focus-visible,input:focus-visible,select:focus-visible{outline:3px solid #38bdf8}
.controls{display:flex;gap:12px;flex-wrap:wrap;align-items:center}.scroll{overflow:auto}table{border-collapse:collapse;width:100%;font-size:13px}
th,td{border-bottom:1px solid var(--line);padding:9px;text-align:left;overflow-wrap:anywhere}th{white-space:nowrap}td.number{text-align:right;font-variant-numeric:tabular-nums}
svg{display:block;width:100%;height:auto;min-width:620px}svg text{fill:var(--fg);font:12px system-ui,sans-serif}.axis{stroke:var(--line)}
.legend{display:flex;gap:18px;flex-wrap:wrap}.swatch{display:inline-block;width:12px;height:12px;margin-right:6px}details{margin:16px 0}
[hidden]{display:none!important}footer{padding:20px;color:var(--muted)}@media(max-width:650px){main{padding:12px}header{align-items:flex-start}.card,section{padding:14px}}
"""
SCRIPT = """
'use strict';
const cases = JSON.parse(document.getElementById('case-data').textContent);
const body = document.getElementById('case-body');
const search = document.getElementById('search');
const status = document.getElementById('status');
const wave = document.getElementById('wave');
let sortKey = 'seconds', direction = -1;
function renderCases() {
  const query = search.value.toLowerCase();
  const rows = cases.filter(row => row.path.toLowerCase().includes(query)
    && (!status.value || row.status === status.value) && (!wave.value || row.wave === wave.value));
  rows.sort((left, right) => direction * (typeof left[sortKey] === 'number'
    ? left[sortKey] - right[sortKey] : String(left[sortKey]).localeCompare(String(right[sortKey]))));
  body.replaceChildren();
  for (const row of rows) {
    const tr = document.createElement('tr');
    for (const key of ['wave', 'path', 'status', 'seconds', 'bytes']) {
      const td = document.createElement('td');
      td.textContent = key === 'seconds' ? row[key].toPrecision(6) : (row[key] ?? '—');
      if (key === 'seconds' || key === 'bytes') td.className = 'number';
      if (key === 'status') td.className = row.status === 'PASS' ? 'good' : 'bad';
      tr.appendChild(td);
    }
    body.appendChild(tr);
  }
  document.getElementById('case-count').textContent = `${rows.length} / ${cases.length} measurements`;
}
for (const control of [search, status, wave]) control.addEventListener('input', renderCases);
for (const button of document.querySelectorAll('[data-sort]')) button.addEventListener('click', () => {
  direction = sortKey === button.dataset.sort ? -direction : 1;
  sortKey = button.dataset.sort;
  for (const header of document.querySelectorAll('[aria-sort]')) header.setAttribute('aria-sort', 'none');
  button.parentElement.setAttribute('aria-sort', direction === 1 ? 'ascending' : 'descending');
  renderCases();
});
document.getElementById('theme').addEventListener('click', event => {
  const light = document.documentElement.dataset.theme !== 'light';
  document.documentElement.dataset.theme = light ? 'light' : 'dark';
  event.currentTarget.setAttribute('aria-pressed', String(light));
});
renderCases();
"""


def escape(value):
    return html.escape(str(value), quote=True)


def safe_json(value):
    return (json.dumps(value, ensure_ascii=True, allow_nan=False).replace('</', '<\\/')
            .replace('<', '\\u003c').replace('>', '\\u003e').replace('&', '\\u0026'))


def number(value, where):
    if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
        raise ValueError(f"{where}: expected a finite non-negative number")
    return value


def text(value, where):
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{where}: expected a non-empty string")
    return value


def object_value(value, where):
    if not isinstance(value, dict):
        raise ValueError(f"{where}: expected an object")
    return value


def records(data, key, where):
    value = object_value(data, where).get(key)
    if not isinstance(value, list) or any(not isinstance(row, dict) for row in value):
        raise ValueError(f"{where}: expected an object list '{key}'")
    return value


def read_json(filename):
    def invalid_constant(value):
        raise ValueError(f"{filename}: invalid JSON constant {value}")
    return json.loads(Path(filename).resolve().read_text(encoding="utf-8"), parse_constant=invalid_constant)


def load_history(filename):
    history = []
    for index, line in enumerate(Path(filename).resolve().read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        row = object_value(json.loads(line), f"history line {index}")
        arena = object_value(row.get("arena_238", {}), f"history line {index} arena_238")
        for key in ("bad_unsound", "p50_ms", "p90_ms"):
            if key in arena:
                number(arena[key], f"history line {index} {key}")
        history.append(row)
    return history


def labeled_inputs(arguments, kind):
    result = []
    for argument in arguments:
        label, separator, filename = argument.partition("=")
        if not separator or not label.strip() or not filename:
            raise ValueError(f"--{kind}: expected LABEL=FILE")
        if any(label == previous for previous, _ in result):
            raise ValueError(f"--{kind}: duplicate label {label}")
        data = object_value(read_json(filename), f"--{kind} {label}")
        rows = records(data, "cases" if kind == "profile" else "top", label)
        seen = set()
        for row in rows:
            key = "path" if kind == "profile" else "symbol"
            name = text(row.get(key), f"{label} {key}")
            if kind == "profile" and name in seen:
                raise ValueError(f"{label}: duplicate case {name}")
            seen.add(name)
            number(row.get("seconds" if kind == "profile" else "self_pct"), label)
            if kind == "profile":
                text(row.get("status"), f"{label} status")
                if "bytes" in row:
                    number(row["bytes"], f"{label} bytes")
        latency = object_value(data.get("latency_s", {}), f"{label} latency_s")
        for value in latency.values():
            number(value, f"{label} latency_s")
        result.append((label, data))
    return result


def format_number(value, suffix=""):
    return "N/A" if value is None else f"{value:,.3g}{suffix}"


def section(title, content):
    return f"<section><h2>{escape(title)}</h2>{content}</section>"


def card(title, value, detail="", state=""):
    return (f'<div class="card"><span>{escape(title)}</span><strong class="value {state}">{escape(value)}</strong>'
            f'<span class="muted">{escape(detail)}</span></div>')


def table(headers, rows):
    return ('<div class="scroll"><table><thead><tr>' + ''.join(f'<th>{escape(key)}</th>' for key in headers)
            + '</tr></thead><tbody>' + ''.join('<tr>' + ''.join(f'<td>{escape(value)}</td>' for value in row)
            + '</tr>' for row in rows) + '</tbody></table></div>')


def bars(title, rows, unit="", maximum=None):
    if not rows:
        return '<p>No comparable measurements available.</p>'
    maximum = maximum or max(value for _, value in rows) or 1
    height = 34 * len(rows) + 35
    pieces = [f'<div class="scroll"><svg viewBox="0 0 960 {height}" role="img" aria-label="{escape(title)}">',
              f'<title>{escape(title)}</title>']
    for index, (label, value) in enumerate(rows):
        position = 25 + index * 34
        short = label if len(label) <= 48 else label[:45] + "…"
        pieces.append(f'<text x="0" y="{position}"><title>{escape(label)}</title>{escape(short)}</text>')
        pieces.append(f'<rect x="390" y="{position - 15}" width="{value / maximum * 445:.3f}" height="20" '
                      f'rx="4" fill="{COLORS[index % len(COLORS)]}"><title>{escape(label)}: '
                      f'{escape(format_number(value, unit))}</title></rect>')
        pieces.append(f'<text x="850" y="{position}">{escape(format_number(value, unit))}</text>')
    return ''.join(pieces) + '</svg></div>'


def cdf(profiles):
    series = [(label, sorted(row["seconds"] for row in data["cases"])) for label, data in profiles if data["cases"]]
    if not series:
        return '<p>No case latencies available.</p>'
    maximum = max(values[-1] for _, values in series) or 1
    scale = math.log1p(maximum * 1000)
    pieces = ['<div class="scroll"><svg viewBox="0 0 960 340" role="img" aria-label="Latency CDF">',
              '<title>Empirical latency CDF, log1p milliseconds axis; all case statuses included</title>']
    for tick in range(5):
        position = 280 - tick * 60
        pieces.append(f'<path class="axis" d="M60 {position}H920"/><text x="5" y="{position}">{tick * 25}%</text>')
        elapsed = math.expm1(scale * tick / 4)
        pieces.append(f'<text x="{60 + tick * 210}" y="305">{elapsed:.3g}</text>')
    pieces.append('<text x="350" y="332">Latency (ms, log1p scale)</text>')
    legend = []
    for index, (label, values) in enumerate(series):
        points = ['60,280']
        for position, value in enumerate(values):
            horizontal = 60 + math.log1p(value * 1000) / scale * 840
            points.extend((f'{horizontal:.3f},{280 - position / len(values) * 240:.3f}',
                           f'{horizontal:.3f},{280 - (position + 1) / len(values) * 240:.3f}'))
        points.append('900,40')
        color = COLORS[index % len(COLORS)]
        pieces.append(f'<polyline fill="none" stroke="{color}" stroke-width="2" points="{" ".join(points)}">'
                      f'<title>{escape(label)} ({len(values)} cases)</title></polyline>')
        legend.append(f'<span><i class="swatch" style="background:{color}"></i>{escape(label)} ({len(values)})</span>')
    return ''.join(pieces) + '</svg></div><div class="legend">' + ''.join(legend) + '</div>'


def profile_latency(data, percentile):
    if percentile in data.get("latency_s", {}):
        return data["latency_s"][percentile] * 1000
    values = sorted(row["seconds"] for row in data["cases"])
    if not values:
        return None
    return values[max(0, math.ceil(len(values) * int(percentile[1:]) / 100) - 1)] * 1000


def olean_comparison(ours, leck):
    if ours is None:
        return [], None, "<p>Supply --olean-ours and --olean-leck to compare modules.</p>"
    indexed = []
    for name, data in (("ours", ours), ("leck", leck)):
        modules = {}
        for row in records(data, "runs", name):
            module = text(row.get("module"), f"{name} module")
            if module in modules:
                raise ValueError(f"{name}: duplicate module {module}; supply one thread configuration")
            for key in ("wall_s", "peak_rss_mib"):
                number(row.get(key), f"{name} {module} {key}")
            if type(row.get("ok")) is not bool:
                raise ValueError(f"{name} {module}: expected boolean ok")
            modules[module] = row
        indexed.append(modules)
    ours_by_module, leck_by_module = indexed
    common = sorted(ours_by_module.keys() & leck_by_module.keys())
    rows, speeds, memory, valid = [], [], [], []
    for module in common:
        our_run, reference = ours_by_module[module], leck_by_module[module]
        passed = our_run["ok"] and reference["ok"]
        speed = reference["wall_s"] / our_run["wall_s"] if passed and our_run["wall_s"] else None
        ratio = our_run["peak_rss_mib"] / reference["peak_rss_mib"] if passed and reference["peak_rss_mib"] else None
        rows.append((module, "PASS" if passed else "FAIL", format_number(speed, "×"), format_number(ratio, "×")))
        if speed is not None:
            speeds.append((module, speed))
            valid.append((our_run["wall_s"], reference["wall_s"]))
        if ratio is not None:
            memory.append((module, ratio))
    total = sum(ref for _, ref in valid) / sum(own for own, _ in valid) if valid else None
    content = '<p>Speedup = leanchecker --fresh wall / ours wall (higher is better). Memory ratio = ours peak RSS / reference peak RSS (lower is better). Failed runs excluded.</p>'
    content += bars(".olean.private speedup", speeds, "×") + bars(".olean memory ratio", memory, "×")
    content += table(("Module", "Status", "Speedup", "Memory ratio"), rows)
    content += f'<p>{len(common)} matched modules; {len(ours_by_module.keys() - leck_by_module.keys())} ours-only; {len(leck_by_module.keys() - ours_by_module.keys())} reference-only.</p>'
    return rows, total, content


def leaderboard(reference, profiles):
    if reference is None:
        return '<p>Supply --leaderboard-ref to compare Arena checkers.</p>'
    if not profiles:
        raise ValueError("--leaderboard-ref requires at least one --profile")
    checkers = object_value(reference, "leaderboard").get("checkers")
    if not isinstance(checkers, list) or not checkers or any(not isinstance(name, str) or not name for name in checkers):
        raise ValueError("leaderboard: expected non-empty checker names")
    if len(checkers) != len(set(checkers)):
        raise ValueError("leaderboard: duplicate checker names")
    cases = object_value(reference.get("cases"), "leaderboard cases")
    for path, readings in cases.items():
        object_value(readings, f"leaderboard {path}")
        if set(readings) - set(checkers):
            raise ValueError(f"leaderboard {path}: unlisted checker")
        for value in readings.values():
            if value is not None:
                number(value, f"leaderboard {path}")
    label, latest = profiles[-1]
    chart, rows = [], []
    for checker in checkers:
        comparable = [(row["seconds"], cases[row["path"]][checker]) for row in latest["cases"]
                      if row["status"] == "PASS" and row["path"] in cases
                      and cases[row["path"]].get(checker) is not None]
        wins = sum(ours < theirs for ours, theirs in comparable)
        rate = wins / len(comparable) * 100 if comparable else None
        rows.append((checker, wins, len(comparable), format_number(rate, "%")))
        if rate is not None:
            chart.append((checker, rate))
    return (f'<p>Latest supplied profile: {escape(label)}. Strictly faster PASS cases / matched PASS cases with reference timings; ties are not wins. Missing timings and non-PASS cases excluded. Reference timings may come from different hardware.</p>'
            + bars("Arena win rate", chart, "%", 100)
            + table(("Reference checker", "Wins", "Compared", "Win rate"), rows))


def microbench_cards(data):
    if data is None:
        return None, '<p>Supply --microbench to display throughput measurements.</p>'
    benchmarks = object_value(object_value(data, "microbench").get("benchmarks"), "microbench benchmarks")
    cards = []
    kproof = None

    def visit(value, path):
        nonlocal kproof
        if isinstance(value, dict):
            for key, child in value.items():
                if key.endswith("per_s") or key in ("speedup_vs_full", "p50_ms"):
                    number(child, " / ".join(path + [key]))
                    unit = " ms" if key == "p50_ms" else "×" if key == "speedup_vs_full" else ""
                    cards.append(card(" / ".join(path), format_number(child, unit), key))
                    if path == ["kproof_parse_and_intern", "real_file"] and key == "mb_per_s":
                        kproof = child
                    elif path == ["kproof_parse_and_intern", "synthetic"] and key == "mb_per_s" and kproof is None:
                        kproof = child
                elif isinstance(child, (dict, list)):
                    visit(child, path + [key])
        elif isinstance(value, list):
            for index, child in enumerate(value):
                label = str(child.get("name", f'{child["threads"]} threads' if "threads" in child else index)) if isinstance(child, dict) else str(index)
                visit(child, path + [label])
    visit(benchmarks, [])
    return kproof, '<p>Reported benchmark units retained; .kproof uses real_file when available, otherwise synthetic.</p><div class="grid">' + ''.join(cards) + '</div>'


def render(args):
    history = load_history(args.history)
    profiles = labeled_inputs(args.profile, "profile")
    perf = labeled_inputs(args.perf, "perf")
    ours = read_json(args.olean_ours) if args.olean_ours else None
    leck = read_json(args.olean_leck) if args.olean_leck else None
    _, speedup, olean_html = olean_comparison(ours, leck)
    throughput, micro_html = microbench_cards(read_json(args.microbench) if args.microbench else None)
    arena_html = leaderboard(read_json(args.leaderboard_ref) if args.leaderboard_ref else None, profiles)
    latest_history = history[-1].get("arena_238", {}) if history else {}
    latest_label = profiles[-1][0] if profiles else str(history[-1].get("label", "Latest history")) if history else "No data"
    unsound = latest_history.get("bad_unsound")
    if profiles:
        cases = profiles[-1][1]["cases"]
        unsound = sum(row["status"].startswith("UNSOUND") for row in cases) if cases else None
        latency = [profile_latency(profiles[-1][1], key) for key in ("p50", "p90")]
    else:
        latency = [latest_history.get(key) for key in ("p50_ms", "p90_ms")]
    parts = ['<!doctype html><html lang="en"><head><meta charset="utf-8">',
             '<meta name="viewport" content="width=device-width, initial-scale=1">',
             f'<title>{escape(args.title)}</title><style>{STYLE}</style></head><body><main>',
             f'<header><div><h1>{escape(args.title)}</h1><p>Offline performance observatory · supplied input order defines evolution</p></div>',
             '<button id="theme" type="button" aria-pressed="false">Toggle light / dark</button></header><div class="kpis">',
             card("Soundness", "Unknown" if unsound is None else f"{unsound:g} unsound", latest_label,
                  "unknown" if unsound is None else "bad" if unsound else "good"),
             card("Arena P50 / P90", ' / '.join(format_number(value, " ms") for value in latency), latest_label),
             card(".olean speedup", format_number(speedup, "×"), "Matched successful modules, ratio of total wall times"),
             card(".kproof throughput", format_number(throughput, " MB/s"), "Reported mb_per_s; real file preferred"), '</div>']
    history_rows = [(row.get("label", "—"), row.get("timestamp", "—"), row.get("commit", "—"),
                     row.get("arena_238", {}).get("bad_unsound", "Unknown")) for row in history]
    evolution = [(str(row.get("label", index)) + " " + key.upper(), row["arena_238"][key + "_ms"])
                 for index, row in enumerate(history) for key in ("p50", "p90") if key + "_ms" in row.get("arena_238", {})]
    parts.append(section("History & soundness", table(("Wave", "Timestamp", "Commit", "Unsound"), history_rows)
                         + bars("Historical P50 / P90", evolution, " ms")))
    wave_rows = [(label + " " + key.upper(), profile_latency(data, key)) for label, data in profiles for key in ("p50", "p90")]
    parts.append(section("Profile wave comparison", bars("Profile P50 / P90", [(label, value) for label, value in wave_rows if value is not None], " ms")
                         + '<h3>Latency CDF</h3>' + cdf(profiles)))
    if profiles:
        slow = sorted(profiles[-1][1]["cases"], key=lambda row: row["seconds"], reverse=True)[:15]
        parts.append(section("Top-15 slow cases · " + latest_label, bars("Slow cases", [(row["path"], row["seconds"]) for row in slow], " s")))
    hotspots = []
    distributions = []
    for label, data in perf:
        distribution = {}
        for row in data["top"]:
            distribution[row["symbol"]] = distribution.get(row["symbol"], 0) + row["self_pct"]
        distributions.append((label, distribution))
        hotspots.append(f'<h3>{escape(label)}</h3>' + bars("Flamegraph self sample share", sorted(distribution.items(), key=lambda item: item[1], reverse=True)[:15], "%"))
    symbols = sorted({symbol for _, distribution in distributions for symbol in distribution},
                     key=lambda symbol: (-max(distribution.get(symbol, 0) for _, distribution in distributions), symbol))
    matrix = [(symbol, *(format_number(distribution.get(symbol), "%") for _, distribution in distributions)) for symbol in symbols]
    parts.append(section("Flamegraph hotspots & cross-case matrix", ''.join(hotspots)
                         + '<p>Self sample percentages; N/A means absent from the supplied top-symbol summary, not zero.</p>'
                         + table(("Symbol", *(label for label, _ in distributions)), matrix)))
    parts.extend((section("Microbench · .kproof / Delta DAG / SessionCache / nat_fast / NDJSON", micro_html),
                  section(".olean.private vs leanchecker --fresh", olean_html), section("Global Arena comparison", arena_html)))
    all_cases = [dict(wave=label, path=row["path"], status=row["status"], seconds=row["seconds"], bytes=row.get("bytes"))
                 for label, data in profiles for row in data["cases"]]
    options = lambda values: ''.join(f'<option value="{escape(value)}">{escape(value)}</option>' for value in values)
    controls = ('<div class="controls"><label>Search <input id="search" type="search" placeholder="Case path"></label>'
                '<label>Status <select id="status"><option value="">All statuses</option>'
                + options(sorted({row["status"] for row in all_cases})) + '</select></label>'
                '<label>Wave <select id="wave"><option value="">All waves</option>'
                + options(label for label, _ in profiles) + '</select></label><span id="case-count" aria-live="polite"></span></div>')
    headers = ''.join(f'<th aria-sort="none"><button type="button" data-sort="{key}">{label}</button></th>'
                      for key, label in (("wave", "Wave"), ("path", "Case"), ("status", "Status"), ("seconds", "Seconds"), ("bytes", "Bytes")))
    static_rows = ''.join('<tr>' + ''.join(f'<td>{escape(row[key] if row[key] is not None else "—")}</td>'
                                         for key in ("wave", "path", "status", "seconds", "bytes")) + '</tr>' for row in all_cases)
    parts.append(section("Case details", controls + '<div class="scroll"><table><thead><tr>' + headers
                         + '</tr></thead><tbody id="case-body">' + static_rows + '</tbody></table></div>'))
    parts.append('<footer>All charts, styles and scripts are embedded. No network access is required. Zero unsound reports do not imply all cases passed; inspect statuses and coverage.</footer>')
    parts.append(f'<script id="case-data" type="application/json">{safe_json(all_cases)}</script><script>{SCRIPT}</script></main></body></html>')
    return ''.join(parts)


class DashboardParser(HTMLParser):
    """Self-test structural and resource checks without third-party HTML tools."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.stack = []
        self.scripts = []
        self.current_script = None
        self.ids = set()
        self.doctype = False

    def handle_decl(self, decl):
        self.doctype = decl.lower() == "doctype html"

    def handle_starttag(self, tag, attrs):
        attributes = dict(attrs)
        assert not any(key.startswith("on") for key in attributes), attributes
        assert not any(key in attributes for key in ("src", "href")), attributes
        if "id" in attributes:
            assert attributes["id"] not in self.ids
            self.ids.add(attributes["id"])
        if tag == "script":
            self.current_script = len(self.scripts)
            self.scripts.append("")
        if tag not in ("meta", "input", "br", "hr"):
            self.stack.append(tag)

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)
        if tag not in ("meta", "input", "br", "hr"):
            self.handle_endtag(tag)

    def handle_endtag(self, tag):
        assert self.stack and self.stack.pop() == tag, tag
        if tag == "script":
            self.current_script = None

    def handle_data(self, data):
        if self.current_script is not None:
            self.scripts[self.current_script] += data


def self_test():
    malicious = '</script><img src=x onerror="alert(1)"> & <script>alert(2)</script>'
    with TemporaryDirectory(prefix="flk-dashboard-test-") as directory:
        root = Path(directory).resolve()

        def write(name, data):
            path = (root / name).resolve()
            path.write_text(json.dumps(data), encoding="utf-8")
            return str(path)

        history = write("history.jsonl", {"label": malicious, "arena_238": {"bad_unsound": 0, "p50_ms": 1, "p90_ms": 3}})
        cases = [{"path": malicious, "status": "PASS", "seconds": 1, "bytes": 42},
                 {"path": "bad/test", "status": "UNSOUND_FALSE_ACCEPT", "seconds": 2}]
        profile = write("profile.json", {"cases": cases})
        perf = write("perf.json", {"top": [{"symbol": malicious, "self_pct": 50}]})
        ours = write("ours.json", {"runs": [{"module": malicious, "wall_s": 2, "peak_rss_mib": 10, "ok": True}]})
        leck = write("leck.json", {"runs": [{"module": malicious, "wall_s": 6, "peak_rss_mib": 20, "ok": True}]})
        micro = write("micro.json", {"benchmarks": {"kproof_parse_and_intern": {"real_file": {"mb_per_s": 80}}}})
        ref = write("ref.json", {"checkers": [malicious], "cases": {malicious: {malicious: 2}, "bad/test": {malicious: 5}}})
        out = (root / "dashboard.html").resolve()
        base = ["--history", history, "--out", str(out)]
        args = base + ["--profile", "Base=" + profile, "--profile", malicious.replace("=", ":") + "=" + profile,
                       "--perf", malicious.replace("=", ":") + "=" + perf, "--microbench", micro, "--olean-ours", ours,
                       "--olean-leck", leck, "--leaderboard-ref", ref, "--title", malicious]

        def run(arguments):
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                try:
                    return main(arguments)
                except SystemExit as error:
                    return error.code

        assert run(args) == 0
        document = out.read_text(encoding="utf-8")
        parser = DashboardParser()
        parser.feed(document)
        parser.close()
        assert parser.doctype and not parser.stack and len(parser.scripts) == 2
        assert len(json.loads(parser.scripts[0])) == 4
        assert json.loads(parser.scripts[0])[0]["path"] == malicious
        assert malicious not in document and escape(malicious) in document
        assert "1 unsound" in document and 'value bad' in document
        assert "3×" in document and "0.5×" in document and "80 MB/s" in document
        assert "100%" in document and '<td>1</td><td>1</td><td>100%</td>' in document
        assert all(url not in document for url in ("http://", "https://"))
        assert run(base) == 0 and '0 unsound' in out.read_text(encoding="utf-8")
        assert run(["--history", str(root / "missing")]) == 2
        for option in ("--profile", "--perf", "--microbench", "--leaderboard-ref"):
            argument = "Missing=" + str(root / "missing") if option in ("--profile", "--perf") else str(root / "missing")
            assert run(base + [option, argument]) == 2
        assert run(base + ["--olean-ours", ours]) == 2
        assert run(base + ["--profile", "invalid"]) == 2
        assert run(base + ["--profile", "Wave=" + profile, "--profile", "Wave=" + profile]) == 2
        for bad in ({"cases": {}}, {"cases": [{"path": "x", "status": "PASS", "seconds": -1}]},
                    {"cases": [{"path": "x", "status": "PASS", "seconds": True}]}, {"cases": [cases[0], cases[0]]}):
            invalid = write("invalid.json", bad)
            assert run(base + ["--profile", "Bad=" + invalid]) == 2
        invalid = (root / "invalid.json").resolve()
        for content in ('not json', '{"cases": NaN}'):
            invalid.write_text(content, encoding="utf-8")
            assert run(base + ["--profile", "Bad=" + str(invalid)]) == 2
        empty = write("empty.jsonl", {})
        assert run(["--history", empty, "--out", str(out)]) == 0
        assert "Unknown" in out.read_text(encoding="utf-8")
        zero = write("zero.json", {"cases": [{"path": "zero", "status": "PASS", "seconds": 0}]})
        assert run(base + ["--profile", "Zero=" + zero]) == 0
        assert run(base + ["--out", str(root)]) == 2
    print("self-test: PASS (offline HTML structure, escaping/JSON round-trip, metrics, empty/zero data, exit-2 errors)")
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", default="bench_data/history.jsonl", metavar="FILE")
    parser.add_argument("--profile", action="append", default=[], metavar="LABEL=FILE")
    parser.add_argument("--perf", action="append", default=[], metavar="LABEL=FILE")
    for name in ("microbench", "olean-ours", "olean-leck", "leaderboard-ref"):
        parser.add_argument("--" + name, metavar="FILE")
    parser.add_argument("-o", "--out", default="flk_dashboard.html", metavar="FILE")
    parser.add_argument("--title", default=TITLE)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    if bool(args.olean_ours) != bool(args.olean_leck):
        parser.error("--olean-ours and --olean-leck must be supplied together")
    try:
        document = render(args)
        output = Path(args.out).resolve()
        inputs = [args.history, args.microbench, args.olean_ours, args.olean_leck, args.leaderboard_ref]
        inputs.extend(argument.partition("=")[2] for argument in args.profile + args.perf)
        if output in {Path(filename).resolve() for filename in inputs if filename}:
            raise ValueError("output must not overwrite an input file")
        output.write_text(document, encoding="utf-8")
    except (OSError, ValueError, TypeError, OverflowError, RecursionError) as error:
        parser.error(str(error))
    print(f"Wrote {output} ({len(document.encode('utf-8')):,} bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
