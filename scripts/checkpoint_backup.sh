#!/usr/bin/env bash
# One-shot pause/handoff checkpoint script:
# 1. Pull latest code from spot VM (if reachable)
# 2. Record git status / branch snapshot into docs/HANDOFF_ROADMAP.md
# 3. Commit checkpoint locally & push to GitHub origin if configured
set -euo pipefail

REASON="${1:-manual checkpoint}"
REPO="/root/fast-lean-kernel"
SPOT_HOST="${SPOT_HOST:-ubuntu@111.231.90.41}"
SPOT_KEY="${SPOT_KEY:-/root/.ssh/lean_kernel_spot.pem}"
TS="$(date '+%Y-%m-%d %H:%M:%S %Z')"

cd "$REPO"

echo "[checkpoint] 1/3 Pulling latest work from spot VM if reachable..."
if ssh -i "$SPOT_KEY" -o ConnectTimeout=5 -o BatchMode=yes "$SPOT_HOST" "test -d ~/fast-lean-kernel" 2>/dev/null; then
  bash "$REPO/scripts/sync_to_spot.sh" pull
else
  echo "[checkpoint] Spot VM unreachable or not initialized; backing up local mirror."
fi

echo "[checkpoint] 2/3 Recording checkpoint metadata..."
cat >> "$REPO/docs/CHECKPOINT_LOG.md" << EOF

## Checkpoint @ $TS
- **Reason**: $REASON
- **Branch**: $(git rev-parse --abbrev-ref HEAD)
- **HEAD**: $(git rev-parse --short HEAD 2>/dev/null || echo 'initial')
- **Modified files**:
\`\`\`
$(git status --short)
\`\`\`
EOF

git add -A
if ! git diff --cached --quiet; then
  git commit -m "[Chore]: 自动留档备份 - $REASON ($TS)"
fi

echo "[checkpoint] 3/3 Pushing to origin if configured..."
if git remote get-url origin >/dev/null 2>&1; then
  git push --all origin && echo "[checkpoint] Pushed all branches to origin."
else
  echo "[checkpoint] No git remote 'origin' configured yet. Local backup committed safely at $REPO."
fi
