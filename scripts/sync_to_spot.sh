#!/usr/bin/env bash
# Sync code between local mirror (/root/fast-lean-kernel) and spot VM (111.231.90.41).
set -euo pipefail

SPOT_HOST="${SPOT_HOST:-ubuntu@111.231.90.41}"
SPOT_KEY="${SPOT_KEY:-/root/.ssh/lean_kernel_spot.pem}"
LOCAL_DIR="/root/fast-lean-kernel/"
REMOTE_DIR="~/fast-lean-kernel/"
DIR="${1:-push}"

if [ "$DIR" = "push" ]; then
  echo "[sync] Pushing local -> spot ($SPOT_HOST)..."
  rsync -az --exclude 'target/' --exclude '.git/' \
    -e "ssh -i $SPOT_KEY -o StrictHostKeyChecking=accept-new" \
    "$LOCAL_DIR" "$SPOT_HOST:$REMOTE_DIR"
elif [ "$DIR" = "pull" ]; then
  echo "[sync] Pulling spot ($SPOT_HOST) -> local mirror..."
  rsync -az --exclude 'target/' --exclude '.git/' \
    -e "ssh -i $SPOT_KEY -o StrictHostKeyChecking=accept-new" \
    "$SPOT_HOST:$REMOTE_DIR" "$LOCAL_DIR"
else
  echo "Usage: $0 [push|pull]" >&2
  exit 1
fi
echo "[sync] Done."
