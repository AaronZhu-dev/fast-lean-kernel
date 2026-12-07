#!/usr/bin/env python3
"""Phoenix 32-core Tencent Cloud Spot VM manager for fast-lean-kernel.

Zero external dependencies (pure Python 3 stdlib + TC3-HMAC-SHA256 API v3).
Credentials are read ONLY from environment variables:
  TENCENTCLOUD_SECRET_ID
  TENCENTCLOUD_SECRET_KEY
or from ~/.config/fast-lean-kernel/tx.env (chmod 600, outside git repo).
NEVER commit credentials into the repository.

Subcommands:
  pools    List available 32C64G spot pools & prices in ap-shanghai / ap-beijing
  status   Show running spot instances, custom images, SSH keys, and balance
  up       Launch a 32C64G Phoenix spot instance with 5-min reclaim escape daemon
  snapshot Bake a custom image (CreateImage) from the running spot instance
  down     Terminate running Phoenix spot instance(s) cleanly (0 cost overnight)
"""
import argparse
import base64
import datetime
import hashlib
import hmac
import http.client
import json
import os
import sys
import time
from pathlib import Path

ALLOWED_TC_HOSTS = {
    "cvm": "cvm.tencentcloudapi.com",
    "billing": "billing.tencentcloudapi.com",
}

STATE_DIR = Path.home() / ".config" / "fast-lean-kernel"
STATE_FILE = STATE_DIR / "spot_state.json"
CRED_FILE = STATE_DIR / "tx.env"
DEFAULT_KEY_PATH = Path.home() / ".ssh" / "lean_kernel_spot.pem"

PREFERRED_ZONES_SH = ["ap-shanghai-8", "ap-shanghai-10", "ap-shanghai-5", "ap-shanghai-4", "ap-shanghai-2"]
PREFERRED_FAMILIES = ["SA5.8XLARGE64", "SA4.8XLARGE64", "SA9.8XLARGE64", "S6.8XLARGE64", "S5.8XLARGE64", "SA2.8XLARGE64"]

RECLAIM_GUARD_USERDATA = """#!/bin/bash
set -euo pipefail
cat > /usr/local/bin/spot-reclaim-guard.sh << 'EOF'
#!/bin/bash
META_URL="http://metadata.tencentyun.com/latest/meta-data/spot/termination-time"
REPO_DIR="/root/fast-lean-kernel"
LOG_FILE="/var/log/spot-reclaim-guard.log"
while true; do
  HTTP_CODE=$(curl -s -o /tmp/spot_term_time -w "%{http_code}" --connect-timeout 2 "$META_URL" || echo "000")
  if [ "$HTTP_CODE" = "200" ] && [ -s /tmp/spot_term_time ]; then
    echo "[$(date -Is)] RECLAIM ALERT: $(cat /tmp/spot_term_time)" >> "$LOG_FILE"
    if [ -d "$REPO_DIR/.git" ]; then
      cd "$REPO_DIR"
      for wt in $(git worktree list --porcelain | awk '/^worktree /{print $2}'); do
        (
          cd "$wt"
          git add -A || true
          git commit -m "[WIP] spot-reclaim auto-save $(date -Is)" || true
          git push origin HEAD || true
        ) >> "$LOG_FILE" 2>&1
      done
    fi
    exit 0
  fi
  sleep 15
done
EOF
chmod +x /usr/local/bin/spot-reclaim-guard.sh
cat > /etc/systemd/system/spot-reclaim-guard.service << 'EOF'
[Unit]
Description=Tencent Cloud Spot 5-min Reclaim Auto-Push Guard
After=network-online.target

[Service]
Type=simple
ExecStart=/usr/local/bin/spot-reclaim-guard.sh
Restart=on-failure

[Install]
WantedBy=multi-user.target
EOF
systemctl daemon-reload
systemctl enable --now spot-reclaim-guard.service || nohup /usr/local/bin/spot-reclaim-guard.sh >/dev/null 2>&1 &
"""


def load_credentials():
    sid = os.environ.get("TENCENTCLOUD_SECRET_ID", "").strip()
    skey = os.environ.get("TENCENTCLOUD_SECRET_KEY", "").strip()
    if (not sid or not skey) and CRED_FILE.is_file():
        for line in CRED_FILE.read_text(encoding="utf-8-sig").splitlines():
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            k, v = line.split("=", 1)
            k, v = k.strip(), v.strip().strip('"').strip("'")
            if k == "TENCENTCLOUD_SECRET_ID" and not sid:
                sid = v
            elif k == "TENCENTCLOUD_SECRET_KEY" and not skey:
                skey = v
    if not sid or not skey:
        print(
            "ERROR: Missing TENCENTCLOUD_SECRET_ID / TENCENTCLOUD_SECRET_KEY "
            f"(set env vars or create {CRED_FILE})",
            file=sys.stderr,
        )
        sys.exit(2)
    return sid, skey


def tc3_request(service: str, version: str, action: str, payload: dict, region: str = "ap-shanghai") -> dict:
    host = ALLOWED_TC_HOSTS.get(service)
    if host is None:
        raise ValueError(f"unsupported Tencent Cloud service: {service}")
    sid, skey = load_credentials()
    body = json.dumps(payload, separators=(",", ":"))
    timestamp = int(time.time())
    date = datetime.datetime.fromtimestamp(timestamp, tz=datetime.timezone.utc).strftime("%Y-%m-%d")

    canonical_headers = f"content-type:application/json; charset=utf-8\nhost:{host}\nx-tc-action:{action.lower()}\n"
    signed_headers = "content-type;host;x-tc-action"
    hashed_payload = hashlib.sha256(body.encode("utf-8")).hexdigest()
    canonical_request = f"POST\n/\n\n{canonical_headers}\n{signed_headers}\n{hashed_payload}"

    credential_scope = f"{date}/{service}/tc3_request"
    hashed_canonical = hashlib.sha256(canonical_request.encode("utf-8")).hexdigest()
    string_to_sign = f"TC3-HMAC-SHA256\n{timestamp}\n{credential_scope}\n{hashed_canonical}"

    def _hmac(key: bytes, msg: str) -> bytes:
        return hmac.new(key, msg.encode("utf-8"), hashlib.sha256).digest()

    secret_date = _hmac(("TC3" + skey).encode("utf-8"), date)
    secret_service = _hmac(secret_date, service)
    secret_signing = _hmac(secret_service, "tc3_request")
    signature = hmac.new(secret_signing, string_to_sign.encode("utf-8"), hashlib.sha256).hexdigest()

    auth = (
        f"TC3-HMAC-SHA256 Credential={sid}/{credential_scope}, "
        f"SignedHeaders={signed_headers}, Signature={signature}"
    )
    headers = {
        "Authorization": auth,
        "Content-Type": "application/json; charset=utf-8",
        "Host": host,
        "X-TC-Action": action,
        "X-TC-Timestamp": str(timestamp),
        "X-TC-Version": version,
    }
    if region:
        headers["X-TC-Region"] = region

    conn = http.client.HTTPSConnection(host, timeout=30)
    try:
        conn.request("POST", "/", body=body.encode("utf-8"), headers=headers)
        resp = conn.getresponse()
        raw = resp.read().decode("utf-8", errors="replace")
        if resp.status >= 400:
            raise RuntimeError(f"HTTP {resp.status} calling {service}.{action}: {raw}")
        data = json.loads(raw)
    finally:
        conn.close()
    res = data.get("Response", data)
    if "Error" in res:
        err = res["Error"]
        raise RuntimeError(f"TC API Error {err.get('Code')}: {err.get('Message')}")
    return res


def query_32c64g_pools(region: str, cpu: int = 32, mem: int = 64):
    res = tc3_request(
        "cvm",
        "2017-03-12",
        "DescribeZoneInstanceConfigInfos",
        {
            "Filters": [
                {"Name": "instance-charge-type", "Values": ["SPOTPAID"]},
            ]
        },
        region=region,
    )
    pools = []
    for item in res.get("InstanceTypeQuotaSet", []):
        if item.get("Status") != "SELL":
            continue
        if item.get("Cpu") != cpu or item.get("Memory") != mem:
            continue
        price_info = item.get("Price", {})
        unit_price = price_info.get("UnitPriceDiscount") or price_info.get("UnitPrice") or 999.0
        pools.append(
            {
                "region": region,
                "zone": item["Zone"],
                "type": item["InstanceType"],
                "cpu": item["Cpu"],
                "mem": item["Memory"],
                "price_cny_hr": float(unit_price),
                "orig_price": float(price_info.get("UnitPrice", 0.0)),
                "cpu_type": item.get("CpuType", ""),
            }
        )
    pools.sort(key=lambda p: (p["price_cny_hr"], p["zone"], p["type"]))
    return pools


def pick_best_pool(pools, zone_filter=None, type_filter=None, max_price=1.50):
    cands = [
        p
        for p in pools
        if p["price_cny_hr"] <= max_price
        and (not zone_filter or p["zone"] == zone_filter)
        and (not type_filter or p["type"] == type_filter)
    ]
    if not cands:
        return None

    def score(p):
        z_rank = PREFERRED_ZONES_SH.index(p["zone"]) if p["zone"] in PREFERRED_ZONES_SH else 50
        f_rank = PREFERRED_FAMILIES.index(p["type"]) if p["type"] in PREFERRED_FAMILIES else 50
        return (z_rank, f_rank, p["price_cny_hr"])

    cands.sort(key=score)
    return cands[0]


def cmd_pools(args):
    regions = [args.region] if args.region else ["ap-shanghai", "ap-beijing"]
    for reg in regions:
        pools = query_32c64g_pools(reg, cpu=args.cpu, mem=args.mem)
        print(f"=== {reg}: {len(pools)} available {args.cpu}C{args.mem}G SPOTPAID pools ===")
        for p in pools[:25]:
            print(
                f"  {p['zone']:16s} {p['type']:16s} {p['price_cny_hr']:6.3f} CNY/h "
                f"(orig {p['orig_price']:.2f})  {p['cpu_type']}"
            )


def cmd_status(args):
    reg = args.region
    try:
        bal = tc3_request("billing", "2018-07-09", "DescribeAccountBalance", {}, region="")
        avail = (bal.get("RealBalance", 0) + bal.get("CashAccountBalance", 0)) / 100.0
        print(f"Account Balance: {avail:.2f} CNY (raw Balance={bal.get('Balance', 0)/100.0:.2f})")
    except Exception as e:
        print(f"Balance query skipped: {e}")

    insts = tc3_request("cvm", "2017-03-12", "DescribeInstances", {"Limit": 50}, region=reg)
    iset = insts.get("InstanceSet", [])
    print(f"\n=== Instances in {reg} ({len(iset)}) ===")
    for i in iset:
        ips = i.get("PublicIpAddresses") or []
        print(
            f"  {i['InstanceId']}  {i['InstanceName']:24s}  {i['InstanceState']:10s}  "
            f"{i['InstanceChargeType']:10s}  {i['InstanceType']:16s}  {i['Placement']['Zone']:15s}  IP={ips}"
        )

    imgs = tc3_request(
        "cvm",
        "2017-03-12",
        "DescribeImages",
        {"Filters": [{"Name": "image-type", "Values": ["PRIVATE_IMAGE"]}], "Limit": 20},
        region=reg,
    )
    imgset = imgs.get("ImageSet", [])
    print(f"\n=== Private Images in {reg} ({len(imgset)}) ===")
    for im in imgset:
        print(f"  {im['ImageId']}  {im['ImageName']:28s}  {im['ImageState']}  {im['ImageSize']}GB  {im['CreatedTime']}")

    keys = tc3_request("cvm", "2017-03-12", "DescribeKeyPairs", {"Limit": 20}, region=reg)
    kset = keys.get("KeyPairSet", [])
    print(f"\n=== SSH KeyPairs in {reg} ({len(kset)}) ===")
    for k in kset:
        print(f"  {k['KeyId']}  {k['KeyName']}")


def find_image(region: str, explicit_image: str):
    if explicit_image:
        return explicit_image, "explicit"
    priv = tc3_request(
        "cvm",
        "2017-03-12",
        "DescribeImages",
        {"Filters": [{"Name": "image-type", "Values": ["PRIVATE_IMAGE"]}], "Limit": 20},
        region=region,
    ).get("ImageSet", [])
    phoenix_imgs = [im for im in priv if im.get("ImageState") == "NORMAL" and "phoenix" in im.get("ImageName", "").lower()]
    if phoenix_imgs:
        phoenix_imgs.sort(key=lambda x: x.get("CreatedTime") or "", reverse=True)
        return phoenix_imgs[0]["ImageId"], f"custom:{phoenix_imgs[0]['ImageName']}"

    pub = tc3_request(
        "cvm",
        "2017-03-12",
        "DescribeImages",
        {
            "Filters": [
                {"Name": "image-type", "Values": ["PUBLIC_IMAGE"]},
                {"Name": "platform", "Values": ["Ubuntu"]},
            ],
            "Limit": 50,
        },
        region=region,
    ).get("ImageSet", [])
    u24 = [
        im
        for im in pub
        if "24.04" in im.get("ImageName", "") and "64" in im.get("ImageName", "") and "ARM" not in im.get("ImageName", "").upper()
    ]
    if not u24:
        u24 = [im for im in pub if "22.04" in im.get("ImageName", "") and "64" in im.get("ImageName", "")]
    if not u24:
        raise RuntimeError("No Ubuntu x86_64 public image found")
    u24.sort(key=lambda x: x.get("CreatedTime") or "", reverse=True)
    return u24[0]["ImageId"], f"public:{u24[0]['ImageName']}"


def ensure_keypair(region: str, key_name: str, key_path: Path, explicit_key_id: str):
    if explicit_key_id:
        return explicit_key_id
    keys = tc3_request("cvm", "2017-03-12", "DescribeKeyPairs", {"Limit": 50}, region=region).get("KeyPairSet", [])
    for k in keys:
        if k["KeyName"] == key_name and key_path.is_file():
            return k["KeyId"]
    # Create a fresh keypair (if key_name exists remotely without local private key, suffix timestamp)
    existing_names = {k["KeyName"] for k in keys}
    final_name = key_name if key_name not in existing_names else f"{key_name}_{int(time.time()) % 10000}"
    res = tc3_request("cvm", "2017-03-12", "CreateKeyPair", {"KeyName": final_name, "ProjectId": 0}, region=region)
    kp = res["KeyPair"]
    key_path.parent.mkdir(parents=True, exist_ok=True)
    key_path.write_text(kp["PrivateKey"], encoding="utf-8", newline="\n")
    try:
        os.chmod(key_path, 0o600)
    except OSError:
        pass
    print(f"[key] Created KeyPair {kp['KeyId']} ({final_name}) -> saved to {key_path}")
    return kp["KeyId"]


def cmd_up(args):
    reg = args.region
    pools = query_32c64g_pools(reg, cpu=args.cpu, mem=args.mem)
    chosen = pick_best_pool(pools, zone_filter=args.zone, type_filter=args.type, max_price=args.max_price)
    if not chosen:
        raise RuntimeError(f"No matching {args.cpu}C{args.mem}G spot pool in {reg} <= {args.max_price} CNY/h")
    image_id, image_desc = find_image(reg, args.image)
    raw_key_path = Path(args.key_path)
    if ".." in raw_key_path.parts:
        raise ValueError(f"key path must not contain parent traversal: {args.key_path}")
    key_path = raw_key_path.expanduser().resolve()
    key_id = ensure_keypair(reg, args.key_name, key_path, args.key_id)

    print(
        f"[up] Launching {chosen['type']} in {chosen['zone']} "
        f"(spot {chosen['price_cny_hr']:.3f} CNY/h, max {args.max_price:.2f}, image={image_id} [{image_desc}])"
    )
    user_data_b64 = base64.b64encode(RECLAIM_GUARD_USERDATA.encode("utf-8")).decode("ascii")
    payload = {
        "InstanceChargeType": "SPOTPAID",
        "InstanceMarketOptions": {
            "MarketType": "spot",
            "SpotOptions": {
                "MaxPrice": f"{args.max_price:.2f}",
                "SpotInstanceType": "one-time",
            },
        },
        "Placement": {"Zone": chosen["zone"]},
        "InstanceType": chosen["type"],
        "ImageId": image_id,
        "SystemDisk": {"DiskType": "CLOUD_BSSD", "DiskSize": args.disk_gb},
        "InternetAccessible": {
            "InternetChargeType": "TRAFFIC_POSTPAID_BY_HOUR",
            "InternetMaxBandwidthOut": 100,
            "PublicIpAssigned": True,
        },
        "InstanceCount": 1,
        "InstanceName": args.name,
        "LoginSettings": {"KeyIds": [key_id]},
        "UserData": user_data_b64,
    }
    res = tc3_request("cvm", "2017-03-12", "RunInstances", payload, region=reg)
    inst_id = res["InstanceIdSet"][0]
    print(f"[up] Created instance {inst_id}, waiting for RUNNING + Public IP...")

    pub_ip = None
    for _ in range(60):
        time.sleep(3)
        info = tc3_request("cvm", "2017-03-12", "DescribeInstances", {"InstanceIds": [inst_id]}, region=reg)
        iset = info.get("InstanceSet", [])
        if iset:
            st = iset[0]["InstanceState"]
            ips = iset[0].get("PublicIpAddresses") or []
            if st == "RUNNING" and ips:
                pub_ip = ips[0]
                break
            print(f"  state={st} ips={ips}")
    if not pub_ip:
        raise RuntimeError(f"Instance {inst_id} did not reach RUNNING with public IP in time")

    state = {
        "region": reg,
        "zone": chosen["zone"],
        "instance_id": inst_id,
        "instance_type": chosen["type"],
        "public_ip": pub_ip,
        "key_id": key_id,
        "key_path": str(key_path),
        "image_id": image_id,
        "price_cny_hr": chosen["price_cny_hr"],
        "created_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    STATE_FILE.write_text(json.dumps(state, indent=2), encoding="utf-8")
    print(f"[up] READY! {inst_id} @ {pub_ip} ({chosen['type']}, {chosen['price_cny_hr']:.3f} CNY/h)")
    print(f"     ssh -i {key_path} ubuntu@{pub_ip}")


def cmd_snapshot(args):
    reg = args.region
    inst_id = args.instance_id
    if not inst_id and STATE_FILE.is_file():
        st = json.loads(STATE_FILE.read_text(encoding="utf-8"))
        inst_id = st.get("instance_id")
        reg = st.get("region", reg)
    if not inst_id:
        raise RuntimeError("Provide --instance-id or have an active spot_state.json")
    img_name = args.name or f"fast-lean-phoenix-{time.strftime('%Y%m%d-%H%M')}"
    res = tc3_request(
        "cvm",
        "2017-03-12",
        "CreateImage",
        {
            "InstanceId": inst_id,
            "ImageName": img_name,
            "ImageDescription": "fast-lean-kernel Phoenix 32C64G full env (Rust + Arena tests + reclaim guard)",
            "ForcePoweroff": "FALSE",
        },
        region=reg,
    )
    print(f"[snapshot] Creating image {res.get('ImageId')} ({img_name}) from {inst_id} in {reg}")


def cmd_down(args):
    reg = args.region
    ids = list(args.instance_ids or [])
    if not ids and STATE_FILE.is_file():
        st = json.loads(STATE_FILE.read_text(encoding="utf-8"))
        if st.get("instance_id"):
            ids = [st["instance_id"]]
            reg = st.get("region", reg)
    if not ids:
        raise RuntimeError("No instance IDs specified and no spot_state.json found")
    tc3_request("cvm", "2017-03-12", "TerminateInstances", {"InstanceIds": ids}, region=reg)
    print(f"[down] Terminated {ids} in {reg}. Nightly cost = 0 CNY.")


def main():
    ap = argparse.ArgumentParser(description="Tencent Cloud Phoenix 32C64G Spot Manager")
    ap.add_argument("--region", default="ap-shanghai")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_pools = sub.add_parser("pools")
    p_pools.add_argument("--region", default="ap-shanghai")
    p_pools.add_argument("--cpu", type=int, default=32)
    p_pools.add_argument("--mem", type=int, default=64)
    p_pools.set_defaults(func=cmd_pools)

    p_status = sub.add_parser("status")
    p_status.set_defaults(func=cmd_status)

    p_up = sub.add_parser("up")
    p_up.add_argument("--cpu", type=int, default=32)
    p_up.add_argument("--mem", type=int, default=64)
    p_up.add_argument("--zone", default="")
    p_up.add_argument("--type", default="")
    p_up.add_argument("--max-price", type=float, default=1.50)
    p_up.add_argument("--disk-gb", type=int, default=50)
    p_up.add_argument("--image", default="")
    p_up.add_argument("--key-id", default="")
    p_up.add_argument("--key-name", default="fast_lean_phoenix_key")
    p_up.add_argument("--key-path", default=str(DEFAULT_KEY_PATH))
    p_up.add_argument("--name", default="fast-lean-phoenix-32c")
    p_up.set_defaults(func=cmd_up)

    p_snap = sub.add_parser("snapshot")
    p_snap.add_argument("--instance-id", default="")
    p_snap.add_argument("--name", default="")
    p_snap.set_defaults(func=cmd_snapshot)

    p_down = sub.add_parser("down")
    p_down.add_argument("instance_ids", nargs="*")
    p_down.set_defaults(func=cmd_down)

    args = ap.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
