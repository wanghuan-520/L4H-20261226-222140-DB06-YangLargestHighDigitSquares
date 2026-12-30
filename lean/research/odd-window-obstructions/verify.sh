#!/bin/sh
set -eu
cd "$(dirname "$0")"

lean_version=$(lake env lean --version)
printf '%s\n' "$lean_version"
case "$lean_version" in
    *"version 4.35.0,"*"commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc"*) ;;
    *) echo "Expected the pinned Lean 4.35.0 release." >&2; exit 1 ;;
esac
lake --version
python3 --version

python3 - <<'PY'
import json
import subprocess
from pathlib import Path

manifest = json.loads(Path("lake-manifest.json").read_text())
for entry in manifest["packages"]:
    path = Path(manifest["packagesDir"]) / entry["name"]
    actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if actual != entry["rev"]:
        raise SystemExit(f"{entry['name']}: expected {entry['rev']}, got {actual}")
    if subprocess.check_output(["git", "-C", str(path), "status", "--porcelain", "--untracked-files=no"]):
        raise SystemExit(f"{entry['name']}: tracked dependency files have changed")
print("All nine dependency revisions match the manifest.")
PY

python3 -c 'import hashlib; assert hashlib.sha256(open("Target.lean", "rb").read()).hexdigest() == "010a40dad2f41ad80bdb3e4fafe2b487b557900cf893052f472bbf3e331409cb"'

build_lib=.lake/build/lib/lean
mkdir -p "$build_lib"
export LEAN_PATH="$PWD/$build_lib"
for module in Target OddWindowObstructions; do
    lake env lean --trust=0 -DwarningAsError=true -o "$build_lib/$module.olean" "$module.lean"
    lake env leanchecker "$module"
    printf 'leanchecker passed: %s\n' "$module"
done

python3 arbitrary-windows.py
python3 joint-family-replay.py
