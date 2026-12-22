"""Build the registered source and verify that the Lean audit covers all modules."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
target = "LeanBellDerivation"
lake = ["lake", *sys.argv[1:]]
subprocess.run([*lake, "build", target], cwd=root, check=True)
cmd = [*lake, "env", "lean", "-DwarningAsError=true", "Audit.lean"]
result = subprocess.run(cmd, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
sys.stdout.buffer.write(result.stdout)
result.check_returncode()
expected = {target}
expected.update(".".join(p.relative_to(root).with_suffix("").parts)
                for p in (root / target).rglob("*.lean"))
checked = {s.split()[-1] for s in result.stdout.decode().splitlines()
           if "CHECKED_MODULE " in s}
if checked != expected:
    raise SystemExit(f"Module coverage mismatch {checked ^ expected}")
print(f"Verified {len(checked)} Bell modules.")
