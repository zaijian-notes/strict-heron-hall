"""Clean source build for the 25 Strict Heron--Hall modules."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
NAMES = ["R1", "R2", "R3", "R4", "R4Close", "R4Forest", "R4Cycle"]
NAMES += [f"R{i}" for i in range(5, 23)]
CLAIMS = (
    "strict_triangle_hall",
    "minimal_matched_triangle_obstruction_trivalent",
    "connected_incidence_cubic_heron_generic_rank_ge_card_sub_one",
    "connected_cubic_heron_left_nullity_le_one",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", required=True, type=Path,
                        help="prebuilt mathlib4 v4.37.0 checkout")
    parser.add_argument("--lean", default="lean", help="Lean 4.37.0 executable")
    parser.add_argument("--log", type=Path,
                        help="optional new file for a successful build log")
    args = parser.parse_args()
    mathlib = args.mathlib.resolve(strict=True)
    if (mathlib / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.37.0":
        raise SystemExit("Expected mathlib's Lean 4.37.0 toolchain file")
    lean = shutil.which(args.lean)
    if lean is None:
        raise SystemExit("Lean executable not found. Use --lean or put it on PATH.")
    base = mathlib / ".lake" / "build" / "lib" / "lean"
    if not (base / "Mathlib").is_dir():
        raise SystemExit("Mathlib has not been built; see README.md.")
    packages = mathlib / ".lake" / "packages"
    libs = [base] + [p / ".lake" / "build" / "lib" / "lean" for p in sorted(packages.iterdir()) if p.is_dir()]
    version = subprocess.check_output([lean, "--version"], cwd=mathlib, text=True).strip()
    if not re.search(r"\bversion 4\.37\.0(?:,|\s|$)", version):
        raise SystemExit("Unexpected compiler: " + version)
    checksums = {}
    for row in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = row.split(maxsplit=1)
        checksums[name] = digest.lower()
    expected = {f"lean/StrictHeronHall{name}.lean" for name in NAMES}
    if set(checksums) != expected:
        raise SystemExit("Unexpected manifest contents")
    lines = [version]
    warnings = 0
    seen = {}
    with tempfile.TemporaryDirectory(prefix="strict-heron-hall-") as temp:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([temp, *(str(p) for p in libs if p.is_dir())])
        for suffix in NAMES:
            stem = "StrictHeronHall" + suffix
            rel = f"lean/{stem}.lean"
            source = ROOT / rel
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            if digest != checksums[rel]:
                raise SystemExit(f"Hash mismatch: {rel}")
            proc = subprocess.run(
                [lean, "-o", str(Path(temp) / (stem + ".olean")), "--root=" + str(source.parent), str(source)],
                cwd=mathlib, env=env, encoding="utf-8", errors="replace",
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if proc.returncode:
                raise SystemExit(f"{stem} failed:\n{proc.stdout}")
            warnings += len(re.findall(r"\bwarning:", proc.stdout))
            lines.append(f"OK {stem} SHA256 {digest}")
            print(f"OK {stem}", flush=True)
            for claim in CLAIMS:
                match = re.search(r"'StrictHeronHall\." + claim +
                                  r"' depends on axioms:\s*\[([^\]]+)\]", proc.stdout)
                if match:
                    allowed = {part.strip() for part in match[1].split(",")}
                    if not allowed <= AXIOMS:
                        raise SystemExit(f"Unexpected axioms in {claim}: {allowed}")
                    seen[claim] = sorted(allowed)
    if warnings:
        raise SystemExit(f"Build emitted {warnings} warning(s)")
    if set(seen) != set(CLAIMS):
        raise SystemExit(f"Missing axiom audits: {set(CLAIMS) - set(seen)}")
    for claim, axioms in seen.items():
        lines.append(f"StrictHeronHall.{claim}: {', '.join(axioms)}")
    result = f"SUCCESS: {len(NAMES)} modules built from source; {warnings} warnings; {len(seen)} axiom audits."
    lines.append(result)
    if args.log:
        with args.log.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write("\n".join(lines) + "\n")
    print(result)

if __name__ == "__main__":
    main()
