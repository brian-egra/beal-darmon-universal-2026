#!/usr/bin/env python3
"""
Negative-Control & PYTHONOPTIMIZE=1 Tamper Test Suite.
Author: Brian Daley (Egra, brian@egra.ai)

Zero `assert` statements anywhere in this suite. Verifies:
  1. AST audit confirming ZERO `ast.Assert` nodes in all Python verifier scripts.
  2. Clean pass of `verify_all.py` under `PYTHONOPTIMIZE=1`.
  3. All 6 Python negative-control tamper modes fail with non-zero exit under `PYTHONOPTIMIZE=1`.
  4. If PARI/GP (`gp`) is available, `GP_TAMPER_MODE=1` fails with non-zero exit.
"""
import ast
import os
import shutil
import subprocess
import sys
from pathlib import Path


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TAMPER_SUITE_FAILURE: {msg}")


def audit_zero_asserts(py_files: list[Path]) -> None:
    for path in py_files:
        tree = ast.parse(path.read_text(), filename=str(path))
        asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        check(len(asserts) == 0, f"Forbidden assert statement(s) found in {path.name} at lines {asserts}")
    print(f"[PASS] AST zero-assert audit: {len(py_files)}/{len(py_files)} Python scripts have 0 assert nodes")


def main() -> int:
    vdir = Path(__file__).resolve().parent
    verify_py = vdir / "verify_all.py"
    this_py = Path(__file__).resolve()
    gp_script = vdir / "verify_darmon_certificates.gp"

    audit_zero_asserts([verify_py, this_py])

    env = dict(os.environ)
    env["PYTHONOPTIMIZE"] = "1"

    # 1. Clean baseline run under PYTHONOPTIMIZE=1
    res = subprocess.run([sys.executable, "-O", str(verify_py)], env=env, capture_output=True, text=True)
    check(res.returncode == 0, f"Baseline PYTHONOPTIMIZE=1 verification failed:\n{res.stdout}\n{res.stderr}")
    check("PYTHONOPTIMIZE=1" in res.stdout, "Optimizer flag not active in baseline run")
    print("[PASS] Baseline verify_all.py under PYTHONOPTIMIZE=1 -> exit=0")

    # 2. All 6 Python negative-control tamper tests
    tamper_modes = [
        "tamper_frobenius_norm",
        "tamper_k2_over_36",
        "tamper_k1k2_exponent",
        "tamper_benchmark_triple",
        "tamper_m16_modulus",
        "tamper_dickson_root",
    ]
    for mode in tamper_modes:
        tres = subprocess.run(
            [sys.executable, "-O", str(verify_py), "--tamper", mode],
            env=env,
            capture_output=True,
            text=True,
        )
        check(tres.returncode != 0, f"Negative control {mode} unexpectedly passed with exit=0!")
        check("VERIFICATION_FAILURE" in tres.stderr, f"Negative control {mode} did not raise VERIFICATION_FAILURE")
        first_err = [ln for ln in tres.stderr.splitlines() if "VERIFICATION_FAILURE" in ln][-1]
        print(f"[PASS] Negative control {mode:<26} -> rejected (exit={tres.returncode}): {first_err}")

    # 3. PARI/GP negative-control test (if gp is installed)
    gp_bin = shutil.which("gp")
    if gp_bin is not None:
        gp_env = dict(os.environ)
        gp_env["GP_TAMPER_MODE"] = "1"
        gres = subprocess.run([gp_bin, "-q", str(gp_script)], env=gp_env, capture_output=True, text=True)
        check(gres.returncode != 0, "PARI/GP GP_TAMPER_MODE=1 unexpectedly succeeded!")
        check("GP_VERIFICATION_FAILURE" in gres.stdout, "PARI/GP tamper did not emit GP_VERIFICATION_FAILURE")
        gp_err = [ln for ln in gres.stdout.splitlines() if "GP_VERIFICATION_FAILURE" in ln][-1]
        print(f"[PASS] Negative control GP_TAMPER_MODE=1           -> rejected (exit={gres.returncode}): {gp_err}")
    else:
        print("[INFO] PARI/GP binary not on PATH; skipped live GP tamper execution")

    print("ALL_NEGATIVE_CONTROL_TESTS_PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
