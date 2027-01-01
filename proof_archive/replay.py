#!/usr/bin/env python3
"""Replay driver for the pearl-knot proof archive.

Runs every check in src/ and compares against expected outputs where they
are deterministic.  Exits 0 iff every check passes.

Usage:  python3 replay.py [--quick]
        --quick  skips the two stochastic stress tests (minutes each);
                 the deterministic certificates still run in full.
"""
import subprocess
import sys
import os

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "src")
EXPECT = os.path.join(HERE, "expected")
PY = sys.executable

def run(name, script, expected_file=None):
    print(f"=== {name} " + "=" * (60 - len(name)))
    r = subprocess.run([PY, os.path.join(SRC, script)],
                       capture_output=True, text=True, cwd=SRC)
    print(r.stdout, end="")
    if r.returncode != 0:
        print(r.stderr)
        print(f"[{name}] FAIL (exit {r.returncode})")
        return False
    if expected_file:
        exp = open(os.path.join(EXPECT, expected_file)).read()
        # compare only lines that do not start with whitespace-sensitive noise
        got_lines = [l.rstrip() for l in r.stdout.splitlines() if l.strip()]
        exp_lines = [l.rstrip() for l in exp.splitlines() if l.strip()]
        if got_lines != exp_lines:
            print(f"[{name}] FAIL (output differs from expected/{expected_file})")
            for g, e in zip(got_lines, exp_lines):
                if g != e:
                    print("  got     :", g)
                    print("  expected:", e)
            return False
    print(f"[{name}] PASS")
    return True

def main():
    quick = "--quick" in sys.argv
    results = []
    results.append(("cert_exact", run("cert_exact (rational arithmetic)",
                                      "cert_exact.py", "cert_exact.txt")))
    results.append(("cert_float", run("cert_float (independent float path)",
                                      "cert_float.py", "cert_float.txt")))
    results.append(("cospherical", run("cospherical example (Appendix B)",
                                       "cospherical_example.py",
                                       "cospherical_example.txt")))
    if not quick:
        results.append(("stress_lp", run("stress test A: linear programming",
                                         "stress_lp.py", None)))
        results.append(("stress_bary", run("stress test B: barycentric closed form",
                                           "stress_bary.py", None)))
    print("\n" + "=" * 70)
    allpass = all(ok for _, ok in results)
    for name, ok in results:
        print(f"  {'PASS' if ok else 'FAIL'}  {name}")
    print("REPLAY:", "ALL PASS" if allpass else "FAILURES PRESENT")
    return 0 if allpass else 1

if __name__ == "__main__":
    raise SystemExit(main())
