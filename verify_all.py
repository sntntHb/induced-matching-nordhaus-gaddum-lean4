#!/usr/bin/env python3
"""
Independent verification script for FORM-21120 OP-4 (Induced Matching Nordhaus-Gaddum).
Stdlib-only. Checks hygiene, Lean 4.36.0 compilation and axioms, exhaustive small-graph
verification (n = 1..6), and witness verification (n = 3..12).
"""

import itertools
import os
import pathlib
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN_FILE = HERE / "InducedMatchingNG.lean"
REPORT_FILE = HERE / "REPORT.md"
SELF_FILE = HERE / "verify_all.py"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_executable() -> str:
    home = pathlib.Path.home()
    candidate = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if candidate.exists():
        return str(candidate)
    candidate_unix = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if candidate_unix.exists():
        return str(candidate_unix)
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError("Could not locate Lean executable on PATH or in .elan toolchains.")


def check_hygiene() -> None:
    banned_tokens = [
        "so" + "rry",
        "ad" + "mit",
        "native" + "_decide",
        "implemented" + "_by",
        "so" + "rryAx",
        "C" + ":\\",
        "C" + ":/",
        "\\Us" + "ers\\",
        "/Us" + "ers/",
        "/ho" + "me/",
    ]
    files_to_check = [LEAN_FILE, SELF_FILE]
    if REPORT_FILE.exists():
        files_to_check.append(REPORT_FILE)

    for path in files_to_check:
        text = path.read_text(encoding="utf-8")
        for tok in banned_tokens:
            assert tok not in text, f"Banned token {tok!r} found in {path.name}"

    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for line_no, line in enumerate(lean_text.splitlines(), start=1):
        stripped = line.strip()
        if stripped.startswith("import ") or stripped == "import":
            raise AssertionError(f"Forbidden import found on line {line_no} of {LEAN_FILE.name}")
    print("[PASS] Hygiene checks: zero banned tokens and zero external imports.")


def check_lean() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected Lean stderr output:\n{proc.stderr}")

    expected_theorems = [
        "InducedMatching.unique_neighbor_in_VM",
        "betaStar_n0",
        "betaStar_n1",
        "nordhaus_gaddum_n2",
        "nordhaus_gaddum_sum_lower",
        "nordhaus_gaddum_sum_upper",
        "nordhaus_gaddum_prod_upper",
        "nordhaus_gaddum_lower_sharp",
        "nordhaus_gaddum_sum_upper_sharp",
        "nordhaus_gaddum_prod_upper_sharp",
        "induced_matching_nordhaus_gaddum",
    ]
    axiom_lines = {}
    pattern = re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]$")
    for line in proc.stdout.splitlines():
        m = pattern.match(line.strip())
        if m:
            thm = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            axiom_lines[thm] = axs

    for thm in expected_theorems:
        assert thm in axiom_lines, f"Missing #print axioms output for {thm}"
        extra = axiom_lines[thm] - ALLOWED_AXIOMS
        assert not extra, f"Theorem {thm} uses disallowed axioms: {extra}"
    print(f"[PASS] Lean 4.36.0 compiled cleanly (exit 0); {len(expected_theorems)} theorems verified with standard axioms only.")


def beta_star_exact(n: int, adj: list[int]) -> int:
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
    best = 0

    def backtrack(idx: int, count: int, used_v: int, forbidden_v: int) -> None:
        nonlocal best
        if count > best:
            best = count
        rem = n - used_v.bit_count()
        if count + rem // 2 <= best:
            return
        for i in range(idx, len(edges)):
            u, v = edges[i]
            if ((used_v | forbidden_v) >> u) & 1:
                continue
            if ((used_v | forbidden_v) >> v) & 1:
                continue
            if (adj[u] & used_v) or (adj[v] & used_v):
                continue
            backtrack(i + 1, count + 1, used_v | (1 << u) | (1 << v), forbidden_v | adj[u] | adj[v])

    backtrack(0, 0, 0, 0)
    return best


def complement_adj(n: int, adj: list[int]) -> list[int]:
    full = (1 << n) - 1
    return [full ^ (1 << u) ^ adj[u] for u in range(n)]


def check_exhaustive_small_graphs() -> None:
    for n in range(1, 7):
        edges = list(itertools.combinations(range(n), 2))
        m = len(edges)
        full = (1 << m) - 1
        sum_vals = set()
        prod_vals = set()

        # Exploit complement symmetry when m > 0: check masks with highest bit = 0
        limit = 1 if m == 0 else (1 << (m - 1))
        for mask in range(limit):
            adj = [0] * n
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            c_adj = complement_adj(n, adj)
            b1 = beta_star_exact(n, adj)
            b2 = beta_star_exact(n, c_adj)
            s = b1 + b2
            p = b1 * b2
            sum_vals.add(s)
            prod_vals.add(p)

            if n == 1:
                assert s == 0 and p == 0
            elif n == 2:
                assert s == 1 and p == 0
            else:
                upper_s = n // 2 + 1
                upper_p = (upper_s * upper_s) // 4
                assert 1 <= s <= upper_s, f"Sum bound failed at n={n}: {s}"
                assert 0 <= p <= upper_p, f"Prod bound failed at n={n}: {p}"

        if n >= 3:
            upper_s = n // 2 + 1
            upper_p = (upper_s * upper_s) // 4
            assert min(sum_vals) == 1
            assert max(sum_vals) == upper_s
            assert min(prod_vals) == 0
            assert max(prod_vals) == upper_p

    print("[PASS] Exhaustive verification on all labeled graphs for n = 1..6 passed.")


def witness_disjoint_edges(n: int, a: int) -> list[int]:
    adj = [0] * n
    for x in range(n):
        for y in range(x + 1, n):
            if x < 2 * a and y < 2 * a and x // 2 == y // 2:
                adj[x] |= 1 << y
                adj[y] |= 1 << x
    return adj


def witness_split(n: int, a: int, b: int) -> list[int]:
    def in_v2(x: int) -> bool:
        return x < 2 or (2 * a <= x < 2 * a + 2 * b - 2)

    def is_m2_edge(x: int, y: int) -> bool:
        if (x, y) in {(0, 2 * a), (2 * a, 0), (1, 2 * a + 1), (2 * a + 1, 1)}:
            return True
        return (
            2 * a + 2 <= x < 2 * a + 2 * b - 2
            and 2 * a + 2 <= y < 2 * a + 2 * b - 2
            and x // 2 == y // 2
            and x != y
        )

    def is_m1_rest(x: int, y: int) -> bool:
        return 2 <= x < 2 * a and 2 <= y < 2 * a and x // 2 == y // 2 and x != y

    adj = [0] * n
    for x in range(n):
        for y in range(x + 1, n):
            if is_m1_rest(x, y) or (in_v2(x) and in_v2(y) and not is_m2_edge(x, y)):
                adj[x] |= 1 << y
                adj[y] |= 1 << x
    return adj


def check_witnesses() -> None:
    for n in range(2, 13):
        kn = [(1 << n) - 1 - (1 << u) for u in range(n)]
        b1 = beta_star_exact(n, kn)
        b2 = beta_star_exact(n, complement_adj(n, kn))
        assert (b1, b2) == (1, 0), f"Complete graph witness failed at n={n}: {(b1, b2)}"

    for n in range(3, 13):
        S = n // 2 + 1
        g_sum = witness_disjoint_edges(n, n // 2)
        b1 = beta_star_exact(n, g_sum)
        b2 = beta_star_exact(n, complement_adj(n, g_sum))
        assert (b1, b2) == (n // 2, 1) and b1 + b2 == S

        a = (S + 1) // 2
        b = S // 2
        g_prod = witness_split(n, a, b) if b >= 2 else witness_disjoint_edges(n, n // 2)
        p1 = beta_star_exact(n, g_prod)
        p2 = beta_star_exact(n, complement_adj(n, g_prod))
        assert (p1, p2) == (a, b) and p1 * p2 == (S * S) // 4

    print("[PASS] Extremal witnesses (K_n, witnessDisjointEdges, witnessSplit) verified exact for n = 2..12.")


def main() -> None:
    check_hygiene()
    check_lean()
    check_exhaustive_small_graphs()
    check_witnesses()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
