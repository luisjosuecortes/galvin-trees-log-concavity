"""Recompute the finite Galvin certificates with exact binomial arithmetic.

Run from the repository root:
    python3 verification/check_finite_table.py

The historical data and the manuscript are read without modification. The output
records the code and input hashes, the Python version, and an integer runtime.
Only the Python standard library is required; no floating-point arithmetic is used.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from math import comb
from pathlib import Path
import platform
import re
import sys
import time


EXPECTED_UPPER_BOUNDS = (7625, 4975, 2933, 1573, 800, 401, 202, 103, 53, 28)
TABLE_ROW = re.compile(
    r"\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+)\s*\\\\"
)


def require(condition: bool, message: str) -> None:
    """Keep validation active even when Python is invoked with optimization."""
    if not condition:
        raise ValueError(message)


def coefficient(m: int, t: int, k: int) -> int:
    """Extract [x^k] P directly from its ordinary binomial expansion.

    For s selected branch vertices, expand
    choose(m,s) * x^s * (1+x)^(s*t) * (1+2*x)^((m-s)*t).
    The explicit bounds on u avoid negative powers and out-of-range binomials.
    This calculation does not reuse the reflected weighted-deficit sum in Lean.
    """
    result = 0
    for s in range(m + 1):
        edge_count = (m - s) * t
        lower = max(0, k - s - edge_count)
        upper = min(s * t, k - s)
        branch_sum = 0
        for u in range(lower, upper + 1):
            q = k - s - u
            branch_sum += comb(s * t, u) * comb(edge_count, q) * 2**q
        result += comb(m, s) * branch_sum
    if 1 <= k <= m * t + 1:
        result += comb(m * t, k - 1) * 2 ** (k - 1)
    return result


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check(root: Path) -> dict:
    start_ns = time.perf_counter_ns()
    data_path = root / "verification" / "galvin_cases.json"
    manuscript_path = root / "paper" / "main.tex"
    data_bytes = data_path.read_bytes()
    manuscript_bytes = manuscript_path.read_bytes()
    historical = json.loads(data_bytes)

    table = {}
    for line in manuscript_bytes.decode("utf-8").splitlines():
        match = TABLE_ROW.match(line)
        if match:
            t, vertices, index, upper = map(int, match.groups())
            require(t not in table, f"Duplicate manuscript table row for t={t}")
            table[t] = (vertices, index, upper)
    require(set(table) == set(range(4, 14)), "Unexpected manuscript table domain")

    rows = historical["finite_cases"]
    require(len(rows) == 10, "The historical finite domain must have ten entries")
    require([row["t"] for row in rows] == list(range(4, 14)),
            "The historical finite entries must be ordered from t=4 to t=13")
    verified_rows = []
    for row, expected_upper in zip(rows, EXPECTED_UPPER_BOUNDS):
        t = row["t"]
        m = t
        index = t * t + 2
        vertices = 1 + t + 2 * t * t
        require(row["m"] == m, f"Wrong historical m for t={t}")
        require(row["vertices"] == vertices, f"Wrong vertex count for t={t}")
        require(row["alpha"] == t * (t + 1), f"Wrong alpha for t={t}")
        require(row["index"] == index, f"Wrong failure index for t={t}")
        counts = tuple(coefficient(m, t, k) for k in (index - 1, index, index + 1))
        require(tuple(map(int, row["counts"])) == counts,
                f"Historical coefficient disagreement for t={t}")
        a, b, c = counts
        gap = a * c - b * b
        require(gap == int(row["strict_gap"]), f"Historical gap disagreement for t={t}")
        require(gap > 0, f"Strict failure is false for t={t}")
        require(table[t] == (vertices, index, expected_upper),
                f"Manuscript row disagrees with the certificate for t={t}")
        lhs = 10000 * b * b
        rhs = expected_upper * a * c
        require(lhs < rhs, f"The manuscript rational certificate fails for t={t}")
        require(expected_upper < 10000, f"The rational certificate is insufficient for t={t}")
        require(expected_upper == lhs // (a * c) + 1,
                f"The recorded upper numerator is not the least strict one for t={t}")
        verified_rows.append({
            "t": t, "m": m, "vertices": vertices, "index": index,
            "counts": [str(value) for value in counts], "strict_gap": str(gap),
            "upper_numerator": expected_upper, "upper_denominator": 10000,
            "certificate_left": str(lhs), "certificate_right": str(rhs),
            "certificate_gap": str(rhs - lhs), "all_checks_passed": True,
        })

    small_rows = historical["small_log_concave_cases"]
    require([row["t"] for row in small_rows] == list(range(4)),
            "Unexpected historical small-polynomial domain")
    small_checks = []
    for row in small_rows:
        t = row["t"]
        degree = max(t * (t + 1), t * t + 1)
        values = [coefficient(t, t, k) for k in range(degree + 1)]
        require(row["coefficients"] == values, f"Small-polynomial disagreement for t={t}")
        log_concave = all(values[k] ** 2 >= values[k - 1] * values[k + 1]
                          for k in range(1, len(values) - 1))
        require(log_concave == row["log_concave"], f"Small-polynomial status disagreement for t={t}")
        small_checks.append({"t": t, "coefficients": values,
                             "log_concave": log_concave})

    base = historical["induction_base"]
    require(base == {"t": 14, "left": 4 * 14**3, "right": 2**14},
            "The historical induction base disagrees")
    require(base["left"] <= base["right"], "The induction base inequality fails")

    return {
        "status": "EXACT_FINITE_CHECK_ONLY",
        "all_checks_passed": True,
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "domain": {"m_equals_t": True, "t_min": 4, "t_max": 13},
        "method": "Direct ordinary binomial expansion; exact integer inequalities",
        "arithmetic": "Python arbitrary precision integers; no floating point",
        "python": platform.python_version(),
        "python_implementation": platform.python_implementation(),
        "runtime_ns": time.perf_counter_ns() - start_ns,
        "script": "verification/check_finite_table.py",
        "script_sha256": digest(Path(__file__).read_bytes()),
        "input_sha256": {
            "verification/galvin_cases.json": digest(data_bytes),
            "paper/main.tex": digest(manuscript_bytes),
        },
        "historical_status_preserved": historical["status"],
        "finite_cases": verified_rows,
        "additional_historical_checks": {
            "small_polynomials": small_checks,
            "induction_base": base,
        },
        "scope": "These are finite computational checks; the universal theorem is verified separately in Lean.",
        "reproduce": "python3 verification/check_finite_table.py",
    }


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=root / "verification" / "finite-table-check.json")
    args = parser.parse_args()
    try:
        report = check(root)
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"Verification failed: {error}", file=sys.stderr)
        return 1
    print(json.dumps({"output": str(args.output), "finite_cases": len(report["finite_cases"]),
                      "coefficients_recomputed": 30, "rational_certificates": 10,
                      "runtime_ns": report["runtime_ns"], "all_checks_passed": True}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
