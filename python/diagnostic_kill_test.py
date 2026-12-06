"""High-precision 180-decimal diagnostic kill-test for ARR-2026-3FHSR0Q6W49X38F6 (v2).

IMPORTANT SCOPE NOTICE:
This script is a high-precision numerical DIAGNOSTIC harness separated from the
exact zero-float verifier (python/verify_zero_float.py) and the Lean 4.36.0
formalization (lean/BesselWronskianParity.lean). No theorem in the manuscript
depends on any floating-point calculation performed here.

All acceptance checks raise explicit RuntimeError exceptions (never Python
`assert`), so the script behaves identically under `python` and `python -O`.
Pass `--self-test-mutations` to verify that injected false predicates are rejected.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import sys
import mpmath as mp


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"DIAGNOSTIC CHECK FAILED: {msg}")


def compute_bessel_array(beta: mp.mpf, m_max: int) -> list[mp.mpf]:
    return [mp.besseli(m, beta) for m in range(m_max + 2)]


def mode_cutoff(beta: mp.mpf) -> int:
    # Active Bessel modes decay super-exponentially once m >> e*beta/2;
    # this generous cutoff ensures truncation error << 10^-160.
    return max(120, int(4.0 * float(beta)) + 160)


def compute_endpoint_quantities(beta: mp.mpf) -> dict[str, mp.mpf]:
    m_max = mode_cutoff(beta)
    I_vals = compute_bessel_array(beta, m_max)

    c3 = mp.mpf(0)
    c3_abs = mp.mpf(0)
    b_pi = mp.mpf(0)
    b_pi_abs = mp.mpf(0)

    for m in range(1, m_max):
        sign = mp.mpf(1) if (m % 2 == 1) else mp.mpf(-1)
        im2 = I_vals[m] ** 2
        imp1_2 = I_vals[m + 1] ** 2

        t_c3 = mp.mpf(m * (m + 1) * (2 * m + 1)) * im2 * imp1_2
        c3 += sign * t_c3
        c3_abs += t_c3

        t_b = mp.mpf(m * m) * (im2**2)
        b_pi += sign * t_b
        b_pi_abs += t_b

    c3 /= 6
    c3_abs /= 6

    a1 = I_vals[1] ** 2 * (2 * I_vals[2] ** 2)
    a2 = I_vals[2] ** 2 * (I_vals[1] ** 2 + 3 * I_vals[3] ** 2)
    a3 = I_vals[3] ** 2 * (2 * I_vals[2] ** 2 + 4 * I_vals[4] ** 2)
    b1 = I_vals[1] ** 4
    b2 = 2 * I_vals[2] ** 4
    b3 = 3 * I_vals[3] ** 4

    r1 = a1 / b1
    r2 = a2 / b2
    r3 = a3 / b3
    d12 = r2 - r1
    d23 = r3 - r2
    rho = min(a1 / 4, a2 / 2, d12 / (2 * (2 / b1 + 1 / b2)), b2 * d23 / 2)

    # Pointwise-positive integral check for c_3(beta) and B_pi(beta)
    c3_int = (2 * beta**3 / (3 * mp.pi)) * mp.quad(
        lambda u: (mp.sin(u) ** 2)
        * (mp.cos(u) ** 3)
        * mp.besseli(2, 2 * beta * mp.sin(u))
        * mp.besseli(1, 2 * beta * mp.cos(u)),
        [0, mp.pi / 4, mp.pi / 2],
    )
    bpi_int = (beta**2 / mp.pi) * mp.quad(
        lambda u: mp.sin(u)
        * mp.cos(u)
        * mp.besseli(1, 2 * beta * mp.cos(u))
        * mp.besseli(1, 2 * beta * mp.sin(u)),
        [0, mp.pi / 4, mp.pi / 2],
    )

    ratio = abs(c3 * b_pi) / (c3_abs * b_pi_abs)
    return {
        "beta": beta,
        "c3": c3,
        "c3_int": c3_int,
        "c3_abs": c3_abs,
        "B_pi": b_pi,
        "B_pi_int": bpi_int,
        "B_pi_abs": b_pi_abs,
        "ratio": ratio,
        "log_ratio": mp.log(ratio),
        "A1": a1,
        "rho": rho,
        "I_vals": I_vals,
    }


def evaluate_wronskian_near_pi(beta: mp.mpf, d: mp.mpf, I_vals: list[mp.mpf]) -> mp.mpf:
    t = mp.pi - d
    m_max = len(I_vals) - 2
    fa = mp.mpf(0)
    dfa = mp.mpf(0)
    fb = mp.mpf(0)
    dfb = mp.mpf(0)
    for m in range(1, m_max):
        am = I_vals[m] ** 2 * ((m - 1) * I_vals[m - 1] ** 2 + (m + 1) * I_vals[m + 1] ** 2)
        bm = mp.mpf(m) * I_vals[m] ** 4
        s = mp.sin(m * t)
        c = mp.cos(m * t)
        fa += am * s
        dfa += m * am * c
        fb += bm * s
        dfb += m * bm * c
    return 2 * (dfa * fb - fa * dfb)


def run_diagnostics(mutate_false_predicate: bool = False) -> dict:
    mp.mp.dps = 180
    betas = [mp.mpf(8), mp.mpf(16), mp.mpf(32), mp.mpf(64)]
    target_rate = 8 - 4 * mp.sqrt(2)

    rows = []
    data_by_beta = {}
    for b in betas:
        res = compute_endpoint_quantities(b)
        data_by_beta[int(b)] = res
        require(res["c3"] > 0, f"c3({b}) must be strictly positive")
        require(res["B_pi"] > 0, f"B_pi({b}) must be strictly positive")
        rel_c3 = abs(res["c3"] - res["c3_int"]) / abs(res["c3"])
        rel_bpi = abs(res["B_pi"] - res["B_pi_int"]) / abs(res["B_pi"])
        require(rel_c3 < mp.mpf("1e-35"), f"c3 integral mismatch at beta={b}: {rel_c3}")
        require(rel_bpi < mp.mpf("1e-35"), f"B_pi integral mismatch at beta={b}: {rel_bpi}")

    for idx, b in enumerate(betas):
        res = data_by_beta[int(b)]
        next_rate = None
        if idx + 1 < len(betas):
            b_next = betas[idx + 1]
            res_next = data_by_beta[int(b_next)]
            next_rate = -(res_next["log_ratio"] - res["log_ratio"]) / (b_next - b)
            require(
                next_rate > mp.mpf("2.0") and next_rate < target_rate,
                f"Fitted rate out of expected monotone approach window at beta={b}: {next_rate}",
            )
        rows.append(
            {
                "beta": int(b),
                "endpoint_ratio": mp.nstr(res["ratio"], 12),
                "log_ratio": mp.nstr(res["log_ratio"], 10),
                "next_fitted_rate": mp.nstr(next_rate, 9) if next_rate is not None else None,
                "c3_over_rho": mp.nstr(res["c3"] / res["rho"], 12),
                "c3_int_rel_err": mp.nstr(abs(res["c3"] - res["c3_int"]) / abs(res["c3"]), 4),
            }
        )

    # Endpoint cubic quotient & perturbation check at beta = 32
    res32 = data_by_beta[32]
    d = mp.mpf("1e-4")
    w_val = evaluate_wronskian_near_pi(mp.mpf(32), d, res32["I_vals"])
    cubic_quotient = (w_val / (d**3)) / (-4 * res32["c3"] * res32["B_pi"])
    require(
        abs(cubic_quotient - 1) < mp.mpf("1e-5"),
        f"Cubic endpoint quotient at beta=32, d=1e-4 deviated: {cubic_quotient}",
    )

    c3_over_a1 = res32["c3"] / res32["A1"]
    rho_over_c3 = res32["rho"] / res32["c3"]
    require(rho_over_c3 > mp.mpf("1e8"), f"rho/c3 unexpectedly small at beta=32: {rho_over_c3}")

    # Check global strict ratio ordering bound r_{m+1} - r_m > 2(2m+1)/beta^2 across sample grid
    for b_val in [mp.mpf("0.1"), mp.mpf("1"), mp.mpf("8"), mp.mpf("32")]:
        iv = compute_bessel_array(b_val, 25)
        for m in range(1, 16):
            rm = ((m - 1) * iv[m - 1] ** 2 + (m + 1) * iv[m + 1] ** 2) / (m * iv[m] ** 2)
            rmp1 = (m * iv[m] ** 2 + (m + 2) * iv[m + 2] ** 2) / ((m + 1) * iv[m + 1] ** 2)
            lb = mp.mpf(2 * (2 * m + 1)) / (b_val**2)
            require(
                rmp1 - rm > lb,
                f"Ratio gap lower bound violated at beta={b_val}, m={m}: {rmp1 - rm} <= {lb}",
            )

    if mutate_false_predicate:
        require(False, "Injected false predicate (mutation self-test)")

    return {
        "precision_dps": 180,
        "target_rate_exact": mp.nstr(target_rate, 16),
        "table": rows,
        "beta_32_checks": {
            "d": "1e-4",
            "cubic_quotient": mp.nstr(cubic_quotient, 14),
            "c3_over_A1": mp.nstr(c3_over_a1, 12),
            "rho_over_c3": mp.nstr(rho_over_c3, 13),
        },
        "strict_ratio_lower_bound_grid": "PASS",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="High-precision diagnostic kill-test (v2)")
    parser.add_argument(
        "--self-test-mutations",
        action="store_true",
        help="Inject a false predicate and verify the harness rejects it.",
    )
    parser.add_argument("--json-out", type=pathlib.Path, default=None)
    args = parser.parse_args()

    if args.self_test_mutations:
        try:
            run_diagnostics(mutate_false_predicate=True)
        except RuntimeError as exc:
            print(f"MUTATION SELF-TEST PASSED (rejected as expected): {exc}")
            return 0
        print("MUTATION SELF-TEST FAILED: injected false predicate was not rejected!", file=sys.stderr)
        return 1

    report = run_diagnostics(mutate_false_predicate=False)
    text = json.dumps(report, indent=2)
    print(text)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
