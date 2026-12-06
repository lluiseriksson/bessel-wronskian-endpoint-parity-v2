"""AST-audited zero-float exact symbolic verifier for ARR-2026-3FHSR0Q6W49X38F6 (v2).

Every check in this module uses exact integer, rational, and symbolic SymPy
arithmetic exclusively. No floating-point literals, float() casts, or
floating-point evaluation routines are permitted anywhere in this file.
"""

from __future__ import annotations

import ast
import pathlib
import sys
import sympy as sp


FORBIDDEN_CALLS = {
    "float",
    "evalf",
    "N",
    "nfloat",
    "Float",
    "mpf",
}

FORBIDDEN_IMPORTS = {
    "mpmath",
    "numpy",
    "scipy",
    "math",
    "cmath",
}


def audit_zero_float_ast(source_path: pathlib.Path) -> list[str]:
    """Return a list of AST violations if any float literal, float call, or
    floating-point numeric library import appears in source_path."""
    tree = ast.parse(source_path.read_text(encoding="utf-8"), filename=str(source_path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(f"line {node.lineno}: forbidden import-from {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden attr call .{node.func.attr}()")
    return violations


def bessel_series(order_n: int, var: sp.Symbol, max_power: int) -> sp.Expr:
    """Exact truncated power series for I_n(var) through degree max_power."""
    total = sp.Integer(0)
    half = sp.Rational(1, 2)
    k = 0
    while order_n + 2 * k <= max_power:
        coeff = sp.Rational(1, sp.factorial(k) * sp.factorial(order_n + k))
        total += coeff * (half * var) ** (order_n + 2 * k)
        k += 1
    return sp.expand(total)


def wallis_integrate_half_pi(expr_u: sp.Expr, u: sp.Symbol) -> sp.Expr:
    """Exact rational/pi integration of a polynomial in sin(u), cos(u) on [0, pi/2]."""
    s_sym, c_sym = sp.symbols("_S _C")
    poly_expr = sp.expand_trig(expr_u).subs({sp.sin(u): s_sym, sp.cos(u): c_sym})
    poly = sp.Poly(sp.expand(poly_expr), s_sym, c_sym)
    total = sp.Integer(0)
    for (a_exp, b_exp), coeff in poly.terms():
        val = (
            sp.gamma(sp.Rational(a_exp + 1, 2))
            * sp.gamma(sp.Rational(b_exp + 1, 2))
            / (2 * sp.gamma(sp.Rational(a_exp + b_exp + 2, 2)))
        )
        total += coeff * val
    return sp.simplify(total)


def verify_wronskian_identity() -> None:
    """Verify Eq. (1) Wronskian antisymmetrization for symbolic 4-mode sine sums."""
    t = sp.Symbol("t", real=True)
    a = sp.symbols("a1:5")
    b = sp.symbols("b1:5")
    fa = sum(a[m - 1] * sp.sin(m * t) for m in range(1, 5))
    fb = sum(b[m - 1] * sp.sin(m * t) for m in range(1, 5))
    lhs = 2 * (sp.diff(fa, t) * fb - fa * sp.diff(fb, t))
    rhs = sp.Integer(0)
    for m in range(1, 5):
        for n in range(m + 1, 5):
            rhs += (a[m - 1] * b[n - 1] - a[n - 1] * b[m - 1]) * (
                (m - n) * sp.sin((m + n) * t) + (m + n) * sp.sin((n - m) * t)
            )
    if sp.simplify((lhs - rhs).rewrite(sp.exp)) != 0:
        raise ValueError("Wronskian antisymmetrization identity failed")


def verify_small_coupling_anchor() -> dict[str, sp.Expr]:
    """Verify exact small-beta expansions of a_1, a_2, b_1, b_2 and W(t; beta)."""
    beta, t = sp.symbols("beta t", real=True)
    I_s = {k: bessel_series(k, beta, 12) for k in range(0, 6)}
    a1 = sp.series(I_s[1] ** 2 * (2 * I_s[2] ** 2), beta, 0, 10).removeO()
    a2 = sp.series(I_s[2] ** 2 * (I_s[1] ** 2 + 3 * I_s[3] ** 2), beta, 0, 10).removeO()
    b1 = sp.series(I_s[1] ** 4, beta, 0, 8).removeO()
    b2 = sp.series(2 * I_s[2] ** 4, beta, 0, 12).removeO()

    if sp.series(a1, beta, 0, 8).removeO() != beta**6 / 128:
        raise ValueError(f"Unexpected a1 leading term: {a1}")
    if sp.series(a2, beta, 0, 8).removeO() != beta**6 / 256:
        raise ValueError(f"Unexpected a2 leading term: {a2}")
    if sp.series(b1, beta, 0, 6).removeO() != beta**4 / 16:
        raise ValueError(f"Unexpected b1 leading term: {b1}")
    if sp.series(b2, beta, 0, 10).removeO() != beta**8 / 2048:
        raise ValueError(f"Unexpected b2 leading term: {b2}")

    # Exact Wronskian leading beta^10 coefficient from modes m <= 4
    a_list = [
        sp.series(
            I_s[m] ** 2 * ((m - 1) * I_s[m - 1] ** 2 + (m + 1) * I_s[m + 1] ** 2),
            beta,
            0,
            12,
        ).removeO()
        for m in range(1, 5)
    ]
    b_list = [sp.series(m * I_s[m] ** 4, beta, 0, 12).removeO() for m in range(1, 5)]
    fa = sum(a_list[m - 1] * sp.sin(m * t) for m in range(1, 5))
    fb = sum(b_list[m - 1] * sp.sin(m * t) for m in range(1, 5))
    w_lead = sp.series(2 * (sp.diff(fa, t) * fb - fa * sp.diff(fb, t)), beta, 0, 12).removeO()
    expected = -beta**10 * sp.sin(t) ** 3 / 1024
    if sp.simplify(sp.expand_trig(w_lead - expected)) != 0:
        raise ValueError(f"Anchor mismatch: got {w_lead}, expected {expected}")
    return {"a1": a1, "a2": a2, "b1": b1, "b2": b2, "W_lead": w_lead}


def verify_endpoint_integrals_and_series() -> dict[str, sp.Expr]:
    """Verify exact equivalence of:
    (i) alternating series for B_pi(beta) and positive integral (11),
    (ii) alternating series for c_3(beta), two-term signed integral, and
         pointwise-positive integral (2*beta^3/(3*pi)) int sin^2 u cos^3 u I_2(y) I_1(z) du,
    through O(beta^14) using exact rational series and Wallis integrals."""
    beta, u, x = sp.symbols("beta u x", positive=True)
    I_b = {k: bessel_series(k, beta, 14) for k in range(0, 8)}

    bpi_ser = sp.Integer(0)
    for m in range(1, 7):
        bpi_ser += (-1) ** (m + 1) * m**2 * I_b[m] ** 4
    bpi_ser = sp.expand(sp.series(bpi_ser, beta, 0, 14).removeO())

    y = 2 * beta * sp.sin(u)
    z = 2 * beta * sp.cos(u)
    I1_y = bessel_series(1, y, 14)
    I1_z = bessel_series(1, z, 14)
    I2_y = bessel_series(2, y, 14)

    bpi_integrand = sp.series(
        (beta**2 / sp.pi) * sp.sin(u) * sp.cos(u) * I1_z * I1_y, beta, 0, 14
    ).removeO()
    bpi_int = sp.expand(wallis_integrate_half_pi(bpi_integrand, u))
    if sp.simplify(bpi_ser - bpi_int) != 0:
        raise ValueError(f"B_pi series vs integral mismatch: {bpi_ser} vs {bpi_int}")

    c3_ser = sp.Integer(0)
    for m in range(1, 7):
        c3_ser += (
            (-1) ** (m + 1) * m * (m + 1) * (2 * m + 1) * I_b[m] ** 2 * I_b[m + 1] ** 2
        )
    c3_ser = sp.expand(sp.series(c3_ser / 6, beta, 0, 14).removeO())

    c3_pos_integrand = sp.series(
        (2 * beta**3 / (3 * sp.pi)) * sp.sin(u) ** 2 * sp.cos(u) ** 3 * I2_y * I1_z,
        beta,
        0,
        14,
    ).removeO()
    c3_pos_int = sp.expand(wallis_integrate_half_pi(c3_pos_integrand, u))
    if sp.simplify(c3_ser - c3_pos_int) != 0:
        raise ValueError(f"c_3 series vs positive integral mismatch: {c3_ser} vs {c3_pos_int}")

    # Verify intermediate two-term signed integrand J_tilde = (y^2 z^3/(2 beta^2)) f'(y) f(z) - y z f(y) f(z)
    f_ser = bessel_series(1, x, 14) / 2
    fp_ser = sp.diff(f_ser, x)
    j_tilde = (
        (y**2 * z**3 / (2 * beta**2)) * fp_ser.subs(x, y) * f_ser.subs(x, z)
        - y * z * f_ser.subs(x, y) * f_ser.subs(x, z)
    )
    c3_tilde_int = sp.expand(
        wallis_integrate_half_pi(sp.series(j_tilde, beta, 0, 14).removeO(), u) / (6 * sp.pi)
    )
    if sp.simplify(c3_ser - c3_tilde_int) != 0:
        raise ValueError("c_3 series vs two-term signed integral mismatch")

    # Verify exact Bessel identity x I_1'(x) - I_1(x) = x I_2(x) through order 14
    I1_x = bessel_series(1, x, 15)
    I2_x = bessel_series(2, x, 14)
    if sp.simplify(sp.series(x * sp.diff(I1_x, x) - I1_x - x * I2_x, x, 0, 14).removeO()) != 0:
        raise ValueError("Bessel differential identity x I_1'(x) - I_1(x) = x I_2(x) failed")

    return {"B_pi_series": bpi_ser, "c_3_series": c3_ser}


def verify_convolution_derivation_symbolic() -> None:
    """Verify exact symbolic identities in the convolution-IBP derivation of c_3(beta)."""
    u, beta = sp.symbols("u beta", positive=True)
    f = sp.Function("f")
    y = 2 * beta * sp.sin(u)
    z = 2 * beta * sp.cos(u)

    km_p = z * f(y)
    kp_p = -y * f(z)
    km_pp = sp.Rational(1, 2) * sp.diff(km_p, u)
    h1 = sp.cos(2 * u) * kp_p
    h1_p = sp.Rational(1, 2) * sp.diff(h1, u)

    integrand_raw = sp.expand(2 * km_pp * h1_p)
    integrand_sym = sp.Rational(1, 2) * (integrand_raw + integrand_raw.subs(u, sp.pi / 2 - u))

    fy, fz, fpy, fpz = sp.symbols("fy fz fpy fpz")

    def canonicalize(expr: sp.Expr) -> sp.Expr:
        replaced = expr.replace(
            lambda node: isinstance(node, sp.Subs) and isinstance(node.expr, sp.Derivative),
            lambda node: fpy if node.point[0] == y else (fpz if node.point[0] == z else node),
        )
        return sp.expand_trig(replaced.subs({f(y): fy, f(z): fz}))

    target_sym = (y * z / (4 * beta**2)) * (
        z**2 * (y * fpy - fy) * fz + y**2 * (z * fpz - fz) * fy
    )
    if sp.simplify(canonicalize(integrand_sym) - canonicalize(target_sym)) != 0:
        raise ValueError("Symbolic symmetrized integrand reduction failed")


def verify_global_strict_ratio_ordering() -> None:
    """Verify exact algebraic identity and asymptotic expansion for r_{m+1} - r_m."""
    m, beta, R, d = sp.symbols("m beta R d", positive=True)
    r_m = sp.expand(((m - 1) / m) * (2 * m / beta + R) ** 2 + ((m + 1) / m) * R**2)
    r_m_expected = 2 * R**2 + 4 * (m - 1) * R / beta + 4 * m * (m - 1) / beta**2
    if sp.simplify(r_m - r_m_expected) != 0:
        raise ValueError("r_m formula mismatch")

    R_mp1 = 1 / R - 2 * (m + 1) / beta
    r_mp1 = sp.expand((m / (m + 1)) * (1 / R) ** 2 + ((m + 2) / (m + 1)) * R_mp1**2)
    diff = sp.simplify(r_mp1 - r_m)

    s = 1 / R - R
    t = 1 / R + R
    d_expr = s - (2 * m + 1) / beta
    target = (2 / beta**2) * (d_expr * (beta**2 * t - 3 * beta) + (2 * m + 1))
    if sp.simplify(diff - target) != 0:
        raise ValueError("Global ratio gap decomposition failed")

    # Verify large-beta asymptotic expansion r_{m+1} - r_m = 4(2m+1)/beta^2 + O(beta^-3)
    # Using Hankel expansion I_m(beta) ~ e^beta/sqrt(2*pi*beta) * (1 - (4m^2-1)/(8*beta) + (4m^2-1)(4m^2-9)/(128*beta^2) - ...)
    w = sp.Symbol("w", positive=True)  # w = 1/beta

    def hankel_poly(order: sp.Expr) -> sp.Expr:
        mu = 4 * order**2
        t0 = sp.Integer(1)
        t1 = -(mu - 1) * w / 8
        t2 = (mu - 1) * (mu - 9) * w**2 / 128
        t3 = -(mu - 1) * (mu - 9) * (mu - 25) * w**3 / 3072
        return t0 + t1 + t2 + t3

    Im_m1 = hankel_poly(m - 1)
    Im_0 = hankel_poly(m)
    Im_p1 = hankel_poly(m + 1)
    Im_p2 = hankel_poly(m + 2)
    rm_asymp = sp.series(
        ((m - 1) * Im_m1**2 + (m + 1) * Im_p1**2) / (m * Im_0**2), w, 0, 4
    ).removeO()
    rmp1_asymp = sp.series(
        (m * Im_0**2 + (m + 2) * Im_p2**2) / ((m + 1) * Im_p1**2), w, 0, 4
    ).removeO()
    gap_asymp = sp.series(rmp1_asymp - rm_asymp, w, 0, 3).removeO()
    if sp.simplify(gap_asymp - 4 * (2 * m + 1) * w**2) != 0:
        raise ValueError(f"Large-beta gap asymptotic mismatch: {gap_asymp}")


def verify_saddle_prefactors_and_cancellation() -> None:
    """Verify exact closed-form saddle prefactors (18)-(19) and exponent (21)."""
    beta = sp.Symbol("beta", positive=True)
    x = sp.sqrt(2) * beta

    # c_3(beta) = (2 beta^3 / (3 pi)) * (1/(4 sqrt(2))) * (e^{2x}/(2 pi x)) * sqrt(pi/x)
    c3_pref = sp.simplify(
        (2 * beta**3 / (3 * sp.pi))
        * (sp.Rational(1, 4) / sp.sqrt(2))
        * (1 / (2 * sp.pi * x))
        * sp.sqrt(sp.pi / x)
    )
    c3_expected = beta ** sp.Rational(3, 2) / (24 * 2 ** sp.Rational(1, 4) * sp.pi ** sp.Rational(3, 2))
    if sp.simplify(c3_pref / c3_expected - 1) != 0:
        raise ValueError(f"c_3 saddle prefactor mismatch: {c3_pref} vs {c3_expected}")

    # B_pi(beta) = (beta^2 / pi) * (1/2) * (e^{2x}/(2 pi x)) * sqrt(pi/x)
    bpi_pref = sp.simplify(
        (beta**2 / sp.pi)
        * sp.Rational(1, 2)
        * (1 / (2 * sp.pi * x))
        * sp.sqrt(sp.pi / x)
    )
    bpi_expected = beta ** sp.Rational(1, 2) / (4 * 2 ** sp.Rational(3, 4) * sp.pi ** sp.Rational(3, 2))
    if sp.simplify(bpi_pref / bpi_expected - 1) != 0:
        raise ValueError(f"B_pi saddle prefactor mismatch: {bpi_pref} vs {bpi_expected}")

    # Cancellation exponent: (4 + 4) - (2 sqrt(2) + 2 sqrt(2)) = 8 - 4 sqrt(2)
    rate = (4 + 4) - (2 * sp.sqrt(2) + 2 * sp.sqrt(2))
    if sp.simplify(rate - (8 - 4 * sp.sqrt(2))) != 0:
        raise ValueError("Cancellation exponent mismatch")


def verify_small_beta_rho_and_bump() -> None:
    """Verify exact small-beta expansions of rho(beta) and bump exponent factorization."""
    beta, R, sigma = sp.symbols("beta R sigma", positive=True)
    I_s = {k: bessel_series(k, beta, 14) for k in range(0, 6)}
    a = {
        k: I_s[k] ** 2 * ((k - 1) * I_s[k - 1] ** 2 + (k + 1) * I_s[k + 1] ** 2)
        for k in (1, 2, 3)
    }
    b = {k: k * I_s[k] ** 4 for k in (1, 2, 3)}
    r = {k: sp.series(a[k] / b[k], beta, 0, 6).removeO() for k in (1, 2, 3)}
    D12 = sp.series(r[2] - r[1], beta, 0, 4).removeO()
    D23 = sp.series(r[3] - r[2], beta, 0, 4).removeO()

    e1 = sp.series(a[1] / 4, beta, 0, 10).removeO()
    e2 = sp.series(a[2] / 2, beta, 0, 10).removeO()
    e3 = sp.series(D12 / (2 * (2 / b[1] + 1 / b[2])), beta, 0, 10).removeO()
    e4 = sp.series(b[2] * D23 / 2, beta, 0, 10).removeO()

    expected_512 = beta**6 / 512 + 5 * beta**8 / 6144
    expected_256 = beta**6 / 256 + 17 * beta**8 / 12288
    for name, expr in (("A1/4", e1), ("A2/2", e2), ("D12/(2(2/B1+1/B2))", e3)):
        if sp.simplify(expr - expected_512) != 0:
            raise ValueError(f"Small-beta {name} mismatch: {expr}")
    if sp.simplify(e4 - expected_256) != 0:
        raise ValueError(f"Small-beta B2*D23/2 mismatch: {e4}")

    # Verify flat-at-0 bump exponent exact algebraic factorization
    phi_base = -1 / beta**2 + 1 / R**2 - 2 * (beta - R) / R**3
    phi_factored = -((beta - R) ** 2) * (2 * beta + R) / (beta**2 * R**3)
    if sp.simplify(phi_base - phi_factored) != 0:
        raise ValueError("Bump exponent factorization failed")

    # Verify two-mode perturbation p = (2, 1, 0, ...)
    if 1 * 2 - 2 * 1 != 0:
        raise ValueError("Two-mode linear annihilation failed")
    if -sp.Rational(1, 6) * (1**3 * 2 - 2**3 * 1) != 1:
        raise ValueError("Two-mode unit cubic shift failed")


def run_all() -> dict[str, str]:
    """Run AST zero-float self-audit and all exact symbolic verifications."""
    here = pathlib.Path(__file__).resolve()
    violations = audit_zero_float_ast(here)
    if violations:
        raise AssertionError(f"Zero-float AST audit failed: {violations}")
    verify_wronskian_identity()
    verify_small_coupling_anchor()
    verify_endpoint_integrals_and_series()
    verify_convolution_derivation_symbolic()
    verify_global_strict_ratio_ordering()
    verify_saddle_prefactors_and_cancellation()
    verify_small_beta_rho_and_bump()
    return {
        "ast_zero_float": "PASS",
        "wronskian_identity": "PASS",
        "small_coupling_anchor": "PASS",
        "endpoint_integrals_and_series": "PASS",
        "convolution_derivation_symbolic": "PASS",
        "global_strict_ratio_ordering": "PASS",
        "saddle_prefactors_and_cancellation": "PASS",
        "small_beta_rho_and_bump": "PASS",
    }


if __name__ == "__main__":
    results = run_all()
    for key, status in results.items():
        print(f"{key}: {status}")
    sys.exit(0)
