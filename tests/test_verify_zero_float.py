"""Pytest verification suite for ARR-2026-3FHSR0Q6W49X38F6 (v2).

Runs cleanly under `pytest -W error` with zero warnings and zero floating-point
arithmetic inside the exact symbolic verifier.
"""

from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    target = ROOT / "python" / "verify_zero_float.py"
    violations = vzf.audit_zero_float_ast(target)
    if violations:
        raise AssertionError(f"AST zero-float violations found: {violations}")


def test_wronskian_identity() -> None:
    vzf.verify_wronskian_identity()


def test_small_coupling_anchor() -> None:
    res = vzf.verify_small_coupling_anchor()
    if "W_lead" not in res:
        raise AssertionError("Missing W_lead result")


def test_endpoint_integrals_and_series() -> None:
    res = vzf.verify_endpoint_integrals_and_series()
    if "c_3_series" not in res or "B_pi_series" not in res:
        raise AssertionError("Missing endpoint series results")


def test_convolution_derivation_symbolic() -> None:
    vzf.verify_convolution_derivation_symbolic()


def test_global_strict_ratio_ordering() -> None:
    vzf.verify_global_strict_ratio_ordering()


def test_saddle_prefactors_and_cancellation() -> None:
    vzf.verify_saddle_prefactors_and_cancellation()


def test_small_beta_rho_and_bump() -> None:
    vzf.verify_small_beta_rho_and_bump()


def test_lean_source_hygiene() -> None:
    lean_file = ROOT / "lean" / "BesselWronskianParity.lean"
    text = lean_file.read_text(encoding="utf-8")
    for forbidden in ("sorry", "axiom ", "native_decide", "admit"):
        if forbidden in text:
            raise AssertionError(f"Forbidden token {forbidden!r} found in Lean formalization")
