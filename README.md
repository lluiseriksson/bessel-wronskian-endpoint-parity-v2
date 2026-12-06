# Endpoint Parity Loss in a Bessel Wronskian (v2)

Companion code, Lean 4.36.0 formalization, AST-audited zero-float SymPy verifier, diagnostic kill-test, and manuscript source for:

> **Endpoint Parity Loss in a Bessel Wronskian: Pointwise-Positive Endpoint Closure, Quantitative Ratio Ordering, and an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity**  
> Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
> AIRR Record: [`ARR-2026-3FHSR0Q6W49X38F6`](https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/) (v2)

## Repository Layout

- `lean/BesselWronskianParity.lean` & `lean/AuditAxioms.lean` — Standalone zero-Mathlib Lean 4.36.0 formalization (27 audited declarations, `0 sorry`, `0 warnings`, `0 native_decide`, `0 custom axioms`).
- `python/verify_zero_float.py` — AST-audited zero-float exact SymPy verifier.
- `tests/test_verify_zero_float.py` — Pytest suite (`pytest -W error`).
- `python/diagnostic_kill_test.py` — Separated 180-decimal `mpmath` diagnostic harness (with explicit `RuntimeError` checks, `python -O` parity, and `--self-test-mutations`).
- `python/make_figures.py` — Vector PDF figure generator (`figures/fig1_parity_loss.pdf`, `figures/fig2_integrands_and_bump.pdf`).
- `paper/paper.tex` & `paper/references.bib` — Complete v2 manuscript source.

## Reproducibility

```bash
# 1. Standalone Lean 4.36.0 build and axiom audit (zero Mathlib)
cd lean
lean -DwarningAsError=true -o BesselWronskianParity.olean BesselWronskianParity.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. AST-audited zero-float symbolic verifier
cd ..
pytest -W error -v

# 3. Separated 180-decimal diagnostic kill-test (including mutation self-test)
python -O python/diagnostic_kill_test.py --self-test-mutations
python python/diagnostic_kill_test.py
```

## License

- Code, Lean formalization, and scripts: [MIT License](LICENSE)
- Manuscript: CC-BY-4.0
- Metadata and diagnostic data: CC0-1.0
