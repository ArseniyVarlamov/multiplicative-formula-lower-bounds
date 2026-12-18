# Superlinear Multiplicative Formula Lower Bounds and Formula-vs-DAG Separations over F_2

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25396344.svg)](https://doi.org/10.5281/zenodo.25396344)

This repository contains the compiled preprint (`paper/main.pdf`, source in `paper/main.tex`) and the minimal self-contained Lean 4 formalization (`lean/CircuitDiffFourier/`) proving the first unconditional superlinear lower bound on multiplicative formula complexity `L^(f)` (`B_2-Formula o XOR` with free arbitrary affine leaves and free internal XOR gates at every depth) together with an unconditional `Omega(sqrt(log n))` formula-vs-DAG separation on elementary symmetric polynomials `e_{2^m}`.

Author: Arseniy Varlamov (Central University, `arceniyvarlamov@gmail.com`)
Zenodo DOI (latest version): https://doi.org/10.5281/zenodo.25396344 (v1.0.1: https://doi.org/10.5281/zenodo.25396345)

## Summary of Verified Results

1. Three-way model equivalence (`FormulaModelEquivalence.b2XorFormula_sharedMultFormula_equiv`, `fanOutOne_circuit_to_sharedFormula`, `sharedFormula_to_fanOutOne_circuit`). Exact equality on multiplicative gate count between `B_2-Formula o XOR`, `SharedMultFormula`, and fan-out-1 `{AND, XOR, 1}`-circuits, and factor-2 tightness on total gate and leaf counts.
2. Exact linear upper bound for inner product (`FormulaModelEquivalence.innerProduct_formula_multSize_le`). `L^(IP_{2m}) <= m`, separating `B_2-Formula o XOR` from Tal's `U_2-Formula o XOR` (STOC 2017), where `IP_{2m}` requires `Omega(m^2 / log^2 m)` leaves.
3. Log-free Pure Binary Entropy degree-codimension bound (`PureBinaryEntropyAndMooreDet.universal_pure_binary_sqrt_log_deg_codim`). For every rational `alpha > 0` and every multiplicative formula `F` over `F_2^n`, there is an affine subspace of codimension at most `alpha |F|` on which `deg(F) < R_bin(alpha) = 2^{O(1/alpha^2)}`.
4. Superlinear multiplicative formula lower bound and formula-vs-DAG separation (`PureBinaryEntropyAndMooreDet.shared_formula_elemSymm_sqrt_log_no_loglog`, `FormulaModelEquivalence.b2XorFormula_elemSymm_sqrt_log_no_loglog`, `HeavyLightSqrtLogAndPfaffian.fullAdderTree_elemSymm_upper_bound`). For `2^m` in `(n/8, n/4]`, `L^(e_{2^m}) = Omega(n sqrt(log n))`, whereas an explicit carry-save full-adder DAG computes `e_{2^m}` with `C^(e_{2^m}) <= n - 1` at depth `m`.
5. Minimax barrier and DAG extensions (`PureBinaryEntropyAndMooreDet.tdMinimaxCost_inv_logR_lower_bound`, `k_shared_gate_dag_sqrt_log_no_loglog`, `SparseDAGAndBoundedMultiParent.sparseDAG1_elemSymm_pow2_explicit_n2`, `decoupled_k_multiparent_elemSymm_omega_n2_div_k`). Proves an `R(alpha) >= 2^{Omega(1/alpha)}` barrier on variable-disjoint trees `T_d`, refutes sublinear degree-codimension on general DAGs, and gives `Omega((n / 2^k) sqrt(log n))` for out-degree `k`-shared DAGs and `Omega(n^2 / (k + 1))` for in-degree `k`-multi-parent DAGs (`Omega(n^2)` for `SparseDAG(1)`).

## Repository Layout

- `paper/main.pdf`, `paper/main.tex`: 18-page preprint with complete human-readable proofs and theorem-to-Lean traceability table.
- `lean/CircuitDiffFourier/`: minimal 17-module Lean 4.33.1 + Mathlib formalization covering all 22 paper theorems.
- `lean/VerifyAxioms.lean`: prints exact axiom dependencies of all 22 paper theorems.
- `scripts/verify.sh`: end-to-end verification script (zero-`sorry` audit, `lake build`, and automated axiom check).
- `submission/ECCC_SUBMISSION.md`: ECCC submission metadata.

## Reproducing Verification

Requires Lean 4.33.1 via `elan` (configured automatically by `lean/lean-toolchain`).

```bash
cd lean
lake exe cache get
cd ..
bash scripts/verify.sh
```

Every audited theorem compiles with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and depends strictly on `[propext, Classical.choice, Quot.sound]`.

## License

MIT License. See `LICENSE`.
