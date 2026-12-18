import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CircuitDiffFourier.SuperlinearSharedFormulaOmegaNBounds
import CircuitDiffFourier.ExteriorFourFormAndExactFormulaBounds

/-!
# Track 15 Module 32: Heavy-Light Spine `Ω(n · √(log n / log log n))` Exponent Boost, 6-Line Pfaffian Theorem for `e_{2m}`, Unconditional Superlinear Formula-vs-DAG Separation, & `k`-Shared-Gate DAG Lifting

This module machine-verifies (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `maxHeartbeats` overrides,
0 compiler warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only) the complete
Wave 12 Strike A breakthroughs:

1. **Part 1 — 4-Line Additive `spineDeg`, Heavy-Light Spine Theorem A (`heavy_light_const_forcing`),
   Static-OrigBal Phase `t.2` + Multi-Scale Bootstrap Theorem B (`universal_sqrt_log_deg_codim`),
   Upgraded `4n / 10n / 20n` Milestones, & Unconditional `Ω(n · √(log n / log log n))` Lower Bounds:**
   - Defines additive `spineDeg M₀ F` on `OpenFormula U` and proves `spineDeg_bound` in 4 lines.
   - Defines Heavy-Light Spine `hlBadS` / `hlBadA` and exact rational rate recurrences `hlRateS` /
     `hlRateA` (zero cross-stage delegation, zero `bad` monotonicity needed), proving Heavy-Light
     Theorem A (`heavy_light_const_forcing` & `heavy_light_auxA_const_forcing`) and closed-form
     1-stage reciprocal contraction (`hlRateS_le_two_theta_explicit`) slashing per-round degree bits
     from `O(θ⁻² log(1/θ))` down to `O(θ⁻¹ log(1/θ))`.
   - Proves the 3-line Static-OrigBal Phase `t.2` (`hl_phase_t2_shrinkage`, zero step/depth counters)
     + Dyadic Multi-Scale Bootstrap (`universal_sqrt_log_deg_codim` — ZERO additive constant, ALL
     finite `s ≥ 0`, EVERY rational `α > 0`), slashing `log₂ R_hl(α)` to `O(α⁻² log(1/α))` and
     certifying concrete upgraded `4n`, `10n`, and `20n` milestones.
   - Upgrades Module 31's `Ω(n · (log n)^{1/3} / (log log n)^{2/3})` unconditionally to
     `Ω(n · √(log n / log log n))` on BOTH primes (`prime_n_shared_formula_sqrt_log_over_loglog`)
     AND all integers `n` (`all_n_shared_formula_sqrt_log_over_loglog`).

2. **Part 2 — 6-Line Pfaffian Theorem for Elementary Symmetric Polynomials `e_{2m}`, Exact `≤ n - 1`
   Full-Adder Tree DAG at Minimum Depth `k`, DAG Sublinear Refutation, & Unconditional Superlinear
   Formula-vs-DAG Separation on `e_{2^k}`:**
   - Defines `elemSymm n d` and `pfaffianMod2`, proves `iterDirDeriv_elemSymm_eq_pfaffianMod2` on
     `V₀ = V ∩ 1^⊥`, and combines with Module 29's `f2_alternating_matrix_dickson_decomp` to prove
     `elemSymm_even_affDegCodim_ge_half_sub`: `n - 2 * m ≤ 2 * affDegCodim (elemSymm n (2 * m)) (2 * m)`
     for ALL `n` and `m ≥ 1`.
   - Proves Lucas's Theorem mod 2 (`elemSymm_two_pow_eq_hammingWeight_div_two_pow`) and explicitly
     constructs the Standard Full-Adder Tree `AndXorCircuit (Fin n → F2) (n - 1)` computing
     `elemSymm n (2 ^ k)` at exact minimum multiplicative depth `k` (`fullAdderTree_elemSymm_upper_bound`),
     yielding BOTH:
     - `dag_sublinear_degCodim_refuted_at_min_depth` (refuting `affDegCodim(C, R) ≤ α * s(C)` for
       EVERY `α < 1/2` and EVERY `R` on general `{∧, ⊕, 1}` DAGs even at exact min depth `k = log₂ R`),
     - `unconditional_superlinear_formula_vs_dag_separation_on_elemSymm` (for ALL integers `n ≥ N_sep`,
       zero primality, zero Bertrand padding: `L^AND_DAG(e_{2^k}) ≤ n - 1` at depth `k` vs.
       `L^AND_Formula(e_{2^k}) ≥ c_sep * n * √(log n / log log n)`!).

3. **Part 3 — Positive Lifting of `Ω(n · √(log n / log log n))` to `k`-Shared-Gate Arbitrary-Fan-Out
   `{∧, ⊕, 1}` DAGs (`reuse(C) ≤ k`, `B = ∞`):**
   - Defines `KSharedGateDAG U k` (allowing arbitrary unbounded fan-out `B = ∞` on `k` shared AND
     gates) and proves via exact Boolean indicator decomposition over `{0, 1}^k` that for EVERY `α > 0`:
     `affDegCodim C.eval (2 ^ k * R_hl (α / 2 ^ (k + 1))) ≤ α * C.andSize`
     (`k_shared_gate_dag_degCodim_bound`),
   - Deduces `k_shared_gate_dag_superlinear_omega_n`: `Ω((n / 2^k) · √(log n / log log n)) = ω(n)`
     all the way up to `k ≤ (1/2 - δ) log₂ log n` arbitrary-fan-out shared AND gates (and for every
     fixed `k : ℕ`).
-/

namespace HeavyLightSqrtLogAndPfaffian

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre
  SuperThreeHalvesMC CutSinkAndReadOnce SharedFormulaAndTwoCNF
  ThreeMinusEpsSharedFormula SuperThreeNSharedFormula
  ExteriorFourFormAndExactFormula SuperlinearSharedFormulaOmegaN

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ============================================================================
    PART 1A: 4-LINE ADDITIVE `spineDeg` & `spineDeg_bound`
    ============================================================================ -/

section Part1A_SpineDeg

universe u

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- **Additive Spine Degree `spineDeg M₀ F`:**
Replaces Wave 11's exponential `2 ^ openDepth * M₀` with an exact additive degree upper bound
along unbalanced spines (`spineDeg M₀ (.mul .opened A B) = spineDeg M₀ A + spineDeg M₀ B`). -/
def spineDeg (M₀ : ℕ) : OpenFormula U → ℕ
  | .aff _ _ => 1
  | .xor A B => max (spineDeg M₀ A) (spineDeg M₀ B)
  | .mul .none _ _ => M₀
  | .mul .opened A B => spineDeg M₀ A + spineDeg M₀ B

lemma spineDeg_pos {M₀ : ℕ} (hM₀ : 1 ≤ M₀) (F : OpenFormula U) :
    1 ≤ spineDeg M₀ F := by
  induction F with
  | aff _ _ => exact le_rfl
  | xor _ _ ihA _ => exact le_trans ihA (le_max_left _ _)
  | mul tag _ _ ihA _ =>
    cases tag with
    | none => exact hM₀
    | opened => simp only [spineDeg]; omega

lemma spineDeg_mono_cap {L₁ L₂ : ℕ} (hle : L₁ ≤ L₂) (F : OpenFormula U) :
    spineDeg L₁ F ≤ spineDeg L₂ F := by
  induction F with
  | aff _ _ => exact le_rfl
  | xor _ _ ihA ihB => exact max_le_max ihA ihB
  | mul tag _ _ ihA ihB =>
    cases tag with
    | none => exact hle
    | opened => exact Nat.add_le_add ihA ihB

lemma spineDeg_le_mul_spineDeg_one {L : ℕ} (hL : 1 ≤ L) (F : OpenFormula U) :
    spineDeg L F ≤ L * spineDeg 1 F := by
  induction F with
  | aff _ _ => simpa [spineDeg] using hL
  | xor A B ihA ihB =>
    simp only [spineDeg]
    exact max_le (le_trans ihA (Nat.mul_le_mul_left L (le_max_left _ _)))
      (le_trans ihB (Nat.mul_le_mul_left L (le_max_right _ _)))
  | mul tag A B ihA ihB =>
    cases tag with
    | none => simp [spineDeg]
    | opened =>
      simp only [spineDeg]
      calc spineDeg L A + spineDeg L B
          ≤ L * spineDeg 1 A + L * spineDeg 1 B := Nat.add_le_add ihA ihB
        _ = L * (spineDeg 1 A + spineDeg 1 B) := by ring

lemma spineDeg_eq_one_of_noOpened {F : OpenFormula U} (hno : F.NoOpened) :
    spineDeg 1 F = 1 := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [spineDeg, ihA hno.1, ihB hno.2]
  | mul tag _ _ _ _ =>
    cases tag with
    | none => rfl
    | opened => exact False.elim hno

lemma spineDeg_le_of_noOpened {M₀ : ℕ} (hM₀ : 1 ≤ M₀) {F : OpenFormula U} (hno : F.NoOpened) :
    spineDeg M₀ F ≤ M₀ := by
  have h1 := spineDeg_le_mul_spineDeg_one hM₀ F
  rw [spineDeg_eq_one_of_noOpened hno, mul_one] at h1
  exact h1

@[simp] lemma spineDeg_restrictSub (M₀ : ℕ) (a : U) (W : Submodule F2 U) (F : OpenFormula U) :
    spineDeg M₀ (F.restrictSub a W) = spineDeg M₀ F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [OpenFormula.restrictSub, spineDeg, ihA, ihB]
  | mul tag _ _ ihA ihB => cases tag <;> simp [OpenFormula.restrictSub, spineDeg, ihA, ihB]

@[simp] lemma spineDeg_mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (M₀ : ℕ) (φ : Y →ₗ[F2] X) (F : OpenFormula X) :
    spineDeg M₀ (F.mapLin φ) = spineDeg M₀ F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [OpenFormula.mapLin, spineDeg, ihA, ihB]
  | mul tag _ _ ihA ihB => cases tag <;> simp [OpenFormula.mapLin, spineDeg, ihA, ihB]

lemma simplifyConst_spineDeg_le {M₀ : ℕ} (hM₀ : 1 ≤ M₀) {F : OpenFormula U}
    (hno : F.NoOpenedInsideNone) :
    spineDeg M₀ F.simplifyConst ≤ spineDeg M₀ F := by
  classical
  induction F with
  | aff _ _ => unfold OpenFormula.simplifyConst; split_ifs <;> simp [spineDeg]
  | xor _ _ ihA ihB => exact max_le_max (ihA hno.1) (ihB hno.2)
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      exact spineDeg_le_of_noOpened hM₀ (OpenFormula.simplifyConst_noOpened hno)
    | opened =>
      have hA := ihA hno.1
      have hB := ihB hno.2
      have hA1 := spineDeg_pos hM₀ A
      have hB1 := spineDeg_pos hM₀ B
      unfold OpenFormula.simplifyConst; dsimp only
      split_ifs <;> simp only [spineDeg] <;> omega

lemma plug_spineDeg_replace_aff {M₀ : ℕ} (hM₀ : 1 ≤ M₀) {C : OpenCtx U} (hC : C.OnlyOpenedAbove)
    (H : OpenFormula U) (b : F2) :
    spineDeg M₀ (C.plug (.aff 0 b)) ≤ spineDeg M₀ (C.plug H) := by
  induction C with
  | hole => exact spineDeg_pos hM₀ H
  | xorL _ _ ih => exact max_le_max (ih hC) le_rfl
  | xorR _ _ ih => exact max_le_max le_rfl (ih hC)
  | mulL tag _ _ ih =>
    cases tag with
    | none => exact False.elim hC
    | opened => exact Nat.add_le_add_right (ih hC) _
  | mulR tag _ _ ih =>
    cases tag with
    | none => exact False.elim hC
    | opened => exact Nat.add_le_add_left (ih hC) _

/-- **4-Line Additive Spine Degree Bound (`spineDeg_bound`):**
If every maximal `.none` gate `G` of `F : OpenFormula U` has `G.andSize < M₀` (`1 ≤ M₀`), then
`F.eval` has `𝔽₂`-degree `≤ spineDeg M₀ F` (ZERO black boxes!). -/
theorem spineDeg_bound {M₀ : ℕ} (_hM₀ : 1 ≤ M₀) {F : OpenFormula U}
    (hsmall : F.AllMaxUnmarkedLt M₀) :
    IsSumOfAffineProducts (spineDeg M₀ F) F.eval := by
  induction F with
  | aff L c => exact IsSumOfAffineProducts.of_affine le_rfl L c
  | xor A B ihA ihB =>
    exact ((ihA hsmall.1).mono (le_max_left _ _)).add ((ihB hsmall.2).mono (le_max_right _ _))
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      refine (SharedMultFormula.mul A.toShared B.toShared).eval_isSumOfAffineProducts.mono ?_
      change A.andSize + B.andSize + 1 + 1 ≤ M₀
      simp only [OpenFormula.AllMaxUnmarkedLt] at hsmall; omega
    | opened => exact (ihA hsmall.1).mul (ihB hsmall.2)

/-- General leaf-degree version of `spineDeg_bound`: if every maximal `.none` gate `G` of `F`
satisfies `IsSumOfAffineProducts L_cap G.eval`, then `IsSumOfAffineProducts (spineDeg L_cap F) F.eval`. -/
theorem spineDeg_bound_of_allMaxNone_deg {L_cap : ℕ} {F : OpenFormula U}
    (hleaf : F.AllMaxNone (fun A B =>
      IsSumOfAffineProducts L_cap (fun x : U => A.eval x * B.eval x))) :
    IsSumOfAffineProducts (spineDeg L_cap F) F.eval := by
  induction F with
  | aff L c => exact IsSumOfAffineProducts.of_affine le_rfl L c
  | xor A B ihA ihB =>
    exact ((ihA hleaf.1).mono (le_max_left _ _)).add ((ihB hleaf.2).mono (le_max_right _ _))
  | mul tag A B ihA ihB =>
    cases tag with
    | none => exact hleaf
    | opened => exact (ihA hleaf.1).mul (ihB hleaf.2)

end Part1A_SpineDeg

/-! ============================================================================
    PART 1B: HEAVY-LIGHT SPINE `hlBadS` / `hlBadA`, EXACT RATIONAL RATES
             `hlRateS` / `hlRateA`, AND HEAVY-LIGHT THEOREM A
             (`heavy_light_const_forcing` & `heavy_light_auxA_const_forcing`)
    ============================================================================ -/

section Part1B_HeavyLightTheoremA

universe u

/-- Stage schedule `(H_A m, H_B m)` for Heavy-Light Spine recursion (`H_B 1 = H₁`, and for `m ≥ 2`,
`H_A m` is the A-spine depth and `H_B m` is the B-spine depth). -/
structure HLSchedule where
  H_A : ℕ → ℕ
  H_B : ℕ → ℕ

/-- Auxiliary A-spine bad-gate counter `hlBadAStep` (100% structural recursion on `F`). -/
def hlBadAStep {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (prevBad : SharedMultFormula U → ℕ) :
    SharedMultFormula U → ℕ → ℕ
  | .aff _ _, _ => 0
  | .xor F₁ F₂, h => hlBadAStep M₀ θ prevBad F₁ h + hlBadAStep M₀ θ prevBad F₂ h
  | .mul A B, 0 => prevBad (.mul A B)
  | .mul A B, h + 1 =>
    let sA := A.andSize
    let sB := B.andSize
    let sG := sA + sB + 1
    if sG < M₀ then sG
    else if ((min sA sB + 1 : ℕ) : ℚ) ≤ θ * (sG : ℚ) then
      if sA ≤ sB then hlBadAStep M₀ θ prevBad B (h + 1)
      else hlBadAStep M₀ θ prevBad A (h + 1)
    else
      if sA ≤ sB then prevBad A + hlBadAStep M₀ θ prevBad B h
      else prevBad B + hlBadAStep M₀ θ prevBad A h

/-- Main S-spine bad-gate counter `hlBadSStep` (100% structural recursion on `F`). -/
def hlBadSStep {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (prevBad aBad : SharedMultFormula U → ℕ) :
    SharedMultFormula U → ℕ → ℕ
  | .aff _ _, _ => 0
  | .xor F₁ F₂, h => hlBadSStep M₀ θ prevBad aBad F₁ h + hlBadSStep M₀ θ prevBad aBad F₂ h
  | .mul A B, h =>
    let sA := A.andSize
    let sB := B.andSize
    let sG := sA + sB + 1
    if sG < M₀ then sG
    else if ((min sA sB + 1 : ℕ) : ℚ) ≤ θ * (sG : ℚ) then
      if sA ≤ sB then hlBadSStep M₀ θ prevBad aBad B h
      else hlBadSStep M₀ θ prevBad aBad A h
    else
      match h with
      | 0 => if sA ≤ sB then aBad A + prevBad B else aBad B + prevBad A
      | h' + 1 =>
        if sA ≤ sB then aBad A + hlBadSStep M₀ θ prevBad aBad B h'
        else aBad B + hlBadSStep M₀ θ prevBad aBad A h'

/-- **Heavy-Light Spine Main Bad-Gate Counter `hlBadS M₀ θ sch m h F`:**
- Stage `0`: `0`,
- Stage `1`: heavy-spine descent along `lg` for `h` steps (`prevBad = aBad = 0`),
- Stage `m + 2`: balanced gates split into `hlBadA (m + 2) (H_A (m + 2)) sm` and
  `hlBadS (m + 2) (h - 1) lg` (or `hlBadS (m + 1) (H_B (m + 1)) lg` at `h = 0`). -/
def hlBadS {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) : ℕ → ℕ → SharedMultFormula U → ℕ
  | 0, _, _ => 0
  | 1, h, F => hlBadSStep M₀ θ (fun _ => 0) (fun _ => 0) F h
  | m + 2, h, F =>
    let prevBad := hlBadS M₀ θ sch (m + 1) (sch.H_B (m + 1))
    let aBad := fun G => hlBadAStep M₀ θ prevBad G (sch.H_A (m + 2))
    hlBadSStep M₀ θ prevBad aBad F h

/-- **Heavy-Light Spine Auxiliary A-Spine Bad-Gate Counter `hlBadA M₀ θ sch m h F`** (for `m ≥ 2`). -/
def hlBadA {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) (F : SharedMultFormula U) : ℕ :=
  match m with
  | 0 => 0
  | 1 => 0
  | m' + 2 => hlBadAStep M₀ θ (hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1))) F h

lemma hlBadAStep_zero {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (prevBad : SharedMultFormula U → ℕ)
    (haff : ∀ L c, prevBad (.aff L c) = 0)
    (hxor : ∀ F₁ F₂, prevBad (.xor F₁ F₂) = prevBad F₁ + prevBad F₂)
    (F : SharedMultFormula U) :
    hlBadAStep M₀ θ prevBad F 0 = prevBad F := by
  induction F with
  | aff L c => exact (haff L c).symm
  | xor F₁ F₂ ih₁ ih₂ => simp [hlBadAStep, hxor, ih₁, ih₂]
  | mul _ _ _ _ => rfl

@[simp] lemma hlBadS_aff {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) (L : U →ₗ[F2] F2) (c : F2) :
    hlBadS M₀ θ sch m h (.aff L c) = 0 := by
  cases m with
  | zero => rfl
  | succ m' => cases m' <;> rfl

lemma hlBadS_xor {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) (F₁ F₂ : SharedMultFormula U) :
    hlBadS M₀ θ sch m h (.xor F₁ F₂) = hlBadS M₀ θ sch m h F₁ + hlBadS M₀ θ sch m h F₂ := by
  cases m with
  | zero => simp [hlBadS]
  | succ m' => cases m' <;> rfl

@[simp] lemma hlBadA_aff {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) (L : U →ₗ[F2] F2) (c : F2) :
    hlBadA M₀ θ sch m h (.aff L c) = 0 := by
  cases m with
  | zero => rfl
  | succ m' => cases m' <;> rfl

lemma hlBadA_xor {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) (F₁ F₂ : SharedMultFormula U) :
    hlBadA M₀ θ sch m h (.xor F₁ F₂) = hlBadA M₀ θ sch m h F₁ + hlBadA M₀ θ sch m h F₂ := by
  cases m with
  | zero => simp [hlBadA]
  | succ m' => cases m' <;> simp [hlBadA, hlBadAStep]

lemma hlBadA_zero {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m : ℕ) (F : SharedMultFormula U) :
    hlBadA M₀ θ sch (m + 2) 0 F = hlBadS M₀ θ sch (m + 1) (sch.H_B (m + 1)) F :=
  hlBadAStep_zero M₀ θ _ (hlBadS_aff M₀ θ sch _ _) (hlBadS_xor M₀ θ sch _ _) F

lemma hlBadS_succ_mul_small {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m' h : ℕ) (A B : SharedMultFormula U)
    (hsm : A.andSize + B.andSize + 1 < M₀) :
    hlBadS M₀ θ sch (m' + 1) h (.mul A B) = A.andSize + B.andSize + 1 := by
  cases m' <;> simp [hlBadS, hlBadSStep, hsm]

lemma hlBadS_succ_mul_unbal {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m' h : ℕ) (A B : SharedMultFormula U)
    (hbig : M₀ ≤ A.andSize + B.andSize + 1)
    (hunb : ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ)) :
    hlBadS M₀ θ sch (m' + 1) h (.mul A B) =
      hlBadS M₀ θ sch (m' + 1) h (if A.andSize ≤ B.andSize then B else A) := by
  have hnot : ¬ A.andSize + B.andSize + 1 < M₀ := by omega
  cases m' with
  | zero =>
    change hlBadSStep M₀ θ (fun _ => 0) (fun _ => 0) (.mul A B) h =
      hlBadSStep M₀ θ (fun _ => 0) (fun _ => 0) (if A.andSize ≤ B.andSize then B else A) h
    conv_lhs => unfold hlBadSStep
    dsimp only; rw [if_neg hnot, if_pos hunb]
    by_cases hle : A.andSize ≤ B.andSize <;> simp only [hle, ↓reduceIte]
  | succ m'' =>
    let pB : SharedMultFormula U → ℕ := hlBadS M₀ θ sch (m'' + 1) (sch.H_B (m'' + 1))
    let aB : SharedMultFormula U → ℕ := fun G => hlBadAStep M₀ θ pB G (sch.H_A (m'' + 2))
    change hlBadSStep M₀ θ pB aB (.mul A B) h =
      hlBadSStep M₀ θ pB aB (if A.andSize ≤ B.andSize then B else A) h
    conv_lhs => unfold hlBadSStep
    dsimp only; rw [if_neg hnot, if_pos hunb]
    by_cases hle : A.andSize ≤ B.andSize <;> simp only [hle, ↓reduceIte]

lemma hlBadA_succ_mul_small {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m' h' : ℕ) (A B : SharedMultFormula U)
    (hsm : A.andSize + B.andSize + 1 < M₀) :
    hlBadA M₀ θ sch (m' + 2) (h' + 1) (.mul A B) = A.andSize + B.andSize + 1 := by
  simp [hlBadA, hlBadAStep, hsm]

lemma hlBadA_succ_mul_unbal {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m' h' : ℕ) (A B : SharedMultFormula U)
    (hbig : M₀ ≤ A.andSize + B.andSize + 1)
    (hunb : ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ)) :
    hlBadA M₀ θ sch (m' + 2) (h' + 1) (.mul A B) =
      hlBadA M₀ θ sch (m' + 2) (h' + 1) (if A.andSize ≤ B.andSize then B else A) := by
  have hnot : ¬ A.andSize + B.andSize + 1 < M₀ := by omega
  let pB : SharedMultFormula U → ℕ := hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1))
  change hlBadAStep M₀ θ pB (.mul A B) (h' + 1) =
    hlBadAStep M₀ θ pB (if A.andSize ≤ B.andSize then B else A) (h' + 1)
  conv_lhs => unfold hlBadAStep
  dsimp only; rw [if_neg hnot, if_pos hunb]
  by_cases hle : A.andSize ≤ B.andSize <;> simp only [hle, ↓reduceIte]

lemma hlBadA_succ_mul_bal {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m' h' : ℕ) (A B : SharedMultFormula U)
    (hbig : M₀ ≤ A.andSize + B.andSize + 1)
    (hbal : ¬ ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ)) :
    hlBadA M₀ θ sch (m' + 2) (h' + 1) (.mul A B) =
      hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) (if A.andSize ≤ B.andSize then A else B) +
      hlBadA M₀ θ sch (m' + 2) h' (if A.andSize ≤ B.andSize then B else A) := by
  have hnot : ¬ A.andSize + B.andSize + 1 < M₀ := by omega
  let pB : SharedMultFormula U → ℕ := hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1))
  change hlBadAStep M₀ θ pB (.mul A B) (h' + 1) =
    pB (if A.andSize ≤ B.andSize then A else B) +
    hlBadAStep M₀ θ pB (if A.andSize ≤ B.andSize then B else A) h'
  conv_lhs => unfold hlBadAStep
  dsimp only; rw [if_neg hnot, if_neg hbal]
  by_cases hle : A.andSize ≤ B.andSize <;> simp only [hle, ↓reduceIte]

lemma hlBadS_one_mul_bal_succ {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (h' : ℕ) (A B : SharedMultFormula U)
    (hbig : M₀ ≤ A.andSize + B.andSize + 1)
    (hbal : ¬ ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ)) :
    hlBadS M₀ θ sch 1 (h' + 1) (.mul A B) =
      hlBadS M₀ θ sch 1 h' (if A.andSize ≤ B.andSize then B else A) := by
  have hnot : ¬ A.andSize + B.andSize + 1 < M₀ := by omega
  change hlBadSStep M₀ θ (fun _ => 0) (fun _ => 0) (.mul A B) (h' + 1) =
    hlBadSStep M₀ θ (fun _ => 0) (fun _ => 0) (if A.andSize ≤ B.andSize then B else A) h'
  conv_lhs => unfold hlBadSStep
  dsimp only; rw [if_neg hnot, if_neg hbal]
  by_cases hle : A.andSize ≤ B.andSize <;> simp only [hle, ↓reduceIte, zero_add]

lemma hlBadS_ge2_mul_bal_zero {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m'' : ℕ) (A B : SharedMultFormula U)
    (hbig : M₀ ≤ A.andSize + B.andSize + 1)
    (hbal : ¬ ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ)) :
    hlBadS M₀ θ sch (m'' + 2) 0 (.mul A B) =
      hlBadA M₀ θ sch (m'' + 2) (sch.H_A (m'' + 2)) (if A.andSize ≤ B.andSize then A else B) +
      hlBadS M₀ θ sch (m'' + 1) (sch.H_B (m'' + 1)) (if A.andSize ≤ B.andSize then B else A) := by
  have hnot : ¬ A.andSize + B.andSize + 1 < M₀ := by omega
  let pB : SharedMultFormula U → ℕ := hlBadS M₀ θ sch (m'' + 1) (sch.H_B (m'' + 1))
  let aB : SharedMultFormula U → ℕ := fun G => hlBadAStep M₀ θ pB G (sch.H_A (m'' + 2))
  change hlBadSStep M₀ θ pB aB (.mul A B) 0 =
    aB (if A.andSize ≤ B.andSize then A else B) + pB (if A.andSize ≤ B.andSize then B else A)
  conv_lhs => unfold hlBadSStep
  dsimp only; rw [if_neg hnot, if_neg hbal]
  by_cases hle : A.andSize ≤ B.andSize <;> simp only [hle, ↓reduceIte]

lemma hlBadS_ge2_mul_bal_succ {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m'' h' : ℕ) (A B : SharedMultFormula U)
    (hbig : M₀ ≤ A.andSize + B.andSize + 1)
    (hbal : ¬ ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ)) :
    hlBadS M₀ θ sch (m'' + 2) (h' + 1) (.mul A B) =
      hlBadA M₀ θ sch (m'' + 2) (sch.H_A (m'' + 2)) (if A.andSize ≤ B.andSize then A else B) +
      hlBadS M₀ θ sch (m'' + 2) h' (if A.andSize ≤ B.andSize then B else A) := by
  have hnot : ¬ A.andSize + B.andSize + 1 < M₀ := by omega
  let pB : SharedMultFormula U → ℕ := hlBadS M₀ θ sch (m'' + 1) (sch.H_B (m'' + 1))
  let aB : SharedMultFormula U → ℕ := fun G => hlBadAStep M₀ θ pB G (sch.H_A (m'' + 2))
  change hlBadSStep M₀ θ pB aB (.mul A B) (h' + 1) =
    aB (if A.andSize ≤ B.andSize then A else B) +
    hlBadSStep M₀ θ pB aB (if A.andSize ≤ B.andSize then B else A) h'
  conv_lhs => unfold hlBadSStep
  dsimp only; rw [if_neg hnot, if_neg hbal]
  by_cases hle : A.andSize ≤ B.andSize <;> simp only [hle, ↓reduceIte]

private lemma hlBadAStep_restrictAffine {U V : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup V] [Module F2 V] (M₀ : ℕ) (θ : ℚ) (a : U) (φ : V →ₗ[F2] U)
    (prevU : SharedMultFormula U → ℕ) (prevV : SharedMultFormula V → ℕ)
    (hprev : ∀ G : SharedMultFormula U, prevV (G.restrictAffine a φ) = prevU G)
    (F : SharedMultFormula U) (h : ℕ) :
    hlBadAStep M₀ θ prevV (F.restrictAffine a φ) h = hlBadAStep M₀ θ prevU F h := by
  induction F generalizing h with
  | aff _ _ => rfl
  | xor F₁ F₂ ih₁ ih₂ => simp [SharedMultFormula.restrictAffine, hlBadAStep, ih₁, ih₂]
  | mul A B ihA ihB =>
    cases h with
    | zero => exact hprev (.mul A B)
    | succ h' =>
      simp only [SharedMultFormula.restrictAffine, hlBadAStep,
        SharedMultFormula.restrictAffine_andSize]
      split_ifs <;> simp [ihA, ihB, hprev]

private lemma hlBadSStep_restrictAffine {U V : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup V] [Module F2 V] (M₀ : ℕ) (θ : ℚ) (a : U) (φ : V →ₗ[F2] U)
    (prevU aU : SharedMultFormula U → ℕ) (prevV aV : SharedMultFormula V → ℕ)
    (hprev : ∀ G : SharedMultFormula U, prevV (G.restrictAffine a φ) = prevU G)
    (ha : ∀ G : SharedMultFormula U, aV (G.restrictAffine a φ) = aU G)
    (F : SharedMultFormula U) (h : ℕ) :
    hlBadSStep M₀ θ prevV aV (F.restrictAffine a φ) h = hlBadSStep M₀ θ prevU aU F h := by
  induction F generalizing h with
  | aff _ _ => rfl
  | xor F₁ F₂ ih₁ ih₂ => simp [SharedMultFormula.restrictAffine, hlBadSStep, ih₁, ih₂]
  | mul A B ihA ihB =>
    simp only [SharedMultFormula.restrictAffine, hlBadSStep,
      SharedMultFormula.restrictAffine_andSize]
    split_ifs
    · rfl
    · exact ihB h
    · exact ihA h
    · cases h with
      | zero => simp [ha, hprev]
      | succ h' => simp [ha, ihB]
    · cases h with
      | zero => simp [ha, hprev]
      | succ h' => simp [ha, ihA]

lemma hlBadS_restrictAffine {U V : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup V] [Module F2 V] (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule)
    (a : U) (φ : V →ₗ[F2] U) (m h : ℕ) (F : SharedMultFormula U) :
    hlBadS M₀ θ sch m h (F.restrictAffine a φ) = hlBadS M₀ θ sch m h F := by
  induction m generalizing h F with
  | zero => rfl
  | succ m' ih =>
    cases m' with
    | zero =>
      exact hlBadSStep_restrictAffine M₀ θ a φ _ _ _ _ (fun _ => rfl) (fun _ => rfl) F h
    | succ m'' =>
      refine hlBadSStep_restrictAffine M₀ θ a φ _ _ _ _ (fun G => ih _ G) ?_ F h
      intro G
      exact hlBadAStep_restrictAffine M₀ θ a φ _ _ (fun H => ih _ H) G _

lemma hlBadS_restrictSub {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (a : U) (W : Submodule F2 U)
    (m h : ℕ) (F : SharedMultFormula U) :
    hlBadS M₀ θ sch m h (F.restrictSub a W) = hlBadS M₀ θ sch m h F :=
  hlBadS_restrictAffine M₀ θ sch a W.subtype m h F

lemma hlBadA_restrictAffine {U V : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup V] [Module F2 V] (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule)
    (a : U) (φ : V →ₗ[F2] U) (m h : ℕ) (F : SharedMultFormula U) :
    hlBadA M₀ θ sch m h (F.restrictAffine a φ) = hlBadA M₀ θ sch m h F := by
  cases m with
  | zero => rfl
  | succ m' =>
    cases m' with
    | zero => rfl
    | succ m'' =>
      exact hlBadAStep_restrictAffine M₀ θ a φ _ _
        (fun G => hlBadS_restrictAffine M₀ θ sch a φ _ _ G) F h

lemma hlBadA_restrictSub {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (a : U) (W : Submodule F2 U)
    (m h : ℕ) (F : SharedMultFormula U) :
    hlBadA M₀ θ sch m h (F.restrictSub a W) = hlBadA M₀ θ sch m h F :=
  hlBadA_restrictAffine M₀ θ sch a W.subtype m h F

private lemma hlBadAStep_le_andSize {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (prevBad : SharedMultFormula U → ℕ)
    (hprev : ∀ G, prevBad G ≤ G.andSize) (F : SharedMultFormula U) (h : ℕ) :
    hlBadAStep M₀ θ prevBad F h ≤ F.andSize := by
  induction F generalizing h with
  | aff _ _ => simp [hlBadAStep]
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [hlBadAStep, SharedMultFormula.andSize]
    exact Nat.add_le_add (ih₁ h) (ih₂ h)
  | mul A B ihA ihB =>
    cases h with
    | zero => exact hprev (.mul A B)
    | succ h' =>
      simp only [hlBadAStep, SharedMultFormula.andSize]
      have hA1 := ihA (h' + 1); have hB1 := ihB (h' + 1)
      have hA0 := ihA h'; have hB0 := ihB h'
      have hpA := hprev A; have hpB := hprev B
      split_ifs <;> omega

private lemma hlBadSStep_le_andSize {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (prevBad aBad : SharedMultFormula U → ℕ)
    (hprev : ∀ G, prevBad G ≤ G.andSize) (ha : ∀ G, aBad G ≤ G.andSize)
    (F : SharedMultFormula U) (h : ℕ) :
    hlBadSStep M₀ θ prevBad aBad F h ≤ F.andSize := by
  induction F generalizing h with
  | aff _ _ => simp [hlBadSStep]
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [hlBadSStep, SharedMultFormula.andSize]
    exact Nat.add_le_add (ih₁ h) (ih₂ h)
  | mul A B ihA ihB =>
    simp only [hlBadSStep, SharedMultFormula.andSize]
    have hAh := ihA h; have hBh := ihB h
    have hpA := hprev A; have hpB := hprev B
    have haA := ha A; have haB := ha B
    by_cases hsm : A.andSize + B.andSize + 1 < M₀
    · rw [if_pos hsm]
    · rw [if_neg hsm]
      by_cases hunb : ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ)
      · rw [if_pos hunb]; split_ifs <;> omega
      · rw [if_neg hunb]
        cases h with
        | zero => dsimp only; split_ifs <;> omega
        | succ h' => have := ihA h'; have := ihB h'; dsimp only; split_ifs <;> omega

lemma hlBadS_le_andSize {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) (F : SharedMultFormula U) :
    hlBadS M₀ θ sch m h F ≤ F.andSize := by
  induction m generalizing h F with
  | zero => simp [hlBadS]
  | succ m' ih =>
    cases m' with
    | zero => exact hlBadSStep_le_andSize M₀ θ _ _ (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) F h
    | succ m'' =>
      exact hlBadSStep_le_andSize M₀ θ _ _ (fun G => ih _ G)
        (fun G => hlBadAStep_le_andSize M₀ θ _ (fun H => ih _ H) G _) F h

lemma hlBadA_le_andSize {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) (F : SharedMultFormula U) :
    hlBadA M₀ θ sch m h F ≤ F.andSize := by
  cases m with
  | zero => simp [hlBadA]
  | succ m' =>
    cases m' with
    | zero => simp [hlBadA]
    | succ m'' =>
      exact hlBadAStep_le_andSize M₀ θ _ (fun G => hlBadS_le_andSize M₀ θ sch _ _ G) F h

lemma hlBadS_flattenXor {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) (F : SharedMultFormula U) :
    ((SharedMultFormula.flattenXor F).2.2.map
      (fun p => hlBadS M₀ θ sch m h (.mul p.1 p.2))).sum = hlBadS M₀ θ sch m h F := by
  induction F with
  | aff _ _ => simp [SharedMultFormula.flattenXor]
  | mul _ _ => simp [SharedMultFormula.flattenXor]
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [SharedMultFormula.flattenXor, List.map_append, List.sum_append,
      hlBadS_xor, ih₁, ih₂]

lemma hlBadA_flattenXor {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) (F : SharedMultFormula U) :
    ((SharedMultFormula.flattenXor F).2.2.map
      (fun p => hlBadA M₀ θ sch m h (.mul p.1 p.2))).sum = hlBadA M₀ θ sch m h F := by
  induction F with
  | aff _ _ => simp [SharedMultFormula.flattenXor]
  | mul _ _ => simp [SharedMultFormula.flattenXor]
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [SharedMultFormula.flattenXor, List.map_append, List.sum_append,
      hlBadA_xor, ih₁, ih₂]

/-! ### Exact Rational Heavy-Light Spine Rates `hlRateS` & `hlRateA` -/

/-- Stage-1 rate sequence `hlRateS1 M₀ θ h`: contracts from `1` down to `1/2 + O(ηM)`. -/
def hlRateS1 (M₀ : ℕ) (θ : ℚ) : ℕ → ℚ
  | 0 =>
    let ηM : ℚ := 2 / (θ * (M₀ : ℚ))
    min 1 (max (1 / 2 + 1 / (M₀ : ℚ)) ((1 - θ) + ηM))
  | h + 1 =>
    let ηM : ℚ := 2 / (θ * (M₀ : ℚ))
    let rPrev := hlRateS1 M₀ θ h
    min 1 (max (1 / 2 + 1 / (M₀ : ℚ)) ((1 - θ) * rPrev + ηM))

/-- Stage `m ≥ 2` main rate step `hlRateSStep M₀ θ H_A rPrevStage h` (zero delegation!). -/
def hlRateSStep (M₀ : ℕ) (θ : ℚ) (H_A : ℕ) (rPrevStage : ℚ) : ℕ → ℚ
  | 0 =>
    let ηM : ℚ := 2 / (θ * (M₀ : ℚ))
    let R' := rPrevStage + ηM
    if R' < 1 then
      min 1 (max θ (max (exactStepMu R' rPrevStage θ ((1 - θ) ^ H_A) + ηM)
        ((1 - θ) * rPrevStage + ηM)))
    else 1
  | h + 1 =>
    let ηM : ℚ := 2 / (θ * (M₀ : ℚ))
    let rPrev := hlRateSStep M₀ θ H_A rPrevStage h
    let R' := rPrevStage + ηM
    if R' < 1 then
      min 1 (max θ (max (exactStepMu R' rPrev θ ((1 - θ) ^ H_A) + ηM)
        ((1 - θ) * rPrev + ηM)))
    else 1

/-- Heavy-Light Spine main rate `hlRateS M₀ θ sch m h`. -/
def hlRateS (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | 1, h => hlRateS1 M₀ θ h
  | m + 2, h =>
    hlRateSStep M₀ θ (sch.H_A (m + 2)) (hlRateS M₀ θ sch (m + 1) (sch.H_B (m + 1))) h

/-- Heavy-Light Spine auxiliary A-spine rate `hlRateA M₀ θ sch m` (`rPrevStage + ηM`, capped at `1`). -/
def hlRateA (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | m + 2 =>
    min 1 (hlRateS M₀ θ sch (m + 1) (sch.H_B (m + 1)) + 2 / (θ * (M₀ : ℚ)))

lemma hlRateS1_le_one (M₀ : ℕ) (θ : ℚ) (h : ℕ) : hlRateS1 M₀ θ h ≤ 1 := by
  cases h <;> exact min_le_left _ _

lemma hlRateSStep_le_one (M₀ : ℕ) (θ : ℚ) (H_A : ℕ) (rPrev : ℚ) (h : ℕ) :
    hlRateSStep M₀ θ H_A rPrev h ≤ 1 := by
  cases h <;> unfold hlRateSStep <;> dsimp only <;> split_ifs
  all_goals first | exact min_le_left _ _ | exact le_rfl

lemma hlRateS_le_one (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) :
    hlRateS M₀ θ sch m h ≤ 1 := by
  cases m with
  | zero => exact le_rfl
  | succ m' =>
    cases m' with
    | zero => exact hlRateS1_le_one M₀ θ h
    | succ m'' => exact hlRateSStep_le_one M₀ θ _ _ h

lemma theta_le_hlRateS1 {M₀ : ℕ} {θ : ℚ} (hθ_le : θ ≤ 1 / 2) (hM₀ : 0 < M₀) (h : ℕ) :
    θ ≤ hlRateS1 M₀ θ h := by
  have h1 : θ ≤ 1 / 2 + 1 / (M₀ : ℚ) := by
    have : (0 : ℚ) < 1 / (M₀ : ℚ) := div_pos one_pos (by exact_mod_cast hM₀)
    linarith
  cases h with
  | zero => exact le_min (by linarith) (le_trans h1 (le_max_left _ _))
  | succ h' => exact le_min (by linarith) (le_trans h1 (le_max_left _ _))

lemma theta_le_hlRateSStep {M₀ : ℕ} {θ : ℚ} (hθ_le : θ ≤ 1) (H_A : ℕ) (rPrev : ℚ) (h : ℕ) :
    θ ≤ hlRateSStep M₀ θ H_A rPrev h := by
  cases h <;> unfold hlRateSStep <;> dsimp only <;> split_ifs
  · exact le_min hθ_le (le_max_left _ _)
  · exact hθ_le
  · exact le_min hθ_le (le_max_left _ _)
  · exact hθ_le

lemma theta_le_hlRateS {M₀ : ℕ} {θ : ℚ} (hθ_le : θ ≤ 1 / 2) (hM₀ : 0 < M₀)
    (sch : HLSchedule) (m h : ℕ) :
    θ ≤ hlRateS M₀ θ sch m h := by
  cases m with
  | zero => change θ ≤ 1; linarith
  | succ m' =>
    cases m' with
    | zero => exact theta_le_hlRateS1 hθ_le hM₀ h
    | succ m'' => exact theta_le_hlRateSStep (by linarith) _ _ h

/-! ### Active-Queue Helpers & Modular Heavy-Light Theorem A Proof -/

private lemma hasConstRestriction_congr' {V : Type u} [AddCommGroup V] [Module F2 V]
    {f g : V → F2} {b : F2} {c : ℕ} (hfg : ∀ x, f x = g x)
    (h : HasConstRestriction f b c) : HasConstRestriction g b c := by
  rcases h with ⟨a, W, hdim, hconst⟩
  exact ⟨a, W, hdim, fun w => (hfg (a + w.val)).symm.trans (hconst w)⟩

private lemma force_small_mul_zero' {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] (A B : SharedMultFormula V)
    (hnc : ¬ ∃ b : F2, ∀ x : V, A.eval x * B.eval x = b) :
    ∃ c : ℕ, c ≤ A.andSize + B.andSize + 1 ∧
      HasConstRestriction (SharedMultFormula.mul A B).eval 0 c := by
  by_cases hA0 : ∃ p₀ : V, A.eval p₀ = 0
  · refine ⟨A.andSize + 1, by omega, ?_⟩
    rcases shared_formula_hasConstRestriction A hA0 with ⟨a, W, hdim, hconst⟩
    exact ⟨a, W, hdim, fun w => by simp [SharedMultFormula.eval, hconst w]⟩
  · push Not at hA0
    have hA1 : ∀ x : V, A.eval x = 1 := fun x => (f2_eq_zero_or_one _).resolve_left (hA0 x)
    have hB0 : ∃ p₀ : V, B.eval p₀ = 0 := by
      by_contra hno; push Not at hno
      refine hnc ⟨1, fun x => ?_⟩
      rw [hA1 x, (f2_eq_zero_or_one _).resolve_left (hno x), one_mul]
    refine ⟨B.andSize + 1, by omega, ?_⟩
    rcases shared_formula_hasConstRestriction B hB0 with ⟨a, W, hdim, hconst⟩
    exact ⟨a, W, hdim, fun w => by simp [SharedMultFormula.eval, hconst w]⟩

private lemma force_const_min_convex' {V : Type u} [AddCommGroup V] [Module F2 V]
    {f : V → F2} {b₁ b₂ : F2} {c₁ c₂ : ℕ} {B₁ B₂ lam : ℝ}
    (h₁ : HasConstRestriction f b₁ c₁) (h₂ : HasConstRestriction f b₂ c₂)
    (hc₁ : (c₁ : ℝ) ≤ B₁) (hc₂ : (c₂ : ℝ) ≤ B₂)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∃ (b : F2) (c : ℕ), HasConstRestriction f b c ∧ (c : ℝ) ≤ lam * B₁ + (1 - lam) * B₂ := by
  by_cases hle : c₁ ≤ c₂
  · refine ⟨b₁, c₁, h₁, ?_⟩
    have hleR : (c₁ : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast hle
    nlinarith
  · refine ⟨b₂, c₂, h₂, ?_⟩
    have hleR : (c₂ : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast (le_of_not_ge hle)
    nlinarith

private lemma force_const_any {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] (F : SharedMultFormula V) :
    ∃ (b : F2) (c : ℕ), HasConstRestriction F.eval b c ∧ c ≤ F.andSize + 1 := by
  by_cases h0 : ∃ p : V, F.eval p = 0
  · exact ⟨0, F.andSize + 1, shared_formula_hasConstRestriction F h0, le_rfl⟩
  · push Not at h0
    exact ⟨1, 0, ⟨0, ⊤, by simp, fun w => (f2_eq_zero_or_one _).resolve_left (h0 _)⟩, Nat.zero_le _⟩

private def hlEvalAct {V : Type u} [AddCommGroup V] [Module F2 V]
    (L : V →ₗ[F2] F2) (c : F2)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) (x : V) : F2 :=
  (L x + c) + (act.map fun t => t.1.eval x * t.2.1.eval x).sum

private def hlSumActSize {V : Type u} [AddCommGroup V] [Module F2 V]
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) : ℕ :=
  (act.map fun t => t.1.andSize + t.2.1.andSize + 1).sum

private def hlSumActBad {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m : ℕ)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) : ℕ :=
  (act.map fun t => hlBadA M₀ θ sch m t.2.2 (.mul t.1 t.2.1)).sum

private def hlRestrictAct {V : Type u} [AddCommGroup V] [Module F2 V]
    (a : V) (W : Submodule F2 V)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    List (SharedMultFormula W × SharedMultFormula W × ℕ) :=
  act.map fun t => (t.1.restrictSub a W, t.2.1.restrictSub a W, t.2.2)

private def hlActToFormula {V : Type u} [AddCommGroup V] [Module F2 V]
    (L : V →ₗ[F2] F2) (c : F2)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) : SharedMultFormula V :=
  SharedMultFormula.ofXorList L c (act.map fun t => (t.1, t.2.1))

private lemma hlActToFormula_andSize {V : Type u} [AddCommGroup V] [Module F2 V]
    (L : V →ₗ[F2] F2) (c : F2)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    (hlActToFormula L c act).andSize = hlSumActSize act := by
  unfold hlActToFormula
  rw [SharedMultFormula.ofXorList_andSize]
  induction act with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, SharedMultFormula.sumPairSize, SharedMultFormula.pairSize,
      List.sum_cons, hlSumActSize] at ih ⊢; omega

private lemma hlActToFormula_eval {V : Type u} [AddCommGroup V] [Module F2 V]
    (L : V →ₗ[F2] F2) (c : F2)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) (x : V) :
    (hlActToFormula L c act).eval x = hlEvalAct L c act x := by
  unfold hlActToFormula hlEvalAct
  rw [SharedMultFormula.ofXorList_eval]; congr 1
  induction act with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, SharedMultFormula.evalPairList, List.sum_cons] at ih ⊢; rw [ih]

private lemma hlSumActSize_append {V : Type u} [AddCommGroup V] [Module F2 V]
    (a₁ a₂ : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    hlSumActSize (a₁ ++ a₂) = hlSumActSize a₁ + hlSumActSize a₂ := by
  simp [hlSumActSize, List.map_append, List.sum_append]

private lemma hlSumActBad_append {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m : ℕ)
    (a₁ a₂ : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    hlSumActBad M₀ θ sch m (a₁ ++ a₂) = hlSumActBad M₀ θ sch m a₁ + hlSumActBad M₀ θ sch m a₂ := by
  simp [hlSumActBad, List.map_append, List.sum_append]

private lemma hlSumActSize_map {V : Type u} [AddCommGroup V] [Module F2 V]
    (ts : List (SharedMultFormula V × SharedMultFormula V)) (hq : ℕ) :
    hlSumActSize (ts.map fun p => (p.1, p.2, hq)) = SharedMultFormula.sumPairSize ts := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, hlSumActSize, SharedMultFormula.sumPairSize,
      SharedMultFormula.pairSize, List.sum_cons] at ih ⊢; omega

private lemma hlSumActBad_map {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m hq : ℕ)
    (ts : List (SharedMultFormula V × SharedMultFormula V)) :
    hlSumActBad M₀ θ sch m (ts.map fun p => (p.1, p.2, hq)) =
      (ts.map fun p => hlBadA M₀ θ sch m hq (.mul p.1 p.2)).sum := by
  induction ts with
  | nil => rfl
  | cons p rest ih => simp only [List.map_cons, hlSumActBad, List.sum_cons] at ih ⊢; omega

private lemma hlEvalAct_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (a : V) (W : Submodule F2 V) (L : V →ₗ[F2] F2) (c : F2)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) (w : W) :
    hlEvalAct (L.comp W.subtype) (L a + c) (hlRestrictAct a W act) w =
      hlEvalAct L c act (a + w.val) := by
  unfold hlEvalAct hlRestrictAct
  have hmap : (List.map (fun t => t.1.eval w * t.2.1.eval w)
      (List.map (fun t => (t.1.restrictSub a W, t.2.1.restrictSub a W, t.2.2)) act)) =
      List.map (fun t => t.1.eval (a + w.val) * t.2.1.eval (a + w.val)) act := by
    induction act with
    | nil => rfl
    | cons t rest ih => simp only [List.map_cons, SharedMultFormula.restrictSub_eval, ih]
  rw [hmap]; simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring

private lemma hlSumActSize_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (a : V) (W : Submodule F2 V)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    hlSumActSize (hlRestrictAct a W act) = hlSumActSize act := by
  induction act with
  | nil => rfl
  | cons t rest ih =>
    simp only [hlRestrictAct, List.map_cons, hlSumActSize, List.sum_cons,
      SharedMultFormula.restrictSub_andSize] at ih ⊢; omega

private lemma hlSumActBad_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m : ℕ) (a : V) (W : Submodule F2 V)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    hlSumActBad M₀ θ sch m (hlRestrictAct a W act) = hlSumActBad M₀ θ sch m act := by
  induction act with
  | nil => rfl
  | cons t rest ih =>
    simp only [hlRestrictAct, List.map_cons, hlSumActBad, List.sum_cons] at ih ⊢
    have h1 : hlBadA M₀ θ sch m t.2.2 (.mul (t.1.restrictSub a W) (t.2.1.restrictSub a W)) =
        hlBadA M₀ θ sch m t.2.2 (.mul t.1 t.2.1) :=
      hlBadA_restrictSub M₀ θ sch a W m t.2.2 (.mul t.1 t.2.1)
    omega

private lemma hlEvalAct_map_append {V : Type u} [AddCommGroup V] [Module F2 V]
    (L L₂ : V →ₗ[F2] F2) (c c₂ : F2)
    (ts : List (SharedMultFormula V × SharedMultFormula V)) (hq : ℕ)
    (rest : List (SharedMultFormula V × SharedMultFormula V × ℕ)) (x : V) :
    hlEvalAct (L + L₂) (c + c₂) ((ts.map fun p => (p.1, p.2, hq)) ++ rest) x =
      ((L₂ x + c₂) + SharedMultFormula.evalPairList ts x) + hlEvalAct L c rest x := by
  unfold hlEvalAct
  have hmap : ((ts.map fun p => (p.1, p.2, hq)).map fun t => t.1.eval x * t.2.1.eval x).sum =
      SharedMultFormula.evalPairList ts x := by
    induction ts with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, SharedMultFormula.evalPairList] at ih ⊢; rw [ih]
  simp only [List.map_append, List.sum_append, hmap, LinearMap.add_apply]; ring

private lemma hl_sumPairSize_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (a : V) (W : Submodule F2 V) (l : List (SharedMultFormula V × SharedMultFormula V)) :
    SharedMultFormula.sumPairSize (l.map fun p => (p.1.restrictSub a W, p.2.restrictSub a W)) =
      SharedMultFormula.sumPairSize l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, SharedMultFormula.sumPairSize, SharedMultFormula.pairSize,
      List.sum_cons, SharedMultFormula.restrictSub_andSize] at ih ⊢; omega

private lemma hl_evalPairList_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (a : V) (W : Submodule F2 V)
    (l : List (SharedMultFormula V × SharedMultFormula V)) (w : W) :
    SharedMultFormula.evalPairList (l.map fun p => (p.1.restrictSub a W, p.2.restrictSub a W)) w =
      SharedMultFormula.evalPairList l (a + w.val) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, SharedMultFormula.evalPairList, List.sum_cons,
      SharedMultFormula.restrictSub_eval] at ih ⊢; rw [ih]

private lemma hl_badQueue_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (m h : ℕ) (a : V) (W : Submodule F2 V)
    (l : List (SharedMultFormula V × SharedMultFormula V)) :
    ((l.map fun p => (p.1.restrictSub a W, p.2.restrictSub a W)).map
      fun p => hlBadS M₀ θ sch m h (.mul p.1 p.2)).sum =
      (l.map fun p => hlBadS M₀ θ sch m h (.mul p.1 p.2)).sum := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have h1 : hlBadS M₀ θ sch m h (.mul (p.1.restrictSub a W) (p.2.restrictSub a W)) =
        hlBadS M₀ θ sch m h (.mul p.1 p.2) :=
      hlBadS_restrictSub M₀ θ sch a W m h (.mul p.1 p.2)
    omega

private lemma hl_pair_size_le_flattenXor {V : Type u} [AddCommGroup V] [Module F2 V]
    {G : SharedMultFormula V} {p : SharedMultFormula V × SharedMultFormula V}
    (hp : p ∈ (SharedMultFormula.flattenXor G).2.2) :
    p.1.andSize + p.2.andSize + 1 ≤ G.andSize := by
  rcases List.append_of_mem hp with ⟨pref, suff, hsp⟩
  have hfl := SharedMultFormula.flattenXor_andSize G
  rw [hsp, SharedMultFormula.sumPairSize_append] at hfl
  change SharedMultFormula.sumPairSize pref +
    (p.1.andSize + p.2.andSize + 1 + SharedMultFormula.sumPairSize suff) = G.andSize at hfl
  omega

private lemma hl_sm_lg_eval {V : Type u} [AddCommGroup V] [Module F2 V]
    (A B : SharedMultFormula V) (x : V) :
    A.eval x * B.eval x =
      (if A.andSize ≤ B.andSize then A else B).eval x *
      (if A.andSize ≤ B.andSize then B else A).eval x := by
  by_cases h : A.andSize ≤ B.andSize
  · simp [h]
  · simp [h, mul_comm]

private lemma hl_sm_andSize {V : Type u} [AddCommGroup V] [Module F2 V]
    (A B : SharedMultFormula V) :
    (if A.andSize ≤ B.andSize then A else B).andSize = min A.andSize B.andSize := by
  by_cases h : A.andSize ≤ B.andSize
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h)]

/-- Generic top-XOR queue driver for Heavy-Light Stage `m' + 1` given a big `θ`-balanced gate oracle. -/
private lemma hl_queue_driver
    {M₀ m' h : ℕ} {θ r : ℚ} {sch : HLSchedule}
    (hθ_pos : 0 < θ) (hθ_r : θ ≤ r)
    (hbal_or : ∀ {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (A₀ B₀ : SharedMultFormula V),
      M₀ ≤ A₀.andSize + B₀.andSize + 1 →
      ¬ ((min A₀.andSize B₀.andSize + 1 : ℕ) : ℚ) ≤
        θ * ((A₀.andSize + B₀.andSize + 1 : ℕ) : ℚ) →
      ∃ (b : F2) (c : ℕ), HasConstRestriction (SharedMultFormula.mul A₀ B₀).eval b c ∧
        (c : ℝ) ≤ (r : ℝ) * ((A₀.andSize + B₀.andSize + 1 : ℕ) : ℝ) +
          (hlBadS M₀ θ sch (m' + 1) h (.mul A₀ B₀) : ℝ)) :
    ∀ {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : SharedMultFormula U),
      ∃ (b : F2) (c : ℕ), HasConstRestriction F.eval b c ∧
        (c : ℝ) ≤ (r : ℝ) * (F.andSize : ℝ) + (hlBadS M₀ θ sch (m' + 1) h F : ℝ) + 1 := by
  have hθ_posR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ_pos
  have hr_ge : (θ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hθ_r
  have hr_posR : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hθ_posR hr_ge
  have hq : ∀ (S_bd : ℕ)
      {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (L : V →ₗ[F2] F2) (c₀ : F2)
      (l : List (SharedMultFormula V × SharedMultFormula V)),
      SharedMultFormula.sumPairSize l ≤ S_bd →
      ∃ (b : F2) (c : ℕ),
        HasConstRestriction (fun x => (L x + c₀) + SharedMultFormula.evalPairList l x) b c ∧
        (c : ℝ) ≤ (r : ℝ) * (SharedMultFormula.sumPairSize l : ℝ) +
          ((l.map fun p => hlBadS M₀ θ sch (m' + 1) h (.mul p.1 p.2)).sum : ℝ) + 1 := by
    intro S_bd
    induction S_bd using Nat.strongRecOn with
    | ind S_bd ih =>
      intro V _ _ _ L c₀ l hS_bd
      cases l with
      | nil =>
        refine ⟨c₀, 1, ⟨0, LinearMap.ker L, AndXorCircuit.finrank_ker_add_one_ge L, fun w => ?_⟩, ?_⟩
        · simp [SharedMultFormula.evalPairList]
        · simp [SharedMultFormula.sumPairSize]
      | cons p rest =>
        rcases p with ⟨A₀, B₀⟩
        set sG := A₀.andSize + B₀.andSize + 1
        set S_rest := SharedMultFormula.sumPairSize rest
        have hS_eq : SharedMultFormula.sumPairSize ((A₀, B₀) :: rest) = sG + S_rest := rfl
        have hS_rest_lt : S_rest < S_bd := by omega
        have stepDrop : ∀ (bG : F2) (Δc : ℕ) (a₁ : V) (W₁ : Submodule F2 V),
            Module.finrank F2 V ≤ Module.finrank F2 W₁ + Δc →
            (∀ w : W₁, A₀.eval (a₁ + w.val) * B₀.eval (a₁ + w.val) = bG) →
            (Δc : ℝ) ≤ (r : ℝ) * (sG : ℝ) + (hlBadS M₀ θ sch (m' + 1) h (.mul A₀ B₀) : ℝ) →
            ∃ (b : F2) (c : ℕ),
              HasConstRestriction (fun x => (L x + c₀) + SharedMultFormula.evalPairList ((A₀, B₀) :: rest) x) b c ∧
              (c : ℝ) ≤ (r : ℝ) * (SharedMultFormula.sumPairSize ((A₀, B₀) :: rest) : ℝ) +
                ((((A₀, B₀) :: rest).map fun p => hlBadS M₀ θ sch (m' + 1) h (.mul p.1 p.2)).sum : ℝ) + 1 := by
          intro bG Δc a₁ W₁ hdim₁ hGb hΔc
          let rest₁ := rest.map fun q => (q.1.restrictSub a₁ W₁, q.2.restrictSub a₁ W₁)
          obtain ⟨b, c₂, hres, hc₂⟩ := ih S_rest hS_rest_lt (L.comp W₁.subtype) (L a₁ + c₀ + bG)
            rest₁ (by dsimp only [rest₁]; rw [hl_sumPairSize_restrictSub])
          refine ⟨b, Δc + c₂, hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_, ?_⟩
          · refine hasConstRestriction_congr' (fun w : W₁ => ?_) hres
            dsimp only [rest₁]
            rw [hl_evalPairList_restrictSub]
            simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add,
              SharedMultFormula.evalPairList, List.map_cons, List.sum_cons, hGb w]; ring
          · dsimp only [rest₁] at hc₂
            rw [hl_sumPairSize_restrictSub, hl_badQueue_restrictSub] at hc₂
            rw [hS_eq]; simp only [List.map_cons, List.sum_cons]
            have h1 : ((Δc + c₂ : ℕ) : ℝ) = (Δc : ℝ) + (c₂ : ℝ) := Nat.cast_add _ _
            have h2 : ((sG + S_rest : ℕ) : ℝ) = (sG : ℝ) + (S_rest : ℝ) := Nat.cast_add _ _
            have h3 : ((hlBadS M₀ θ sch (m' + 1) h (.mul A₀ B₀) +
                (rest.map fun p => hlBadS M₀ θ sch (m' + 1) h (.mul p.1 p.2)).sum : ℕ) : ℝ) =
              (hlBadS M₀ θ sch (m' + 1) h (.mul A₀ B₀) : ℝ) +
                ((rest.map fun p => hlBadS M₀ θ sch (m' + 1) h (.mul p.1 p.2)).sum : ℝ) := Nat.cast_add _ _
            rw [h1, h2, h3, mul_add]
            linarith only [hΔc, hc₂]
        by_cases hG_const : ∃ bG : F2, ∀ x : V, A₀.eval x * B₀.eval x = bG
        · rcases hG_const with ⟨bG, hbG⟩
          exact stepDrop bG 0 0 ⊤ (by simp) (fun w => hbG _) (by simp; positivity)
        by_cases hsG_sm : sG < M₀
        · obtain ⟨Δc, hΔc_le, a₁, W₁, hdim₁, hG0⟩ := force_small_mul_zero' A₀ B₀ hG_const
          refine stepDrop 0 Δc a₁ W₁ hdim₁ hG0 ?_
          rw [hlBadS_succ_mul_small M₀ θ sch m' h A₀ B₀ hsG_sm]
          have h1 : (Δc : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hΔc_le
          have h2 : (0 : ℝ) ≤ (r : ℝ) * (sG : ℝ) := by positivity
          linarith
        have hsG_big : M₀ ≤ sG := by omega
        by_cases hG_unb : ((min A₀.andSize B₀.andSize + 1 : ℕ) : ℚ) ≤ θ * (sG : ℚ)
        · let sm := if A₀.andSize ≤ B₀.andSize then A₀ else B₀
          let lg := if A₀.andSize ≤ B₀.andSize then B₀ else A₀
          have hG_eval := hl_sm_lg_eval A₀ B₀
          have hsm_sz := hl_sm_andSize A₀ B₀
          have hlg_lt : lg.andSize < sG := by dsimp only [lg, sG]; split_ifs <;> omega
          by_cases hsm1 : ∀ x : V, sm.eval x = 1
          · let fl := SharedMultFormula.flattenXor lg
            let l' := fl.2.2 ++ rest
            have hS'_eq : SharedMultFormula.sumPairSize l' = lg.andSize + S_rest := by
              dsimp only [l']; rw [SharedMultFormula.sumPairSize_append,
                SharedMultFormula.flattenXor_andSize]
            obtain ⟨b, c, hres, hc⟩ := ih (SharedMultFormula.sumPairSize l') (by omega)
              (L + fl.1) (c₀ + fl.2.1) l' le_rfl
            refine ⟨b, c, hasConstRestriction_congr' (fun x => ?_) hres, ?_⟩
            · dsimp only [l']
              rw [SharedMultFormula.evalPairList_append]
              have hfl := SharedMultFormula.flattenXor_eval lg x
              have hge : A₀.eval x * B₀.eval x = lg.eval x := by rw [hG_eval x, hsm1 x, one_mul]
              simp only [LinearMap.add_apply, SharedMultFormula.evalPairList,
                List.map_cons, List.sum_cons, hge] at hfl ⊢
              rw [← hfl]; ring
            · dsimp only [l'] at hc
              rw [List.map_append, List.sum_append, hlBadS_flattenXor,
                ← hlBadS_succ_mul_unbal M₀ θ sch m' h A₀ B₀ hsG_big hG_unb] at hc
              rw [hS'_eq] at hc; rw [hS_eq]; simp only [List.map_cons, List.sum_cons]
              have hle : (lg.andSize : ℝ) ≤ (sG : ℝ) := by exact_mod_cast (le_of_lt hlg_lt)
              push_cast at hc ⊢; nlinarith
          · push Not at hsm1; rcases hsm1 with ⟨p₀, hp₀⟩
            have hsm0 : sm.eval p₀ = 0 := (f2_eq_zero_or_one _).resolve_right hp₀
            rcases shared_formula_hasConstRestriction sm ⟨p₀, hsm0⟩ with ⟨a₁, W₁, hdim₁, hsmz⟩
            refine stepDrop 0 (sm.andSize + 1) a₁ W₁ hdim₁
              (fun w => by rw [hG_eval, hsmz w, zero_mul]) ?_
            have h1 : ((sm.andSize + 1 : ℕ) : ℝ) ≤ (θ : ℝ) * (sG : ℝ) := by
              have : ((sm.andSize + 1 : ℕ) : ℚ) ≤ θ * (sG : ℚ) := by rw [hsm_sz]; exact hG_unb
              exact_mod_cast this
            have hbd_nn : (0 : ℝ) ≤ (hlBadS M₀ θ sch (m' + 1) h (.mul A₀ B₀) : ℝ) := Nat.cast_nonneg _
            have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
            nlinarith
        · obtain ⟨bG, Δc, ⟨a₁, W₁, hdim₁, hGb⟩, hΔc⟩ := hbal_or A₀ B₀ hsG_big hG_unb
          exact stepDrop bG Δc a₁ W₁ hdim₁ hGb hΔc
  intro U _ _ _ F
  let fl := SharedMultFormula.flattenXor F
  obtain ⟨b, c, hres, hc⟩ := hq F.andSize fl.1 fl.2.1 fl.2.2 (by rw [SharedMultFormula.flattenXor_andSize])
  rw [SharedMultFormula.flattenXor_andSize, hlBadS_flattenXor] at hc
  exact ⟨b, c, hasConstRestriction_congr' (SharedMultFormula.flattenXor_eval F) hres, hc⟩

/-- Branch 3 (`θ`-balanced gate) extracted from `hl_stop_when_A_becomes_one_loop` so every proof
stays fast and far below default heartbeats. -/
private lemma hl_loop_branch3_balanced
    {M₀ m' mB hB sA sB sG badA badB : ℕ} {θ rB : ℚ} {sch : HLSchedule}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2) (hM₀ : 4 ≤ θ * (M₀ : ℚ))
    (hR'_lt : hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) + 2 / (θ * (M₀ : ℚ)) < 1)
    (hrB_nn : 0 ≤ rB)
    (hsG : sA + sB + 1 = sG) (hsAB : sA ≤ sB) (hsG_big : M₀ ≤ sG)
    (hIH_prev : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (H : SharedMultFormula W),
      ∃ (b : F2) (c : ℕ), HasConstRestriction H.eval b c ∧
        (c : ℝ) ≤ (hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) : ℝ) * (H.andSize : ℝ) +
          (hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) H : ℝ) + 1)
    {S_bd : ℕ}
    (ih : ∀ m < S_bd,
      ∀ {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
        (L_cur : V →ₗ[F2] F2) (c_cur : F2)
        (act : List (SharedMultFormula V × SharedMultFormula V × ℕ))
        (B_cur : SharedMultFormula V) (c_paid bad_spent : ℕ),
        hlSumActSize act ≤ m →
        hlSumActSize act ≤ sA →
        B_cur.andSize = sB →
        hlBadS M₀ θ sch mB hB B_cur ≤ badB →
        (∃ p₀ : V, hlEvalAct L_cur c_cur act p₀ = 0) →
        (∀ t ∈ act, t.2.2 ≤ sch.H_A (m' + 2) ∧
          ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
            ((1 - θ : ℚ) : ℝ) ^ (sch.H_A (m' + 2) - t.2.2) * (sA : ℝ)) →
        bad_spent + hlSumActBad M₀ θ sch (m' + 2) act ≤ badA →
        (c_paid : ℝ) ≤
          ((hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) *
            ((sA - hlSumActSize act : ℕ) : ℝ) + (bad_spent : ℝ) →
        ∃ (b : F2) (c_rem : ℕ),
          HasConstRestriction (fun x : V => hlEvalAct L_cur c_cur act x * B_cur.eval x) b c_rem ∧
          ((c_paid + c_rem : ℕ) : ℝ) ≤
            ((exactStepMu (hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) + 2 / (θ * (M₀ : ℚ)))
                rB θ ((1 - θ) ^ sch.H_A (m' + 2)) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) * (sG : ℝ) +
            (badA : ℝ) + (badB : ℝ))
    {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (L_cur : V →ₗ[F2] F2) (c_cur : F2)
    (U_f V_f : SharedMultFormula V) (hq' : ℕ)
    (rest : List (SharedMultFormula V × SharedMultFormula V × ℕ))
    (B_cur : SharedMultFormula V) (c_paid bad_spent : ℕ)
    (hS_bd : hlSumActSize ((U_f, V_f, hq' + 1) :: rest) ≤ S_bd)
    (hS_le : hlSumActSize ((U_f, V_f, hq' + 1) :: rest) ≤ sA)
    (hB_sz : B_cur.andSize = sB)
    (hB_bad : hlBadS M₀ θ sch mB hB B_cur ≤ badB)
    (hI1 : ∃ p₀ : V, hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) p₀ = 0)
    (hI2 : ∀ t ∈ ((U_f, V_f, hq' + 1) :: rest), t.2.2 ≤ sch.H_A (m' + 2) ∧
      ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
        ((1 - θ : ℚ) : ℝ) ^ (sch.H_A (m' + 2) - t.2.2) * (sA : ℝ))
    (hI3 : bad_spent + hlSumActBad M₀ θ sch (m' + 2) ((U_f, V_f, hq' + 1) :: rest) ≤ badA)
    (hI4 : (c_paid : ℝ) ≤
      ((hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) *
        ((sA - hlSumActSize ((U_f, V_f, hq' + 1) :: rest) : ℕ) : ℝ) + (bad_spent : ℝ))
    (hRoute1 : HasConstRestriction
      (fun x : V => hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) x * B_cur.eval x)
      0 (hlSumActSize ((U_f, V_f, hq' + 1) :: rest) + 1))
    (mkRoute2 : ∀ (a₁ : V) (W₁ : Submodule F2 V) (Δc : ℕ),
      Module.finrank F2 V ≤ Module.finrank F2 W₁ + Δc →
      (∀ w : W₁, hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) (a₁ + w.val) = 1) →
      ∃ (b₂ : F2) (k_B : ℕ),
        HasConstRestriction (fun x : V => hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) x * B_cur.eval x)
          b₂ (Δc + k_B) ∧
        (k_B : ℝ) ≤ (rB : ℝ) * (sB : ℝ) + (badB : ℝ) + 1)
    (hsQ_big : M₀ ≤ U_f.andSize + V_f.andSize + 1)
    (hQ_unb : ¬ ((min U_f.andSize V_f.andSize + 1 : ℕ) : ℚ) ≤
      θ * ((U_f.andSize + V_f.andSize + 1 : ℕ) : ℚ)) :
    ∃ (b : F2) (c_rem : ℕ),
      HasConstRestriction (fun x : V => hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) x * B_cur.eval x) b c_rem ∧
      ((c_paid + c_rem : ℕ) : ℝ) ≤
        ((exactStepMu (hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) + 2 / (θ * (M₀ : ℚ)))
            rB θ ((1 - θ) ^ sch.H_A (m' + 2)) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) * (sG : ℝ) +
        (badA : ℝ) + (badB : ℝ) := by
  set HA := sch.H_A (m' + 2)
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  set R : ℚ := hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1))
  set R' : ℚ := R + ηM
  set jumpK : ℚ := (1 - θ) ^ HA
  set μK : ℚ := exactStepMu R' rB θ jumpK
  set Q : SharedMultFormula V := .mul U_f V_f
  set sQ : ℕ := U_f.andSize + V_f.andSize + 1
  set S_prev : ℕ := hlSumActSize ((U_f, V_f, hq' + 1) :: rest)
  set S_rest : ℕ := hlSumActSize rest
  have hM₀_pos : 0 < M₀ := by
    by_contra h0; have : M₀ = 0 := by omega
    subst this; simp at hM₀; linarith
  have hθ_posR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ_pos
  have hθ_ltR : (θ : ℝ) < 1 / 2 := by have h := (Rat.cast_lt (K := ℝ)).mpr hθ_lt; simpa using h
  have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have hθ_le_R : θ ≤ R := theta_le_hlRateS (by linarith) hM₀_pos sch _ _
  have hη_pos : 0 < ηM := div_pos (by norm_num) (mul_pos hθ_pos (by exact_mod_cast hM₀_pos))
  have hR'_posR : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast (lt_of_lt_of_le hθ_pos (le_trans hθ_le_R (by dsimp only [R']; linarith)))
  have hR'_ltR : (R' : ℝ) < 1 := by exact_mod_cast hR'_lt
  have hR_le_R'R : (R : ℝ) ≤ (R' : ℝ) := by exact_mod_cast (show R ≤ R' by dsimp only [R']; linarith)
  have hrB_nnR : (0 : ℝ) ≤ (rB : ℝ) := by exact_mod_cast hrB_nn
  have hη_eqR : (ηM : ℝ) = 2 / ((θ : ℝ) * (M₀ : ℝ)) := by dsimp only [ηM]; push_cast; rfl
  have h2_le_ηM_sG : (2 : ℝ) ≤ (ηM : ℝ) * (sG : ℝ) := by
    have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
    rw [hη_eqR, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hθ_posR hM₀_posR)]
    nlinarith only [hθ_ltR, hsG_ge, hM₀_posR]
  have hsA_nn : (0 : ℝ) ≤ (sA : ℝ) := Nat.cast_nonneg sA
  have hsA_half : 2 * (sA : ℝ) ≤ (sG : ℝ) := by exact_mod_cast (show 2 * sA ≤ sG by omega)
  have hsB_le : (sB : ℝ) ≤ (sG : ℝ) - (sA : ℝ) := by
    have : (sA : ℝ) + (sB : ℝ) + 1 = (sG : ℝ) := by exact_mod_cast hsG
    linarith
  have hS_prev_eq : S_prev = sQ + S_rest := rfl
  have hS_rest_le_sA : S_rest ≤ sA := by omega
  have hhead_I2 := hI2 (U_f, V_f, hq' + 1) (List.mem_cons_self ..)
  have hrest_I2 : ∀ t ∈ rest, t.2.2 ≤ HA ∧
      ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
        ((1 - θ : ℚ) : ℝ) ^ (HA - t.2.2) * (sA : ℝ) :=
    fun t ht => hI2 t (List.mem_cons_of_mem _ ht)
  have hI4_prev : (c_paid : ℝ) ≤ (R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (bad_spent : ℝ) := by
    rw [Nat.cast_sub hS_le] at hI4; exact hI4
  let sm := if U_f.andSize ≤ V_f.andSize then U_f else V_f
  let lg := if U_f.andSize ≤ V_f.andSize then V_f else U_f
  have hQ_eval : ∀ x : V, U_f.eval x * V_f.eval x = sm.eval x * lg.eval x := hl_sm_lg_eval U_f V_f
  have hsm_sz : sm.andSize = min U_f.andSize V_f.andSize := hl_sm_andSize U_f V_f
  have hsm_le_lg : sm.andSize ≤ lg.andSize := by dsimp only [sm, lg]; split_ifs <;> omega
  have hsm_lg : sm.andSize + lg.andSize + 1 = sQ := by dsimp only [sm, lg, sQ]; split_ifs <;> omega
  have hQ_bal : θ * (sQ : ℚ) < ((sm.andSize + 1 : ℕ) : ℚ) := by rw [hsm_sz]; exact lt_of_not_ge hQ_unb
  have hbadQ : hlBadA M₀ θ sch (m' + 2) (hq' + 1) (.mul U_f V_f) =
      hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) sm + hlBadA M₀ θ sch (m' + 2) hq' lg :=
    hlBadA_succ_mul_bal M₀ θ sch m' hq' U_f V_f hsQ_big hQ_unb
  have hlg_factor : (lg.andSize : ℝ) ≤ ((1 - θ : ℚ) : ℝ) * (sQ : ℝ) := by
    have h1 : (lg.andSize : ℚ) + ((sm.andSize + 1 : ℕ) : ℚ) = (sQ : ℚ) := by
      push_cast; exact_mod_cast (show lg.andSize + (sm.andSize + 1) = sQ by omega)
    have h2 : (lg.andSize : ℚ) ≤ (1 - θ) * (sQ : ℚ) := by linarith
    exact_mod_cast h2
  have hhq1_le : hq' + 1 ≤ HA := hhead_I2.1
  have hhead_sz : (sQ : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ (HA - (hq' + 1)) * (sA : ℝ) := hhead_I2.2
  have hsub_eq : HA - hq' = (HA - (hq' + 1)) + 1 := by omega
  have h1m_nn : (0 : ℝ) ≤ ((1 - θ : ℚ) : ℝ) := by push_cast; linarith only [hθ_ltR]
  by_cases hsm1 : ∀ x : V, sm.eval x = 1
  · let fl := SharedMultFormula.flattenXor lg
    let act' := (fl.2.2.map fun p => (p.1, p.2, hq')) ++ rest
    have hS'_eq : hlSumActSize act' = lg.andSize + S_rest := by
      dsimp only [act']; rw [hlSumActSize_append, hlSumActSize_map, SharedMultFormula.flattenXor_andSize]
    have hev_eq : ∀ x : V, hlEvalAct (L_cur + fl.1) (c_cur + fl.2.1) act' x =
        hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) x := fun x => by
      dsimp only [act']; rw [hlEvalAct_map_append, SharedMultFormula.flattenXor_eval]
      have hge : U_f.eval x * V_f.eval x = lg.eval x := by rw [hQ_eval x, hsm1 x, one_mul]
      simp only [hlEvalAct, List.map_cons, List.sum_cons, hge]; ring
    have hI2' : ∀ t ∈ act', t.2.2 ≤ HA ∧
        ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
          ((1 - θ : ℚ) : ℝ) ^ (HA - t.2.2) * (sA : ℝ) := by
      intro t ht; rcases List.mem_append.mp ht with ht1 | ht2
      · rcases List.mem_map.mp ht1 with ⟨p, hp, rfl⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        have hp_le : ((p.1.andSize + p.2.andSize + 1 : ℕ) : ℝ) ≤ (lg.andSize : ℝ) := by
          exact_mod_cast hl_pair_size_le_flattenXor hp
        rw [hsub_eq, pow_succ']; nlinarith only [hp_le, hlg_factor, hhead_sz, h1m_nn]
      · exact hrest_I2 t ht2
    have hI3' : bad_spent + hlSumActBad M₀ θ sch (m' + 2) act' ≤ badA := by
      dsimp only [act']; rw [hlSumActBad_append, hlSumActBad_map, hlBadA_flattenXor]
      change bad_spent + (hlBadA M₀ θ sch (m' + 2) (hq' + 1) (.mul U_f V_f) +
        hlSumActBad M₀ θ sch (m' + 2) rest) ≤ badA at hI3
      rw [hbadQ] at hI3; omega
    have hI4' : (c_paid : ℝ) ≤ (R' : ℝ) * ((sA - hlSumActSize act' : ℕ) : ℝ) + (bad_spent : ℝ) := by
      have hle : ((sA - S_prev : ℕ) : ℝ) ≤ ((sA - hlSumActSize act' : ℕ) : ℝ) := by
        exact_mod_cast (show sA - S_prev ≤ sA - hlSumActSize act' by omega)
      nlinarith only [hI4, hle, hR'_posR]
    obtain ⟨b, c_rem, hres, hbd⟩ := ih (hlSumActSize act') (by omega)
      (L_cur + fl.1) (c_cur + fl.2.1) act' B_cur c_paid bad_spent le_rfl (by omega)
      hB_sz hB_bad (by rcases hI1 with ⟨p₀, hp₀⟩; exact ⟨p₀, (hev_eq p₀).trans hp₀⟩)
      hI2' hI3' hI4'
    exact ⟨b, c_rem, hasConstRestriction_congr' (fun x => by rw [hev_eq x]) hres, hbd⟩
  · obtain ⟨b_sm, Δc, ⟨a₁, W₁, hdim₁, hsm_c⟩, hΔc⟩ := hIH_prev sm
    set bad_sm := hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) sm
    have hbad'_le : bad_spent + bad_sm + hlBadA M₀ θ sch (m' + 2) hq' lg +
        hlSumActBad M₀ θ sch (m' + 2) rest ≤ badA := by
      change bad_spent + (hlBadA M₀ θ sch (m' + 2) (hq' + 1) (.mul U_f V_f) +
        hlSumActBad M₀ θ sch (m' + 2) rest) ≤ badA at hI3
      rw [hbadQ] at hI3; omega
    have hzero_leak : (R : ℝ) * (sm.andSize : ℝ) + 1 ≤ (R' : ℝ) * ((sm.andSize + 1 : ℕ) : ℝ) := by
      have h1 : (θ : ℝ) * (M₀ : ℝ) < ((sm.andSize + 1 : ℕ) : ℝ) := by
        have hbalR : (θ : ℝ) * (sQ : ℝ) < ((sm.andSize + 1 : ℕ) : ℝ) := by exact_mod_cast hQ_bal
        have hsQ_ge : (M₀ : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hsQ_big
        nlinarith only [hbalR, hsQ_ge, hθ_posR]
      have h2 : (2 : ℝ) < (ηM : ℝ) * ((sm.andSize + 1 : ℕ) : ℝ) := by
        rw [hη_eqR, div_mul_eq_mul_div, lt_div_iff₀ (mul_pos hθ_posR hM₀_posR)]
        linarith only [h1]
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := le_trans (le_of_lt hθ_posR) (by exact_mod_cast hθ_le_R)
      have hR'_eq : (R' : ℝ) = (R : ℝ) + (ηM : ℝ) := by dsimp only [R']; push_cast; rfl
      have hsm1 : ((sm.andSize + 1 : ℕ) : ℝ) = (sm.andSize : ℝ) + 1 := by push_cast; rfl
      rw [hR'_eq]; nlinarith only [h2, hR_nn, hsm1]
    by_cases hA_one : ∀ w : W₁, hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) (a₁ + w.val) = 1
    · obtain ⟨b₂, k_B, hRoute2, hkB⟩ := mkRoute2 a₁ W₁ Δc hdim₁ hA_one
      have hA_cor := bilinear_corner_A (jumpK := jumpK) (θ := θ) (S_prev := (S_prev : ℝ))
        hR'_posR hR'_ltR hrB_nnR hsA_nn hsA_half hsB_le
      have hsm_half : (sm.andSize : ℝ) ≤ (S_prev : ℝ) / 2 := by
        have h2s : 2 * sm.andSize ≤ S_prev := by omega
        have h2R : (2 : ℝ) * (sm.andSize : ℝ) ≤ (S_prev : ℝ) := by exact_mod_cast h2s
        linarith only [h2R]
      have hRsm : (R : ℝ) * (sm.andSize : ℝ) ≤ ((R' : ℝ) / 2) * (S_prev : ℝ) := by
        have hsm_nn : (0 : ℝ) ≤ (sm.andSize : ℝ) := Nat.cast_nonneg _
        nlinarith only [hR_le_R'R, hR'_posR, hsm_half, hsm_nn]
      have hba : (bad_spent : ℝ) ≤ (badA : ℝ) := by exact_mod_cast (show bad_spent ≤ badA by omega)
      have hba' : (bad_spent : ℝ) + (bad_sm : ℝ) ≤ (badA : ℝ) := by
        exact_mod_cast (show bad_spent + bad_sm ≤ badA by omega)
      have hbadB_nn : (0 : ℝ) ≤ (badB : ℝ) := Nat.cast_nonneg _
      obtain ⟨b, c_rem, hres, hbd⟩ := force_const_min_convex' hRoute1 hRoute2
        (B₁ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (S_prev : ℝ)) + (badA : ℝ) + (badB : ℝ) + 2 - (c_paid : ℝ))
        (B₂ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + ((R' : ℝ) / 2) * (S_prev : ℝ) + (rB : ℝ) * (sB : ℝ)) +
          (badA : ℝ) + (badB : ℝ) + 2 - (c_paid : ℝ))
        (by rw [Nat.cast_add S_prev 1, Nat.cast_one]; linarith only [hI4_prev, hba, hbadB_nn])
        (by
          change (Δc : ℝ) ≤ (R : ℝ) * (sm.andSize : ℝ) + (bad_sm : ℝ) + 1 at hΔc
          rw [Nat.cast_add Δc k_B]; linarith only [hI4_prev, hΔc, hRsm, hkB, hba'])
        hA_cor.1 hA_cor.2.1
      refine ⟨b, c_rem, hres, ?_⟩
      have hpush : ((μK + ηM : ℚ) : ℝ) = (μK : ℝ) + (ηM : ℝ) := by push_cast; rfl
      rw [hpush, Nat.cast_add c_paid c_rem]; nlinarith only [hbd, hA_cor.2.2, h2_le_ηM_sG]
    · push Not at hA_one; rcases hA_one with ⟨w₀, hw₀⟩
      have hw₀_0 : hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) (a₁ + w₀.val) = 0 :=
        (f2_eq_zero_or_one _).resolve_right hw₀
      rcases f2_eq_zero_or_one b_sm with rfl | rfl
      · have hQ0 : ∀ w : W₁, U_f.eval (a₁ + w.val) * V_f.eval (a₁ + w.val) = 0 := fun w => by
          rw [hQ_eval, hsm_c w, zero_mul]
        have hI1' : hlEvalAct (L_cur.comp W₁.subtype) (L_cur a₁ + c_cur)
            (hlRestrictAct a₁ W₁ rest) w₀ = 0 := by
          have h1 := hlEvalAct_restrictSub a₁ W₁ L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) w₀
          rw [← h1] at hw₀_0
          simp only [hlRestrictAct, List.map_cons, hlEvalAct, List.sum_cons,
            SharedMultFormula.restrictSub_eval] at hw₀_0 ⊢
          rw [hQ0 w₀, zero_add] at hw₀_0; exact hw₀_0
        have hI2' : ∀ t ∈ hlRestrictAct a₁ W₁ rest, t.2.2 ≤ HA ∧
            ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
              ((1 - θ : ℚ) : ℝ) ^ (HA - t.2.2) * (sA : ℝ) := by
          intro t ht; rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
          simpa only [SharedMultFormula.restrictSub_andSize] using hrest_I2 t₀ ht₀
        have hI4' : ((c_paid + Δc : ℕ) : ℝ) ≤
            (R' : ℝ) * ((sA - hlSumActSize (hlRestrictAct a₁ W₁ rest) : ℕ) : ℝ) +
            ((bad_spent + bad_sm : ℕ) : ℝ) := by
          rw [hlSumActSize_restrictSub, Nat.cast_sub hS_rest_le_sA,
            Nat.cast_add c_paid Δc, Nat.cast_add bad_spent bad_sm]
          have hle : ((sm.andSize + 1 : ℕ) : ℝ) ≤ (sQ : ℝ) := by
            exact_mod_cast (show sm.andSize + 1 ≤ sQ by omega)
          have hSp : (S_prev : ℝ) = (sQ : ℝ) + (S_rest : ℝ) := by exact_mod_cast hS_prev_eq
          change (Δc : ℝ) ≤ (R : ℝ) * (sm.andSize : ℝ) + (bad_sm : ℝ) + 1 at hΔc
          nlinarith only [hI4_prev, hΔc, hzero_leak, hR'_posR, hle, hSp]
        obtain ⟨b, c_rem, hres, hbd⟩ := ih S_rest (by omega)
          (L_cur.comp W₁.subtype) (L_cur a₁ + c_cur) (hlRestrictAct a₁ W₁ rest)
          (B_cur.restrictSub a₁ W₁) (c_paid + Δc) (bad_spent + bad_sm)
          (by rw [hlSumActSize_restrictSub])
          (by rw [hlSumActSize_restrictSub]; exact hS_rest_le_sA)
          (by rw [B_cur.restrictSub_andSize]; exact hB_sz)
          (by rw [hlBadS_restrictSub]; exact hB_bad)
          ⟨w₀, hI1'⟩ hI2' (by rw [hlSumActBad_restrictSub]; omega) hI4'
        refine ⟨b, Δc + c_rem, hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_,
          by simpa [Nat.add_assoc] using hbd⟩
        refine hasConstRestriction_congr' (fun w : W₁ => ?_) hres
        rw [B_cur.restrictSub_eval]; congr 1
        have h1 := hlEvalAct_restrictSub a₁ W₁ L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) w
        rw [← h1]
        simp only [hlRestrictAct, List.map_cons, hlEvalAct, List.sum_cons,
          SharedMultFormula.restrictSub_eval]
        rw [hQ0 w, zero_add]
      · let lg₁ := lg.restrictSub a₁ W₁
        let fl := SharedMultFormula.flattenXor lg₁
        let act' := (fl.2.2.map fun p => (p.1, p.2, hq')) ++ hlRestrictAct a₁ W₁ rest
        have hS'_eq : hlSumActSize act' = lg.andSize + S_rest := by
          dsimp only [act']
          rw [hlSumActSize_append, hlSumActSize_map, SharedMultFormula.flattenXor_andSize,
            lg.restrictSub_andSize, hlSumActSize_restrictSub]
        have hev_eq : ∀ w : W₁,
            hlEvalAct (L_cur.comp W₁.subtype + fl.1) ((L_cur a₁ + c_cur) + fl.2.1) act' w =
              hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) (a₁ + w.val) := fun w => by
          dsimp only [act']
          rw [hlEvalAct_map_append, SharedMultFormula.flattenXor_eval, hlEvalAct_restrictSub]
          have hge : U_f.eval (a₁ + w.val) * V_f.eval (a₁ + w.val) = lg.eval (a₁ + w.val) := by
            rw [hQ_eval (a₁ + w.val), hsm_c w, one_mul]
          simp only [lg₁, SharedMultFormula.restrictSub_eval, hlEvalAct,
            List.map_cons, List.sum_cons, hge]; ring
        have hI2' : ∀ t ∈ act', t.2.2 ≤ HA ∧
            ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
              ((1 - θ : ℚ) : ℝ) ^ (HA - t.2.2) * (sA : ℝ) := by
          intro t ht; rcases List.mem_append.mp ht with ht1 | ht2
          · rcases List.mem_map.mp ht1 with ⟨p, hp, rfl⟩
            dsimp only
            refine ⟨by omega, ?_⟩
            have hp_le : ((p.1.andSize + p.2.andSize + 1 : ℕ) : ℝ) ≤ (lg.andSize : ℝ) := by
              have h1 := hl_pair_size_le_flattenXor hp
              rw [lg.restrictSub_andSize] at h1; exact_mod_cast h1
            rw [hsub_eq, pow_succ']; nlinarith only [hp_le, hlg_factor, hhead_sz, h1m_nn]
          · rcases List.mem_map.mp ht2 with ⟨t₀, ht₀, rfl⟩
            simpa only [SharedMultFormula.restrictSub_andSize] using hrest_I2 t₀ ht₀
        have hI3' : (bad_spent + bad_sm) + hlSumActBad M₀ θ sch (m' + 2) act' ≤ badA := by
          dsimp only [act']
          rw [hlSumActBad_append, hlSumActBad_map, hlBadA_flattenXor,
            hlBadA_restrictSub, hlSumActBad_restrictSub]; omega
        have hI4' : ((c_paid + Δc : ℕ) : ℝ) ≤
            (R' : ℝ) * ((sA - hlSumActSize act' : ℕ) : ℝ) + ((bad_spent + bad_sm : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : hlSumActSize act' ≤ sA),
            Nat.cast_add c_paid Δc, Nat.cast_add bad_spent bad_sm]
          have hdrop : (S_prev : ℝ) - (hlSumActSize act' : ℝ) = ((sm.andSize + 1 : ℕ) : ℝ) := by
            have hR : (S_prev : ℝ) = ((sm.andSize + 1 : ℕ) : ℝ) + (hlSumActSize act' : ℝ) := by
              exact_mod_cast (show S_prev = (sm.andSize + 1) + hlSumActSize act' by omega)
            linarith only [hR]
          have hsp : (sA : ℝ) - (hlSumActSize act' : ℝ) =
              ((sA : ℝ) - (S_prev : ℝ)) + ((sm.andSize + 1 : ℕ) : ℝ) := by linarith only [hdrop]
          change (Δc : ℝ) ≤ (R : ℝ) * (sm.andSize : ℝ) + (bad_sm : ℝ) + 1 at hΔc
          rw [hsp, mul_add]
          linarith only [hI4_prev, hΔc, hzero_leak]
        obtain ⟨b, c_rem, hres, hbd⟩ := ih (hlSumActSize act') (by omega)
          (L_cur.comp W₁.subtype + fl.1) ((L_cur a₁ + c_cur) + fl.2.1) act'
          (B_cur.restrictSub a₁ W₁) (c_paid + Δc) (bad_spent + bad_sm)
          le_rfl (by omega) (by rw [B_cur.restrictSub_andSize]; exact hB_sz)
          (by rw [hlBadS_restrictSub]; exact hB_bad)
          ⟨w₀, (hev_eq w₀).trans hw₀_0⟩ hI2' hI3' hI4'
        refine ⟨b, Δc + c_rem, hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_,
          by simpa [Nat.add_assoc] using hbd⟩
        refine hasConstRestriction_congr' (fun w : W₁ => ?_) hres
        rw [hev_eq w, B_cur.restrictSub_eval]

/-- Heavy-Light Stop-When-`A`-Becomes-`1` Loop (parameterized cleanly by `(mB, hB, rB)` with zero
dependent `match`). -/
private lemma hl_stop_when_A_becomes_one_loop
    {M₀ m' mB hB sA sB sG badA badB : ℕ} {θ rB : ℚ} {sch : HLSchedule}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2) (hM₀ : 4 ≤ θ * (M₀ : ℚ))
    (hR'_lt : hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) + 2 / (θ * (M₀ : ℚ)) < 1)
    (hrB_nn : 0 ≤ rB)
    (hsG : sA + sB + 1 = sG) (hsAB : sA ≤ sB) (hsG_big : M₀ ≤ sG)
    (hIH_prev : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (H : SharedMultFormula W),
      ∃ (b : F2) (c : ℕ), HasConstRestriction H.eval b c ∧
        (c : ℝ) ≤ (hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) : ℝ) * (H.andSize : ℝ) +
          (hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) H : ℝ) + 1)
    (hIH_B : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (H : SharedMultFormula W),
      H.andSize = sB → hlBadS M₀ θ sch mB hB H ≤ badB →
      ∃ (b : F2) (c : ℕ), HasConstRestriction H.eval b c ∧
        (c : ℝ) ≤ (rB : ℝ) * (sB : ℝ) + (badB : ℝ) + 1) :
    ∀ (S_bd : ℕ)
      {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (L_cur : V →ₗ[F2] F2) (c_cur : F2)
      (act : List (SharedMultFormula V × SharedMultFormula V × ℕ))
      (B_cur : SharedMultFormula V) (c_paid bad_spent : ℕ),
      hlSumActSize act ≤ S_bd →
      hlSumActSize act ≤ sA →
      B_cur.andSize = sB →
      hlBadS M₀ θ sch mB hB B_cur ≤ badB →
      (∃ p₀ : V, hlEvalAct L_cur c_cur act p₀ = 0) →
      (∀ t ∈ act, t.2.2 ≤ sch.H_A (m' + 2) ∧
        ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
          ((1 - θ : ℚ) : ℝ) ^ (sch.H_A (m' + 2) - t.2.2) * (sA : ℝ)) →
      bad_spent + hlSumActBad M₀ θ sch (m' + 2) act ≤ badA →
      (c_paid : ℝ) ≤
        ((hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) *
          ((sA - hlSumActSize act : ℕ) : ℝ) + (bad_spent : ℝ) →
      ∃ (b : F2) (c_rem : ℕ),
        HasConstRestriction (fun x : V => hlEvalAct L_cur c_cur act x * B_cur.eval x) b c_rem ∧
        ((c_paid + c_rem : ℕ) : ℝ) ≤
          ((exactStepMu (hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) + 2 / (θ * (M₀ : ℚ)))
              rB θ ((1 - θ) ^ sch.H_A (m' + 2)) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) * (sG : ℝ) +
          (badA : ℝ) + (badB : ℝ) := by
  set HA := sch.H_A (m' + 2)
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  set R : ℚ := hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1))
  set R' : ℚ := R + ηM
  set jumpK : ℚ := (1 - θ) ^ HA
  set μK : ℚ := exactStepMu R' rB θ jumpK
  have hM₀_pos : 0 < M₀ := by
    by_contra h0; have : M₀ = 0 := by omega
    subst this; simp at hM₀; linarith
  have hθ_posR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ_pos
  have hθ_ltR : (θ : ℝ) < 1 / 2 := by have h := (Rat.cast_lt (K := ℝ)).mpr hθ_lt; simpa using h
  have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have hη_pos : 0 < ηM := div_pos (by norm_num) (mul_pos hθ_pos (by exact_mod_cast hM₀_pos))
  have hθ_le_R : θ ≤ R := theta_le_hlRateS (by linarith) hM₀_pos sch _ _
  have hθ_le_R'R : (θ : ℝ) ≤ (R' : ℝ) := by
    exact_mod_cast (le_trans hθ_le_R (by dsimp only [R']; linarith))
  have hR'_posR : (0 : ℝ) < (R' : ℝ) := lt_of_lt_of_le hθ_posR hθ_le_R'R
  have hR'_ltR : (R' : ℝ) < 1 := by exact_mod_cast hR'_lt
  have hR_le_R'R : (R : ℝ) ≤ (R' : ℝ) := by exact_mod_cast (show R ≤ R' by dsimp only [R']; linarith)
  have hrB_nnR : (0 : ℝ) ≤ (rB : ℝ) := by exact_mod_cast hrB_nn
  have hη_eqR : (ηM : ℝ) = 2 / ((θ : ℝ) * (M₀ : ℝ)) := by dsimp only [ηM]; push_cast; rfl
  have h2_le_ηM_sG : (2 : ℝ) ≤ (ηM : ℝ) * (sG : ℝ) := by
    have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
    rw [hη_eqR, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hθ_posR hM₀_posR)]
    nlinarith only [hθ_ltR, hsG_ge, hM₀_posR]
  have hsA_nn : (0 : ℝ) ≤ (sA : ℝ) := Nat.cast_nonneg sA
  have hsA_half : 2 * (sA : ℝ) ≤ (sG : ℝ) := by exact_mod_cast (show 2 * sA ≤ sG by omega)
  have hsB_le : (sB : ℝ) ≤ (sG : ℝ) - (sA : ℝ) := by
    have : (sA : ℝ) + (sB : ℝ) + 1 = (sG : ℝ) := by exact_mod_cast hsG
    linarith
  have hbadB_nn : (0 : ℝ) ≤ (badB : ℝ) := Nat.cast_nonneg badB
  have hpush_μη : ((μK + ηM : ℚ) : ℝ) = (μK : ℝ) + (ηM : ℝ) := by push_cast; rfl
  intro S_bd
  induction S_bd using Nat.strongRecOn with
  | ind S_bd ih =>
    intro V _ _ _ L_cur c_cur act B_cur c_paid bad_spent hS_bd hS_le hB_sz hB_bad hI1 hI2 hI3 hI4
    cases act with
    | nil =>
      rcases hI1 with ⟨p₀, hp₀⟩
      refine ⟨0, 1, ⟨p₀, LinearMap.ker L_cur, AndXorCircuit.finrank_ker_add_one_ge L_cur, fun w => ?_⟩, ?_⟩
      · have hev : hlEvalAct L_cur c_cur [] (p₀ + w.val) = 0 := by
          simp only [hlEvalAct, List.map_nil, List.sum_nil, add_zero] at hp₀ ⊢
          rw [map_add, w.2, add_zero]; exact hp₀
        dsimp only; rw [hev, zero_mul]
      · have hS0 : hlSumActSize ([] : List (SharedMultFormula V × SharedMultFormula V × ℕ)) = 0 := rfl
        rw [hS0, Nat.sub_zero] at hI4
        have hbad : (bad_spent : ℝ) ≤ (badA : ℝ) := by exact_mod_cast (show bad_spent ≤ badA by omega)
        have hC := bilinear_corner_C (rPrev := rB) (θ := θ) (jumpK := jumpK)
          (le_of_lt hR'_posR) hsA_nn hsA_half
        rw [hpush_μη]; push_cast; linarith
    | cons head rest =>
      rcases head with ⟨U_f, V_f, hq⟩
      set Q : SharedMultFormula V := .mul U_f V_f
      set sQ : ℕ := U_f.andSize + V_f.andSize + 1
      set S_prev : ℕ := hlSumActSize ((U_f, V_f, hq) :: rest)
      set S_rest : ℕ := hlSumActSize rest
      have hS_prev_eq : S_prev = sQ + S_rest := rfl
      have hS_rest_lt : S_rest < S_bd := by omega
      have hS_rest_le_sA : S_rest ≤ sA := by omega
      have hhead_I2 := hI2 (U_f, V_f, hq) (List.mem_cons_self ..)
      have hrest_I2 : ∀ t ∈ rest, t.2.2 ≤ HA ∧
          ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
            ((1 - θ : ℚ) : ℝ) ^ (HA - t.2.2) * (sA : ℝ) :=
        fun t ht => hI2 t (List.mem_cons_of_mem _ ht)
      have hI4_prev : (c_paid : ℝ) ≤ (R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (bad_spent : ℝ) := by
        rw [Nat.cast_sub hS_le] at hI4; exact hI4
      have hbad_cur_le : (bad_spent : ℝ) ≤ (badA : ℝ) := by
        exact_mod_cast (show bad_spent ≤ badA by omega)
      have hRoute1 : HasConstRestriction
          (fun x : V => hlEvalAct L_cur c_cur ((U_f, V_f, hq) :: rest) x * B_cur.eval x)
          0 (S_prev + 1) := by
        rcases hI1 with ⟨p₀, hp₀⟩
        let A_prev := hlActToFormula L_cur c_cur ((U_f, V_f, hq) :: rest)
        have hA0 : A_prev.eval p₀ = 0 := by rw [hlActToFormula_eval]; exact hp₀
        rcases shared_formula_hasConstRestriction A_prev ⟨p₀, hA0⟩ with ⟨a, W, hdim, hconst⟩
        refine ⟨a, W, by rw [hlActToFormula_andSize] at hdim; exact hdim, fun w => ?_⟩
        have h1 : hlEvalAct L_cur c_cur ((U_f, V_f, hq) :: rest) (a + w.val) = 0 := by
          rw [← hlActToFormula_eval]; exact hconst w
        dsimp only; rw [h1, zero_mul]
      have mkRoute2 : ∀ (a₁ : V) (W₁ : Submodule F2 V) (Δc : ℕ),
          Module.finrank F2 V ≤ Module.finrank F2 W₁ + Δc →
          (∀ w : W₁, hlEvalAct L_cur c_cur ((U_f, V_f, hq) :: rest) (a₁ + w.val) = 1) →
          ∃ (b₂ : F2) (k_B : ℕ),
            HasConstRestriction (fun x : V => hlEvalAct L_cur c_cur ((U_f, V_f, hq) :: rest) x * B_cur.eval x)
              b₂ (Δc + k_B) ∧
            (k_B : ℝ) ≤ (rB : ℝ) * (sB : ℝ) + (badB : ℝ) + 1 := by
        intro a₁ W₁ Δc hdim₁ hA_one
        obtain ⟨b₂, k_B, hB_c, hkB⟩ := hIH_B (B_cur.restrictSub a₁ W₁)
          (by rw [B_cur.restrictSub_andSize]; exact hB_sz)
          (by rw [hlBadS_restrictSub]; exact hB_bad)
        refine ⟨b₂, k_B, hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_, hkB⟩
        refine hasConstRestriction_congr' (fun w : W₁ => ?_) hB_c
        rw [B_cur.restrictSub_eval, hA_one w, one_mul]
      have continueDrop : ∀ (bQ : F2) (Δc bad_inc : ℕ) (a₁ : V) (W₁ : Submodule F2 V),
          Module.finrank F2 V ≤ Module.finrank F2 W₁ + Δc →
          (∀ w : W₁, U_f.eval (a₁ + w.val) * V_f.eval (a₁ + w.val) = bQ) →
          (∃ w₀ : W₁, hlEvalAct L_cur c_cur ((U_f, V_f, hq) :: rest) (a₁ + w₀.val) = 0) →
          bad_spent + bad_inc + hlSumActBad M₀ θ sch (m' + 2) rest ≤ badA →
          ((c_paid + Δc : ℕ) : ℝ) ≤ (R' : ℝ) * ((sA - S_rest : ℕ) : ℝ) + ((bad_spent + bad_inc : ℕ) : ℝ) →
          ∃ (b : F2) (c_rem : ℕ),
            HasConstRestriction (fun x : V => hlEvalAct L_cur c_cur ((U_f, V_f, hq) :: rest) x * B_cur.eval x) b c_rem ∧
            ((c_paid + c_rem : ℕ) : ℝ) ≤ ((μK + ηM : ℚ) : ℝ) * (sG : ℝ) + (badA : ℝ) + (badB : ℝ) := by
        intro bQ Δc bad_inc a₁ W₁ hdim₁ hQb ⟨w₀, hw₀⟩ hI3' hI4'
        have hI1' : hlEvalAct (L_cur.comp W₁.subtype) (L_cur a₁ + c_cur + bQ)
            (hlRestrictAct a₁ W₁ rest) w₀ = 0 := by
          have h1 := hlEvalAct_restrictSub a₁ W₁ L_cur c_cur ((U_f, V_f, hq) :: rest) w₀
          rw [← h1] at hw₀
          simp only [hlRestrictAct, List.map_cons, hlEvalAct, List.sum_cons,
            SharedMultFormula.restrictSub_eval] at hw₀ ⊢
          rw [hQb w₀] at hw₀; convert hw₀ using 1; ring
        have hI2' : ∀ t ∈ hlRestrictAct a₁ W₁ rest, t.2.2 ≤ HA ∧
            ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
              ((1 - θ : ℚ) : ℝ) ^ (HA - t.2.2) * (sA : ℝ) := by
          intro t ht; rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
          simpa only [SharedMultFormula.restrictSub_andSize] using hrest_I2 t₀ ht₀
        obtain ⟨b, c_rem, hres, hbd⟩ := ih S_rest hS_rest_lt
          (L_cur.comp W₁.subtype) (L_cur a₁ + c_cur + bQ) (hlRestrictAct a₁ W₁ rest)
          (B_cur.restrictSub a₁ W₁) (c_paid + Δc) (bad_spent + bad_inc)
          (by rw [hlSumActSize_restrictSub])
          (by rw [hlSumActSize_restrictSub]; exact hS_rest_le_sA)
          (by rw [B_cur.restrictSub_andSize]; exact hB_sz)
          (by rw [hlBadS_restrictSub]; exact hB_bad)
          ⟨w₀, hI1'⟩ hI2' (by rw [hlSumActBad_restrictSub]; exact hI3')
          (by rw [hlSumActSize_restrictSub]; exact hI4')
        refine ⟨b, Δc + c_rem, hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_, by simpa [Nat.add_assoc] using hbd⟩
        refine hasConstRestriction_congr' (fun w : W₁ => ?_) hres
        rw [B_cur.restrictSub_eval]; congr 1
        have h1 := hlEvalAct_restrictSub a₁ W₁ L_cur c_cur ((U_f, V_f, hq) :: rest) w
        rw [← h1]
        simp only [hlRestrictAct, List.map_cons, hlEvalAct, List.sum_cons,
          SharedMultFormula.restrictSub_eval]
        rw [hQb w]; ring
      have stopB1 : ∀ (Δc : ℕ) (a₁ : V) (W₁ : Submodule F2 V),
          Module.finrank F2 V ≤ Module.finrank F2 W₁ + Δc →
          (∀ w : W₁, hlEvalAct L_cur c_cur ((U_f, V_f, hq) :: rest) (a₁ + w.val) = 1) →
          (bad_spent : ℝ) + (Δc : ℝ) ≤ (R' : ℝ) * (jumpK : ℝ) * (sA : ℝ) + (badA : ℝ) + 1 →
          ∃ (b : F2) (c_rem : ℕ),
            HasConstRestriction (fun x : V => hlEvalAct L_cur c_cur ((U_f, V_f, hq) :: rest) x * B_cur.eval x) b c_rem ∧
            ((c_paid + c_rem : ℕ) : ℝ) ≤ ((μK + ηM : ℚ) : ℝ) * (sG : ℝ) + (badA : ℝ) + (badB : ℝ) := by
        intro Δc a₁ W₁ hdim₁ hA_one hΔ_bd
        obtain ⟨b₂, k_B, hRoute2, hkB⟩ := mkRoute2 a₁ W₁ Δc hdim₁ hA_one
        have hB1 := bilinear_corner_B1 (jumpK := jumpK) (θ := θ) (S_prev := (S_prev : ℝ))
          (le_of_lt hR'_posR) hR'_ltR hrB_nnR hsA_nn hsA_half hsB_le
        obtain ⟨b, c_rem, hres, hbd⟩ := force_const_min_convex' hRoute1 hRoute2
          (B₁ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (S_prev : ℝ)) + (badA : ℝ) + (badB : ℝ) + 2 - (c_paid : ℝ))
          (B₂ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (R' : ℝ) * (jumpK : ℝ) * (sA : ℝ) + (rB : ℝ) * (sB : ℝ)) +
            (badA : ℝ) + (badB : ℝ) + 2 - (c_paid : ℝ))
          (by push_cast; linarith) (by push_cast; linarith) hB1.1 hB1.2.1
        refine ⟨b, c_rem, hres, ?_⟩
        rw [hpush_μη]; push_cast; nlinarith only [hbd, hB1.2.2, h2_le_ηM_sG]
      -- Branch 0: `Q` already constant
      by_cases hQ_const : ∃ bQ : F2, ∀ x : V, U_f.eval x * V_f.eval x = bQ
      · rcases hQ_const with ⟨bQ, hbQ⟩
        refine continueDrop bQ 0 0 0 ⊤ (by simp) (fun w => hbQ _)
          (by rcases hI1 with ⟨p₀, hp₀⟩; exact ⟨⟨p₀, trivial⟩, by simpa using hp₀⟩)
          (by change bad_spent + (hlBadA M₀ θ sch (m' + 2) hq Q + hlSumActBad M₀ θ sch (m' + 2) rest) ≤ badA at hI3; omega) ?_
        have hleR : ((sA - S_prev : ℕ) : ℝ) ≤ ((sA - S_rest : ℕ) : ℝ) := by
          exact_mod_cast (show sA - S_prev ≤ sA - S_rest by omega)
        simp only [Nat.add_zero]; nlinarith only [hI4, hleR, hR'_posR]
      -- Case `hq = 0` vs `hq = hq' + 1`:
      cases hq with
      | zero =>
        have hbadQ_eq : hlBadA M₀ θ sch (m' + 2) 0 Q =
            hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) Q := hlBadA_zero M₀ θ sch m' Q
        by_cases hsQ_sm : sQ < M₀
        · have hbadQ : hlBadA M₀ θ sch (m' + 2) 0 Q = sQ := by
            rw [hbadQ_eq]; exact hlBadS_succ_mul_small M₀ θ sch m' _ U_f V_f hsQ_sm
          obtain ⟨Δc, hΔc_le, a₁, W₁, hdim₁, hQ0⟩ := force_small_mul_zero' U_f V_f hQ_const
          have hbad'_le : bad_spent + sQ + hlSumActBad M₀ θ sch (m' + 2) rest ≤ badA := by
            change bad_spent + (hlBadA M₀ θ sch (m' + 2) 0 Q + hlSumActBad M₀ θ sch (m' + 2) rest) ≤ badA at hI3
            rw [hbadQ] at hI3; omega
          by_cases hA_one : ∀ w : W₁, hlEvalAct L_cur c_cur ((U_f, V_f, 0) :: rest) (a₁ + w.val) = 1
          · refine stopB1 Δc a₁ W₁ hdim₁ hA_one ?_
            have hΔR : (Δc : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hΔc_le
            have hba : (bad_spent : ℝ) + (sQ : ℝ) ≤ (badA : ℝ) := by exact_mod_cast (show bad_spent + sQ ≤ badA by omega)
            have hj : (0 : ℝ) ≤ (R' : ℝ) * (jumpK : ℝ) * (sA : ℝ) := by
              have : (0 : ℝ) ≤ (jumpK : ℝ) := by exact_mod_cast (pow_nonneg (by linarith : (0 : ℚ) ≤ 1 - θ) HA)
              positivity
            linarith
          · push Not at hA_one; rcases hA_one with ⟨w₀, hw₀⟩
            refine continueDrop 0 Δc sQ a₁ W₁ hdim₁ hQ0
              ⟨w₀, (f2_eq_zero_or_one _).resolve_right hw₀⟩ hbad'_le ?_
            rw [Nat.cast_sub hS_rest_le_sA]
            have hΔR : (Δc : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hΔc_le
            have hSp : (S_prev : ℝ) = (sQ : ℝ) + (S_rest : ℝ) := by exact_mod_cast hS_prev_eq
            have hsQ_nn : (0 : ℝ) ≤ (sQ : ℝ) := Nat.cast_nonneg _
            push_cast; nlinarith only [hI4_prev, hΔR, hR'_posR, hSp, hsQ_nn]
        · have hsQ_big : M₀ ≤ sQ := by omega
          obtain ⟨bQ, Δc, ⟨a₁, W₁, hdim₁, hQb⟩, hΔc⟩ := hIH_prev Q
          set badQ := hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) Q
          have hbad'_le : bad_spent + badQ + hlSumActBad M₀ θ sch (m' + 2) rest ≤ badA := by
            change bad_spent + (hlBadA M₀ θ sch (m' + 2) 0 Q + hlSumActBad M₀ θ sch (m' + 2) rest) ≤ badA at hI3
            rw [hbadQ_eq] at hI3; omega
          by_cases hA_one : ∀ w : W₁, hlEvalAct L_cur c_cur ((U_f, V_f, 0) :: rest) (a₁ + w.val) = 1
          · refine stopB1 Δc a₁ W₁ hdim₁ hA_one ?_
            have hsQ_j : (sQ : ℝ) ≤ (jumpK : ℝ) * (sA : ℝ) := by
              have h1 := hhead_I2.2; simp only [Nat.sub_zero] at h1
              have hcast : ((jumpK : ℚ) : ℝ) = ((1 - θ : ℚ) : ℝ) ^ HA := by dsimp only [jumpK]; push_cast; rfl
              rw [hcast]; exact h1
            have hba : (bad_spent : ℝ) + (badQ : ℝ) ≤ (badA : ℝ) := by
              exact_mod_cast (show bad_spent + badQ ≤ badA by omega)
            have hsQ_nn : (0 : ℝ) ≤ (sQ : ℝ) := Nat.cast_nonneg _
            change (Δc : ℝ) ≤ (R : ℝ) * (sQ : ℝ) + (badQ : ℝ) + 1 at hΔc
            nlinarith only [hΔc, hR_le_R'R, hR'_posR, hsQ_j, hba, hsQ_nn]
          · push Not at hA_one; rcases hA_one with ⟨w₀, hw₀⟩
            refine continueDrop bQ Δc badQ a₁ W₁ hdim₁ hQb
              ⟨w₀, (f2_eq_zero_or_one _).resolve_right hw₀⟩ hbad'_le ?_
            rw [Nat.cast_sub hS_rest_le_sA]
            have h1_le : (1 : ℝ) ≤ (ηM : ℝ) * (sQ : ℝ) := by
              have hsQ_ge : (M₀ : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hsQ_big
              rw [hη_eqR, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hθ_posR hM₀_posR)]; nlinarith
            have hR'_eq : (R' : ℝ) = (R : ℝ) + (ηM : ℝ) := by dsimp only [R']; push_cast; rfl
            have hSp : (S_prev : ℝ) = (sQ : ℝ) + (S_rest : ℝ) := by exact_mod_cast hS_prev_eq
            change (Δc : ℝ) ≤ (R : ℝ) * (sQ : ℝ) + (badQ : ℝ) + 1 at hΔc
            have hsp : (sA : ℝ) - (S_rest : ℝ) = ((sA : ℝ) - (S_prev : ℝ)) + (sQ : ℝ) := by
              linarith only [hSp]
            have hstep : (R' : ℝ) * (sQ : ℝ) = (R : ℝ) * (sQ : ℝ) + (ηM : ℝ) * (sQ : ℝ) := by
              rw [hR'_eq, add_mul]
            rw [Nat.cast_add c_paid Δc, Nat.cast_add bad_spent badQ, hsp, mul_add, hstep]
            linarith only [hI4_prev, hΔc, h1_le]
      | succ hq' =>
        by_cases hsQ_sm : sQ < M₀
        · have hbadQ := hlBadA_succ_mul_small M₀ θ sch m' hq' U_f V_f hsQ_sm
          obtain ⟨Δc, hΔc_le, a₁, W₁, hdim₁, hQ0⟩ := force_small_mul_zero' U_f V_f hQ_const
          have hbad'_le : bad_spent + sQ + hlSumActBad M₀ θ sch (m' + 2) rest ≤ badA := by
            change bad_spent + (hlBadA M₀ θ sch (m' + 2) (hq' + 1) Q + hlSumActBad M₀ θ sch (m' + 2) rest) ≤ badA at hI3
            rw [hbadQ] at hI3; omega
          by_cases hA_one : ∀ w : W₁, hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) (a₁ + w.val) = 1
          · refine stopB1 Δc a₁ W₁ hdim₁ hA_one ?_
            have hΔR : (Δc : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hΔc_le
            have hba : (bad_spent : ℝ) + (sQ : ℝ) ≤ (badA : ℝ) := by exact_mod_cast (show bad_spent + sQ ≤ badA by omega)
            have hj : (0 : ℝ) ≤ (R' : ℝ) * (jumpK : ℝ) * (sA : ℝ) := by
              have : (0 : ℝ) ≤ (jumpK : ℝ) := by exact_mod_cast (pow_nonneg (by linarith : (0 : ℚ) ≤ 1 - θ) HA)
              positivity
            linarith
          · push Not at hA_one; rcases hA_one with ⟨w₀, hw₀⟩
            refine continueDrop 0 Δc sQ a₁ W₁ hdim₁ hQ0
              ⟨w₀, (f2_eq_zero_or_one _).resolve_right hw₀⟩ hbad'_le ?_
            rw [Nat.cast_sub hS_rest_le_sA]
            have hΔR : (Δc : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hΔc_le
            have hSp : (S_prev : ℝ) = (sQ : ℝ) + (S_rest : ℝ) := by exact_mod_cast hS_prev_eq
            have hsQ_nn : (0 : ℝ) ≤ (sQ : ℝ) := Nat.cast_nonneg _
            push_cast; nlinarith only [hI4_prev, hΔR, hR'_posR, hSp, hsQ_nn]
        have hsQ_big : M₀ ≤ sQ := by omega
        by_cases hQ_unb : ((min U_f.andSize V_f.andSize + 1 : ℕ) : ℚ) ≤ θ * (sQ : ℚ)
        · let sm := if U_f.andSize ≤ V_f.andSize then U_f else V_f
          let lg := if U_f.andSize ≤ V_f.andSize then V_f else U_f
          have hQ_eval := hl_sm_lg_eval U_f V_f
          have hsm_sz := hl_sm_andSize U_f V_f
          have hlg_lt : lg.andSize < sQ := by dsimp only [lg, sQ]; split_ifs <;> omega
          have hbadQ := hlBadA_succ_mul_unbal M₀ θ sch m' hq' U_f V_f hsQ_big hQ_unb
          by_cases hsm1 : ∀ x : V, sm.eval x = 1
          · let fl := SharedMultFormula.flattenXor lg
            let act' := (fl.2.2.map fun p => (p.1, p.2, hq' + 1)) ++ rest
            have hS'_eq : hlSumActSize act' = lg.andSize + S_rest := by
              dsimp only [act']; rw [hlSumActSize_append, hlSumActSize_map, SharedMultFormula.flattenXor_andSize]
            have hev_eq : ∀ x : V, hlEvalAct (L_cur + fl.1) (c_cur + fl.2.1) act' x =
                hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) x := fun x => by
              dsimp only [act']; rw [hlEvalAct_map_append, SharedMultFormula.flattenXor_eval]
              have hge : U_f.eval x * V_f.eval x = lg.eval x := by rw [hQ_eval x, hsm1 x, one_mul]
              simp only [hlEvalAct, List.map_cons, List.sum_cons, hge]; ring
            have hI2' : ∀ t ∈ act', t.2.2 ≤ HA ∧
                ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
                  ((1 - θ : ℚ) : ℝ) ^ (HA - t.2.2) * (sA : ℝ) := by
              intro t ht; rcases List.mem_append.mp ht with ht1 | ht2
              · rcases List.mem_map.mp ht1 with ⟨p, hp, rfl⟩
                refine ⟨hhead_I2.1, ?_⟩
                have hp_le : ((p.1.andSize + p.2.andSize + 1 : ℕ) : ℝ) ≤ (sQ : ℝ) := by
                  have h1 := hl_pair_size_le_flattenXor hp
                  exact_mod_cast (show p.1.andSize + p.2.andSize + 1 ≤ sQ by omega)
                linarith [hhead_I2.2]
              · exact hrest_I2 t ht2
            have hI3' : bad_spent + hlSumActBad M₀ θ sch (m' + 2) act' ≤ badA := by
              dsimp only [act']; rw [hlSumActBad_append, hlSumActBad_map, hlBadA_flattenXor, ← hbadQ]
              exact hI3
            have hI4' : (c_paid : ℝ) ≤ (R' : ℝ) * ((sA - hlSumActSize act' : ℕ) : ℝ) + (bad_spent : ℝ) := by
              have hle : ((sA - S_prev : ℕ) : ℝ) ≤ ((sA - hlSumActSize act' : ℕ) : ℝ) := by
                exact_mod_cast (show sA - S_prev ≤ sA - hlSumActSize act' by omega)
              nlinarith only [hI4, hle, hR'_posR]
            obtain ⟨b, c_rem, hres, hbd⟩ := ih (hlSumActSize act') (by omega)
              (L_cur + fl.1) (c_cur + fl.2.1) act' B_cur c_paid bad_spent le_rfl (by omega)
              hB_sz hB_bad (by rcases hI1 with ⟨p₀, hp₀⟩; exact ⟨p₀, (hev_eq p₀).trans hp₀⟩)
              hI2' hI3' hI4'
            exact ⟨b, c_rem, hasConstRestriction_congr' (fun x => by rw [hev_eq x]) hres, hbd⟩
          · push Not at hsm1; rcases hsm1 with ⟨p₀, hp₀⟩
            have hsm0 : sm.eval p₀ = 0 := (f2_eq_zero_or_one _).resolve_right hp₀
            rcases shared_formula_hasConstRestriction sm ⟨p₀, hsm0⟩ with ⟨a₁, W₁, hdim₁, hsmz⟩
            set Δc := sm.andSize + 1
            have hΔc_θ : (Δc : ℝ) ≤ (θ : ℝ) * (sQ : ℝ) := by
              have : (Δc : ℚ) ≤ θ * (sQ : ℚ) := by change ((sm.andSize + 1 : ℕ) : ℚ) ≤ _; rw [hsm_sz]; exact hQ_unb
              exact_mod_cast this
            have hQ0 : ∀ w : W₁, U_f.eval (a₁ + w.val) * V_f.eval (a₁ + w.val) = 0 := fun w => by
              rw [hQ_eval, hsmz w, zero_mul]
            by_cases hA_one : ∀ w : W₁, hlEvalAct L_cur c_cur ((U_f, V_f, hq' + 1) :: rest) (a₁ + w.val) = 1
            · obtain ⟨b₂, k_B, hRoute2, hkB⟩ := mkRoute2 a₁ W₁ Δc hdim₁ hA_one
              have hU := bilinear_corner_U (jumpK := jumpK) (S_prev := (S_prev : ℝ))
                (by linarith only [hθ_ltR]) hθ_le_R'R hR'_ltR hrB_nnR hsA_nn hsA_half hsB_le
              have hΔc_S : (Δc : ℝ) ≤ (θ : ℝ) * (S_prev : ℝ) := by
                have : (sQ : ℝ) ≤ (S_prev : ℝ) := by exact_mod_cast (show sQ ≤ S_prev by omega)
                nlinarith only [hΔc_θ, hθ_posR, this]
              obtain ⟨b, c_rem, hres, hbd⟩ := force_const_min_convex' hRoute1 hRoute2
                (B₁ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (S_prev : ℝ)) + (badA : ℝ) + (badB : ℝ) + 1 - (c_paid : ℝ))
                (B₂ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (θ : ℝ) * (S_prev : ℝ) + (rB : ℝ) * (sB : ℝ)) +
                  (badA : ℝ) + (badB : ℝ) + 1 - (c_paid : ℝ))
                (by push_cast; linarith) (by push_cast; linarith) hU.1 hU.2.1
              refine ⟨b, c_rem, hres, ?_⟩
              rw [hpush_μη]; push_cast; nlinarith only [hbd, hU.2.2, h2_le_ηM_sG]
            · push Not at hA_one; rcases hA_one with ⟨w₀, hw₀⟩
              refine continueDrop 0 Δc 0 a₁ W₁ hdim₁ hQ0
                ⟨w₀, (f2_eq_zero_or_one _).resolve_right hw₀⟩
                (by change bad_spent + (hlBadA M₀ θ sch (m' + 2) (hq' + 1) Q + hlSumActBad M₀ θ sch (m' + 2) rest) ≤ badA at hI3; omega) ?_
              rw [Nat.cast_sub hS_rest_le_sA, Nat.add_zero]
              have hSp : (S_prev : ℝ) = (sQ : ℝ) + (S_rest : ℝ) := by exact_mod_cast hS_prev_eq
              have hsQ_nn : (0 : ℝ) ≤ (sQ : ℝ) := Nat.cast_nonneg _
              have hsp : (sA : ℝ) - (S_rest : ℝ) = ((sA : ℝ) - (S_prev : ℝ)) + (sQ : ℝ) := by
                linarith only [hSp]
              rw [Nat.cast_add c_paid Δc, hsp, mul_add]
              nlinarith only [hI4_prev, hΔc_θ, hθ_le_R'R, hsQ_nn]
        · exact hl_loop_branch3_balanced hθ_pos hθ_lt hM₀ hR'_lt hrB_nn hsG hsAB hsG_big hIH_prev
            ih L_cur c_cur U_f V_f hq' rest B_cur c_paid bad_spent hS_bd hS_le hB_sz hB_bad
            hI1 hI2 hI3 hI4 hRoute1 mkRoute2 hsQ_big hQ_unb

/-- Unified Stage `m'' + 2` step (handles BOTH `h = 0` and `h = h' + 1` in one clean lemma!). -/
private lemma hl_stage_ge2_step
    {M₀ m'' h mB hB : ℕ} {θ : ℚ} {sch : HLSchedule}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2) (hM₀ : 4 ≤ θ * (M₀ : ℚ))
    (hIH_prev : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (H : SharedMultFormula W),
      ∃ (b : F2) (c : ℕ), HasConstRestriction H.eval b c ∧
        (c : ℝ) ≤ (hlRateS M₀ θ sch (m'' + 1) (sch.H_B (m'' + 1)) : ℝ) * (H.andSize : ℝ) +
          (hlBadS M₀ θ sch (m'' + 1) (sch.H_B (m'' + 1)) H : ℝ) + 1)
    (hIH_B : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (H : SharedMultFormula W),
      ∃ (b : F2) (c : ℕ), HasConstRestriction H.eval b c ∧
        (c : ℝ) ≤ (hlRateS M₀ θ sch mB hB : ℝ) * (H.andSize : ℝ) +
          (hlBadS M₀ θ sch mB hB H : ℝ) + 1)
    (hr_def : hlRateS M₀ θ sch (m'' + 2) h =
      let ηM : ℚ := 2 / (θ * (M₀ : ℚ))
      let R' := hlRateS M₀ θ sch (m'' + 1) (sch.H_B (m'' + 1)) + ηM
      if R' < 1 then
        min 1 (max θ (max (exactStepMu R' (hlRateS M₀ θ sch mB hB) θ ((1 - θ) ^ sch.H_A (m'' + 2)) + ηM)
          ((1 - θ) * hlRateS M₀ θ sch mB hB + ηM)))
      else 1)
    (hbad_bal : ∀ {V : Type u} [AddCommGroup V] [Module F2 V]
      (A₀ B₀ : SharedMultFormula V),
      M₀ ≤ A₀.andSize + B₀.andSize + 1 →
      ¬ ((min A₀.andSize B₀.andSize + 1 : ℕ) : ℚ) ≤
        θ * ((A₀.andSize + B₀.andSize + 1 : ℕ) : ℚ) →
      hlBadS M₀ θ sch (m'' + 2) h (.mul A₀ B₀) =
        hlBadA M₀ θ sch (m'' + 2) (sch.H_A (m'' + 2)) (if A₀.andSize ≤ B₀.andSize then A₀ else B₀) +
        hlBadS M₀ θ sch mB hB (if A₀.andSize ≤ B₀.andSize then B₀ else A₀)) :
    ∀ {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : SharedMultFormula U),
      ∃ (b : F2) (c : ℕ), HasConstRestriction F.eval b c ∧
        (c : ℝ) ≤ (hlRateS M₀ θ sch (m'' + 2) h : ℝ) * (F.andSize : ℝ) +
          (hlBadS M₀ θ sch (m'' + 2) h F : ℝ) + 1 := by
  have hM₀_pos : 0 < M₀ := by
    by_contra h0; have : M₀ = 0 := by omega
    subst this; simp at hM₀; linarith
  have hθ_posR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ_pos
  have hθ_ltR : (θ : ℝ) < 1 / 2 := by have h := (Rat.cast_lt (K := ℝ)).mpr hθ_lt; simpa using h
  have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  set R : ℚ := hlRateS M₀ θ sch (m'' + 1) (sch.H_B (m'' + 1))
  set R' : ℚ := R + ηM
  set rB : ℚ := hlRateS M₀ θ sch mB hB
  set HA : ℕ := sch.H_A (m'' + 2)
  have hrB_nn : 0 ≤ rB := le_trans (le_of_lt hθ_pos) (theta_le_hlRateS (by linarith) hM₀_pos sch _ _)
  have hη_eqR : (ηM : ℝ) = 2 / ((θ : ℝ) * (M₀ : ℝ)) := by dsimp only [ηM]; push_cast; rfl
  intro U _ _ _ F
  by_cases hR'_lt : R' < 1
  · set μh := exactStepMu R' rB θ ((1 - θ) ^ HA)
    by_cases hge1 : 1 ≤ max θ (max (μh + ηM) ((1 - θ) * rB + ηM))
    · obtain ⟨b, c, hconst, hc⟩ := force_const_any F
      refine ⟨b, c, hconst, ?_⟩
      have hr1 : hlRateS M₀ θ sch (m'' + 2) h = 1 := by
        rw [hr_def]; dsimp only; rw [if_pos hR'_lt]; exact min_eq_left hge1
      rw [hr1]; push_cast
      have : (0 : ℝ) ≤ (hlBadS M₀ θ sch (m'' + 2) h F : ℝ) := Nat.cast_nonneg _
      have hcR : (c : ℝ) ≤ (F.andSize : ℝ) + 1 := by exact_mod_cast hc
      linarith
    · push Not at hge1
      have hr_eq : hlRateS M₀ θ sch (m'' + 2) h = max θ (max (μh + ηM) ((1 - θ) * rB + ηM)) := by
        rw [hr_def]; dsimp only; rw [if_pos hR'_lt]; exact min_eq_right (le_of_lt hge1)
      refine hl_queue_driver (m' := m'' + 1) (h := h) hθ_pos
        (theta_le_hlRateS (by linarith) hM₀_pos sch (m'' + 2) h) ?_ F
      intro V _ _ _ A₀ B₀ hsG_big hG_unb
      set sG := A₀.andSize + B₀.andSize + 1
      let sm := if A₀.andSize ≤ B₀.andSize then A₀ else B₀
      let lg := if A₀.andSize ≤ B₀.andSize then B₀ else A₀
      have hG_eval := hl_sm_lg_eval A₀ B₀
      have hAB_le : sm.andSize ≤ lg.andSize := by dsimp only [sm, lg]; split_ifs <;> omega
      have hAB_sum : sm.andSize + lg.andSize + 1 = sG := by dsimp only [sm, lg, sG]; split_ifs <;> omega
      have hsm_sz := hl_sm_andSize A₀ B₀
      have hbad_split := hbad_bal A₀ B₀ hsG_big hG_unb
      have hμ_le : ((μh + ηM : ℚ) : ℝ) ≤ (hlRateS M₀ θ sch (m'' + 2) h : ℝ) := by
        have : μh + ηM ≤ hlRateS M₀ θ sch (m'' + 2) h := by
          rw [hr_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        exact_mod_cast this
      have h1m_le : (((1 - θ) * rB + ηM : ℚ) : ℝ) ≤ (hlRateS M₀ θ sch (m'' + 2) h : ℝ) := by
        have : (1 - θ) * rB + ηM ≤ hlRateS M₀ θ sch (m'' + 2) h := by
          rw [hr_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact_mod_cast this
      have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
      by_cases hsm1 : ∀ x : V, sm.eval x = 1
      · obtain ⟨b, c, hconst, hc⟩ := hIH_B lg
        refine ⟨b, c, hasConstRestriction_congr' (fun x => by
          have hge : A₀.eval x * B₀.eval x = lg.eval x := by rw [hG_eval x, hsm1 x, one_mul]
          exact hge.symm) hconst, ?_⟩
        have hlg_lt : (lg.andSize : ℝ) ≤ ((1 - θ : ℚ) : ℝ) * (sG : ℝ) := by
          have hbal : θ * (sG : ℚ) < ((sm.andSize + 1 : ℕ) : ℚ) := by rw [hsm_sz]; exact lt_of_not_ge hG_unb
          have hsum : (lg.andSize : ℚ) + ((sm.andSize + 1 : ℕ) : ℚ) = (sG : ℚ) := by
            push_cast; exact_mod_cast (show lg.andSize + (sm.andSize + 1) = sG by omega)
          have : (lg.andSize : ℚ) ≤ (1 - θ) * (sG : ℚ) := by linarith
          exact_mod_cast this
        have h1_le : (1 : ℝ) ≤ (ηM : ℝ) * (sG : ℝ) := by
          have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
          rw [hη_eqR, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hθ_posR hM₀_posR)]; nlinarith
        have hrB_nnR : (0 : ℝ) ≤ (rB : ℝ) := by exact_mod_cast hrB_nn
        rw [hbad_split]
        have h1m_eq : (((1 - θ) * rB + ηM : ℚ) : ℝ) = ((1 - θ : ℚ) : ℝ) * (rB : ℝ) + (ηM : ℝ) := by push_cast; ring
        rw [h1m_eq] at h1m_le
        have : (0 : ℝ) ≤ (hlBadA M₀ θ sch (m'' + 2) HA sm : ℝ) := Nat.cast_nonneg _
        rw [Nat.cast_add (hlBadA M₀ θ sch (m'' + 2) HA sm) (hlBadS M₀ θ sch mB hB lg)]
        nlinarith only [hc, hlg_lt, h1_le, h1m_le, hrB_nnR, hsG_nn, this]
      · push Not at hsm1; rcases hsm1 with ⟨p₀, hp₀⟩
        have hsm0 : sm.eval p₀ = 0 := (f2_eq_zero_or_one _).resolve_right hp₀
        let flA := SharedMultFormula.flattenXor sm
        let act₀ := flA.2.2.map fun p => (p.1, p.2, HA)
        have hact₀_sz : hlSumActSize act₀ = sm.andSize := by
          dsimp only [act₀]; rw [hlSumActSize_map, SharedMultFormula.flattenXor_andSize]
        have hact₀_bad : hlSumActBad M₀ θ sch (m'' + 2) act₀ = hlBadA M₀ θ sch (m'' + 2) HA sm := by
          dsimp only [act₀]; rw [hlSumActBad_map, hlBadA_flattenXor]
        have hact₀_eval : ∀ x : V, hlEvalAct flA.1 flA.2.1 act₀ x = sm.eval x := fun x => by
          dsimp only [act₀]
          have hmap : ((flA.2.2.map fun p => (p.1, p.2, HA)).map fun t => t.1.eval x * t.2.1.eval x).sum =
              SharedMultFormula.evalPairList flA.2.2 x := by
            induction flA.2.2 with
            | nil => rfl
            | cons p ps ihp => simp only [List.map_cons, List.sum_cons, SharedMultFormula.evalPairList] at ihp ⊢; rw [ihp]
          simp only [hlEvalAct, hmap]; exact SharedMultFormula.flattenXor_eval sm x
        have hI2_0 : ∀ t ∈ act₀, t.2.2 ≤ HA ∧
            ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤
              ((1 - θ : ℚ) : ℝ) ^ (HA - t.2.2) * (sm.andSize : ℝ) := by
          intro t ht; rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
          refine ⟨le_rfl, ?_⟩
          simp only [Nat.sub_self, pow_zero, one_mul]
          exact_mod_cast hl_pair_size_le_flattenXor hp
        obtain ⟨b, c_rem, hres, hbd⟩ := hl_stop_when_A_becomes_one_loop
          (m' := m'') (mB := mB) (hB := hB) (sA := sm.andSize) (sB := lg.andSize) (sG := sG)
          (badA := hlBadA M₀ θ sch (m'' + 2) HA sm) (badB := hlBadS M₀ θ sch mB hB lg)
          hθ_pos hθ_lt hM₀ hR'_lt hrB_nn hAB_sum hAB_le hsG_big hIH_prev
          (fun H hHsz hHbad => by
            obtain ⟨b', c', hrc, hc'⟩ := hIH_B H
            rw [hHsz] at hc'
            have hbR : (hlBadS M₀ θ sch mB hB H : ℝ) ≤ (hlBadS M₀ θ sch mB hB lg : ℝ) := by exact_mod_cast hHbad
            exact ⟨b', c', hrc, by linarith⟩)
          sm.andSize flA.1 flA.2.1 act₀ lg 0 0
          (by rw [hact₀_sz]) (by rw [hact₀_sz]) rfl le_rfl
          ⟨p₀, (hact₀_eval p₀).trans hsm0⟩ hI2_0
          (by rw [zero_add, hact₀_bad]) (by rw [hact₀_sz, Nat.sub_self]; simp)
        refine ⟨b, c_rem, hasConstRestriction_congr' (fun x => by
          rw [hact₀_eval x, ← hG_eval x]; rfl) hres, ?_⟩
        rw [zero_add] at hbd; rw [hbad_split]; push_cast; nlinarith
  · obtain ⟨b, c, hconst, hc⟩ := force_const_any F
    refine ⟨b, c, hconst, ?_⟩
    have hr1 : hlRateS M₀ θ sch (m'' + 2) h = 1 := by
      rw [hr_def]; dsimp only; rw [if_neg hR'_lt]
    rw [hr1]; push_cast
    have : (0 : ℝ) ≤ (hlBadS M₀ θ sch (m'' + 2) h F : ℝ) := Nat.cast_nonneg _
    have hcR : (c : ℝ) ≤ (F.andSize : ℝ) + 1 := by exact_mod_cast hc
    linarith

/-- Unified Stage-1 step (handles BOTH `h = 0` and `h = h' + 1`, parameterized by `(mB, hB)`). -/
private lemma hl_stage1_step
    {M₀ h mB hB : ℕ} {θ rPrev : ℚ} {sch : HLSchedule}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2) (hM₀ : 4 ≤ θ * (M₀ : ℚ))
    (hrPrev_nn : 0 ≤ rPrev)
    (hIH_prev : ∀ {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (lg : SharedMultFormula V),
      ∃ (b : F2) (c : ℕ), HasConstRestriction lg.eval b c ∧
        (c : ℝ) ≤ (rPrev : ℝ) * (lg.andSize : ℝ) + (hlBadS M₀ θ sch mB hB lg : ℝ) + 1)
    (hbad_bal : ∀ {V : Type u} [AddCommGroup V] [Module F2 V]
      (A₀ B₀ : SharedMultFormula V),
      M₀ ≤ A₀.andSize + B₀.andSize + 1 →
      ¬ ((min A₀.andSize B₀.andSize + 1 : ℕ) : ℚ) ≤
        θ * ((A₀.andSize + B₀.andSize + 1 : ℕ) : ℚ) →
      hlBadS M₀ θ sch mB hB (if A₀.andSize ≤ B₀.andSize then B₀ else A₀) ≤
        hlBadS M₀ θ sch 1 h (.mul A₀ B₀))
    (hr_def : hlRateS M₀ θ sch 1 h =
      min 1 (max (1 / 2 + 1 / (M₀ : ℚ)) ((1 - θ) * rPrev + 2 / (θ * (M₀ : ℚ))))) :
    ∀ {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : SharedMultFormula U),
      ∃ (b : F2) (c : ℕ), HasConstRestriction F.eval b c ∧
        (c : ℝ) ≤ (hlRateS M₀ θ sch 1 h : ℝ) * (F.andSize : ℝ) +
          (hlBadS M₀ θ sch 1 h F : ℝ) + 1 := by
  have hM₀_pos : 0 < M₀ := by
    by_contra h0; have : M₀ = 0 := by omega
    subst this; simp at hM₀; linarith
  have hθ_posR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ_pos
  have hθ_ltR : (θ : ℝ) < 1 / 2 := by have h := (Rat.cast_lt (K := ℝ)).mpr hθ_lt; simpa using h
  have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  have hη_eqR : (ηM : ℝ) = 2 / ((θ : ℝ) * (M₀ : ℝ)) := by dsimp only [ηM]; push_cast; rfl
  intro U _ _ _ F
  by_cases h1 : 1 ≤ max (1 / 2 + 1 / (M₀ : ℚ)) ((1 - θ) * rPrev + ηM)
  · obtain ⟨b, c, hconst, hc⟩ := force_const_any F
    refine ⟨b, c, hconst, ?_⟩
    have hr1 : hlRateS M₀ θ sch 1 h = 1 := by rw [hr_def]; exact min_eq_left h1
    rw [hr1]; push_cast
    have : (0 : ℝ) ≤ (hlBadS M₀ θ sch 1 h F : ℝ) := Nat.cast_nonneg _
    have hcR : (c : ℝ) ≤ (F.andSize : ℝ) + 1 := by exact_mod_cast hc
    linarith
  · push Not at h1
    have hr_eq : hlRateS M₀ θ sch 1 h = max (1 / 2 + 1 / (M₀ : ℚ)) ((1 - θ) * rPrev + ηM) := by
      rw [hr_def]; exact min_eq_right (le_of_lt h1)
    refine hl_queue_driver (m' := 0) (h := h) hθ_pos
      (theta_le_hlRateS (by linarith) hM₀_pos sch 1 h) ?_ F
    intro V _ _ _ A₀ B₀ hsG_big hG_unb
    set sG := A₀.andSize + B₀.andSize + 1
    let sm := if A₀.andSize ≤ B₀.andSize then A₀ else B₀
    let lg := if A₀.andSize ≤ B₀.andSize then B₀ else A₀
    have hG_eval : ∀ x : V, A₀.eval x * B₀.eval x = sm.eval x * lg.eval x := hl_sm_lg_eval A₀ B₀
    have hsm_le : 2 * sm.andSize ≤ sG - 1 := by dsimp only [sm, sG]; split_ifs <;> omega
    have hsm_sz : sm.andSize = min A₀.andSize B₀.andSize := hl_sm_andSize A₀ B₀
    have hlg_lt : (lg.andSize : ℝ) ≤ ((1 - θ : ℚ) : ℝ) * (sG : ℝ) := by
      have hbal : θ * (sG : ℚ) < ((sm.andSize + 1 : ℕ) : ℚ) := by rw [hsm_sz]; exact lt_of_not_ge hG_unb
      have hsum : (lg.andSize : ℚ) + ((sm.andSize + 1 : ℕ) : ℚ) = (sG : ℚ) := by
        push_cast; exact_mod_cast (show lg.andSize + (sm.andSize + 1) = sG by dsimp only [sm, lg, sG]; split_ifs <;> omega)
      have : (lg.andSize : ℚ) ≤ (1 - θ) * (sG : ℚ) := by linarith
      exact_mod_cast this
    by_cases hsm1 : ∀ x : V, sm.eval x = 1
    · obtain ⟨b, c, hconst, hc⟩ := hIH_prev lg
      refine ⟨b, c, hasConstRestriction_congr' (fun x => by
        have hge : A₀.eval x * B₀.eval x = lg.eval x := by rw [hG_eval x, hsm1 x, one_mul]
        exact hge.symm) hconst, ?_⟩
      have h1_le : (1 : ℝ) ≤ (ηM : ℝ) * (sG : ℝ) := by
        have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
        rw [hη_eqR, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hθ_posR hM₀_posR)]; nlinarith
      have hr_ge : ((1 - θ : ℚ) : ℝ) * (rPrev : ℝ) + (ηM : ℝ) ≤ (hlRateS M₀ θ sch 1 h : ℝ) := by
        have hq : (1 - θ) * rPrev + ηM ≤ hlRateS M₀ θ sch 1 h := by rw [hr_eq]; exact le_max_right _ _
        have hR := (Rat.cast_le (K := ℝ)).mpr hq
        simpa using hR
      have hrPrev_nnR : (0 : ℝ) ≤ (rPrev : ℝ) := by exact_mod_cast hrPrev_nn
      have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
      have hbd_le : (hlBadS M₀ θ sch mB hB lg : ℝ) ≤ (hlBadS M₀ θ sch 1 h (.mul A₀ B₀) : ℝ) := by
        exact_mod_cast hbad_bal A₀ B₀ hsG_big hG_unb
      nlinarith only [hc, hlg_lt, h1_le, hr_ge, hrPrev_nnR, hsG_nn, hbd_le]
    · push Not at hsm1; rcases hsm1 with ⟨p₀, hp₀⟩
      have hsm0 : sm.eval p₀ = 0 := (f2_eq_zero_or_one _).resolve_right hp₀
      rcases shared_formula_hasConstRestriction sm ⟨p₀, hsm0⟩ with ⟨a₁, W₁, hdim₁, hsmz⟩
      refine ⟨0, sm.andSize + 1, ⟨a₁, W₁, hdim₁, fun w => by
        change A₀.eval (a₁ + w.val) * B₀.eval (a₁ + w.val) = 0
        rw [hG_eval, hsmz w, zero_mul]⟩, ?_⟩
      have hr_ge : (1 / 2 : ℝ) + 1 / (M₀ : ℝ) ≤ (hlRateS M₀ θ sch 1 h : ℝ) := by
        have hq : (1 / 2 : ℚ) + 1 / (M₀ : ℚ) ≤ hlRateS M₀ θ sch 1 h := by rw [hr_eq]; exact le_max_left _ _
        have hR := (Rat.cast_le (K := ℝ)).mpr hq
        simpa using hR
      have hsmR : (sm.andSize : ℝ) ≤ (sG : ℝ) / 2 := by
        have : 2 * (sm.andSize : ℝ) ≤ (sG : ℝ) := by exact_mod_cast (show 2 * sm.andSize ≤ sG by omega)
        linarith
      have h1_le : (1 : ℝ) ≤ (1 / (M₀ : ℝ)) * (sG : ℝ) := by
        have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hM₀_posR]; linarith
      have hbd_nn : (0 : ℝ) ≤ (hlBadS M₀ θ sch 1 h (.mul A₀ B₀) : ℝ) := Nat.cast_nonneg _
      have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
      push_cast; nlinarith

/-- **Heavy-Light Theorem A (`heavy_light_const_forcing`):**
For EVERY `0 < θ < 1/2`, `4 ≤ θ * M₀`, ANY stage schedule `sch : HLSchedule`, EVERY stage `m`
and spine height `h`, and EVERY `F : SharedMultFormula U`:

  `∃ b c, HasConstRestriction F.eval b c ∧ (c : ℝ) ≤ hlRateS M₀ θ sch m h * F.andSize + hlBadS M₀ θ sch m h F + 1`. -/
theorem heavy_light_const_forcing {M₀ : ℕ} {θ : ℚ} {sch : HLSchedule}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2) (hM₀ : 4 ≤ θ * (M₀ : ℚ)) :
    ∀ (m h : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : SharedMultFormula U),
      ∃ (b : F2) (c : ℕ), HasConstRestriction F.eval b c ∧
        (c : ℝ) ≤ (hlRateS M₀ θ sch m h : ℝ) * (F.andSize : ℝ) +
          (hlBadS M₀ θ sch m h F : ℝ) + 1 := by
  have hM₀_pos : 0 < M₀ := by
    by_contra h0; have : M₀ = 0 := by omega
    subst this; simp at hM₀; linarith
  intro m
  induction m with
  | zero =>
    intro h U _ _ _ F
    obtain ⟨b, c, hconst, hc⟩ := force_const_any F
    refine ⟨b, c, hconst, ?_⟩
    simp only [hlRateS, hlBadS, Rat.cast_one, one_mul, Nat.cast_zero, add_zero]
    exact_mod_cast hc
  | succ m' ih_m =>
    cases m' with
    | zero =>
      intro h
      induction h with
      | zero =>
        refine hl_stage1_step (h := 0) (mB := 0) (hB := 0) (rPrev := 1) hθ_pos hθ_lt hM₀ (by norm_num) ?_ ?_ ?_
        · intro V _ _ _ lg
          obtain ⟨b, c, hrc, hc⟩ := force_const_any lg
          refine ⟨b, c, hrc, ?_⟩; simp only [hlBadS, Rat.cast_one, one_mul, Nat.cast_zero, add_zero]; exact_mod_cast hc
        · intro V _ _ A₀ B₀ _ _; exact Nat.zero_le _
        · simp [hlRateS, hlRateS1]
      | succ h' ih_h =>
        refine hl_stage1_step (h := h' + 1) (mB := 1) (hB := h') (rPrev := hlRateS1 M₀ θ h') hθ_pos hθ_lt hM₀
          (le_trans (le_of_lt hθ_pos) (theta_le_hlRateS1 (by linarith) hM₀_pos h')) ?_ ?_ ?_
        · intro V _ _ _ lg; exact ih_h lg
        · intro V _ _ A₀ B₀ hbig hbal
          rw [hlBadS_one_mul_bal_succ M₀ θ sch h' A₀ B₀ hbig hbal]
        · rfl
    | succ m'' =>
      intro h
      induction h with
      | zero =>
        exact hl_stage_ge2_step (m'' := m'') (h := 0) (mB := m'' + 1) (hB := sch.H_B (m'' + 1))
          hθ_pos hθ_lt hM₀ (fun H => ih_m (sch.H_B (m'' + 1)) H)
          (fun H => ih_m (sch.H_B (m'' + 1)) H) rfl
          (fun A₀ B₀ hbig hbal => hlBadS_ge2_mul_bal_zero M₀ θ sch m'' A₀ B₀ hbig hbal)
      | succ h' ih_h =>
        exact hl_stage_ge2_step (m'' := m'') (h := h' + 1) (mB := m'' + 2) (hB := h')
          hθ_pos hθ_lt hM₀ (fun H => ih_m (sch.H_B (m'' + 1)) H)
          (fun H => ih_h H) rfl
          (fun A₀ B₀ hbig hbal => hlBadS_ge2_mul_bal_succ M₀ θ sch m'' h' A₀ B₀ hbig hbal)

/-- **Heavy-Light Auxiliary A-Spine Theorem (`heavy_light_auxA_const_forcing`):**
Complementary A-spine guarantee for every stage `m' + 2` and height `h`. -/
theorem heavy_light_auxA_const_forcing {M₀ : ℕ} {θ : ℚ} {sch : HLSchedule}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2) (hM₀ : 4 ≤ θ * (M₀ : ℚ))
    (m' h : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : SharedMultFormula U) :
    ∃ (b : F2) (c : ℕ), HasConstRestriction F.eval b c ∧
      (c : ℝ) ≤ (hlRateA M₀ θ sch (m' + 2) : ℝ) * (F.andSize : ℝ) +
        (hlBadA M₀ θ sch (m' + 2) h F : ℝ) + 1 := by
  have hIH_prev : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (H : SharedMultFormula W),
      ∃ (b : F2) (c : ℕ), HasConstRestriction H.eval b c ∧
        (c : ℝ) ≤ (hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) : ℝ) * (H.andSize : ℝ) +
          (hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) H : ℝ) + 1 :=
    fun H => heavy_light_const_forcing hθ_pos hθ_lt hM₀ (m' + 1) (sch.H_B (m' + 1)) H
  by_cases hrA_ge1 : 1 ≤ hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) + 2 / (θ * (M₀ : ℚ))
  · obtain ⟨b, c, hconst, hc⟩ := force_const_any F
    refine ⟨b, c, hconst, ?_⟩
    have hr1 : hlRateA M₀ θ sch (m' + 2) = 1 := min_eq_left hrA_ge1
    rw [hr1]; push_cast
    have : (0 : ℝ) ≤ (hlBadA M₀ θ sch (m' + 2) h F : ℝ) := Nat.cast_nonneg _
    have hcR : (c : ℝ) ≤ (F.andSize : ℝ) + 1 := by exact_mod_cast hc
    linarith
  · push Not at hrA_ge1
    have hM₀_pos : 0 < M₀ := by
      by_contra h0; have : M₀ = 0 := by omega
      subst this; simp at hM₀; linarith
    have hθ_posR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ_pos
    have hθ_ltR : (θ : ℝ) < 1 / 2 := by have h := (Rat.cast_lt (K := ℝ)).mpr hθ_lt; simpa using h
    have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
    set rPrev := hlRateS M₀ θ sch (m' + 1) (sch.H_B (m' + 1))
    set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
    set rA := hlRateA M₀ θ sch (m' + 2)
    have hrA_eq : rA = rPrev + ηM := min_eq_right (le_of_lt hrA_ge1)
    have hrA_eqR : (rA : ℝ) = (rPrev : ℝ) + (ηM : ℝ) := by rw [hrA_eq]; push_cast; rfl
    have hθ_le_rPrev : θ ≤ rPrev := theta_le_hlRateS (by linarith) hM₀_pos sch _ _
    have hη_pos : 0 < ηM := div_pos (by norm_num) (mul_pos hθ_pos (by exact_mod_cast hM₀_pos))
    have hθ_le_rAR : (θ : ℝ) ≤ (rA : ℝ) := by exact_mod_cast (show θ ≤ rA by rw [hrA_eq]; linarith)
    have hrPrev_nnR : (0 : ℝ) ≤ (rPrev : ℝ) := by exact_mod_cast (le_trans (le_of_lt hθ_pos) hθ_le_rPrev)
    have hrA_posR : (0 : ℝ) < (rA : ℝ) := lt_of_lt_of_le hθ_posR hθ_le_rAR
    have hη_eqR : (ηM : ℝ) = 2 / ((θ : ℝ) * (M₀ : ℝ)) := by dsimp only [ηM]; push_cast; rfl
    have hqueue : ∀ (S_bd : ℕ)
        {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
        (L : V →ₗ[F2] F2) (c₀ : F2)
        (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)),
        hlSumActSize act ≤ S_bd →
        ∃ (b : F2) (c : ℕ), HasConstRestriction (hlEvalAct L c₀ act) b c ∧
          (c : ℝ) ≤ (rA : ℝ) * (hlSumActSize act : ℝ) +
            (hlSumActBad M₀ θ sch (m' + 2) act : ℝ) + 1 := by
      intro S_bd
      induction S_bd using Nat.strongRecOn with
      | ind S_bd ih =>
        intro V _ _ _ L c₀ act hS_bd
        cases act with
        | nil =>
          refine ⟨c₀, 1, ⟨0, LinearMap.ker L, AndXorCircuit.finrank_ker_add_one_ge L, fun w => ?_⟩, ?_⟩
          · simp [hlEvalAct]
          · simp [hlSumActSize, hlSumActBad]
        | cons head rest =>
          rcases head with ⟨U_f, V_f, hq⟩
          set Q : SharedMultFormula V := .mul U_f V_f
          set sQ : ℕ := U_f.andSize + V_f.andSize + 1
          set S_rest : ℕ := hlSumActSize rest
          have hS_eq : hlSumActSize ((U_f, V_f, hq) :: rest) = sQ + S_rest := rfl
          have hS_rest_lt : S_rest < S_bd := by omega
          have hbad_eq : hlSumActBad M₀ θ sch (m' + 2) ((U_f, V_f, hq) :: rest) =
              hlBadA M₀ θ sch (m' + 2) hq Q + hlSumActBad M₀ θ sch (m' + 2) rest := rfl
          have stepDrop : ∀ (bQ : F2) (Δc : ℕ) (a₁ : V) (W₁ : Submodule F2 V),
              Module.finrank F2 V ≤ Module.finrank F2 W₁ + Δc →
              (∀ w : W₁, U_f.eval (a₁ + w.val) * V_f.eval (a₁ + w.val) = bQ) →
              (Δc : ℝ) ≤ (rA : ℝ) * (sQ : ℝ) + (hlBadA M₀ θ sch (m' + 2) hq Q : ℝ) →
              ∃ (b : F2) (c : ℕ), HasConstRestriction (hlEvalAct L c₀ ((U_f, V_f, hq) :: rest)) b c ∧
                (c : ℝ) ≤ (rA : ℝ) * (hlSumActSize ((U_f, V_f, hq) :: rest) : ℝ) +
                  (hlSumActBad M₀ θ sch (m' + 2) ((U_f, V_f, hq) :: rest) : ℝ) + 1 := by
            intro bQ Δc a₁ W₁ hdim₁ hQb hΔc
            obtain ⟨b, c₂, hres, hc₂⟩ := ih S_rest hS_rest_lt (L.comp W₁.subtype) (L a₁ + c₀ + bQ)
              (hlRestrictAct a₁ W₁ rest) (by rw [hlSumActSize_restrictSub])
            refine ⟨b, Δc + c₂, hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_, ?_⟩
            · refine hasConstRestriction_congr' (fun w : W₁ => ?_) hres
              have h1 := hlEvalAct_restrictSub a₁ W₁ L c₀ ((U_f, V_f, hq) :: rest) w
              rw [← h1]
              simp only [hlRestrictAct, List.map_cons, hlEvalAct, List.sum_cons,
                SharedMultFormula.restrictSub_eval]
              rw [hQb w]; ring
            · rw [hlSumActSize_restrictSub, hlSumActBad_restrictSub] at hc₂
              rw [hS_eq, hbad_eq, Nat.cast_add Δc c₂, Nat.cast_add sQ S_rest,
                Nat.cast_add (hlBadA M₀ θ sch (m' + 2) hq Q) _, mul_add]
              linarith only [hΔc, hc₂]
          by_cases hQ_const : ∃ bQ : F2, ∀ x : V, U_f.eval x * V_f.eval x = bQ
          · rcases hQ_const with ⟨bQ, hbQ⟩
            exact stepDrop bQ 0 0 ⊤ (by simp) (fun w => hbQ _) (by simp; positivity)
          cases hq with
          | zero =>
            by_cases hsQ_sm : sQ < M₀
            · obtain ⟨Δc, hΔc_le, a₁, W₁, hdim₁, hQ0⟩ := force_small_mul_zero' U_f V_f hQ_const
              refine stepDrop 0 Δc a₁ W₁ hdim₁ hQ0 ?_
              rw [hlBadA_zero, hlBadS_succ_mul_small M₀ θ sch m' _ U_f V_f hsQ_sm]
              have : (Δc : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hΔc_le
              have : (0 : ℝ) ≤ (rA : ℝ) * (sQ : ℝ) := by positivity
              linarith
            · have hsQ_big : M₀ ≤ sQ := by omega
              obtain ⟨bQ, Δc, ⟨a₁, W₁, hdim₁, hQb⟩, hΔc⟩ := hIH_prev Q
              have h1_le : (1 : ℝ) ≤ (ηM : ℝ) * (sQ : ℝ) := by
                have hsQ_ge : (M₀ : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hsQ_big
                rw [hη_eqR, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hθ_posR hM₀_posR)]; nlinarith
              refine stepDrop bQ Δc a₁ W₁ hdim₁ hQb ?_
              rw [hlBadA_zero, hrA_eqR]
              change (Δc : ℝ) ≤ (rPrev : ℝ) * (sQ : ℝ) +
                (hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) Q : ℝ) + 1 at hΔc
              nlinarith only [hΔc, h1_le]
          | succ hq' =>
            by_cases hsQ_sm : sQ < M₀
            · obtain ⟨Δc, hΔc_le, a₁, W₁, hdim₁, hQ0⟩ := force_small_mul_zero' U_f V_f hQ_const
              refine stepDrop 0 Δc a₁ W₁ hdim₁ hQ0 ?_
              rw [hlBadA_succ_mul_small M₀ θ sch m' hq' U_f V_f hsQ_sm]
              have : (Δc : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hΔc_le
              have : (0 : ℝ) ≤ (rA : ℝ) * (sQ : ℝ) := by positivity
              linarith
            have hsQ_big : M₀ ≤ sQ := by omega
            let sm := if U_f.andSize ≤ V_f.andSize then U_f else V_f
            let lg := if U_f.andSize ≤ V_f.andSize then V_f else U_f
            have hQ_eval : ∀ x : V, U_f.eval x * V_f.eval x = sm.eval x * lg.eval x := hl_sm_lg_eval U_f V_f
            have hsm_sz : sm.andSize = min U_f.andSize V_f.andSize := hl_sm_andSize U_f V_f
            have hsm_lg : sm.andSize + lg.andSize + 1 = sQ := by dsimp only [sm, lg, sQ]; split_ifs <;> omega
            by_cases hQ_unb : ((min U_f.andSize V_f.andSize + 1 : ℕ) : ℚ) ≤ θ * (sQ : ℚ)
            · have hbadQ : hlBadA M₀ θ sch (m' + 2) (hq' + 1) Q = hlBadA M₀ θ sch (m' + 2) (hq' + 1) lg :=
                hlBadA_succ_mul_unbal M₀ θ sch m' hq' U_f V_f hsQ_big hQ_unb
              by_cases hsm1 : ∀ x : V, sm.eval x = 1
              · let fl := SharedMultFormula.flattenXor lg
                let act' := (fl.2.2.map fun p => (p.1, p.2, hq' + 1)) ++ rest
                have hS'_eq : hlSumActSize act' = lg.andSize + S_rest := by
                  dsimp only [act']; rw [hlSumActSize_append, hlSumActSize_map, SharedMultFormula.flattenXor_andSize]
                have hbad'_eq : hlSumActBad M₀ θ sch (m' + 2) act' =
                    hlBadA M₀ θ sch (m' + 2) (hq' + 1) Q + hlSumActBad M₀ θ sch (m' + 2) rest := by
                  dsimp only [act']; rw [hlSumActBad_append, hlSumActBad_map, hlBadA_flattenXor, hbadQ]
                obtain ⟨b, c, hres, hc⟩ := ih (hlSumActSize act') (by omega)
                  (L + fl.1) (c₀ + fl.2.1) act' le_rfl
                refine ⟨b, c, hasConstRestriction_congr' (fun x => ?_) hres, ?_⟩
                · dsimp only [act']; rw [hlEvalAct_map_append, SharedMultFormula.flattenXor_eval]
                  have hge : U_f.eval x * V_f.eval x = lg.eval x := by rw [hQ_eval x, hsm1 x, one_mul]
                  simp only [hlEvalAct, List.map_cons, List.sum_cons, hge]; ring
                · rw [hS'_eq, hbad'_eq] at hc; rw [hS_eq, hbad_eq]
                  have hle : (lg.andSize : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast (show lg.andSize ≤ sQ by omega)
                  rw [Nat.cast_add lg.andSize S_rest, mul_add] at hc
                  rw [Nat.cast_add sQ S_rest, mul_add]
                  nlinarith only [hc, hle, hrA_posR]
              · push Not at hsm1; rcases hsm1 with ⟨p₀, hp₀⟩
                have hsm0 : sm.eval p₀ = 0 := (f2_eq_zero_or_one _).resolve_right hp₀
                rcases shared_formula_hasConstRestriction sm ⟨p₀, hsm0⟩ with ⟨a₁, W₁, hdim₁, hsmz⟩
                refine stepDrop 0 (sm.andSize + 1) a₁ W₁ hdim₁
                  (fun w => by rw [hQ_eval, hsmz w, zero_mul]) ?_
                have h1 : ((sm.andSize + 1 : ℕ) : ℝ) ≤ (θ : ℝ) * (sQ : ℝ) := by
                  have : ((sm.andSize + 1 : ℕ) : ℚ) ≤ θ * (sQ : ℚ) := by rw [hsm_sz]; exact hQ_unb
                  exact_mod_cast this
                have hbd_nn : (0 : ℝ) ≤ (hlBadA M₀ θ sch (m' + 2) (hq' + 1) Q : ℝ) := Nat.cast_nonneg _
                have hsQ_nn : (0 : ℝ) ≤ (sQ : ℝ) := Nat.cast_nonneg _
                nlinarith only [h1, hθ_le_rAR, hbd_nn, hsQ_nn]
            · have hQ_bal : θ * (sQ : ℚ) < ((sm.andSize + 1 : ℕ) : ℚ) := by rw [hsm_sz]; exact lt_of_not_ge hQ_unb
              have hbadQ : hlBadA M₀ θ sch (m' + 2) (hq' + 1) Q =
                  hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) sm + hlBadA M₀ θ sch (m' + 2) hq' lg :=
                hlBadA_succ_mul_bal M₀ θ sch m' hq' U_f V_f hsQ_big hQ_unb
              have hzero_leak : (rPrev : ℝ) * (sm.andSize : ℝ) + 1 ≤
                  (rA : ℝ) * ((sm.andSize + 1 : ℕ) : ℝ) := by
                have h1 : (θ : ℝ) * (M₀ : ℝ) < ((sm.andSize + 1 : ℕ) : ℝ) := by
                  have hbalR : (θ : ℝ) * (sQ : ℝ) < ((sm.andSize + 1 : ℕ) : ℝ) := by exact_mod_cast hQ_bal
                  have hsQ_ge : (M₀ : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hsQ_big
                  nlinarith
                have h2 : (2 : ℝ) < (ηM : ℝ) * ((sm.andSize + 1 : ℕ) : ℝ) := by
                  rw [hη_eqR, div_mul_eq_mul_div, lt_div_iff₀ (mul_pos hθ_posR hM₀_posR)]; nlinarith
                have hsm1 : ((sm.andSize + 1 : ℕ) : ℝ) = (sm.andSize : ℝ) + 1 := by push_cast; rfl
                rw [hrA_eqR]; nlinarith
              by_cases hsm1 : ∀ x : V, sm.eval x = 1
              · let fl := SharedMultFormula.flattenXor lg
                let act' := (fl.2.2.map fun p => (p.1, p.2, hq')) ++ rest
                have hS'_eq : hlSumActSize act' = lg.andSize + S_rest := by
                  dsimp only [act']; rw [hlSumActSize_append, hlSumActSize_map, SharedMultFormula.flattenXor_andSize]
                have hbad'_le : hlSumActBad M₀ θ sch (m' + 2) act' ≤
                    hlBadA M₀ θ sch (m' + 2) (hq' + 1) Q + hlSumActBad M₀ θ sch (m' + 2) rest := by
                  dsimp only [act']; rw [hlSumActBad_append, hlSumActBad_map, hlBadA_flattenXor, hbadQ]; omega
                obtain ⟨b, c, hres, hc⟩ := ih (hlSumActSize act') (by omega)
                  (L + fl.1) (c₀ + fl.2.1) act' le_rfl
                refine ⟨b, c, hasConstRestriction_congr' (fun x => ?_) hres, ?_⟩
                · dsimp only [act']; rw [hlEvalAct_map_append, SharedMultFormula.flattenXor_eval]
                  have hge : U_f.eval x * V_f.eval x = lg.eval x := by rw [hQ_eval x, hsm1 x, one_mul]
                  simp only [hlEvalAct, List.map_cons, List.sum_cons, hge]; ring
                · rw [hS'_eq] at hc; rw [hS_eq, hbad_eq]
                  have hle : (lg.andSize : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast (show lg.andSize ≤ sQ by omega)
                  have hbR : (hlSumActBad M₀ θ sch (m' + 2) act' : ℝ) ≤
                      (hlBadA M₀ θ sch (m' + 2) (hq' + 1) Q : ℝ) +
                      (hlSumActBad M₀ θ sch (m' + 2) rest : ℝ) := by exact_mod_cast hbad'_le
                  rw [Nat.cast_add lg.andSize S_rest, mul_add] at hc
                  rw [Nat.cast_add sQ S_rest, Nat.cast_add (hlBadA M₀ θ sch (m' + 2) (hq' + 1) Q) _, mul_add]
                  nlinarith only [hc, hle, hrA_posR, hbR]
              · obtain ⟨b_sm, Δc, ⟨a₁, W₁, hdim₁, hsm_c⟩, hΔc⟩ := hIH_prev sm
                rcases f2_eq_zero_or_one b_sm with rfl | rfl
                · refine stepDrop 0 Δc a₁ W₁ hdim₁ (fun w => by rw [hQ_eval, hsm_c w, zero_mul]) ?_
                  rw [hbadQ]
                  have hle : ((sm.andSize + 1 : ℕ) : ℝ) ≤ (sQ : ℝ) := by
                    exact_mod_cast (show sm.andSize + 1 ≤ sQ by omega)
                  have hbd2 : (0 : ℝ) ≤ (hlBadA M₀ θ sch (m' + 2) hq' lg : ℝ) := Nat.cast_nonneg _
                  rw [Nat.cast_add (hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) sm) _]
                  nlinarith only [hΔc, hzero_leak, hle, hrA_posR, hbd2]
                · let lg₁ := lg.restrictSub a₁ W₁
                  let fl := SharedMultFormula.flattenXor lg₁
                  let act' := (fl.2.2.map fun p => (p.1, p.2, hq')) ++ hlRestrictAct a₁ W₁ rest
                  have hS'_eq : hlSumActSize act' = lg.andSize + S_rest := by
                    dsimp only [act']
                    rw [hlSumActSize_append, hlSumActSize_map, SharedMultFormula.flattenXor_andSize,
                      lg.restrictSub_andSize, hlSumActSize_restrictSub]
                  have hbad'_eq : hlSumActBad M₀ θ sch (m' + 2) act' =
                      hlBadA M₀ θ sch (m' + 2) hq' lg + hlSumActBad M₀ θ sch (m' + 2) rest := by
                    dsimp only [act']
                    rw [hlSumActBad_append, hlSumActBad_map, hlBadA_flattenXor,
                      hlBadA_restrictSub, hlSumActBad_restrictSub]
                  obtain ⟨b, c₂, hres, hc₂⟩ := ih (hlSumActSize act') (by omega)
                    (L.comp W₁.subtype + fl.1) ((L a₁ + c₀) + fl.2.1) act' le_rfl
                  refine ⟨b, Δc + c₂, hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_, ?_⟩
                  · refine hasConstRestriction_congr' (fun w : W₁ => ?_) hres
                    dsimp only [act']
                    rw [hlEvalAct_map_append, SharedMultFormula.flattenXor_eval, hlEvalAct_restrictSub]
                    have hge : U_f.eval (a₁ + w.val) * V_f.eval (a₁ + w.val) = lg.eval (a₁ + w.val) := by
                      rw [hQ_eval (a₁ + w.val), hsm_c w, one_mul]
                    simp only [lg₁, SharedMultFormula.restrictSub_eval, hlEvalAct,
                      List.map_cons, List.sum_cons, hge]; ring
                  · rw [hS'_eq, hbad'_eq] at hc₂; rw [hS_eq, hbad_eq, hbadQ]
                    have hs_split : (sQ : ℝ) = ((sm.andSize + 1 : ℕ) : ℝ) + (lg.andSize : ℝ) := by
                      exact_mod_cast (show sQ = (sm.andSize + 1) + lg.andSize by omega)
                    rw [Nat.cast_add lg.andSize S_rest, Nat.cast_add (hlBadA M₀ θ sch (m' + 2) hq' lg) _, mul_add] at hc₂
                    rw [Nat.cast_add Δc c₂, Nat.cast_add sQ S_rest,
                      Nat.cast_add (hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) sm + hlBadA M₀ θ sch (m' + 2) hq' lg) _,
                      Nat.cast_add (hlBadS M₀ θ sch (m' + 1) (sch.H_B (m' + 1)) sm) _, mul_add]
                    rw [hs_split, mul_add]
                    linarith only [hΔc, hzero_leak, hc₂]
    let fl := SharedMultFormula.flattenXor F
    let act₀ := fl.2.2.map fun p => (p.1, p.2, h)
    obtain ⟨b, c, hres, hc⟩ := hqueue F.andSize fl.1 fl.2.1 act₀
      (by dsimp only [act₀]; rw [hlSumActSize_map, SharedMultFormula.flattenXor_andSize])
    refine ⟨b, c, hasConstRestriction_congr' (fun x => ?_) hres, ?_⟩
    · dsimp only [act₀]
      have hmap : ((fl.2.2.map fun p => (p.1, p.2, h)).map fun t => t.1.eval x * t.2.1.eval x).sum =
          SharedMultFormula.evalPairList fl.2.2 x := by
        induction fl.2.2 with
        | nil => rfl
        | cons p ps ihp => simp only [List.map_cons, List.sum_cons, SharedMultFormula.evalPairList] at ihp ⊢; rw [ihp]
      simp only [hlEvalAct, hmap]; exact SharedMultFormula.flattenXor_eval F x
    · dsimp only [act₀] at hc
      rw [hlSumActSize_map, SharedMultFormula.flattenXor_andSize,
        hlSumActBad_map, hlBadA_flattenXor] at hc
      exact hc

end Part1B_HeavyLightTheoremA

/-!
## Part 1C: Closed-Form Contraction, Static-OrigBal Phase `t.2`, Dyadic Bootstrap & Theorem B
-/

section Part1C1_ClosedFormContraction

/-- Exact algebraic contraction of `exactStepMu` (for `R ∈ [2θ, 11/20]`, `η ≤ R^2 / 100`, `j ≤ R / 4`,
`rPrev ≤ R`): `exactStepMu (R + η) rPrev θ j + η ≤ R * (1 - R / 5)`. -/
private lemma hl_exactStepMu_contraction {θ R η j rPrev : ℚ}
    (hθ_pos : 0 < θ) (h2θ_le : 2 * θ ≤ R) (hR_hi : R ≤ 11 / 20)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ R ^ 2 / 100)
    (hj_nn : 0 ≤ j) (hj_le : j ≤ R / 4)
    (hr_nn : 0 ≤ rPrev) (hr_le : rPrev ≤ R) :
    exactStepMu (R + η) rPrev θ j + η ≤ R * (1 - R / 5) := by
  set R' : ℚ := R + η
  have hR_pos : 0 < R := by linarith
  have hR'_lt1 : R' < 1 := by dsimp only [R']; nlinarith
  have h2mR'_pos : 0 < 2 - R' := by linarith
  have h1mR2_pos : 0 < 1 - R / 2 := by linarith
  rw [← le_sub_iff_add_le]
  unfold exactStepMu
  simp only [max_le_iff]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [R']; nlinarith
  · have h1 : (2 - 2 * R') / (2 - R') * rPrev ≤ (2 - 2 * R') / (2 - R') * R :=
      mul_le_mul_of_nonneg_left hr_le (div_nonneg (by linarith) (le_of_lt h2mR'_pos))
    have h2 : (2 - 2 * R') / (2 - R') * R + η ≤ R * (1 - R / 5) := by
      have hmul : ((2 - 2 * R') / (2 - R') * R + η) * (2 - R') =
          (2 - 2 * R') * R + η * (2 - R') := by
        have hne : 2 - R' ≠ 0 := ne_of_gt h2mR'_pos; field_simp [hne]
      have hineq : (2 - 2 * R') * R + η * (2 - R') ≤ R * (1 - R / 5) * (2 - R') := by
        dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le]
      nlinarith only [hmul, hineq, h2mR'_pos]
    linarith only [h1, h2]
  · have h1 : (1 - R') / (2 - R') * rPrev ≤ (1 - R') / (2 - R') * R :=
      mul_le_mul_of_nonneg_left hr_le (div_nonneg (by linarith) (le_of_lt h2mR'_pos))
    have h2 : R' / 2 + (1 - R') / (2 - R') * R + η ≤ R * (1 - R / 5) := by
      have hden : 0 < 2 * (2 - R') := by linarith
      have hmul : (R' / 2 + (1 - R') / (2 - R') * R + η) * (2 * (2 - R')) =
          (R' + 2 * η) * (2 - R') + 2 * (1 - R') * R := by
        have hne : 2 - R' ≠ 0 := ne_of_gt h2mR'_pos; field_simp [hne]; ring
      have hineq : (R' + 2 * η) * (2 - R') + 2 * (1 - R') * R ≤
          R * (1 - R / 5) * (2 * (2 - R')) := by
        dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le]
      nlinarith only [hmul, hineq, hden]
    linarith only [h1, h2]
  · have h1 : (1 - R') / (1 - θ) * rPrev ≤ (1 - R') / (1 - R / 2) * R := by
      have ha : (1 - R') / (1 - θ) ≤ (1 - R') / (1 - R / 2) :=
        div_le_div_of_nonneg_left (by linarith) h1mR2_pos (by linarith)
      have hb : (1 - R') / (1 - θ) * rPrev ≤ (1 - R') / (1 - R / 2) * rPrev :=
        mul_le_mul_of_nonneg_right ha hr_nn
      have hc : (1 - R') / (1 - R / 2) * rPrev ≤ (1 - R') / (1 - R / 2) * R :=
        mul_le_mul_of_nonneg_left hr_le (div_nonneg (by linarith) (le_of_lt h1mR2_pos))
      linarith only [hb, hc]
    have h2 : (1 - R') / (1 - R / 2) * R + η ≤ R * (1 - R / 5) := by
      have hmul : ((1 - R') / (1 - R / 2) * R + η) * (1 - R / 2) =
          (1 - R') * R + η * (1 - R / 2) := by
        have h2m : 1 - R / 2 = (2 - R) / 2 := by ring
        have hne : 2 - R ≠ 0 := by linarith
        rw [h2m]; field_simp [hne]
      have hineq : (1 - R') * R + η * (1 - R / 2) ≤ R * (1 - R / 5) * (1 - R / 2) := by
        dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le]
      nlinarith only [hmul, hineq, h1mR2_pos]
    linarith only [h1, h2]
  · have h1 : (1 - R') / (1 - θ) * rPrev / 2 ≤ (1 - R') / (1 - R / 2) * R / 2 := by
      have ha : (1 - R') / (1 - θ) ≤ (1 - R') / (1 - R / 2) :=
        div_le_div_of_nonneg_left (by linarith) h1mR2_pos (by linarith)
      have hb : (1 - R') / (1 - θ) * rPrev ≤ (1 - R') / (1 - R / 2) * R := by
        have h1' : (1 - R') / (1 - θ) * rPrev ≤ (1 - R') / (1 - R / 2) * rPrev :=
          mul_le_mul_of_nonneg_right ha hr_nn
        have h2' : (1 - R') / (1 - R / 2) * rPrev ≤ (1 - R') / (1 - R / 2) * R :=
          mul_le_mul_of_nonneg_left hr_le (div_nonneg (by linarith) (le_of_lt h1mR2_pos))
        linarith only [h1', h2']
      linarith only [hb]
    have h2 : R' / 2 + (1 - R') / (1 - R / 2) * R / 2 + η ≤ R * (1 - R / 5) := by
      have hden : 0 < 2 - R := by linarith
      have hmul : (R' / 2 + (1 - R') / (1 - R / 2) * R / 2 + η) * (2 - R) =
          (R' / 2 + η) * (2 - R) + (1 - R') * R := by
        have h2m : 1 - R / 2 = (2 - R) / 2 := by ring
        have hne : 2 - R ≠ 0 := ne_of_gt hden
        rw [h2m]; field_simp [hne]; ring
      have hineq : (R' / 2 + η) * (2 - R) + (1 - R') * R ≤ R * (1 - R / 5) * (2 - R) := by
        dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le]
      nlinarith only [hmul, hineq, hden]
    linarith only [h1, h2]
  · dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le, hr_nn, hr_le]
  · have hR'_pos : 0 < R' := by dsimp only [R']; linarith
    have h1 : R' * (1 + (1 - R') * j) ≤ R' * (1 + (1 - R') * (R / 4)) := by
      have : (1 - R') * j ≤ (1 - R') * (R / 4) := mul_le_mul_of_nonneg_left hj_le (by linarith)
      nlinarith only [this, hR'_pos]
    have h2 : (1 - R') * rPrev ≤ (1 - R') * R := mul_le_mul_of_nonneg_left hr_le (by linarith)
    have hprod_le : R' * (1 - R') ≤ R := by
      dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le]
    have h3 : (R' * (1 + (1 - R') * (R / 4)) + (1 - R') * R) / 2 + η ≤ R * (1 - R / 5) := by
      have hstep : R' * (1 + (1 - R') * (R / 4)) = R' + (R' * (1 - R')) * (R / 4) := by ring
      have hstep2 : R' * (1 + (1 - R') * (R / 4)) ≤ R' + R * (R / 4) := by
        rw [hstep]; nlinarith only [hprod_le, hR_pos]
      dsimp only [R'] at hstep2 ⊢
      nlinarith only [hstep2, hR_pos, hR_hi, hη_nn, hη_le]
    linarith only [h1, h2, h3]
  · dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le, hj_nn, hj_le]

/-- Elementary Bernoulli bound over `ℚ`: for `0 ≤ u ≤ 1` and `m : ℕ` with `1 ≤ (m : ℚ) * u`,
`(1 - u) ^ m ≤ 1 / 2`. -/
private lemma one_sub_pow_le_half_rat {u : ℚ} {m : ℕ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm : 1 ≤ (m : ℚ) * u) : (1 - u) ^ m ≤ 1 / 2 := by
  have hprod : ((1 - u) * (1 + u)) ^ m ≤ 1 := by
    have hle : (1 - u) * (1 + u) ≤ 1 := by nlinarith
    have hnn : 0 ≤ (1 - u) * (1 + u) := by nlinarith
    exact pow_le_one₀ hnn hle
  rw [mul_pow] at hprod
  have hbern : ∀ k : ℕ, 1 + (k : ℚ) * u ≤ (1 + u) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : 0 ≤ (k : ℚ) * u * u := by positivity
      nlinarith only [ih, hu0, h1]
  have h2 : (2 : ℚ) ≤ (1 + u) ^ m := by linarith only [hbern m, hm]
  have hnn : 0 ≤ (1 - u) ^ m := pow_nonneg (by linarith) m
  nlinarith only [hprod, h2, hnn]

/-- Uniform Heavy-Light schedule at scale `q := ⌈1/θ⌉`: `H_B = q`, `H_A = (log₂ q + 4) * q`. -/
def hlUniformSch (q : ℕ) : HLSchedule where
  H_B := fun _ => q
  H_A := fun _ => (Nat.log 2 q + 4) * q

/-- Closed-form Stage-1 upper bound for `hlRateS1`. -/
private lemma hlRateS1_le_closed {M₀ : ℕ} {θ : ℚ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2) (hM₀ : 4 ≤ θ * (M₀ : ℚ))
    (hη_le : 2 / (θ * (M₀ : ℚ)) ≤ θ / 2) (h : ℕ) :
    hlRateS1 M₀ θ h ≤ max (1 / 2 + 1 / (M₀ : ℚ)) ((1 - θ) ^ (h + 1) + (2 / (θ * (M₀ : ℚ))) / θ) := by
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  have hM₀_pos : (0 : ℚ) < (M₀ : ℚ) := by
    by_contra h0; push Not at h0
    have hle0 : (M₀ : ℚ) ≤ 0 := h0
    have : θ * (M₀ : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hθ_pos) hle0
    linarith
  have hη_nn : 0 ≤ ηM := div_nonneg (by norm_num) (mul_nonneg (le_of_lt hθ_pos) (le_of_lt hM₀_pos))
  induction h with
  | zero =>
    unfold hlRateS1; dsimp only
    refine le_trans (min_le_right _ _) (max_le (le_max_left _ _) ?_)
    have hη_le_div : ηM ≤ ηM / θ := by
      rw [le_div_iff₀ hθ_pos]; nlinarith only [hθ_le, hη_nn]
    exact le_trans (by rw [pow_one]; linarith only [hη_le_div]) (le_max_right _ _)
  | succ h ih =>
    unfold hlRateS1; dsimp only
    refine le_trans (min_le_right _ _) (max_le (le_max_left _ _) ?_)
    have h1m_nn : 0 ≤ 1 - θ := by linarith
    have hstep : (1 - θ) * hlRateS1 M₀ θ h + ηM ≤
        (1 - θ) * max (1 / 2 + 1 / (M₀ : ℚ)) ((1 - θ) ^ (h + 1) + ηM / θ) + ηM := by
      nlinarith only [ih, h1m_nn]
    refine le_trans hstep ?_
    rcases le_total (1 / 2 + 1 / (M₀ : ℚ)) ((1 - θ) ^ (h + 1) + ηM / θ) with hle | hle
    · rw [max_eq_right hle]
      have hid : (1 - θ) * ((1 - θ) ^ (h + 1) + ηM / θ) + ηM =
          (1 - θ) ^ (h + 2) + ηM / θ := by
        have hθne : θ ≠ 0 := ne_of_gt hθ_pos
        rw [pow_succ']; field_simp [hθne]; ring
      rw [hid]; exact le_max_right _ _
    · rw [max_eq_left hle]
      have hinv_nn : (0 : ℚ) ≤ 1 / (M₀ : ℚ) := div_nonneg zero_le_one (le_of_lt hM₀_pos)
      have hdrop : (1 - θ) * (1 / 2 + 1 / (M₀ : ℚ)) + ηM ≤ 1 / 2 + 1 / (M₀ : ℚ) := by
        nlinarith only [hη_le, hθ_pos, hinv_nn]
      exact le_trans hdrop (le_max_left _ _)

/-- Closed-form single-stage contraction for `hlRateSStep`: when `R ∈ [2θ, 11/20]`,
`ηM / θ ≤ R^2 / 100`, and `(1 - θ)^HA ≤ R / 4`, after `h` steps `hlRateSStep` drops to
`≤ max (R * (1 - R / 5)) ((1 - θ)^(h+1) * R + ηM / θ)` (and stays `≤ R`). -/
private lemma hlRateSStep_le_closed {M₀ HA : ℕ} {θ R : ℚ}
    (hθ_pos : 0 < θ) (h2θ_le : 2 * θ ≤ R) (hR_hi : R ≤ 11 / 20)
    (hη_div_le : (2 / (θ * (M₀ : ℚ))) / θ ≤ R ^ 2 / 100)
    (hj_le : (1 - θ) ^ HA ≤ R / 4) (h : ℕ) :
    hlRateSStep M₀ θ HA R h ≤ R ∧
    hlRateSStep M₀ θ HA R h ≤ max (R * (1 - R / 5)) ((1 - θ) ^ (h + 1) * R + (2 / (θ * (M₀ : ℚ))) / θ) := by
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  set C : ℚ := R * (1 - R / 5)
  have hR_pos : 0 < R := by linarith
  have hθ_lt : θ < 1 / 2 := by linarith
  have h1m_nn : 0 ≤ 1 - θ := by linarith
  have hη_nn : 0 ≤ ηM := div_nonneg (by norm_num) (mul_nonneg (le_of_lt hθ_pos) (Nat.cast_nonneg M₀))
  have hη_le_div : ηM ≤ ηM / θ := by rw [le_div_iff₀ hθ_pos]; nlinarith only [hθ_lt, hη_nn]
  have hη_le : ηM ≤ R ^ 2 / 100 := le_trans hη_le_div hη_div_le
  have hη_le_θC : ηM ≤ θ * C := by
    have h1 : ηM ≤ (R ^ 2 / 100) * θ := (div_le_iff₀ hθ_pos).mp hη_div_le
    have h2 : R ^ 2 / 100 ≤ C := by dsimp only [C]; nlinarith only [hR_pos, hR_hi]
    nlinarith only [h1, h2, hθ_pos]
  have hη_le_θR : ηM ≤ θ * R := by
    have hC_le_R : C ≤ R := by dsimp only [C]; nlinarith only [hR_pos]
    nlinarith only [hη_le_θC, hC_le_R, hθ_pos]
  have hR'_lt1 : R + ηM < 1 := by nlinarith only [hR_pos, hR_hi, hη_le]
  have hθ_le_C : θ ≤ C := by dsimp only [C]; nlinarith only [h2θ_le, hR_hi, hR_pos]
  have hC_le_R : C ≤ R := by dsimp only [C]; nlinarith only [hR_pos]
  have hj_nn : 0 ≤ (1 - θ) ^ HA := pow_nonneg h1m_nn HA
  induction h with
  | zero =>
    unfold hlRateSStep; dsimp only; rw [if_pos hR'_lt1]
    have hmu : exactStepMu (R + ηM) R θ ((1 - θ) ^ HA) + ηM ≤ C :=
      hl_exactStepMu_contraction hθ_pos h2θ_le hR_hi hη_nn hη_le hj_nn hj_le (le_of_lt hR_pos) le_rfl
    constructor
    · refine le_trans (min_le_right _ _) (max_le (by linarith) (max_le (le_trans hmu hC_le_R) ?_))
      linarith only [hη_le_θR]
    · refine le_trans (min_le_right _ _) (max_le (le_trans hθ_le_C (le_max_left _ _))
        (max_le (le_trans hmu (le_max_left _ _)) ?_))
      refine le_trans ?_ (le_max_right _ _)
      rw [pow_one]; linarith only [hη_le_div]
  | succ h ih =>
    unfold hlRateSStep; dsimp only; rw [if_pos hR'_lt1]
    set rPrev := hlRateSStep M₀ θ HA R h
    have hr_nn : 0 ≤ rPrev := by
      have : hlRateSStep M₀ θ HA R h ≥ 0 := by
        cases h with
        | zero =>
          unfold hlRateSStep; dsimp only; rw [if_pos hR'_lt1]
          exact le_min zero_le_one (le_trans (le_of_lt hθ_pos) (le_max_left _ _))
        | succ h' =>
          unfold hlRateSStep; dsimp only; rw [if_pos hR'_lt1]
          exact le_min zero_le_one (le_trans (le_of_lt hθ_pos) (le_max_left _ _))
      exact this
    have hmu : exactStepMu (R + ηM) rPrev θ ((1 - θ) ^ HA) + ηM ≤ C :=
      hl_exactStepMu_contraction hθ_pos h2θ_le hR_hi hη_nn hη_le hj_nn hj_le hr_nn ih.1
    constructor
    · refine le_trans (min_le_right _ _) (max_le (by linarith) (max_le (le_trans hmu hC_le_R) ?_))
      nlinarith only [ih.1, h1m_nn, hη_le_θR]
    · refine le_trans (min_le_right _ _) (max_le (le_trans hθ_le_C (le_max_left _ _))
        (max_le (le_trans hmu (le_max_left _ _)) ?_))
      have hstep : (1 - θ) * rPrev + ηM ≤
          (1 - θ) * max C ((1 - θ) ^ (h + 1) * R + ηM / θ) + ηM := by
        nlinarith only [ih.2, h1m_nn]
      refine le_trans hstep ?_
      rcases le_total C ((1 - θ) ^ (h + 1) * R + ηM / θ) with hle | hle
      · rw [max_eq_right hle]
        have hid : (1 - θ) * ((1 - θ) ^ (h + 1) * R + ηM / θ) + ηM =
            (1 - θ) ^ (h + 2) * R + ηM / θ := by
          have hθne : θ ≠ 0 := ne_of_gt hθ_pos
          rw [pow_succ']; field_simp [hθne]; ring
        rw [hid]; exact le_max_right _ _
      · rw [max_eq_left hle]
        have hdrop : (1 - θ) * C + ηM ≤ C := by linarith only [hη_le_θC]
        exact le_trans hdrop (le_max_left _ _)

/-- Computable first Heavy-Light stage `m ∈ [1, k + 1]` reaching rate `≤ 2 * θ`. -/
def hlFirstStage (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    if hlRateS M₀ θ sch (k + 2) (sch.H_B (k + 2)) ≤ 2 * θ then
      if hlRateS M₀ θ sch (hlFirstStage M₀ θ sch k) (sch.H_B (hlFirstStage M₀ θ sch k)) ≤ 2 * θ then
        hlFirstStage M₀ θ sch k
      else k + 2
    else hlFirstStage M₀ θ sch k

private lemma hlFirstStage_bounds (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (k : ℕ) :
    1 ≤ hlFirstStage M₀ θ sch k ∧ hlFirstStage M₀ θ sch k ≤ k + 1 := by
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    unfold hlFirstStage; split_ifs <;> omega

private lemma hlFirstStage_achieves (M₀ : ℕ) (θ : ℚ) (sch : HLSchedule) (k : ℕ)
    (hex : ∃ m, 1 ≤ m ∧ m ≤ k + 1 ∧ hlRateS M₀ θ sch m (sch.H_B m) ≤ 2 * θ) :
    hlRateS M₀ θ sch (hlFirstStage M₀ θ sch k) (sch.H_B (hlFirstStage M₀ θ sch k)) ≤ 2 * θ := by
  induction k with
  | zero =>
    rcases hex with ⟨m, hm1, hmle, hle⟩
    have hm : m = 1 := by omega
    subst hm; exact hle
  | succ k ih =>
    unfold hlFirstStage; split_ifs with h1 h2
    · exact h2
    · exact h1
    · rcases hex with ⟨m, hm1, hmle, hle⟩
      have hlt : m ≤ k + 1 := by
        by_contra hgt
        have : m = k + 2 := by omega
        subst this; exact h1 hle
      exact ih ⟨m, hm1, hlt, hle⟩

/-- **Closed-Form Heavy-Light Contraction Theorem (`hl_uniform_contraction`):**
For EVERY rational `0 < θ ≤ 1 / 4`, with `q := Nat.ceil (1 / θ)`, `M₀ := 50 * q ^ 4`,
`sch := hlUniformSch q`, and computable stage `S := hlFirstStage M₀ θ sch (3 * q)`:
1. `1 ≤ S ≤ 3 * q + 1`,
2. `4 ≤ θ * M₀`,
3. `hlRateS M₀ θ sch S q ≤ 2 * θ`!! -/
theorem hl_uniform_contraction {θ : ℚ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 4) :
    let q := Nat.ceil (1 / θ)
    let M₀ := 50 * q ^ 4
    let sch := hlUniformSch q
    let S := hlFirstStage M₀ θ sch (3 * q)
    1 ≤ S ∧ S ≤ 3 * q + 1 ∧ 4 ≤ θ * (M₀ : ℚ) ∧ hlRateS M₀ θ sch S q ≤ 2 * θ := by
  intro q M₀ sch S
  have h1div_ge4 : (4 : ℚ) ≤ 1 / θ := by
    rw [le_div_iff₀ hθ_pos]; linarith
  have hq_ge : (1 / θ : ℚ) ≤ (q : ℚ) := Nat.le_ceil (1 / θ)
  have hq_ge4 : 4 ≤ q := by
    have : (4 : ℚ) ≤ (q : ℚ) := le_trans h1div_ge4 hq_ge
    exact_mod_cast this
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have hqθ_ge1 : (1 : ℚ) ≤ (q : ℚ) * θ := (div_le_iff₀ hθ_pos).mp hq_ge
  have hinvq_le_θ : (1 : ℚ) / (q : ℚ) ≤ θ := (div_le_iff₀ hq_pos).mpr (by linarith only [hqθ_ge1])
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  have hθ4M₀ : (50 : ℚ) ≤ θ ^ 4 * (M₀ : ℚ) := by
    have hq4 : (1 : ℚ) ≤ (q : ℚ) ^ 4 * θ ^ 4 := by
      have : ((1 : ℚ)) ^ 4 ≤ ((q : ℚ) * θ) ^ 4 := pow_le_pow_left₀ zero_le_one hqθ_ge1 4
      rw [mul_pow] at this; simpa using this
    have hM₀_eq : (M₀ : ℚ) = 50 * (q : ℚ) ^ 4 := by dsimp only [M₀]; push_cast; ring
    rw [hM₀_eq]; nlinarith only [hq4]
  have h4_le_θM₀ : 4 ≤ θ * (M₀ : ℚ) := by
    have hθ3 : θ ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hθ_pos) (by linarith)
    have hM₀_nn : (0 : ℚ) ≤ (M₀ : ℚ) := Nat.cast_nonneg M₀
    have hmul_eq : θ ^ 4 * (M₀ : ℚ) = θ ^ 3 * (θ * (M₀ : ℚ)) := by ring
    have hle1 : θ ^ 3 * (θ * (M₀ : ℚ)) ≤ 1 * (θ * (M₀ : ℚ)) :=
      mul_le_mul_of_nonneg_right hθ3 (mul_nonneg (le_of_lt hθ_pos) hM₀_nn)
    linarith only [hθ4M₀, hmul_eq, hle1]
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  have hη_div_le_θ2 : ηM / θ ≤ (2 * θ) ^ 2 / 100 := by
    have hden_pos : 0 < θ ^ 2 * (M₀ : ℚ) := mul_pos (pow_pos hθ_pos 2) (by exact_mod_cast hM₀_pos)
    have heq : ηM / θ = 2 / (θ ^ 2 * (M₀ : ℚ)) := by
      dsimp only [ηM]; field_simp [ne_of_gt hθ_pos]
    rw [heq, div_le_div_iff₀ hden_pos (by norm_num)]
    have : (2 * θ) ^ 2 * (θ ^ 2 * (M₀ : ℚ)) = 4 * (θ ^ 4 * (M₀ : ℚ)) := by ring
    linarith only [hθ4M₀, this]
  have hη_le_half_θ : ηM ≤ θ / 2 := by
    have h1 : ηM ≤ ((2 * θ) ^ 2 / 100) * θ := (div_le_iff₀ hθ_pos).mp hη_div_le_θ2
    nlinarith only [h1, hθ_pos, hθ_le]
  have hpow_q_le : (1 - θ) ^ q ≤ 1 / 2 :=
    one_sub_pow_le_half_rat (le_of_lt hθ_pos) (by linarith) hqθ_ge1
  set L : ℕ := Nat.log 2 q
  have hpow_HA_le : (1 - θ) ^ ((L + 4) * q) ≤ θ / 2 := by
    rw [mul_comm, pow_mul]
    have h1 : ((1 - θ) ^ q) ^ (L + 4) ≤ (1 / 2 : ℚ) ^ (L + 4) :=
      pow_le_pow_left₀ (pow_nonneg (by linarith) q) hpow_q_le (L + 4)
    have hq_lt : q < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) q
    have h2L : (8 : ℚ) * (q : ℚ) ≤ (2 : ℚ) ^ (L + 4) := by
      have hnat : 8 * q ≤ 2 ^ (L + 4) := by
        have : 2 ^ (L + 4) = 8 * 2 ^ (L + 1) := by rw [show L + 4 = (L + 1) + 3 by omega, pow_add]; ring
        omega
      exact_mod_cast hnat
    have hpow_eq : (1 / 2 : ℚ) ^ (L + 4) = 1 / (2 : ℚ) ^ (L + 4) := by rw [one_div, inv_pow, one_div]
    have h2 : (1 : ℚ) / (2 : ℚ) ^ (L + 4) ≤ 1 / (8 * (q : ℚ)) :=
      one_div_le_one_div_of_le (by positivity) h2L
    have h3 : (1 : ℚ) / (8 * (q : ℚ)) ≤ θ / 2 := by
      have : (1 : ℚ) / (8 * (q : ℚ)) = (1 / 8) * (1 / (q : ℚ)) := by ring
      rw [this]; nlinarith only [hinvq_le_θ, hθ_pos]
    linarith only [h1, hpow_eq, h2, h3]
  -- Stage 1 at `h = q` is `≤ 11 / 20`!
  have hr1_le : hlRateS M₀ θ sch 1 q ≤ 11 / 20 := by
    have hcl := hlRateS1_le_closed hθ_pos (by linarith) h4_le_θM₀ hη_le_half_θ q
    have h1M₀ : (1 : ℚ) / (M₀ : ℚ) ≤ 1 / 100 := by
      have h100 : (100 : ℚ) ≤ (M₀ : ℚ) := by
        have hnat : 100 ≤ M₀ := by
          have : 4 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq_ge4 4
          dsimp only [M₀]; omega
        exact_mod_cast hnat
      exact one_div_le_one_div_of_le (by norm_num) h100
    have hη_div_1400 : ηM / θ ≤ 1 / 400 := by nlinarith only [hη_div_le_θ2, hθ_pos, hθ_le]
    have hpow_q1 : (1 - θ) ^ (q + 1) ≤ 1 / 2 := by
      rw [pow_succ]; nlinarith only [hpow_q_le, hθ_pos, hθ_le]
    change hlRateS1 M₀ θ q ≤ 11 / 20
    exact le_trans hcl (max_le (by linarith) (by linarith))
  -- Reciprocal induction on `k`: either some stage `m ≤ k + 1` hits `≤ 2θ`, or `1 / r_{k+1} ≥ 20/11 + k/5`!
  have hrec : ∀ k : ℕ,
      (∃ m, 1 ≤ m ∧ m ≤ k + 1 ∧ hlRateS M₀ θ sch m q ≤ 2 * θ) ∨
      (2 * θ < hlRateS M₀ θ sch (k + 1) q ∧ hlRateS M₀ θ sch (k + 1) q ≤ 11 / 20 ∧
        (20 / 11 : ℚ) + (k : ℚ) / 5 ≤ 1 / hlRateS M₀ θ sch (k + 1) q) := by
    intro k; induction k with
    | zero =>
      by_cases h1 : hlRateS M₀ θ sch 1 q ≤ 2 * θ
      · exact Or.inl ⟨1, le_rfl, le_rfl, h1⟩
      · right; refine ⟨lt_of_not_ge h1, hr1_le, ?_⟩
        have hr1_pos : 0 < hlRateS M₀ θ sch 1 q := by linarith [lt_of_not_ge h1]
        have hinv : (20 / 11 : ℚ) ≤ 1 / hlRateS M₀ θ sch 1 q := by
          rw [le_div_iff₀ hr1_pos]; linarith
        simpa using hinv
    | succ k ih =>
      rcases ih with ⟨m, hm1, hmle, hle⟩ | ⟨hgt, hhi, hinv⟩
      · exact Or.inl ⟨m, hm1, by omega, hle⟩
      · set R := hlRateS M₀ θ sch (k + 1) q
        have hR_pos : 0 < R := by linarith
        have hη_R : ηM / θ ≤ R ^ 2 / 100 := by
          have : (2 * θ) ^ 2 ≤ R ^ 2 := by nlinarith only [hgt, hθ_pos]
          linarith only [hη_div_le_θ2, this]
        have hj_R : (1 - θ) ^ ((L + 4) * q) ≤ R / 4 := by linarith only [hpow_HA_le, hgt]
        have hcl := hlRateSStep_le_closed (M₀ := M₀) (HA := (L + 4) * q) hθ_pos (le_of_lt hgt)
          hhi hη_R hj_R q
        have hnext_le : hlRateS M₀ θ sch (k + 2) q ≤ R * (1 - R / 5) := by
          have h1 : (1 - θ) ^ (q + 1) * R + ηM / θ ≤ R * (1 - R / 5) := by
            have hpow_q1 : (1 - θ) ^ (q + 1) ≤ 1 / 2 := by
              rw [pow_succ]; nlinarith only [hpow_q_le, hθ_pos, hθ_le]
            nlinarith only [hpow_q1, hR_pos, hhi, hη_R]
          exact le_trans hcl.2 (max_le le_rfl h1)
        by_cases h2 : hlRateS M₀ θ sch (k + 2) q ≤ 2 * θ
        · exact Or.inl ⟨k + 2, by omega, le_rfl, h2⟩
        · right
          have hnext_gt : 2 * θ < hlRateS M₀ θ sch (k + 2) q := lt_of_not_ge h2
          have hnext_pos : 0 < hlRateS M₀ θ sch (k + 2) q := by linarith
          refine ⟨hnext_gt, le_trans hcl.1 hhi, ?_⟩
          have hprod : hlRateS M₀ θ sch (k + 2) q * (1 / R + 1 / 5) ≤ 1 := by
            have h1 : hlRateS M₀ θ sch (k + 2) q * (1 / R + 1 / 5) ≤
                (R * (1 - R / 5)) * (1 / R + 1 / 5) :=
              mul_le_mul_of_nonneg_right hnext_le (by positivity)
            have hid : (R * (1 - R / 5)) * (1 / R + 1 / 5) = 1 - R ^ 2 / 25 := by
              field_simp [ne_of_gt hR_pos]; ring
            have : 0 ≤ R ^ 2 / 25 := by positivity
            linarith only [h1, hid, this]
          have hinv_step : 1 / R + 1 / 5 ≤ 1 / hlRateS M₀ θ sch (k + 2) q := by
            rw [le_div_iff₀ hnext_pos]; linarith only [hprod]
          push_cast; linarith only [hinv, hinv_step]
  have hex : ∃ m, 1 ≤ m ∧ m ≤ 3 * q + 1 ∧ hlRateS M₀ θ sch m (sch.H_B m) ≤ 2 * θ := by
    rcases hrec (3 * q) with ⟨m, hm1, hmle, hle⟩ | ⟨hgt, _, hinv⟩
    · exact ⟨m, hm1, hmle, hle⟩
    · exfalso
      have hpos : 0 < hlRateS M₀ θ sch (3 * q + 1) q := by linarith
      have hlt_inv : 1 / hlRateS M₀ θ sch (3 * q + 1) q < (q : ℚ) / 2 := by
        rw [div_lt_iff₀ hpos]
        have h1 : 1 ≤ (q : ℚ) * θ := hqθ_ge1
        nlinarith only [hgt, h1, hq_pos]
      have h3q : (20 / 11 : ℚ) + ((3 * q : ℕ) : ℚ) / 5 ≥ (q : ℚ) / 2 := by
        push_cast; linarith only [hq_pos]
      linarith only [hinv, hlt_inv, h3q]
  have hb := hlFirstStage_bounds M₀ θ sch (3 * q)
  exact ⟨hb.1, hb.2, h4_le_θM₀, hlFirstStage_achieves M₀ θ sch (3 * q) hex⟩

/-- Exact additive `spineDeg` multiplier for `hlBadA` / `hlBadS` along a Heavy-Light schedule! -/
def hlMultS (sch : HLSchedule) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, h => h + 1
  | m + 2, h => ((h + 1) * (sch.H_A (m + 2) + 1) + 1) * hlMultS sch (m + 1) (sch.H_B (m + 1))

def hlMultA (sch : HLSchedule) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | m + 2, h => (h + 1) * hlMultS sch (m + 1) (sch.H_B (m + 1))

lemma hlMultS_pos (sch : HLSchedule) (m h : ℕ) : 1 ≤ hlMultS sch m h := by
  induction m generalizing h with
  | zero => exact le_rfl
  | succ m' ih =>
    cases m' with
    | zero => simp [hlMultS]
    | succ m'' =>
      unfold hlMultS
      have h1 : 1 ≤ (h + 1) * (sch.H_A (m'' + 2) + 1) + 1 := by omega
      have h2 := ih (sch.H_B (m'' + 1))
      exact Nat.mul_le_mul h1 h2

lemma hlMultA_pos (sch : HLSchedule) (m h : ℕ) : 1 ≤ hlMultA sch m h := by
  cases m with
  | zero => exact le_rfl
  | succ m' =>
    cases m' with
    | zero => exact le_rfl
    | succ m'' =>
      unfold hlMultA
      have h1 : 1 ≤ h + 1 := by omega
      exact Nat.mul_le_mul h1 (hlMultS_pos sch (m'' + 1) (sch.H_B (m'' + 1)))

lemma hlMultS_ge2_zero (sch : HLSchedule) (m'' : ℕ) :
    hlMultA sch (m'' + 2) (sch.H_A (m'' + 2)) + hlMultS sch (m'' + 1) (sch.H_B (m'' + 1)) =
      hlMultS sch (m'' + 2) 0 := by
  simp only [hlMultS, hlMultA]; ring

lemma hlMultS_ge2_succ (sch : HLSchedule) (m'' h' : ℕ) :
    hlMultA sch (m'' + 2) (sch.H_A (m'' + 2)) + hlMultS sch (m'' + 2) h' =
      hlMultS sch (m'' + 2) (h' + 1) := by
  simp only [hlMultS, hlMultA]; ring

lemma hlMultA_ge2_zero (sch : HLSchedule) (m'' : ℕ) :
    hlMultS sch (m'' + 1) (sch.H_B (m'' + 1)) = hlMultA sch (m'' + 2) 0 := by
  simp only [hlMultA]; ring

lemma hlMultA_ge2_succ (sch : HLSchedule) (m'' h' : ℕ) :
    hlMultS sch (m'' + 1) (sch.H_B (m'' + 1)) + hlMultA sch (m'' + 2) h' =
      hlMultA sch (m'' + 2) (h' + 1) := by
  simp only [hlMultA]; ring

/-- Exponential upper bound on the single-round `spineDeg` multiplier `hlMultS (hlUniformSch q) S q`
for `12 ≤ q`, `L := Nat.log 2 q`, `1 ≤ S ≤ 3 * q + 1`:
**`hlMultS (hlUniformSch q) S q ≤ 2 ^ (13 * L * q)`**!! -/
lemma hlMultS_uniform_le_pow {q S : ℕ} (hq : 12 ≤ q) (hS1 : 1 ≤ S) (hS_le : S ≤ 3 * q + 1) :
    hlMultS (hlUniformSch q) S q ≤ 2 ^ (13 * Nat.log 2 q * q) := by
  set L : ℕ := Nat.log 2 q
  have hL_ge3 : 3 ≤ L := by
    have h8 : 2 ^ 3 ≤ q := by omega
    exact Nat.le_log_of_pow_le (by omega) h8
  have hq_lt : q < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) q
  have hL4_le : L + 4 ≤ 2 ^ L := by
    have haux : ∀ n : ℕ, 3 ≤ n → n + 4 ≤ 2 ^ n := by
      intro n hn; induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : 3 ≤ k
        · have := ih hk; rw [pow_succ]; omega
        · have : k = 2 := by omega
          subst this; norm_num
    exact haux L hL_ge3
  have hstep_le : (q + 1) * ((L + 4) * q + 1) + 1 ≤ 2 ^ (3 * L + 3) := by
    have h1 : q + 1 ≤ 2 ^ (L + 1) := by omega
    have h2 : (L + 4) * q + 1 ≤ 2 ^ (2 * L + 1) := by
      have ha : (L + 4) * q ≤ 2 ^ L * (2 ^ (L + 1) - 1) :=
        Nat.mul_le_mul hL4_le (by omega)
      have hpos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ 2 (by omega)
      have hb : 2 ^ L * (2 ^ (L + 1) - 1) + 2 ^ L = 2 ^ (2 * L + 1) := by
        calc 2 ^ L * (2 ^ (L + 1) - 1) + 2 ^ L = 2 ^ L * (2 ^ (L + 1) - 1 + 1) := by ring
          _ = 2 ^ L * 2 ^ (L + 1) := by rw [Nat.sub_add_cancel hpos]
          _ = 2 ^ (2 * L + 1) := by rw [← pow_add]; congr 1; omega
      have h2L_ge1 : 1 ≤ 2 ^ L := Nat.one_le_pow _ 2 (by omega)
      omega
    have hmul : (q + 1) * ((L + 4) * q + 1) ≤ 2 ^ (3 * L + 2) := by
      calc (q + 1) * ((L + 4) * q + 1) ≤ 2 ^ (L + 1) * 2 ^ (2 * L + 1) := Nat.mul_le_mul h1 h2
        _ = 2 ^ (3 * L + 2) := by rw [← pow_add]; congr 1; omega
    have hpow_ge1 : 1 ≤ 2 ^ (3 * L + 2) := Nat.one_le_pow _ 2 (by omega)
    rw [show 3 * L + 3 = (3 * L + 2) + 1 by omega, pow_succ]
    omega
  have hstage : ∀ m : ℕ, hlMultS (hlUniformSch q) (m + 1) q ≤ (q + 1) * (2 ^ (3 * L + 3)) ^ m := by
    intro m; induction m with
    | zero => simp [hlMultS]
    | succ m ih =>
      unfold hlMultS; dsimp only [hlUniformSch]
      rw [pow_succ]
      calc ((q + 1) * ((L + 4) * q + 1) + 1) * hlMultS (hlUniformSch q) (m + 1) q
          ≤ 2 ^ (3 * L + 3) * ((q + 1) * (2 ^ (3 * L + 3)) ^ m) := Nat.mul_le_mul hstep_le ih
        _ = (q + 1) * ((2 ^ (3 * L + 3)) ^ m * 2 ^ (3 * L + 3)) := by ring
  obtain ⟨m, rfl⟩ : ∃ m, S = m + 1 := ⟨S - 1, by omega⟩
  have hm_le : m ≤ 3 * q := by omega
  have hbase : hlMultS (hlUniformSch q) (m + 1) q ≤ 2 ^ (L + 1 + (3 * L + 3) * (3 * q)) := by
    calc hlMultS (hlUniformSch q) (m + 1) q
        ≤ (q + 1) * (2 ^ (3 * L + 3)) ^ m := hstage m
      _ ≤ 2 ^ (L + 1) * (2 ^ (3 * L + 3)) ^ (3 * q) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by omega)) hm_le)
      _ = 2 ^ (L + 1 + (3 * L + 3) * (3 * q)) := by rw [← pow_mul, ← pow_add]
  refine le_trans hbase (Nat.pow_le_pow_right (by omega) ?_)
  have h9 : 9 * q ≤ 3 * L * q := by
    have : 9 ≤ 3 * L := by omega
    calc 9 * q ≤ (3 * L) * q := Nat.mul_le_mul_right q this
      _ = 3 * L * q := by ring
  have hL1 : L + 1 ≤ L * q := by
    have : 2 ≤ q := by omega
    have h2L : L * 2 ≤ L * q := Nat.mul_le_mul_left L this
    omega
  nlinarith only [h9, hL1]

end Part1C1_ClosedFormContraction

/-! ### Part 1C-2: Heavy-Light Phase `t.1` & Static-OrigBal Phase `t.2` (Zero Step/Depth Counters!) -/

section Part1C2_StaticOrigBalPhaseT2

universe u

/-- Heavy-Light Phase `t.1` quiescence: every big maximal `.none` gate has `hlBadS > ε · size`. -/
def HLPhaseT1Quiescent {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ_open : ℚ) (sch : HLSchedule) (S q : ℕ) (ε : ℚ) : OpenFormula U → Prop
  | .aff _ _ => True
  | .xor A B => HLPhaseT1Quiescent M₀ θ_open sch S q ε A ∧ HLPhaseT1Quiescent M₀ θ_open sch S q ε B
  | .mul .opened A B => HLPhaseT1Quiescent M₀ θ_open sch S q ε A ∧ HLPhaseT1Quiescent M₀ θ_open sch S q ε B
  | .mul .none A B =>
      M₀ ≤ A.andSize + B.andSize + 1 →
      ε * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) <
        (hlBadS M₀ θ_open sch S q (.mul A.toShared B.toShared) : ℚ)

private lemma exists_violating_maxNone_of_not_hlQuiescent {U : Type u} [AddCommGroup U] [Module F2 U]
    {M₀ S q : ℕ} {θ_open ε : ℚ} {sch : HLSchedule} {F : OpenFormula U}
    (hnot : ¬ HLPhaseT1Quiescent M₀ θ_open sch S q ε F) :
    ∃ (C : OpenCtx U) (A B : OpenFormula U),
      C.OnlyOpenedAbove ∧ C.plug (.mul .none A B) = F ∧
      M₀ ≤ A.andSize + B.andSize + 1 ∧
      (hlBadS M₀ θ_open sch S q (.mul A.toShared B.toShared) : ℚ) ≤
        ε * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) := by
  induction F with
  | aff _ _ => exact False.elim (hnot trivial)
  | xor A B ihA ihB =>
    by_cases hA : HLPhaseT1Quiescent M₀ θ_open sch S q ε A
    · have hB : ¬ HLPhaseT1Quiescent M₀ θ_open sch S q ε B := fun hB => hnot ⟨hA, hB⟩
      rcases ihB hB with ⟨C, X, Y, hC, hplug, hbig, hbad⟩
      exact ⟨.xorR A C, X, Y, hC, by simp [OpenCtx.plug, hplug], hbig, hbad⟩
    · rcases ihA hA with ⟨C, X, Y, hC, hplug, hbig, hbad⟩
      exact ⟨.xorL C B, X, Y, hC, by simp [OpenCtx.plug, hplug], hbig, hbad⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      by_cases hA : HLPhaseT1Quiescent M₀ θ_open sch S q ε A
      · have hB : ¬ HLPhaseT1Quiescent M₀ θ_open sch S q ε B := fun hB => hnot ⟨hA, hB⟩
        rcases ihB hB with ⟨C, X, Y, hC, hplug, hbig, hbad⟩
        exact ⟨.mulR .opened A C, X, Y, hC, by simp [OpenCtx.plug, hplug], hbig, hbad⟩
      · rcases ihA hA with ⟨C, X, Y, hC, hplug, hbig, hbad⟩
        exact ⟨.mulL .opened C B, X, Y, hC, by simp [OpenCtx.plug, hplug], hbig, hbad⟩
    | none =>
      unfold HLPhaseT1Quiescent at hnot; push Not at hnot
      exact ⟨.hole, A, B, trivial, rfl, hnot.1, hnot.2⟩

private lemma hl_mapLin_toShared {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin φ).toShared = F.toShared.restrictAffine 0 φ := by
  induction F with
  | aff L c => simp [OpenFormula.mapLin, OpenFormula.toShared, SharedMultFormula.restrictAffine]
  | xor _ _ ihA ihB => simp [OpenFormula.mapLin, OpenFormula.toShared, SharedMultFormula.restrictAffine, ihA, ihB]
  | mul _ _ _ ihA ihB => simp [OpenFormula.mapLin, OpenFormula.toShared, SharedMultFormula.restrictAffine, ihA, ihB]

private lemma hl_mapLin_eval {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (F : OpenFormula X) (y : Y) :
    (F.mapLin φ).eval y = F.eval (φ y) := by
  simp only [OpenFormula.eval, hl_mapLin_toShared, SharedMultFormula.restrictAffine_eval, zero_add]

private lemma hl_mapLin_andSize {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin φ).andSize = F.andSize := by
  simp only [OpenFormula.andSize, hl_mapLin_toShared, SharedMultFormula.restrictAffine_andSize]

private lemma hl_mapLin_noOpened {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) {F : OpenFormula X} (h : F.NoOpened) :
    (F.mapLin φ).NoOpened := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact False.elim h
    | none => exact ⟨ihA h.1, ihB h.2⟩

private lemma hl_mapLin_noOpenedInsideNone {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) {F : OpenFormula X} (h : F.NoOpenedInsideNone) :
    (F.mapLin φ).NoOpenedInsideNone := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | none => exact ⟨hl_mapLin_noOpened φ h.1, hl_mapLin_noOpened φ h.2⟩

private lemma sumBigUnmarked_mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (M₀ : ℕ) (φ : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin φ).sumBigUnmarked M₀ = F.sumBigUnmarked M₀ := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [OpenFormula.mapLin, OpenFormula.sumBigUnmarked, ihA, ihB]
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => simp [OpenFormula.mapLin, OpenFormula.sumBigUnmarked, ihA, ihB]
    | none => simp [OpenFormula.mapLin, OpenFormula.sumBigUnmarked]

/-- **Heavy-Light Phase `t.1` Quiescence Driver (`hl_phase_t1_quiescence`):**
Repeatedly forces violating big maximal `.none` gates constant using Heavy-Light Theorem A,
preserving `NoOpenedInsideNone`, `spineDeg 1`, and `sumBigUnmarked M₀` while paying
`c ≤ θ * (F.andSize - F'.andSize)`. -/
private lemma hl_phase_t1_quiescence {M₀ S q : ℕ} {θ θ_open ε : ℚ} {sch : HLSchedule}
    (hθo_pos : 0 < θ_open) (hθo_lt : θ_open < 1 / 2) (hM₀ : 4 ≤ θ_open * (M₀ : ℚ))
    (_hθ_nn : 0 ≤ θ)
    (hrate : hlRateS M₀ θ_open sch S q + ε + 1 / (M₀ : ℚ) ≤ θ) :
    ∀ (sz : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : OpenFormula U), F.andSize ≤ sz → F.NoOpenedInsideNone →
      ∃ (c : ℕ) (a : U) (W : Submodule F2 U) (F' : OpenFormula W),
        Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
        (∀ w : W, F'.eval w = F.eval (a + w.val)) ∧
        F'.NoOpenedInsideNone ∧
        HLPhaseT1Quiescent M₀ θ_open sch S q ε F' ∧
        F'.andSize ≤ F.andSize ∧
        F'.sumBigUnmarked M₀ ≤ F.sumBigUnmarked M₀ ∧
        spineDeg 1 F' ≤ spineDeg 1 F ∧
        (c : ℝ) ≤ (θ : ℝ) * ((F.andSize - F'.andSize : ℕ) : ℝ) := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | h sz ih =>
    intro U _ _ _ F hsz hno
    by_cases hq : HLPhaseT1Quiescent M₀ θ_open sch S q ε F
    · refine ⟨0, 0, ⊤, F.restrictSub 0 ⊤, by simp, fun w => by simp [OpenFormula.restrictSub_eval],
        OpenFormula.restrictSub_noOpenedInsideNone 0 ⊤ hno, ?_, by simp,
        by rw [OpenFormula.restrictSub_sumBigUnmarked],
        by simp [spineDeg_restrictSub], by simp⟩
      have hq' : ∀ G : OpenFormula U, HLPhaseT1Quiescent M₀ θ_open sch S q ε G →
          HLPhaseT1Quiescent M₀ θ_open sch S q ε (G.restrictSub 0 ⊤) := by
        intro G; induction G with
        | aff _ _ => intro _; trivial
        | xor _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
        | mul tag A B ih1 ih2 =>
          cases tag with
          | opened => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
          | none =>
            intro h hbig
            have hsh : (OpenFormula.mul .none A B).toShared.restrictSub 0 ⊤ =
                .mul (A.restrictSub 0 ⊤).toShared (B.restrictSub 0 ⊤).toShared := by
              rw [← OpenFormula.restrictSub_toShared]; rfl
            simp only [OpenFormula.restrictSub_andSize] at hbig ⊢
            have hbad_eq : hlBadS M₀ θ_open sch S q
                (.mul (A.restrictSub 0 ⊤).toShared (B.restrictSub 0 ⊤).toShared) =
                hlBadS M₀ θ_open sch S q (.mul A.toShared B.toShared) := by
              rw [← hsh, hlBadS_restrictSub]; rfl
            rw [hbad_eq]; exact h hbig
      exact hq' F hq
    · obtain ⟨C, A, B, hC, hplug, hbig, hbad⟩ := exists_violating_maxNone_of_not_hlQuiescent hq
      set G : SharedMultFormula U := .mul A.toShared B.toShared
      set sG : ℕ := A.andSize + B.andSize + 1
      have hG_sz : G.andSize = sG := rfl
      have hM₀_pos : 0 < M₀ := by
        by_contra h0; have : M₀ = 0 := by omega
        subst this; simp at hM₀; linarith
      obtain ⟨bG, Δc, ⟨a₁, W₁, hdim₁, hGb⟩, hΔc⟩ :=
        heavy_light_const_forcing hθo_pos hθo_lt hM₀ S q G
      have hΔc_θ : (Δc : ℝ) ≤ (θ : ℝ) * (sG : ℝ) := by
        have hbadR : (hlBadS M₀ θ_open sch S q G : ℝ) ≤ (ε : ℝ) * (sG : ℝ) := by exact_mod_cast hbad
        have h1_le : (1 : ℝ) ≤ (1 / (M₀ : ℝ)) * (sG : ℝ) := by
          have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hbig
          have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hM₀_posR]; linarith
        have hrateR : (hlRateS M₀ θ_open sch S q : ℝ) + (ε : ℝ) + 1 / (M₀ : ℝ) ≤ (θ : ℝ) := by
          have h1 := (Rat.cast_le (K := ℝ)).mpr hrate
          simpa using h1
        have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg sG
        rw [hG_sz] at hΔc
        nlinarith only [hΔc, hbadR, h1_le, hrateR, hsG_nn]
      let F₀ : OpenFormula U := C.plug (.aff 0 bG)
      let F₁ : OpenFormula W₁ := F₀.restrictSub a₁ W₁
      have hF₁_sz : F₁.andSize + sG = F.andSize := by
        have h1 := OpenCtx.plug_andSize_sub C (.aff 0 bG) (.mul .none A B)
        rw [hplug, OpenFormula.andSize_aff, OpenFormula.andSize_mul] at h1
        simp only [F₁, F₀, OpenFormula.restrictSub_andSize]; omega
      have hF₁_no : F₁.NoOpenedInsideNone :=
        OpenFormula.restrictSub_noOpenedInsideNone a₁ W₁
          (OpenCtx.plug_noOpenedInsideNone_replace_aff hC (hplug ▸ hno) bG)
      have hF₁_sp : spineDeg 1 F₁ ≤ spineDeg 1 F := by
        simp only [F₁, F₀, spineDeg_restrictSub]
        rw [← hplug]; exact plug_spineDeg_replace_aff (M₀ := 1) le_rfl hC _ bG
      have hF₁_sum : F₁.sumBigUnmarked M₀ ≤ F.sumBigUnmarked M₀ := by
        simp only [F₁, F₀, OpenFormula.restrictSub_sumBigUnmarked]
        have h1 := OpenCtx.plug_sumBigUnmarked_replace_aff (M₀ := M₀) hC (.mul .none A B) bG
        rw [hplug] at h1; omega
      have hF₁_eval : ∀ w : W₁, F₁.eval w = F.eval (a₁ + w.val) := fun w => by
        simp only [F₁, F₀, OpenFormula.restrictSub_eval, ← hplug]
        exact OpenCtx.plug_eval_congr C (by
          simp only [OpenFormula.eval_aff, OpenFormula.eval_mul, LinearMap.zero_apply, zero_add]
          exact (hGb w).symm)
      obtain ⟨c₂, a₂, W₂, F₂, hdim₂, hev₂, hno₂, hq₂, hsz₂, hsum₂, hsp₂, hc₂⟩ :=
        ih F₁.andSize (by omega) F₁ le_rfl hF₁_no
      let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
      let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
        (W₁.injective_subtype.comp W₂.injective_subtype)
      refine ⟨Δc + c₂, a₁ + a₂.val, W₃, F₂.mapLin e.symm.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
        omega
      · intro w
        rw [hl_mapLin_eval, LinearEquiv.coe_toLinearMap, hev₂ (e.symm w), hF₁_eval (a₂ + (e.symm w).val)]
        have heq : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
          have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          change a₁ + (a₂.val + ((e.symm w).val).val) = a₁ + a₂.val + w.val
          rw [hw, add_assoc]
        rw [heq]
      · exact hl_mapLin_noOpenedInsideNone _ hno₂
      · have hqm : ∀ G : OpenFormula W₂, HLPhaseT1Quiescent M₀ θ_open sch S q ε G →
            HLPhaseT1Quiescent M₀ θ_open sch S q ε (G.mapLin e.symm.toLinearMap) := by
          intro G; induction G with
          | aff _ _ => intro _; trivial
          | xor _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
          | mul tag X Y ih1 ih2 =>
            cases tag with
            | opened => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
            | none =>
              intro h hb
              simp only [hl_mapLin_andSize] at hb ⊢
              have hsh : (OpenFormula.mul .none X Y).toShared.restrictAffine 0 e.symm.toLinearMap =
                  .mul (X.mapLin e.symm.toLinearMap).toShared (Y.mapLin e.symm.toLinearMap).toShared := by
                rw [← hl_mapLin_toShared]; rfl
              have hbe : hlBadS M₀ θ_open sch S q
                  (.mul (X.mapLin e.symm.toLinearMap).toShared (Y.mapLin e.symm.toLinearMap).toShared) =
                  hlBadS M₀ θ_open sch S q (.mul X.toShared Y.toShared) := by
                rw [← hsh, hlBadS_restrictAffine]; rfl
              rw [hbe]; exact h hb
        exact hqm F₂ hq₂
      · rw [hl_mapLin_andSize]; omega
      · rw [sumBigUnmarked_mapLin]; exact le_trans hsum₂ hF₁_sum
      · rw [spineDeg_mapLin]; exact le_trans hsp₂ hF₁_sp
      · rw [hl_mapLin_andSize]
        have hsub : ((F.andSize - F₂.andSize : ℕ) : ℝ) =
            (sG : ℝ) + ((F₁.andSize - F₂.andSize : ℕ) : ℝ) := by
          exact_mod_cast (show F.andSize - F₂.andSize = sG + (F₁.andSize - F₂.andSize) by omega)
        rw [Nat.cast_add Δc c₂, hsub, mul_add]
        linarith only [hΔc_θ, hc₂]

/-- Static-OrigBal tags for Heavy-Light Phase `t.2` (ZERO step/depth counters!). -/
inductive HLTrackTag : Type
  | opened
  | plain
  | origSmall (s₀ : ℕ)
  | origBal
  | origUnbal (s₀ sMin₀ sLg₀ : ℕ) (lgIsRight : Bool)
  deriving DecidableEq

/-- Static-OrigBal tracked formula for Heavy-Light Phase `t.2`. -/
inductive HLTracked (U : Type u) [AddCommGroup U] [Module F2 U] : Type u
  | aff (L : U →ₗ[F2] F2) (c : F2)
  | xor (A B : HLTracked U)
  | mul (tag : HLTrackTag) (A B : HLTracked U)
  | capped (cap : ℚ) (body : HLTracked U)

namespace HLTracked

variable {U : Type u} [AddCommGroup U] [Module F2 U]

def toOpen : HLTracked U → OpenFormula U
  | .aff L c => .aff L c
  | .xor A B => .xor A.toOpen B.toOpen
  | .capped _ body => body.toOpen
  | .mul .opened A B => .mul .opened A.toOpen B.toOpen
  | .mul _ A B => .mul .none A.toOpen B.toOpen

def eval (T : HLTracked U) (x : U) : F2 := T.toOpen.eval x

@[simp] lemma eval_aff (L : U →ₗ[F2] F2) (c : F2) (x : U) :
    (HLTracked.aff L c).eval x = L x + c := OpenFormula.eval_aff L c x

@[simp] lemma eval_xor (A B : HLTracked U) (x : U) :
    (HLTracked.xor A B).eval x = A.eval x + B.eval x := OpenFormula.eval_xor A.toOpen B.toOpen x

@[simp] lemma eval_capped (cap : ℚ) (body : HLTracked U) (x : U) :
    (HLTracked.capped cap body).eval x = body.eval x := rfl

@[simp] lemma eval_mul (tag : HLTrackTag) (A B : HLTracked U) (x : U) :
    (HLTracked.mul tag A B).eval x = A.eval x * B.eval x := by
  cases tag <;> exact OpenFormula.eval_mul _ A.toOpen B.toOpen x

def andSize : HLTracked U → ℕ
  | .aff _ _ => 0
  | .xor A B => A.andSize + B.andSize
  | .capped _ body => body.andSize
  | .mul _ A B => A.andSize + B.andSize + 1

lemma andSize_eq_toOpen (T : HLTracked U) : T.andSize = T.toOpen.andSize := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [andSize, toOpen, OpenFormula.andSize_xor, ihA, ihB]
  | capped _ _ ih => exact ih
  | mul tag _ _ ihA ihB => cases tag <;> simp [andSize, toOpen, OpenFormula.andSize_mul, ihA, ihB]

def AllPlain : HLTracked U → Prop
  | .aff _ _ => True
  | .xor A B => A.AllPlain ∧ B.AllPlain
  | .mul .plain A B => A.AllPlain ∧ B.AllPlain
  | .mul _ _ _ => False
  | .capped _ _ => False

def AllPlainOrOpened : HLTracked U → Prop
  | .aff _ _ => True
  | .xor A B => A.AllPlainOrOpened ∧ B.AllPlainOrOpened
  | .mul .plain A B => A.AllPlain ∧ B.AllPlain
  | .mul .opened A B => A.AllPlainOrOpened ∧ B.AllPlainOrOpened
  | .mul _ _ _ => False
  | .capped _ _ => False

lemma AllPlain.to_allPlainOrOpened {T : HLTracked U} (h : T.AllPlain) : T.AllPlainOrOpened := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => exact False.elim h
  | mul tag _ _ _ _ => cases tag <;> first | exact False.elim h | exact h

lemma AllPlain.to_noOpened {T : HLTracked U} (h : T.AllPlain) : T.toOpen.NoOpened := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => exact False.elim h
  | mul tag _ _ ihA ihB => cases tag <;> first | exact False.elim h | exact ⟨ihA h.1, ihB h.2⟩

lemma AllPlainOrOpened.to_noOpenedInsideNone {T : HLTracked U} (h : T.AllPlainOrOpened) :
    T.toOpen.NoOpenedInsideNone := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => exact False.elim h
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | plain => exact ⟨h.1.to_noOpened, h.2.to_noOpened⟩
    | _ => exact False.elim h

def ofOpenPlain : OpenFormula U → HLTracked U
  | .aff L c => .aff L c
  | .xor A B => .xor (ofOpenPlain A) (ofOpenPlain B)
  | .mul _ A B => .mul .plain (ofOpenPlain A) (ofOpenPlain B)

lemma ofOpenPlain_allPlain (F : OpenFormula U) : (ofOpenPlain F).AllPlain := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA, ihB⟩
  | mul _ _ _ ihA ihB => exact ⟨ihA, ihB⟩

lemma ofOpenPlain_toOpen {F : OpenFormula U} (h : F.NoOpened) : (ofOpenPlain F).toOpen = F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [ofOpenPlain, toOpen, ihA h.1, ihB h.2]
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact False.elim h
    | none => simp [ofOpenPlain, toOpen, ihA h.1, ihB h.2]

def toPlain (T : HLTracked U) : HLTracked U := ofOpenPlain T.toOpen

lemma toPlain_allPlain (T : HLTracked U) : T.toPlain.AllPlain := ofOpenPlain_allPlain _

lemma toPlain_toOpen_of_noOpened {T : HLTracked U} (h : T.toOpen.NoOpened) :
    T.toPlain.toOpen = T.toOpen := ofOpenPlain_toOpen h

lemma toPlain_andSize_of_noOpened {T : HLTracked U} (h : T.toOpen.NoOpened) :
    T.toPlain.andSize = T.andSize := by
  rw [andSize_eq_toOpen, toPlain_toOpen_of_noOpened h, ← andSize_eq_toOpen]

lemma toPlain_eval_of_noOpened {T : HLTracked U} (h : T.toOpen.NoOpened) (x : U) :
    T.toPlain.eval x = T.eval x := by
  simp only [eval, toPlain_toOpen_of_noOpened h]

/-- Static additive potential degree `hlPotDeg`: tracks `spineDeg 1` upper bound with ZERO counters! -/
def hlPotDeg : HLTracked U → ℕ
  | .aff _ _ => 1
  | .xor A B => max A.hlPotDeg B.hlPotDeg
  | .capped _ body => spineDeg 1 body.toOpen
  | .mul .opened A B => A.hlPotDeg + B.hlPotDeg
  | .mul .plain _ _ => 1
  | .mul (.origSmall _) _ _ => 1
  | .mul .origBal A B => A.hlPotDeg + B.hlPotDeg
  | .mul (.origUnbal _ _ _ true) _ B => B.hlPotDeg
  | .mul (.origUnbal _ _ _ false) A _ => A.hlPotDeg

lemma hlPotDeg_pos (T : HLTracked U) : 1 ≤ T.hlPotDeg := by
  induction T with
  | aff _ _ => exact le_rfl
  | xor _ _ ihA _ => exact le_trans ihA (le_max_left _ _)
  | capped _ body _ => exact spineDeg_pos (M₀ := 1) (by omega) body.toOpen
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => dsimp only [hlPotDeg]; omega
    | plain => exact le_rfl
    | origSmall _ => exact le_rfl
    | origBal => dsimp only [hlPotDeg]; omega
    | origUnbal _ _ _ lgR => cases lgR <;> assumption

/-- **Unconditional `spineDeg` domination:** For EVERY `T : HLTracked U`, `spineDeg 1 T.toOpen ≤ T.hlPotDeg`! -/
lemma spineDeg_toOpen_le_hlPotDeg (T : HLTracked U) : spineDeg 1 T.toOpen ≤ T.hlPotDeg := by
  induction T with
  | aff _ _ => exact le_rfl
  | xor _ _ ihA ihB => exact max_le_max ihA ihB
  | capped _ _ _ => exact le_rfl
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact Nat.add_le_add ihA ihB
    | plain => exact le_rfl
    | origSmall _ => exact le_rfl
    | origBal =>
      have := A.hlPotDeg_pos; have := B.hlPotDeg_pos
      change 1 ≤ A.hlPotDeg + B.hlPotDeg; omega
    | origUnbal _ _ _ lgR =>
      cases lgR
      · exact A.hlPotDeg_pos
      · exact B.hlPotDeg_pos

/-- Count of remaining `.origBal` nodes reachable along the active spine (strictly drops on flip!). -/
def origBalCount : HLTracked U → ℕ
  | .aff _ _ => 0
  | .xor A B => A.origBalCount + B.origBalCount
  | .capped _ _ => 0
  | .mul .opened A B => A.origBalCount + B.origBalCount
  | .mul .plain _ _ => 0
  | .mul (.origSmall _) _ _ => 0
  | .mul .origBal A B => A.origBalCount + B.origBalCount + 1
  | .mul (.origUnbal _ _ _ true) _ B => B.origBalCount
  | .mul (.origUnbal _ _ _ false) A _ => A.origBalCount

lemma origBalCount_eq_zero_of_allPlain {T : HLTracked U} (h : T.AllPlain) : T.origBalCount = 0 := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [origBalCount, ihA h.1, ihB h.2]
  | capped _ _ _ => exact False.elim h
  | mul tag _ _ _ _ => cases tag <;> first | exact False.elim h | rfl

/-- Static buffered potential `hlPhi η_buf T`. -/
def hlPhi (η_buf : ℚ) : HLTracked U → ℚ
  | .aff _ _ => 0
  | .xor A B => A.hlPhi η_buf + B.hlPhi η_buf
  | .capped cap _ => cap
  | .mul .opened A B => A.hlPhi η_buf + B.hlPhi η_buf
  | .mul .plain _ _ => 0
  | .mul (.origSmall s₀) _ _ => (1 - η_buf) * (s₀ : ℚ)
  | .mul .origBal A B => 1 + A.hlPhi η_buf + B.hlPhi η_buf
  | .mul (.origUnbal s₀ _ sLg₀ true) _ B =>
      max ((1 - η_buf) * (s₀ : ℚ)) (((s₀ - sLg₀ : ℕ) : ℚ) + B.hlPhi η_buf)
  | .mul (.origUnbal s₀ _ sLg₀ false) A _ =>
      max ((1 - η_buf) * (s₀ : ℚ)) (((s₀ - sLg₀ : ℕ) : ℚ) + A.hlPhi η_buf)

lemma hlPhi_eq_zero_of_allPlain (η_buf : ℚ) {T : HLTracked U} (h : T.AllPlain) : T.hlPhi η_buf = 0 := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [hlPhi, ihA h.1, ihB h.2]
  | capped _ _ _ => exact False.elim h
  | mul tag _ _ _ _ => cases tag <;> first | exact False.elim h | rfl

/-- Zero-counter Heavy-Light tracking invariant `HLTrackInv M₀ θ_open T`. -/
def HLTrackInv (M₀ : ℕ) (θ_open : ℚ) : HLTracked U → Prop
  | .aff _ _ => True
  | .xor A B => HLTrackInv M₀ θ_open A ∧ HLTrackInv M₀ θ_open B
  | .capped cap body => 0 ≤ cap ∧ (body.andSize : ℚ) ≤ cap ∧ body.AllPlainOrOpened
  | .mul .opened A B => HLTrackInv M₀ θ_open A ∧ HLTrackInv M₀ θ_open B
  | .mul .plain A B => A.andSize + B.andSize + 1 < M₀ ∧ A.AllPlain ∧ B.AllPlain
  | .mul (.origSmall s₀) A B =>
      A.andSize + B.andSize + 1 ≤ s₀ ∧ s₀ < M₀ ∧ A.AllPlain ∧ B.AllPlain
  | .mul .origBal A B =>
      A.toOpen.NoOpened ∧ B.toOpen.NoOpened ∧ HLTrackInv M₀ θ_open A ∧ HLTrackInv M₀ θ_open B
  | .mul (.origUnbal s₀ sMin₀ sLg₀ true) A B =>
      A.andSize + B.andSize + 1 ≤ s₀ ∧ sMin₀ + sLg₀ + 1 = s₀ ∧
      ((sMin₀ + 1 : ℕ) : ℚ) ≤ θ_open * (s₀ : ℚ) ∧ A.andSize ≤ sMin₀ ∧ B.andSize ≤ sLg₀ ∧
      A.AllPlain ∧ A.toOpen.NoOpened ∧ B.toOpen.NoOpened ∧ HLTrackInv M₀ θ_open B
  | .mul (.origUnbal s₀ sMin₀ sLg₀ false) A B =>
      A.andSize + B.andSize + 1 ≤ s₀ ∧ sMin₀ + sLg₀ + 1 = s₀ ∧
      ((sMin₀ + 1 : ℕ) : ℚ) ≤ θ_open * (s₀ : ℚ) ∧ B.andSize ≤ sMin₀ ∧ A.andSize ≤ sLg₀ ∧
      B.AllPlain ∧ A.toOpen.NoOpened ∧ B.toOpen.NoOpened ∧ HLTrackInv M₀ θ_open A

lemma HLTrackInv.noOpenedInsideNone {M₀ : ℕ} {θ_open : ℚ} {T : HLTracked U}
    (h : HLTrackInv M₀ θ_open T) : T.toOpen.NoOpenedInsideNone := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => exact h.2.2.to_noOpenedInsideNone
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | plain => exact ⟨h.2.1.to_noOpened, h.2.2.to_noOpened⟩
    | origSmall _ => exact ⟨h.2.2.1.to_noOpened, h.2.2.2.to_noOpened⟩
    | origBal => exact ⟨h.1, h.2.1⟩
    | origUnbal _ _ _ lgR => cases lgR <;> exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

lemma HLTrackInv.phi_nonneg {M₀ : ℕ} {θ_open η_buf : ℚ} (hη_le : η_buf ≤ 1) {T : HLTracked U}
    (h : HLTrackInv M₀ θ_open T) : 0 ≤ T.hlPhi η_buf := by
  induction T with
  | aff _ _ => exact le_rfl
  | xor _ _ ihA ihB => exact add_nonneg (ihA h.1) (ihB h.2)
  | capped _ _ _ => exact h.1
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact add_nonneg (ihA h.1) (ihB h.2)
    | plain => exact le_rfl
    | origSmall s₀ => exact mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
    | origBal =>
      have hA := ihA h.2.2.1; have hB := ihB h.2.2.2
      change 0 ≤ 1 + _ + _; linarith
    | origUnbal s₀ _ _ lgR =>
      have h0 : 0 ≤ (1 - η_buf) * (s₀ : ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
      cases lgR <;> exact le_trans h0 (le_max_left _ _)

def restrictSub {U : Type u} [AddCommGroup U] [Module F2 U] (a : U) (W : Submodule F2 U) :
    HLTracked U → HLTracked W
  | .aff L c => .aff (L.comp W.subtype) (L a + c)
  | .xor A B => .xor (A.restrictSub a W) (B.restrictSub a W)
  | .capped cap body => .capped cap (body.restrictSub a W)
  | .mul tag A B => .mul tag (A.restrictSub a W) (B.restrictSub a W)

def mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X] [AddCommGroup Y] [Module F2 Y]
    (φ : Y →ₗ[F2] X) : HLTracked X → HLTracked Y
  | .aff L c => .aff (L.comp φ) c
  | .xor A B => .xor (A.mapLin φ) (B.mapLin φ)
  | .capped cap body => .capped cap (body.mapLin φ)
  | .mul tag A B => .mul tag (A.mapLin φ) (B.mapLin φ)

@[simp] lemma restrictSub_toOpen (a : U) (W : Submodule F2 U) (T : HLTracked U) :
    (T.restrictSub a W).toOpen = T.toOpen.restrictSub a W := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [restrictSub, toOpen, OpenFormula.restrictSub, ihA, ihB]
  | capped _ _ ih => exact ih
  | mul tag _ _ ihA ihB => cases tag <;> simp [restrictSub, toOpen, OpenFormula.restrictSub, ihA, ihB]

@[simp] lemma restrictSub_andSize (a : U) (W : Submodule F2 U) (T : HLTracked U) :
    (T.restrictSub a W).andSize = T.andSize := by
  rw [andSize_eq_toOpen, restrictSub_toOpen, OpenFormula.restrictSub_andSize, ← andSize_eq_toOpen]

@[simp] lemma restrictSub_eval (a : U) (W : Submodule F2 U) (T : HLTracked U) (w : W) :
    (T.restrictSub a W).eval w = T.eval (a + w.val) := by
  simp only [eval, restrictSub_toOpen, OpenFormula.restrictSub_eval]

@[simp] lemma restrictSub_hlPotDeg (a : U) (W : Submodule F2 U) (T : HLTracked U) :
    (T.restrictSub a W).hlPotDeg = T.hlPotDeg := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [restrictSub, hlPotDeg, ihA, ihB]
  | capped _ body _ => simp [restrictSub, hlPotDeg, restrictSub_toOpen, spineDeg_restrictSub]
  | mul tag _ _ ihA ihB =>
    cases tag with
    | origUnbal _ _ _ lgR => cases lgR <;> simp [restrictSub, hlPotDeg, ihA, ihB]
    | _ => simp [restrictSub, hlPotDeg, ihA, ihB]

@[simp] lemma restrictSub_origBalCount (a : U) (W : Submodule F2 U) (T : HLTracked U) :
    (T.restrictSub a W).origBalCount = T.origBalCount := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [restrictSub, origBalCount, ihA, ihB]
  | capped _ _ _ => rfl
  | mul tag _ _ ihA ihB =>
    cases tag with
    | origUnbal _ _ _ lgR => cases lgR <;> simp [restrictSub, origBalCount, ihA, ihB]
    | _ => simp [restrictSub, origBalCount, ihA, ihB]

@[simp] lemma restrictSub_hlPhi (a : U) (W : Submodule F2 U) (η_buf : ℚ) (T : HLTracked U) :
    (T.restrictSub a W).hlPhi η_buf = T.hlPhi η_buf := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [restrictSub, hlPhi, ihA, ihB]
  | capped _ _ _ => rfl
  | mul tag _ _ ihA ihB =>
    cases tag with
    | origUnbal _ _ _ lgR => cases lgR <;> simp [restrictSub, hlPhi, ihA, ihB]
    | _ => simp [restrictSub, hlPhi, ihA, ihB]

lemma restrictSub_allPlain (a : U) (W : Submodule F2 U) {T : HLTracked U} (h : T.AllPlain) :
    (T.restrictSub a W).AllPlain := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => exact False.elim h
  | mul tag _ _ ihA ihB => cases tag <;> first | exact False.elim h | exact ⟨ihA h.1, ihB h.2⟩

lemma restrictSub_allPlainOrOpened (a : U) (W : Submodule F2 U) {T : HLTracked U}
    (h : T.AllPlainOrOpened) : (T.restrictSub a W).AllPlainOrOpened := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => exact False.elim h
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | plain => exact ⟨restrictSub_allPlain a W h.1, restrictSub_allPlain a W h.2⟩
    | _ => exact False.elim h

lemma restrictSub_trackInv (a : U) (W : Submodule F2 U) {M₀ : ℕ} {θ_open : ℚ} {T : HLTracked U}
    (h : HLTrackInv M₀ θ_open T) : HLTrackInv M₀ θ_open (T.restrictSub a W) := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ =>
    exact ⟨h.1, by simpa only [restrictSub_andSize] using h.2.1, restrictSub_allPlainOrOpened a W h.2.2⟩
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | plain =>
      exact ⟨by simpa only [restrictSub_andSize] using h.1,
        restrictSub_allPlain a W h.2.1, restrictSub_allPlain a W h.2.2⟩
    | origSmall _ =>
      exact ⟨by simpa only [restrictSub_andSize] using h.1, h.2.1,
        restrictSub_allPlain a W h.2.2.1, restrictSub_allPlain a W h.2.2.2⟩
    | origBal =>
      exact ⟨by rw [restrictSub_toOpen]; exact OpenFormula.restrictSub_noOpened a W h.1,
        by rw [restrictSub_toOpen]; exact OpenFormula.restrictSub_noOpened a W h.2.1,
        ihA h.2.2.1, ihB h.2.2.2⟩
    | origUnbal _ _ _ lgR =>
      cases lgR
      · exact ⟨by simpa only [restrictSub_andSize] using h.1, h.2.1, h.2.2.1,
          by simpa only [restrictSub_andSize] using h.2.2.2.1,
          by simpa only [restrictSub_andSize] using h.2.2.2.2.1,
          restrictSub_allPlain a W h.2.2.2.2.2.1,
          by rw [restrictSub_toOpen]; exact OpenFormula.restrictSub_noOpened a W h.2.2.2.2.2.2.1,
          by rw [restrictSub_toOpen]; exact OpenFormula.restrictSub_noOpened a W h.2.2.2.2.2.2.2.1,
          ihA h.2.2.2.2.2.2.2.2⟩
      · exact ⟨by simpa only [restrictSub_andSize] using h.1, h.2.1, h.2.2.1,
          by simpa only [restrictSub_andSize] using h.2.2.2.1,
          by simpa only [restrictSub_andSize] using h.2.2.2.2.1,
          restrictSub_allPlain a W h.2.2.2.2.2.1,
          by rw [restrictSub_toOpen]; exact OpenFormula.restrictSub_noOpened a W h.2.2.2.2.2.2.1,
          by rw [restrictSub_toOpen]; exact OpenFormula.restrictSub_noOpened a W h.2.2.2.2.2.2.2.1,
          ihB h.2.2.2.2.2.2.2.2⟩

/-! #### Static Heavy-Light Start-of-Round Tagging (`hlTagAStep`, `hlTagSStep`, `hlTagStart`) -/

def hlTagAStep (M₀ : ℕ) (θ_open : ℚ) (prevTag : OpenFormula U → HLTracked U) :
    OpenFormula U → ℕ → HLTracked U
  | .aff L c, _ => .aff L c
  | .xor A B, h => .xor (hlTagAStep M₀ θ_open prevTag A h) (hlTagAStep M₀ θ_open prevTag B h)
  | .mul .opened A B, _ => .mul .opened (ofOpenPlain A) (ofOpenPlain B)
  | .mul .none A B, 0 => prevTag (.mul .none A B)
  | .mul .none A B, h + 1 =>
    let sA := A.andSize
    let sB := B.andSize
    let sG := sA + sB + 1
    if sG < M₀ then .mul (.origSmall sG) (ofOpenPlain A) (ofOpenPlain B)
    else if ((min sA sB + 1 : ℕ) : ℚ) ≤ θ_open * (sG : ℚ) then
      if sA ≤ sB then
        .mul (.origUnbal sG sA sB true) (ofOpenPlain A) (hlTagAStep M₀ θ_open prevTag B (h + 1))
      else
        .mul (.origUnbal sG sB sA false) (hlTagAStep M₀ θ_open prevTag A (h + 1)) (ofOpenPlain B)
    else
      if sA ≤ sB then
        .mul .origBal (prevTag A) (hlTagAStep M₀ θ_open prevTag B h)
      else
        .mul .origBal (hlTagAStep M₀ θ_open prevTag A h) (prevTag B)

def hlTagSStep (M₀ : ℕ) (θ_open : ℚ) (prevTag aTag : OpenFormula U → HLTracked U) :
    OpenFormula U → ℕ → HLTracked U
  | .aff L c, _ => .aff L c
  | .xor A B, h => .xor (hlTagSStep M₀ θ_open prevTag aTag A h) (hlTagSStep M₀ θ_open prevTag aTag B h)
  | .mul .opened A B, _ => .mul .opened (ofOpenPlain A) (ofOpenPlain B)
  | .mul .none A B, h =>
    let sA := A.andSize
    let sB := B.andSize
    let sG := sA + sB + 1
    if sG < M₀ then .mul (.origSmall sG) (ofOpenPlain A) (ofOpenPlain B)
    else if ((min sA sB + 1 : ℕ) : ℚ) ≤ θ_open * (sG : ℚ) then
      if sA ≤ sB then
        .mul (.origUnbal sG sA sB true) (ofOpenPlain A) (hlTagSStep M₀ θ_open prevTag aTag B h)
      else
        .mul (.origUnbal sG sB sA false) (hlTagSStep M₀ θ_open prevTag aTag A h) (ofOpenPlain B)
    else
      match h with
      | 0 =>
        if sA ≤ sB then .mul .origBal (aTag A) (prevTag B)
        else .mul .origBal (prevTag A) (aTag B)
      | h' + 1 =>
        if sA ≤ sB then .mul .origBal (aTag A) (hlTagSStep M₀ θ_open prevTag aTag B h')
        else .mul .origBal (hlTagSStep M₀ θ_open prevTag aTag A h') (aTag B)

/-- Stage-1 Heavy-Light tagger (balanced gates cap `sm` cleanly at its size, and at `h = 0` cap `G`). -/
def hlTagS1 (M₀ : ℕ) (θ_open : ℚ) : OpenFormula U → ℕ → HLTracked U
  | .aff L c, _ => .aff L c
  | .xor A B, h => .xor (hlTagS1 M₀ θ_open A h) (hlTagS1 M₀ θ_open B h)
  | .mul .opened A B, _ => .mul .opened (ofOpenPlain A) (ofOpenPlain B)
  | .mul .none A B, h =>
    let sA := A.andSize
    let sB := B.andSize
    let sG := sA + sB + 1
    if sG < M₀ then .mul (.origSmall sG) (ofOpenPlain A) (ofOpenPlain B)
    else if ((min sA sB + 1 : ℕ) : ℚ) ≤ θ_open * (sG : ℚ) then
      if sA ≤ sB then
        .mul (.origUnbal sG sA sB true) (ofOpenPlain A) (hlTagS1 M₀ θ_open B h)
      else
        .mul (.origUnbal sG sB sA false) (hlTagS1 M₀ θ_open A h) (ofOpenPlain B)
    else
      match h with
      | 0 => .capped (sG : ℚ) (.mul .plain (ofOpenPlain A) (ofOpenPlain B))
      | h' + 1 =>
        if sA ≤ sB then
          .mul .origBal (.capped (sA : ℚ) (ofOpenPlain A)) (hlTagS1 M₀ θ_open B h')
        else
          .mul .origBal (hlTagS1 M₀ θ_open A h') (.capped (sB : ℚ) (ofOpenPlain B))

def hlTagS (M₀ : ℕ) (θ_open : ℚ) (sch : HLSchedule) : ℕ → ℕ → OpenFormula U → HLTracked U
  | 0, _, F => .capped (F.andSize : ℚ) (ofOpenPlain F)
  | 1, h, F => hlTagS1 M₀ θ_open F h
  | m + 2, h, F =>
    let pTag := hlTagS M₀ θ_open sch (m + 1) (sch.H_B (m + 1))
    let aTag := fun G => hlTagAStep M₀ θ_open pTag G (sch.H_A (m + 2))
    hlTagSStep M₀ θ_open pTag aTag F h

def hlTagA (M₀ : ℕ) (θ_open : ℚ) (sch : HLSchedule) (m h : ℕ) (F : OpenFormula U) : HLTracked U :=
  match m with
  | 0 => .capped (F.andSize : ℚ) (ofOpenPlain F)
  | 1 => .capped (F.andSize : ℚ) (ofOpenPlain F)
  | m' + 2 => hlTagAStep M₀ θ_open (hlTagS M₀ θ_open sch (m' + 1) (sch.H_B (m' + 1))) F h

/-- Combined helper properties of `hlTagAStep`, `hlTagSStep`, `hlTagS1`, and `hlTagS`. -/
private lemma hlTagAStep_props {M₀ : ℕ} {θ_open η_buf : ℚ} (hη_nn : 0 ≤ η_buf)
    {prevTag : OpenFormula U → HLTracked U} {prevBad : SharedMultFormula U → ℕ} {Mprev : ℕ}
    (hMprev : 1 ≤ Mprev)
    (hprev_le : ∀ H : SharedMultFormula U, prevBad H ≤ H.andSize)
    (hprev : ∀ G : OpenFormula U, G.NoOpened →
      (prevTag G).toOpen = G ∧
      HLTrackInv M₀ θ_open (prevTag G) ∧
      (prevTag G).hlPotDeg ≤ Mprev ∧
      (prevTag G).hlPhi η_buf = (G.andSize : ℚ) - η_buf * (prevBad G.toShared : ℚ))
    (G : OpenFormula U) (h : ℕ) (hno : G.NoOpened) :
    (hlTagAStep M₀ θ_open prevTag G h).toOpen = G ∧
    HLTrackInv M₀ θ_open (hlTagAStep M₀ θ_open prevTag G h) ∧
    (hlTagAStep M₀ θ_open prevTag G h).hlPotDeg ≤ (h + 1) * Mprev ∧
    (hlTagAStep M₀ θ_open prevTag G h).hlPhi η_buf =
      (G.andSize : ℚ) - η_buf * (hlBadAStep M₀ θ_open prevBad G.toShared h : ℚ) := by
  induction G generalizing h with
  | aff L c =>
    refine ⟨rfl, trivial, by
      have h1 : 1 ≤ h + 1 := by omega
      have h2 := Nat.mul_le_mul h1 hMprev
      simpa [hlTagAStep, hlPotDeg] using h2, ?_⟩
    simp [hlTagAStep, hlPhi, OpenFormula.andSize_aff, OpenFormula.toShared, hlBadAStep]
  | xor A B ihA ihB =>
    obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA h hno.1
    obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB h hno.2
    refine ⟨by simp [hlTagAStep, toOpen, hA1, hB1], ⟨hA2, hB2⟩, max_le hA3 hB3, ?_⟩
    simp only [hlTagAStep, hlPhi, OpenFormula.andSize_xor, OpenFormula.toShared, hlBadAStep, hA4, hB4]
    push_cast; ring
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact False.elim hno
    | none =>
      cases h with
      | zero =>
        obtain ⟨h1, h2, h3, h4⟩ := hprev (.mul .none A B) hno
        refine ⟨h1, h2, by simpa [hlTagAStep] using h3, ?_⟩
        simpa [hlTagAStep, OpenFormula.toShared, hlBadAStep] using h4
      | succ h' =>
        set sA := A.andSize; set sB := B.andSize; set sG := sA + sB + 1
        have hA_sh : A.toShared.andSize = sA := rfl
        have hB_sh : B.toShared.andSize = sB := rfl
        unfold hlTagAStep; dsimp only
        by_cases hsm : sG < M₀
        · rw [if_pos hsm]
          refine ⟨by simp [toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2],
            ⟨by simp [andSize_eq_toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2],
              hsm, ofOpenPlain_allPlain A, ofOpenPlain_allPlain B⟩,
            by have h1 : 1 ≤ h' + 1 + 1 := by omega
               have h2 := Nat.mul_le_mul h1 hMprev
               simpa [hlPotDeg] using h2, ?_⟩
          have hbad : hlBadAStep M₀ θ_open prevBad (.mul A.toShared B.toShared) (h' + 1) = sG := by
            conv_lhs => unfold hlBadAStep
            dsimp only; rw [hA_sh, hB_sh, if_pos hsm]
          simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, sG, sA, sB]; ring
        · rw [if_neg hsm]
          by_cases hunb : ((min sA sB + 1 : ℕ) : ℚ) ≤ θ_open * (sG : ℚ)
          · rw [if_pos hunb]
            by_cases hle : sA ≤ sB
            · rw [if_pos hle]
              obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB (h' + 1) hno.2
              have hB_sz : (hlTagAStep M₀ θ_open prevTag B (h' + 1)).andSize = sB := by
                rw [andSize_eq_toOpen, hB1]
              have hA_sz : (ofOpenPlain A).andSize = sA := by rw [andSize_eq_toOpen, ofOpenPlain_toOpen hno.1]
              have hbad : hlBadAStep M₀ θ_open prevBad (.mul A.toShared B.toShared) (h' + 1) =
                  hlBadAStep M₀ θ_open prevBad B.toShared (h' + 1) := by
                conv_lhs => unfold hlBadAStep
                dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_pos hunb, if_pos hle]
              have hbad_le : hlBadAStep M₀ θ_open prevBad B.toShared (h' + 1) ≤ sG := by
                have := hlBadAStep_le_andSize M₀ θ_open prevBad hprev_le B.toShared (h' + 1)
                rw [hB_sh] at this; omega
              refine ⟨by simp [toOpen, ofOpenPlain_toOpen hno.1, hB1],
                ⟨by rw [hA_sz, hB_sz], rfl, by simpa only [min_eq_left hle] using hunb,
                  by rw [hA_sz], by rw [hB_sz], ofOpenPlain_allPlain A,
                  by rw [ofOpenPlain_toOpen hno.1]; exact hno.1, by rw [hB1]; exact hno.2, hB2⟩,
                hB3, ?_⟩
              simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hB4]
              change max ((1 - η_buf) * (sG : ℚ))
                  (((sG - sB : ℕ) : ℚ) + ((sB : ℚ) - η_buf * (hlBadAStep M₀ θ_open prevBad B.toShared (h' + 1) : ℚ))) =
                (sG : ℚ) - η_buf * (hlBadAStep M₀ θ_open prevBad B.toShared (h' + 1) : ℚ)
              have hsub : ((sG - sB : ℕ) : ℚ) + (sB : ℚ) = (sG : ℚ) := by
                rw [Nat.cast_sub (by omega : sB ≤ sG)]; ring
              have hbadQ : (hlBadAStep M₀ θ_open prevBad B.toShared (h' + 1) : ℚ) ≤ (sG : ℚ) := by
                exact_mod_cast hbad_le
              have hmax : (1 - η_buf) * (sG : ℚ) ≤ ((sG - sB : ℕ) : ℚ) +
                  ((sB : ℚ) - η_buf * (hlBadAStep M₀ θ_open prevBad B.toShared (h' + 1) : ℚ)) := by
                nlinarith only [hsub, hbadQ, hη_nn]
              rw [max_eq_right hmax]; linarith only [hsub]
            · rw [if_neg hle]
              obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA (h' + 1) hno.1
              have hA_sz : (hlTagAStep M₀ θ_open prevTag A (h' + 1)).andSize = sA := by
                rw [andSize_eq_toOpen, hA1]
              have hB_sz : (ofOpenPlain B).andSize = sB := by rw [andSize_eq_toOpen, ofOpenPlain_toOpen hno.2]
              have hbad : hlBadAStep M₀ θ_open prevBad (.mul A.toShared B.toShared) (h' + 1) =
                  hlBadAStep M₀ θ_open prevBad A.toShared (h' + 1) := by
                conv_lhs => unfold hlBadAStep
                dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_pos hunb, if_neg hle]
              have hbad_le : hlBadAStep M₀ θ_open prevBad A.toShared (h' + 1) ≤ sG := by
                have := hlBadAStep_le_andSize M₀ θ_open prevBad hprev_le A.toShared (h' + 1)
                rw [hA_sh] at this; omega
              refine ⟨by simp [toOpen, hA1, ofOpenPlain_toOpen hno.2],
                ⟨by rw [hA_sz, hB_sz], by omega, by simpa only [min_eq_right (le_of_not_ge hle)] using hunb,
                  by rw [hB_sz], by rw [hA_sz], ofOpenPlain_allPlain B,
                  by rw [hA1]; exact hno.1, by rw [ofOpenPlain_toOpen hno.2]; exact hno.2, hA2⟩,
                hA3, ?_⟩
              simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hA4]
              change max ((1 - η_buf) * (sG : ℚ))
                  (((sG - sA : ℕ) : ℚ) + ((sA : ℚ) - η_buf * (hlBadAStep M₀ θ_open prevBad A.toShared (h' + 1) : ℚ))) =
                (sG : ℚ) - η_buf * (hlBadAStep M₀ θ_open prevBad A.toShared (h' + 1) : ℚ)
              have hsub : ((sG - sA : ℕ) : ℚ) + (sA : ℚ) = (sG : ℚ) := by
                rw [Nat.cast_sub (by omega : sA ≤ sG)]; ring
              have hbadQ : (hlBadAStep M₀ θ_open prevBad A.toShared (h' + 1) : ℚ) ≤ (sG : ℚ) := by
                exact_mod_cast hbad_le
              have hmax : (1 - η_buf) * (sG : ℚ) ≤ ((sG - sA : ℕ) : ℚ) +
                  ((sA : ℚ) - η_buf * (hlBadAStep M₀ θ_open prevBad A.toShared (h' + 1) : ℚ)) := by
                nlinarith only [hsub, hbadQ, hη_nn]
              rw [max_eq_right hmax]; linarith only [hsub]
          · rw [if_neg hunb]
            by_cases hle : sA ≤ sB
            · rw [if_pos hle]
              obtain ⟨hA1, hA2, hA3, hA4⟩ := hprev A hno.1
              obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB h' hno.2
              have hbad : hlBadAStep M₀ θ_open prevBad (.mul A.toShared B.toShared) (h' + 1) =
                  prevBad A.toShared + hlBadAStep M₀ θ_open prevBad B.toShared h' := by
                conv_lhs => unfold hlBadAStep
                dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_neg hunb, if_pos hle]
              refine ⟨by simp [toOpen, hA1, hB1],
                ⟨by rw [hA1]; exact hno.1, by rw [hB1]; exact hno.2, hA2, hB2⟩,
                by dsimp only [hlPotDeg]; calc (prevTag A).hlPotDeg + (hlTagAStep M₀ θ_open prevTag B h').hlPotDeg
                    ≤ Mprev + (h' + 1) * Mprev := Nat.add_le_add hA3 hB3
                  _ = (h' + 1 + 1) * Mprev := by ring, ?_⟩
              simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hA4, hB4]
              push_cast; ring
            · rw [if_neg hle]
              obtain ⟨hB1, hB2, hB3, hB4⟩ := hprev B hno.2
              obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA h' hno.1
              have hbad : hlBadAStep M₀ θ_open prevBad (.mul A.toShared B.toShared) (h' + 1) =
                  prevBad B.toShared + hlBadAStep M₀ θ_open prevBad A.toShared h' := by
                conv_lhs => unfold hlBadAStep
                dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_neg hunb, if_neg hle]
              refine ⟨by simp [toOpen, hA1, hB1],
                ⟨by rw [hA1]; exact hno.1, by rw [hB1]; exact hno.2, hA2, hB2⟩,
                by dsimp only [hlPotDeg]; calc (hlTagAStep M₀ θ_open prevTag A h').hlPotDeg + (prevTag B).hlPotDeg
                    ≤ (h' + 1) * Mprev + Mprev := Nat.add_le_add hA3 hB3
                  _ = (h' + 1 + 1) * Mprev := by ring, ?_⟩
              simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hA4, hB4]
              push_cast; ring

private lemma hlTagSStep_props {M₀ : ℕ} {θ_open η_buf : ℚ} (hη_nn : 0 ≤ η_buf)
    {prevTag aTag : OpenFormula U → HLTracked U} {prevBad aBad : SharedMultFormula U → ℕ}
    {Mprev Ma : ℕ} (hMprev : 1 ≤ Mprev) (_hMa : 1 ≤ Ma)
    (hprev_le : ∀ H : SharedMultFormula U, prevBad H ≤ H.andSize)
    (ha_le : ∀ H : SharedMultFormula U, aBad H ≤ H.andSize)
    (hprev : ∀ G : OpenFormula U, G.NoOpened →
      (prevTag G).toOpen = G ∧
      HLTrackInv M₀ θ_open (prevTag G) ∧
      (prevTag G).hlPotDeg ≤ Mprev ∧
      (prevTag G).hlPhi η_buf = (G.andSize : ℚ) - η_buf * (prevBad G.toShared : ℚ))
    (ha : ∀ G : OpenFormula U, G.NoOpened →
      (aTag G).toOpen = G ∧
      HLTrackInv M₀ θ_open (aTag G) ∧
      (aTag G).hlPotDeg ≤ Ma ∧
      (aTag G).hlPhi η_buf = (G.andSize : ℚ) - η_buf * (aBad G.toShared : ℚ))
    (G : OpenFormula U) (h : ℕ) (hno : G.NoOpened) :
    (hlTagSStep M₀ θ_open prevTag aTag G h).toOpen = G ∧
    HLTrackInv M₀ θ_open (hlTagSStep M₀ θ_open prevTag aTag G h) ∧
    (hlTagSStep M₀ θ_open prevTag aTag G h).hlPotDeg ≤ (h + 1) * Ma + Mprev ∧
    (hlTagSStep M₀ θ_open prevTag aTag G h).hlPhi η_buf =
      (G.andSize : ℚ) - η_buf * (hlBadSStep M₀ θ_open prevBad aBad G.toShared h : ℚ) := by
  induction G generalizing h with
  | aff L c =>
    refine ⟨rfl, trivial, by simp [hlTagSStep, hlPotDeg]; omega, ?_⟩
    simp [hlTagSStep, hlPhi, OpenFormula.andSize_aff, OpenFormula.toShared, hlBadSStep]
  | xor A B ihA ihB =>
    obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA h hno.1
    obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB h hno.2
    refine ⟨by simp [hlTagSStep, toOpen, hA1, hB1], ⟨hA2, hB2⟩, max_le hA3 hB3, ?_⟩
    simp only [hlTagSStep, hlPhi, OpenFormula.andSize_xor, OpenFormula.toShared, hlBadSStep, hA4, hB4]
    push_cast; ring
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact False.elim hno
    | none =>
      set sA := A.andSize; set sB := B.andSize; set sG := sA + sB + 1
      have hA_sh : A.toShared.andSize = sA := rfl
      have hB_sh : B.toShared.andSize = sB := rfl
      unfold hlTagSStep; dsimp only
      by_cases hsm : sG < M₀
      · rw [if_pos hsm]
        refine ⟨by simp [toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2],
          ⟨by simp [andSize_eq_toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2],
            hsm, ofOpenPlain_allPlain A, ofOpenPlain_allPlain B⟩,
          by simp [hlPotDeg]; omega, ?_⟩
        have hbad : hlBadSStep M₀ θ_open prevBad aBad (.mul A.toShared B.toShared) h = sG := by
          conv_lhs => unfold hlBadSStep
          dsimp only; rw [hA_sh, hB_sh, if_pos hsm]
        simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, sG, sA, sB]; ring
      · rw [if_neg hsm]
        by_cases hunb : ((min sA sB + 1 : ℕ) : ℚ) ≤ θ_open * (sG : ℚ)
        · rw [if_pos hunb]
          by_cases hle : sA ≤ sB
          · rw [if_pos hle]
            obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB h hno.2
            have hB_sz : (hlTagSStep M₀ θ_open prevTag aTag B h).andSize = sB := by
              rw [andSize_eq_toOpen, hB1]
            have hA_sz : (ofOpenPlain A).andSize = sA := by rw [andSize_eq_toOpen, ofOpenPlain_toOpen hno.1]
            have hbad : hlBadSStep M₀ θ_open prevBad aBad (.mul A.toShared B.toShared) h =
                hlBadSStep M₀ θ_open prevBad aBad B.toShared h := by
              conv_lhs => unfold hlBadSStep
              dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_pos hunb, if_pos hle]
            have hbad_le : hlBadSStep M₀ θ_open prevBad aBad B.toShared h ≤ sG := by
              have := hlBadSStep_le_andSize M₀ θ_open prevBad aBad hprev_le ha_le B.toShared h
              rw [hB_sh] at this; omega
            refine ⟨by simp [toOpen, ofOpenPlain_toOpen hno.1, hB1],
              ⟨by rw [hA_sz, hB_sz], rfl, by simpa only [min_eq_left hle] using hunb,
                by rw [hA_sz], by rw [hB_sz], ofOpenPlain_allPlain A,
                by rw [ofOpenPlain_toOpen hno.1]; exact hno.1, by rw [hB1]; exact hno.2, hB2⟩,
              hB3, ?_⟩
            simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hB4]
            change max ((1 - η_buf) * (sG : ℚ))
                (((sG - sB : ℕ) : ℚ) + ((sB : ℚ) - η_buf * (hlBadSStep M₀ θ_open prevBad aBad B.toShared h : ℚ))) =
              (sG : ℚ) - η_buf * (hlBadSStep M₀ θ_open prevBad aBad B.toShared h : ℚ)
            have hsub : ((sG - sB : ℕ) : ℚ) + (sB : ℚ) = (sG : ℚ) := by
              rw [Nat.cast_sub (by omega : sB ≤ sG)]; ring
            have hbadQ : (hlBadSStep M₀ θ_open prevBad aBad B.toShared h : ℚ) ≤ (sG : ℚ) := by
              exact_mod_cast hbad_le
            have hmax : (1 - η_buf) * (sG : ℚ) ≤ ((sG - sB : ℕ) : ℚ) +
                ((sB : ℚ) - η_buf * (hlBadSStep M₀ θ_open prevBad aBad B.toShared h : ℚ)) := by
              nlinarith only [hsub, hbadQ, hη_nn]
            rw [max_eq_right hmax]; linarith only [hsub]
          · rw [if_neg hle]
            obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA h hno.1
            have hA_sz : (hlTagSStep M₀ θ_open prevTag aTag A h).andSize = sA := by
              rw [andSize_eq_toOpen, hA1]
            have hB_sz : (ofOpenPlain B).andSize = sB := by rw [andSize_eq_toOpen, ofOpenPlain_toOpen hno.2]
            have hbad : hlBadSStep M₀ θ_open prevBad aBad (.mul A.toShared B.toShared) h =
                hlBadSStep M₀ θ_open prevBad aBad A.toShared h := by
              conv_lhs => unfold hlBadSStep
              dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_pos hunb, if_neg hle]
            have hbad_le : hlBadSStep M₀ θ_open prevBad aBad A.toShared h ≤ sG := by
              have := hlBadSStep_le_andSize M₀ θ_open prevBad aBad hprev_le ha_le A.toShared h
              rw [hA_sh] at this; omega
            refine ⟨by simp [toOpen, hA1, ofOpenPlain_toOpen hno.2],
              ⟨by rw [hA_sz, hB_sz], by omega, by simpa only [min_eq_right (le_of_not_ge hle)] using hunb,
                by rw [hB_sz], by rw [hA_sz], ofOpenPlain_allPlain B,
                by rw [hA1]; exact hno.1, by rw [ofOpenPlain_toOpen hno.2]; exact hno.2, hA2⟩,
              hA3, ?_⟩
            simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hA4]
            change max ((1 - η_buf) * (sG : ℚ))
                (((sG - sA : ℕ) : ℚ) + ((sA : ℚ) - η_buf * (hlBadSStep M₀ θ_open prevBad aBad A.toShared h : ℚ))) =
              (sG : ℚ) - η_buf * (hlBadSStep M₀ θ_open prevBad aBad A.toShared h : ℚ)
            have hsub : ((sG - sA : ℕ) : ℚ) + (sA : ℚ) = (sG : ℚ) := by
              rw [Nat.cast_sub (by omega : sA ≤ sG)]; ring
            have hbadQ : (hlBadSStep M₀ θ_open prevBad aBad A.toShared h : ℚ) ≤ (sG : ℚ) := by
              exact_mod_cast hbad_le
            have hmax : (1 - η_buf) * (sG : ℚ) ≤ ((sG - sA : ℕ) : ℚ) +
                ((sA : ℚ) - η_buf * (hlBadSStep M₀ θ_open prevBad aBad A.toShared h : ℚ)) := by
              nlinarith only [hsub, hbadQ, hη_nn]
            rw [max_eq_right hmax]; linarith only [hsub]
        · rw [if_neg hunb]
          cases h with
          | zero =>
            dsimp only
            by_cases hle : sA ≤ sB
            · rw [if_pos hle]
              obtain ⟨hA1, hA2, hA3, hA4⟩ := ha A hno.1
              obtain ⟨hB1, hB2, hB3, hB4⟩ := hprev B hno.2
              have hbad : hlBadSStep M₀ θ_open prevBad aBad (.mul A.toShared B.toShared) 0 =
                  aBad A.toShared + prevBad B.toShared := by
                conv_lhs => unfold hlBadSStep
                dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_neg hunb, if_pos hle]
              refine ⟨by simp [toOpen, hA1, hB1],
                ⟨by rw [hA1]; exact hno.1, by rw [hB1]; exact hno.2, hA2, hB2⟩,
                by dsimp only [hlPotDeg]; omega, ?_⟩
              simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hA4, hB4]
              push_cast; ring
            · rw [if_neg hle]
              obtain ⟨hA1, hA2, hA3, hA4⟩ := hprev A hno.1
              obtain ⟨hB1, hB2, hB3, hB4⟩ := ha B hno.2
              have hbad : hlBadSStep M₀ θ_open prevBad aBad (.mul A.toShared B.toShared) 0 =
                  aBad B.toShared + prevBad A.toShared := by
                conv_lhs => unfold hlBadSStep
                dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_neg hunb, if_neg hle]
              refine ⟨by simp [toOpen, hA1, hB1],
                ⟨by rw [hA1]; exact hno.1, by rw [hB1]; exact hno.2, hA2, hB2⟩,
                by dsimp only [hlPotDeg]; omega, ?_⟩
              simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hA4, hB4]
              push_cast; ring
          | succ h' =>
            dsimp only
            by_cases hle : sA ≤ sB
            · rw [if_pos hle]
              obtain ⟨hA1, hA2, hA3, hA4⟩ := ha A hno.1
              obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB h' hno.2
              have hbad : hlBadSStep M₀ θ_open prevBad aBad (.mul A.toShared B.toShared) (h' + 1) =
                  aBad A.toShared + hlBadSStep M₀ θ_open prevBad aBad B.toShared h' := by
                conv_lhs => unfold hlBadSStep
                dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_neg hunb, if_pos hle]
              refine ⟨by simp [toOpen, hA1, hB1],
                ⟨by rw [hA1]; exact hno.1, by rw [hB1]; exact hno.2, hA2, hB2⟩,
                by dsimp only [hlPotDeg]; calc (aTag A).hlPotDeg + (hlTagSStep M₀ θ_open prevTag aTag B h').hlPotDeg
                    ≤ Ma + ((h' + 1) * Ma + Mprev) := Nat.add_le_add hA3 hB3
                  _ = (h' + 1 + 1) * Ma + Mprev := by ring, ?_⟩
              simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hA4, hB4]
              push_cast; ring
            · rw [if_neg hle]
              obtain ⟨hB1, hB2, hB3, hB4⟩ := ha B hno.2
              obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA h' hno.1
              have hbad : hlBadSStep M₀ θ_open prevBad aBad (.mul A.toShared B.toShared) (h' + 1) =
                  aBad B.toShared + hlBadSStep M₀ θ_open prevBad aBad A.toShared h' := by
                conv_lhs => unfold hlBadSStep
                dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_neg hunb, if_neg hle]
              refine ⟨by simp [toOpen, hA1, hB1],
                ⟨by rw [hA1]; exact hno.1, by rw [hB1]; exact hno.2, hA2, hB2⟩,
                by dsimp only [hlPotDeg]; calc (hlTagSStep M₀ θ_open prevTag aTag A h').hlPotDeg + (aTag B).hlPotDeg
                    ≤ ((h' + 1) * Ma + Mprev) + Ma := Nat.add_le_add hA3 hB3
                  _ = (h' + 1 + 1) * Ma + Mprev := by ring, ?_⟩
              simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hA4, hB4]
              push_cast; ring

private lemma hlTagS1_props {M₀ : ℕ} {θ_open η_buf : ℚ} (hη_nn : 0 ≤ η_buf)
    (G : OpenFormula U) (h : ℕ) (hno : G.NoOpened) :
    (hlTagS1 M₀ θ_open G h).toOpen = G ∧
    HLTrackInv M₀ θ_open (hlTagS1 M₀ θ_open G h) ∧
    (hlTagS1 M₀ θ_open G h).hlPotDeg ≤ h + 1 ∧
    (hlTagS1 M₀ θ_open G h).hlPhi η_buf =
      (G.andSize : ℚ) - η_buf * (hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) G.toShared h : ℚ) := by
  induction G generalizing h with
  | aff L c =>
    refine ⟨rfl, trivial, by simp [hlTagS1, hlPotDeg], ?_⟩
    simp [hlTagS1, hlPhi, OpenFormula.andSize_aff, OpenFormula.toShared, hlBadSStep]
  | xor A B ihA ihB =>
    obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA h hno.1
    obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB h hno.2
    refine ⟨by simp [hlTagS1, toOpen, hA1, hB1], ⟨hA2, hB2⟩, max_le hA3 hB3, ?_⟩
    simp only [hlTagS1, hlPhi, OpenFormula.andSize_xor, OpenFormula.toShared, hlBadSStep, hA4, hB4]
    push_cast; ring
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact False.elim hno
    | none =>
      set sA := A.andSize; set sB := B.andSize; set sG := sA + sB + 1
      have hA_sh : A.toShared.andSize = sA := rfl
      have hB_sh : B.toShared.andSize = sB := rfl
      unfold hlTagS1; dsimp only
      by_cases hsm : sG < M₀
      · rw [if_pos hsm]
        refine ⟨by simp [toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2],
          ⟨by simp [andSize_eq_toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2],
            hsm, ofOpenPlain_allPlain A, ofOpenPlain_allPlain B⟩,
          by simp [hlPotDeg], ?_⟩
        have hbad : hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) (.mul A.toShared B.toShared) h = sG := by
          conv_lhs => unfold hlBadSStep
          dsimp only; rw [hA_sh, hB_sh, if_pos hsm]
        simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, sG, sA, sB]; ring
      · rw [if_neg hsm]
        by_cases hunb : ((min sA sB + 1 : ℕ) : ℚ) ≤ θ_open * (sG : ℚ)
        · rw [if_pos hunb]
          by_cases hle : sA ≤ sB
          · rw [if_pos hle]
            obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB h hno.2
            have hB_sz : (hlTagS1 M₀ θ_open B h).andSize = sB := by rw [andSize_eq_toOpen, hB1]
            have hA_sz : (ofOpenPlain A).andSize = sA := by rw [andSize_eq_toOpen, ofOpenPlain_toOpen hno.1]
            have hbad : hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) (.mul A.toShared B.toShared) h =
                hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) B.toShared h := by
              conv_lhs => unfold hlBadSStep
              dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_pos hunb, if_pos hle]
            have hbad_le : hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) B.toShared h ≤ sG := by
              have := hlBadSStep_le_andSize M₀ θ_open (fun _ => 0) (fun _ => 0)
                (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) B.toShared h
              rw [hB_sh] at this; omega
            refine ⟨by simp [toOpen, ofOpenPlain_toOpen hno.1, hB1],
              ⟨by rw [hA_sz, hB_sz], rfl, by simpa only [min_eq_left hle] using hunb,
                by rw [hA_sz], by rw [hB_sz], ofOpenPlain_allPlain A,
                by rw [ofOpenPlain_toOpen hno.1]; exact hno.1, by rw [hB1]; exact hno.2, hB2⟩,
              hB3, ?_⟩
            simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hB4]
            change max ((1 - η_buf) * (sG : ℚ))
                (((sG - sB : ℕ) : ℚ) + ((sB : ℚ) - η_buf * (hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) B.toShared h : ℚ))) =
              (sG : ℚ) - η_buf * (hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) B.toShared h : ℚ)
            have hsub : ((sG - sB : ℕ) : ℚ) + (sB : ℚ) = (sG : ℚ) := by
              rw [Nat.cast_sub (by omega : sB ≤ sG)]; ring
            have hbadQ : (hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) B.toShared h : ℚ) ≤ (sG : ℚ) := by
              exact_mod_cast hbad_le
            have hmax : (1 - η_buf) * (sG : ℚ) ≤ ((sG - sB : ℕ) : ℚ) +
                ((sB : ℚ) - η_buf * (hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) B.toShared h : ℚ)) := by
              nlinarith only [hsub, hbadQ, hη_nn]
            rw [max_eq_right hmax]; linarith only [hsub]
          · rw [if_neg hle]
            obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA h hno.1
            have hA_sz : (hlTagS1 M₀ θ_open A h).andSize = sA := by rw [andSize_eq_toOpen, hA1]
            have hB_sz : (ofOpenPlain B).andSize = sB := by rw [andSize_eq_toOpen, ofOpenPlain_toOpen hno.2]
            have hbad : hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) (.mul A.toShared B.toShared) h =
                hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) A.toShared h := by
              conv_lhs => unfold hlBadSStep
              dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_pos hunb, if_neg hle]
            have hbad_le : hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) A.toShared h ≤ sG := by
              have := hlBadSStep_le_andSize M₀ θ_open (fun _ => 0) (fun _ => 0)
                (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) A.toShared h
              rw [hA_sh] at this; omega
            refine ⟨by simp [toOpen, hA1, ofOpenPlain_toOpen hno.2],
              ⟨by rw [hA_sz, hB_sz], by omega, by simpa only [min_eq_right (le_of_not_ge hle)] using hunb,
                by rw [hB_sz], by rw [hA_sz], ofOpenPlain_allPlain B,
                by rw [hA1]; exact hno.1, by rw [ofOpenPlain_toOpen hno.2]; exact hno.2, hA2⟩,
              hA3, ?_⟩
            simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hA4]
            change max ((1 - η_buf) * (sG : ℚ))
                (((sG - sA : ℕ) : ℚ) + ((sA : ℚ) - η_buf * (hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) A.toShared h : ℚ))) =
              (sG : ℚ) - η_buf * (hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) A.toShared h : ℚ)
            have hsub : ((sG - sA : ℕ) : ℚ) + (sA : ℚ) = (sG : ℚ) := by
              rw [Nat.cast_sub (by omega : sA ≤ sG)]; ring
            have hbadQ : (hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) A.toShared h : ℚ) ≤ (sG : ℚ) := by
              exact_mod_cast hbad_le
            have hmax : (1 - η_buf) * (sG : ℚ) ≤ ((sG - sA : ℕ) : ℚ) +
                ((sA : ℚ) - η_buf * (hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) A.toShared h : ℚ)) := by
              nlinarith only [hsub, hbadQ, hη_nn]
            rw [max_eq_right hmax]; linarith only [hsub]
        · rw [if_neg hunb]
          cases h with
          | zero =>
            dsimp only
            have hbad : hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) (.mul A.toShared B.toShared) 0 = 0 := by
              conv_lhs => unfold hlBadSStep
              dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_neg hunb]
              split_ifs <;> rfl
            refine ⟨by simp [toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2],
              ⟨Nat.cast_nonneg _, ?_, ⟨ofOpenPlain_allPlain A, ofOpenPlain_allPlain B⟩⟩,
              by simp [hlPotDeg, toOpen, spineDeg], ?_⟩
            · simp [andSize_eq_toOpen, toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2, OpenFormula.andSize_mul]
            · simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad]; ring
          | succ h' =>
            dsimp only
            by_cases hle : sA ≤ sB
            · rw [if_pos hle]
              obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB h' hno.2
              have hbad : hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) (.mul A.toShared B.toShared) (h' + 1) =
                  hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) B.toShared h' := by
                conv_lhs => unfold hlBadSStep
                dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_neg hunb, if_pos hle, zero_add]
              have hA_sz : (ofOpenPlain A).andSize = sA := by rw [andSize_eq_toOpen, ofOpenPlain_toOpen hno.1]
              have hA_sp : spineDeg 1 (ofOpenPlain A).toOpen = 1 := by
                rw [ofOpenPlain_toOpen hno.1]; exact spineDeg_eq_one_of_noOpened hno.1
              refine ⟨by simp [toOpen, ofOpenPlain_toOpen hno.1, hB1],
                ⟨by simp [toOpen, ofOpenPlain_toOpen hno.1, hno.1], by rw [hB1]; exact hno.2,
                  ⟨Nat.cast_nonneg _, by rw [hA_sz], (ofOpenPlain_allPlain A).to_allPlainOrOpened⟩, hB2⟩,
                by dsimp only [hlPotDeg]; rw [hA_sp]; omega, ?_⟩
              simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hB4]
              push_cast; ring
            · rw [if_neg hle]
              obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA h' hno.1
              have hbad : hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) (.mul A.toShared B.toShared) (h' + 1) =
                  hlBadSStep M₀ θ_open (fun _ => 0) (fun _ => 0) A.toShared h' := by
                conv_lhs => unfold hlBadSStep
                dsimp only; rw [hA_sh, hB_sh, if_neg hsm, if_neg hunb, if_neg hle, zero_add]
              have hB_sz : (ofOpenPlain B).andSize = sB := by rw [andSize_eq_toOpen, ofOpenPlain_toOpen hno.2]
              have hB_sp : spineDeg 1 (ofOpenPlain B).toOpen = 1 := by
                rw [ofOpenPlain_toOpen hno.2]; exact spineDeg_eq_one_of_noOpened hno.2
              refine ⟨by simp [toOpen, hA1, ofOpenPlain_toOpen hno.2],
                ⟨by rw [hA1]; exact hno.1, by simp [toOpen, ofOpenPlain_toOpen hno.2, hno.2],
                  hA2, ⟨Nat.cast_nonneg _, by rw [hB_sz], (ofOpenPlain_allPlain B).to_allPlainOrOpened⟩⟩,
                by dsimp only [hlPotDeg]; rw [hB_sp]; omega, ?_⟩
              simp only [hlPhi, OpenFormula.andSize_mul, OpenFormula.toShared, hbad, hA4]
              push_cast; ring

private lemma hlTagS_props {M₀ : ℕ} {θ_open η_buf : ℚ} (hη_nn : 0 ≤ η_buf)
    (sch : HLSchedule) (m : ℕ) :
    ∀ (h : ℕ) (G : OpenFormula U), G.NoOpened →
      (hlTagS M₀ θ_open sch m h G).toOpen = G ∧
      HLTrackInv M₀ θ_open (hlTagS M₀ θ_open sch m h G) ∧
      (hlTagS M₀ θ_open sch m h G).hlPotDeg ≤ hlMultS sch m h ∧
      (hlTagS M₀ θ_open sch m h G).hlPhi η_buf =
        (G.andSize : ℚ) - η_buf * (hlBadS M₀ θ_open sch m h G.toShared : ℚ) := by
  induction m with
  | zero =>
    intro h G hno
    have hsz : (ofOpenPlain G).andSize = G.andSize := by rw [andSize_eq_toOpen, ofOpenPlain_toOpen hno]
    have hsp : spineDeg 1 (ofOpenPlain G).toOpen = 1 := by
      rw [ofOpenPlain_toOpen hno]; exact spineDeg_eq_one_of_noOpened hno
    refine ⟨ofOpenPlain_toOpen hno,
      ⟨Nat.cast_nonneg _, by rw [hsz], (ofOpenPlain_allPlain G).to_allPlainOrOpened⟩,
      by dsimp only [hlTagS, hlPotDeg, hlMultS]; rw [hsp],
      by simp [hlTagS, hlPhi, hlBadS]⟩
  | succ m' ih =>
    cases m' with
    | zero =>
      intro h G hno
      simpa only [hlTagS, hlBadS, hlMultS] using hlTagS1_props hη_nn G h hno
    | succ m'' =>
      intro h G hno
      have hprev := ih (sch.H_B (m'' + 1))
      have hMprev : 1 ≤ hlMultS sch (m'' + 1) (sch.H_B (m'' + 1)) := hlMultS_pos sch _ _
      have ha_props : ∀ X : OpenFormula U, X.NoOpened →
          (hlTagAStep M₀ θ_open (hlTagS M₀ θ_open sch (m'' + 1) (sch.H_B (m'' + 1))) X (sch.H_A (m'' + 2))).toOpen = X ∧
          HLTrackInv M₀ θ_open (hlTagAStep M₀ θ_open (hlTagS M₀ θ_open sch (m'' + 1) (sch.H_B (m'' + 1))) X (sch.H_A (m'' + 2))) ∧
          (hlTagAStep M₀ θ_open (hlTagS M₀ θ_open sch (m'' + 1) (sch.H_B (m'' + 1))) X (sch.H_A (m'' + 2))).hlPotDeg ≤
            (sch.H_A (m'' + 2) + 1) * hlMultS sch (m'' + 1) (sch.H_B (m'' + 1)) ∧
          (hlTagAStep M₀ θ_open (hlTagS M₀ θ_open sch (m'' + 1) (sch.H_B (m'' + 1))) X (sch.H_A (m'' + 2))).hlPhi η_buf =
            (X.andSize : ℚ) - η_buf * (hlBadAStep M₀ θ_open (hlBadS M₀ θ_open sch (m'' + 1) (sch.H_B (m'' + 1))) X.toShared (sch.H_A (m'' + 2)) : ℚ) :=
        fun X hX => hlTagAStep_props hη_nn hMprev (hlBadS_le_andSize M₀ θ_open sch _ _) hprev X (sch.H_A (m'' + 2)) hX
      have hMa : 1 ≤ (sch.H_A (m'' + 2) + 1) * hlMultS sch (m'' + 1) (sch.H_B (m'' + 1)) :=
        Nat.mul_le_mul (by omega : 1 ≤ sch.H_A (m'' + 2) + 1) hMprev
      have hres := hlTagSStep_props hη_nn hMprev hMa
        (hlBadS_le_andSize M₀ θ_open sch _ _)
        (fun H => hlBadAStep_le_andSize M₀ θ_open _ (hlBadS_le_andSize M₀ θ_open sch _ _) H _)
        hprev ha_props G h hno
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      calc (hlTagS M₀ θ_open sch (m'' + 2) h G).hlPotDeg
          ≤ (h + 1) * ((sch.H_A (m'' + 2) + 1) * hlMultS sch (m'' + 1) (sch.H_B (m'' + 1))) +
              hlMultS sch (m'' + 1) (sch.H_B (m'' + 1)) := hres.2.2.1
        _ = hlMultS sch (m'' + 2) h := by
            conv_rhs => unfold hlMultS
            ring

/-- Start-of-round Heavy-Light tagger on a quiescent `OpenFormula U`. -/
def hlTagStart (M₀ : ℕ) (θ_open : ℚ) (sch : HLSchedule) (S q : ℕ) : OpenFormula U → HLTracked U
  | .aff L c => .aff L c
  | .xor A B => .xor (hlTagStart M₀ θ_open sch S q A) (hlTagStart M₀ θ_open sch S q B)
  | .mul .opened A B => .mul .opened (hlTagStart M₀ θ_open sch S q A) (hlTagStart M₀ θ_open sch S q B)
  | .mul .none A B =>
    if M₀ ≤ A.andSize + B.andSize + 1 then
      hlTagS M₀ θ_open sch S q (.mul .none A B)
    else
      .mul .plain (ofOpenPlain A) (ofOpenPlain B)

lemma hlTagStart_props {M₀ S q : ℕ} {θ_open ε η_buf : ℚ} {sch : HLSchedule}
    (hη_nn : 0 ≤ η_buf) {F : OpenFormula U}
    (hno : F.NoOpenedInsideNone) (hq : HLPhaseT1Quiescent M₀ θ_open sch S q ε F) :
    (hlTagStart M₀ θ_open sch S q F).toOpen = F ∧
    HLTrackInv M₀ θ_open (hlTagStart M₀ θ_open sch S q F) ∧
    (hlTagStart M₀ θ_open sch S q F).hlPotDeg ≤ hlMultS sch S q * spineDeg 1 F ∧
    (hlTagStart M₀ θ_open sch S q F).hlPhi η_buf ≤
      (1 - ε * η_buf) * (F.sumBigUnmarked M₀ : ℚ) := by
  have hMpos : 1 ≤ hlMultS sch S q := hlMultS_pos sch S q
  induction F with
  | aff L c =>
    refine ⟨rfl, trivial, by simp [hlTagStart, hlPotDeg, spineDeg]; omega,
      by simp [hlTagStart, hlPhi, OpenFormula.sumBigUnmarked]⟩
  | xor A B ihA ihB =>
    obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA hno.1 hq.1
    obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB hno.2 hq.2
    refine ⟨by simp [hlTagStart, toOpen, hA1, hB1], ⟨hA2, hB2⟩, ?_, ?_⟩
    · simp only [hlTagStart, hlPotDeg, spineDeg]
      exact max_le (le_trans hA3 (Nat.mul_le_mul_left _ (le_max_left _ _)))
        (le_trans hB3 (Nat.mul_le_mul_left _ (le_max_right _ _)))
    · simp only [hlTagStart, hlPhi, OpenFormula.sumBigUnmarked, Nat.cast_add, mul_add]
      exact add_le_add hA4 hB4
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      obtain ⟨hA1, hA2, hA3, hA4⟩ := ihA hno.1 hq.1
      obtain ⟨hB1, hB2, hB3, hB4⟩ := ihB hno.2 hq.2
      refine ⟨by simp [hlTagStart, toOpen, hA1, hB1], ⟨hA2, hB2⟩, ?_, ?_⟩
      · simp only [hlTagStart, hlPotDeg, spineDeg, mul_add]
        exact Nat.add_le_add hA3 hB3
      · simp only [hlTagStart, hlPhi, OpenFormula.sumBigUnmarked, Nat.cast_add, mul_add]
        exact add_le_add hA4 hB4
    | none =>
      unfold hlTagStart; split_ifs with hbig
      · obtain ⟨h1, h2, h3, h4⟩ := hlTagS_props hη_nn sch S q (.mul .none A B) hno
        refine ⟨h1, h2, by simpa [spineDeg] using h3, ?_⟩
        rw [h4]; simp only [OpenFormula.sumBigUnmarked, hbig, ↓reduceIte, OpenFormula.andSize_mul, OpenFormula.toShared]
        have hbad : ε * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) <
            (hlBadS M₀ θ_open sch S q (.mul A.toShared B.toShared) : ℚ) := hq hbig
        nlinarith only [hbad, hη_nn]
      · refine ⟨by simp [toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2],
          ⟨by simp [andSize_eq_toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2]; omega,
            ofOpenPlain_allPlain A, ofOpenPlain_allPlain B⟩,
          by simp [hlPotDeg, spineDeg]; omega,
          by simp [hlPhi, OpenFormula.sumBigUnmarked, hbig]⟩

/-! #### `HLTracked.simplifyConst` (Zero-Counter Static-OrigBal Simplification) -/

noncomputable def simplifyConst (M₀ : ℕ) (θ η_buf : ℚ) : HLTracked U → HLTracked U
  | .aff L c =>
    letI := Classical.propDecidable
    if ∀ x : U, L x + c = 0 then .aff 0 0
    else if ∀ x : U, L x + c = 1 then .aff 0 1
    else .aff L c
  | .xor A B => .xor (A.simplifyConst M₀ θ η_buf) (B.simplifyConst M₀ θ η_buf)
  | .capped cap body => .capped cap (body.simplifyConst M₀ θ η_buf)
  | .mul tag A B =>
    letI := Classical.propDecidable
    let A' := A.simplifyConst M₀ θ η_buf
    let B' := B.simplifyConst M₀ θ η_buf
    match tag with
    | .opened =>
      if (∀ x, A'.eval x = 0) ∨ (∀ x, B'.eval x = 0) ∨ (∀ x, A'.eval x * B'.eval x = 0) then .aff 0 0
      else if ∀ x, A'.eval x = 1 then B'
      else if ∀ x, B'.eval x = 1 then A'
      else .mul .opened A' B'
    | .plain =>
      if (∀ x, A'.eval x = 0) ∨ (∀ x, B'.eval x = 0) ∨ (∀ x, A'.eval x * B'.eval x = 0) then .aff 0 0
      else if ∀ x, A'.eval x = 1 then B'
      else if ∀ x, B'.eval x = 1 then A'
      else .mul .plain A' B'
    | .origSmall s₀ =>
      if (∀ x, A'.eval x = 0) ∨ (∀ x, B'.eval x = 0) ∨ (∀ x, A'.eval x * B'.eval x = 0) then .aff 0 0
      else if ∀ x, A'.eval x = 1 then B'
      else if ∀ x, B'.eval x = 1 then A'
      else .mul (.origSmall s₀) A' B'
    | .origBal =>
      if (∀ x, A'.eval x = 0) ∨ (∀ x, B'.eval x = 0) ∨ (∀ x, A'.eval x * B'.eval x = 0) then .aff 0 0
      else if ∀ x, A'.eval x = 1 then B'
      else if ∀ x, B'.eval x = 1 then A'
      else if A'.andSize + B'.andSize + 1 < M₀ then .mul .plain A'.toPlain B'.toPlain
      else .mul .origBal A' B'
    | .origUnbal s₀ sMin₀ sLg₀ true =>
      if (∀ x, A'.eval x = 0) ∨ (∀ x, B'.eval x = 0) ∨ (∀ x, A'.eval x * B'.eval x = 0) then .aff 0 0
      else if ∀ x, A'.eval x = 1 then B'
      else if ∀ x, B'.eval x = 1 then .capped ((1 - η_buf) * (s₀ : ℚ)) A'.toPlain
      else if A'.andSize + B'.andSize + 1 < M₀ then .mul .plain A'.toPlain B'.toPlain
      else if θ * ((A'.andSize + B'.andSize + 1 : ℕ) : ℚ) < ((min A'.andSize B'.andSize + 1 : ℕ) : ℚ) then
        .capped ((1 - η_buf) * (s₀ : ℚ)) (.mul .plain A'.toPlain B'.toPlain)
      else .mul (.origUnbal s₀ sMin₀ sLg₀ true) A' B'
    | .origUnbal s₀ sMin₀ sLg₀ false =>
      if (∀ x, A'.eval x = 0) ∨ (∀ x, B'.eval x = 0) ∨ (∀ x, A'.eval x * B'.eval x = 0) then .aff 0 0
      else if ∀ x, B'.eval x = 1 then A'
      else if ∀ x, A'.eval x = 1 then .capped ((1 - η_buf) * (s₀ : ℚ)) B'.toPlain
      else if A'.andSize + B'.andSize + 1 < M₀ then .mul .plain A'.toPlain B'.toPlain
      else if θ * ((A'.andSize + B'.andSize + 1 : ℕ) : ℚ) < ((min A'.andSize B'.andSize + 1 : ℕ) : ℚ) then
        .capped ((1 - η_buf) * (s₀ : ℚ)) (.mul .plain A'.toPlain B'.toPlain)
      else .mul (.origUnbal s₀ sMin₀ sLg₀ false) A' B'

lemma simplifyConst_noOpened (M₀ : ℕ) (θ η_buf : ℚ) {T : HLTracked U}
    (h : T.toOpen.NoOpened) : (T.simplifyConst M₀ θ η_buf).toOpen.NoOpened := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ ih => exact ih h
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact False.elim h
    | plain =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩
    | origSmall _ =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩
    | origBal =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨(toPlain_allPlain _).to_noOpened, (toPlain_allPlain _).to_noOpened⟩
      · exact ⟨ihA h.1, ihB h.2⟩
    | origUnbal _ _ _ lgR =>
      cases lgR <;> (unfold simplifyConst; dsimp only; split_ifs)
      · trivial
      · exact ihA h.1
      · exact (toPlain_allPlain _).to_noOpened
      · exact ⟨(toPlain_allPlain _).to_noOpened, (toPlain_allPlain _).to_noOpened⟩
      · exact ⟨(toPlain_allPlain _).to_noOpened, (toPlain_allPlain _).to_noOpened⟩
      · exact ⟨ihA h.1, ihB h.2⟩
      · trivial
      · exact ihB h.2
      · exact (toPlain_allPlain _).to_noOpened
      · exact ⟨(toPlain_allPlain _).to_noOpened, (toPlain_allPlain _).to_noOpened⟩
      · exact ⟨(toPlain_allPlain _).to_noOpened, (toPlain_allPlain _).to_noOpened⟩
      · exact ⟨ihA h.1, ihB h.2⟩

lemma simplifyConst_eval (M₀ : ℕ) (θ η_buf : ℚ) {T : HLTracked U}
    (hno : T.toOpen.NoOpenedInsideNone) (x : U) :
    (T.simplifyConst M₀ θ η_buf).eval x = T.eval x := by
  classical
  induction T with
  | aff L c =>
    unfold simplifyConst; split_ifs with h0 h1
    · simp [h0 x]
    · simp [h1 x]
    · rfl
  | xor A B ihA ihB => simp only [simplifyConst, eval_xor, ihA hno.1, ihB hno.2]
  | capped _ _ ih => simp only [simplifyConst, eval_capped, ih hno]
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      have hA := ihA hno.1; have hB := ihB hno.2
      unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2
      · rcases h0 with hA0 | hB0 | hAB0
        · simp [← hA, hA0 x]
        · simp [← hB, hB0 x]
        · simp [← hA, ← hB, hAB0 x]
      · simp [← hA, ← hB, h1 x]
      · simp [← hA, ← hB, h2 x]
      · simp [← hA, ← hB]
    | plain =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2
      · rcases h0 with hA0 | hB0 | hAB0
        · simp [← hA, hA0 x]
        · simp [← hB, hB0 x]
        · simp [← hA, ← hB, hAB0 x]
      · simp [← hA, ← hB, h1 x]
      · simp [← hA, ← hB, h2 x]
      · simp [← hA, ← hB]
    | origSmall _ =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2
      · rcases h0 with hA0 | hB0 | hAB0
        · simp [← hA, hA0 x]
        · simp [← hB, hB0 x]
        · simp [← hA, ← hB, hAB0 x]
      · simp [← hA, ← hB, h1 x]
      · simp [← hA, ← hB, h2 x]
      · simp [← hA, ← hB]
    | origBal =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      have hAno := simplifyConst_noOpened M₀ θ η_buf hno.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf hno.2
      unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt
      · rcases h0 with hA0 | hB0 | hAB0
        · simp [← hA, hA0 x]
        · simp [← hB, hB0 x]
        · simp [← hA, ← hB, hAB0 x]
      · simp [← hA, ← hB, h1 x]
      · simp [← hA, ← hB, h2 x]
      · simp [toPlain_eval_of_noOpened hAno, toPlain_eval_of_noOpened hBno, ← hA, ← hB]
      · simp [← hA, ← hB]
    | origUnbal _ _ _ lgR =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      have hAno := simplifyConst_noOpened M₀ θ η_buf hno.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf hno.2
      cases lgR
      · unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt hbal
        · rcases h0 with hA0 | hB0 | hAB0
          · simp [← hA, hA0 x]
          · simp [← hB, hB0 x]
          · simp [← hA, ← hB, hAB0 x]
        · simp [← hA, ← hB, h1 x]
        · simp [toPlain_eval_of_noOpened hBno, ← hA, ← hB, h2 x]
        · simp [toPlain_eval_of_noOpened hAno, toPlain_eval_of_noOpened hBno, ← hA, ← hB]
        · simp [toPlain_eval_of_noOpened hAno, toPlain_eval_of_noOpened hBno, ← hA, ← hB]
        · simp [← hA, ← hB]
      · unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt hbal
        · rcases h0 with hA0 | hB0 | hAB0
          · simp [← hA, hA0 x]
          · simp [← hB, hB0 x]
          · simp [← hA, ← hB, hAB0 x]
        · simp [← hA, ← hB, h1 x]
        · simp [toPlain_eval_of_noOpened hAno, ← hA, ← hB, h2 x]
        · simp [toPlain_eval_of_noOpened hAno, toPlain_eval_of_noOpened hBno, ← hA, ← hB]
        · simp [toPlain_eval_of_noOpened hAno, toPlain_eval_of_noOpened hBno, ← hA, ← hB]
        · simp [← hA, ← hB]

lemma simplifyConst_andSize_le (M₀ : ℕ) (θ η_buf : ℚ) {T : HLTracked U}
    (hno : T.toOpen.NoOpenedInsideNone) : (T.simplifyConst M₀ θ η_buf).andSize ≤ T.andSize := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> simp [andSize]
  | xor _ _ ihA ihB => have := ihA hno.1; have := ihB hno.2; simp only [simplifyConst, andSize]; omega
  | capped _ _ ih => exact ih hno
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      have := ihA hno.1; have := ihB hno.2
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [andSize] <;> omega
    | plain =>
      have := ihA hno.1.to_noOpenedInsideNone; have := ihB hno.2.to_noOpenedInsideNone
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [andSize] <;> omega
    | origSmall _ =>
      have := ihA hno.1.to_noOpenedInsideNone; have := ihB hno.2.to_noOpenedInsideNone
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [andSize] <;> omega
    | origBal =>
      have := ihA hno.1.to_noOpenedInsideNone; have := ihB hno.2.to_noOpenedInsideNone
      have hAno := simplifyConst_noOpened M₀ θ η_buf hno.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf hno.2
      unfold simplifyConst; dsimp only; split_ifs <;>
        simp only [andSize, toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno] <;> omega
    | origUnbal _ _ _ lgR =>
      have := ihA hno.1.to_noOpenedInsideNone; have := ihB hno.2.to_noOpenedInsideNone
      have hAno := simplifyConst_noOpened M₀ θ η_buf hno.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf hno.2
      cases lgR <;> (unfold simplifyConst; dsimp only; split_ifs <;>
        simp only [andSize, toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno] <;> omega)

lemma simplifyConst_allPlain (M₀ : ℕ) (θ η_buf : ℚ) {T : HLTracked U}
    (h : T.AllPlain) : (T.simplifyConst M₀ θ η_buf).AllPlain := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => exact False.elim h
  | mul tag _ _ ihA ihB =>
    cases tag with
    | plain =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩
    | _ => exact False.elim h

lemma simplifyConst_allPlainOrOpened (M₀ : ℕ) (θ η_buf : ℚ) {T : HLTracked U}
    (h : T.AllPlainOrOpened) : (T.simplifyConst M₀ θ η_buf).AllPlainOrOpened := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => exact False.elim h
  | mul tag A B ihA ihB =>
    cases tag with
    | plain => exact (simplifyConst_allPlain M₀ θ η_buf (show (HLTracked.mul .plain A B).AllPlain from h)).to_allPlainOrOpened
    | opened =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩
    | _ => exact False.elim h

lemma simplifyConst_spineDeg_le_of_allPlainOrOpened (M₀ : ℕ) (θ η_buf : ℚ) {T : HLTracked U}
    (h : T.AllPlainOrOpened) :
    spineDeg 1 (T.simplifyConst M₀ θ η_buf).toOpen ≤ spineDeg 1 T.toOpen := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> simp [toOpen, spineDeg]
  | xor _ _ ihA ihB => exact max_le_max (ihA h.1) (ihB h.2)
  | capped _ _ _ => exact False.elim h
  | mul tag A B ihA ihB =>
    cases tag with
    | plain =>
      have hpl := simplifyConst_allPlain M₀ θ η_buf (show (HLTracked.mul .plain A B).AllPlain from h)
      rw [spineDeg_eq_one_of_noOpened hpl.to_noOpened]; exact le_rfl
    | opened =>
      have hA := ihA h.1; have hB := ihB h.2
      have h1 := spineDeg_pos (M₀ := 1) (by omega) A.toOpen
      have h2 := spineDeg_pos (M₀ := 1) (by omega) B.toOpen
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [toOpen, spineDeg] <;> omega
    | _ => exact False.elim h

lemma simplifyConst_origBalCount_le (M₀ : ℕ) (θ η_buf : ℚ) {T : HLTracked U}
    (h : HLTrackInv M₀ θ_open T) : (T.simplifyConst M₀ θ η_buf).origBalCount ≤ T.origBalCount := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> simp [origBalCount]
  | xor _ _ ihA ihB => have := ihA h.1; have := ihB h.2; simp only [simplifyConst, origBalCount]; omega
  | capped _ _ _ => exact le_rfl
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      have := ihA h.1; have := ihB h.2
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [origBalCount] <;> omega
    | plain =>
      have hpl := simplifyConst_allPlain M₀ θ η_buf (show (HLTracked.mul .plain A B).AllPlain from ⟨h.2.1, h.2.2⟩)
      rw [origBalCount_eq_zero_of_allPlain hpl]; exact Nat.zero_le _
    | origSmall _ =>
      have hA := simplifyConst_allPlain M₀ θ η_buf h.2.2.1
      have hB := simplifyConst_allPlain M₀ θ η_buf h.2.2.2
      unfold simplifyConst; dsimp only; split_ifs
      · exact Nat.zero_le _
      · rw [origBalCount_eq_zero_of_allPlain hB]; exact Nat.zero_le _
      · rw [origBalCount_eq_zero_of_allPlain hA]; exact Nat.zero_le _
      · exact le_rfl
    | origBal =>
      have := ihA h.2.2.1; have := ihB h.2.2.2
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [origBalCount] <;> omega
    | origUnbal _ _ _ lgR =>
      cases lgR
      · have := ihA h.2.2.2.2.2.2.2.2
        unfold simplifyConst; dsimp only; split_ifs <;> simp only [origBalCount] <;> omega
      · have := ihB h.2.2.2.2.2.2.2.2
        unfold simplifyConst; dsimp only; split_ifs <;> simp only [origBalCount] <;> omega

lemma simplifyConst_hlPotDeg_le (M₀ : ℕ) (θ η_buf : ℚ) {θ_open : ℚ} {T : HLTracked U}
    (h : HLTrackInv M₀ θ_open T) : (T.simplifyConst M₀ θ η_buf).hlPotDeg ≤ T.hlPotDeg := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> simp [hlPotDeg]
  | xor _ _ ihA ihB => exact max_le_max (ihA h.1) (ihB h.2)
  | capped _ body _ => exact simplifyConst_spineDeg_le_of_allPlainOrOpened M₀ θ η_buf h.2.2
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      have hA := ihA h.1; have hB := ihB h.2
      have := A.hlPotDeg_pos; have := B.hlPotDeg_pos
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [hlPotDeg] <;> omega
    | plain =>
      have hpl := simplifyConst_allPlain M₀ θ η_buf (show (HLTracked.mul .plain A B).AllPlain from ⟨h.2.1, h.2.2⟩)
      have hle : ∀ X : HLTracked U, X.AllPlain → X.hlPotDeg = 1 := by
        intro X; induction X with
        | aff _ _ => intro _; rfl
        | xor _ _ i1 i2 => intro hx; simp [hlPotDeg, i1 hx.1, i2 hx.2]
        | capped _ _ _ => intro hx; exact False.elim hx
        | mul t _ _ _ _ => intro hx; cases t <;> first | exact False.elim hx | rfl
      rw [hle _ hpl]; exact le_rfl
    | origSmall _ =>
      have hle : ∀ X : HLTracked U, X.AllPlain → X.hlPotDeg = 1 := by
        intro X; induction X with
        | aff _ _ => intro _; rfl
        | xor _ _ i1 i2 => intro hx; simp [hlPotDeg, i1 hx.1, i2 hx.2]
        | capped _ _ _ => intro hx; exact False.elim hx
        | mul t _ _ _ _ => intro hx; cases t <;> first | exact False.elim hx | rfl
      have hA := simplifyConst_allPlain M₀ θ η_buf h.2.2.1
      have hB := simplifyConst_allPlain M₀ θ η_buf h.2.2.2
      unfold simplifyConst; dsimp only; split_ifs
      · exact le_rfl
      · rw [hle _ hB]; exact le_rfl
      · rw [hle _ hA]; exact le_rfl
      · exact le_rfl
    | origBal =>
      have hA := ihA h.2.2.1; have hB := ihB h.2.2.2
      have := A.hlPotDeg_pos; have := B.hlPotDeg_pos
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [hlPotDeg] <;> omega
    | origUnbal _ _ _ lgR =>
      cases lgR
      · have hA := ihA h.2.2.2.2.2.2.2.2
        have hpos := A.hlPotDeg_pos
        unfold simplifyConst; dsimp only; split_ifs
        · exact hpos
        · exact hA
        · dsimp only [hlPotDeg]; rw [spineDeg_eq_one_of_noOpened (toPlain_allPlain _).to_noOpened]; exact hpos
        · exact hpos
        · dsimp only [hlPotDeg, toOpen, spineDeg]; exact hpos
        · exact hA
      · have hB := ihB h.2.2.2.2.2.2.2.2
        have hpos := B.hlPotDeg_pos
        unfold simplifyConst; dsimp only; split_ifs
        · exact hpos
        · exact hB
        · dsimp only [hlPotDeg]; rw [spineDeg_eq_one_of_noOpened (toPlain_allPlain _).to_noOpened]; exact hpos
        · exact hpos
        · dsimp only [hlPotDeg, toOpen, spineDeg]; exact hpos
        · exact hB

lemma simplifyConst_hlPhi_le {M₀ : ℕ} {θ θ_open η_buf : ℚ}
    (hη_le : η_buf ≤ 1) {T : HLTracked U} (h : HLTrackInv M₀ θ_open T) :
    (T.simplifyConst M₀ θ η_buf).hlPhi η_buf ≤ T.hlPhi η_buf := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> simp [hlPhi]
  | xor _ _ ihA ihB => exact add_le_add (ihA h.1) (ihB h.2)
  | capped _ _ _ => exact le_rfl
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      have hA := ihA h.1; have hB := ihB h.2
      have hA0 := h.1.phi_nonneg hη_le; have hB0 := h.2.phi_nonneg hη_le
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [hlPhi] <;> linarith
    | plain =>
      have hpl := simplifyConst_allPlain M₀ θ η_buf (show (HLTracked.mul .plain A B).AllPlain from ⟨h.2.1, h.2.2⟩)
      rw [hlPhi_eq_zero_of_allPlain η_buf hpl]; exact le_rfl
    | origSmall s₀ =>
      have h0 : 0 ≤ (1 - η_buf) * (s₀ : ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
      have hA := simplifyConst_allPlain M₀ θ η_buf h.2.2.1
      have hB := simplifyConst_allPlain M₀ θ η_buf h.2.2.2
      unfold simplifyConst; dsimp only; split_ifs
      · simpa [hlPhi] using h0
      · rw [hlPhi_eq_zero_of_allPlain η_buf hB]; exact h0
      · rw [hlPhi_eq_zero_of_allPlain η_buf hA]; exact h0
      · exact le_rfl
    | origBal =>
      have hA := ihA h.2.2.1; have hB := ihB h.2.2.2
      have hA0 := h.2.2.1.phi_nonneg hη_le; have hB0 := h.2.2.2.phi_nonneg hη_le
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [hlPhi] <;> linarith
    | origUnbal s₀ sMin₀ sLg₀ lgR =>
      have h0 : 0 ≤ (1 - η_buf) * (s₀ : ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
      have hsub_nn : (0 : ℚ) ≤ ((s₀ - sLg₀ : ℕ) : ℚ) := Nat.cast_nonneg _
      cases lgR
      · have hA := ihA h.2.2.2.2.2.2.2.2
        unfold simplifyConst; dsimp only; split_ifs
        · exact le_trans h0 (le_max_left _ _)
        · simp only [hlPhi]; exact le_trans (by linarith) (le_max_right _ _)
        · simp only [hlPhi]; exact le_max_left _ _
        · exact le_trans h0 (le_max_left _ _)
        · simp only [hlPhi]; exact le_max_left _ _
        · simp only [hlPhi]; exact max_le_max le_rfl (by linarith)
      · have hB := ihB h.2.2.2.2.2.2.2.2
        unfold simplifyConst; dsimp only; split_ifs
        · exact le_trans h0 (le_max_left _ _)
        · simp only [hlPhi]; exact le_trans (by linarith) (le_max_right _ _)
        · simp only [hlPhi]; exact le_max_left _ _
        · exact le_trans h0 (le_max_left _ _)
        · simp only [hlPhi]; exact le_max_left _ _
        · simp only [hlPhi]; exact max_le_max le_rfl (by linarith)

lemma simplifyConst_trackInv {M₀ : ℕ} {θ θ_open η_buf : ℚ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hη_le : η_buf ≤ 1) (hθo_eq : θ_open = (1 - η_buf) * θ)
    {T : HLTracked U} (h : HLTrackInv M₀ θ_open T) :
    HLTrackInv M₀ θ_open (T.simplifyConst M₀ θ η_buf) := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped cap body _ =>
    have hsz : (body.simplifyConst M₀ θ η_buf).andSize ≤ body.andSize :=
      simplifyConst_andSize_le M₀ θ η_buf h.2.2.to_noOpenedInsideNone
    have hszQ : ((body.simplifyConst M₀ θ η_buf).andSize : ℚ) ≤ (body.andSize : ℚ) := by
      exact_mod_cast hsz
    exact ⟨h.1, le_trans hszQ h.2.1, simplifyConst_allPlainOrOpened M₀ θ η_buf h.2.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩
    | plain =>
      have hA_sz := simplifyConst_andSize_le M₀ θ η_buf h.2.1.to_noOpened.to_noOpenedInsideNone
      have hB_sz := simplifyConst_andSize_le M₀ θ η_buf h.2.2.to_noOpened.to_noOpenedInsideNone
      have hApl := simplifyConst_allPlain M₀ θ η_buf h.2.1
      have hBpl := simplifyConst_allPlain M₀ θ η_buf h.2.2
      have hpl_inv : ∀ X : HLTracked U, X.AllPlain → X.andSize < M₀ → HLTrackInv M₀ θ_open X := by
        intro X; induction X with
        | aff _ _ => intro _ _; trivial
        | xor X₁ X₂ i1 i2 =>
          intro hX hXsz; simp only [andSize] at hXsz
          exact ⟨i1 hX.1 (by omega), i2 hX.2 (by omega)⟩
        | capped _ _ _ => intro hX; exact False.elim hX
        | mul t X₁ X₂ _ _ =>
          intro hX hXsz; cases t with
          | plain => exact ⟨hXsz, hX.1, hX.2⟩
          | _ => exact False.elim hX
      have hsz_lt : A.andSize + B.andSize + 1 < M₀ := h.1
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact hpl_inv _ hBpl (by omega)
      · exact hpl_inv _ hApl (by omega)
      · exact ⟨by omega, hApl, hBpl⟩
    | origSmall s₀ =>
      have hA_sz := simplifyConst_andSize_le M₀ θ η_buf h.2.2.1.to_noOpened.to_noOpenedInsideNone
      have hB_sz := simplifyConst_andSize_le M₀ θ η_buf h.2.2.2.to_noOpened.to_noOpenedInsideNone
      have hApl := simplifyConst_allPlain M₀ θ η_buf h.2.2.1
      have hBpl := simplifyConst_allPlain M₀ θ η_buf h.2.2.2
      have hpl_inv : ∀ X : HLTracked U, X.AllPlain → X.andSize < M₀ → HLTrackInv M₀ θ_open X := by
        intro X; induction X with
        | aff _ _ => intro _ _; trivial
        | xor X₁ X₂ i1 i2 =>
          intro hX hXsz; simp only [andSize] at hXsz
          exact ⟨i1 hX.1 (by omega), i2 hX.2 (by omega)⟩
        | capped _ _ _ => intro hX; exact False.elim hX
        | mul t X₁ X₂ _ _ =>
          intro hX hXsz; cases t with
          | plain => exact ⟨hXsz, hX.1, hX.2⟩
          | _ => exact False.elim hX
      have hsz_le : A.andSize + B.andSize + 1 ≤ s₀ := h.1
      have hs0_lt : s₀ < M₀ := h.2.1
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact hpl_inv _ hBpl (by omega)
      · exact hpl_inv _ hApl (by omega)
      · exact ⟨by omega, h.2.1, hApl, hBpl⟩
    | origBal =>
      have hAno := simplifyConst_noOpened M₀ θ η_buf h.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf h.2.1
      unfold simplifyConst; dsimp only; split_ifs with _ _ _ hlt
      · trivial
      · exact ihB h.2.2.2
      · exact ihA h.2.2.1
      · exact ⟨by rw [toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno]; exact hlt,
          toPlain_allPlain _, toPlain_allPlain _⟩
      · exact ⟨hAno, hBno, ihA h.2.2.1, ihB h.2.2.2⟩
    | origUnbal s₀ sMin₀ sLg₀ lgR =>
      cases lgR
      · rcases h with ⟨hsz0, hsum0, hunb0, hmin0, hlg0, hsm_pl, hAno0, hBno0, hlg_inv⟩
        have hAno := simplifyConst_noOpened M₀ θ η_buf hAno0
        have hBno := simplifyConst_noOpened M₀ θ η_buf hBno0
        have hA_sz := simplifyConst_andSize_le M₀ θ η_buf hAno0.to_noOpenedInsideNone
        have hB_sz := simplifyConst_andSize_le M₀ θ η_buf hBno0.to_noOpenedInsideNone
        have hcap0 : 0 ≤ (1 - η_buf) * (s₀ : ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
        have hsMin_le_cap : (sMin₀ : ℚ) ≤ (1 - η_buf) * (s₀ : ℚ) := by
          rw [hθo_eq] at hunb0
          have h1 : (sMin₀ : ℚ) + 1 ≤ (1 - η_buf) * θ * (s₀ : ℚ) := by push_cast at hunb0; exact hunb0
          have h2 : (1 - η_buf) * θ * (s₀ : ℚ) ≤ (1 - η_buf) * (s₀ : ℚ) := by
            have : 0 ≤ (1 - η_buf) * (s₀ : ℚ) := hcap0
            nlinarith only [this, hθ_le]
          linarith only [h1, h2]
        unfold simplifyConst; dsimp only; split_ifs with _ _ _ hlt hbal
        · trivial
        · exact ihA hlg_inv
        · refine ⟨hcap0, ?_, (toPlain_allPlain _).to_allPlainOrOpened⟩
          rw [toPlain_andSize_of_noOpened hBno]
          have hB_le : ((B.simplifyConst M₀ θ η_buf).andSize : ℚ) ≤ (sMin₀ : ℚ) := by
            exact_mod_cast le_trans hB_sz hmin0
          linarith only [hB_le, hsMin_le_cap]
        · exact ⟨by rw [toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno]; exact hlt,
            toPlain_allPlain _, toPlain_allPlain _⟩
        · refine ⟨hcap0, ?_, ⟨toPlain_allPlain _, toPlain_allPlain _⟩⟩
          simp only [andSize, toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno]
          have hmin_le : ((min (A.simplifyConst M₀ θ η_buf).andSize (B.simplifyConst M₀ θ η_buf).andSize + 1 : ℕ) : ℚ) ≤
              ((sMin₀ + 1 : ℕ) : ℚ) := by
            exact_mod_cast (show min (A.simplifyConst M₀ θ η_buf).andSize (B.simplifyConst M₀ θ η_buf).andSize + 1 ≤ sMin₀ + 1 by
              exact Nat.add_le_add_right (le_trans (min_le_right _ _) (le_trans hB_sz hmin0)) 1)
          rw [hθo_eq] at hunb0
          have hmul : θ * (((A.simplifyConst M₀ θ η_buf).andSize + (B.simplifyConst M₀ θ η_buf).andSize + 1 : ℕ) : ℚ) ≤
              θ * ((1 - η_buf) * (s₀ : ℚ)) := by linarith only [hbal, hmin_le, hunb0]
          exact le_of_mul_le_mul_left hmul hθ_pos
        · exact ⟨by omega, hsum0, hunb0, by omega, by omega,
            simplifyConst_allPlain M₀ θ η_buf hsm_pl, hAno, hBno, ihA hlg_inv⟩
      · rcases h with ⟨hsz0, hsum0, hunb0, hmin0, hlg0, hsm_pl, hAno0, hBno0, hlg_inv⟩
        have hAno := simplifyConst_noOpened M₀ θ η_buf hAno0
        have hBno := simplifyConst_noOpened M₀ θ η_buf hBno0
        have hA_sz := simplifyConst_andSize_le M₀ θ η_buf hAno0.to_noOpenedInsideNone
        have hB_sz := simplifyConst_andSize_le M₀ θ η_buf hBno0.to_noOpenedInsideNone
        have hcap0 : 0 ≤ (1 - η_buf) * (s₀ : ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
        have hsMin_le_cap : (sMin₀ : ℚ) ≤ (1 - η_buf) * (s₀ : ℚ) := by
          rw [hθo_eq] at hunb0
          have h1 : (sMin₀ : ℚ) + 1 ≤ (1 - η_buf) * θ * (s₀ : ℚ) := by push_cast at hunb0; exact hunb0
          have h2 : (1 - η_buf) * θ * (s₀ : ℚ) ≤ (1 - η_buf) * (s₀ : ℚ) := by
            have : 0 ≤ (1 - η_buf) * (s₀ : ℚ) := hcap0
            nlinarith only [this, hθ_le]
          linarith only [h1, h2]
        unfold simplifyConst; dsimp only; split_ifs with _ _ _ hlt hbal
        · trivial
        · exact ihB hlg_inv
        · refine ⟨hcap0, ?_, (toPlain_allPlain _).to_allPlainOrOpened⟩
          rw [toPlain_andSize_of_noOpened hAno]
          have hA_le : ((A.simplifyConst M₀ θ η_buf).andSize : ℚ) ≤ (sMin₀ : ℚ) := by
            exact_mod_cast le_trans hA_sz hmin0
          linarith only [hA_le, hsMin_le_cap]
        · exact ⟨by rw [toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno]; exact hlt,
            toPlain_allPlain _, toPlain_allPlain _⟩
        · refine ⟨hcap0, ?_, ⟨toPlain_allPlain _, toPlain_allPlain _⟩⟩
          simp only [andSize, toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno]
          have hmin_le : ((min (A.simplifyConst M₀ θ η_buf).andSize (B.simplifyConst M₀ θ η_buf).andSize + 1 : ℕ) : ℚ) ≤
              ((sMin₀ + 1 : ℕ) : ℚ) := by
            exact_mod_cast (show min (A.simplifyConst M₀ θ η_buf).andSize (B.simplifyConst M₀ θ η_buf).andSize + 1 ≤ sMin₀ + 1 by
              exact Nat.add_le_add_right (le_trans (min_le_left _ _) (le_trans hA_sz hmin0)) 1)
          rw [hθo_eq] at hunb0
          have hmul : θ * (((A.simplifyConst M₀ θ η_buf).andSize + (B.simplifyConst M₀ θ η_buf).andSize + 1 : ℕ) : ℚ) ≤
              θ * ((1 - η_buf) * (s₀ : ℚ)) := by linarith only [hbal, hmin_le, hunb0]
          exact le_of_mul_le_mul_left hmul hθ_pos
        · exact ⟨by omega, hsum0, hunb0, by omega, by omega,
            simplifyConst_allPlain M₀ θ η_buf hsm_pl, hAno, hBno, ihB hlg_inv⟩

omit [AddCommGroup U] [Module F2 U] in
private lemma hl_nonConst_of_not_zero_not_one {f : U → F2}
    (h0 : ¬ ∀ x : U, f x = 0) (h1 : ¬ ∀ x : U, f x = 1) : NonConst f := by
  constructor
  · push Not at h1; rcases h1 with ⟨x, hx⟩; exact ⟨x, (f2_eq_zero_or_one _).resolve_right hx⟩
  · push Not at h0; rcases h0 with ⟨x, hx⟩; exact ⟨x, (f2_eq_zero_or_one _).resolve_left hx⟩

lemma simplifyConst_allNonDeg (M₀ : ℕ) (θ η_buf : ℚ) {T : HLTracked U}
    (hno : T.toOpen.NoOpenedInsideNone) : (T.simplifyConst M₀ θ η_buf).toOpen.AllNonDeg := by
  classical
  have mkMul : ∀ {t : OpenTag} {X Y : OpenFormula U},
      X.AllNonDeg → Y.AllNonDeg →
      ¬ ((∀ x, X.eval x = 0) ∨ (∀ x, Y.eval x = 0) ∨ (∀ x, X.eval x * Y.eval x = 0)) →
      ¬ (∀ x, X.eval x = 1) → ¬ (∀ x, Y.eval x = 1) →
      (OpenFormula.mul t X Y).AllNonDeg := by
    intro t X Y hX hY h0 h1X h1Y
    have h0X : ¬ ∀ x, X.eval x = 0 := fun h => h0 (Or.inl h)
    have h0Y : ¬ ∀ x, Y.eval x = 0 := fun h => h0 (Or.inr (Or.inl h))
    have h0XY : ¬ ∀ x, X.eval x * Y.eval x = 0 := fun h => h0 (Or.inr (Or.inr h))
    refine ⟨hX, hY, hl_nonConst_of_not_zero_not_one h0X h1X, hl_nonConst_of_not_zero_not_one h0Y h1Y, ?_⟩
    constructor
    · rcases (hl_nonConst_of_not_zero_not_one h0X h1X).1 with ⟨x, hx⟩
      exact ⟨x, by dsimp only; rw [hx, zero_mul]⟩
    · push Not at h0XY; rcases h0XY with ⟨x, hx⟩
      exact ⟨x, (f2_eq_zero_or_one _).resolve_left hx⟩
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> trivial
  | xor _ _ ihA ihB => exact ⟨ihA hno.1, ihB hno.2⟩
  | capped _ _ ih => exact ih hno
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      have hA := ihA hno.1; have hB := ihB hno.2
      unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2
      · trivial
      · exact hB
      · exact hA
      · exact mkMul hA hB h0 h1 h2
    | plain =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2
      · trivial
      · exact hB
      · exact hA
      · exact mkMul hA hB h0 h1 h2
    | origSmall _ =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2
      · trivial
      · exact hB
      · exact hA
      · exact mkMul hA hB h0 h1 h2
    | origBal =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      have hAno := simplifyConst_noOpened M₀ θ η_buf hno.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf hno.2
      unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt
      · trivial
      · exact hB
      · exact hA
      · change (OpenFormula.mul .none (A.simplifyConst M₀ θ η_buf).toPlain.toOpen
            (B.simplifyConst M₀ θ η_buf).toPlain.toOpen).AllNonDeg
        rw [toPlain_toOpen_of_noOpened hAno, toPlain_toOpen_of_noOpened hBno]
        exact mkMul hA hB h0 h1 h2
      · exact mkMul hA hB h0 h1 h2
    | origUnbal _ _ _ lgR =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      have hAno := simplifyConst_noOpened M₀ θ η_buf hno.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf hno.2
      cases lgR
      · unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt hbal
        · trivial
        · exact hA
        · change (B.simplifyConst M₀ θ η_buf).toPlain.toOpen.AllNonDeg
          rw [toPlain_toOpen_of_noOpened hBno]; exact hB
        · change (OpenFormula.mul .none (A.simplifyConst M₀ θ η_buf).toPlain.toOpen
              (B.simplifyConst M₀ θ η_buf).toPlain.toOpen).AllNonDeg
          rw [toPlain_toOpen_of_noOpened hAno, toPlain_toOpen_of_noOpened hBno]
          exact mkMul hA hB h0 h2 h1
        · change (OpenFormula.mul .none (A.simplifyConst M₀ θ η_buf).toPlain.toOpen
              (B.simplifyConst M₀ θ η_buf).toPlain.toOpen).AllNonDeg
          rw [toPlain_toOpen_of_noOpened hAno, toPlain_toOpen_of_noOpened hBno]
          exact mkMul hA hB h0 h2 h1
        · exact mkMul hA hB h0 h2 h1
      · unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt hbal
        · trivial
        · exact hB
        · change (A.simplifyConst M₀ θ η_buf).toPlain.toOpen.AllNonDeg
          rw [toPlain_toOpen_of_noOpened hAno]; exact hA
        · change (OpenFormula.mul .none (A.simplifyConst M₀ θ η_buf).toPlain.toOpen
              (B.simplifyConst M₀ θ η_buf).toPlain.toOpen).AllNonDeg
          rw [toPlain_toOpen_of_noOpened hAno, toPlain_toOpen_of_noOpened hBno]
          exact mkMul hA hB h0 h1 h2
        · change (OpenFormula.mul .none (A.simplifyConst M₀ θ η_buf).toPlain.toOpen
              (B.simplifyConst M₀ θ η_buf).toPlain.toOpen).AllNonDeg
          rw [toPlain_toOpen_of_noOpened hAno, toPlain_toOpen_of_noOpened hBno]
          exact mkMul hA hB h0 h1 h2
        · exact mkMul hA hB h0 h1 h2

def AllUnbalThetaUnbal (θ : ℚ) : HLTracked U → Prop
  | .aff _ _ => True
  | .xor A B => A.AllUnbalThetaUnbal θ ∧ B.AllUnbalThetaUnbal θ
  | .capped _ _ => True
  | .mul .opened A B => A.AllUnbalThetaUnbal θ ∧ B.AllUnbalThetaUnbal θ
  | .mul .plain _ _ => True
  | .mul (.origSmall _) _ _ => True
  | .mul .origBal A B => A.AllUnbalThetaUnbal θ ∧ B.AllUnbalThetaUnbal θ
  | .mul (.origUnbal _ _ _ _) A B =>
      ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) ∧
      A.AllUnbalThetaUnbal θ ∧ B.AllUnbalThetaUnbal θ

lemma simplifyConst_allUnbalThetaUnbal (M₀ : ℕ) (θ η_buf : ℚ) (T : HLTracked U) :
    (T.simplifyConst M₀ θ η_buf).AllUnbalThetaUnbal θ := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> trivial
  | xor _ _ ihA ihB => exact ⟨ihA, ihB⟩
  | capped _ _ _ => trivial
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB
      · exact ihA
      · exact ⟨ihA, ihB⟩
    | plain =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB
      · exact ihA
      · trivial
    | origSmall _ =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB
      · exact ihA
      · trivial
    | origBal =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB
      · exact ihA
      · trivial
      · exact ⟨ihA, ihB⟩
    | origUnbal _ _ _ lgR =>
      cases lgR
      · unfold simplifyConst; dsimp only; split_ifs with _ _ _ _ hbal
        · trivial
        · exact ihA
        · trivial
        · trivial
        · trivial
        · exact ⟨le_of_not_gt hbal, ihA, ihB⟩
      · unfold simplifyConst; dsimp only; split_ifs with _ _ _ _ hbal
        · trivial
        · exact ihB
        · trivial
        · trivial
        · trivial
        · exact ⟨le_of_not_gt hbal, ihA, ihB⟩

/-! #### Top-Level Context `HLCtx` (Only `.xor` and `.mul .opened` Above the Hole!) -/

inductive HLCtx (U : Type u) [AddCommGroup U] [Module F2 U] : Type u
  | hole
  | xorL (C : HLCtx U) (B : HLTracked U)
  | xorR (A : HLTracked U) (C : HLCtx U)
  | openedL (C : HLCtx U) (B : HLTracked U)
  | openedR (A : HLTracked U) (C : HLCtx U)

namespace HLCtx

def plug : HLCtx U → HLTracked U → HLTracked U
  | .hole, H => H
  | .xorL C B, H => .xor (C.plug H) B
  | .xorR A C, H => .xor A (C.plug H)
  | .openedL C B, H => .mul .opened (C.plug H) B
  | .openedR A C, H => .mul .opened A (C.plug H)

def restrictSub (a : U) (W : Submodule F2 U) : HLCtx U → HLCtx W
  | .hole => .hole
  | .xorL C B => .xorL (C.restrictSub a W) (B.restrictSub a W)
  | .xorR A C => .xorR (A.restrictSub a W) (C.restrictSub a W)
  | .openedL C B => .openedL (C.restrictSub a W) (B.restrictSub a W)
  | .openedR A C => .openedR (A.restrictSub a W) (C.restrictSub a W)

lemma plug_restrictSub (a : U) (W : Submodule F2 U) (C : HLCtx U) (H : HLTracked U) :
    (C.restrictSub a W).plug (H.restrictSub a W) = (C.plug H).restrictSub a W := by
  induction C with
  | hole => rfl
  | xorL _ _ ih => simp [plug, restrictSub, HLTracked.restrictSub, ih]
  | xorR _ _ ih => simp [plug, restrictSub, HLTracked.restrictSub, ih]
  | openedL _ _ ih => simp [plug, restrictSub, HLTracked.restrictSub, ih]
  | openedR _ _ ih => simp [plug, restrictSub, HLTracked.restrictSub, ih]

lemma plug_andSize_sub (C : HLCtx U) (H₁ H₂ : HLTracked U) :
    (C.plug H₁).andSize + H₂.andSize = (C.plug H₂).andSize + H₁.andSize := by
  induction C with
  | hole => simp [plug]; omega
  | xorL _ _ ih => simp only [plug, andSize]; omega
  | xorR _ _ ih => simp only [plug, andSize]; omega
  | openedL _ _ ih => simp only [plug, andSize]; omega
  | openedR _ _ ih => simp only [plug, andSize]; omega

lemma plug_origBalCount_sub (C : HLCtx U) (H₁ H₂ : HLTracked U) :
    (C.plug H₁).origBalCount + H₂.origBalCount = (C.plug H₂).origBalCount + H₁.origBalCount := by
  induction C with
  | hole => simp [plug]; omega
  | xorL _ _ ih => simp only [plug, origBalCount]; omega
  | xorR _ _ ih => simp only [plug, origBalCount]; omega
  | openedL _ _ ih => simp only [plug, origBalCount]; omega
  | openedR _ _ ih => simp only [plug, origBalCount]; omega

lemma plug_eval_congr (C : HLCtx U) {H₁ H₂ : HLTracked U} (x : U) (h : H₁.eval x = H₂.eval x) :
    (C.plug H₁).eval x = (C.plug H₂).eval x := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => simp only [plug, eval, toOpen, OpenFormula.eval_xor] at ih ⊢; rw [ih]
  | xorR _ _ ih => simp only [plug, eval, toOpen, OpenFormula.eval_xor] at ih ⊢; rw [ih]
  | openedL _ _ ih => simp only [plug, eval, toOpen, OpenFormula.eval_mul] at ih ⊢; rw [ih]
  | openedR _ _ ih => simp only [plug, eval, toOpen, OpenFormula.eval_mul] at ih ⊢; rw [ih]

lemma plug_hlPhi_mono (η_buf : ℚ) (C : HLCtx U) {H₁ H₂ : HLTracked U}
    (h : H₁.hlPhi η_buf ≤ H₂.hlPhi η_buf) :
    (C.plug H₁).hlPhi η_buf ≤ (C.plug H₂).hlPhi η_buf := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => simp only [plug, hlPhi]; linarith only [ih]
  | xorR _ _ ih => simp only [plug, hlPhi]; linarith only [ih]
  | openedL _ _ ih => simp only [plug, hlPhi]; linarith only [ih]
  | openedR _ _ ih => simp only [plug, hlPhi]; linarith only [ih]

lemma plug_hlPotDeg_mono (C : HLCtx U) {H₁ H₂ : HLTracked U} (h : H₁.hlPotDeg ≤ H₂.hlPotDeg) :
    (C.plug H₁).hlPotDeg ≤ (C.plug H₂).hlPotDeg := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact max_le_max ih le_rfl
  | xorR _ _ ih => exact max_le_max le_rfl ih
  | openedL _ _ ih => exact Nat.add_le_add_right ih _
  | openedR _ _ ih => exact Nat.add_le_add_left ih _

lemma plug_trackInv_replace {M₀ : ℕ} {θ_open : ℚ} (C : HLCtx U) {H₁ H₂ : HLTracked U}
    (h1 : HLTrackInv M₀ θ_open (C.plug H₁)) (h2 : HLTrackInv M₀ θ_open H₂) :
    HLTrackInv M₀ θ_open (C.plug H₂) := by
  induction C with
  | hole => exact h2
  | xorL _ _ ih => exact ⟨ih h1.1, h1.2⟩
  | xorR _ _ ih => exact ⟨h1.1, ih h1.2⟩
  | openedL _ _ ih => exact ⟨ih h1.1, h1.2⟩
  | openedR _ _ ih => exact ⟨h1.1, ih h1.2⟩

lemma plug_trackInv_hole {M₀ : ℕ} {θ_open : ℚ} (C : HLCtx U) {H : HLTracked U}
    (h : HLTrackInv M₀ θ_open (C.plug H)) : HLTrackInv M₀ θ_open H := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | openedL _ _ ih => exact ih h.1
  | openedR _ _ ih => exact ih h.2

lemma plug_allNonDeg_hole (C : HLCtx U) {H : HLTracked U}
    (h : (C.plug H).toOpen.AllNonDeg) : H.toOpen.AllNonDeg := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | openedL _ _ ih => exact ih h.1
  | openedR _ _ ih => exact ih h.2.1

lemma plug_allUnbal_hole {θ : ℚ} (C : HLCtx U) {H : HLTracked U}
    (h : (C.plug H).AllUnbalThetaUnbal θ) : H.AllUnbalThetaUnbal θ := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | openedL _ _ ih => exact ih h.1
  | openedR _ _ ih => exact ih h.2

end HLCtx

def NoTopOrigBalOrUnbal : HLTracked U → Prop
  | .aff _ _ => True
  | .xor A B => A.NoTopOrigBalOrUnbal ∧ B.NoTopOrigBalOrUnbal
  | .capped _ _ => True
  | .mul .opened A B => A.NoTopOrigBalOrUnbal ∧ B.NoTopOrigBalOrUnbal
  | .mul .plain _ _ => True
  | .mul (.origSmall _) _ _ => True
  | .mul .origBal _ _ => False
  | .mul (.origUnbal _ _ _ _) _ _ => False

lemma exists_top_origBal_or_origUnbal {T : HLTracked U} (hnot : ¬ T.NoTopOrigBalOrUnbal) :
    (∃ (C : HLCtx U) (s₀ sMin₀ sLg₀ : ℕ) (lgR : Bool) (A B : HLTracked U),
      C.plug (.mul (.origUnbal s₀ sMin₀ sLg₀ lgR) A B) = T) ∨
    (∃ (C : HLCtx U) (A B : HLTracked U), C.plug (.mul .origBal A B) = T) := by
  induction T with
  | aff _ _ => exact False.elim (hnot trivial)
  | capped _ _ _ => exact False.elim (hnot trivial)
  | xor A B ihA ihB =>
    by_cases hA : A.NoTopOrigBalOrUnbal
    · rcases ihB (fun hB => hnot ⟨hA, hB⟩) with ⟨C, s₀, sM, sL, lgR, X, Y, hp⟩ | ⟨C, X, Y, hp⟩
      · exact Or.inl ⟨.xorR A C, s₀, sM, sL, lgR, X, Y, by simp [HLCtx.plug, hp]⟩
      · exact Or.inr ⟨.xorR A C, X, Y, by simp [HLCtx.plug, hp]⟩
    · rcases ihA hA with ⟨C, s₀, sM, sL, lgR, X, Y, hp⟩ | ⟨C, X, Y, hp⟩
      · exact Or.inl ⟨.xorL C B, s₀, sM, sL, lgR, X, Y, by simp [HLCtx.plug, hp]⟩
      · exact Or.inr ⟨.xorL C B, X, Y, by simp [HLCtx.plug, hp]⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      by_cases hA : A.NoTopOrigBalOrUnbal
      · rcases ihB (fun hB => hnot ⟨hA, hB⟩) with ⟨C, s₀, sM, sL, lgR, X, Y, hp⟩ | ⟨C, X, Y, hp⟩
        · exact Or.inl ⟨.openedR A C, s₀, sM, sL, lgR, X, Y, by simp [HLCtx.plug, hp]⟩
        · exact Or.inr ⟨.openedR A C, X, Y, by simp [HLCtx.plug, hp]⟩
      · rcases ihA hA with ⟨C, s₀, sM, sL, lgR, X, Y, hp⟩ | ⟨C, X, Y, hp⟩
        · exact Or.inl ⟨.openedL C B, s₀, sM, sL, lgR, X, Y, by simp [HLCtx.plug, hp]⟩
        · exact Or.inr ⟨.openedL C B, X, Y, by simp [HLCtx.plug, hp]⟩
    | plain => exact False.elim (hnot trivial)
    | origSmall _ => exact False.elim (hnot trivial)
    | origBal => exact Or.inr ⟨.hole, A, B, rfl⟩
    | origUnbal s₀ sM sL lgR => exact Or.inl ⟨.hole, s₀, sM, sL, lgR, A, B, rfl⟩

lemma sumBigUnmarked_le_andSize (M₀ : ℕ) (F : OpenFormula U) :
    F.sumBigUnmarked M₀ ≤ F.andSize :=
  OpenFormula.sumBigUnmarked_le_andSize M₀ F

lemma sumBigUnmarked_le_hlPhi {M₀ : ℕ} {θ_open η_buf : ℚ} (hη_le : η_buf ≤ 1)
    {T : HLTracked U} (hinv : HLTrackInv M₀ θ_open T) (htop : T.NoTopOrigBalOrUnbal) :
    (T.toOpen.sumBigUnmarked M₀ : ℚ) ≤ T.hlPhi η_buf := by
  induction T with
  | aff _ _ => simp [toOpen, OpenFormula.sumBigUnmarked, hlPhi]
  | xor _ _ ihA ihB =>
    simp only [toOpen, OpenFormula.sumBigUnmarked, hlPhi, Nat.cast_add]
    exact add_le_add (ihA hinv.1 htop.1) (ihB hinv.2 htop.2)
  | capped cap body _ =>
    have h1 : (body.toOpen.sumBigUnmarked M₀ : ℚ) ≤ (body.andSize : ℚ) := by
      rw [andSize_eq_toOpen]; exact_mod_cast sumBigUnmarked_le_andSize M₀ body.toOpen
    exact le_trans h1 hinv.2.1
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      simp only [toOpen, OpenFormula.sumBigUnmarked, hlPhi, Nat.cast_add]
      exact add_le_add (ihA hinv.1 htop.1) (ihB hinv.2 htop.2)
    | plain =>
      have hlt : ¬ M₀ ≤ A.toOpen.andSize + B.toOpen.andSize + 1 := by
        rw [← andSize_eq_toOpen A, ← andSize_eq_toOpen B]; have := hinv.1; omega
      simp [toOpen, OpenFormula.sumBigUnmarked, hlt, hlPhi]
    | origSmall s₀ =>
      have hlt : ¬ M₀ ≤ A.toOpen.andSize + B.toOpen.andSize + 1 := by
        rw [← andSize_eq_toOpen A, ← andSize_eq_toOpen B]; have := hinv.1; have := hinv.2.1; omega
      simp only [toOpen, OpenFormula.sumBigUnmarked, hlt, ↓reduceIte, Nat.cast_zero, hlPhi]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
    | origBal => exact False.elim htop
    | origUnbal _ _ _ _ => exact False.elim htop

/-- **Static-OrigBal Heavy-Light Phase `t.2` Shrinkage Loop (`hl_phase_t2_loop`):**
Single strong induction on `T.andSize + T.origBalCount`, zero step/depth counters! -/
private lemma hl_phase_t2_loop {M₀ : ℕ} {θ θ_open η_buf : ℚ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hη_le : η_buf ≤ 1) (hθo_eq : θ_open = (1 - η_buf) * θ) :
    ∀ (meas : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (T : HLTracked U), T.andSize + T.origBalCount ≤ meas → HLTrackInv M₀ θ_open T →
      ∃ (c : ℕ) (a : U) (W : Submodule F2 U) (F' : OpenFormula W),
        Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
        (∀ w : W, F'.eval w = T.eval (a + w.val)) ∧
        F'.NoOpenedInsideNone ∧
        F'.andSize ≤ T.andSize ∧
        spineDeg 1 F' ≤ T.hlPotDeg ∧
        (F'.sumBigUnmarked M₀ : ℚ) ≤ T.hlPhi η_buf ∧
        (c : ℝ) ≤ (θ : ℝ) * ((T.andSize - F'.andSize : ℕ) : ℝ) := by
  intro meas
  induction meas using Nat.strong_induction_on with
  | h meas ih =>
    intro U _ _ _ T hmeas hinv
    let T₁ := T.simplifyConst M₀ θ η_buf
    have hnoT : T.toOpen.NoOpenedInsideNone := hinv.noOpenedInsideNone
    have hT₁_inv : HLTrackInv M₀ θ_open T₁ := simplifyConst_trackInv hθ_pos hθ_le hη_le hθo_eq hinv
    have hT₁_ev : ∀ x : U, T₁.eval x = T.eval x := simplifyConst_eval M₀ θ η_buf hnoT
    have hT₁_sz : T₁.andSize ≤ T.andSize := simplifyConst_andSize_le M₀ θ η_buf hnoT
    have hT₁_bal : T₁.origBalCount ≤ T.origBalCount := simplifyConst_origBalCount_le M₀ θ η_buf hinv
    have hT₁_pot : T₁.hlPotDeg ≤ T.hlPotDeg := simplifyConst_hlPotDeg_le M₀ θ η_buf hinv
    have hT₁_phi : T₁.hlPhi η_buf ≤ T.hlPhi η_buf := simplifyConst_hlPhi_le hη_le hinv
    have hT₁_nd : T₁.toOpen.AllNonDeg := simplifyConst_allNonDeg M₀ θ η_buf hnoT
    have hT₁_unb : T₁.AllUnbalThetaUnbal θ := simplifyConst_allUnbalThetaUnbal M₀ θ η_buf T
    by_cases htop : T₁.NoTopOrigBalOrUnbal
    · refine ⟨0, 0, ⊤, T₁.toOpen.restrictSub 0 ⊤, by simp, fun w => by
          rw [OpenFormula.restrictSub_eval, zero_add]; exact hT₁_ev w.val,
        OpenFormula.restrictSub_noOpenedInsideNone 0 ⊤ hT₁_inv.noOpenedInsideNone,
        by rw [OpenFormula.restrictSub_andSize, ← andSize_eq_toOpen]; exact hT₁_sz,
        by rw [spineDeg_restrictSub]; exact le_trans (spineDeg_toOpen_le_hlPotDeg T₁) hT₁_pot,
        by rw [OpenFormula.restrictSub_sumBigUnmarked]; exact le_trans (sumBigUnmarked_le_hlPhi hη_le hT₁_inv htop) hT₁_phi,
        by simp; positivity⟩
    · rcases exists_top_origBal_or_origUnbal htop with
        ⟨C, s₀, sM, sL, lgR, A, B, hplug⟩ | ⟨C, A, B, hplug⟩
      · -- Case 1: top-level `.origUnbal`! Force its smaller child to `0` at cost `≤ θ * sG`!
        set G := HLTracked.mul (.origUnbal s₀ sM sL lgR) A B
        have hG_nd : G.toOpen.AllNonDeg := HLCtx.plug_allNonDeg_hole C (hplug ▸ hT₁_nd)
        have hG_unb_all : G.AllUnbalThetaUnbal θ := HLCtx.plug_allUnbal_hole C (hplug ▸ hT₁_unb)
        have hG_unb : ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤
            θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) := by
          dsimp only [G, AllUnbalThetaUnbal] at hG_unb_all; exact hG_unb_all.1
        let sm := if A.andSize ≤ B.andSize then A else B
        have hsm_sz : sm.andSize = min A.andSize B.andSize := by
          dsimp only [sm]; split_ifs with hle
          · exact (min_eq_left hle).symm
          · exact (min_eq_right (le_of_not_ge hle)).symm
        have hsm_nc : NonConst sm.eval := by
          dsimp only [sm]; split_ifs
          · exact hG_nd.2.2.1
          · exact hG_nd.2.2.2.1
        rcases hsm_nc.1 with ⟨p₀, hp₀⟩
        have hp₀_sh : sm.toOpen.toShared.eval p₀ = 0 := hp₀
        rcases shared_formula_hasConstRestriction sm.toOpen.toShared ⟨p₀, hp₀_sh⟩ with
          ⟨a₁, W₁, hdim₁, hsmz⟩
        set Δc : ℕ := sm.andSize + 1
        have hdim₁' : Module.finrank F2 U ≤ Module.finrank F2 W₁ + Δc := by
          have hsz_eq : sm.toOpen.toShared.andSize = sm.andSize := by
            change sm.toOpen.andSize = sm.andSize; exact (andSize_eq_toOpen sm).symm
          rwa [hsz_eq] at hdim₁
        have hG0 : ∀ w : W₁, G.eval (a₁ + w.val) = 0 := fun w => by
          have hz : sm.eval (a₁ + w.val) = 0 := hsmz w
          change A.eval (a₁ + w.val) * B.eval (a₁ + w.val) = 0
          dsimp only [sm] at hz; split_ifs at hz
          · rw [hz, zero_mul]
          · rw [hz, mul_zero]
        let T₂ : HLTracked W₁ := (C.restrictSub a₁ W₁).plug (.aff 0 0)
        have hT₂_sz : T₂.andSize + G.andSize = T₁.andSize := by
          have h1 := HLCtx.plug_andSize_sub (C.restrictSub a₁ W₁) (.aff 0 0) (G.restrictSub a₁ W₁)
          rw [HLCtx.plug_restrictSub, hplug, restrictSub_andSize, restrictSub_andSize] at h1
          simpa [T₂, andSize] using h1
        have hT₂_bal : T₂.origBalCount ≤ T₁.origBalCount := by
          have h1 := HLCtx.plug_origBalCount_sub (C.restrictSub a₁ W₁) (.aff 0 0) (G.restrictSub a₁ W₁)
          rw [HLCtx.plug_restrictSub, hplug, restrictSub_origBalCount, restrictSub_origBalCount] at h1
          have h0 : (HLTracked.aff (U := W₁) 0 0).origBalCount = 0 := rfl
          change T₂.origBalCount + G.origBalCount = T₁.origBalCount + (HLTracked.aff (U := W₁) 0 0).origBalCount at h1
          rw [h0] at h1; omega
        have hT₂_inv : HLTrackInv M₀ θ_open T₂ :=
          HLCtx.plug_trackInv_replace (C.restrictSub a₁ W₁)
            (by rw [HLCtx.plug_restrictSub, hplug]; exact restrictSub_trackInv a₁ W₁ hT₁_inv) trivial
        have hT₂_pot : T₂.hlPotDeg ≤ T₁.hlPotDeg := by
          have h1 := HLCtx.plug_hlPotDeg_mono (C.restrictSub a₁ W₁) (H₁ := .aff 0 0) (H₂ := G.restrictSub a₁ W₁)
            (by rw [restrictSub_hlPotDeg]; exact G.hlPotDeg_pos)
          rw [HLCtx.plug_restrictSub, hplug, restrictSub_hlPotDeg] at h1; exact h1
        have hT₂_phi : T₂.hlPhi η_buf ≤ T₁.hlPhi η_buf := by
          have hGinv : HLTrackInv M₀ θ_open G := HLCtx.plug_trackInv_hole C (hplug ▸ hT₁_inv)
          have h1 := HLCtx.plug_hlPhi_mono η_buf (C.restrictSub a₁ W₁) (H₁ := .aff 0 0) (H₂ := G.restrictSub a₁ W₁)
            (by rw [restrictSub_hlPhi]; exact hGinv.phi_nonneg hη_le)
          rw [HLCtx.plug_restrictSub, hplug, restrictSub_hlPhi] at h1; exact h1
        have hT₂_ev : ∀ w : W₁, T₂.eval w = T₁.eval (a₁ + w.val) := fun w => by
          rw [← restrictSub_eval a₁ W₁ T₁ w, ← hplug, ← HLCtx.plug_restrictSub]
          exact HLCtx.plug_eval_congr (C.restrictSub a₁ W₁) w (by
            have h0 : (HLTracked.aff (U := W₁) 0 0).eval w = 0 := by
              simp [eval, toOpen, OpenFormula.eval_aff]
            rw [h0, restrictSub_eval, hG0 w])
        have hG_pos : 1 ≤ G.andSize := by dsimp only [G, andSize]; omega
        obtain ⟨c₂, a₂, W₂, F₂, hdim₂, hev₂, hno₂, hsz₂, hsp₂, hphi₂, hc₂⟩ :=
          ih (T₂.andSize + T₂.origBalCount) (by omega) T₂ le_rfl hT₂_inv
        let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
        let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
          (W₁.injective_subtype.comp W₂.injective_subtype)
        refine ⟨Δc + c₂, a₁ + a₂.val, W₃, F₂.mapLin e.symm.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
          omega
        · intro w
          rw [hl_mapLin_eval, LinearEquiv.coe_toLinearMap, hev₂ (e.symm w), hT₂_ev (a₂ + (e.symm w).val), hT₁_ev]
          have heq : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
            have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            change a₁ + (a₂.val + ((e.symm w).val).val) = a₁ + a₂.val + w.val
            rw [hw, add_assoc]
          rw [heq]
        · exact hl_mapLin_noOpenedInsideNone _ hno₂
        · rw [hl_mapLin_andSize]; omega
        · rw [spineDeg_mapLin]; exact le_trans hsp₂ (le_trans hT₂_pot hT₁_pot)
        · rw [sumBigUnmarked_mapLin]; exact le_trans hphi₂ (le_trans hT₂_phi hT₁_phi)
        · rw [hl_mapLin_andSize]
          have hΔc_θ : (Δc : ℝ) ≤ (θ : ℝ) * (G.andSize : ℝ) := by
            have : (Δc : ℚ) ≤ θ * (G.andSize : ℚ) := by
              change ((sm.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ)
              rw [hsm_sz]; exact hG_unb
            exact_mod_cast this
          have hsub : (G.andSize : ℝ) + ((T₂.andSize - F₂.andSize : ℕ) : ℝ) ≤
              ((T.andSize - F₂.andSize : ℕ) : ℝ) := by
            exact_mod_cast (show G.andSize + (T₂.andSize - F₂.andSize) ≤ T.andSize - F₂.andSize by omega)
          have hθ_nnR : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast (le_of_lt hθ_pos)
          rw [Nat.cast_add Δc c₂]
          nlinarith only [hΔc_θ, hc₂, hsub, hθ_nnR]
      · -- Case 2: top-level `.origBal`! Flip `.origBal → .opened` at ZERO codimension cost!
        let T₂ : HLTracked U := C.plug (.mul .opened A B)
        have hGinv : HLTrackInv M₀ θ_open (.mul .origBal A B) :=
          HLCtx.plug_trackInv_hole C (hplug ▸ hT₁_inv)
        have hT₂_inv : HLTrackInv M₀ θ_open T₂ :=
          HLCtx.plug_trackInv_replace C (hplug ▸ hT₁_inv) ⟨hGinv.2.2.1, hGinv.2.2.2⟩
        have hT₂_sz : T₂.andSize = T₁.andSize := by
          have h1 := HLCtx.plug_andSize_sub C (.mul .opened A B) (.mul .origBal A B)
          rw [hplug] at h1; simp only [T₂, andSize] at h1 ⊢; omega
        have hT₂_bal : T₂.origBalCount + 1 = T₁.origBalCount := by
          have h1 := HLCtx.plug_origBalCount_sub C (.mul .opened A B) (.mul .origBal A B)
          rw [hplug] at h1; simp only [T₂, origBalCount] at h1 ⊢; omega
        have hT₂_pot : T₂.hlPotDeg ≤ T₁.hlPotDeg := by
          have h1 := HLCtx.plug_hlPotDeg_mono C (H₁ := .mul .opened A B) (H₂ := .mul .origBal A B) le_rfl
          rw [hplug] at h1; exact h1
        have hT₂_phi : T₂.hlPhi η_buf ≤ T₁.hlPhi η_buf := by
          have h1 := HLCtx.plug_hlPhi_mono η_buf C (H₁ := .mul .opened A B) (H₂ := .mul .origBal A B)
            (by simp only [hlPhi]; linarith)
          rw [hplug] at h1; exact h1
        have hT₂_ev : ∀ x : U, T₂.eval x = T₁.eval x := fun x => by
          rw [← hplug]; exact HLCtx.plug_eval_congr C x rfl
        obtain ⟨c₂, a₂, W₂, F₂, hdim₂, hev₂, hno₂, hsz₂, hsp₂, hphi₂, hc₂⟩ :=
          ih (T₂.andSize + T₂.origBalCount) (by omega) T₂ le_rfl hT₂_inv
        refine ⟨c₂, a₂, W₂, F₂, hdim₂, fun w => by rw [hev₂ w, hT₂_ev, hT₁_ev],
          hno₂, by omega, le_trans hsp₂ (le_trans hT₂_pot hT₁_pot),
          le_trans hphi₂ (le_trans hT₂_phi hT₁_phi), ?_⟩
        have hsub : ((T₂.andSize - F₂.andSize : ℕ) : ℝ) ≤ ((T.andSize - F₂.andSize : ℕ) : ℝ) := by
          exact_mod_cast (show T₂.andSize - F₂.andSize ≤ T.andSize - F₂.andSize by omega)
        have hθ_nnR : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast (le_of_lt hθ_pos)
        nlinarith only [hc₂, hsub, hθ_nnR]

end HLTracked

/-- **Heavy-Light Single-Round Shrinkage (`hl_single_round_shrinkage`):**
One full round (Phase `t.1` quiescence + Static-OrigBal Phase `t.2`):
- Shrinks `sumBigUnmarked M₀` by factor `1 - ε * η_buf`,
- Multiplies `spineDeg 1` by AT MOST `hlMultS sch S q`,
- Pays amortized codimension `≤ θ * (F.andSize - F'.andSize)` (ZERO additive constant!). -/
private lemma hl_single_round_shrinkage {M₀ S q : ℕ} {θ θ_open ε η_buf : ℚ} {sch : HLSchedule}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hη_nn : 0 ≤ η_buf) (hη_le : η_buf ≤ 1)
    (hθo_eq : θ_open = (1 - η_buf) * θ) (hθo_pos : 0 < θ_open) (hθo_lt : θ_open < 1 / 2)
    (hM₀ : 4 ≤ θ_open * (M₀ : ℚ))
    (hrate : hlRateS M₀ θ_open sch S q + ε + 1 / (M₀ : ℚ) ≤ θ)
    (h1m_nn : 0 ≤ 1 - ε * η_buf)
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : OpenFormula U) (hno : F.NoOpenedInsideNone) :
    ∃ (c : ℕ) (a : U) (W : Submodule F2 U) (F' : OpenFormula W),
      Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
      (∀ w : W, F'.eval w = F.eval (a + w.val)) ∧
      F'.NoOpenedInsideNone ∧
      F'.andSize ≤ F.andSize ∧
      spineDeg 1 F' ≤ hlMultS sch S q * spineDeg 1 F ∧
      (F'.sumBigUnmarked M₀ : ℚ) ≤ (1 - ε * η_buf) * (F.sumBigUnmarked M₀ : ℚ) ∧
      (c : ℝ) ≤ (θ : ℝ) * ((F.andSize - F'.andSize : ℕ) : ℝ) := by
  obtain ⟨c₁, a₁, W₁, F₁, hdim₁, hev₁, hno₁, hq₁, hsz₁, hsum₁, hsp₁, hc₁⟩ :=
    hl_phase_t1_quiescence hθo_pos hθo_lt hM₀ (le_of_lt hθ_pos) hrate F.andSize F le_rfl hno
  let T₁ := HLTracked.hlTagStart M₀ θ_open sch S q F₁
  obtain ⟨hT_to, hT_inv, hT_pot, hT_phi⟩ := HLTracked.hlTagStart_props hη_nn hno₁ hq₁
  have hT_sz : T₁.andSize = F₁.andSize := by rw [HLTracked.andSize_eq_toOpen, hT_to]
  obtain ⟨c₂, a₂, W₂, F₂, hdim₂, hev₂, hno₂, hsz₂, hsp₂, hphi₂, hc₂⟩ :=
    HLTracked.hl_phase_t2_loop hθ_pos hθ_le hη_le hθo_eq (T₁.andSize + T₁.origBalCount) T₁ le_rfl hT_inv
  let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
  let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
    (W₁.injective_subtype.comp W₂.injective_subtype)
  refine ⟨c₁ + c₂, a₁ + a₂.val, W₃, F₂.mapLin e.symm.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
    omega
  · intro w
    rw [hl_mapLin_eval, LinearEquiv.coe_toLinearMap, hev₂ (e.symm w)]
    change T₁.toOpen.eval (a₂ + (e.symm w).val) = F.eval (a₁ + a₂.val + w.val)
    rw [hT_to, hev₁ (a₂ + (e.symm w).val)]
    have heq : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
      have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
      change a₁ + (a₂.val + ((e.symm w).val).val) = a₁ + a₂.val + w.val
      rw [hw, add_assoc]
    rw [heq]
  · exact hl_mapLin_noOpenedInsideNone _ hno₂
  · rw [hl_mapLin_andSize]; omega
  · rw [spineDeg_mapLin]
    exact le_trans hsp₂ (le_trans hT_pot (Nat.mul_le_mul_left _ hsp₁))
  · rw [sumBigUnmarked_mapLin]
    have hsumQ : (F₁.sumBigUnmarked M₀ : ℚ) ≤ (F.sumBigUnmarked M₀ : ℚ) := by exact_mod_cast hsum₁
    exact le_trans hphi₂ (le_trans hT_phi (mul_le_mul_of_nonneg_left hsumQ h1m_nn))
  · rw [hl_mapLin_andSize]
    rw [hT_sz] at hc₂ hsz₂
    have hsub : ((F.andSize - F₁.andSize : ℕ) : ℝ) + ((F₁.andSize - F₂.andSize : ℕ) : ℝ) =
        ((F.andSize - F₂.andSize : ℕ) : ℝ) := by
      exact_mod_cast (show (F.andSize - F₁.andSize) + (F₁.andSize - F₂.andSize) = F.andSize - F₂.andSize by omega)
    rw [Nat.cast_add c₁ c₂, ← hsub, mul_add]
    linarith only [hc₁, hc₂]

/-- Iterating `D` Heavy-Light shrinkage rounds cleanly! -/
private lemma hl_iterated_rounds_shrinkage {M₀ S q : ℕ} {θ θ_open ε η_buf : ℚ} {sch : HLSchedule}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hη_nn : 0 ≤ η_buf) (hη_le : η_buf ≤ 1)
    (hθo_eq : θ_open = (1 - η_buf) * θ) (hθo_pos : 0 < θ_open) (hθo_lt : θ_open < 1 / 2)
    (hM₀ : 4 ≤ θ_open * (M₀ : ℚ))
    (hrate : hlRateS M₀ θ_open sch S q + ε + 1 / (M₀ : ℚ) ≤ θ)
    (h1m_nn : 0 ≤ 1 - ε * η_buf) (D : ℕ) :
    ∀ {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : OpenFormula U), F.NoOpenedInsideNone →
      ∃ (c : ℕ) (a : U) (W : Submodule F2 U) (F' : OpenFormula W),
        Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
        (∀ w : W, F'.eval w = F.eval (a + w.val)) ∧
        F'.NoOpenedInsideNone ∧
        F'.andSize ≤ F.andSize ∧
        spineDeg 1 F' ≤ (hlMultS sch S q) ^ D * spineDeg 1 F ∧
        (F'.sumBigUnmarked M₀ : ℚ) ≤ (1 - ε * η_buf) ^ D * (F.sumBigUnmarked M₀ : ℚ) ∧
        (c : ℝ) ≤ (θ : ℝ) * ((F.andSize - F'.andSize : ℕ) : ℝ) := by
  induction D with
  | zero =>
    intro U _ _ _ F hno
    refine ⟨0, 0, ⊤, F.restrictSub 0 ⊤, by simp, fun w => by simp [OpenFormula.restrictSub_eval],
      OpenFormula.restrictSub_noOpenedInsideNone 0 ⊤ hno, by simp, by simp [spineDeg_restrictSub],
      by rw [OpenFormula.restrictSub_sumBigUnmarked]; simp, by simp⟩
  | succ D ih =>
    intro U _ _ _ F hno
    obtain ⟨c₁, a₁, W₁, F₁, hdim₁, hev₁, hno₁, hsz₁, hsp₁, hsum₁, hc₁⟩ :=
      hl_single_round_shrinkage hθ_pos hθ_le hη_nn hη_le hθo_eq hθo_pos hθo_lt hM₀ hrate h1m_nn F hno
    obtain ⟨c₂, a₂, W₂, F₂, hdim₂, hev₂, hno₂, hsz₂, hsp₂, hsum₂, hc₂⟩ := ih F₁ hno₁
    let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
    let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
      (W₁.injective_subtype.comp W₂.injective_subtype)
    refine ⟨c₁ + c₂, a₁ + a₂.val, W₃, F₂.mapLin e.symm.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
      omega
    · intro w
      rw [hl_mapLin_eval, LinearEquiv.coe_toLinearMap, hev₂ (e.symm w), hev₁ (a₂ + (e.symm w).val)]
      have heq : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
        have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
        change a₁ + (a₂.val + ((e.symm w).val).val) = a₁ + a₂.val + w.val
        rw [hw, add_assoc]
      rw [heq]
    · exact hl_mapLin_noOpenedInsideNone _ hno₂
    · rw [hl_mapLin_andSize]; omega
    · rw [spineDeg_mapLin]
      calc spineDeg 1 F₂ ≤ (hlMultS sch S q) ^ D * spineDeg 1 F₁ := hsp₂
        _ ≤ (hlMultS sch S q) ^ D * (hlMultS sch S q * spineDeg 1 F) := Nat.mul_le_mul_left _ hsp₁
        _ = (hlMultS sch S q) ^ (D + 1) * spineDeg 1 F := by rw [pow_succ]; ring
    · rw [sumBigUnmarked_mapLin]
      have hpow_nn : 0 ≤ (1 - ε * η_buf) ^ D := pow_nonneg h1m_nn D
      calc (F₂.sumBigUnmarked M₀ : ℚ)
          ≤ (1 - ε * η_buf) ^ D * (F₁.sumBigUnmarked M₀ : ℚ) := hsum₂
        _ ≤ (1 - ε * η_buf) ^ D * ((1 - ε * η_buf) * (F.sumBigUnmarked M₀ : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum₁ hpow_nn
        _ = (1 - ε * η_buf) ^ (D + 1) * (F.sumBigUnmarked M₀ : ℚ) := by rw [pow_succ]; ring
    · rw [hl_mapLin_andSize]
      have hsub : ((F.andSize - F₁.andSize : ℕ) : ℝ) + ((F₁.andSize - F₂.andSize : ℕ) : ℝ) =
          ((F.andSize - F₂.andSize : ℕ) : ℝ) := by
        exact_mod_cast (show (F.andSize - F₁.andSize) + (F₁.andSize - F₂.andSize) = F.andSize - F₂.andSize by omega)
      rw [Nat.cast_add c₁ c₂, ← hsub, mul_add]
      linarith only [hc₁, hc₂]

end Part1C2_StaticOrigBalPhaseT2

/-! ### Part 1C-3: Dyadic Multi-Scale Bootstrap, Heavy-Light Theorem B & Concrete Milestones -/

section Part1C3_DyadicBootstrapAndTheoremB

universe u

/-- Pullback of `IsSumOfAffineProducts d` along any affine map `v ↦ a + φ v`. -/
private lemma isSumOfAffineProducts_comp_affine {U V : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup V] [Module F2 V] {d : ℕ} {g : U → F2}
    (hg : IsSumOfAffineProducts d g) (a : U) (φ : V →ₗ[F2] U) :
    IsSumOfAffineProducts d (fun v => g (a + φ v)) := by
  rcases hg with ⟨N, k, L, c, hk, hrepr⟩
  refine ⟨N, k, fun i j => (L i j).comp φ, fun i j => L i j a + c i j, hk, fun v => ?_⟩
  dsimp only; rw [hrepr (a + φ v)]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [LinearMap.comp_apply, map_add]; ring

private lemma isSumOfAffineProducts_congr {U : Type*} [AddCommGroup U] [Module F2 U]
    {d : ℕ} {g₁ g₂ : U → F2} (h : IsSumOfAffineProducts d g₁) (heq : ∀ x, g₁ x = g₂ x) :
    IsSumOfAffineProducts d g₂ := by
  rwa [show g₂ = g₁ from funext fun x => (heq x).symm]

private lemma ofShared_toShared {U : Type u} [AddCommGroup U] [Module F2 U]
    (F : SharedMultFormula U) : (OpenFormula.ofShared F).toShared = F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ i1 i2 => simp [OpenFormula.ofShared, OpenFormula.toShared, i1, i2]
  | mul _ _ i1 i2 => simp [OpenFormula.ofShared, OpenFormula.toShared, i1, i2]

private lemma ofShared_noOpened {U : Type u} [AddCommGroup U] [Module F2 U]
    (F : SharedMultFormula U) : (OpenFormula.ofShared F).NoOpened := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ i1 i2 => exact ⟨i1, i2⟩
  | mul _ _ i1 i2 => exact ⟨i1, i2⟩

private lemma ofShared_andSize {U : Type u} [AddCommGroup U] [Module F2 U]
    (F : SharedMultFormula U) : (OpenFormula.ofShared F).andSize = F.andSize := by
  change (OpenFormula.ofShared F).toShared.andSize = F.andSize; rw [ofShared_toShared]

private lemma ofShared_eval {U : Type u} [AddCommGroup U] [Module F2 U]
    (F : SharedMultFormula U) (x : U) : (OpenFormula.ofShared F).eval x = F.eval x := by
  change (OpenFormula.ofShared F).toShared.eval x = F.eval x; rw [ofShared_toShared]

private def openNodeSize {U : Type u} [AddCommGroup U] [Module F2 U] : OpenFormula U → ℕ
  | .aff _ _ => 1
  | .xor A B => openNodeSize A + openNodeSize B + 1
  | .mul _ A B => openNodeSize A + openNodeSize B + 1

private lemma openNodeSize_restrictSub {U : Type u} [AddCommGroup U] [Module F2 U]
    (a : U) (W : Submodule F2 U) (F : OpenFormula U) :
    openNodeSize (F.restrictSub a W) = openNodeSize F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [OpenFormula.restrictSub, openNodeSize, ihA, ihB]
  | mul _ _ _ ihA ihB => simp [OpenFormula.restrictSub, openNodeSize, ihA, ihB]

/-- Base-case `α₀ = 2 / 3` at degree `< 3` (ZERO additive constant, all finite `s ≥ 0`!). -/
private lemma dyadic_base_two_thirds :
    ∀ (sz : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : SharedMultFormula U), F.andSize ≤ sz →
      ∃ c : ℕ, HasDegLtRestriction F.eval 3 c ∧ 3 * c ≤ 2 * F.andSize := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | h sz ih =>
    intro U _ _ _ F hsz
    by_cases hbig : ∃ (C : OpenCtx U) (A B : OpenFormula U),
        C.OnlyOpenedAbove ∧ C.plug (.mul .none A B) = OpenFormula.ofShared F ∧
        2 ≤ A.andSize + B.andSize + 1
    · rcases hbig with ⟨C, A, B, _hC, hplug, hsG_ge2⟩
      set sG := A.andSize + B.andSize + 1
      let sm := if A.andSize ≤ B.andSize then A else B
      let lg := if A.andSize ≤ B.andSize then B else A
      have hsm_le : 2 * sm.andSize + 1 ≤ sG := by dsimp only [sm, sG]; split_ifs <;> omega
      have hG_eval : ∀ x : U, (OpenFormula.mul .none A B).eval x = sm.eval x * lg.eval x := fun x => by
        simp only [OpenFormula.eval_mul]; dsimp only [sm, lg]; split_ifs <;> ring
      by_cases hsm1 : ∀ x : U, sm.eval x = 1
      · let F₁ : OpenFormula U := C.plug lg
        have hF₁_sz : F₁.andSize < F.andSize := by
          have h1 := OpenCtx.plug_andSize_sub C lg (.mul .none A B)
          rw [hplug, OpenFormula.andSize_mul, ofShared_andSize] at h1
          have hlg_lt : lg.andSize < sG := by dsimp only [lg, sG]; split_ifs <;> omega
          dsimp only [F₁, sG] at h1 hlg_lt ⊢; omega
        have hF₁_ev : ∀ x : U, F₁.toShared.eval x = F.eval x := fun x => by
          change F₁.eval x = F.eval x
          rw [← ofShared_eval F x, ← hplug]
          exact OpenCtx.plug_eval_congr C (by rw [hG_eval x, hsm1 x, one_mul])
        have hF₁_sz_lt : F₁.toShared.andSize < sz := by change F₁.andSize < sz; omega
        obtain ⟨c₂, hdeg₂, hc₂⟩ := ih F₁.toShared.andSize hF₁_sz_lt F₁.toShared le_rfl
        refine ⟨c₂, ?_, by change F₁.andSize < F.andSize at hF₁_sz; change 3 * c₂ ≤ 2 * F₁.andSize at hc₂; omega⟩
        rcases hdeg₂ with ⟨a, W, hdim, hpoly⟩
        exact ⟨a, W, hdim, isSumOfAffineProducts_congr hpoly fun w => hF₁_ev (a + w.val)⟩
      · push Not at hsm1; rcases hsm1 with ⟨p₀, hp₀⟩
        have hsm0 : sm.toShared.eval p₀ = 0 := (f2_eq_zero_or_one _).resolve_right hp₀
        rcases shared_formula_hasConstRestriction sm.toShared ⟨p₀, hsm0⟩ with ⟨a₁, W₁, hdim₁, hsmz⟩
        set Δc := sm.andSize + 1
        have hdim₁' : Module.finrank F2 U ≤ Module.finrank F2 W₁ + Δc := hdim₁
        let F₁ : SharedMultFormula W₁ := (C.plug (.aff 0 0)).toShared.restrictSub a₁ W₁
        have hF₁_sz : F₁.andSize + sG = F.andSize := by
          have h1 := OpenCtx.plug_andSize_sub C (.aff 0 0) (.mul .none A B)
          rw [hplug, OpenFormula.andSize_aff, OpenFormula.andSize_mul, ofShared_andSize] at h1
          dsimp only [F₁]; rw [SharedMultFormula.restrictSub_andSize]
          change (C.plug (.aff 0 0)).andSize + sG = F.andSize; omega
        have hF₁_ev : ∀ w : W₁, F₁.eval w = F.eval (a₁ + w.val) := fun w => by
          dsimp only [F₁]; rw [SharedMultFormula.restrictSub_eval]
          change (C.plug (.aff 0 0)).eval (a₁ + w.val) = F.eval (a₁ + w.val)
          rw [← ofShared_eval F (a₁ + w.val), ← hplug]
          exact OpenCtx.plug_eval_congr C (by
            have hsm0w : sm.eval (a₁ + w.val) = 0 := hsmz w
            rw [OpenFormula.eval_aff, LinearMap.zero_apply, zero_add, hG_eval, hsm0w, zero_mul])
        obtain ⟨c₂, hdeg₂, hc₂⟩ := ih F₁.andSize (by omega) F₁ le_rfl
        refine ⟨Δc + c₂, hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁' ?_, ?_⟩
        · rcases hdeg₂ with ⟨a₂, W₂, hdim₂, hpoly₂⟩
          exact ⟨a₂, W₂, hdim₂, isSumOfAffineProducts_congr hpoly₂ fun w => hF₁_ev (a₂ + w.val)⟩
        · have h3Δ : 3 * Δc ≤ 2 * sG := by omega
          omega
    · have hdeg2 : ∀ G : SharedMultFormula U,
          (¬ ∃ (C : OpenCtx U) (A B : OpenFormula U),
            C.OnlyOpenedAbove ∧ C.plug (.mul .none A B) = OpenFormula.ofShared G ∧
            2 ≤ A.andSize + B.andSize + 1) →
          IsSumOfAffineProducts 2 G.eval := by
        intro G; induction G with
        | aff L c => intro _; exact IsSumOfAffineProducts.of_affine (by omega) L c
        | xor G₁ G₂ ih₁ ih₂ =>
          intro hnot
          refine (ih₁ ?_).add (ih₂ ?_)
          · rintro ⟨C, A, B, hC, hp, h2⟩
            exact hnot ⟨.xorL C (OpenFormula.ofShared G₂), A, B, hC,
              by simp [OpenCtx.plug, OpenFormula.ofShared, hp], h2⟩
          · rintro ⟨C, A, B, hC, hp, h2⟩
            exact hnot ⟨.xorR (OpenFormula.ofShared G₁) C, A, B, hC,
              by simp [OpenCtx.plug, OpenFormula.ofShared, hp], h2⟩
        | mul G₁ G₂ _ _ =>
          intro hnot
          have hlt2 : G₁.andSize + G₂.andSize + 1 < 2 := by
            by_contra hge
            exact hnot ⟨.hole, OpenFormula.ofShared G₁, OpenFormula.ofShared G₂, trivial, rfl,
              by rw [ofShared_andSize G₁, ofShared_andSize G₂]; omega⟩
          exact (SharedMultFormula.mul G₁ G₂).eval_isSumOfAffineProducts.mono (by
            change G₁.andSize + G₂.andSize + 1 + 1 ≤ 2; omega)
      refine ⟨0, ⟨0, ⊤, by simp, ?_⟩, by omega⟩
      simpa using isSumOfAffineProducts_comp_affine (hdeg2 F hbig) 0 (Submodule.subtype (⊤ : Submodule F2 U))

/-- **Multi-Scale Cleanup Lemma (`hl_cleanup_big_maxNone`):**
Given a degree-`< R_prev` codimension oracle at rate `β` (`2 ≤ R_prev`) and ANY `F : OpenFormula U`
with `F.NoOpenedInsideNone`, restricts `F` at total codimension `≤ β * F.sumBigUnmarked M₀` to an
affine subspace where `F` has `𝔽₂`-degree `≤ spineDeg (max M₀ (R_prev - 1)) F`! -/
private lemma hl_cleanup_big_maxNone {M₀ R_prev : ℕ} {β : ℚ}
    (hM₀_pos : 1 ≤ M₀) (_hR_ge2 : 2 ≤ R_prev) (_hβ_nn : 0 ≤ β)
    (hIH : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (G : SharedMultFormula W),
      ∃ c : ℕ, HasDegLtRestriction G.eval R_prev c ∧ (c : ℝ) ≤ (β : ℝ) * (G.andSize : ℝ)) :
    ∀ (nd : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : OpenFormula U), openNodeSize F ≤ nd → F.NoOpenedInsideNone →
      ∃ (c : ℕ) (a : U) (W : Submodule F2 U),
        Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
        IsSumOfAffineProducts (spineDeg (max M₀ (R_prev - 1)) F) (fun w : W => F.eval (a + w.val)) ∧
        (c : ℝ) ≤ (β : ℝ) * (F.sumBigUnmarked M₀ : ℝ) := by
  set L_cap := max M₀ (R_prev - 1)
  have hL_pos : 1 ≤ L_cap := le_trans hM₀_pos (le_max_left _ _)
  intro nd
  induction nd using Nat.strong_induction_on with
  | h nd ih =>
    intro U _ _ _ F hnd hno
    cases F with
    | aff L c =>
      refine ⟨0, 0, ⊤, by simp, ?_, by simp [OpenFormula.sumBigUnmarked]⟩
      simpa [OpenFormula.eval_aff, spineDeg] using
        IsSumOfAffineProducts.of_affine (W := (⊤ : Submodule F2 U)) le_rfl
          (L.comp (⊤ : Submodule F2 U).subtype) c
    | xor A B =>
      simp only [openNodeSize] at hnd
      obtain ⟨c₁, a₁, W₁, hdim₁, hdeg₁, hc₁⟩ := ih (openNodeSize A) (by omega) A le_rfl hno.1
      obtain ⟨c₂, a₂, W₂, hdim₂, hdeg₂, hc₂⟩ :=
        ih (openNodeSize B) (by omega) (B.restrictSub a₁ W₁)
          (by rw [openNodeSize_restrictSub]) (OpenFormula.restrictSub_noOpenedInsideNone a₁ W₁ hno.2)
      let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
      let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
        (W₁.injective_subtype.comp W₂.injective_subtype)
      refine ⟨c₁ + c₂, a₁ + a₂.val, W₃, ?_, ?_, ?_⟩
      · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
        omega
      · have hA_deg : IsSumOfAffineProducts (spineDeg L_cap A) (fun w : W₃ => A.eval (a₁ + a₂.val + w.val)) := by
          have hcomp := isSumOfAffineProducts_comp_affine hdeg₁ a₂ (W₂.subtype.comp e.symm.toLinearMap)
          refine isSumOfAffineProducts_congr hcomp fun w => ?_
          have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          change A.eval (a₁ + (a₂.val + ((e.symm w).val).val)) = A.eval (a₁ + a₂.val + w.val)
          rw [hw, add_assoc]
        have hB_deg : IsSumOfAffineProducts (spineDeg L_cap B) (fun w : W₃ => B.eval (a₁ + a₂.val + w.val)) := by
          rw [spineDeg_restrictSub] at hdeg₂
          have hcomp := isSumOfAffineProducts_comp_affine hdeg₂ 0 e.symm.toLinearMap
          refine isSumOfAffineProducts_congr hcomp fun w => ?_
          have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          simp only [zero_add, LinearEquiv.coe_toLinearMap, OpenFormula.restrictSub_eval]
          change B.eval (a₁ + (a₂.val + ((e.symm w).val).val)) = B.eval (a₁ + a₂.val + w.val)
          rw [hw, add_assoc]
        have hsum := (hA_deg.mono (le_max_left _ _)).add (hB_deg.mono (le_max_right _ _))
        exact isSumOfAffineProducts_congr hsum fun w => by simp [OpenFormula.eval_xor]
      · rw [OpenFormula.restrictSub_sumBigUnmarked] at hc₂
        simp only [OpenFormula.sumBigUnmarked, Nat.cast_add, mul_add]
        linarith only [hc₁, hc₂]
    | mul tag A B =>
      cases tag with
      | opened =>
        simp only [openNodeSize] at hnd
        obtain ⟨c₁, a₁, W₁, hdim₁, hdeg₁, hc₁⟩ := ih (openNodeSize A) (by omega) A le_rfl hno.1
        obtain ⟨c₂, a₂, W₂, hdim₂, hdeg₂, hc₂⟩ :=
          ih (openNodeSize B) (by omega) (B.restrictSub a₁ W₁)
            (by rw [openNodeSize_restrictSub]) (OpenFormula.restrictSub_noOpenedInsideNone a₁ W₁ hno.2)
        let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
        let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
          (W₁.injective_subtype.comp W₂.injective_subtype)
        refine ⟨c₁ + c₂, a₁ + a₂.val, W₃, ?_, ?_, ?_⟩
        · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
          omega
        · have hA_deg : IsSumOfAffineProducts (spineDeg L_cap A) (fun w : W₃ => A.eval (a₁ + a₂.val + w.val)) := by
            have hcomp := isSumOfAffineProducts_comp_affine hdeg₁ a₂ (W₂.subtype.comp e.symm.toLinearMap)
            refine isSumOfAffineProducts_congr hcomp fun w => ?_
            have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            change A.eval (a₁ + (a₂.val + ((e.symm w).val).val)) = A.eval (a₁ + a₂.val + w.val)
            rw [hw, add_assoc]
          have hB_deg : IsSumOfAffineProducts (spineDeg L_cap B) (fun w : W₃ => B.eval (a₁ + a₂.val + w.val)) := by
            rw [spineDeg_restrictSub] at hdeg₂
            have hcomp := isSumOfAffineProducts_comp_affine hdeg₂ 0 e.symm.toLinearMap
            refine isSumOfAffineProducts_congr hcomp fun w => ?_
            have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            simp only [zero_add, LinearEquiv.coe_toLinearMap, OpenFormula.restrictSub_eval]
            change B.eval (a₁ + (a₂.val + ((e.symm w).val).val)) = B.eval (a₁ + a₂.val + w.val)
            rw [hw, add_assoc]
          exact isSumOfAffineProducts_congr (hA_deg.mul hB_deg) fun w => by simp [OpenFormula.eval_mul]
        · rw [OpenFormula.restrictSub_sumBigUnmarked] at hc₂
          simp only [OpenFormula.sumBigUnmarked, Nat.cast_add, mul_add]
          linarith only [hc₁, hc₂]
      | none =>
        by_cases hbig : M₀ ≤ A.andSize + B.andSize + 1
        · obtain ⟨c, ⟨a, W, hdim, hpoly⟩, hc⟩ := hIH (.mul A.toShared B.toShared)
          refine ⟨c, a, W, hdim, ?_, ?_⟩
          · exact hpoly.mono (by dsimp only [spineDeg, L_cap]; exact le_max_right _ _)
          · change (c : ℝ) ≤ (β : ℝ) *
              ((if M₀ ≤ A.andSize + B.andSize + 1 then A.andSize + B.andSize + 1 else 0 : ℕ) : ℝ)
            rw [if_pos hbig]; exact hc
        · refine ⟨0, 0, ⊤, by simp, ?_, by simp [OpenFormula.sumBigUnmarked, hbig]⟩
          have hpoly : IsSumOfAffineProducts L_cap (OpenFormula.mul .none A B).eval := by
            refine (SharedMultFormula.mul A.toShared B.toShared).eval_isSumOfAffineProducts.mono ?_
            change A.andSize + B.andSize + 1 + 1 ≤ max M₀ (R_prev - 1)
            have hle : A.andSize + B.andSize + 1 + 1 ≤ M₀ := by omega
            exact le_trans hle (le_max_left _ _)
          exact isSumOfAffineProducts_comp_affine hpoly 0 (⊤ : Submodule F2 U).subtype

/-- Dyadic target rates `α_dyad k := 2 / (3 * 2^k)`: `2/3, 1/3, 1/6, 1/12, ...`. -/
def α_dyad (k : ℕ) : ℚ := 2 / (3 * (2 : ℚ) ^ k)

/-- Explicit computable Heavy-Light dyadic degree ladder `R_dyad : ℕ → ℕ`:
- `R_dyad 0 = 3` (at rate `2/3`),
- `R_dyad (k + 1) = (hlMultS (hlUniformSch q_k) S_k q_k)^(6 * q_k) * max M₀(k) (R_dyad k - 1) + 1`
  where `q_k = 12 * 2^k` and `S_k = hlFirstStage M₀(k) (1 / q_k) (hlUniformSch q_k) (3 * q_k)`. -/
def R_dyad : ℕ → ℕ
  | 0 => 3
  | k + 1 =>
    let q : ℕ := 12 * 2 ^ k
    let θo : ℚ := 1 / (q : ℚ)
    let M₀ : ℕ := 50 * q ^ 4
    let sch := hlUniformSch q
    let S := hlFirstStage M₀ θo sch (3 * q)
    (hlMultS sch S q) ^ (6 * q) * max M₀ (R_dyad k - 1) + 1

lemma R_dyad_ge_three (k : ℕ) : 3 ≤ R_dyad k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    unfold R_dyad; dsimp only
    set q : ℕ := 12 * 2 ^ k
    have hq12 : 12 ≤ q := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      dsimp only [q]; omega
    have hM : 1 ≤ hlMultS (hlUniformSch q) (hlFirstStage (50 * q ^ 4) (1 / (q : ℚ)) (hlUniformSch q) (3 * q)) q :=
      hlMultS_pos _ _ _
    have hpow : 1 ≤ (hlMultS (hlUniformSch q) (hlFirstStage (50 * q ^ 4) (1 / (q : ℚ)) (hlUniformSch q) (3 * q)) q) ^ (6 * q) :=
      Nat.one_le_pow _ _ hM
    have hM₀_ge2 : 2 ≤ max (50 * q ^ 4) (R_dyad k - 1) := by
      have : 2 ≤ 50 * q ^ 4 := by
        have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
        omega
      exact le_trans this (le_max_left _ _)
    have hmul : 2 ≤ (hlMultS (hlUniformSch q) (hlFirstStage (50 * q ^ 4) (1 / (q : ℚ)) (hlUniformSch q) (3 * q)) q) ^ (6 * q) *
        max (50 * q ^ 4) (R_dyad k - 1) := by
      calc 2 = 1 * 2 := by ring
        _ ≤ _ := Nat.mul_le_mul hpow hM₀_ge2
    omega

/-- **Exact `O(k · 4^k)` Exponential Bound on `R_dyad k`:**
`R_dyad k ≤ 2 ^ (16000 * (k + 2) * 4 ^ k)` for EVERY `k : ℕ`! -/
lemma R_dyad_upper_bound (k : ℕ) : R_dyad k ≤ 2 ^ (16000 * (k + 2) * 4 ^ k) := by
  induction k with
  | zero =>
    show 3 ≤ 2 ^ (16000 * (0 + 2) * 4 ^ 0)
    have h1 : 3 ≤ 2 ^ 2 := by norm_num
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  | succ k ih =>
    unfold R_dyad; dsimp only
    set q := 12 * 2 ^ k
    set M₀ := 50 * q ^ 4
    set sch := hlUniformSch q
    set S := hlFirstStage M₀ (1 / (q : ℚ)) sch (3 * q)
    have hq_ge12 : 12 ≤ q := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      dsimp only [q]; omega
    have hlog_q : Nat.log 2 q = k + 3 := by
      rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
      constructor
      · rw [show k + 3 = 3 + k by omega, pow_add]; dsimp only [q]; norm_num
      · rw [show k + 3 + 1 = 4 + k by omega, pow_add]; dsimp only [q]; norm_num
    have hS_bd := hlFirstStage_bounds M₀ (1 / (q : ℚ)) sch (3 * q)
    have hmult_le : hlMultS sch S q ≤ 2 ^ (13 * (k + 3) * q) := by
      have h := hlMultS_uniform_le_pow hq_ge12 hS_bd.1 hS_bd.2
      rwa [hlog_q] at h
    have hpow_le : (hlMultS sch S q) ^ (6 * q) ≤ 2 ^ (11232 * (k + 3) * 4 ^ k) := by
      calc (hlMultS sch S q) ^ (6 * q)
          ≤ (2 ^ (13 * (k + 3) * q)) ^ (6 * q) := Nat.pow_le_pow_left hmult_le (6 * q)
        _ = 2 ^ (13 * (k + 3) * q * (6 * q)) := by rw [← pow_mul]
        _ = 2 ^ (11232 * (k + 3) * 4 ^ k) := by
            congr 1; dsimp only [q]
            have h4 : (2 ^ k) * (2 ^ k) = 4 ^ k := by rw [← mul_pow]; norm_num
            calc 13 * (k + 3) * (12 * 2 ^ k) * (6 * (12 * 2 ^ k))
                = 11232 * (k + 3) * ((2 ^ k) * (2 ^ k)) := by ring
              _ = 11232 * (k + 3) * 4 ^ k := by rw [h4]
    have hM₀_le : M₀ ≤ 2 ^ (16000 * (k + 2) * 4 ^ k) := by
      have h1 : M₀ ≤ 2 ^ (22 + 4 * k) := by
        dsimp only [M₀, q]
        have h4k : (2 ^ k) ^ 4 = 2 ^ (4 * k) := by rw [← pow_mul]; congr 1; ring
        calc 50 * (12 * 2 ^ k) ^ 4 = (50 * 12 ^ 4) * 2 ^ (4 * k) := by rw [mul_pow, h4k]; ring
          _ ≤ 2 ^ 22 * 2 ^ (4 * k) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 ^ (22 + 4 * k) := by rw [pow_add]
      refine le_trans h1 (Nat.pow_le_pow_right (by omega) ?_)
      have h4k_ge1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
      have h16 : 16000 * (k + 2) * 1 ≤ 16000 * (k + 2) * 4 ^ k := Nat.mul_le_mul_left _ h4k_ge1
      omega
    have hmax_le : max M₀ (R_dyad k - 1) ≤ 2 ^ (16000 * (k + 2) * 4 ^ k) :=
      max_le hM₀_le (le_trans (Nat.sub_le _ 1) ih)
    have hprod_le : (hlMultS sch S q) ^ (6 * q) * max M₀ (R_dyad k - 1) + 1 ≤
        2 ^ (11232 * (k + 3) * 4 ^ k + 16000 * (k + 2) * 4 ^ k + 1) := by
      have hm : (hlMultS sch S q) ^ (6 * q) * max M₀ (R_dyad k - 1) ≤
          2 ^ (11232 * (k + 3) * 4 ^ k + 16000 * (k + 2) * 4 ^ k) := by
        rw [pow_add]; exact Nat.mul_le_mul hpow_le hmax_le
      have hge1 : 1 ≤ 2 ^ (11232 * (k + 3) * 4 ^ k + 16000 * (k + 2) * 4 ^ k) :=
        Nat.one_le_pow _ 2 (by omega)
      rw [pow_succ]; omega
    refine le_trans hprod_le (Nat.pow_le_pow_right (by omega) ?_)
    have h4succ : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    rw [h4succ]
    nlinarith only [h4pos]

/-- **Dyadic Multi-Scale Induction (`dyadic_deg_codim`):**
For EVERY `k : ℕ` and EVERY `F : SharedMultFormula U`, with ZERO additive constant:
  `∃ c : ℕ, HasDegLtRestriction F.eval (R_dyad k) c ∧ (c : ℝ) ≤ (α_dyad k : ℝ) * (F.andSize : ℝ)`! -/
private lemma dyadic_deg_codim (k : ℕ) :
    ∀ {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : SharedMultFormula U),
      ∃ c : ℕ, HasDegLtRestriction F.eval (R_dyad k) c ∧
        (c : ℝ) ≤ (α_dyad k : ℝ) * (F.andSize : ℝ) := by
  induction k with
  | zero =>
    intro U _ _ _ F
    obtain ⟨c, hdeg, hc⟩ := dyadic_base_two_thirds F.andSize F le_rfl
    refine ⟨c, hdeg, ?_⟩
    have hcR : (3 : ℝ) * (c : ℝ) ≤ 2 * (F.andSize : ℝ) := by exact_mod_cast hc
    have hα : ((α_dyad 0 : ℚ) : ℝ) = 2 / 3 := by unfold α_dyad; norm_num
    rw [hα]; linarith only [hcR]
  | succ k ih =>
    intro U _ _ _ F
    set β : ℚ := α_dyad k
    set α : ℚ := α_dyad (k + 1)
    set q : ℕ := 12 * 2 ^ k
    set θ : ℚ := (3 / 4) * α
    set θo : ℚ := 1 / (q : ℚ)
    set η_buf : ℚ := 2 / 3
    set ε : ℚ := (1 / 5) * α
    set M₀ : ℕ := 50 * q ^ 4
    set sch := hlUniformSch q
    set S := hlFirstStage M₀ θo sch (3 * q)
    have hq_ge12 : 12 ≤ q := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      dsimp only [q]; omega
    have hq_posQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
    have hα_eq : α = 4 / (q : ℚ) := by
      dsimp only [α, α_dyad, q]; rw [pow_succ]; push_cast; field_simp; ring
    have hβ_eq : β = 2 * α := by
      dsimp only [β, α, α_dyad]; rw [pow_succ]; field_simp
    have hα_pos : 0 < α := by rw [hα_eq]; positivity
    have hα_le : α ≤ 1 / 3 := by
      rw [hα_eq]; rw [div_le_div_iff₀ hq_posQ (by norm_num)]
      have : (12 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_ge12
      linarith
    have hθo_eq_α : θo = (1 / 4) * α := by rw [hα_eq]; dsimp only [θo]; ring
    have hθo_pos : 0 < θo := div_pos one_pos hq_posQ
    have hθo_le : θo ≤ 1 / 4 := by
      have : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 4 ≤ q by omega)
      exact one_div_le_one_div_of_le (by norm_num) this
    have hceil_eq : Nat.ceil (1 / θo) = q := by
      have : 1 / θo = (q : ℚ) := by dsimp only [θo]; field_simp [ne_of_gt hq_posQ]
      rw [this, Nat.ceil_natCast]
    have hcontr := hl_uniform_contraction hθo_pos hθo_le
    rw [hceil_eq] at hcontr
    obtain ⟨_hS1, _hS_le, h4M₀, hrate_le⟩ := hcontr
    have hrate_sum : hlRateS M₀ θo sch S q + ε + 1 / (M₀ : ℚ) ≤ θ := by
      have hM₀_ge : (200 : ℚ) / α ≤ (M₀ : ℚ) := by
        rw [hα_eq]
        have h1 : (200 : ℚ) / (4 / (q : ℚ)) = 50 * (q : ℚ) := by field_simp [ne_of_gt hq_posQ]; ring
        rw [h1]
        have hnat : 50 * q ≤ M₀ := by
          have : q ≤ q ^ 4 := by
            calc q = q ^ 1 := by ring
              _ ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          dsimp only [M₀]; omega
        exact_mod_cast hnat
      have hinvM : 1 / (M₀ : ℚ) ≤ (1 / 200) * α := by
        have hM₀_posQ : (0 : ℚ) < (M₀ : ℚ) := by dsimp only [M₀]; positivity
        rw [div_le_iff₀ hM₀_posQ]
        have := (div_le_iff₀ hα_pos).mp hM₀_ge
        nlinarith only [this]
      have h2θo : 2 * θo = (1 / 2) * α := by rw [hθo_eq_α]; ring
      dsimp only [θ, ε]; linarith only [hrate_le, h2θo, hinvM, hα_pos]
    have hof_no : (OpenFormula.ofShared F).NoOpenedInsideNone := (ofShared_noOpened F).to_noOpenedInsideNone
    have hof_sp : spineDeg 1 (OpenFormula.ofShared F) = 1 := spineDeg_eq_one_of_noOpened (ofShared_noOpened F)
    have h1m_nn : 0 ≤ 1 - ε * η_buf := by dsimp only [ε, η_buf]; linarith only [hα_le]
    obtain ⟨c₁, a₁, W₁, F₁, hdim₁, hev₁, hno₁, _hsz₁, hsp₁, hsum₁, hc₁⟩ :=
      hl_iterated_rounds_shrinkage (M₀ := M₀) (S := S) (q := q) (θ := θ) (θ_open := θo)
        (ε := ε) (η_buf := η_buf) (sch := sch)
        (by dsimp only [θ]; linarith) (by dsimp only [θ]; linarith)
        (by norm_num) (by norm_num)
        (by rw [hθo_eq_α]; dsimp only [θ, η_buf]; ring)
        hθo_pos (by linarith) h4M₀ hrate_sum h1m_nn (6 * q) (OpenFormula.ofShared F) hof_no
    have hM₀_ge1 : 1 ≤ M₀ := by
      have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
      dsimp only [M₀]; omega
    obtain ⟨c₂, a₂, W₂, hdim₂, hdeg₂, hc₂⟩ :=
      hl_cleanup_big_maxNone (M₀ := M₀) (R_prev := R_dyad k) (β := β)
        hM₀_ge1 (by have := R_dyad_ge_three k; omega)
        (by rw [hβ_eq]; linarith) ih (openNodeSize F₁) F₁ le_rfl hno₁
    let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
    let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
      (W₁.injective_subtype.comp W₂.injective_subtype)
    have hdeg_le : spineDeg (max M₀ (R_dyad k - 1)) F₁ ≤ R_dyad (k + 1) - 1 := by
      have h1 := spineDeg_le_mul_spineDeg_one (L := max M₀ (R_dyad k - 1)) (le_trans hM₀_ge1 (le_max_left _ _)) F₁
      rw [hof_sp, mul_one] at hsp₁
      have h2 : max M₀ (R_dyad k - 1) * spineDeg 1 F₁ ≤
          (hlMultS sch S q) ^ (6 * q) * max M₀ (R_dyad k - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hsp₁
      have hR : R_dyad (k + 1) - 1 = (hlMultS sch S q) ^ (6 * q) * max M₀ (R_dyad k - 1) := by
        conv_lhs => unfold R_dyad
        simp only [Nat.add_sub_cancel]; rfl
      rw [hR]; exact le_trans h1 h2
    refine ⟨c₁ + c₂, ⟨a₁ + a₂.val, W₃, ?_, ?_⟩, ?_⟩
    · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
      omega
    · have hcomp := isSumOfAffineProducts_comp_affine (hdeg₂.mono hdeg_le) 0 e.symm.toLinearMap
      refine isSumOfAffineProducts_congr hcomp fun w => ?_
      have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
      simp only [zero_add, LinearEquiv.coe_toLinearMap]
      rw [hev₁ (a₂ + (e.symm w).val), ofShared_eval]
      change F.eval (a₁ + (a₂.val + ((e.symm w).val).val)) = F.eval (a₁ + a₂.val + w.val)
      rw [hw, add_assoc]
    · have hof_sz : (OpenFormula.ofShared F).andSize = F.andSize := ofShared_andSize F
      have hpow_18 : (1 - ε * η_buf) ^ (6 * q) ≤ 1 / 8 := by
        have hu0 : 0 ≤ ε * η_buf := by dsimp only [ε, η_buf]; linarith
        have hu1 : ε * η_buf ≤ 1 := by dsimp only [ε, η_buf]; linarith
        have h2q : 1 ≤ ((2 * q : ℕ) : ℚ) * (ε * η_buf) := by
          dsimp only [ε, η_buf]; rw [hα_eq]; push_cast
          have hqne : (q : ℚ) ≠ 0 := ne_of_gt hq_posQ
          have : 2 * (q : ℚ) * (1 / 5 * (4 / (q : ℚ)) * (2 / 3)) = 16 / 15 := by field_simp [hqne]; ring
          linarith
        have hhalf := one_sub_pow_le_half_rat hu0 hu1 h2q
        have h6 : 6 * q = (2 * q) * 3 := by ring
        rw [h6, pow_mul]
        calc ((1 - ε * η_buf) ^ (2 * q)) ^ 3 ≤ (1 / 2 : ℚ) ^ 3 :=
              pow_le_pow_left₀ (pow_nonneg (by linarith) _) hhalf 3
          _ = 1 / 8 := by norm_num
      have hsum_le_F : (OpenFormula.ofShared F).sumBigUnmarked M₀ ≤ F.andSize := by
        rw [← hof_sz]; exact OpenFormula.sumBigUnmarked_le_andSize M₀ _
      have hc₂_le : (c₂ : ℝ) ≤ ((1 / 4 : ℚ) * α : ℚ) * (F.andSize : ℝ) := by
        have hsumQ : (F₁.sumBigUnmarked M₀ : ℚ) ≤ (1 / 8 : ℚ) * (F.andSize : ℚ) := by
          have h1 : (F₁.sumBigUnmarked M₀ : ℚ) ≤ (1 - ε * η_buf) ^ (6 * q) * (F.andSize : ℚ) :=
            le_trans hsum₁ (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le_F) (pow_nonneg h1m_nn _))
          have h2 : (1 - ε * η_buf) ^ (6 * q) * (F.andSize : ℚ) ≤ (1 / 8 : ℚ) * (F.andSize : ℚ) :=
            mul_le_mul_of_nonneg_right hpow_18 (Nat.cast_nonneg _)
          linarith only [h1, h2]
        have hsumR : (F₁.sumBigUnmarked M₀ : ℝ) ≤ (1 / 8 : ℝ) * (F.andSize : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr hsumQ; simpa using this
        have hβR : (β : ℝ) = 2 * (α : ℝ) := by exact_mod_cast hβ_eq
        have hαR_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
        have hcast : (((1 / 4 : ℚ) * α : ℚ) : ℝ) = (1 / 4 : ℝ) * (α : ℝ) := by push_cast; ring
        rw [hcast]
        nlinarith only [hc₂, hsumR, hβR, hαR_pos]
      have hc₁_le : (c₁ : ℝ) ≤ (θ : ℝ) * (F.andSize : ℝ) := by
        have hle : (( (OpenFormula.ofShared F).andSize - F₁.andSize : ℕ) : ℝ) ≤ (F.andSize : ℝ) := by
          rw [hof_sz]; exact_mod_cast Nat.sub_le F.andSize F₁.andSize
        have hθ_nnR : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast (show 0 ≤ θ by dsimp only [θ]; linarith)
        nlinarith only [hc₁, hle, hθ_nnR]
      have hθR : (θ : ℝ) + (((1 / 4 : ℚ) * α : ℚ) : ℝ) = (α : ℝ) := by
        dsimp only [θ]; push_cast; ring
      rw [Nat.cast_add c₁ c₂]
      nlinarith only [hc₁_le, hc₂_le, hθR]

/-- Explicit computable dyadic level for any rational `α > 0`. -/
def dyadIdx (α : ℚ) : ℕ :=
  if 2 / 3 ≤ α then 0 else Nat.log 2 (Nat.ceil (2 / (3 * α))) + 1

/-- Explicit computable Heavy-Light degree bound `R_hl (α) : ℕ` with `log₂(R_hl α) = O(α⁻² log(1/α))`! -/
def R_hl (α : ℚ) : ℕ := R_dyad (dyadIdx α)

lemma R_hl_ge_three (α : ℚ) : 3 ≤ R_hl α := R_dyad_ge_three (dyadIdx α)

lemma α_dyad_dyadIdx_le {α : ℚ} (hα_pos : 0 < α) : α_dyad (dyadIdx α) ≤ α := by
  unfold dyadIdx; split_ifs with hge
  · simpa [α_dyad] using hge
  · set m := Nat.ceil (2 / (3 * α))
    have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
    have h2div : 2 / (3 * α) ≤ (2 : ℚ) ^ (Nat.log 2 m + 1) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_of_lt hm_lt)
    unfold α_dyad
    have hden_pos : (0 : ℚ) < 3 * (2 : ℚ) ^ (Nat.log 2 m + 1) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hmul := (div_le_iff₀ (by linarith : (0 : ℚ) < 3 * α)).mp h2div
    linarith only [hmul]

/-- **Sharp `O(α⁻² log(1/α))` Exponential Degree Upper Bound (`R_hl_upper_bound`):**
For EVERY rational `0 < α ≤ 1 / 3`, with `q := Nat.ceil (4 / α)` and `L := Nat.log 2 q`:
  **`R_hl α ≤ 2 ^ (128000 * L * q ^ 2)`**! -/
theorem R_hl_upper_bound {α : ℚ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 3) :
    let q := Nat.ceil (4 / α)
    let L := Nat.log 2 q
    R_hl α ≤ 2 ^ (128000 * L * q ^ 2) := by
  intro q L
  have hnot : ¬ (2 / 3 : ℚ) ≤ α := by linarith
  have hidx : dyadIdx α = Nat.log 2 (Nat.ceil (2 / (3 * α))) + 1 := by unfold dyadIdx; rw [if_neg hnot]
  set m := Nat.ceil (2 / (3 * α))
  have hm_pos : 1 ≤ m := by
    have hgt : (0 : ℚ) < 2 / (3 * α) := by positivity
    have hle : (2 / (3 * α) : ℚ) ≤ (m : ℚ) := Nat.le_ceil _
    have : (0 : ℚ) < (m : ℚ) := lt_of_lt_of_le hgt hle
    exact_mod_cast (show 0 < m by exact_mod_cast this)
  have hm_le_q : m ≤ q := by
    apply Nat.ceil_mono
    rw [div_le_div_iff₀ (by positivity) hα_pos]; linarith
  have hq_ge12 : 12 ≤ q := by
    have h12 : (12 : ℚ) ≤ 4 / α := by rw [le_div_iff₀ hα_pos]; linarith
    have : (12 : ℚ) ≤ (q : ℚ) := le_trans h12 (Nat.le_ceil _)
    exact_mod_cast this
  have hL_ge3 : 3 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 3 ≤ q)
  have hlog_le : Nat.log 2 m ≤ L := Nat.log_mono_right hm_le_q
  have h2pow_le : 2 ^ (Nat.log 2 m) ≤ q :=
    le_trans (Nat.pow_log_le_self 2 (by omega)) hm_le_q
  have h4pow_le : 4 ^ (Nat.log 2 m + 1) ≤ 4 * q ^ 2 := by
    have h2 : 2 ^ (Nat.log 2 m + 1) ≤ 2 * q := by rw [pow_succ]; omega
    calc 4 ^ (Nat.log 2 m + 1) = (2 ^ (Nat.log 2 m + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2 * q) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 4 * q ^ 2 := by ring
  unfold R_hl; rw [hidx]
  refine le_trans (R_dyad_upper_bound _) (Nat.pow_le_pow_right (by omega) ?_)
  have hk2 : Nat.log 2 m + 1 + 2 ≤ 2 * L := by omega
  calc 16000 * (Nat.log 2 m + 1 + 2) * 4 ^ (Nat.log 2 m + 1)
      ≤ 16000 * (2 * L) * (4 * q ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 16000 hk2) h4pow_le
    _ = 128000 * L * q ^ 2 := by ring

/-- **HEADLINE HEAVY-LIGHT THEOREM B (`universal_sqrt_log_deg_codim` — ZERO Additive Constant, ALL `α > 0`, ALL Finite `s ≥ 0`!):**
For EVERY rational `α > 0`, EVERY finite-dimensional `𝔽₂`-vector space `U`, and EVERY arbitrary
shared-variable `{∧, ⊕, 1}`-formula `F : SharedMultFormula U`:
  **`(affDegCodim F.eval (R_hl α) : ℝ) ≤ (α : ℝ) * (F.andSize : ℝ)`**,
where `R_hl α ≤ 2 ^ (128000 * log₂(⌈4/α⌉) * ⌈4/α⌉²)` (slashing Module 31's `O(α⁻³ log²(1/α))`
exponent all the way down to **`O(α⁻² log(1/α))`**!). -/
theorem universal_sqrt_log_deg_codim
    {α : ℚ} (hα_pos : 0 < α)
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : SharedMultFormula U) :
    (affDegCodim F.eval (R_hl α) : ℝ) ≤ (α : ℝ) * (F.andSize : ℝ) := by
  classical
  obtain ⟨c, hdeg, hc⟩ := dyadic_deg_codim (dyadIdx α) F
  have hcod : affDegCodim F.eval (R_hl α) ≤ c := Nat.find_min' _ hdeg
  have hcodR : (affDegCodim F.eval (R_hl α) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcod
  have hα_le : (α_dyad (dyadIdx α) : ℝ) ≤ (α : ℝ) := by exact_mod_cast α_dyad_dyadIdx_le hα_pos
  have hsz_nn : (0 : ℝ) ≤ (F.andSize : ℝ) := Nat.cast_nonneg _
  nlinarith only [hcodR, hc, hα_le, hsz_nn]

/-- Exact integer reciprocal form of Heavy-Light Theorem B (zero additive constant, every `M ≥ 1`!):
`M * affDegCodim F.eval (R_hl (1 / M)) ≤ F.andSize`. -/
theorem shared_formula_hl_inv_M_exact
    {M : ℕ} (hM : 1 ≤ M)
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : SharedMultFormula U) :
    M * affDegCodim F.eval (R_hl (1 / (M : ℚ))) ≤ F.andSize := by
  have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hB := universal_sqrt_log_deg_codim (α := 1 / (M : ℚ)) (div_pos one_pos hM_posQ) F
  have hcast : ((1 / (M : ℚ) : ℚ) : ℝ) = 1 / (M : ℝ) := by push_cast; rfl
  rw [hcast] at hB
  have hmul : (M : ℝ) * (affDegCodim F.eval (R_hl (1 / (M : ℚ))) : ℝ) ≤ (F.andSize : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hB (le_of_lt hM_posR)
    have h2 : (M : ℝ) * (1 / (M : ℝ) * (F.andSize : ℝ)) = (F.andSize : ℝ) := by
      field_simp [ne_of_gt hM_posR]
    linarith only [h1, h2]
  exact_mod_cast hmul

/-- Concrete upgraded Heavy-Light degree caps for `4n`, `10n`, and `20n` (zero additive constant!). -/
def R_hl_4n : ℕ := R_hl (1 / 4)
def R_hl_10n : ℕ := R_hl (1 / 10)
def R_hl_20n : ℕ := R_hl (1 / 20)

/-- **Concrete Heavy-Light Milestones `4n`, `10n`, `20n` (Zero Additive Constant, ALL Finite `s ≥ 0`!):**
For EVERY finite-dimensional `𝔽₂`-vector space `U` and EVERY `F : SharedMultFormula U`:
- `4 * affDegCodim F.eval R_hl_4n ≤ F.andSize`
- `10 * affDegCodim F.eval R_hl_10n ≤ F.andSize`
- `20 * affDegCodim F.eval R_hl_20n ≤ F.andSize`! -/
theorem shared_formula_hl_4n_10n_20n_exact
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : SharedMultFormula U) :
    4 * affDegCodim F.eval R_hl_4n ≤ F.andSize ∧
    10 * affDegCodim F.eval R_hl_10n ≤ F.andSize ∧
    20 * affDegCodim F.eval R_hl_20n ≤ F.andSize :=
  ⟨by simpa [R_hl_4n] using shared_formula_hl_inv_M_exact (M := 4) (by omega) F,
   by simpa [R_hl_10n] using shared_formula_hl_inv_M_exact (M := 10) (by omega) F,
   by simpa [R_hl_20n] using shared_formula_hl_inv_M_exact (M := 20) (by omega) F⟩

end Part1C3_DyadicBootstrapAndTheoremB

/-!
## Part 1D: Unconditional `Ω(n · √(log n / log log n))` World Record (Primes & ALL Integers `n`)
-/

section Part1D_SqrtLogOverLogLogBounds

/-- Explicit dimension threshold `N₀_hl := ⌈exp(3 · 10¹⁹)⌉` for the upgraded
`Ω(n · √(log n / log log n))` world record. -/
noncomputable def N₀_hl : ℕ := Nat.ceil (Real.exp (3 * 10 ^ 19 : ℝ))

private lemma hl_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h; linarith

private lemma hl_log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith

private lemma hl_log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log (Real.sqrt t) = Real.log t / 2 := by rw [Real.log_sqrt (le_of_lt ht)]
  linarith

private lemma hl_le_N₀_65536 : 65536 ≤ N₀_hl := by
  have h1 : ((65536 : ℕ) : ℝ) ≤ (3 * 10 ^ 19 : ℝ) + 1 := by norm_num
  have h2 := Real.add_one_le_exp (3 * 10 ^ 19 : ℝ)
  have h3 : ((65536 : ℕ) : ℝ) ≤ (N₀_hl : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
  exact_mod_cast h3

private lemma hl_prime_kn_le_half_n {n : ℕ} (hn : 65536 ≤ n) :
    2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ≤ n / 2 := by
  have hsq_le : Nat.sqrt n ≤ n / 256 := by
    by_contra hgt
    have hge : n / 256 + 1 ≤ Nat.sqrt n := by omega
    have hsq1 : (n / 256 + 1) * (n / 256 + 1) ≤ n := le_trans (Nat.mul_le_mul hge hge) (Nat.sqrt_le n)
    have hdiv : n < 256 * (n / 256 + 1) := by omega
    have hbig : 256 ≤ n / 256 := by omega
    nlinarith
  have hinner : 2 * Nat.sqrt n + 4 ≤ n / 100 := by omega
  have hsq_prod : Nat.sqrt (n * (2 * Nat.sqrt n + 4)) ≤ n / 8 := by
    by_contra hgt
    have hge : n / 8 + 1 ≤ Nat.sqrt (n * (2 * Nat.sqrt n + 4)) := by omega
    have hsq1 : (n / 8 + 1) * (n / 8 + 1) ≤ n * (2 * Nat.sqrt n + 4) :=
      le_trans (Nat.mul_le_mul hge hge) (Nat.sqrt_le _)
    have h1 : n * (2 * Nat.sqrt n + 4) ≤ n * (n / 100) := Nat.mul_le_mul_left n hinner
    have h100 : 100 * (n / 100) ≤ n := Nat.mul_div_le n 100
    have h8 : n < 8 * (n / 8 + 1) := by omega
    nlinarith
  omega

/-- Shared parameter-picking lemma: for ANY integer `n ≥ N₀_hl`, choosing
`M := ⌊(1/5000) * √(log n / log log n)⌋` gives `10 ≤ M`, `R_hl (1 / M) ≤ Nat.sqrt n`,
`R_hl (1 / M) ≤ n / 8`, AND `(1 / 6000) * √(log n / log log n) ≤ M`! -/
private lemma hl_choose_M_bounds {n : ℕ} (hn : N₀_hl ≤ n) :
    ∃ M : ℕ, 10 ≤ M ∧ R_hl (1 / (M : ℚ)) ≤ Nat.sqrt n ∧ R_hl (1 / (M : ℚ)) ≤ n / 8 ∧
      (1 / 6000 : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ (M : ℝ) := by
  set x : ℝ := (n : ℝ)
  set y : ℝ := Real.log x
  set z : ℝ := Real.log y
  have hx_ge_exp : Real.exp (3 * 10 ^ 19 : ℝ) ≤ x :=
    le_trans (Nat.le_ceil _) ((Nat.cast_le (α := ℝ)).mpr hn)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ge_exp
  have hy_ge : (3 * 10 ^ 19 : ℝ) ≤ y := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx_ge_exp
    rwa [Real.log_exp] at h1
  have hy_pos : 0 < y := by linarith
  have hz_ge : (2 : ℝ) ≤ z := by
    have h16 : ((2 : ℝ) ^ (4 : ℕ)) ≤ y := by norm_num; linarith
    have h1 := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at h1
    change _ ≤ z at h1
    have := hl_half_le_log_two; norm_num at h1; linarith
  have hz_pos : 0 < z := by linarith
  have hz_le : z ≤ 2 * Real.sqrt y := hl_log_le_two_sqrt hy_pos
  have hsqy_ge : (5 * 10 ^ 9 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hy_pos)]; linarith
  have hyz_ge : (25 * 10 ^ 8 : ℝ) ≤ y / z := by
    rw [le_div_iff₀ hz_pos]
    have h1 : (25 * 10 ^ 8 : ℝ) * z ≤ (25 * 10 ^ 8 : ℝ) * (2 * Real.sqrt y) :=
      mul_le_mul_of_nonneg_left hz_le (by positivity)
    have h2 : (5 * 10 ^ 9 : ℝ) * Real.sqrt y ≤ Real.sqrt y * Real.sqrt y :=
      mul_le_mul_of_nonneg_right hsqy_ge (Real.sqrt_nonneg y)
    rw [Real.mul_self_sqrt (le_of_lt hy_pos)] at h2
    linarith
  set target : ℝ := (1 / 5000 : ℝ) * Real.sqrt (y / z)
  have htarget_pos : 0 < target := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hy_pos hz_pos))
  have htarget_sq : target ^ 2 = (1 / 25000000 : ℝ) * (y / z) := by
    dsimp only [target]; rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos hy_pos hz_pos))]; norm_num
  have htarget_ge10 : (10 : ℝ) ≤ target := by
    by_contra hlt; push Not at hlt
    have hsq : target ^ 2 < 10 ^ 2 := pow_lt_pow_left₀ hlt (le_of_lt htarget_pos) (by norm_num)
    rw [htarget_sq] at hsq; linarith
  set M : ℕ := Nat.floor target
  have hM_ge10 : 10 ≤ M := by
    have : Nat.floor (10 : ℝ) ≤ M := Nat.floor_mono htarget_ge10
    have h10 : Nat.floor (10 : ℝ) = 10 := by norm_num
    omega
  have hM_le_target : (M : ℝ) ≤ target := Nat.floor_le (le_of_lt htarget_pos)
  have htarget_lt_M1 : target < (M : ℝ) + 1 := Nat.lt_floor_add_one target
  have hM_ge_ratio : (1 / 6000 : ℝ) * Real.sqrt (y / z) ≤ (M : ℝ) := by
    have hM10 : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge10
    have : (1 / 6000 : ℝ) * Real.sqrt (y / z) = (5 / 6 : ℝ) * target := by dsimp only [target]; ring
    rw [this]; linarith
  set α : ℚ := 1 / (M : ℚ)
  have hα_pos : 0 < α := div_pos one_pos (by exact_mod_cast (show 0 < M by omega))
  have hα_le : α ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 3 ≤ M by omega))
  have hq_eq : Nat.ceil (4 / α) = 4 * M := by
    have h1 : 4 / α = ((4 * M : ℕ) : ℚ) := by
      dsimp only [α]; have hne : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      push_cast; field_simp
    rw [h1, Nat.ceil_natCast]
  set L : ℕ := Nat.log 2 (4 * M)
  have hR_le_pow : R_hl α ≤ 2 ^ (128000 * L * (4 * M) ^ 2) := by
    have h := R_hl_upper_bound hα_pos hα_le
    simpa only [hq_eq] using h
  have h4M_le_y : (4 * M : ℝ) ≤ y := by
    have h4t : 4 * target ≤ y := by
      have h1 : (4 * target) ^ 2 ≤ y ^ 2 := by
        rw [mul_pow, htarget_sq]
        have hdiv : y / z ≤ y := div_le_self (le_of_lt hy_pos) (by linarith)
        nlinarith only [hdiv, hy_ge, hy_pos]
      by_contra hgt; push Not at hgt
      have : y ^ 2 < (4 * target) ^ 2 := pow_lt_pow_left₀ hgt (le_of_lt hy_pos) (by norm_num)
      linarith
    linarith
  have hL_le_2z : (L : ℝ) ≤ 2 * z := by
    have h2L : ((2 : ℝ) ^ L) ≤ (4 * M : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : 4 * M ≠ 0)
    have hlog := Real.log_le_log (by positivity) (le_trans h2L h4M_le_y)
    rw [Real.log_pow] at hlog
    have := hl_half_le_log_two
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    change (L : ℝ) * Real.log 2 ≤ z at hlog
    nlinarith
  set E : ℕ := 128000 * L * (4 * M) ^ 2
  have h2E_le_y : ((2 * E : ℕ) : ℝ) ≤ y := by
    have hM2_le : (M : ℝ) ^ 2 ≤ (1 / 25000000 : ℝ) * (y / z) := by
      have h1 : (M : ℝ) ^ 2 ≤ target ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_target 2
      rwa [htarget_sq] at h1
    have hprod : (L : ℝ) * (M : ℝ) ^ 2 ≤ (2 / 25000000 : ℝ) * y := by
      have h1 := mul_le_mul hL_le_2z hM2_le (pow_nonneg (Nat.cast_nonneg M) 2) (by positivity)
      have hsimp : (2 * z) * ((1 / 25000000 : ℝ) * (y / z)) = (2 / 25000000 : ℝ) * y := by
        field_simp [ne_of_gt hz_pos]
      linarith only [h1, hsimp]
    have hER : ((2 * E : ℕ) : ℝ) = (4096000 : ℝ) * ((L : ℝ) * (M : ℝ) ^ 2) := by
      dsimp only [E]; push_cast; ring
    rw [hER]; linarith only [hprod, hy_pos]
  have h2E_log2_le : ((2 * E : ℕ) : ℝ) * Real.log 2 ≤ y := by
    have h1 := hl_log_two_le_one
    have hnn : (0 : ℝ) ≤ ((2 * E : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h2E_le_y, h1, hnn]
  have h2pow_le_n : (2 : ℕ) ^ (2 * E) ≤ n := by
    have hlog_le : Real.log ((2 : ℝ) ^ (2 * E)) ≤ Real.log x := by rw [Real.log_pow]; exact h2E_log2_le
    have hR : ((2 : ℝ) ^ (2 * E)) ≤ (n : ℝ) := (Real.log_le_log_iff (by positivity) hx_pos).mp hlog_le
    exact_mod_cast hR
  have hR_sqrt : R_hl α ≤ Nat.sqrt n := by
    have hsq : (2 ^ E) * (2 ^ E) ≤ n := by
      have : (2 ^ E) * (2 ^ E) = 2 ^ (2 * E) := by rw [← pow_add]; congr 1; omega
      rw [this]; exact h2pow_le_n
    exact le_trans hR_le_pow (Nat.le_sqrt.mpr hsq)
  have hR_div8 : R_hl α ≤ n / 8 := by
    have hn65 : 65536 ≤ n := le_trans hl_le_N₀_65536 hn
    have hsq_le : Nat.sqrt n ≤ n / 8 := by
      by_contra hgt
      have hge : n / 8 + 1 ≤ Nat.sqrt n := by omega
      have h1 : (n / 8 + 1) * (n / 8 + 1) ≤ n := le_trans (Nat.mul_le_mul hge hge) (Nat.sqrt_le n)
      have h8 : n < 8 * (n / 8 + 1) := by omega
      have hbig : 8 ≤ n / 8 := by omega
      nlinarith
    exact le_trans hR_sqrt hsq_le
  exact ⟨M, hM_ge10, hR_sqrt, hR_div8, hM_ge_ratio⟩

private lemma prime_n_sqrt_log_core {n : ℕ} (hn_prime : Nat.Prime n) (hn : N₀_hl ≤ n) :
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1))
    ∀ (F : SharedMultFormula (GaloisField 2 n)),
      (∀ x, F.eval x = f_n x) →
      (1 / 12000 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        (F.andSize : ℝ) := by
  intro f_n F hcomp
  obtain ⟨M, hM10, hR_sqrt, _, hM_ge⟩ := hl_choose_M_bounds hn
  have hn65 : 65536 ≤ n := le_trans hl_le_N₀_65536 hn
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime (by omega)
  let r := Nat.sqrt n
  let w := 2 * r + 4
  let T := Nat.sqrt (n / w)
  let k_n := n / (T + 1) + T * w + r - 1
  have hk_half : k_n ≤ n / 2 := le_trans hk_bound (hl_prime_kn_le_half_n hn65)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hcod_lb : n ≤ affDegCodim f_n (R_hl (1 / (M : ℚ))) + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := R_hl (1 / (M : ℚ))) (by omega) hres
    rwa [hfin] at h1
  have hcod_ub : M * affDegCodim f_n (R_hl (1 / (M : ℚ))) ≤ F.andSize := by
    rw [← funext hcomp]; exact shared_formula_hl_inv_M_exact (by omega) F
  have h2cod : (n : ℝ) / 2 ≤ (affDegCodim f_n (R_hl (1 / (M : ℚ))) : ℝ) := by
    have h2 : n ≤ 2 * affDegCodim f_n (R_hl (1 / (M : ℚ))) := by omega
    have h2R : (n : ℝ) ≤ 2 * (affDegCodim f_n (R_hl (1 / (M : ℚ))) : ℝ) := by exact_mod_cast h2
    linarith
  have hM_cod : (M : ℝ) * ((n : ℝ) / 2) ≤ (F.andSize : ℝ) := by
    have h1 : (M : ℝ) * (affDegCodim f_n (R_hl (1 / (M : ℚ))) : ℝ) ≤ (F.andSize : ℝ) := by exact_mod_cast hcod_ub
    have h2 := mul_le_mul_of_nonneg_left h2cod (Nat.cast_nonneg M)
    linarith
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hprod := mul_le_mul_of_nonneg_right hM_ge (show (0 : ℝ) ≤ (n : ℝ) / 2 by linarith)
  have heq : (1 / 12000 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) =
      ((1 / 6000 : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) * ((n : ℝ) / 2) := by ring
  rw [heq]; linarith

/-- **HEADLINE UPGRADED WORLD RECORD ON PRIMES (`prime_n_shared_formula_sqrt_log_over_loglog`):**
Upgrades Module 31's `Ω(n (log n)^{1/3} / (log log n)^{2/3})` UNCONDITIONALLY to:
  **`(F.andSize : ℝ) ≥ c_hl * n * Real.sqrt (Real.log n / Real.log (Real.log n))`**
on the single trace monomial `Tr_{𝔽_{2^n}/𝔽_2}(x^{2^{⌊√n⌋+1} - 1})` for every prime `n ≥ N₀_hl`! -/
theorem prime_n_shared_formula_sqrt_log_over_loglog :
    ∃ (c_hl : ℝ) (N₀ : ℕ), 0 < c_hl ∧
      ∀ {n : ℕ}, Nat.Prime n → N₀ ≤ n →
        ∀ (F : SharedMultFormula (GaloisField 2 n)),
          (∀ x, F.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1))) →
          (F.andSize : ℝ) ≥ c_hl * (n : ℝ) *
            Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
  ⟨1 / 12000, N₀_hl, by norm_num, fun hprime hn F hcomp => prime_n_sqrt_log_core hprime hn F hcomp⟩

/-- **HEADLINE UPGRADED WORLD RECORD FOR ALL INTEGERS `n` (`all_n_shared_formula_sqrt_log_over_loglog`):**
For EVERY integer `n ≥ 2 * N₀_hl` (prime OR composite, even OR odd!) and EVERY arbitrary
shared-variable `{∧, ⊕, 1}`-formula `F : SharedMultFormula (Fin n → F2)` computing `paddedPrimeTrace n`:
  **`(F.andSize : ℝ) ≥ c_hl * n * Real.sqrt (Real.log n / Real.log (Real.log n))`**! -/
theorem all_n_shared_formula_sqrt_log_over_loglog :
    ∃ (c_hl : ℝ) (N₀ : ℕ), 0 < c_hl ∧
      ∀ {n : ℕ}, N₀ ≤ n →
        ∀ (F : SharedMultFormula (Fin n → F2)),
          (∀ x, F.eval x = paddedPrimeTrace n x) →
          (F.andSize : ℝ) ≥ c_hl * (n : ℝ) *
            Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  refine ⟨1 / 30000, 2 * N₀_hl, by norm_num, fun {n} hn F hcomp => ?_⟩
  have hn2 : 2 ≤ n := by have := hl_le_N₀_65536; omega
  obtain ⟨hprime, hgt_half, hp_le⟩ := largestPrimeLe_prime_and_gt_half hn2
  set p : ℕ := largestPrimeLe n
  have hp_ge : N₀_hl ≤ p := by omega
  have hp1 : 1 ≤ p := hprime.one_le
  let e := galoisEquivFin p hp1
  let pad : (Fin p → F2) →ₗ[F2] (Fin n → F2) :=
    { toFun := fun v i => if hi : i.val < p then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v => by funext i; by_cases hi : i.val < p <;> simp [hi]
      map_smul' := fun c v => by funext i; by_cases hi : i.val < p <;> simp [hi] }
  let ι : GaloisField 2 p →ₗ[F2] (Fin n → F2) := pad.comp e.toLinearMap
  let F' : SharedMultFormula (GaloisField 2 p) := F.restrictAffine 0 ι
  have hF'_eval : ∀ x : GaloisField 2 p,
      F'.eval x = Algebra.trace F2 (GaloisField 2 p) (x ^ (2 ^ (Nat.sqrt p + 1) - 1)) := by
    intro x
    rw [F.restrictAffine_eval, zero_add, hcomp (ι x)]
    unfold paddedPrimeTrace; rw [dif_pos hn2]; dsimp only
    have hproj : (fun i : Fin p => ι x ⟨i.val, lt_of_lt_of_le i.isLt (largestPrimeLe_le n)⟩) = e x := by
      funext i; change (if hi : i.val < p then e x ⟨i.val, hi⟩ else 0) = e x i; rw [dif_pos i.isLt]
    rw [hproj, e.symm_apply_apply]
  have hcore := prime_n_sqrt_log_core hprime hp_ge F' hF'_eval
  rw [F.restrictAffine_andSize] at hcore
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp_ge_half : (n : ℝ) / 2 ≤ (p : ℝ) := by
    have : (n : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast (show n ≤ 2 * p by omega)
    linarith
  have hlogp_ge : (3 * 10 ^ 19 : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) (le_trans (Nat.le_ceil _) ((Nat.cast_le (α := ℝ)).mpr hp_ge))
    rwa [Real.log_exp] at h1
  have hlogp_le_logn : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hp_pos (by exact_mod_cast hp_le)
  have hlogp_ge_910 : (9 / 10 : ℝ) * Real.log (n : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hp_ge_half
    rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at h1
    have h2 := hl_log_two_le_one; linarith
  have hllp_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith)
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hllp_le : Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith) hlogp_le_logn
  have hquot : (9 / 10 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
      Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) := by
    have h1 : (9 / 10 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
        Real.log (p : ℝ) / Real.log (Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_right hlogp_ge_910 (le_of_lt hlln_pos)
    have h2 : Real.log (p : ℝ) / Real.log (Real.log (n : ℝ)) ≤
        Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith) hllp_pos hllp_le
    linarith only [h1, h2, show (9 / 10 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) =
      (9 / 10 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) by ring]
  have hsqrt_le : (4 / 5 : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
      Real.sqrt (Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))) := by
    have h1 : (16 / 25 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) := by
      have hnn : 0 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := div_nonneg (by linarith) (le_of_lt hlln_pos)
      linarith only [hquot, hnn]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num)] at h2
    have hsq16 : Real.sqrt (16 / 25 : ℝ) = 4 / 5 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    rwa [hsq16] at h2
  have hprod : ((n : ℝ) / 2) * ((4 / 5 : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) ≤
      (p : ℝ) * Real.sqrt (Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))) :=
    mul_le_mul hp_ge_half hsqrt_le (by positivity) (le_of_lt hp_pos)
  have hconst : (1 / 30000 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) =
      (1 / 12000 : ℝ) * (((n : ℝ) / 2) * ((4 / 5 : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))) := by
    ring
  change _ ≤ (F.andSize : ℝ)
  rw [hconst]
  have hcore' : (1 / 12000 : ℝ) * ((p : ℝ) * Real.sqrt (Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)))) ≤ (F.andSize : ℝ) := by
    linarith only [hcore, show (1 / 12000 : ℝ) * (p : ℝ) * Real.sqrt (Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))) =
      (1 / 12000 : ℝ) * ((p : ℝ) * Real.sqrt (Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)))) by ring]
  linarith only [hcore', hprod]

end Part1D_SqrtLogOverLogLogBounds

/-!
## Part 2: 6-Line Pfaffian Theorem for `e_{2m}` & Unconditional Formula-vs-`DAG_2` Separation
-/

section Part2A_PfaffianTheorem

/-- Elementary symmetric Boolean function `elemSymm n d x := ∑_{|S| = d} ∏_{i ∈ S} x_i` over `𝔽₂`. -/
def elemSymm (n d : ℕ) (x : Fin n → F2) : F2 :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ i ∈ S, x i

/-- Directional derivative `D_v f(x) = f(x + v) + f x` over `𝔽₂`. -/
def dirDeriv {V : Type*} [Add V] (v : V) (f : V → F2) (x : V) : F2 :=
  f (x + v) + f x

private lemma dirDeriv_add {V : Type*} [Add V] (v : V) (f g : V → F2) :
    dirDeriv v (fun x => f x + g x) = fun x => dirDeriv v f x + dirDeriv v g x := by
  funext x; simp only [dirDeriv]; ring

private lemma dirDeriv_sum {V ι : Type*} [Add V] (v : V) (s : Finset ι) (f : ι → V → F2) :
    dirDeriv v (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, dirDeriv v (f i) x := by
  funext x; simp only [dirDeriv, Finset.sum_add_distrib]

private lemma dirDeriv_const_mul {V : Type*} [Add V] (v : V) (c : F2) (f : V → F2) :
    dirDeriv v (fun x => c * f x) = fun x => c * dirDeriv v f x := by
  funext x; simp only [dirDeriv]; ring

private lemma dirDeriv_comm {V : Type*} [AddCommSemigroup V] (u v : V) (f : V → F2) :
    dirDeriv u (dirDeriv v f) = dirDeriv v (dirDeriv u f) := by
  funext x; simp only [dirDeriv, add_right_comm x u v]; ring

/-- Iterated directional derivative along a list of directions `vs : List V`. -/
def iterDirDeriv {V : Type*} [Add V] : List V → (V → F2) → (V → F2)
  | [], f => f
  | v :: vs, f => dirDeriv v (iterDirDeriv vs f)

/-- Standard `𝔽₂` dot product on `Fin n → F2`. -/
def f2Dot {n : ℕ} (u v : Fin n → F2) : F2 := ∑ i : Fin n, u i * v i

/-- Injective-assignment multilinear sum `∑_{f : Fin d ↪ Fin n} ∏_r v_r(f(r))` over `𝔽₂`. -/
noncomputable def injProdSum {n d : ℕ} (v : Fin d → Fin n → F2) : F2 :=
  ∑ f : Fin d ↪ Fin n, ∏ r : Fin d, v r (f r)

/-- Explicit recursive Pfaffian over `𝔽₂` of an alternating `(2m × 2m)` matrix `M`
(expanding along row `0` via `s : Fin (2m + 1)`). -/
def pfaffianMod2 : ∀ {m : ℕ}, (Fin (2 * m) → Fin (2 * m) → F2) → F2
  | 0, _ => 1
  | m + 1, M =>
    ∑ s : Fin (2 * m + 1),
      M 0 s.succ *
        pfaffianMod2 (m := m) (fun r t => M (s.succAbove r).succ (s.succAbove t).succ)

private lemma iterDirDeriv_add {V : Type*} [Add V] (vs : List V) (f g : V → F2) :
    iterDirDeriv vs (fun x => f x + g x) = fun x => iterDirDeriv vs f x + iterDirDeriv vs g x := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [iterDirDeriv, ih, dirDeriv_add]

private lemma iterDirDeriv_sum {V ι : Type*} [Add V] (vs : List V) (s : Finset ι) (f : ι → V → F2) :
    iterDirDeriv vs (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, iterDirDeriv vs (f i) x := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [iterDirDeriv, ih, dirDeriv_sum]

private lemma iterDirDeriv_const_mul {V : Type*} [Add V] (vs : List V) (c : F2) (f : V → F2) :
    iterDirDeriv vs (fun x => c * f x) = fun x => c * iterDirDeriv vs f x := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [iterDirDeriv, ih, dirDeriv_const_mul]

private lemma iterDirDeriv_cons_comm {V : Type*} [AddCommSemigroup V] (u : V) (vs : List V) (f : V → F2) :
    iterDirDeriv (u :: vs) f = iterDirDeriv vs (dirDeriv u f) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    change dirDeriv u (dirDeriv v (iterDirDeriv vs f)) = dirDeriv v (iterDirDeriv vs (dirDeriv u f))
    rw [dirDeriv_comm, ← ih]
    rfl

private lemma dirDeriv_prod_affine_deg_drop {W : Type*} [AddCommGroup W] [Module F2 W]
    (v : W) : ∀ (m : ℕ) (L : Fin m → (W →ₗ[F2] F2)) (c : Fin m → F2),
      (m = 0 → ∀ x, dirDeriv v (fun w => ∏ j : Fin m, (L j w + c j)) x = 0) ∧
      (∀ k, m ≤ k + 1 → IsSumOfAffineProducts k (dirDeriv v (fun w => ∏ j : Fin m, (L j w + c j)))) := by
  intro m
  induction m with
  | zero =>
    intro L c
    refine ⟨fun _ x => by simp [dirDeriv, f2_add_self], fun k _ => ?_⟩
    have hz : dirDeriv v (fun w => ∏ j : Fin 0, (L j w + c j)) = fun _ => 0 := by
      funext x; simp [dirDeriv, f2_add_self]
    rw [hz]
    exact IsSumOfAffineProducts.of_const k 0
  | succ m ih =>
    intro L c
    refine ⟨fun h => by omega, fun k hm => ?_⟩
    set Q : W → F2 := fun w => ∏ j : Fin m, (L j.succ w + c j.succ)
    have hsplit : dirDeriv v (fun w => ∏ j : Fin (m + 1), (L j w + c j)) =
        fun w => (L 0 v) * Q (w + v) + (L 0 w + c 0) * dirDeriv v Q w := by
      funext w
      simp only [dirDeriv, Fin.prod_univ_succ, map_add, Q]
      ring
    rw [hsplit]
    have hQshift : IsSumOfAffineProducts k (fun w => (L 0 v) * Q (w + v)) := by
      have hQ : IsSumOfAffineProducts k (fun w => Q (w + v)) := by
        refine ⟨1, fun _ => m, fun _ j => L j.succ, fun _ j => L j.succ v + c j.succ,
          fun _ => by dsimp only; omega, fun w => ?_⟩
        simp only [Fin.sum_univ_one, Q]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_add, add_assoc]
      exact hQ.smul_const (L 0 v)
    have hQder : IsSumOfAffineProducts k (fun w => (L 0 w + c 0) * dirDeriv v Q w) := by
      cases m with
      | zero =>
        have hz := (ih (fun j => L j.succ) (fun j => c j.succ)).1 rfl
        have h0 : (fun w => (L 0 w + c 0) * dirDeriv v Q w) = fun _ => 0 := by
          funext w; dsimp only [Q]; rw [hz w, mul_zero]
        rw [h0]; exact IsSumOfAffineProducts.of_const k 0
      | succ m' =>
        have hpos : 1 ≤ k := by omega
        have h1 : IsSumOfAffineProducts (k - 1) (dirDeriv v Q) :=
          (ih (fun j => L j.succ) (fun j => c j.succ)).2 (k - 1) (by omega)
        have haff : IsSumOfAffineProducts 1 (fun w => L 0 w + c 0) :=
          IsSumOfAffineProducts.of_affine le_rfl (L 0) (c 0)
        exact (haff.mul h1).mono (by omega)
    exact hQshift.add hQder

private lemma dirDeriv_isSumOfAffineProducts_zero {W : Type*} [AddCommGroup W] [Module F2 W]
    {f : W → F2} (hf : IsSumOfAffineProducts 0 f) (v : W) (x : W) :
    dirDeriv v f x = 0 := by
  rcases hf with ⟨N, k, L, c, hk, hrepr⟩
  have hfn : f = fun w => ∑ i : Fin N, ∏ j : Fin (k i), (L i j w + c i j) := funext hrepr
  rw [hfn, dirDeriv_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hki : k i = 0 := Nat.eq_zero_of_le_zero (hk i)
  exact (dirDeriv_prod_affine_deg_drop v (k i) (L i) (c i)).1 hki x

private lemma dirDeriv_isSumOfAffineProducts_succ {W : Type*} [AddCommGroup W] [Module F2 W]
    {k : ℕ} {f : W → F2} (hf : IsSumOfAffineProducts (k + 1) f) (v : W) :
    IsSumOfAffineProducts k (dirDeriv v f) := by
  rcases hf with ⟨N, m, L, c, hm, hrepr⟩
  have hfn : f = fun w => ∑ i : Fin N, ∏ j : Fin (m i), (L i j w + c i j) := funext hrepr
  rw [hfn, dirDeriv_sum]
  exact IsSumOfAffineProducts.finset_sum Finset.univ _ fun i _ =>
    (dirDeriv_prod_affine_deg_drop v (m i) (L i) (c i)).2 k (hm i)

/-- **Vanishing of High-Order Directional Derivatives:**
If `f` has `𝔽₂`-degree `≤ k` (`IsSumOfAffineProducts k f`) and `vs.length > k`, then
`iterDirDeriv vs f x = 0` identically! -/
lemma iterDirDeriv_isSumOfAffineProducts_eq_zero {W : Type*} [AddCommGroup W] [Module F2 W]
    {k : ℕ} {f : W → F2} (hf : IsSumOfAffineProducts k f) :
    ∀ (vs : List W), k < vs.length → ∀ x : W, iterDirDeriv vs f x = 0 := by
  intro vs
  induction vs generalizing k f with
  | nil => intro hlt; simp at hlt
  | cons v vs ih =>
    intro hlt x
    rw [iterDirDeriv_cons_comm]
    cases k with
    | zero =>
      have h0 : dirDeriv v f = fun _ => 0 := funext fun y => dirDeriv_isSumOfAffineProducts_zero hf v y
      rw [h0]
      clear ih hlt hf
      induction vs generalizing x with
      | nil => rfl
      | cons u us ihu => simp only [iterDirDeriv, dirDeriv, ihu, add_zero]
    | succ k' =>
      exact ih (dirDeriv_isSumOfAffineProducts_succ hf v) (by simp at hlt; omega) x

/-- Product-of-sum expansion for `dirDeriv u (∏ i ∈ S, x i)` modulo lower-degree terms:
for `|S| = d + 1` and `vs.length = d`, only the `|T| = 1` terms survive! -/
private lemma iterDirDeriv_monom_eq_injSum {n : ℕ} :
    ∀ (d : ℕ) (S : Finset (Fin n)) (_hS : S.card = d) (v : Fin d → Fin n → F2) (x : Fin n → F2),
      iterDirDeriv (List.ofFn v) (fun y : Fin n → F2 => ∏ i ∈ S, y i) x =
        ∑ f ∈ (Finset.univ.filter fun f : Fin d ↪ Fin n => Finset.univ.image f = S),
          ∏ r : Fin d, v r (f r) := by
  intro d
  induction d with
  | zero =>
    intro S hS v x
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    have hfilt : (Finset.univ.filter fun f : Fin 0 ↪ Fin n => Finset.univ.image f = ∅) =
        {Function.Embedding.ofIsEmpty} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.image_eq_empty]
      exact ⟨fun _ => Subsingleton.elim f Function.Embedding.ofIsEmpty,
        fun _ => Finset.univ_eq_empty⟩
    rw [hfilt, Finset.sum_singleton]; simp [iterDirDeriv]
  | succ d ih =>
    intro S hS v x
    rw [List.ofFn_succ, iterDirDeriv_cons_comm]
    -- Expand `dirDeriv (v 0) (∏ i ∈ S, y i)` via `Finset.prod_add`!
    have hexp : dirDeriv (v 0) (fun y : Fin n → F2 => ∏ i ∈ S, y i) =
        fun y => (∑ j ∈ S, v 0 j * ∏ i ∈ S.erase j, y i) +
          ∑ T ∈ S.powerset.filter (fun T => 2 ≤ T.card),
            (∏ j ∈ T, v 0 j) * ∏ i ∈ S \ T, y i := by
      funext y
      simp only [dirDeriv, Pi.add_apply]
      have hcomm_arg : (∏ i ∈ S, (y i + v 0 i)) = ∏ i ∈ S, (v 0 i + y i) :=
        Finset.prod_congr rfl fun i _ => add_comm _ _
      rw [hcomm_arg, Finset.prod_add]
      have hsplit : S.powerset =
          {∅} ∪ (S.powerset.filter (fun T => T.card = 1)) ∪
          (S.powerset.filter (fun T => 2 ≤ T.card)) := by
        ext T; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro hT
          by_cases h0 : T.card = 0
          · exact Or.inl (Or.inl (Finset.card_eq_zero.mp h0))
          · by_cases h1 : T.card = 1
            · exact Or.inl (Or.inr ⟨hT, h1⟩)
            · exact Or.inr ⟨hT, by omega⟩
        · rintro ((rfl | ⟨hT, _⟩) | ⟨hT, _⟩)
          · exact Finset.empty_subset S
          · exact hT
          · exact hT
      have hdisj1 : Disjoint ({∅} : Finset (Finset (Fin n))) (S.powerset.filter (fun T => T.card = 1)) := by
        rw [Finset.disjoint_singleton_left]; simp
      have hdisj2 : Disjoint ({∅} ∪ S.powerset.filter (fun T => T.card = 1))
          (S.powerset.filter (fun T => 2 ≤ T.card)) := by
        rw [Finset.disjoint_left]; intro T h1 h2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at h1 h2
        rcases h1 with rfl | ⟨_, hc1⟩
        · simp at h2
        · simp at h2; omega
      conv_lhs => rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      simp only [Finset.sdiff_empty, Finset.prod_empty, one_mul]
      have hcard1 : (∑ T ∈ S.powerset.filter (fun T => T.card = 1),
          (∏ i ∈ T, v 0 i) * ∏ i ∈ S \ T, y i) =
          ∑ j ∈ S, v 0 j * ∏ i ∈ S.erase j, y i := by
        refine Finset.sum_bij (fun T hT => (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2).choose)
          ?_ ?_ ?_ ?_
        · intro T hT
          set c := (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2).choose
          have hspec : T = {c} := (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2).choose_spec
          have hsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          exact hsub (hspec ▸ Finset.mem_singleton_self c)
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hT₁).2).choose_spec
          have h2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hT₂).2).choose_spec
          rw [h1, h2, heq]
        · intro j hj
          have hjmem : ({j} : Finset (Fin n)) ∈ S.powerset.filter (fun T => T.card = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hj),
              Finset.card_singleton j⟩
          refine ⟨{j}, hjmem, ?_⟩
          exact (Finset.singleton_injective (Finset.card_eq_one.mp (Finset.mem_filter.mp hjmem).2).choose_spec).symm
        · intro T hT
          set j := (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2).choose
          have hspec : T = {j} := (Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2).choose_spec
          rw [hspec, Finset.prod_singleton, Finset.sdiff_singleton_eq_erase]
      rw [hcard1]
      have hcancel : (∏ i ∈ S, y i) + (∏ i ∈ S, y i) = 0 := f2_add_self _
      calc _ = (∑ j ∈ S, v 0 j * ∏ i ∈ S.erase j, y i) +
              (∑ T ∈ S.powerset.filter (fun T => 2 ≤ T.card), (∏ i ∈ T, v 0 i) * ∏ i ∈ S \ T, y i) +
              ((∏ i ∈ S, y i) + (∏ i ∈ S, y i)) := by ring
        _ = (∑ j ∈ S, v 0 j * ∏ i ∈ S.erase j, y i) +
              ∑ T ∈ S.powerset.filter (fun T => 2 ≤ T.card), (∏ i ∈ T, v 0 i) * ∏ i ∈ S \ T, y i := by
            rw [hcancel, add_zero]
    rw [hexp, iterDirDeriv_add]
    dsimp only
    -- The `|T| ≥ 2` remainder has degree `< d`, so `iterDirDeriv` of length `d` kills it!
    have hrem_zero : iterDirDeriv (List.ofFn (fun r : Fin d => v r.succ))
        (fun y : Fin n → F2 => ∑ T ∈ S.powerset.filter (fun T => 2 ≤ T.card),
          (∏ j ∈ T, v 0 j) * ∏ i ∈ S \ T, y i) x = 0 := by
      cases d with
      | zero =>
        have hempty : S.powerset.filter (fun T => 2 ≤ T.card) = ∅ := by
          ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
          rintro ⟨hsub, h2⟩
          have := Finset.card_le_card hsub; omega
        simp [hempty, iterDirDeriv]
      | succ d' =>
        have hdeg : IsSumOfAffineProducts d' (fun y : Fin n → F2 =>
            ∑ T ∈ S.powerset.filter (fun T => 2 ≤ T.card), (∏ j ∈ T, v 0 j) * ∏ i ∈ S \ T, y i) := by
          refine IsSumOfAffineProducts.finset_sum _ _ fun T hT => ?_
          have hsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          have h2 : 2 ≤ T.card := (Finset.mem_filter.mp hT).2
          have hcard : (S \ T).card ≤ d' := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
          refine IsSumOfAffineProducts.smul_const (∏ j ∈ T, v 0 j) ?_
          let e := (S \ T).equivFin
          refine ⟨1, fun _ => (S \ T).card, fun _ r => LinearMap.proj (e.symm r).1, fun _ _ => 0,
            fun _ => hcard, fun y => ?_⟩
          simp only [Fin.sum_univ_one, LinearMap.proj_apply, add_zero]
          rw [← Finset.prod_attach (S \ T) y]
          exact (Equiv.prod_comp e.symm (fun a : {i // i ∈ S \ T} => y a.1)).symm
        exact iterDirDeriv_isSumOfAffineProducts_eq_zero hdeg _ (by simp) x
    rw [hrem_zero, add_zero, iterDirDeriv_sum]
    dsimp only
    -- Apply IH to each `S.erase j` and combine via fiberwise bijection!
    have hstep : (∑ j ∈ S, iterDirDeriv (List.ofFn (fun r : Fin d => v r.succ))
        (fun y => v 0 j * ∏ i ∈ S.erase j, y i) x) =
        ∑ j ∈ S, v 0 j * ∑ g ∈ (Finset.univ.filter fun g : Fin d ↪ Fin n => Finset.univ.image g = S.erase j),
          ∏ r : Fin d, v r.succ (g r) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [iterDirDeriv_const_mul]; dsimp only
      rw [ih (S.erase j) (by rw [Finset.card_erase_of_mem hj]; omega)]
    rw [hstep]
    -- Fiberwise split of `f : Fin (d+1) ↪ Fin n` with `im(f) = S` by `j = f 0 ∈ S`!
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin (d + 1) ↪ Fin n => f 0) (t := S) (by
      intro f hf; rw [← (Finset.mem_filter.mp hf).2]; exact Finset.mem_image_of_mem f (Finset.mem_univ 0))]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun f _ => Function.Embedding.trans ⟨Fin.succ, Fin.succ_injective d⟩ f) ?_ ?_ ?_ ?_
    · intro f hf
      have hf1 := Finset.mem_filter.mp hf
      have hS_eq : Finset.univ.image f = S := (Finset.mem_filter.mp hf1.1).2
      have hf0 : f 0 = j := hf1.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
        Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨fun h => Fin.succ_ne_zero r (f.injective (h.trans hf0.symm)),
          hS_eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ r.succ)⟩
      · rintro ⟨hne, hyS⟩
        rw [← hS_eq] at hyS
        rcases Finset.mem_image.mp hyS with ⟨i, _, rfl⟩
        cases i using Fin.cases with
        | zero => exact absurd hf0 hne
        | succ r => exact ⟨r, rfl⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      have h1 : f₁ 0 = j := (Finset.mem_filter.mp hf₁).2
      have h2 : f₂ 0 = j := (Finset.mem_filter.mp hf₂).2
      exact Function.Embedding.ext fun i => by
        cases i using Fin.cases with
        | zero => rw [h1, h2]
        | succ r => exact congrFun (congrArg DFunLike.coe heq) r
    · intro g hg
      have hg_im : Finset.univ.image g = S.erase j := (Finset.mem_filter.mp hg).2
      have hnot : ∀ r : Fin d, g r ≠ j := fun r hr => by
        have hm : j ∈ Finset.univ.image g := hr ▸ Finset.mem_image_of_mem g (Finset.mem_univ r)
        rw [hg_im] at hm; exact (Finset.mem_erase.mp hm).1 rfl
      let f : Fin (d + 1) ↪ Fin n :=
        ⟨Fin.cases j g, fun a b hab => by
          cases a using Fin.cases <;> cases b using Fin.cases
          · rfl
          · exact absurd hab.symm (hnot _)
          · exact absurd hab (hnot _)
          · exact congrArg Fin.succ (g.injective hab)⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, by ext r; rfl⟩
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨i, rfl⟩; cases i using Fin.cases with
        | zero => exact hj
        | succ r =>
          have hm : g r ∈ S.erase j := hg_im ▸ Finset.mem_image_of_mem g (Finset.mem_univ r)
          exact (Finset.mem_erase.mp hm).2
      · intro hy
        by_cases hyj : y = j
        · exact ⟨0, hyj.symm⟩
        · have hm : y ∈ Finset.univ.image g := hg_im.symm ▸ Finset.mem_erase.mpr ⟨hyj, hy⟩
          rcases Finset.mem_image.mp hm with ⟨r, _, rfl⟩
          exact ⟨r.succ, rfl⟩
    · intro f hf
      have hf0 : f 0 = j := (Finset.mem_filter.mp hf).2
      rw [Fin.prod_univ_succ, hf0]; rfl

/-- **Exact Derivative Formula for `elemSymm n d`:**
`iterDirDeriv (List.ofFn v) (elemSymm n d) x = injProdSum v` for ALL `n, d, v, x`! -/
lemma iterDirDeriv_elemSymm_eq_injProdSum {n d : ℕ} (v : Fin d → Fin n → F2) (x : Fin n → F2) :
    iterDirDeriv (List.ofFn v) (elemSymm n d) x = injProdSum v := by
  unfold elemSymm
  rw [iterDirDeriv_sum]
  have h1 : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      iterDirDeriv (List.ofFn v) (fun y => ∏ i ∈ S, y i) x) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∑ f ∈ (Finset.univ.filter fun f : Fin d ↪ Fin n => Finset.univ.image f = S),
          ∏ r : Fin d, v r (f r) :=
    Finset.sum_congr rfl fun S hS =>
      iterDirDeriv_monom_eq_injSum d S (Finset.mem_powersetCard.mp hS).2 v x
  dsimp only
  rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin n)).powersetCard d)
    (g := fun f : Fin d ↪ Fin n => Finset.univ.image f)
    (f := fun f : Fin d ↪ Fin n => ∏ r : Fin d, v r (f r)) (by
      intro f _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]⟩)

/-- **6-Line Pfaffian Recurrence Over `𝔽₂` (`injProdSum_even_pfaffian_recurrence`):**
When every `v r` lies in `1^⊥` (`∑ i, v r i = 0`), `injProdSum v` satisfies the exact Pfaffian
expansion along row `0` (all triple-collision remainders cancel in pairs mod 2!). -/
private lemma injProdSum_even_pfaffian_recurrence {n m : ℕ}
    (v : Fin (2 * m + 2) → Fin n → F2) (hv0 : ∑ i : Fin n, v 0 i = 0) :
    injProdSum v =
      ∑ s : Fin (2 * m + 1),
        f2Dot (v 0) (v s.succ) * injProdSum (fun r : Fin (2 * m) => v (s.succAbove r).succ) := by
  -- Step 1: Split `f : Fin (2m+2) ↪ Fin n` into `g = f ∘ Fin.succ` and `i = f 0 ∉ im(g)`,
  -- then use `∑_{i ∉ im(g)} v 0 i = ∑_{i ∈ im(g)} v 0 i = ∑_s v 0 (g s)` (since `v 0 ∈ 1^⊥`)!
  have hstep1 : injProdSum v =
      ∑ s : Fin (2 * m + 1),
        ∑ g : Fin (2 * m + 1) ↪ Fin n,
          v 0 (g s) * ∏ r : Fin (2 * m + 1), v r.succ (g r) := by
    unfold injProdSum
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (2 * m + 2) ↪ Fin n))
      (fun f => Function.Embedding.trans ⟨Fin.succ, Fin.succ_injective _⟩ f)]
    have hfib : ∀ g : Fin (2 * m + 1) ↪ Fin n,
        (∑ f ∈ Finset.univ.filter (fun f : Fin (2 * m + 2) ↪ Fin n =>
            Function.Embedding.trans ⟨Fin.succ, Fin.succ_injective _⟩ f = g),
          ∏ r : Fin (2 * m + 2), v r (f r)) =
        (∑ s : Fin (2 * m + 1), v 0 (g s)) * ∏ r : Fin (2 * m + 1), v r.succ (g r) := by
      intro g
      have hbij : (∑ f ∈ Finset.univ.filter (fun f : Fin (2 * m + 2) ↪ Fin n =>
            Function.Embedding.trans ⟨Fin.succ, Fin.succ_injective _⟩ f = g),
          ∏ r : Fin (2 * m + 2), v r (f r)) =
          ∑ i ∈ Finset.univ \ Finset.univ.image g,
            v 0 i * ∏ r : Fin (2 * m + 1), v r.succ (g r) := by
        refine Finset.sum_bij (fun f _ => f 0) ?_ ?_ ?_ ?_
        · intro f hf
          have hfg := (Finset.mem_filter.mp hf).2
          rw [Finset.mem_sdiff, Finset.mem_image]
          refine ⟨Finset.mem_univ _, ?_⟩
          rintro ⟨r, _, hr⟩
          have hfr : f r.succ = g r := congrFun (congrArg DFunLike.coe hfg) r
          exact Fin.succ_ne_zero r (f.injective (hfr.trans hr))
        · intro f₁ hf₁ f₂ hf₂ heq
          have h1 := (Finset.mem_filter.mp hf₁).2
          have h2 := (Finset.mem_filter.mp hf₂).2
          exact Function.Embedding.ext fun r => by
            cases r using Fin.cases with
            | zero => exact heq
            | succ r =>
              exact (congrFun (congrArg DFunLike.coe h1) r).trans
                (congrFun (congrArg DFunLike.coe h2) r).symm
        · intro i hi
          have hni : ∀ r : Fin (2 * m + 1), g r ≠ i := fun r hr =>
            (Finset.mem_sdiff.mp hi).2 (hr ▸ Finset.mem_image_of_mem g (Finset.mem_univ r))
          let f : Fin (2 * m + 2) ↪ Fin n :=
            ⟨Fin.cases i g, fun a b hab => by
              cases a using Fin.cases <;> cases b using Fin.cases
              · rfl
              · exact absurd hab.symm (hni _)
              · exact absurd hab (hni _)
              · exact congrArg Fin.succ (g.injective hab)⟩
          exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext r; rfl⟩, rfl⟩
        · intro f hf
          have hfg := (Finset.mem_filter.mp hf).2
          rw [Fin.prod_univ_succ]; congr 1
          exact Finset.prod_congr rfl fun r _ => by rw [← congrFun (congrArg DFunLike.coe hfg) r]; rfl
      rw [hbij, ← Finset.sum_mul]
      congr 1
      have hcomp : (∑ i ∈ Finset.univ \ Finset.univ.image g, v 0 i) +
          (∑ i ∈ Finset.univ.image g, v 0 i) = 0 := by
        rw [Finset.sum_sdiff (Finset.subset_univ _), hv0]
      have hEq : (∑ i ∈ Finset.univ \ Finset.univ.image g, v 0 i) =
          ∑ i ∈ Finset.univ.image g, v 0 i := by
        have := congrArg (· + ∑ i ∈ Finset.univ.image g, v 0 i) hcomp
        rw [add_assoc, f2_add_self, add_zero, zero_add] at this
        exact this
      rw [hEq, Finset.sum_image (fun a _ b _ h => g.injective h)]
    have hfull : (∑ g : Fin (2 * m + 1) ↪ Fin n,
        ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * m + 2) ↪ Fin n =>
            Function.Embedding.trans ⟨Fin.succ, Fin.succ_injective _⟩ f = g),
          ∏ r : Fin (2 * m + 2), v r (f r)) =
        ∑ g : Fin (2 * m + 1) ↪ Fin n,
          (∑ s : Fin (2 * m + 1), v 0 (g s)) * ∏ r : Fin (2 * m + 1), v r.succ (g r) :=
      Finset.sum_congr rfl fun g _ => hfib g
    rw [hfull]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  -- Step 2: For each `s`, split `g` into `h = g ∘ s.succAbove` and `j = g s ∉ im(h)`!
  let remTerm (s u : Fin (2 * m + 1)) : F2 :=
    ∑ h' : {k : Fin (2 * m + 1) // k ≠ s ∧ k ≠ u} ↪ Fin n,
      (∑ x ∈ Finset.univ \ Finset.univ.image h', v 0 x * v s.succ x * v u.succ x) *
        ∏ k : {k : Fin (2 * m + 1) // k ≠ s ∧ k ≠ u}, v k.1.succ (h' k)
  have hstep2 : ∀ s : Fin (2 * m + 1),
      (∑ g : Fin (2 * m + 1) ↪ Fin n, v 0 (g s) * ∏ r : Fin (2 * m + 1), v r.succ (g r)) =
      f2Dot (v 0) (v s.succ) * injProdSum (fun r : Fin (2 * m) => v (s.succAbove r).succ) +
      ∑ u ∈ Finset.univ.erase s, remTerm s u := by
    intro s
    -- Fiberwise by `h = g ∘ s.succAbove`:
    have hfib : ∀ h : Fin (2 * m) ↪ Fin n,
        (∑ g ∈ Finset.univ.filter (fun g : Fin (2 * m + 1) ↪ Fin n => (Fin.succAboveEmb s).trans g = h),
          v 0 (g s) * ∏ r : Fin (2 * m + 1), v r.succ (g r)) =
        (f2Dot (v 0) (v s.succ) + ∑ r : Fin (2 * m), v 0 (h r) * v s.succ (h r)) *
          ∏ r : Fin (2 * m), v (s.succAbove r).succ (h r) := by
      intro h
      have hbij : (∑ g ∈ Finset.univ.filter (fun g : Fin (2 * m + 1) ↪ Fin n => (Fin.succAboveEmb s).trans g = h),
            v 0 (g s) * ∏ r : Fin (2 * m + 1), v r.succ (g r)) =
          ∑ j ∈ Finset.univ \ Finset.univ.image h,
            (v 0 j * v s.succ j) * ∏ r : Fin (2 * m), v (s.succAbove r).succ (h r) := by
        refine Finset.sum_bij (fun g _ => g s) ?_ ?_ ?_ ?_
        · intro g hg
          have hgh := (Finset.mem_filter.mp hg).2
          rw [Finset.mem_sdiff, Finset.mem_image]
          refine ⟨Finset.mem_univ _, ?_⟩
          rintro ⟨r, _, hr⟩
          have hgr : g (s.succAbove r) = h r := congrFun (congrArg DFunLike.coe hgh) r
          exact Fin.succAbove_ne s r (g.injective (hgr.trans hr))
        · intro g₁ hg₁ g₂ hg₂ heq
          have h1 := (Finset.mem_filter.mp hg₁).2
          have h2 := (Finset.mem_filter.mp hg₂).2
          exact Function.Embedding.ext fun r => by
            by_cases hrs : r = s
            · rw [hrs, heq]
            · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hrs
              exact (congrFun (congrArg DFunLike.coe h1) q).trans
                (congrFun (congrArg DFunLike.coe h2) q).symm
        · intro j hj
          have hnj : ∀ q : Fin (2 * m), h q ≠ j := fun q hq =>
            (Finset.mem_sdiff.mp hj).2 (hq ▸ Finset.mem_image_of_mem h (Finset.mem_univ q))
          let g : Fin (2 * m + 1) ↪ Fin n :=
            ⟨Fin.insertNth s j h, fun a b hab => by
              by_cases ha : a = s
              · by_cases hb : b = s
                · exact ha.trans hb.symm
                · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hb
                  rw [ha, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
                  exact absurd hab.symm (hnj q)
              · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq ha
                by_cases hb : b = s
                · rw [hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
                  exact absurd hab (hnj p)
                · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hb
                  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hab
                  exact congrArg s.succAbove (h.injective hab)⟩
          refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.insertNth_apply_same (α := fun _ => Fin n) s j h⟩
          exact Function.Embedding.ext fun q => Fin.insertNth_apply_succAbove (α := fun _ => Fin n) s j h q
        · intro g hg
          have hgh := (Finset.mem_filter.mp hg).2
          rw [Fin.prod_univ_succAbove _ s, ← mul_assoc]
          congr 1
          exact Finset.prod_congr rfl fun r _ => by rw [← congrFun (congrArg DFunLike.coe hgh) r]; rfl
      rw [hbij, ← Finset.sum_mul]
      congr 1
      have hcomp : (∑ j ∈ Finset.univ \ Finset.univ.image h, v 0 j * v s.succ j) +
          (∑ j ∈ Finset.univ.image h, v 0 j * v s.succ j) = f2Dot (v 0) (v s.succ) := by
        rw [Finset.sum_sdiff (Finset.subset_univ _)]; rfl
      have hEq : (∑ j ∈ Finset.univ \ Finset.univ.image h, v 0 j * v s.succ j) =
          f2Dot (v 0) (v s.succ) + ∑ j ∈ Finset.univ.image h, v 0 j * v s.succ j := by
        have := congrArg (· + ∑ j ∈ Finset.univ.image h, v 0 j * v s.succ j) hcomp
        rw [add_assoc, f2_add_self, add_zero] at this
        exact this
      rw [hEq, Finset.sum_image (fun a _ b _ heq => h.injective heq)]
    -- Sum over `h : Fin (2m) ↪ Fin n`:
    have hsplit_all : (∑ g : Fin (2 * m + 1) ↪ Fin n, v 0 (g s) * ∏ r : Fin (2 * m + 1), v r.succ (g r)) =
        ∑ h : Fin (2 * m) ↪ Fin n,
          (f2Dot (v 0) (v s.succ) + ∑ r : Fin (2 * m), v 0 (h r) * v s.succ (h r)) *
            ∏ r : Fin (2 * m), v (s.succAbove r).succ (h r) := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (2 * m + 1) ↪ Fin n))
        (fun g => (Fin.succAboveEmb s).trans g)]
      exact Finset.sum_congr rfl fun h _ => hfib h
    rw [hsplit_all]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    -- Identify the second sum with `∑ u ∈ univ.erase s, remTerm s u`!
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_bij (fun r _ => s.succAbove r) (fun r _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne s r, Finset.mem_univ _⟩)
      (fun r₁ _ r₂ _ h => Fin.succAbove_right_injective h)
      (fun u hu => by obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hu).1; exact ⟨r, Finset.mem_univ _, rfl⟩)
      fun r _ => ?_
    set u := s.succAbove r
    -- Bijection between `h : Fin (2m) ↪ Fin n` and `(h' : {k // k ≠ s ∧ k ≠ u} ↪ Fin n, x ∉ im(h'))`!
    let eIdx : {k : Fin (2 * m + 1) // k ≠ s ∧ k ≠ u} ≃ {q : Fin (2 * m) // q ≠ r} :=
      { toFun := fun k =>
          ⟨(Fin.exists_succAbove_eq k.2.1).choose, fun hqr =>
            k.2.2 ((Fin.exists_succAbove_eq k.2.1).choose_spec.symm.trans (congrArg s.succAbove hqr))⟩
        invFun := fun q => ⟨s.succAbove q.1, Fin.succAbove_ne s q.1, fun h => q.2 (Fin.succAbove_right_injective h)⟩
        left_inv := fun k => Subtype.ext (Fin.exists_succAbove_eq k.2.1).choose_spec
        right_inv := fun q => Subtype.ext (Fin.succAbove_right_injective (Fin.exists_succAbove_eq (Fin.succAbove_ne s q.1)).choose_spec) }
    let toEmb (h : Fin (2 * m) ↪ Fin n) : {k : Fin (2 * m + 1) // k ≠ s ∧ k ≠ u} ↪ Fin n :=
      ⟨fun k => h (eIdx k).1, fun a b hab => eIdx.injective (Subtype.ext (h.injective hab))⟩
    dsimp only [remTerm]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (2 * m) ↪ Fin n)) toEmb]
    have hfib2 : ∀ h' : {k : Fin (2 * m + 1) // k ≠ s ∧ k ≠ u} ↪ Fin n,
        (∑ h ∈ Finset.univ.filter (fun h : Fin (2 * m) ↪ Fin n => toEmb h = h'),
          v 0 (h r) * v s.succ (h r) * ∏ t : Fin (2 * m), v (s.succAbove t).succ (h t)) =
        (∑ x ∈ Finset.univ \ Finset.univ.image h', v 0 x * v s.succ x * v u.succ x) *
          ∏ k : {k : Fin (2 * m + 1) // k ≠ s ∧ k ≠ u}, v k.1.succ (h' k) := by
      intro h'
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun h _ => h r) ?_ ?_ ?_ ?_
      · intro h hh
        have heq := (Finset.mem_filter.mp hh).2
        rw [Finset.mem_sdiff, Finset.mem_image]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨k, _, hk⟩
        have hkh : h (eIdx k).1 = h' k := congrFun (congrArg DFunLike.coe heq) k
        exact (eIdx k).2 (h.injective (hkh.trans hk))
      · intro h₁ hh₁ h₂ hh₂ hreq
        have h1 := (Finset.mem_filter.mp hh₁).2
        have h2 := (Finset.mem_filter.mp hh₂).2
        ext q; by_cases hqr : q = r
        · rw [hqr, hreq]
        · let k := eIdx.symm ⟨q, hqr⟩
          have hk1 : h₁ (eIdx k).1 = h' k := congrFun (congrArg DFunLike.coe h1) k
          have hk2 : h₂ (eIdx k).1 = h' k := congrFun (congrArg DFunLike.coe h2) k
          have hkq : (eIdx k).1 = q := congrArg Subtype.val (eIdx.apply_symm_apply ⟨q, hqr⟩)
          rw [← hkq, hk1, hk2]
      · intro x hx
        have hnx : ∀ k, h' k ≠ x := fun k hk =>
          (Finset.mem_sdiff.mp hx).2 (hk ▸ Finset.mem_image_of_mem h' (Finset.mem_univ k))
        let hfun : Fin (2 * m) → Fin n := fun q =>
          if hqr : q = r then x else h' (eIdx.symm ⟨q, hqr⟩)
        have hinj : Function.Injective hfun := by
          intro a b hab
          dsimp only [hfun] at hab
          split_ifs at hab with ha hb hb
          · rw [ha, hb]
          · exact absurd hab.symm (hnx _)
          · exact absurd hab (hnx _)
          · exact congrArg Subtype.val (eIdx.symm.injective (h'.injective hab))
        refine ⟨⟨hfun, hinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hfun]⟩
        ext k
        simp only [toEmb, Function.Embedding.coeFn_mk, hfun, dif_neg (eIdx k).2, eIdx.symm_apply_apply]
      · intro h hh
        have heq := (Finset.mem_filter.mp hh).2
        have hprod : (∏ t : Fin (2 * m), v (s.succAbove t).succ (h t)) =
            v u.succ (h r) * ∏ k : {k : Fin (2 * m + 1) // k ≠ s ∧ k ≠ u}, v k.1.succ (h' k) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
          congr 1
          refine Finset.prod_bij (fun t ht => eIdx.symm ⟨t, (Finset.mem_erase.mp ht).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hab => congrArg Subtype.val (eIdx.symm.injective hab))
            (fun k _ => ⟨(eIdx k).1, Finset.mem_erase.mpr ⟨(eIdx k).2, Finset.mem_univ _⟩,
              eIdx.symm_apply_apply k⟩)
            fun t ht => ?_
          have h1 : (eIdx.symm ⟨t, (Finset.mem_erase.mp ht).1⟩).1 = s.succAbove t := rfl
          have h2 : h' (eIdx.symm ⟨t, (Finset.mem_erase.mp ht).1⟩) = h t := by
            have := congrFun (congrArg DFunLike.coe heq) (eIdx.symm ⟨t, (Finset.mem_erase.mp ht).1⟩)
            rw [← this]; change h (eIdx (eIdx.symm ⟨t, _⟩)).1 = h t; rw [eIdx.apply_symm_apply]
          rw [h1, h2]
        rw [hprod]; ring
    exact Finset.sum_congr rfl fun h' _ => hfib2 h'
  -- Step 3: `remTerm s u = remTerm u s`, so `∑_{s ≠ u} remTerm s u = 0` over `𝔽₂`!
  have hrem_symm : ∀ s u : Fin (2 * m + 1), remTerm s u = remTerm u s := by
    intro s u
    let swap : {k : Fin (2 * m + 1) // k ≠ s ∧ k ≠ u} ≃ {k : Fin (2 * m + 1) // k ≠ u ∧ k ≠ s} :=
      { toFun := fun k => ⟨k.1, k.2.2, k.2.1⟩
        invFun := fun k => ⟨k.1, k.2.2, k.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    dsimp only [remTerm]
    refine Finset.sum_bij (fun h' _ => swap.symm.toEmbedding.trans h')
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Function.Embedding.ext fun k =>
        congrFun (congrArg DFunLike.coe hab) (swap k))
      (fun h' _ => ⟨swap.toEmbedding.trans h', Finset.mem_univ _, by ext k; rfl⟩)
      fun h' _ => ?_
    have him : Finset.univ.image (swap.symm.toEmbedding.trans h') = Finset.univ.image h' := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply]
      exact ⟨fun ⟨k, hk⟩ => ⟨swap.symm k, hk⟩, fun ⟨k, hk⟩ => ⟨swap k, by simpa using hk⟩⟩
    rw [him]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by ring
    · exact (Equiv.prod_comp swap.symm (fun k => v k.1.succ (h' k))).symm
  have hrem_zero : (∑ s : Fin (2 * m + 1), ∑ u ∈ Finset.univ.erase s, remTerm s u) = 0 := by
    have hprod_sum : (∑ s : Fin (2 * m + 1), ∑ u ∈ Finset.univ.erase s, remTerm s u) =
        ∑ p ∈ (Finset.univ : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))).filter (fun p => p.1 ≠ p.2),
          remTerm p.1 p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp [eq_comm]
    rw [hprod_sum]
    have hpart : ((Finset.univ : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))).filter (fun p => p.1 ≠ p.2)) =
        (Finset.univ.filter (fun p => p.1 < p.2)) ∪ (Finset.univ.filter (fun p => p.2 < p.1)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => p.1 < p.2)
        (Finset.univ.filter fun p => p.2 < p.1) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hpart, Finset.sum_union hdisj]
    have hswap_eq : (∑ p ∈ Finset.univ.filter (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => p.2 < p.1),
        remTerm p.1 p.2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => p.1 < p.2),
          remTerm p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun a _ b _ h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp at h; rw [h.1, h.2])
        (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
        fun p _ => hrem_symm p.1 p.2
    rw [hswap_eq, f2_add_self]
  rw [hstep1]
  have hcomb : (∑ s : Fin (2 * m + 1), ∑ g : Fin (2 * m + 1) ↪ Fin n,
      v 0 (g s) * ∏ r : Fin (2 * m + 1), v r.succ (g r)) =
      (∑ s : Fin (2 * m + 1), f2Dot (v 0) (v s.succ) * injProdSum (fun r : Fin (2 * m) => v (s.succAbove r).succ)) +
      (∑ s : Fin (2 * m + 1), ∑ u ∈ Finset.univ.erase s, remTerm s u) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hstep2 s
  rw [hcomb, hrem_zero, add_zero]

/-- **HEADLINE 6-LINE PFAFFIAN IDENTITY FOR `elemSymm n (2m)` (`iterDirDeriv_elemSymm_eq_pfaffianMod2`):**
For EVERY `n, m : ℕ`, EVERY `2m`-tuple `v : Fin (2 * m) → Fin n → F2` lying in `1^⊥`
(`∀ r, ∑ i, v r i = 0`), and EVERY basepoint `x : Fin n → F2`:
  **`iterDirDeriv (List.ofFn v) (elemSymm n (2 * m)) x = pfaffianMod2 (fun r t => f2Dot (v r) (v t))`**! -/
theorem iterDirDeriv_elemSymm_eq_pfaffianMod2 {n : ℕ} :
    ∀ (m : ℕ) (v : Fin (2 * m) → Fin n → F2) (_hv : ∀ r, ∑ i : Fin n, v r i = 0) (x : Fin n → F2),
      iterDirDeriv (List.ofFn v) (elemSymm n (2 * m)) x =
        pfaffianMod2 (fun r t => f2Dot (v r) (v t)) := by
  intro m
  induction m with
  | zero =>
    intro v _ x
    rw [iterDirDeriv_elemSymm_eq_injProdSum]
    simp [injProdSum, pfaffianMod2]
  | succ m ih =>
    intro v hv x
    rw [iterDirDeriv_elemSymm_eq_injProdSum, injProdSum_even_pfaffian_recurrence v (hv 0)]
    unfold pfaffianMod2
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [← iterDirDeriv_elemSymm_eq_injProdSum _ x]
    exact ih (fun r => v (s.succAbove r).succ) (fun r => hv (s.succAbove r).succ) x

/-- Evaluating `pfaffianMod2` on a canonical symplectic basis `(u_0, w_0, ..., u_{m-1}, w_{m-1})` gives `1`! -/
private lemma pfaffianMod2_symplectic_eq_one :
    ∀ (m : ℕ) (u w : Fin m → Fin n → F2)
      (_huu : ∀ a b, f2Dot (u a) (u b) = 0)
      (_hww : ∀ a b, f2Dot (w a) (w b) = 0)
      (_huw : ∀ a b, f2Dot (u a) (w b) = if a = b then 1 else 0),
      let v : Fin (2 * m) → Fin n → F2 := fun r =>
        if r.val % 2 = 0 then u ⟨r.val / 2, by omega⟩ else w ⟨r.val / 2, by omega⟩
      pfaffianMod2 (fun r t => f2Dot (v r) (v t)) = 1 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _; rfl
  | succ m ih =>
    intro u w huu hww huw v
    unfold pfaffianMod2
    have hv0 : v 0 = u 0 := by dsimp only [v]; simp
    have hv1 : v (Fin.succ (0 : Fin (2 * m + 1))) = w 0 := by
      dsimp only [v]
      split_ifs with h
      · exfalso; simp at h
      · congr 1; apply Fin.ext; simp only [Fin.val_succ, Fin.val_zero, zero_add]
    have hdot_symm : ∀ a b : Fin n → F2, f2Dot a b = f2Dot b a := fun a b =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hterm_zero : ∀ s : Fin (2 * m + 1), s ≠ 0 → f2Dot (v 0) (v s.succ) = 0 := by
      intro s hs
      rw [hv0]; dsimp only [v]
      split_ifs with hev
      · exact huu 0 _
      · rw [huw 0 _, if_neg]
        intro h0
        have hval : s.succ.val = s.val + 1 := Fin.val_succ s
        have hdiv : s.succ.val / 2 = 0 := (congrArg Fin.val h0).symm
        have hs0 : s.val = 0 := by omega
        exact hs (Fin.ext hs0)
    rw [Finset.sum_eq_single (0 : Fin (2 * m + 1)) (fun s _ hs => by dsimp only; rw [hterm_zero s hs, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    dsimp only
    rw [hv0, hv1, huw 0 0, if_pos rfl, one_mul]
    have hshift : (fun r t : Fin (2 * m) =>
        f2Dot (v ((0 : Fin (2 * m + 1)).succAbove r).succ) (v ((0 : Fin (2 * m + 1)).succAbove t).succ)) =
        (fun r t : Fin (2 * m) =>
          f2Dot (if r.val % 2 = 0 then u ⟨(r.val / 2) + 1, by omega⟩ else w ⟨(r.val / 2) + 1, by omega⟩)
                (if t.val % 2 = 0 then u ⟨(t.val / 2) + 1, by omega⟩ else w ⟨(t.val / 2) + 1, by omega⟩)) := by
      funext r t
      have hidx : ∀ q : Fin (2 * m),
          v ((0 : Fin (2 * m + 1)).succAbove q).succ =
          if q.val % 2 = 0 then u ⟨(q.val / 2) + 1, by omega⟩ else w ⟨(q.val / 2) + 1, by omega⟩ := by
        intro q
        have hval : (((0 : Fin (2 * m + 1)).succAbove q).succ).val = q.val + 2 := by simp
        dsimp only [v]
        split_ifs with h1 h2 h2
        · congr 1; apply Fin.ext; dsimp only; omega
        · omega
        · omega
        · congr 1; apply Fin.ext; dsimp only; omega
      rw [hidx r, hidx t]
    rw [hshift]
    exact ih (fun a => u a.succ) (fun a => w a.succ)
      (fun a b => huu a.succ b.succ) (fun a b => hww a.succ b.succ)
      (fun a b => by rw [huw a.succ b.succ]; simp [Fin.succ_inj])

/-- Orthogonal complement of a subspace `V₀ ≤ Fin n → F2` under `f2Dot`. -/
private def dotPerp {n : ℕ} (V₀ : Submodule F2 (Fin n → F2)) : Submodule F2 (Fin n → F2) where
  carrier := {y | ∀ x ∈ V₀, f2Dot x y = 0}
  add_mem' := fun {a b} ha hb x hx => by
    have : f2Dot x (a + b) = f2Dot x a + f2Dot x b := by
      simp only [f2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [this, ha x hx, hb x hx, add_zero]
  zero_mem' := fun x _ => by simp [f2Dot]
  smul_mem' := fun c {a} ha x hx => by
    have : f2Dot x (c • a) = c * f2Dot x a := by
      simp only [f2Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ha x hx, mul_zero]

private lemma finrank_dotPerp_add_eq {n : ℕ} (V₀ : Submodule F2 (Fin n → F2)) :
    Module.finrank F2 (dotPerp V₀) + Module.finrank F2 V₀ = n := by
  let Φ : (Fin n → F2) →ₗ[F2] (V₀ →ₗ[F2] F2) :=
    { toFun := fun y =>
        { toFun := fun x => f2Dot x.1 y
          map_add' := fun a b => by simp only [f2Dot, Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c a => by
            simp only [f2Dot, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun y₁ y₂ => by
        ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, f2Dot, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, f2Dot, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hker : LinearMap.ker Φ = dotPerp V₀ := by
    ext y; simp only [LinearMap.mem_ker, dotPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply]
    exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.1 x.2⟩
  have hsurj : Function.Surjective Φ := by
    intro ψ
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl V₀
    let e := Submodule.prodEquivOfIsCompl V₀ W hW
    let ψext : (Fin n → F2) →ₗ[F2] F2 := ψ.comp ((LinearMap.fst F2 V₀ W).comp e.symm.toLinearMap)
    refine ⟨fun i => ψext (Pi.single i 1), ?_⟩
    ext x
    change f2Dot x.1 (fun i => ψext (Pi.single i 1)) = ψ x
    have hdecomp : x.1 = ∑ i : Fin n, x.1 i • Pi.single i (1 : F2) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hmap : ψext x.1 = f2Dot x.1 (fun i => ψext (Pi.single i 1)) := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]; simp only [map_smul, smul_eq_mul, f2Dot]
    rw [← hmap]
    have hx_eq : e.symm x.1 = (x, 0) := by
      apply e.injective; rw [e.apply_symm_apply]; simp [e]
    simp only [ψext, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx_eq, LinearMap.fst_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
    Module.finrank_fin_fun] at hrank
  omega

/-- **Dickson / Darboux Symplectic Normal Form on Alternating Subspaces `(V₀, f2Dot)`:**
For EVERY subspace `V₀ ≤ Fin n → F2` contained in `1^⊥` (`∀ x ∈ V₀, f2Dot x x = 0`), there exist
`r` symplectically paired vectors `(u_k, w_k)` in `V₀` with `2 * r + finrank (V₀ ⊓ dotPerp V₀) = finrank V₀`! -/
private lemma exists_symplectic_pairs_in_alt_subspace {n : ℕ} :
    ∀ (k : ℕ) (V₀ : Submodule F2 (Fin n → F2)),
      Module.finrank F2 V₀ = k →
      (∀ x ∈ V₀, f2Dot x x = 0) →
      ∃ (r : ℕ) (u w : Fin r → Fin n → F2),
        2 * r + Module.finrank F2 ↥(V₀ ⊓ dotPerp V₀) = k ∧
        (∀ a, u a ∈ V₀) ∧ (∀ a, w a ∈ V₀) ∧
        (∀ a b, f2Dot (u a) (u b) = 0) ∧
        (∀ a b, f2Dot (w a) (w b) = 0) ∧
        (∀ a b, f2Dot (u a) (w b) = if a = b then 1 else 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V₀ hk halt
    have hdot_symm : ∀ a b : Fin n → F2, f2Dot a b = f2Dot b a := fun a b =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hdot_add_r : ∀ a b c : Fin n → F2, f2Dot a (b + c) = f2Dot a b + f2Dot a c := fun a b c => by
      simp only [f2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hdot_smul_r : ∀ a : Fin n → F2, ∀ c : F2, ∀ b : Fin n → F2, f2Dot a (c • b) = c * f2Dot a b := fun a c b => by
      simp only [f2Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    by_cases htriv : ∀ x ∈ V₀, ∀ y ∈ V₀, f2Dot x y = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, ?_, fun a => a.elim0, fun a => a.elim0,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
      have hle : V₀ ≤ dotPerp V₀ := fun y hy x hx => htriv x hx y hy
      rw [inf_eq_left.mpr hle, hk]; omega
    · push Not at htriv
      rcases htriv with ⟨u₀, hu₀, w₀, hw₀, hne⟩
      have huw1 : f2Dot u₀ w₀ = 1 := (f2_eq_zero_or_one _).resolve_left hne
      have hwu1 : f2Dot w₀ u₀ = 1 := by rw [hdot_symm, huw1]
      have huu0 : f2Dot u₀ u₀ = 0 := halt u₀ hu₀
      have hww0 : f2Dot w₀ w₀ = 0 := halt w₀ hw₀
      let P : Submodule F2 (Fin n → F2) := Submodule.span F2 {u₀, w₀}
      let V₀' : Submodule F2 (Fin n → F2) := V₀ ⊓ dotPerp P
      have hP_le : P ≤ V₀ := Submodule.span_le.mpr (Set.pair_subset hu₀ hw₀)
      have hV'_le : V₀' ≤ V₀ := inf_le_left
      have hV'_orth : ∀ z ∈ V₀', f2Dot u₀ z = 0 ∧ f2Dot w₀ z = 0 := fun z hz =>
        ⟨hz.2 u₀ (Submodule.subset_span (Set.mem_insert u₀ {w₀})),
         hz.2 w₀ (Submodule.subset_span (Set.mem_insert_of_mem u₀ rfl))⟩
      have hsup : V₀' ⊔ P = V₀ := by
        apply le_antisymm (sup_le hV'_le hP_le)
        intro x hx
        let x' : Fin n → F2 := x + f2Dot w₀ x • u₀ + f2Dot u₀ x • w₀
        have hx'_in : x' ∈ V₀' := by
          refine ⟨V₀.add_mem (V₀.add_mem hx (V₀.smul_mem _ hu₀)) (V₀.smul_mem _ hw₀), ?_⟩
          intro y hy
          refine Submodule.span_induction ?_ (by simp [f2Dot]) ?_ ?_ hy
          · rintro z (rfl | rfl)
            · simp only [x', hdot_add_r, hdot_smul_r, huu0, huw1, mul_zero, mul_one, add_zero, f2_add_self]
            · simp only [x', hdot_add_r, hdot_smul_r, hwu1, hww0, mul_one, mul_zero, add_zero, f2_add_self]
          · intro a b _ _ ha hb
            rw [hdot_symm, hdot_add_r, hdot_symm x' a, hdot_symm x' b, ha, hb, add_zero]
          · intro c a _ ha
            rw [hdot_symm, hdot_smul_r, hdot_symm x' a, ha, mul_zero]
        have hx_eq : x = x' + (f2Dot w₀ x • u₀ + f2Dot u₀ x • w₀) := by
          funext i; simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : f2Dot w₀ x * u₀ i + f2Dot w₀ x * u₀ i = 0 := f2_add_self _
          have h2 : f2Dot u₀ x * w₀ i + f2Dot u₀ x * w₀ i = 0 := f2_add_self _
          calc x i = x i + 0 + 0 := by ring
            _ = x i + (f2Dot w₀ x * u₀ i + f2Dot w₀ x * u₀ i) + (f2Dot u₀ x * w₀ i + f2Dot u₀ x * w₀ i) := by
                rw [h1, h2]
            _ = x i + f2Dot w₀ x * u₀ i + f2Dot u₀ x * w₀ i + (f2Dot w₀ x * u₀ i + f2Dot u₀ x * w₀ i) := by ring
        rw [hx_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hx'_in)
          (Submodule.mem_sup_right (P.add_mem (P.smul_mem _ (Submodule.subset_span (Set.mem_insert u₀ {w₀})))
            (P.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u₀ rfl)))))
      have hinf : V₀' ⊓ P = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z ⟨hz1, hz2⟩
        have hP_range : P = Submodule.span F2 (Set.range ![u₀, w₀]) := by
          dsimp only [P]; congr 1; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          tauto
        change z ∈ P at hz2
        rw [hP_range, Submodule.mem_span_range_iff_exists_fun] at hz2
        rcases hz2 with ⟨c, rfl⟩
        have hsum : (∑ t : Fin 2, c t • ![u₀, w₀] t) = c 0 • u₀ + c 1 • w₀ := by simp [Fin.sum_univ_two]
        rw [hsum] at hz1 ⊢
        have ho := hV'_orth _ hz1
        have hc1 : c 1 = 0 := by simpa [hdot_add_r, hdot_smul_r, huu0, huw1] using ho.1
        have hc0 : c 0 = 0 := by simpa [hdot_add_r, hdot_smul_r, hwu1, hww0] using ho.2
        rw [hc0, hc1]; simp
      have hP_dim : Module.finrank F2 P = 2 := by
        have hP_range : P = Submodule.span F2 (Set.range ![u₀, w₀]) := by
          dsimp only [P]; congr 1; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          tauto
        rw [hP_range]
        have hli : LinearIndependent F2 ![u₀, w₀] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have h0 : c 0 • u₀ + c 1 • w₀ = 0 := by simpa [Fin.sum_univ_two] using hc
          have h1 : f2Dot u₀ (c 0 • u₀ + c 1 • w₀) = 0 := by rw [h0]; simp [f2Dot]
          have h2 : f2Dot w₀ (c 0 • u₀ + c 1 • w₀) = 0 := by rw [h0]; simp [f2Dot]
          simp only [hdot_add_r, hdot_smul_r, huu0, huw1, hwu1, hww0, mul_zero, mul_one, zero_add, add_zero] at h1 h2
          intro t; fin_cases t <;> assumption
        rw [finrank_span_eq_card hli]; simp
      have hdim_drop : Module.finrank F2 V₀' + 2 = k := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq V₀' P
        rw [hsup, hinf, finrank_bot, add_zero, hP_dim, hk] at h; exact h.symm
      have hrad_eq : V₀' ⊓ dotPerp V₀' = V₀ ⊓ dotPerp V₀ := by
        ext z; constructor
        · rintro ⟨⟨hzV, hzP⟩, hzV'⟩
          refine ⟨hzV, fun x hx => ?_⟩
          rw [← hsup] at hx
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
          rw [hdot_symm, hdot_add_r, hdot_symm z a, hdot_symm z b, hzV' a ha, hzP b hb, add_zero]
        · rintro ⟨hzV, hzV0⟩
          exact ⟨⟨hzV, fun x hx => hzV0 x (hP_le hx)⟩, fun x hx => hzV0 x (hV'_le hx)⟩
      obtain ⟨r', u', w', hr', hu', hw', huu', hww', huw'⟩ :=
        ih (Module.finrank F2 V₀') (by omega) V₀' rfl (fun x hx => halt x (hV'_le hx))
      refine ⟨r' + 1, Fin.cons u₀ u', Fin.cons w₀ w', by rw [hrad_eq] at hr'; omega,
        Fin.cases hu₀ (fun a => hV'_le (hu' a)), Fin.cases hw₀ (fun a => hV'_le (hw' a)), ?_, ?_, ?_⟩
      · intro a b; cases a using Fin.cases <;> cases b using Fin.cases
        · exact huu0
        · exact (hV'_orth _ (hu' _)).1
        · rw [hdot_symm]; exact (hV'_orth _ (hu' _)).1
        · exact huu' _ _
      · intro a b; cases a using Fin.cases <;> cases b using Fin.cases
        · exact hww0
        · exact (hV'_orth _ (hw' _)).2
        · rw [hdot_symm]; exact (hV'_orth _ (hw' _)).2
        · exact hww' _ _
      · intro a b; cases a using Fin.cases <;> cases b using Fin.cases
        · simp [huw1]
        · simp [Ne.symm (Fin.succ_ne_zero _), (hV'_orth _ (hw' _)).1]
        · simp [Fin.succ_ne_zero, hdot_symm, (hV'_orth _ (hu' _)).2]
        · simp [huw' _ _, Fin.succ_inj]

/-- **HEADLINE 6-LINE PFAFFIAN + DICKSON CODIMENSION LOWER BOUND FOR `elemSymm n (2 * m)` (`elemSymm_even_affDegCodim_ge_half_sub`):**
For EVERY `n, m : ℕ` with `1 ≤ m` and `2 * m ≤ n`:
  **`n - 2 * m ≤ 2 * affDegCodim (elemSymm n (2 * m)) (2 * m)`**
(i.e. `affDegCodim (elemSymm n (2 * m)) (2 * m) ≥ ⌈(n - 2 * m) / 2⌉`, exact and unconditional!). -/
theorem elemSymm_even_affDegCodim_ge_half_sub {n m : ℕ} (hm : 1 ≤ m) (_hle : 2 * m ≤ n) :
    n - 2 * m ≤ 2 * affDegCodim (elemSymm n (2 * m)) (2 * m) := by
  classical
  have hspec : HasDegLtRestriction (elemSymm n (2 * m)) (2 * m)
      (affDegCodim (elemSymm n (2 * m)) (2 * m)) :=
    Nat.find_spec (hasDegLtRestriction_exists (elemSymm n (2 * m)) (2 * m))
  set c := affDegCodim (elemSymm n (2 * m)) (2 * m)
  rcases hspec with ⟨a, V, hdim, hpoly⟩
  rw [Module.finrank_fin_fun] at hdim
  let sumLin : (Fin n → F2) →ₗ[F2] F2 :=
    { toFun := fun x => ∑ i : Fin n, x i
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun s x => by simp [Finset.mul_sum] }
  let V₀ : Submodule F2 (Fin n → F2) := V ⊓ LinearMap.ker sumLin
  have hV_le_V0 : Module.finrank F2 V ≤ Module.finrank F2 V₀ + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker sumLin)
    have hker := AndXorCircuit.finrank_ker_add_one_ge sumLin
    rw [Module.finrank_fin_fun] at hker
    have hsup : Module.finrank F2 (V ⊔ LinearMap.ker sumLin : Submodule F2 (Fin n → F2)) ≤ n := by
      have := Submodule.finrank_le (V ⊔ LinearMap.ker sumLin)
      rwa [Module.finrank_fin_fun] at this
    change Module.finrank F2 (V ⊔ LinearMap.ker sumLin : Submodule F2 (Fin n → F2)) + Module.finrank F2 V₀ =
      Module.finrank F2 V + Module.finrank F2 (LinearMap.ker sumLin) at h1
    omega
  have halt : ∀ x ∈ V₀, f2Dot x x = 0 := fun x hx => by
    have hsum : ∑ i : Fin n, x i = 0 := hx.2
    have hsq : f2Dot x x = ∑ i : Fin n, x i := Finset.sum_congr rfl fun i _ => f2_mul_self (x i)
    rw [hsq, hsum]
  obtain ⟨r, u, w, hr, hu, hw, huu, hww, huw⟩ :=
    exists_symplectic_pairs_in_alt_subspace (Module.finrank F2 V₀) V₀ rfl halt
  have hrad_le : Module.finrank F2 ↥(V₀ ⊓ dotPerp V₀) ≤ Module.finrank F2 (dotPerp V₀) :=
    Submodule.finrank_mono inf_le_right
  have hperp := finrank_dotPerp_add_eq V₀
  have hr_lt_m : r < m := by
    by_contra hge; push Not at hge
    let u' : Fin m → Fin n → F2 := fun i => u ⟨i.val, lt_of_lt_of_le i.isLt hge⟩
    let w' : Fin m → Fin n → F2 := fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hge⟩
    let v : Fin (2 * m) → Fin n → F2 := fun t =>
      if t.val % 2 = 0 then u' ⟨t.val / 2, by omega⟩ else w' ⟨t.val / 2, by omega⟩
    have hv_V : ∀ t : Fin (2 * m), v t ∈ V := fun t => by
      dsimp only [v]; split_ifs
      · exact (hu _).1
      · exact (hw _).1
    have hv_sum0 : ∀ t : Fin (2 * m), ∑ i : Fin n, v t i = 0 := fun t => by
      dsimp only [v]; split_ifs
      · exact (hu _).2
      · exact (hw _).2
    have hpf1 : iterDirDeriv (List.ofFn v) (elemSymm n (2 * m)) a = 1 := by
      rw [iterDirDeriv_elemSymm_eq_pfaffianMod2 m v hv_sum0 a]
      exact pfaffianMod2_symplectic_eq_one m u' w'
        (fun i j => huu _ _) (fun i j => hww _ _)
        (fun i j => by rw [huw _ _]; simp [Fin.ext_iff])
    -- On `a + V`, `elemSymm n (2m)` has degree `≤ 2m - 1`, so `iterDirDeriv` along `v_t ∈ V` vanishes!
    let vV : Fin (2 * m) → V := fun t => ⟨v t, hv_V t⟩
    have hshift_deriv : ∀ (ls : List V) (y : V),
        iterDirDeriv ls (fun z : V => elemSymm n (2 * m) (a + z.val)) y =
          iterDirDeriv (ls.map Subtype.val) (elemSymm n (2 * m)) (a + y.val) := by
      intro ls; induction ls with
      | nil => intro y; rfl
      | cons l ls ih =>
        intro y; simp only [List.map_cons, iterDirDeriv, dirDeriv, ih]
        rw [Submodule.coe_add, add_assoc]
    have hpf0 : iterDirDeriv (List.ofFn v) (elemSymm n (2 * m)) a = 0 := by
      have hmap : (List.ofFn vV).map Subtype.val = List.ofFn v := by
        rw [List.map_ofFn]; rfl
      have h1 := hshift_deriv (List.ofFn vV) 0
      simp only [hmap, ZeroMemClass.coe_zero, add_zero] at h1
      rw [← h1]
      exact iterDirDeriv_isSumOfAffineProducts_eq_zero hpoly (List.ofFn vV) (by simp; omega) 0
    rw [hpf0] at hpf1; exact zero_ne_one hpf1
  omega

/-- Monotonicity of `affDegCodim` in the degree cap `r`: `r₁ ≤ r₂ → affDegCodim f r₂ ≤ affDegCodim f r₁`. -/
lemma affDegCodim_anti {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (f : V → F2) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    affDegCodim f r₂ ≤ affDegCodim f r₁ := by
  classical
  have hspec : HasDegLtRestriction f r₁ (affDegCodim f r₁) :=
    Nat.find_spec (hasDegLtRestriction_exists f r₁)
  rcases hspec with ⟨a, W, hdim, hpoly⟩
  exact Nat.find_min' (hasDegLtRestriction_exists f r₂) ⟨a, W, hdim, hpoly.mono (by omega)⟩

end Part2A_PfaffianTheorem

/-! ### Part 2B: Lucas Mod 2, Standard Full-Adder Tree DAG (`≤ n - 1` AND Gates, Depth `≤ k`), & Headline Separation -/

section Part2B_FullAdderTreeAndSeparation

/-- Hamming weight `∑_{i : Fin n} (x_i ? 1 : 0)` of a Boolean vector `x : Fin n → F2`. -/
def hammingWeight {n : ℕ} (x : Fin n → F2) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = 1).card

private lemma elemSymm_eq_choose_hammingWeight {n d : ℕ} (x : Fin n → F2) :
    elemSymm n d x = (((hammingWeight x).choose d : ℕ) : F2) := by
  set S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x i = 1
  unfold elemSymm
  have hterm : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      (∏ i ∈ T, x i) = if T ⊆ S then (1 : F2) else 0 := by
    intro T _
    split_ifs with hsub
    · exact Finset.prod_eq_one fun i hi => (Finset.mem_filter.mp (hsub hi)).2
    · rw [Finset.not_subset] at hsub
      rcases hsub with ⟨i, hiT, hiS⟩
      have hxi0 : x i = 0 := (f2_eq_zero_or_one (x i)).resolve_right (by
        simp [S] at hiS; exact hiS)
      exact Finset.prod_eq_zero hiT hxi0
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun T => T ⊆ S) =
      S.powersetCard d := by
    ext T; simp [Finset.mem_powersetCard, and_comm]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]; rfl

/-- **Lucas's Theorem Specialization Mod 2 (`choose_two_pow_mod2`):**
For EVERY `w, k : ℕ`: `((w.choose (2 ^ k) : ℕ) : F2) = ((w / 2 ^ k : ℕ) : F2)`. -/
private lemma choose_two_pow_mod2 (w k : ℕ) :
    ((w.choose (2 ^ k) : ℕ) : F2) = ((w / 2 ^ k : ℕ) : F2) := by
  have hpoly_pow2 : ∀ (k : ℕ), (1 + Polynomial.X : Polynomial F2) ^ (2 ^ k) = 1 + Polynomial.X ^ (2 ^ k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih]
      have hsq : ∀ p q : Polynomial F2, (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
        intro p q; rw [sq, sq, sq]
        have h2 : (2 : Polynomial F2) = 0 := by
          change ((2 : ℕ) : Polynomial F2) = 0
          rw [← Polynomial.C_eq_natCast, show ((2 : ℕ) : F2) = 0 by decide, map_zero]
        calc (p + q) * (p + q) = p * p + q * q + (2 : Polynomial F2) * (p * q) := by ring
          _ = p * p + q * q := by rw [h2, zero_mul, add_zero]
      rw [hsq, one_pow, ← pow_mul, mul_comm (2 ^ k) 2]
  set q := w / 2 ^ k
  set r := w % 2 ^ k
  have hr_lt : r < 2 ^ k := Nat.mod_lt w (Nat.two_pow_pos k)
  have hdiv : 2 ^ k * q + r = w := Nat.div_add_mod w (2 ^ k)
  have hLHS : ((1 + Polynomial.X : Polynomial F2) ^ w).coeff (2 ^ k) = ((w.choose (2 ^ k) : ℕ) : F2) := by
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
    simp_rw [one_pow, mul_one, Polynomial.coeff_X_pow_mul']
    by_cases hle : 2 ^ k ≤ w
    · rw [Finset.sum_eq_single (2 ^ k)]
      · simp
      · intro j _ hne
        split_ifs with hjle
        · rw [Polynomial.coeff_natCast_ite, if_neg (by omega)]; simp
        · rfl
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega : w < 2 ^ k), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < 2 ^ k := by have := Finset.mem_range.mp hj; omega
      split_ifs with hjle
      · rw [Polynomial.coeff_natCast_ite, if_neg (by omega)]; simp
      · rfl
  have hRHS : ((1 + Polynomial.X : Polynomial F2) ^ w).coeff (2 ^ k) = ((q : ℕ) : F2) := by
    rw [← hdiv, pow_add, pow_mul, hpoly_pow2]
    rw [add_comm (1 : Polynomial F2) (Polynomial.X ^ (2 ^ k)), add_pow, Finset.sum_mul,
      Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (q + 1),
        (((Polynomial.X ^ (2 ^ k)) ^ j * 1 ^ (q - j) * ((q.choose j : ℕ) : Polynomial F2) *
            (1 + Polynomial.X : Polynomial F2) ^ r).coeff (2 ^ k)) =
        if j = 1 then ((q : ℕ) : F2) else 0 := by
      intro j _
      rw [one_pow, mul_one, ← pow_mul, mul_assoc, mul_comm ((q.choose j : ℕ) : Polynomial F2)]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hle hj1 hj1
      · subst hj1; simp only [mul_one, tsub_self]
        rw [Polynomial.coeff_mul_natCast, Polynomial.coeff_zero_eq_eval_zero]
        simp [Nat.choose_one_right]
      · have hj0 : j = 0 := by
          by_contra hne
          have hge2 : 2 ≤ j := by omega
          have hmul : 2 ^ k * 2 ≤ 2 ^ k * j := Nat.mul_le_mul_left _ hge2
          have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
          omega
        subst hj0; simp only [mul_zero, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have hdeg : ((1 + Polynomial.X : Polynomial F2) ^ r).natDegree ≤ r := by
          calc ((1 + Polynomial.X : Polynomial F2) ^ r).natDegree
              ≤ r * (1 + Polynomial.X : Polynomial F2).natDegree := Polynomial.natDegree_pow_le
            _ ≤ r * 1 := Nat.mul_le_mul_left r (by
                have h1 : (1 + Polynomial.X : Polynomial F2).natDegree ≤ max (1 : Polynomial F2).natDegree (Polynomial.X : Polynomial F2).natDegree :=
                  Polynomial.natDegree_add_le _ _
                simpa using h1)
            _ = r := mul_one r
        omega
      · subst hj1; simp at hle
      · rfl
    rw [Finset.sum_congr rfl hterm]
    by_cases hq0 : q = 0
    · rw [hq0]; simp
    · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq0
      rw [Finset.sum_eq_single 1]
      · simp
      · intro j _ hj; simp [hj]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [← hLHS, hRHS]

/-- **Lucas Mod 2 Identity for `elemSymm n (2 ^ k)`:**
`elemSymm n (2 ^ k) x = ((hammingWeight x / 2 ^ k : ℕ) : F2)` (exact `k`-th binary bit of Hamming weight!). -/
lemma elemSymm_two_pow_eq_hammingWeight_div_two_pow {n k : ℕ} (x : Fin n → F2) :
    elemSymm n (2 ^ k) x = ((hammingWeight x / 2 ^ k : ℕ) : F2) := by
  rw [elemSymm_eq_choose_hammingWeight, choose_two_pow_mod2]

/-! #### Explicit Standard Full-Adder Tree Builder (`AndXorCircuit (Fin n → F2)`) -/

/-- An affine wire over `K` using the first `s` AND gates of an `AndXorCircuit K s`. -/
private structure AffWire (K : Type*) [AddCommGroup K] [Module F2 K] (s : ℕ) where
  wx : K →ₗ[F2] F2
  wp : Fin s → F2
  wc : F2

namespace AffWire

variable {K : Type*} [AddCommGroup K] [Module F2 K]

def eval {s : ℕ} (w : AffWire K s) (C : AndXorCircuit K s) (x : K) : F2 :=
  w.wx x + (∑ j : Fin s, w.wp j * C.evalGate x j) + w.wc

def zero (s : ℕ) : AffWire K s := ⟨0, fun _ => 0, 0⟩

def add {s : ℕ} (a b : AffWire K s) : AffWire K s :=
  ⟨a.wx + b.wx, fun j => a.wp j + b.wp j, a.wc + b.wc⟩

def gateWire {s : ℕ} (i : Fin s) : AffWire K s :=
  ⟨0, fun j => if j = i then 1 else 0, 0⟩

def lift {s₁ s₂ : ℕ} (_h : s₁ ≤ s₂) (w : AffWire K s₁) : AffWire K s₂ :=
  ⟨w.wx, fun j => if hj : j.val < s₁ then w.wp ⟨j.val, hj⟩ else 0, w.wc⟩

def DepthLe {s : ℕ} (w : AffWire K s) (depth : Fin s → ℕ) (p : ℕ) : Prop :=
  ∀ j : Fin s, w.wp j ≠ 0 → depth j ≤ p

lemma eval_zero {s : ℕ} (C : AndXorCircuit K s) (x : K) : (zero s).eval C x = 0 := by
  simp [eval, zero]

lemma eval_add {s : ℕ} (a b : AffWire K s) (C : AndXorCircuit K s) (x : K) :
    (a.add b).eval C x = a.eval C x + b.eval C x := by
  simp only [eval, add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]; ring

lemma eval_gateWire {s : ℕ} (i : Fin s) (C : AndXorCircuit K s) (x : K) :
    (gateWire i).eval C x = C.evalGate x i := by
  simp [eval, gateWire]

lemma depthLe_zero {s : ℕ} (depth : Fin s → ℕ) (p : ℕ) : (zero (K := K) s).DepthLe depth p :=
  fun _ h => absurd rfl h

lemma depthLe_add {s : ℕ} {a b : AffWire K s} {depth : Fin s → ℕ} {p : ℕ}
    (ha : a.DepthLe depth p) (hb : b.DepthLe depth p) : (a.add b).DepthLe depth p := fun j h => by
  by_cases ha0 : a.wp j = 0
  · exact hb j (by dsimp only [add] at h; rw [ha0, zero_add] at h; exact h)
  · exact ha j ha0

lemma depthLe_mono {s : ℕ} {w : AffWire K s} {depth : Fin s → ℕ} {p₁ p₂ : ℕ}
    (hw : w.DepthLe depth p₁) (hle : p₁ ≤ p₂) : w.DepthLe depth p₂ :=
  fun j h => le_trans (hw j h) hle

end AffWire

/-- Non-dependent snoc on `Fin s → α`, avoiding dependent `Fin.snoc` motive issues. -/
private def snocFun {α : Type*} {s : ℕ} (f : Fin s → α) (x : α) : Fin (s + 1) → α :=
  fun i => if hi : i.val < s then f ⟨i.val, hi⟩ else x

private lemma snocFun_castSucc {α : Type*} {s : ℕ} (f : Fin s → α) (x : α) (j : Fin s) :
    snocFun f x j.castSucc = f j := by
  simp [snocFun, j.isLt]

private lemma snocFun_last {α : Type*} {s : ℕ} (f : Fin s → α) (x : α) :
    snocFun f x (Fin.last s) = x := by
  simp [snocFun]

/-- Append a single AND gate `a * b` to an `AndXorCircuit K s`, preserving all earlier gates
and extending any valid depth labeling with `depth (Fin.last s) = p + 1`! -/
private def appendAndGate {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (a b : AffWire K s) : AndXorCircuit K (s + 1) where
  Lx := snocFun C.Lx a.wx
  Lp := fun i j =>
    if hi : i.val < s then
      if hj : j.val < s then C.Lp ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < s then a.wp ⟨j.val, hj⟩ else 0
  Lc := snocFun C.Lc a.wc
  Rx := snocFun C.Rx b.wx
  Rp := fun i j =>
    if hi : i.val < s then
      if hj : j.val < s then C.Rp ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < s then b.wp ⟨j.val, hj⟩ else 0
  Rc := snocFun C.Rc b.wc
  Ox := C.Ox
  Op := fun j => if hj : j.val < s then C.Op ⟨j.val, hj⟩ else 0
  Oc := C.Oc
  hLp := fun i j hij => by
    split_ifs with hi hj hj
    · exact C.hLp ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · rfl
    · omega
    · rfl
  hRp := fun i j hij => by
    split_ifs with hi hj hj
    · exact C.hRp ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · rfl
    · omega
    · rfl

private lemma appendAndGate_evalGate_castSucc {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (a b : AffWire K s) (x : K) :
    ∀ (j : Fin s), (appendAndGate C a b).evalGate x j.castSucc = C.evalGate x j := by
  have hnat : ∀ (m : ℕ) (hm : m < s),
      (appendAndGate C a b).evalGate x ⟨m, by omega⟩ = C.evalGate x ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq]
      have hL : (appendAndGate C a b).evalL x ⟨m, by omega⟩ = C.evalL x ⟨m, hm⟩ := by
        unfold AndXorCircuit.evalL
        have hLx : (appendAndGate C a b).Lx ⟨m, by omega⟩ = C.Lx ⟨m, hm⟩ :=
          snocFun_castSucc C.Lx a.wx ⟨m, hm⟩
        have hLc : (appendAndGate C a b).Lc ⟨m, by omega⟩ = C.Lc ⟨m, hm⟩ :=
          snocFun_castSucc C.Lc a.wc ⟨m, hm⟩
        rw [hLx, hLc, Fin.sum_univ_castSucc]
        have hlast : (appendAndGate C a b).Lp ⟨m, by omega⟩ (Fin.last s) = 0 := by
          dsimp only [appendAndGate]; rw [dif_pos hm, dif_neg (by simp)]
        rw [hlast, zero_mul, add_zero]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hLp : (appendAndGate C a b).Lp ⟨m, by omega⟩ j.castSucc = C.Lp ⟨m, hm⟩ j := by
          simp only [appendAndGate, hm, ↓reduceDIte, Fin.val_castSucc, j.isLt, Fin.eta]
        rw [hLp]
        by_cases hlt : j.val < m
        · have hjeq : (j.castSucc : Fin (s + 1)) = ⟨j.val, by omega⟩ := rfl
          rw [hjeq, ih j.val hlt j.isLt]
        · rw [C.hLp ⟨m, hm⟩ j (show m ≤ j.val by omega), zero_mul, zero_mul]
      have hR : (appendAndGate C a b).evalR x ⟨m, by omega⟩ = C.evalR x ⟨m, hm⟩ := by
        unfold AndXorCircuit.evalR
        have hRx : (appendAndGate C a b).Rx ⟨m, by omega⟩ = C.Rx ⟨m, hm⟩ :=
          snocFun_castSucc C.Rx b.wx ⟨m, hm⟩
        have hRc : (appendAndGate C a b).Rc ⟨m, by omega⟩ = C.Rc ⟨m, hm⟩ :=
          snocFun_castSucc C.Rc b.wc ⟨m, hm⟩
        rw [hRx, hRc, Fin.sum_univ_castSucc]
        have hlast : (appendAndGate C a b).Rp ⟨m, by omega⟩ (Fin.last s) = 0 := by
          dsimp only [appendAndGate]; rw [dif_pos hm, dif_neg (by simp)]
        rw [hlast, zero_mul, add_zero]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hRp : (appendAndGate C a b).Rp ⟨m, by omega⟩ j.castSucc = C.Rp ⟨m, hm⟩ j := by
          simp only [appendAndGate, hm, ↓reduceDIte, Fin.val_castSucc, j.isLt, Fin.eta]
        rw [hRp]
        by_cases hlt : j.val < m
        · have hjeq : (j.castSucc : Fin (s + 1)) = ⟨j.val, by omega⟩ := rfl
          rw [hjeq, ih j.val hlt j.isLt]
        · rw [C.hRp ⟨m, hm⟩ j (show m ≤ j.val by omega), zero_mul, zero_mul]
      rw [hL, hR]
  intro j; exact hnat j.val j.isLt

private lemma appendAndGate_evalGate_last {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (a b : AffWire K s) (x : K) :
    (appendAndGate C a b).evalGate x (Fin.last s) = a.eval C x * b.eval C x := by
  rw [AndXorCircuit.evalGate_eq]
  have hL : (appendAndGate C a b).evalL x (Fin.last s) = a.eval C x := by
    unfold AndXorCircuit.evalL AffWire.eval
    have hLx : (appendAndGate C a b).Lx (Fin.last s) = a.wx := snocFun_last C.Lx a.wx
    have hLc : (appendAndGate C a b).Lc (Fin.last s) = a.wc := snocFun_last C.Lc a.wc
    rw [hLx, hLc, Fin.sum_univ_castSucc]
    have hlast : (appendAndGate C a b).Lp (Fin.last s) (Fin.last s) = 0 := by
      dsimp only [appendAndGate]; rw [dif_neg (by simp), dif_neg (by simp)]
    rw [hlast, zero_mul, add_zero]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hLp : (appendAndGate C a b).Lp (Fin.last s) j.castSucc = a.wp j := by
      simp only [appendAndGate, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_castSucc, j.isLt, Fin.eta]
    rw [hLp, appendAndGate_evalGate_castSucc]
  have hR : (appendAndGate C a b).evalR x (Fin.last s) = b.eval C x := by
    unfold AndXorCircuit.evalR AffWire.eval
    have hRx : (appendAndGate C a b).Rx (Fin.last s) = b.wx := snocFun_last C.Rx b.wx
    have hRc : (appendAndGate C a b).Rc (Fin.last s) = b.wc := snocFun_last C.Rc b.wc
    rw [hRx, hRc, Fin.sum_univ_castSucc]
    have hlast : (appendAndGate C a b).Rp (Fin.last s) (Fin.last s) = 0 := by
      dsimp only [appendAndGate]; rw [dif_neg (by simp), dif_neg (by simp)]
    rw [hlast, zero_mul, add_zero]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hRp : (appendAndGate C a b).Rp (Fin.last s) j.castSucc = b.wp j := by
      simp only [appendAndGate, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_castSucc, j.isLt, Fin.eta]
    rw [hRp, appendAndGate_evalGate_castSucc]
  rw [hL, hR]

/-- Valid depth labeling invariant (without fixing the global top cap yet). -/
private def ValidDepth {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (depth : Fin s → ℕ) (D : ℕ) : Prop :=
  (∀ i : Fin s, 1 ≤ depth i ∧ depth i ≤ D) ∧
  (∀ i j : Fin s, (C.Lp i j ≠ 0 ∨ C.Rp i j ≠ 0) → depth j + 1 ≤ depth i)

private lemma validDepth_mono {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    {C : AndXorCircuit K s} {depth : Fin s → ℕ} {D₁ D₂ : ℕ}
    (h : ValidDepth C depth D₁) (hle : D₁ ≤ D₂) : ValidDepth C depth D₂ :=
  ⟨fun i => ⟨(h.1 i).1, le_trans (h.1 i).2 hle⟩, h.2⟩

private lemma appendAndGate_validDepth {K : Type*} [AddCommGroup K] [Module F2 K] {s p D : ℕ}
    {C : AndXorCircuit K s} {depth : Fin s → ℕ} {a b : AffWire K s}
    (hvd : ValidDepth C depth D) (ha : a.DepthLe depth p) (hb : b.DepthLe depth p) :
    ValidDepth (appendAndGate C a b) (snocFun depth (p + 1)) (max D (p + 1)) := by
  constructor
  · intro i; cases i using Fin.lastCases with
    | last => simp [snocFun_last]
    | cast j =>
      simp only [snocFun_castSucc]
      exact ⟨(hvd.1 j).1, le_trans (hvd.1 j).2 (le_max_left _ _)⟩
  · intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        dsimp only [appendAndGate] at hij; simp at hij
      | cast j =>
        simp only [snocFun_last, snocFun_castSucc]
        dsimp only [appendAndGate] at hij
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_castSucc, j.isLt, Fin.eta] at hij
        rcases hij with ha0 | hb0
        · have := ha j ha0; omega
        · have := hb j hb0; omega
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        dsimp only [appendAndGate] at hij
        simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, ne_eq,
          not_true_eq_false, or_self] at hij
      | cast j =>
        simp only [snocFun_castSucc]
        dsimp only [appendAndGate] at hij
        simp only [Fin.val_castSucc, i.isLt, j.isLt, ↓reduceDIte, Fin.eta] at hij
        exact hvd.2 i j hij

private lemma lift_eval_of_agree {K : Type*} [AddCommGroup K] [Module F2 K] {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) (w : AffWire K s₁) (C₁ : AndXorCircuit K s₁) (C₂ : AndXorCircuit K s₂)
    (hagree : ∀ (j : Fin s₁) (x : K), C₂.evalGate x ⟨j.val, lt_of_lt_of_le j.isLt h⟩ = C₁.evalGate x j)
    (x : K) : (w.lift h).eval C₂ x = w.eval C₁ x := by
  unfold AffWire.eval AffWire.lift; dsimp only
  congr 1; congr 1
  have hsplit : (∑ j : Fin s₂, (if hj : j.val < s₁ then w.wp ⟨j.val, hj⟩ else 0) * C₂.evalGate x j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin s₂ => j.val < s₁),
        (if hj : j.val < s₁ then w.wp ⟨j.val, hj⟩ else 0) * C₂.evalGate x j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hsplit]
  refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
    (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    fun j hj => ?_
  have hlt : j.val < s₁ := (Finset.mem_filter.mp hj).2
  rw [dif_pos hlt, hagree ⟨j.val, hlt⟩ x]

private lemma lift_depthLe_of_agree {K : Type*} [AddCommGroup K] [Module F2 K] {s₁ s₂ p : ℕ}
    (h : s₁ ≤ s₂) {w : AffWire K s₁} {d₁ : Fin s₁ → ℕ} {d₂ : Fin s₂ → ℕ}
    (hw : w.DepthLe d₁ p)
    (hagree : ∀ j : Fin s₁, d₂ ⟨j.val, lt_of_lt_of_le j.isLt h⟩ = d₁ j) :
    (w.lift h).DepthLe d₂ p := by
  intro j hj
  dsimp only [AffWire.lift] at hj
  split_ifs at hj with hlt
  · have := hagree ⟨j.val, hlt⟩
    simpa [this] using hw ⟨j.val, hlt⟩ hj
  · exact absurd rfl hj

/-- Integer value `0` or `1` of an `F2` bit. -/
private def f2ToNat (b : F2) : ℕ := if b = 0 then 0 else 1

private lemma f2ToNat_cast (b : F2) : ((f2ToNat b : ℕ) : F2) = b := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;> simp [f2ToNat]

private lemma halfAdder_arith (a b : F2) :
    f2ToNat a + f2ToNat b = f2ToNat (a + b) + 2 * f2ToNat (a * b) := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
  rcases f2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma fullAdder_arith (a b c : F2) :
    f2ToNat a + f2ToNat b + f2ToNat c =
      f2ToNat (a + b + c) + 2 * f2ToNat (c + (a + c) * (b + c)) := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
  rcases f2_eq_zero_or_one b with rfl | rfl <;>
  rcases f2_eq_zero_or_one c with rfl | rfl <;> decide

/-- **Carry-Save Full-Adder Column Compressor (`compressColumn`):**
Compresses a list `ws` of `m` wires at depth `≤ p` using EXACTLY `m / 2` AND gates (all at depth `≤ p + 1`)
into a single output bit `bit` (at depth `≤ p`!) plus EXACTLY `m / 2` carries (at depth `≤ p + 1`)
satisfying `∑ w ∈ ws, f2ToNat (w.eval C x) = f2ToNat (bit.eval C' x) + 2 * ∑ c ∈ carries, f2ToNat (c.eval C' x)`! -/
private lemma compressColumn {K : Type*} [AddCommGroup K] [Module F2 K] (p : ℕ) :
    ∀ (m s : ℕ) (C : AndXorCircuit K s) (depth : Fin s → ℕ)
      (_hvd : ValidDepth C depth (p + 1))
      (ws : List (AffWire K s)) (_hlen : ws.length = m)
      (_hws : ∀ w ∈ ws, w.DepthLe depth p),
      ∃ (s' : ℕ) (hs' : s' = s + m / 2) (C' : AndXorCircuit K s') (depth' : Fin s' → ℕ)
        (bit : AffWire K s') (carries : List (AffWire K s')),
        ValidDepth C' depth' (p + 1) ∧
        (∀ (j : Fin s) (x : K), C'.evalGate x ⟨j.val, by omega⟩ = C.evalGate x j) ∧
        (∀ j : Fin s, depth' ⟨j.val, by omega⟩ = depth j) ∧
        carries.length = m / 2 ∧
        bit.DepthLe depth' p ∧
        (∀ c ∈ carries, c.DepthLe depth' (p + 1)) ∧
        ∀ x : K, (ws.map fun w => f2ToNat (w.eval C x)).sum =
          f2ToNat (bit.eval C' x) + 2 * (carries.map fun c => f2ToNat (c.eval C' x)).sum := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro s C depth hvd ws hlen hws
    match ws with
    | [] =>
      have hm0 : m = 0 := hlen.symm; subst hm0
      refine ⟨s, by omega, C, depth, AffWire.zero s, [], hvd,
        fun _ _ => rfl, fun _ => rfl, rfl, AffWire.depthLe_zero depth p,
        fun _ h => absurd h (List.not_mem_nil), fun _ => by simp [AffWire.eval_zero, f2ToNat]⟩
    | [a] =>
      have hm1 : m = 1 := hlen.symm; subst hm1
      refine ⟨s, by omega, C, depth, a, [], hvd,
        fun _ _ => rfl, fun _ => rfl, rfl, hws a (List.mem_singleton_self a),
        fun _ h => absurd h (List.not_mem_nil), fun _ => by simp⟩
    | [a, b] =>
      have hm2 : m = 2 := hlen.symm; subst hm2
      let C₁ := appendAndGate C a b
      let d₁ := snocFun depth (p + 1)
      have hvd₁ : ValidDepth C₁ d₁ (p + 1) := by
        simpa [max_self] using
          appendAndGate_validDepth hvd (hws a (by simp)) (hws b (by simp))
      let bit := (a.add b).lift (Nat.le_succ s)
      let carry := AffWire.gateWire (K := K) (Fin.last s)
      refine ⟨s + 1, by omega, C₁, d₁, bit, [carry], hvd₁,
        fun j x => appendAndGate_evalGate_castSucc C a b x j,
        fun j => snocFun_castSucc depth (p + 1) j, rfl,
        lift_depthLe_of_agree (Nat.le_succ s) (AffWire.depthLe_add (hws a (by simp)) (hws b (by simp)))
          (fun j => snocFun_castSucc depth (p + 1) j),
        fun c hc => by
          rcases List.mem_singleton.mp hc with rfl
          intro j hj; dsimp only [carry, AffWire.gateWire] at hj
          split_ifs at hj with heq
          · subst heq; simp [d₁, snocFun_last]
          · exact absurd rfl hj,
        fun x => ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hbit : bit.eval C₁ x = a.eval C x + b.eval C x := by
        rw [lift_eval_of_agree (Nat.le_succ s) _ C C₁ (fun j y => appendAndGate_evalGate_castSucc C a b y j),
          AffWire.eval_add]
      have hcar : carry.eval C₁ x = a.eval C x * b.eval C x := by
        rw [AffWire.eval_gateWire, appendAndGate_evalGate_last]
      rw [hbit, hcar]; exact halfAdder_arith (a.eval C x) (b.eval C x)
    | a :: b :: c :: rest =>
      have hm_eq : rest.length + 3 = m := by simpa using hlen
      have ha_d : a.DepthLe depth p := hws a (by simp)
      have hb_d : b.DepthLe depth p := hws b (by simp)
      have hc_d : c.DepthLe depth p := hws c (by simp)
      let C₁ := appendAndGate C (a.add c) (b.add c)
      let d₁ := snocFun depth (p + 1)
      have hvd₁ : ValidDepth C₁ d₁ (p + 1) := by
        simpa [max_self] using
          appendAndGate_validDepth hvd (AffWire.depthLe_add ha_d hc_d) (AffWire.depthLe_add hb_d hc_d)
      let sumW : AffWire K (s + 1) := ((a.add b).add c).lift (Nat.le_succ s)
      let carryW : AffWire K (s + 1) := (c.lift (Nat.le_succ s)).add (AffWire.gateWire (Fin.last s))
      let rest₁ : List (AffWire K (s + 1)) := rest.map (AffWire.lift (Nat.le_succ s))
      have hsum_d : sumW.DepthLe d₁ p :=
        lift_depthLe_of_agree (Nat.le_succ s)
          (AffWire.depthLe_add (AffWire.depthLe_add ha_d hb_d) hc_d)
          (fun j => snocFun_castSucc depth (p + 1) j)
      have hcar_d : carryW.DepthLe d₁ (p + 1) := by
        refine AffWire.depthLe_add
          (lift_depthLe_of_agree (Nat.le_succ s)
            (fun j hj => le_trans (hc_d j hj) (Nat.le_succ p))
            (fun j => snocFun_castSucc depth (p + 1) j)) ?_
        intro j hj; dsimp only [AffWire.gateWire] at hj
        split_ifs at hj with heq
        · subst heq; simp [d₁, snocFun_last]
        · exact absurd rfl hj
      have hws₁ : ∀ w ∈ sumW :: rest₁, w.DepthLe d₁ p := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact hsum_d
        · rcases List.mem_map.mp hmem with ⟨u, hu, rfl⟩
          exact lift_depthLe_of_agree (Nat.le_succ s)
            (hws u (by simp [hu]))
            (fun j => snocFun_castSucc depth (p + 1) j)
      have hlen₁ : (sumW :: rest₁).length = m - 2 := by
        simp only [List.length_cons, rest₁, List.length_map]; omega
      obtain ⟨s', hs'_eq, C', depth', bit, carries₂, hvd', hagree_eval', hagree_d', hlen_car₂,
        hbit_d', hcar₂_d', hsum'⟩ :=
        ih (m - 2) (by omega) (s + 1) C₁ d₁ hvd₁ (sumW :: rest₁) hlen₁ hws₁
      have hs1_le : s + 1 ≤ s' := by omega
      have hs'_m : s' = s + m / 2 := by omega
      let carryW' : AffWire K s' := carryW.lift hs1_le
      refine ⟨s', hs'_m, C', depth', bit, carryW' :: carries₂, hvd',
        fun j x => by
          have h1 := hagree_eval' j.castSucc x
          have h2 := appendAndGate_evalGate_castSucc C (a.add c) (b.add c) x j
          exact h1.trans h2,
        fun j => by
          have h1 := hagree_d' j.castSucc
          have h2 := snocFun_castSucc depth (p + 1) j
          exact h1.trans h2,
        by simp only [List.length_cons, hlen_car₂]; omega,
        hbit_d',
        fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hmem
          · exact lift_depthLe_of_agree hs1_le hcar_d hagree_d'
          · exact hcar₂_d' u hmem,
        fun x => ?_⟩
      have hsum_eval : sumW.eval C₁ x = a.eval C x + b.eval C x + c.eval C x := by
        rw [lift_eval_of_agree (Nat.le_succ s) _ C C₁
          (fun j y => appendAndGate_evalGate_castSucc C (a.add c) (b.add c) y j),
          AffWire.eval_add, AffWire.eval_add]
      have hcar_eval : carryW'.eval C' x =
          c.eval C x + (a.eval C x + c.eval C x) * (b.eval C x + c.eval C x) := by
        rw [lift_eval_of_agree hs1_le carryW C₁ C' hagree_eval']
        dsimp only [carryW]
        rw [AffWire.eval_add, AffWire.eval_gateWire,
          lift_eval_of_agree (Nat.le_succ s) c C C₁
            (fun j y => appendAndGate_evalGate_castSucc C (a.add c) (b.add c) y j),
          appendAndGate_evalGate_last, AffWire.eval_add, AffWire.eval_add]
      have hrest_map : (rest₁.map fun w => f2ToNat (w.eval C₁ x)) =
          rest.map fun w => f2ToNat (w.eval C x) := by
        dsimp only [rest₁]
        rw [List.map_map]
        refine List.map_congr_left fun u _ => ?_
        dsimp only [Function.comp_apply]
        rw [lift_eval_of_agree (Nat.le_succ s) u C C₁
          (fun j y => appendAndGate_evalGate_castSucc C (a.add c) (b.add c) y j)]
      have hrec := hsum' x
      simp only [List.map_cons, List.sum_cons] at hrec ⊢
      rw [hsum_eval, hrest_map] at hrec
      rw [hcar_eval]
      have hfa := fullAdder_arith (a.eval C x) (b.eval C x) (c.eval C x)
      omega

/-- **Multi-Column Full-Adder Tree Cascade (`compressColumns`):**
For every `n ≥ 1` and every `k : ℕ`, builds a circuit `C` of size `s` and depth `≤ k` together with
a list `ws` of depth-`≤ k` wires satisfying `s + max 1 ws.length ≤ n` and
`∑ w ∈ ws, f2ToNat (w.eval C x) = hammingWeight x / 2 ^ k`! -/
private lemma compressColumns {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ,
      ∃ (s : ℕ) (C : AndXorCircuit (Fin n → F2) s) (depth : Fin s → ℕ)
        (ws : List (AffWire (Fin n → F2) s)),
        s + max 1 ws.length ≤ n ∧
        ValidDepth C depth k ∧
        (∀ w ∈ ws, w.DepthLe depth k) ∧
        ∀ x : Fin n → F2,
          (ws.map fun w => f2ToNat (w.eval C x)).sum = hammingWeight x / 2 ^ k := by
  intro k
  induction k with
  | zero =>
    let C₀ : AndXorCircuit (Fin n → F2) 0 :=
      { Lx := Fin.elim0, Lp := fun i => i.elim0, Lc := Fin.elim0,
        Rx := Fin.elim0, Rp := fun i => i.elim0, Rc := Fin.elim0,
        Ox := 0, Op := Fin.elim0, Oc := 0,
        hLp := fun i => i.elim0, hRp := fun i => i.elim0 }
    let ws₀ : List (AffWire (Fin n → F2) 0) :=
      List.ofFn (fun i : Fin n => (⟨LinearMap.proj i, Fin.elim0, 0⟩ : AffWire (Fin n → F2) 0))
    refine ⟨0, C₀, Fin.elim0, ws₀, ?_, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun _ _ j => j.elim0, fun x => ?_⟩
    · simp only [ws₀, List.length_ofFn]; omega
    · simp only [ws₀, List.map_ofFn, Function.comp_def, AffWire.eval, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero, LinearMap.proj_apply, pow_zero, Nat.div_one]
      rw [List.sum_ofFn]
      unfold hammingWeight f2ToNat
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases f2_eq_zero_or_one (x i) with hi | hi <;> simp [hi]
  | succ k ih =>
    obtain ⟨s, C, depth, ws, hbound, hvd, hws, hsum⟩ := ih
    obtain ⟨s', hs'_eq, C', depth', bit, carries, hvd', _, _, hlen_car, _, hcar_d, hcol⟩ :=
      compressColumn k ws.length s C depth (validDepth_mono hvd (Nat.le_succ k)) ws rfl hws
    refine ⟨s', C', depth', carries, ?_, hvd', hcar_d, fun x => ?_⟩
    · omega
    · have h1 := hcol x
      rw [hsum x] at h1
      have hbit_le : f2ToNat (bit.eval C' x) ≤ 1 := by
        unfold f2ToNat; split_ifs <;> omega
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      omega

private def sumAffWires {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ} :
    List (AffWire K s) → AffWire K s
  | [] => AffWire.zero s
  | w :: ws => w.add (sumAffWires ws)

private lemma sumAffWires_eval {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (ws : List (AffWire K s)) (x : K) :
    (sumAffWires ws).eval C x = ((ws.map fun w => f2ToNat (w.eval C x)).sum : F2) := by
  induction ws with
  | nil => simp [sumAffWires, AffWire.eval_zero]
  | cons w ws ih =>
    simp only [sumAffWires, AffWire.eval_add, ih, List.map_cons, List.sum_cons, Nat.cast_add,
      f2ToNat_cast]

private lemma appendAndGate_eval {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (a b : AffWire K s) (x : K) :
    (appendAndGate C a b).eval x = C.eval x := by
  unfold AndXorCircuit.eval
  have hOx : (appendAndGate C a b).Ox = C.Ox := rfl
  have hOc : (appendAndGate C a b).Oc = C.Oc := rfl
  rw [hOx, hOc, Fin.sum_univ_castSucc]
  have hlast : (appendAndGate C a b).Op (Fin.last s) = 0 := by
    simp [appendAndGate]
  rw [hlast, zero_mul, add_zero]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hOp : (appendAndGate C a b).Op j.castSucc = C.Op j := by
    simp only [appendAndGate, Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
  rw [hOp, appendAndGate_evalGate_castSucc]

private lemma setOutput_evalGate {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (outW : AffWire K s) (x : K) :
    let C' : AndXorCircuit K s := { C with Ox := outW.wx, Op := outW.wp, Oc := outW.wc }
    ∀ j : Fin s, C'.evalGate x j = C.evalGate x j := by
  intro C'
  have hnat : ∀ (m : ℕ) (hm : m < s), C'.evalGate x ⟨m, hm⟩ = C.evalGate x ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq]
      have hL : C'.evalL x ⟨m, hm⟩ = C.evalL x ⟨m, hm⟩ := by
        unfold AndXorCircuit.evalL; dsimp only [C']
        congr 1; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : j.val < m
        · rw [ih j.val hlt j.isLt]
        · rw [C.hLp ⟨m, hm⟩ j (show m ≤ j.val by omega), zero_mul, zero_mul]
      have hR : C'.evalR x ⟨m, hm⟩ = C.evalR x ⟨m, hm⟩ := by
        unfold AndXorCircuit.evalR; dsimp only [C']
        congr 1; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : j.val < m
        · rw [ih j.val hlt j.isLt]
        · rw [C.hRp ⟨m, hm⟩ j (show m ≤ j.val by omega), zero_mul, zero_mul]
      rw [hL, hR]
  intro j; exact hnat j.val j.isLt

private lemma padCircuit_exists {K : Type*} [AddCommGroup K] [Module F2 K] {D : ℕ} (hD : 1 ≤ D) :
    ∀ (d s : ℕ) (C : AndXorCircuit K s) (depth : Fin s → ℕ),
      ValidDepth C depth D →
      ∃ (C' : AndXorCircuit K (s + d)) (depth' : Fin (s + d) → ℕ),
        ValidDepth C' depth' D ∧ ∀ x, C'.eval x = C.eval x := by
  intro d
  induction d with
  | zero =>
    intro s C depth hvd
    exact ⟨C, depth, hvd, fun _ => rfl⟩
  | succ d ih =>
    intro s C depth hvd
    obtain ⟨C₁, depth₁, hvd₁, heval₁⟩ := ih s C depth hvd
    let C₂ := appendAndGate C₁ (AffWire.zero (s + d)) (AffWire.zero (s + d))
    let d₂ := snocFun depth₁ 1
    have hvd₂ : ValidDepth C₂ d₂ D := by
      simpa [max_eq_left hD] using
        appendAndGate_validDepth (p := 0) hvd₁
          (AffWire.depthLe_zero depth₁ 0) (AffWire.depthLe_zero depth₁ 0)
    exact ⟨C₂, d₂, hvd₂, fun x => (appendAndGate_eval C₁ _ _ x).trans (heval₁ x)⟩

private lemma exists_circuit_of_eq {K : Type*} [AddCommGroup K] [Module F2 K] {s₁ s₂ D : ℕ}
    {f : K → F2} (h : s₁ = s₂)
    (hex : ∃ C : AndXorCircuit K s₁, HasDepthAtMost C D ∧ ∀ x, C.eval x = f x) :
    ∃ C : AndXorCircuit K s₂, HasDepthAtMost C D ∧ ∀ x, C.eval x = f x := by
  subst h; exact hex

/-- **Full-Adder Tree Upper Bound for `elemSymm n (2 ^ k)` (ALL `k : ℕ`, `s ≤ n - 1` gates, depth `≤ k`):**
For EVERY `n ≥ 1` and EVERY `k : ℕ`, there is an explicit `{∧, ⊕, 1}` DAG `C` with `s ≤ n - 1` AND gates
and multiplicative depth `≤ k` computing `elemSymm n (2 ^ k)` identically on `𝔽₂^n`! -/
theorem fullAdderTree_elemSymm_upper_bound_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ (s : ℕ) (C : AndXorCircuit (Fin n → F2) s),
      s ≤ n - 1 ∧ HasDepthAtMost C k ∧ ∀ x, C.eval x = elemSymm n (2 ^ k) x := by
  obtain ⟨s, C, depth, ws, hbound, hvd, _, hsum⟩ := compressColumns hn k
  let outW := sumAffWires ws
  let C_out : AndXorCircuit (Fin n → F2) s := { C with Ox := outW.wx, Op := outW.wp, Oc := outW.wc }
  refine ⟨s, C_out, by omega, ⟨depth, hvd.1, hvd.2⟩, fun x => ?_⟩
  have hev : C_out.eval x = outW.eval C x := by
    unfold AndXorCircuit.eval AffWire.eval; dsimp only [C_out]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [setOutput_evalGate C outW x j]
  rw [hev, sumAffWires_eval, hsum x, ← elemSymm_two_pow_eq_hammingWeight_div_two_pow]

/-- **HEADLINE THEOREM (PART 2B — Exact `≤ n - 1` Full-Adder Tree DAG at Exact Minimum Depth `k`):**
For EVERY `n ≥ 1` and EVERY `k ≥ 1`, there exists an explicit `AndXorCircuit (Fin n → F2) (n - 1)`
with **EXACTLY `n - 1` AND gates** and multiplicative depth `≤ k` computing `elemSymm n (2 ^ k)`! -/
theorem fullAdderTree_elemSymm_upper_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ C : AndXorCircuit (Fin n → F2) (n - 1),
      HasDepthAtMost C k ∧ ∀ x, C.eval x = elemSymm n (2 ^ k) x := by
  obtain ⟨s, C, hs_le, ⟨depth, hb, he⟩, heval⟩ := fullAdderTree_elemSymm_upper_bound_le hn k
  obtain ⟨C', depth', hvd', heval'⟩ := padCircuit_exists hk ((n - 1) - s) s C depth ⟨hb, he⟩
  exact exists_circuit_of_eq (by omega : s + ((n - 1) - s) = n - 1)
    ⟨C', ⟨depth', hvd'.1, hvd'.2⟩, fun x => (heval' x).trans (heval x)⟩

/-- **HEADLINE THEOREM (PART 2B — Complete Refutation of Sublinear `affDegCodim` on General `{∧, ⊕, 1}`
DAGs at Exact Minimum Depth `k = ⌈log₂ R⌉`):**
For EVERY `α : ℝ` with `α < 1 / 2` and EVERY degree threshold `R : ℕ`, there exist `n ≥ 1`, `k ≥ 1`
(with `R ≤ 2 ^ k ≤ max 2 (2 * R)` — exact minimum depth `O(log R)`!), and an explicit `{∧, ⊕, 1}` DAG
`C : AndXorCircuit (Fin n → F2) (n - 1)` of depth `≤ k` computing `elemSymm n (2 ^ k)` such that
**`(affDegCodim C.eval R : ℝ) > α * ((n - 1 : ℕ) : ℝ)`**! -/
theorem dag_sublinear_degCodim_refuted_at_min_depth (α : ℝ) (hα : α < 1 / 2) (R : ℕ) :
    ∃ (n k : ℕ) (C : AndXorCircuit (Fin n → F2) (n - 1)),
      1 ≤ n ∧ 1 ≤ k ∧ R ≤ 2 ^ k ∧ 2 ^ k ≤ max 2 (2 * R) ∧
      HasDepthAtMost C k ∧
      (∀ x, C.eval x = elemSymm n (2 ^ k) x) ∧
      (affDegCodim C.eval R : ℝ) > α * ((n - 1 : ℕ) : ℝ) := by
  set k : ℕ := if R ≤ 2 then 1 else Nat.log 2 (R - 1) + 1
  have hk_ge1 : 1 ≤ k := by dsimp only [k]; split_ifs <;> omega
  have hR_le : R ≤ 2 ^ k := by
    dsimp only [k]; split_ifs with hR
    · norm_num; omega
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (R - 1); omega
  have h2k_le : 2 ^ k ≤ max 2 (2 * R) := by
    dsimp only [k]; split_ifs with hR
    · norm_num
    · have hpos : R - 1 ≠ 0 := by omega
      have hle := Nat.pow_log_le_self 2 hpos
      rw [pow_succ]; omega
  set δ : ℝ := (1 / 2 : ℝ) - α
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set n : ℕ := max (2 ^ k + 1) (Nat.ceil (((2 ^ k : ℕ) : ℝ) / (2 * δ)) + 1)
  have hn_ge1 : 1 ≤ n := by omega
  have h2k_lt_n : 2 ^ k < n := by omega
  obtain ⟨C, hdepth, heval⟩ := fullAdderTree_elemSymm_upper_bound hn_ge1 hk_ge1
  refine ⟨n, k, C, hn_ge1, hk_ge1, hR_le, h2k_le, hdepth, heval, ?_⟩
  have hfeq : C.eval = elemSymm n (2 ^ k) := funext heval
  rw [hfeq]
  have hanti : affDegCodim (elemSymm n (2 ^ k)) (2 ^ k) ≤ affDegCodim (elemSymm n (2 ^ k)) R :=
    affDegCodim_anti (elemSymm n (2 ^ k)) hR_le
  have h2k_even : 2 ^ k = 2 * (2 ^ (k - 1)) := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hk', Nat.succ_sub_one, pow_succ, mul_comm]
  have hm_pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hlb_nat : n - 2 ^ k ≤ 2 * affDegCodim (elemSymm n (2 ^ k)) (2 ^ k) := by
    rw [h2k_even]
    exact elemSymm_even_affDegCodim_ge_half_sub hm_pos (by omega)
  have hlb_R : (n - 2 ^ k : ℕ) ≤ 2 * affDegCodim (elemSymm n (2 ^ k)) R :=
    le_trans hlb_nat (Nat.mul_le_mul_left 2 hanti)
  have hlb_real : ((n : ℝ) - ((2 ^ k : ℕ) : ℝ)) / 2 ≤ (affDegCodim (elemSymm n (2 ^ k)) R : ℝ) := by
    have hcast : ((n - 2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) * (affDegCodim (elemSymm n (2 ^ k)) R : ℝ) := by
      exact_mod_cast hlb_R
    rw [Nat.cast_sub (le_of_lt h2k_lt_n)] at hcast
    linarith
  have hn_large : ((2 ^ k : ℕ) : ℝ) / (2 * δ) < (n : ℝ) := by
    have hceil : ((2 ^ k : ℕ) : ℝ) / (2 * δ) ≤ (Nat.ceil (((2 ^ k : ℕ) : ℝ) / (2 * δ)) : ℝ) :=
      Nat.le_ceil _
    have hnat_lt : Nat.ceil (((2 ^ k : ℕ) : ℝ) / (2 * δ)) < n := by omega
    have hnat_lt_r : (Nat.ceil (((2 ^ k : ℕ) : ℝ) / (2 * δ)) : ℝ) < (n : ℝ) := by
      exact_mod_cast hnat_lt
    linarith
  have hmul : ((2 ^ k : ℕ) : ℝ) < 2 * δ * (n : ℝ) := by
    have h2δ_pos : (0 : ℝ) < 2 * δ := by positivity
    have := (div_lt_iff₀ h2δ_pos).mp hn_large
    linarith
  have hn1_le : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn_ge1]; norm_num
  rw [hn1_le]
  have hα_case : α * ((n : ℝ) - 1) < ((n : ℝ) - ((2 ^ k : ℕ) : ℝ)) / 2 := by
    have hδ_def : α = 1 / 2 - δ := by dsimp only [δ]; ring
    by_cases hα0 : 0 ≤ α
    · nlinarith
    · have hn_sub : (1 : ℝ) ≤ (n : ℝ) - ((2 ^ k : ℕ) : ℝ) := by
        have : (2 ^ k + 1 : ℕ) ≤ n := by omega
        have h' : ((2 ^ k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
        linarith
      nlinarith
  linarith

/-- **HEADLINE TEXTBOOK SEPARATION (PART 2B — Unconditional Superlinear Shared-Variable Formula vs.
General `{∧, ⊕, 1}` DAG Separation on `e_{2^k}` for ALL Integers `n ≥ N₀_hl`!):**
Zero primality! Zero Bertrand padding! For **EVERY** integer `n ≥ N₀_hl` with `k := Nat.log 2 (n / 4)`
(so `1 ≤ k`, `n / 8 < 2 ^ k ≤ n / 4`):
1. **Explicit `{∧, ⊕, 1}` DAG Upper Bound (`≤ n - 1` AND gates, depth `≤ k`):**
   `∃ C : AndXorCircuit (Fin n → F2) (n - 1), HasDepthAtMost C k ∧ ∀ x, C.eval x = elemSymm n (2 ^ k) x`, AND
2. **Unconditional Shared-Variable Formula Lower Bound (`Ω(n · √(log n / log log n))`):**
   EVERY `F : SharedMultFormula (Fin n → F2)` computing `elemSymm n (2 ^ k)` satisfies
   **`(F.andSize : ℝ) ≥ (1 / 16000 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))`**!! -/
theorem unconditional_superlinear_formula_vs_dag_separation_on_elemSymm
    (n : ℕ) (hn : N₀_hl ≤ n) :
    let k := Nat.log 2 (n / 4)
    (1 ≤ k ∧ n / 8 < 2 ^ k ∧ 2 ^ k ≤ n / 4) ∧
    (∃ C : AndXorCircuit (Fin n → F2) (n - 1),
      HasDepthAtMost C k ∧ ∀ x, C.eval x = elemSymm n (2 ^ k) x) ∧
    (∀ F : SharedMultFormula (Fin n → F2),
      (∀ x, F.eval x = elemSymm n (2 ^ k) x) →
      (F.andSize : ℝ) ≥
        (1 / 16000 : ℝ) * (n : ℝ) *
          Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) := by
  intro k
  have hn_big : 1000 ≤ n := le_trans (by
    have h3e19 : (1000 : ℝ) ≤ Real.exp (3 * (10 : ℝ) ^ 19) := by
      have h1 : (1000 : ℝ) ≤ 3 * (10 : ℝ) ^ 19 + 1 := by norm_num
      exact le_trans h1 (Real.add_one_le_exp _)
    have hceil : (1000 : ℝ) ≤ (N₀_hl : ℝ) := le_trans h3e19 (Nat.le_ceil _)
    exact_mod_cast hceil) hn
  have h2k_le : 2 ^ k ≤ n / 4 := Nat.pow_log_le_self 2 (by omega)
  have h2k_gt : n / 8 < 2 ^ k := by
    have hlt : n / 4 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / 4)
    rw [pow_succ] at hlt; omega
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero] at h2k_gt; omega
  refine ⟨⟨hk_ge1, h2k_gt, h2k_le⟩, fullAdderTree_elemSymm_upper_bound (by omega) hk_ge1, ?_⟩
  intro F hFeval
  obtain ⟨M, hM_ge10, _, hR_le_n8, hM_lb⟩ := hl_choose_M_bounds hn
  have hfeq : F.eval = elemSymm n (2 ^ k) := funext hFeval
  have hR_le_2k : R_hl (1 / (M : ℚ)) ≤ 2 ^ k := le_trans hR_le_n8 (le_of_lt h2k_gt)
  have hanti : affDegCodim (elemSymm n (2 ^ k)) (2 ^ k) ≤
      affDegCodim (elemSymm n (2 ^ k)) (R_hl (1 / (M : ℚ))) :=
    affDegCodim_anti (elemSymm n (2 ^ k)) hR_le_2k
  have h2k_even : 2 ^ k = 2 * (2 ^ (k - 1)) := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hk', Nat.succ_sub_one, pow_succ, mul_comm]
  have hm_pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpf : n - 2 ^ k ≤ 2 * affDegCodim (elemSymm n (2 ^ k)) (2 ^ k) := by
    rw [h2k_even]
    exact elemSymm_even_affDegCodim_ge_half_sub hm_pos (by omega)
  have hub_nat : M * affDegCodim F.eval (R_hl (1 / (M : ℚ))) ≤ F.andSize :=
    shared_formula_hl_inv_M_exact (by omega : 1 ≤ M) F
  rw [hfeq] at hub_nat
  -- Combine: `3 * n / 4 ≤ n - 2^k ≤ 2 * affDegCodim(R_hl)`, so `M * (3 * n / 8) ≤ F.andSize`!
  have h3n4 : 3 * n ≤ 4 * (n - 2 ^ k) := by omega
  have hchain : 3 * M * n ≤ 8 * F.andSize := by
    have h1 : M * (n - 2 ^ k) ≤ M * (2 * affDegCodim (elemSymm n (2 ^ k)) (R_hl (1 / (M : ℚ)))) :=
      Nat.mul_le_mul_left M (le_trans hpf (Nat.mul_le_mul_left 2 hanti))
    have h2 : 4 * (M * (n - 2 ^ k)) ≤ 8 * (M * affDegCodim (elemSymm n (2 ^ k)) (R_hl (1 / (M : ℚ)))) := by
      calc 4 * (M * (n - 2 ^ k))
          ≤ 4 * (M * (2 * affDegCodim (elemSymm n (2 ^ k)) (R_hl (1 / (M : ℚ))))) := Nat.mul_le_mul_left 4 h1
        _ = 8 * (M * affDegCodim (elemSymm n (2 ^ k)) (R_hl (1 / (M : ℚ)))) := by ring
    have h3 : 3 * M * n ≤ 4 * (M * (n - 2 ^ k)) := by
      calc 3 * M * n = M * (3 * n) := by ring
        _ ≤ M * (4 * (n - 2 ^ k)) := Nat.mul_le_mul_left M h3n4
        _ = 4 * (M * (n - 2 ^ k)) := by ring
    exact le_trans h3 (le_trans h2 (Nat.mul_le_mul_left 8 hub_nat))
  have hchain_r : (3 : ℝ) * (M : ℝ) * (n : ℝ) ≤ (8 : ℝ) * (F.andSize : ℝ) := by
    exact_mod_cast hchain
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  -- `(3/8) * (1/6000) = 3/48000 = 1/16000`!
  nlinarith

end Part2B_FullAdderTreeAndSeparation

/-! ============================================================================
    PART 3: POSITIVE LIFTING OF `Ω(n · √(log n / log log n))` TO `k`-SHARED-GATE
    ARBITRARY-FAN-OUT `{∧, ⊕, 1}` DAGs (`reuse(C) ≤ k`, `B = ∞`)
    ============================================================================ -/

section Part3_KSharedGateDAGLifting

/-- A `{∧, ⊕, 1}` formula over `U` with **unbounded fan-out references** `.ref j` (`j : Fin k`,
`B = ∞`) to `k` shared sub-gates! -/
inductive SharedRefFormula (U : Type u) [AddCommGroup U] [Module F2 U] (k : ℕ) where
  | aff (L : U →ₗ[F2] F2) (c : F2)
  | ref (j : Fin k)
  | xor (A B : SharedRefFormula U k)
  | mul (A B : SharedRefFormula U k)

namespace SharedRefFormula

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- Evaluate a `SharedRefFormula U k` given the Boolean functions `g : Fin k → U → F2` of the
`k` shared gates. -/
def evalRef {k : ℕ} (g : Fin k → U → F2) : SharedRefFormula U k → U → F2
  | .aff L c => fun x => L x + c
  | .ref j => g j
  | .xor A B => fun x => A.evalRef g x + B.evalRef g x
  | .mul A B => fun x => A.evalRef g x * B.evalRef g x

/-- Exact AND-gate count inside a `SharedRefFormula U k` (references `.ref j` cost `0` AND gates
regardless of fan-out `B = ∞`!). -/
def andSize {k : ℕ} : SharedRefFormula U k → ℕ
  | .aff _ _ => 0
  | .ref _ => 0
  | .xor A B => A.andSize + B.andSize
  | .mul A B => A.andSize + B.andSize + 1

/-- Specialize all `.ref j` occurrences to fixed Boolean constants `b j : F2`, yielding an
ordinary `SharedMultFormula U` with the exact same `andSize`! -/
def specialize {k : ℕ} (b : Fin k → F2) : SharedRefFormula U k → SharedMultFormula U
  | .aff L c => .aff L c
  | .ref j => .aff 0 (b j)
  | .xor A B => .xor (A.specialize b) (B.specialize b)
  | .mul A B => .mul (A.specialize b) (B.specialize b)

lemma specialize_andSize {k : ℕ} (b : Fin k → F2) (F : SharedRefFormula U k) :
    (F.specialize b).andSize = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | ref _ => rfl
  | xor A B ihA ihB => simp only [specialize, SharedMultFormula.andSize, andSize, ihA, ihB]
  | mul A B ihA ihB => simp only [specialize, SharedMultFormula.andSize, andSize, ihA, ihB]

lemma specialize_eval_eq {k : ℕ} (g : Fin k → U → F2) (F : SharedRefFormula U k) (x : U) :
    (F.specialize (fun j => g j x)).eval x = F.evalRef g x := by
  induction F with
  | aff _ _ => rfl
  | ref _ => simp [specialize, SharedMultFormula.eval, evalRef]
  | xor A B ihA ihB => simp only [specialize, SharedMultFormula.eval, evalRef, ihA, ihB]
  | mul A B ihA ihB => simp only [specialize, SharedMultFormula.eval, evalRef, ihA, ihB]

/-- **Exact Boolean Indicator Decomposition Over `{0, 1}^k`:**
`F.evalRef g x = ∑_{b ∈ 𝔽₂^k} (∏_{j < k} (g_j(x) + b_j + 1)) · (F.specialize b).eval x`! -/
lemma evalRef_eq_indicator_sum {k : ℕ} (g : Fin k → U → F2) (F : SharedRefFormula U k) (x : U) :
    F.evalRef g x =
      ∑ b : Fin k → F2, (∏ j : Fin k, (g j x + b j + 1)) * (F.specialize b).eval x := by
  let b₀ : Fin k → F2 := fun j => g j x
  rw [Finset.sum_eq_single b₀]
  · have hprod1 : (∏ j : Fin k, (g j x + b₀ j + 1)) = 1 :=
      Finset.prod_eq_one fun j _ => by dsimp only [b₀]; rw [f2_add_self, zero_add]
    rw [hprod1, one_mul, specialize_eval_eq]
  · intro b _ hne
    have hex : ∃ j : Fin k, b j ≠ g j x := by
      by_contra hall; push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    have hzero : g j₀ x + b j₀ + 1 = 0 := by
      rcases f2_eq_zero_or_one (g j₀ x) with hg | hg <;>
      rcases f2_eq_zero_or_one (b j₀) with hb | hb <;>
      simp_all [f2_add_self]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ b₀) hnot

end SharedRefFormula

/-- **Arbitrary-Fan-Out `k`-Shared-Gate `{∧, ⊕, 1}` DAG (`KSharedGateDAG U k`, `reuse(C) ≤ k`, `B = ∞`):**
A topological DAG with `k` shared gates `g_0, ..., g_{k-1}` of **UNBOUNDED fan-out `B = ∞`**
(removing these `k` shared gates leaves a forest of `SharedMultFormula`s) and exact total AND count
`(∑ j : Fin k, (C.shared j).andSize) + C.out.andSize`. -/
structure KSharedGateDAG (U : Type u) [AddCommGroup U] [Module F2 U] (k : ℕ) where
  shared : ∀ j : Fin k, SharedRefFormula U j.val
  out : SharedRefFormula U k

namespace KSharedGateDAG

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- Structural topological evaluation of the first `m ≤ k` shared gates (zero `WellFounded`!). -/
def evalPrefix {k : ℕ} (C : KSharedGateDAG U k) : ∀ (m : ℕ), m ≤ k → Fin m → U → F2
  | 0, _, i => i.elim0
  | m + 1, hm, i =>
    if hi : i.val < m then
      C.evalPrefix m (Nat.le_of_succ_le hm) ⟨i.val, hi⟩
    else
      (C.shared ⟨m, hm⟩).evalRef (C.evalPrefix m (Nat.le_of_succ_le hm))

/-- Boolean function computed at shared gate `j : Fin k`. -/
def evalGate {k : ℕ} (C : KSharedGateDAG U k) (j : Fin k) : U → F2 :=
  C.evalPrefix k le_rfl j

/-- Output Boolean function computed by the `k`-shared-gate DAG `C`. -/
def eval {k : ℕ} (C : KSharedGateDAG U k) (x : U) : F2 :=
  C.out.evalRef C.evalGate x

/-- Exact total AND-gate count of `C` (each shared gate counted once; references cost `0` ANDs!). -/
def andSize {k : ℕ} (C : KSharedGateDAG U k) : ℕ :=
  (∑ j : Fin k, (C.shared j).andSize) + C.out.andSize

private lemma evalPrefix_eq_of_le {k : ℕ} (C : KSharedGateDAG U k) :
    ∀ (m₂ : ℕ) (hm₂ : m₂ ≤ k) (m₁ : ℕ) (hm₁₂ : m₁ ≤ m₂) (i : Fin m₁),
      C.evalPrefix m₂ hm₂ ⟨i.val, lt_of_lt_of_le i.isLt hm₁₂⟩ =
        C.evalPrefix m₁ (le_trans hm₁₂ hm₂) i := by
  intro m₂
  induction m₂ with
  | zero =>
    intro hm₂ m₁ hm₁₂ i
    have hm10 : m₁ = 0 := by omega
    subst hm10; exact i.elim0
  | succ m₂ ih =>
    intro hm₂ m₁ hm₁₂ i
    by_cases heq : m₁ = m₂ + 1
    · subst heq; rfl
    · have hle : m₁ ≤ m₂ := by omega
      have hlt : i.val < m₂ := lt_of_lt_of_le i.isLt hle
      dsimp only [evalPrefix]
      rw [dif_pos hlt]
      exact ih (Nat.le_of_succ_le hm₂) m₁ hle i

lemma evalGate_eq {k : ℕ} (C : KSharedGateDAG U k) (j : Fin k) :
    C.evalGate j =
      (C.shared j).evalRef (fun i : Fin j.val => C.evalGate ⟨i.val, lt_trans i.isLt j.isLt⟩) := by
  unfold evalGate
  have h1 := C.evalPrefix_eq_of_le k le_rfl (j.val + 1) j.isLt ⟨j.val, Nat.lt_succ_self j.val⟩
  have hj_eq : (⟨j.val, lt_of_lt_of_le (Nat.lt_succ_self j.val) j.isLt⟩ : Fin k) = j := Fin.ext rfl
  rw [hj_eq] at h1
  rw [h1]
  dsimp only [evalPrefix]
  rw [dif_neg (by omega)]
  have hpref : C.evalPrefix j.val (Nat.le_of_succ_le j.isLt) =
      fun i : Fin j.val => C.evalPrefix k le_rfl ⟨i.val, lt_trans i.isLt j.isLt⟩ := by
    funext i
    exact (C.evalPrefix_eq_of_le k le_rfl j.val (le_of_lt j.isLt) i).symm
  rw [hpref]

end KSharedGateDAG

private def sharedRestrictAff {U : Type u} [AddCommGroup U] [Module F2 U]
    (a : U) (W : Submodule F2 U) : SharedMultFormula U → SharedMultFormula W
  | .aff L c => .aff (L.comp W.subtype) (L a + c)
  | .xor A B => .xor (sharedRestrictAff a W A) (sharedRestrictAff a W B)
  | .mul A B => .mul (sharedRestrictAff a W A) (sharedRestrictAff a W B)

private lemma sharedRestrictAff_andSize {U : Type u} [AddCommGroup U] [Module F2 U]
    (a : U) (W : Submodule F2 U) (F : SharedMultFormula U) :
    (sharedRestrictAff a W F).andSize = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | xor A B ihA ihB => simp only [sharedRestrictAff, SharedMultFormula.andSize, ihA, ihB]
  | mul A B ihA ihB => simp only [sharedRestrictAff, SharedMultFormula.andSize, ihA, ihB]

private lemma sharedRestrictAff_eval {U : Type u} [AddCommGroup U] [Module F2 U]
    (a : U) (W : Submodule F2 U) (F : SharedMultFormula U) (w : W) :
    (sharedRestrictAff a W F).eval w = F.eval (a + w.val) := by
  induction F with
  | aff L c =>
    simp only [sharedRestrictAff, SharedMultFormula.eval, LinearMap.comp_apply,
      Submodule.coe_subtype, map_add]
    ring
  | xor A B ihA ihB => simp only [sharedRestrictAff, SharedMultFormula.eval, ihA, ihB]
  | mul A B ihA ihB => simp only [sharedRestrictAff, SharedMultFormula.eval, ihA, ihB]

private lemma isSumOfAffineProducts_comp_aff {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module F2 V₁] [AddCommGroup V₂] [Module F2 V₂]
    {d : ℕ} {f : V₂ → F2} (hf : IsSumOfAffineProducts d f)
    (b : V₂) (φ : V₁ →ₗ[F2] V₂) :
    IsSumOfAffineProducts d (fun x : V₁ => f (b + φ x)) := by
  rcases hf with ⟨N, k, L, c, hk, hrepr⟩
  refine ⟨N, k, fun i j => (L i j).comp φ, fun i j => L i j b + c i j, hk, fun x => ?_⟩
  dsimp only
  rw [hrepr (b + φ x)]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [LinearMap.comp_apply, map_add]; ring

private lemma isSumOfAffineProducts_finset_prod {W ι : Type*}
    [AddCommGroup W] [Module F2 W]
    (s : Finset ι) (d : ι → ℕ) (f : ι → W → F2)
    (hf : ∀ i ∈ s, IsSumOfAffineProducts (d i) (f i)) :
    IsSumOfAffineProducts (∑ i ∈ s, d i) (fun w => ∏ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact IsSumOfAffineProducts.of_const 0 1
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Sequential subspace restriction: simultaneously reduces ALL formulas in `Fs` to degree
`< R_hl α'` at total codimension `≤ α' * ∑_{F ∈ Fs} F.andSize`! -/
private lemma sequential_hl_degLt_restrict {α' : ℚ} (hα'_pos : 0 < α')
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U] :
    ∀ (Fs : List (SharedMultFormula U)),
      ∃ (c : ℕ) (a : U) (W : Submodule F2 U),
        Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
        (c : ℝ) ≤ (α' : ℝ) * ((Fs.map SharedMultFormula.andSize).sum : ℝ) ∧
        ∀ F ∈ Fs, IsSumOfAffineProducts (R_hl α' - 1) (fun w : W => F.eval (a + w.val)) := by
  intro Fs
  induction Fs with
  | nil =>
    refine ⟨0, 0, ⊤, by simp, by simp, fun _ h => absurd h List.not_mem_nil⟩
  | cons F Fs ih =>
    obtain ⟨c₁, a₁, W₁, hdim₁, hc₁, hpoly₁⟩ := ih
    let F₁ : SharedMultFormula W₁ := sharedRestrictAff a₁ W₁ F
    obtain ⟨c₂, ⟨a₂, W₂, hdim₂, hpoly₂⟩, hc₂_dyad⟩ := dyadic_deg_codim (dyadIdx α') F₁
    have hc₂ : (c₂ : ℝ) ≤ (α' : ℝ) * (F.andSize : ℝ) := by
      have hα_le : (α_dyad (dyadIdx α') : ℝ) ≤ (α' : ℝ) := by
        exact_mod_cast α_dyad_dyadIdx_le hα'_pos
      have hsz : F₁.andSize = F.andSize := sharedRestrictAff_andSize a₁ W₁ F
      rw [hsz] at hc₂_dyad
      have hnn : (0 : ℝ) ≤ (F.andSize : ℝ) := Nat.cast_nonneg _
      nlinarith only [hc₂_dyad, hα_le, hnn]
    let φ : W₂ →ₗ[F2] U := W₁.subtype.comp W₂.subtype
    have hinj : Function.Injective φ := (Submodule.injective_subtype W₁).comp (Submodule.injective_subtype W₂)
    let W₃ : Submodule F2 U := LinearMap.range φ
    let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective φ hinj
    have hdim₃ : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.finrank_eq.symm
    have he_val : ∀ w : W₃, ((e.symm w : W₂) : W₁).val = w.val := fun w => by
      have h := congrArg Subtype.val (e.apply_symm_apply w)
      exact h
    let a₃ : U := a₁ + a₂.val
    refine ⟨c₁ + c₂, a₃, W₃, by omega, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      nlinarith only [hc₁, hc₂]
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hmem
      · have hcomp := isSumOfAffineProducts_comp_aff hpoly₂ 0 e.symm.toLinearMap
        have hfun : (fun w : W₃ => G.eval (a₃ + w.val)) =
            (fun w : W₃ => F₁.eval (a₂ + (0 + e.symm.toLinearMap w))) := by
          funext w
          simp only [zero_add, LinearEquiv.coe_toLinearMap, F₁, sharedRestrictAff_eval,
            Submodule.coe_add, he_val, a₃, add_assoc]
        rwa [hfun]
      · have hG₁ := hpoly₁ G hmem
        have hcomp := isSumOfAffineProducts_comp_aff hG₁ a₂ (W₂.subtype.comp e.symm.toLinearMap)
        have hfun : (fun w : W₃ => G.eval (a₃ + w.val)) =
            (fun w : W₃ => G.eval (a₁ + (a₂ + (W₂.subtype.comp e.symm.toLinearMap) w).val)) := by
          funext w
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
            Submodule.coe_add, he_val, a₃, add_assoc]
        rwa [hfun]

private lemma sum_two_pow_fin (m : ℕ) : (∑ i : Fin m, 2 ^ i.val) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
    omega

private lemma list_sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- **HEADLINE THEOREM (PART 3 — `k`-Shared-Gate Arbitrary-Fan-Out DAG Degree-Codimension Bound):**
For EVERY `k : ℕ`, EVERY rational `α > 0`, EVERY finite-dimensional `𝔽₂`-vector space `U`, and
EVERY `k`-shared-gate arbitrary-fan-out `{∧, ⊕, 1}` DAG `C : KSharedGateDAG U k`:
  **`(affDegCodim C.eval (2 ^ k * R_hl (α / (2 : ℚ) ^ (k + 1))) : ℝ) ≤ (α : ℝ) * (C.andSize : ℝ)`**! -/
theorem k_shared_gate_dag_degCodim_bound
    {k : ℕ} {α : ℚ} (hα_pos : 0 < α)
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (C : KSharedGateDAG U k) :
    (affDegCodim C.eval (2 ^ k * R_hl (α / (2 : ℚ) ^ (k + 1))) : ℝ) ≤
      (α : ℝ) * (C.andSize : ℝ) := by
  classical
  let α' : ℚ := α / (2 : ℚ) ^ (k + 1)
  have hα'_pos : 0 < α' := div_pos hα_pos (by positivity)
  let R : ℕ := R_hl α'
  have hR_ge3 : 3 ≤ R := R_hl_ge_three α'
  -- Build the list of all `≤ 2^(k+1) - 1` specialized `SharedMultFormula`s:
  let specList : ∀ {m : ℕ}, SharedRefFormula U m → List (SharedMultFormula U) :=
    fun F => (Finset.univ : Finset (Fin _ → F2)).toList.map F.specialize
  have hspec_mem : ∀ {m : ℕ} (F : SharedRefFormula U m) (b : Fin m → F2),
      F.specialize b ∈ specList F := fun F b =>
    List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), rfl⟩
  have hspec_sum : ∀ {m : ℕ} (F : SharedRefFormula U m),
      ((specList F).map SharedMultFormula.andSize).sum = 2 ^ m * F.andSize := by
    intro m F
    dsimp only [specList]
    rw [List.map_map]
    have hconst : (List.map (SharedMultFormula.andSize ∘ F.specialize)
        (Finset.univ : Finset (Fin m → F2)).toList) =
        List.replicate (Finset.univ : Finset (Fin m → F2)).toList.length F.andSize := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun y hy => ?_⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      exact SharedRefFormula.specialize_andSize b F
    rw [hconst, List.sum_replicate, smul_eq_mul, Finset.length_toList, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  let allSpecs : List (SharedMultFormula U) :=
    ((List.finRange k).flatMap fun j => specList (C.shared j)) ++ specList C.out
  have hall_sum_le : (allSpecs.map SharedMultFormula.andSize).sum ≤ 2 ^ k * C.andSize := by
    dsimp only [allSpecs]
    rw [List.map_append, List.sum_append, hspec_sum C.out]
    have hflat : (((List.finRange k).flatMap fun j => specList (C.shared j)).map
        SharedMultFormula.andSize).sum =
        ∑ j : Fin k, 2 ^ j.val * (C.shared j).andSize := by
      rw [list_sum_map_flatMap]
      have hmap : ((List.finRange k).map fun j => ((specList (C.shared j)).map
          SharedMultFormula.andSize).sum) =
          (List.finRange k).map fun j => 2 ^ j.val * (C.shared j).andSize :=
        List.map_congr_left fun j _ => hspec_sum (C.shared j)
      rw [hmap, ← List.sum_ofFn]
      congr 1
      rw [List.ofFn_eq_map]
    rw [hflat, KSharedGateDAG.andSize, mul_add, Finset.mul_sum]
    refine Nat.add_le_add_right ?_ _
    refine Finset.sum_le_sum fun j _ => ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (le_of_lt j.isLt))
  obtain ⟨c, a, W, hdim, hc_le, hpoly_all⟩ := sequential_hl_degLt_restrict hα'_pos allSpecs
  -- Degree induction: `deg(C.evalGate ⟨m, hm⟩ |_{a + W}) ≤ 2^m * (R - 1)` for all `m < k`!
  have hgate_deg : ∀ (m : ℕ) (hm : m < k),
      IsSumOfAffineProducts (2 ^ m * (R - 1)) (fun w : W => C.evalGate ⟨m, hm⟩ (a + w.val)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have heq_fn : (fun w : W => C.evalGate ⟨m, hm⟩ (a + w.val)) =
          fun w : W => ∑ b : Fin m → F2,
            (∏ i : Fin m, (C.evalGate ⟨i.val, lt_trans i.isLt hm⟩ (a + w.val) + b i + 1)) *
              ((C.shared ⟨m, hm⟩).specialize b).eval (a + w.val) := by
        funext w
        rw [KSharedGateDAG.evalGate_eq C ⟨m, hm⟩, SharedRefFormula.evalRef_eq_indicator_sum]
      rw [heq_fn]
      refine IsSumOfAffineProducts.finset_sum Finset.univ _ fun b _ => ?_
      have hprod_deg : IsSumOfAffineProducts (∑ i : Fin m, 2 ^ i.val * (R - 1))
          (fun w : W => ∏ i : Fin m, (C.evalGate ⟨i.val, lt_trans i.isLt hm⟩ (a + w.val) + b i + 1)) := by
        refine isSumOfAffineProducts_finset_prod Finset.univ (fun i : Fin m => 2 ^ i.val * (R - 1)) _ fun i _ => ?_
        have hi := ih i.val i.isLt (lt_trans i.isLt hm)
        have hconst : IsSumOfAffineProducts (2 ^ i.val * (R - 1)) (fun _ : W => b i + 1) :=
          IsSumOfAffineProducts.of_const _ _
        have hadd := hi.add hconst
        simpa [add_assoc] using hadd
      have hspec_in : (C.shared ⟨m, hm⟩).specialize b ∈ allSpecs := by
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨m, hm⟩, List.mem_finRange _, hspec_mem _ b⟩)
      have hF_deg : IsSumOfAffineProducts (R - 1)
          (fun w : W => ((C.shared ⟨m, hm⟩).specialize b).eval (a + w.val)) :=
        hpoly_all _ hspec_in
      have hdeg_eq : (∑ i : Fin m, 2 ^ i.val * (R - 1)) + (R - 1) = 2 ^ m * (R - 1) := by
        rw [← Finset.sum_mul, sum_two_pow_fin]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        calc (2 ^ m - 1) * (R - 1) + (R - 1) = (2 ^ m - 1 + 1) * (R - 1) := by ring
          _ = 2 ^ m * (R - 1) := by rw [Nat.sub_add_cancel h1]
      exact (hprod_deg.mul hF_deg).mono (le_of_eq hdeg_eq)
  -- Output formula `C.eval` has degree `≤ 2^k * (R - 1) ≤ 2^k * R - 1` on `a + W`!
  have hout_deg : IsSumOfAffineProducts (2 ^ k * R - 1) (fun w : W => C.eval (a + w.val)) := by
    have heq_out : (fun w : W => C.eval (a + w.val)) =
        fun w : W => ∑ b : Fin k → F2,
          (∏ i : Fin k, (C.evalGate i (a + w.val) + b i + 1)) * (C.out.specialize b).eval (a + w.val) := by
      funext w
      unfold KSharedGateDAG.eval
      exact SharedRefFormula.evalRef_eq_indicator_sum C.evalGate C.out (a + w.val)
    rw [heq_out]
    have hdeg_le : 2 ^ k * (R - 1) ≤ 2 ^ k * R - 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      rw [Nat.mul_sub_left_distrib, mul_one]; omega
    refine (IsSumOfAffineProducts.finset_sum Finset.univ _ fun b _ => ?_).mono hdeg_le
    have hprod_deg : IsSumOfAffineProducts (∑ i : Fin k, 2 ^ i.val * (R - 1))
        (fun w : W => ∏ i : Fin k, (C.evalGate i (a + w.val) + b i + 1)) := by
      refine isSumOfAffineProducts_finset_prod Finset.univ (fun i : Fin k => 2 ^ i.val * (R - 1)) _ fun i _ => ?_
      have hi := hgate_deg i.val i.isLt
      have hconst : IsSumOfAffineProducts (2 ^ i.val * (R - 1)) (fun _ : W => b i + 1) :=
        IsSumOfAffineProducts.of_const _ _
      simpa [add_assoc] using hi.add hconst
    have hspec_in : C.out.specialize b ∈ allSpecs :=
      List.mem_append_right _ (hspec_mem C.out b)
    have hF_deg : IsSumOfAffineProducts (R - 1)
        (fun w : W => (C.out.specialize b).eval (a + w.val)) :=
      hpoly_all _ hspec_in
    have hdeg_eq : (∑ i : Fin k, 2 ^ i.val * (R - 1)) + (R - 1) = 2 ^ k * (R - 1) := by
      rw [← Finset.sum_mul, sum_two_pow_fin]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      calc (2 ^ k - 1) * (R - 1) + (R - 1) = (2 ^ k - 1 + 1) * (R - 1) := by ring
        _ = 2 ^ k * (R - 1) := by rw [Nat.sub_add_cancel h1]
    exact (hprod_deg.mul hF_deg).mono (le_of_eq hdeg_eq)
  have hcod_le : affDegCodim C.eval (2 ^ k * R) ≤ c :=
    Nat.find_min' (hasDegLtRestriction_exists C.eval (2 ^ k * R)) ⟨a, W, hdim, hout_deg⟩
  have hcodR : (affDegCodim C.eval (2 ^ k * R) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcod_le
  have hallR : ((allSpecs.map SharedMultFormula.andSize).sum : ℝ) ≤
      (2 : ℝ) ^ k * (C.andSize : ℝ) := by exact_mod_cast hall_sum_le
  have hα'R : (α' : ℝ) = (α : ℝ) / (2 : ℝ) ^ (k + 1) := by dsimp only [α']; push_cast; rfl
  have hα'R_pos : (0 : ℝ) < (α' : ℝ) := by exact_mod_cast hα'_pos
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hαR_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
  have hsz_nn : (0 : ℝ) ≤ (C.andSize : ℝ) := Nat.cast_nonneg _
  have hmul_le : (α' : ℝ) * ((2 : ℝ) ^ k * (C.andSize : ℝ)) ≤ (α : ℝ) * (C.andSize : ℝ) := by
    rw [hα'R, pow_succ]
    have heq : (α : ℝ) / ((2 : ℝ) ^ k * 2) * ((2 : ℝ) ^ k * (C.andSize : ℝ)) =
        (1 / 2 : ℝ) * ((α : ℝ) * (C.andSize : ℝ)) := by
      field_simp [ne_of_gt h2k_pos]
    rw [heq]
    nlinarith only [hαR_pos, hsz_nn]
  have hstep1 : (c : ℝ) ≤ (α' : ℝ) * ((2 : ℝ) ^ k * (C.andSize : ℝ)) :=
    le_trans hc_le (mul_le_mul_of_nonneg_left hallR (le_of_lt hα'R_pos))
  exact le_trans hcodR (le_trans hstep1 hmul_le)

/-- **HEADLINE THEOREM (PART 3 — Uniform Superlinear `Ω((n / 2^k) · √(log n / log log n))` Lower Bound
for Arbitrary-Fan-Out `k`-Shared-Gate `{∧, ⊕, 1}` DAGs!):**
For EVERY integer `n ≥ N₀_hl`, EVERY `k : ℕ` satisfying `2 ^ k * Nat.sqrt n ≤ n / 8` (which holds
uniformly for ALL `k ≤ (1/2 - δ) log₂ log n` — and even all `k ≤ (1/2) log₂ n - 4`!), and EVERY
`k`-shared-gate arbitrary-fan-out DAG `C : KSharedGateDAG (Fin n → F2) k` computing
`elemSymm n (2 ^ (Nat.log 2 (n / 4)))`:
  **`(C.andSize : ℝ) ≥ (1 / 32000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ k) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))`**! -/
theorem k_shared_gate_dag_superlinear_omega_n
    (n k : ℕ) (hn : N₀_hl ≤ n) (hk : 2 ^ k * Nat.sqrt n ≤ n / 8)
    (C : KSharedGateDAG (Fin n → F2) k)
    (hC : ∀ x, C.eval x = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x) :
    (C.andSize : ℝ) ≥
      (1 / 32000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ k) *
        Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  set d := Nat.log 2 (n / 4)
  have hn_big : 1000 ≤ n := le_trans (by
    have h3e19 : (1000 : ℝ) ≤ Real.exp (3 * (10 : ℝ) ^ 19) := by
      have h1 : (1000 : ℝ) ≤ 3 * (10 : ℝ) ^ 19 + 1 := by norm_num
      exact le_trans h1 (Real.add_one_le_exp _)
    have hceil : (1000 : ℝ) ≤ (N₀_hl : ℝ) := le_trans h3e19 (Nat.le_ceil _)
    exact_mod_cast hceil) hn
  have h2d_le : 2 ^ d ≤ n / 4 := Nat.pow_log_le_self 2 (by omega)
  have h2d_gt : n / 8 < 2 ^ d := by
    have hlt : n / 4 < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / 4)
    rw [pow_succ] at hlt; omega
  have hd_ge1 : 1 ≤ d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    rw [hd0', pow_zero] at h2d_gt; omega
  obtain ⟨M, hM_ge10, hR_le_sqrt, _, hM_lb⟩ := hl_choose_M_bounds hn
  have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  let α : ℚ := ((2 ^ (k + 1) : ℕ) : ℚ) / (M : ℚ)
  have hα_pos : 0 < α := div_pos (by positivity) hM_posQ
  have hα_div : α / (2 : ℚ) ^ (k + 1) = 1 / (M : ℚ) := by
    dsimp only [α]
    have h2pos : ((2 : ℚ) ^ (k + 1)) ≠ 0 := by positivity
    push_cast
    field_simp [h2pos, ne_of_gt hM_posQ]
  have hdeg_le : 2 ^ k * R_hl (α / (2 : ℚ) ^ (k + 1)) ≤ 2 ^ d := by
    rw [hα_div]
    exact le_trans (Nat.mul_le_mul_left (2 ^ k) hR_le_sqrt) (le_trans hk (le_of_lt h2d_gt))
  have hfeq : C.eval = elemSymm n (2 ^ d) := funext hC
  have hB := k_shared_gate_dag_degCodim_bound hα_pos C
  rw [hfeq] at hB
  have hanti : affDegCodim (elemSymm n (2 ^ d)) (2 ^ d) ≤
      affDegCodim (elemSymm n (2 ^ d)) (2 ^ k * R_hl (α / (2 : ℚ) ^ (k + 1))) :=
    affDegCodim_anti (elemSymm n (2 ^ d)) hdeg_le
  have h2d_even : 2 ^ d = 2 * (2 ^ (d - 1)) := by
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [hd', Nat.succ_sub_one, pow_succ, mul_comm]
  have hm_pos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpf : n - 2 ^ d ≤ 2 * affDegCodim (elemSymm n (2 ^ d)) (2 ^ d) := by
    rw [h2d_even]
    exact elemSymm_even_affDegCodim_ge_half_sub hm_pos (by omega)
  have h3n8_nat : 3 * n ≤ 8 * affDegCodim (elemSymm n (2 ^ d)) (2 ^ k * R_hl (α / (2 : ℚ) ^ (k + 1))) := by
    have h1 : n - 2 ^ d ≤ 2 * affDegCodim (elemSymm n (2 ^ d)) (2 ^ k * R_hl (α / (2 : ℚ) ^ (k + 1))) :=
      le_trans hpf (Nat.mul_le_mul_left 2 hanti)
    omega
  have h3n8_r : (3 : ℝ) * (n : ℝ) ≤
      (8 : ℝ) * (affDegCodim (elemSymm n (2 ^ d)) (2 ^ k * R_hl (α / (2 : ℚ) ^ (k + 1))) : ℝ) := by
    exact_mod_cast h3n8_nat
  have hαR : (α : ℝ) = (2 * (2 : ℝ) ^ k) / (M : ℝ) := by
    dsimp only [α]; push_cast; rw [pow_succ]; ring
  rw [hαR] at hB
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h2k_posR : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hchain : (3 : ℝ) * (M : ℝ) * (n : ℝ) ≤ 16 * (2 : ℝ) ^ k * (C.andSize : ℝ) := by
    have h1 : (3 : ℝ) * (n : ℝ) ≤ 8 * ((2 * (2 : ℝ) ^ k) / (M : ℝ) * (C.andSize : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hM_posR)
    have h3 : (M : ℝ) * (8 * (2 * (2 : ℝ) ^ k / (M : ℝ) * (C.andSize : ℝ))) =
        16 * (2 : ℝ) ^ k * (C.andSize : ℝ) := by
      field_simp [ne_of_gt hM_posR]; ring
    linarith
  have hdiv : (3 : ℝ) * (M : ℝ) * ((n : ℝ) / (2 : ℝ) ^ k) ≤ 16 * (C.andSize : ℝ) := by
    rw [show (3 : ℝ) * (M : ℝ) * ((n : ℝ) / (2 : ℝ) ^ k) =
        ((3 : ℝ) * (M : ℝ) * (n : ℝ)) / (2 : ℝ) ^ k by ring, div_le_iff₀ h2k_posR]
    linarith
  have hfrac_nn : (0 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ k := by positivity
  -- `(3 / 16) * (1 / 6000) = 1 / 32000`!
  nlinarith

/-- **Explicit Fixed-`k` Superlinear Corollary (`k_shared_gate_dag_fixed_k_sqrt_log`):**
For EVERY fixed `k : ℕ`, EVERY `n ≥ max N₀_hl (100 * 4 ^ k)` and EVERY `k`-shared-gate
arbitrary-fan-out DAG `C : KSharedGateDAG (Fin n → F2) k` computing
`elemSymm n (2 ^ (Nat.log 2 (n / 4)))`:
  **`(C.andSize : ℝ) ≥ (1 / (32000 * (2 : ℝ) ^ k)) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))`**! -/
theorem k_shared_gate_dag_fixed_k_sqrt_log
    (k n : ℕ) (hn : max N₀_hl (100 * 4 ^ k) ≤ n)
    (C : KSharedGateDAG (Fin n → F2) k)
    (hC : ∀ x, C.eval x = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x) :
    (C.andSize : ℝ) ≥
      (1 / (32000 * (2 : ℝ) ^ k)) * (n : ℝ) *
        Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  have hn_hl : N₀_hl ≤ n := le_trans (le_max_left _ _) hn
  have hn_4k : 100 * 4 ^ k ≤ n := le_trans (le_max_right _ _) hn
  have hk_cond : 2 ^ k * Nat.sqrt n ≤ n / 8 := by
    have hsq : (2 ^ k * Nat.sqrt n) ^ 2 ≤ (n / 8) ^ 2 := by
      have h1 : (Nat.sqrt n) ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
      have h2 : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h3 : (2 ^ k * Nat.sqrt n) ^ 2 ≤ 4 ^ k * n := by
        rw [mul_pow, h2]; exact Nat.mul_le_mul_left (4 ^ k) h1
      have h4 : 100 * (4 ^ k * n) ≤ n * n := by
        calc 100 * (4 ^ k * n) = (100 * 4 ^ k) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hn_4k
      have h5 : 100 * (2 ^ k * Nat.sqrt n) ^ 2 ≤ n * n :=
        le_trans (Nat.mul_le_mul_left 100 h3) h4
      have h6 : 8 * (n / 8) + 8 ≥ n := by omega
      have h7 : 100 * (2 ^ k * Nat.sqrt n) ^ 2 ≤ (8 * (n / 8) + 8) ^ 2 := by
        have : n * n ≤ (8 * (n / 8) + 8) ^ 2 := by nlinarith
        exact le_trans h5 this
      have hn100 : 100 ≤ n := le_trans (by have := Nat.one_le_pow k 4 (by norm_num); omega) hn_4k
      have hdiv_ge : 12 ≤ n / 8 := by omega
      nlinarith
    rw [sq, sq] at hsq
    by_contra hlt
    push Not at hlt
    have : n / 8 * (n / 8) < 2 ^ k * Nat.sqrt n * (2 ^ k * Nat.sqrt n) := Nat.mul_lt_mul'' hlt hlt
    omega
  have hmain := k_shared_gate_dag_superlinear_omega_n n k hn_hl hk_cond C hC
  have hrearr : (1 / 32000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ k) =
      (1 / (32000 * (2 : ℝ) ^ k)) * (n : ℝ) := by ring
  rwa [hrearr] at hmain

/-- **Superlinear `ω(n)` Corollary Up To `k ≤ (1/2 - δ) log₂ log n` Arbitrary-Fan-Out Shared Gates:**
For EVERY `δ > 0` and EVERY arbitrarily large linear factor `A : ℝ`, there exists `N : ℕ` such that
for EVERY `n ≥ N`, EVERY `k : ℕ` with `(2 : ℝ) ^ k ≤ (Real.log (n : ℝ)) ^ (1 / 2 - δ)`, and EVERY
`k`-shared-gate arbitrary-fan-out `{∧, ⊕, 1}` DAG `C : KSharedGateDAG (Fin n → F2) k` computing
`elemSymm n (2 ^ (Nat.log 2 (n / 4)))`:
  **`(C.andSize : ℝ) ≥ A * (n : ℝ)`**! -/
theorem k_shared_gate_dag_superlinear_up_to_half_loglog
    {δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    ∃ N : ℕ, ∀ (n k : ℕ), N ≤ n →
      (2 : ℝ) ^ k ≤ (Real.log (n : ℝ)) ^ (1 / 2 - δ) →
      ∀ (C : KSharedGateDAG (Fin n → F2) k),
        (∀ x, C.eval x = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x) →
        (C.andSize : ℝ) ≥ A * (n : ℝ) := by
  let B : ℝ := max 1 A
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 A)
  have hA_le_B : A ≤ B := le_max_right 1 A
  let L₀ : ℝ := max 100 ((32000 * B / Real.sqrt δ) ^ (2 / δ))
  let N : ℕ := max N₀_hl (Nat.ceil (Real.exp L₀))
  refine ⟨N, fun n k hn hk_r C hC => ?_⟩
  have hn_hl : N₀_hl ≤ n := le_trans (le_max_left _ _) hn
  have hn_exp : Real.exp L₀ ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hL_ge : L₀ ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos L₀) hn_exp
    rwa [Real.log_exp] at this
  set L : ℝ := Real.log (n : ℝ)
  have hL_ge100 : (100 : ℝ) ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos L₀) hn_exp
  -- Step 1: Verify `2 ^ k * Nat.sqrt n ≤ n / 8` (since `2^k ≤ L ≤ 4 * n^(1/4)` and `n ≥ N₀_hl`)!
  have h2k_le_L : (2 : ℝ) ^ k ≤ L := by
    have hpow : L ^ (1 / 2 - δ) ≤ L ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by linarith)
    rw [Real.rpow_one] at hpow
    exact le_trans hk_r hpow
  have hL_le_4n14 : L ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
      linarith
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hn_ge_1e10 : (10 : ℝ) ^ 10 ≤ (n : ℝ) := by
    have h1 : (10 : ℝ) ^ 10 ≤ 3 * (10 : ℝ) ^ 19 + 1 := by norm_num
    have h2 : (10 : ℝ) ^ 10 ≤ Real.exp (3 * (10 : ℝ) ^ 19) := le_trans h1 (Real.add_one_le_exp _)
    have h3 : (10 : ℝ) ^ 10 ≤ (N₀_hl : ℝ) := le_trans h2 (Nat.le_ceil _)
    exact le_trans h3 (by exact_mod_cast hn_hl)
  have hk_cond : 2 ^ k * Nat.sqrt n ≤ n / 8 := by
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : ((Nat.sqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le n)
      exact (Real.le_sqrt (Nat.cast_nonneg _) (le_of_lt hn_pos)).mpr hsq
    have h100_le_n14 : (100 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : (100 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by
        have : (100 : ℝ) ^ (4 : ℝ) = (10 : ℝ) ^ 8 := by norm_num
        linarith [hn_ge_1e10]
      have h := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by positivity)] at h
      simpa using h
    have hprod_r : ((2 ^ k * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) / 25 := by
      push_cast
      have hmul1 : (2 : ℝ) ^ k * (Nat.sqrt n : ℝ) ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul (le_trans h2k_le_L hL_le_4n14) hsqrt_le (Nat.cast_nonneg _) (by positivity)
      have hpow_comb : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      have hmul2 : 100 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ (n : ℝ) := by
        have hpos12 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
        calc 100 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))
            ≤ (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right h100_le_n14 hpos12
          _ = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
          _ = (n : ℝ) := hpow_comb
      linarith
    have hprod_nat : 25 * (2 ^ k * Nat.sqrt n) ≤ n := by
      have : (25 : ℝ) * ((2 ^ k * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hn_ge_100 : 100 ≤ n := by
      have : (100 : ℝ) ≤ (n : ℝ) := by linarith [hn_ge_1e10]
      exact_mod_cast this
    omega
  -- Step 2: Apply `k_shared_gate_dag_superlinear_omega_n` and bound `√(L / log L) / 2^k ≥ 32000 * B`!
  have hmain := k_shared_gate_dag_superlinear_omega_n n k hn_hl hk_cond C hC
  have hlogL_le : Real.log L ≤ (1 / δ) * L ^ δ := by
    have h1 : Real.log (L ^ δ) ≤ L ^ δ := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos δ)
      linarith
    rw [Real.log_rpow hL_pos] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hδ]
    linarith
  have hL_pow_lb : (32000 * B / Real.sqrt δ) ≤ L ^ (δ / 2) := by
    have h1 : ((32000 * B / Real.sqrt δ) ^ (2 / δ)) ≤ L := le_trans (le_max_right _ _) hL_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ δ / 2)
    rw [← Real.rpow_mul (by positivity)] at h2
    have hexp : (2 / δ) * (δ / 2) = 1 := by field_simp [ne_of_gt hδ]
    rw [hexp, Real.rpow_one] at h2
    exact h2
  have hsqrt_ratio : 32000 * B ≤ Real.sqrt (L / Real.log L) / (2 : ℝ) ^ k := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [le_div_iff₀ h2k_pos]
    have hRHS_sq : (32000 * B * (2 : ℝ) ^ k) ^ 2 ≤ L / Real.log L := by
      have h1 : (32000 * B * (2 : ℝ) ^ k) ≤ (32000 * B) * L ^ (1 / 2 - δ) :=
        mul_le_mul_of_nonneg_left hk_r (by positivity)
      have h2 : (32000 * B) ≤ Real.sqrt δ * L ^ (δ / 2) := by
        have := (div_le_iff₀ (Real.sqrt_pos.mpr hδ)).mp hL_pow_lb
        linarith
      have h3 : (32000 * B * (2 : ℝ) ^ k) ≤ Real.sqrt δ * L ^ (δ / 2) * L ^ (1 / 2 - δ) :=
        le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
      have hsq1 : (32000 * B * (2 : ℝ) ^ k) ^ 2 ≤ (Real.sqrt δ * L ^ (δ / 2) * L ^ (1 / 2 - δ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
      have hsq2 : (Real.sqrt δ * L ^ (δ / 2) * L ^ (1 / 2 - δ)) ^ 2 = δ * L ^ (1 - δ) := by
        have hsqrt2 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt (le_of_lt hδ)
        have hpow_add : L ^ (δ / 2) * L ^ (1 / 2 - δ) = L ^ (1 / 2 - δ / 2) := by
          rw [← Real.rpow_add hL_pos]; congr 1; ring
        have hpow_sq : (L ^ (1 / 2 - δ / 2)) ^ 2 = L ^ (1 - δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]; congr 1; push_cast; ring
        calc (Real.sqrt δ * L ^ (δ / 2) * L ^ (1 / 2 - δ)) ^ 2
            = (Real.sqrt δ) ^ 2 * (L ^ (δ / 2) * L ^ (1 / 2 - δ)) ^ 2 := by ring
          _ = δ * L ^ (1 - δ) := by rw [hsqrt2, hpow_add, hpow_sq]
      rw [hsq2] at hsq1
      have hdiv_ge : δ * L ^ (1 - δ) ≤ L / Real.log L := by
        rw [le_div_iff₀ hlogL_pos]
        calc δ * L ^ (1 - δ) * Real.log L
            ≤ δ * L ^ (1 - δ) * ((1 / δ) * L ^ δ) :=
              mul_le_mul_of_nonneg_left hlogL_le (by positivity)
          _ = (δ * (1 / δ)) * (L ^ (1 - δ) * L ^ δ) := by ring
          _ = 1 * L ^ (1 : ℝ) := by
              rw [mul_one_div_cancel (ne_of_gt hδ), ← Real.rpow_add hL_pos]; congr 2; ring
          _ = L := by rw [Real.rpow_one, one_mul]
      exact le_trans hsq1 hdiv_ge
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr hRHS_sq
  have hrearr : (1 / 32000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ k) * Real.sqrt (L / Real.log L) =
      ((1 / 32000 : ℝ) * (Real.sqrt (L / Real.log L) / (2 : ℝ) ^ k)) * (n : ℝ) := by ring
  have hB_le : B ≤ (1 / 32000 : ℝ) * (Real.sqrt (L / Real.log L) / (2 : ℝ) ^ k) := by linarith
  have hAn : A * (n : ℝ) ≤ ((1 / 32000 : ℝ) * (Real.sqrt (L / Real.log L) / (2 : ℝ) ^ k)) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_trans hA_le_B hB_le) (le_of_lt hn_pos)
  linarith

end Part3_KSharedGateDAGLifting

end HeavyLightSqrtLogAndPfaffian
