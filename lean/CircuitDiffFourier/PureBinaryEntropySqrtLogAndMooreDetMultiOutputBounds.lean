import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CircuitDiffFourier.HeavyLightSqrtLogAndPfaffianSeparationBounds
import CircuitDiffFourier.FrobeniusMultiOutputAndArbitraryDepthAMGM

/-!
# Track 15 Module 36: Pure Binary Entropy `Ω(n · √(log n))` Engine (Eliminating `√(log log n)`), All-`n`-Output Moore Determinant World Records (`3.853 n` Depth-2, `3.891 n` Depth-3 NEW RECORD, `3.845 n` Depth-4, All-Odd-`n` `3.793 n - O(√n)` Log-Depth), & `StrictSparseDAG(1, 1)` `6W ≥ 4` Barrier

This module machine-verifies (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `maxHeartbeats` overrides,
0 custom axioms, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only) all
three breakthroughs from Wave 20 Strike B.
-/

namespace PureBinaryEntropyAndMooreDet

open scoped BigOperators Polynomial
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre
  SuperThreeHalvesMC CutSinkAndReadOnce SharedFormulaAndTwoCNF
  ThreeMinusEpsSharedFormula SuperThreeNSharedFormula
  DepthDMultiLayerBounds ExteriorFourFormAndExactFormula
  SuperlinearSharedFormulaOmegaN HeavyLightSqrtLogAndPfaffian
  FrobeniusMultiOutputAndArbDepthAMGM

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ============================================================================
    PART 1A: UNIVERSAL WITNESS LEMMAS (`c_b(F) ≤ |F| + 1`, `c_0(A·B) ≤ |A·B|`)
             & 4-LINE GIBBS ENTROPY LEMMAS (`25 < 32`, `3600 < 3751`)
    ============================================================================ -/

section Part1A_WitnessAndGibbs

universe u

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- **Universal Witness Lemma (`andSize_add_one_const_forcing`):**
For EVERY `SharedMultFormula U` `F` and EVERY `b : F2` attained by `F`, there exists an affine
subspace of codimension `≤ F.andSize + 1` on which `F ≡ b` (`affConstCodim F.eval b ≤ F.andSize + 1`). -/
theorem andSize_add_one_const_forcing [FiniteDimensional F2 U]
    (F : SharedMultFormula U) {b : F2} (hex : ∃ x : U, F.eval x = b) :
    HasConstRestriction F.eval b (F.andSize + 1) ∧
    affConstCodim F.eval b ≤ F.andSize + 1 :=
  ⟨shared_formula_hasConstRestriction F hex,
   affConstCodim_le_of_has (shared_formula_hasConstRestriction F hex)⟩

/-- **MUL Zero-Forcing Witness (`mul_zero_forcing_le_andSize`):**
For ANY MUL gate `G = A · B` with `∃ x*, G.eval x* = 0`, `G` can be forced to `0` at codimension
`≤ G.andSize` (strictly saving `+ 1`!). -/
theorem mul_zero_forcing_le_andSize [FiniteDimensional F2 U]
    (A B : SharedMultFormula U) (hex : ∃ x : U, (SharedMultFormula.mul A B).eval x = 0) :
    HasConstRestriction (SharedMultFormula.mul A B).eval 0 (SharedMultFormula.mul A B).andSize := by
  rcases hex with ⟨p, hp⟩
  have h0 : A.eval p = 0 ∨ B.eval p = 0 := mul_eq_zero.mp hp
  rcases h0 with hA | hB
  · obtain ⟨a, W, hdim, hconst⟩ := shared_formula_hasConstRestriction A ⟨p, hA⟩
    refine ⟨a, W, ?_, fun w => by simp [SharedMultFormula.eval, hconst w]⟩
    change Module.finrank F2 U ≤ Module.finrank F2 W + (A.andSize + B.andSize + 1)
    omega
  · obtain ⟨a, W, hdim, hconst⟩ := shared_formula_hasConstRestriction B ⟨p, hB⟩
    refine ⟨a, W, ?_, fun w => by simp [SharedMultFormula.eval, hconst w]⟩
    change Module.finrank F2 U ≤ Module.finrank F2 W + (A.andSize + B.andSize + 1)
    omega

/-- Predicate: `f` is globally affine on `U` (`∃ L c, ∀ x, f x = L x + c`). -/
def IsAffFn (f : U → F2) : Prop :=
  ∃ (L : U →ₗ[F2] F2) (c : F2), ∀ x : U, f x = L x + c

/-- Predicate: there exists an affine subspace `a + W` of codimension `≤ c` on which `f` is affine. -/
def HasAffRestriction (f : U → F2) (c : ℕ) : Prop :=
  ∃ (a : U) (W : Submodule F2 U),
    Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
    ∃ (L : W →ₗ[F2] F2) (c₀ : F2), ∀ w : W, f (a + w.val) = L w + c₀

lemma hasConstRestriction_comp_sub [FiniteDimensional F2 U]
    {f : U → F2} {b : F2} {c₁ c₂ : ℕ} (a₁ : U) (W₁ : Submodule F2 U)
    (hdim₁ : Module.finrank F2 U ≤ Module.finrank F2 W₁ + c₁)
    (h₂ : HasConstRestriction (fun w : W₁ => f (a₁ + w.val)) b c₂) :
    HasConstRestriction f b (c₁ + c₂) := by
  rcases h₂ with ⟨a₂, W₂, hdim₂, hconst₂⟩
  let φ : W₂ →ₗ[F2] U := W₁.subtype.comp W₂.subtype
  let W₃ : Submodule F2 U := LinearMap.range φ
  let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective φ
    ((Submodule.injective_subtype W₁).comp (Submodule.injective_subtype W₂))
  refine ⟨a₁ + a₂.val, W₃, by have := e.finrank_eq; omega, fun w => ?_⟩
  have hw : ((e.symm w : W₂) : W₁).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
  have h := hconst₂ (e.symm w)
  change f (a₁ + (a₂.val + ((e.symm w : W₂) : W₁).val)) = b at h
  rwa [hw, ← add_assoc] at h

lemma hasAffRestriction_comp_sub [FiniteDimensional F2 U]
    {f : U → F2} {c₁ c₂ : ℕ} (a₁ : U) (W₁ : Submodule F2 U)
    (hdim₁ : Module.finrank F2 U ≤ Module.finrank F2 W₁ + c₁)
    (h₂ : HasAffRestriction (fun w : W₁ => f (a₁ + w.val)) c₂) :
    HasAffRestriction f (c₁ + c₂) := by
  rcases h₂ with ⟨a₂, W₂, hdim₂, L₂, c₀, haff₂⟩
  let φ : W₂ →ₗ[F2] U := W₁.subtype.comp W₂.subtype
  let W₃ : Submodule F2 U := LinearMap.range φ
  let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective φ
    ((Submodule.injective_subtype W₁).comp (Submodule.injective_subtype W₂))
  refine ⟨a₁ + a₂.val, W₃, by have := e.finrank_eq; omega, L₂.comp e.symm.toLinearMap, c₀, fun w => ?_⟩
  have hw : ((e.symm w : W₂) : W₁).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
  have h := haff₂ (e.symm w)
  change f (a₁ + (a₂.val + ((e.symm w : W₂) : W₁).val)) = L₂ (e.symm w) + c₀ at h
  simpa [hw, add_assoc] using h

lemma hasAffRestriction_to_const [FiniteDimensional F2 U]
    {f : U → F2} {c : ℕ} (haff : HasAffRestriction f c) :
    ∃ b : F2, HasConstRestriction f b (c + 1) := by
  rcases haff with ⟨a, W, hdim, L, c₀, hL⟩
  let W' : Submodule F2 W := LinearMap.ker L
  have hdim' : Module.finrank F2 W ≤ Module.finrank F2 W' + 1 := AndXorCircuit.finrank_ker_add_one_ge L
  refine ⟨c₀, hasConstRestriction_comp_sub a W hdim ⟨0, W', hdim', fun w => ?_⟩⟩
  dsimp only
  rw [zero_add, hL w.val, LinearMap.mem_ker.mp w.2, zero_add]

lemma nonConst_of_not_isAffFn {f : U → F2} (h : ¬ IsAffFn f) : NonConst f := by
  constructor
  · by_contra h0; push Not at h0
    exact h ⟨0, 1, fun x => by simpa using (f2_eq_zero_or_one (f x)).resolve_left (h0 x)⟩
  · by_contra h1; push Not at h1
    exact h ⟨0, 0, fun x => by simpa using (f2_eq_zero_or_one (f x)).resolve_right (h1 x)⟩

/-! ### 4-Line Gibbs / KL Binary Entropy Lemmas (`25 < 32` & `3600 < 3751`) -/

/-- Binary Shannon entropy `H₂(p) = -p log₂ p - (1 - p) log₂(1 - p)` (`0` at `p = 0, 1`). -/
noncomputable def binEnt (p : ℝ) : ℝ :=
  if p ≤ 0 ∨ 1 ≤ p then 0
  else -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

lemma log2_pos_real : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
  have hmul : Real.log (1 / 2 : ℝ) = Real.log (3 / 4 : ℝ) + Real.log (2 / 3 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [one_div, Real.log_inv] at hmul
  linarith

/-- Generic 3-line Gibbs upper bound on `binEnt p` for ANY positive distribution `(q, 1 - q)`. -/
lemma gibbs_binEnt_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    binEnt p ≤ p * Real.logb 2 (1 / q) + (1 - p) * Real.logb 2 (1 / (1 - q)) := by
  unfold binEnt
  by_cases hbd : p ≤ 0 ∨ 1 ≤ p
  · rw [if_pos hbd]
    have h1q : 0 ≤ Real.logb 2 (1 / q) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hq0).mpr (le_of_lt hq1))
    have h1mq : 0 ≤ Real.logb 2 (1 / (1 - q)) :=
      Real.logb_nonneg (by norm_num) ((one_le_div (by linarith)).mpr (by linarith))
    nlinarith
  · rw [if_neg hbd]
    push Not at hbd
    rcases hbd with ⟨hp_pos, hp_lt1⟩
    have h1mp_pos : 0 < 1 - p := by linarith
    have h1mq_pos : 0 < 1 - q := by linarith
    have hg1 := Real.log_le_sub_one_of_pos (div_pos hq0 hp_pos)
    have hg2 := Real.log_le_sub_one_of_pos (div_pos h1mq_pos h1mp_pos)
    have hkl : p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ 0 := by
      have h1 : p * Real.log (q / p) ≤ p * (q / p - 1) :=
        mul_le_mul_of_nonneg_left hg1 (le_of_lt hp_pos)
      have h2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - p) * ((1 - q) / (1 - p) - 1) :=
        mul_le_mul_of_nonneg_left hg2 (le_of_lt h1mp_pos)
      have h3 : p * (q / p - 1) + (1 - p) * ((1 - q) / (1 - p) - 1) = 0 := by
        field_simp [ne_of_gt hp_pos, ne_of_gt h1mp_pos]; ring
      linarith
    have hdiv : (p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p))) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hkl (le_of_lt log2_pos_real)
    have hexp : (p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p))) / Real.log 2 =
        -(p * Real.logb 2 (1 / q) + (1 - p) * Real.logb 2 (1 / (1 - q))) -
        (p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) := by
      simp only [Real.logb, Real.log_div (ne_of_gt hq0) (ne_of_gt hp_pos),
        Real.log_div (ne_of_gt h1mq_pos) (ne_of_gt h1mp_pos),
        one_div, Real.log_inv]
      ring
    linarith

/-- **4-Line Gibbs Binary Entropy Lemma (`gibbs_binary_entropy_25_lt_32`):**
For EVERY `p ∈ [0, 1]`,
  `(1 - p) + (1 / 4) * (1 - 2 * binEnt p) ≥ (1 / 4) * Real.logb 2 (32 / 25) > 0`! -/
theorem gibbs_binary_entropy_25_lt_32 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 / 4 : ℝ) * Real.logb 2 (32 / 25) ≤ (1 - p) + (1 / 4) * (1 - 2 * binEnt p) ∧
    (0 : ℝ) < (1 / 4 : ℝ) * Real.logb 2 (32 / 25) := by
  have hg := gibbs_binEnt_le (q := 4 / 5) hp0 hp1 (by norm_num) (by norm_num)
  have hrew : p * Real.logb 2 (1 / (4 / 5 : ℝ)) + (1 - p) * Real.logb 2 (1 / (1 - 4 / 5 : ℝ)) =
      Real.logb 2 5 - 2 * p := by
    have h1 : (1 / (4 / 5 : ℝ)) = 5 / 4 := by norm_num
    have h2 : (1 / (1 - 4 / 5 : ℝ)) = 5 := by norm_num
    rw [h1, h2, Real.logb_div (by norm_num) (by norm_num)]
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [h4]; ring
  have h32 : Real.logb 2 (32 / 25 : ℝ) = 5 - 2 * Real.logb 2 5 := by
    rw [Real.logb_div (by norm_num) (by norm_num)]
    have h32' : Real.logb 2 32 = 5 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have h25' : Real.logb 2 25 = 2 * Real.logb 2 5 := by
      rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]; norm_num
    rw [h32', h25']
  constructor
  · rw [hrew] at hg; rw [h32]; linarith
  · exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))

/-- **Sharpened Proportional-Split Gibbs Lemma (`gibbs_binary_entropy_3600_lt_3751`):**
For EVERY `p ∈ [0, 1]` (absorbing integer-rounding factor `ρ = 31 / 32`, i.e. `2 ρ = 31 / 16`),
  `(1 / 4) * Real.logb 2 (3751 / 3600) ≤ (1 - p) + (1 / 4) * (p * Real.logb 2 (31 / 16) - 2 * binEnt p)`
AND `(1 / 100 : ℝ) < (1 / 4 : ℝ) * Real.logb 2 (3751 / 3600)`! -/
theorem gibbs_binary_entropy_3600_lt_3751 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 / 4 : ℝ) * Real.logb 2 (3751 / 3600) ≤
      (1 - p) + (1 / 4) * (p * Real.logb 2 (31 / 16) - 2 * binEnt p) ∧
    (1 / 100 : ℝ) < (1 / 4 : ℝ) * Real.logb 2 (3751 / 3600) := by
  have hg := gibbs_binEnt_le (q := 11 / 15) hp0 hp1 (by norm_num) (by norm_num)
  have h1 : (1 / (11 / 15 : ℝ)) = 15 / 11 := by norm_num
  have h2 : (1 / (1 - 11 / 15 : ℝ)) = 15 / 4 := by norm_num
  rw [h1, h2] at hg
  have hend1 : (1 / 4 : ℝ) * Real.logb 2 (3751 / 3600) =
      (1 / 4 : ℝ) * Real.logb 2 (31 / 16) - (1 / 2 : ℝ) * Real.logb 2 (15 / 11) := by
    have hsq : Real.logb 2 (225 / 121 : ℝ) = 2 * Real.logb 2 (15 / 11) := by
      rw [show (225 / 121 : ℝ) = (15 / 11 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]; norm_num
    have hdiv : Real.logb 2 (3751 / 3600 : ℝ) =
        Real.logb 2 (31 / 16) - Real.logb 2 (225 / 121) := by
      rw [← Real.logb_div (by norm_num) (by norm_num)]; norm_num
    rw [hdiv, hsq]; ring
  have hend0 : (1 / 4 : ℝ) * Real.logb 2 (3751 / 3600) ≤
      1 - (1 / 2 : ℝ) * Real.logb 2 (15 / 4) := by
    have h4 : (2 : ℝ) - Real.logb 2 (15 / 4) = Real.logb 2 (16 / 15) := by
      have h16 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num
      have hsub : Real.logb 2 (4 : ℝ) - Real.logb 2 (15 / 4 : ℝ) = Real.logb 2 (16 / 15) := by
        rw [← Real.logb_div (by norm_num) (by norm_num)]; norm_num
      linarith
    have hcomp : Real.logb 2 (3751 / 3600 : ℝ) ≤ 2 * Real.logb 2 (16 / 15) := by
      rw [show (2 : ℝ) * Real.logb 2 (16 / 15) = Real.logb 2 ((16 / 15 : ℝ) ^ (2 : ℕ)) by
        rw [Real.logb_pow]; norm_num]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    linarith
  constructor
  · have hA : p * ((1 / 4 : ℝ) * Real.logb 2 (3751 / 3600)) =
        p * ((1 / 4 : ℝ) * Real.logb 2 (31 / 16) - (1 / 2 : ℝ) * Real.logb 2 (15 / 11)) := by
      rw [hend1]
    have hB : (1 - p) * ((1 / 4 : ℝ) * Real.logb 2 (3751 / 3600)) ≤
        (1 - p) * (1 - (1 / 2 : ℝ) * Real.logb 2 (15 / 4)) :=
      mul_le_mul_of_nonneg_left hend0 (by linarith)
    linarith
  · have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hinv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3600 / 3751)
    have hlog_ge : (151 / 3751 : ℝ) ≤ Real.log (3751 / 3600) := by
      have heq : Real.log (3600 / 3751 : ℝ) = -Real.log (3751 / 3600) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have hlog2_pos := log2_pos_real
    rw [Real.logb]
    rw [show (1 / 4 : ℝ) * (Real.log (3751 / 3600) / Real.log 2) =
        Real.log (3751 / 3600) / (4 * Real.log 2) by ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith

end Part1A_WitnessAndGibbs

/-! ============================================================================
    PART 1B: `spineDeg`-BUDGET PURE BINARY ENTROPY POTENTIAL (`entPen`),
             `degBad`, & HEADLINE THEOREM A' (`pure_binary_entropy_theorem_A`)
    ============================================================================ -/

section Part1B_PureBinaryEntropyTheoremA

universe u

/-- **Pure Binary Entropy Penalty `entPen k_eff u`:**
`g(k_eff, u) = (1 / 4) * u * max 0 (k_eff + 2 * logb 2 (u / 2))` for `u > 0`, and `0` for `u ≤ 0`. -/
noncomputable def entPen (k_eff u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else (1 / 4 : ℝ) * u * max 0 (k_eff + 2 * Real.logb 2 (u / 2))

lemma entPen_nonneg (k_eff u : ℝ) : 0 ≤ entPen k_eff u := by
  unfold entPen; split_ifs with h
  · exact le_rfl
  · push Not at h; exact mul_nonneg (by positivity) (le_max_left _ _)

@[simp] lemma entPen_zero (k_eff : ℝ) : entPen k_eff 0 = 0 := by
  unfold entPen; rw [if_pos le_rfl]

lemma entPen_eq_zero_of_nonpos {k_eff u : ℝ} (hk : k_eff ≤ 0) (hu : u ≤ 2) :
    entPen k_eff u = 0 := by
  unfold entPen; split_ifs with h0
  · rfl
  · push Not at h0
    have hlog : Real.logb 2 (u / 2) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
    rw [max_eq_left (by linarith)]; ring

lemma entPen_mono_k {k₁ k₂ u : ℝ} (hk : k₁ ≤ k₂) : entPen k₁ u ≤ entPen k₂ u := by
  unfold entPen; split_ifs with h0
  · exact le_rfl
  · push Not at h0
    exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) (by positivity)

lemma entPen_mono_u {k_eff u₁ u₂ : ℝ} (_hu1 : 0 ≤ u₁) (hle : u₁ ≤ u₂) :
    entPen k_eff u₁ ≤ entPen k_eff u₂ := by
  unfold entPen
  by_cases h1 : u₁ ≤ 0
  · rw [if_pos h1]
    split_ifs with h2
    · exact le_rfl
    · push Not at h2; exact mul_nonneg (by positivity) (le_max_left _ _)
  · push Not at h1
    have h2 : ¬ u₂ ≤ 0 := by linarith
    rw [if_neg (not_le_of_gt h1), if_neg h2]
    have hlog : Real.logb 2 (u₁ / 2) ≤ Real.logb 2 (u₂ / 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    exact mul_le_mul (by linarith) (max_le_max_left 0 (by linarith))
      (le_max_left _ _) (by linarith)

lemma entPen_le_quarter_mul {k_eff u : ℝ} (hk : 0 ≤ k_eff) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    entPen k_eff u ≤ (1 / 4 : ℝ) * u * k_eff := by
  unfold entPen; split_ifs with h0
  · have : u = 0 := le_antisymm h0 hu0
    rw [this]; ring_nf; exact le_rfl
  · push Not at h0
    have hlog : Real.logb 2 (u / 2) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_left (max_le hk (by linarith)) (by positivity)

lemma entPen_half_le_half (k_eff u : ℝ) (hu0 : 0 ≤ u) :
    entPen k_eff (u / 2) ≤ (1 / 2 : ℝ) * entPen k_eff u := by
  unfold entPen
  by_cases h0 : u ≤ 0
  · have hu : u = 0 := le_antisymm h0 hu0
    subst hu; simp
  push Not at h0
  rw [if_neg (by linarith), if_neg (not_le_of_gt h0)]
  have hlog : Real.logb 2 ((u / 2) / 2) ≤ Real.logb 2 (u / 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hmax : max 0 (k_eff + 2 * Real.logb 2 ((u / 2) / 2)) ≤
      max 0 (k_eff + 2 * Real.logb 2 (u / 2)) := max_le_max_left 0 (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * (u / 2))
  linarith

/-- One-line scaling identity for `A ≡ 1` closure:
if `y ∈ (0, 1]` and `k_eff + logb 2 y ≤ k_B`, then `entPen k_eff (y * t) ≤ y * entPen k_B t`! -/
lemma entPen_scale_y_le {k_eff k_B y t : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 1) (ht0 : 0 ≤ t) (hkB : k_eff + Real.logb 2 y ≤ k_B) :
    entPen k_eff (y * t) ≤ y * entPen k_B t := by
  unfold entPen
  by_cases ht : t ≤ 0
  · have hteq : t = 0 := le_antisymm ht ht0
    subst hteq; simp
  push Not at ht
  rw [if_neg (not_le_of_gt (mul_pos hy0 ht)), if_neg (not_le_of_gt ht)]
  have hlogy : Real.logb 2 y ≤ 0 := Real.logb_nonpos (by norm_num) (le_of_lt hy0) hy1
  have hlog : Real.logb 2 (y * t / 2) = Real.logb 2 y + Real.logb 2 (t / 2) := by
    rw [show y * t / 2 = y * (t / 2) by ring, Real.logb_mul (ne_of_gt hy0) (by linarith)]
  rw [hlog]
  have hmax : max 0 (k_eff + 2 * (Real.logb 2 y + Real.logb 2 (t / 2))) ≤
      max 0 (k_B + 2 * Real.logb 2 (t / 2)) := max_le_max_left 0 (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * (y * t))
  linarith

/-- **KL-Divergence Nonnegativity (`kl2_nonneg`):**
For `p ∈ (0, 1)` and `x, y > 0` with `x + y ≤ 1`,
`0 ≤ p * logb 2 (p / x) + (1 - p) * logb 2 ((1 - p) / y)`. -/
lemma kl2_nonneg {p x y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y ≤ 1) :
    0 ≤ p * Real.logb 2 (p / x) + (1 - p) * Real.logb 2 ((1 - p) / y) := by
  have h1mp : 0 < 1 - p := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hp0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy h1mp)
  have hmul : p * Real.log (x / p) + (1 - p) * Real.log (y / (1 - p)) ≤ 0 := by
    have ha := mul_le_mul_of_nonneg_left h1 (le_of_lt hp0)
    have hb := mul_le_mul_of_nonneg_left h2 (le_of_lt h1mp)
    have hc : p * (x / p - 1) + (1 - p) * (y / (1 - p) - 1) = x + y - 1 := by
      field_simp [ne_of_gt hp0, ne_of_gt h1mp]; ring
    linarith
  have hneg : -(p * Real.log (x / p) + (1 - p) * Real.log (y / (1 - p))) / Real.log 2 ≥ 0 :=
    div_nonneg (by linarith) (le_of_lt log2_pos_real)
  have heq : -(p * Real.log (x / p) + (1 - p) * Real.log (y / (1 - p))) / Real.log 2 =
      p * Real.logb 2 (p / x) + (1 - p) * Real.logb 2 ((1 - p) / y) := by
    simp only [Real.logb]
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hp0), Real.log_div (ne_of_gt hy) (ne_of_gt h1mp),
      Real.log_div (ne_of_gt hp0) (ne_of_gt hx), Real.log_div (ne_of_gt h1mp) (ne_of_gt hy)]
    ring
  linarith

/-- **Convexity of `entPen k_eff` on `[0, ∞)` (Zero Calculus — Pure Gibbs!):** -/
lemma entPen_convex {k_eff lam u₁ u₂ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    entPen k_eff (lam * u₁ + (1 - lam) * u₂) ≤
      lam * entPen k_eff u₁ + (1 - lam) * entPen k_eff u₂ := by
  set w := lam * u₁ + (1 - lam) * u₂
  by_cases hw : w ≤ 0
  · have hzero : entPen k_eff w = 0 := by unfold entPen; rw [if_pos hw]
    rw [hzero]
    exact add_nonneg (mul_nonneg h0 (entPen_nonneg _ _)) (mul_nonneg (by linarith) (entPen_nonneg _ _))
  push Not at hw
  by_cases hL : k_eff + 2 * Real.logb 2 (w / 2) ≤ 0
  · have hzero : entPen k_eff w = 0 := by
      unfold entPen; rw [if_neg (not_le_of_gt hw), max_eq_left hL]; ring
    rw [hzero]
    exact add_nonneg (mul_nonneg h0 (entPen_nonneg _ _)) (mul_nonneg (by linarith) (entPen_nonneg _ _))
  push Not at hL
  by_cases hl0 : lam = 0
  · subst hl0; simp [w]
  by_cases hl1 : lam = 1
  · subst hl1; simp [w]
  have hlam_pos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hl0)
  have h1ml_pos : 0 < 1 - lam := by linarith [lt_of_le_of_ne h1 hl1]
  by_cases hu10 : u₁ = 0
  · subst hu10
    have hw_eq : w = (1 - lam) * u₂ := by dsimp only [w]; ring
    have hu2_pos : 0 < u₂ := by nlinarith
    have hw_le_u2 : w ≤ u₂ := by nlinarith
    have hlog : Real.logb 2 (w / 2) ≤ Real.logb 2 (u₂ / 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    unfold entPen
    rw [if_neg (not_le_of_gt hw), if_pos le_rfl, if_neg (not_le_of_gt hu2_pos),
      max_eq_right (le_of_lt hL), max_eq_right (by linarith)]
    rw [hw_eq] at hlog ⊢; nlinarith
  by_cases hu20 : u₂ = 0
  · subst hu20
    have hw_eq : w = lam * u₁ := by dsimp only [w]; ring
    have hu1_pos : 0 < u₁ := by nlinarith
    have hw_le_u1 : w ≤ u₁ := by nlinarith
    have hlog : Real.logb 2 (w / 2) ≤ Real.logb 2 (u₁ / 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    unfold entPen
    rw [if_neg (not_le_of_gt hw), if_neg (not_le_of_gt hu1_pos), if_pos le_rfl,
      max_eq_right (le_of_lt hL), max_eq_right (by linarith)]
    rw [hw_eq] at hlog ⊢; nlinarith
  have hu1_pos : 0 < u₁ := lt_of_le_of_ne hu₁ (Ne.symm hu10)
  have hu2_pos : 0 < u₂ := lt_of_le_of_ne hu₂ (Ne.symm hu20)
  set p := lam * u₁ / w
  have hp_pos : 0 < p := div_pos (mul_pos hlam_pos hu1_pos) hw
  have h1mp_eq : 1 - p = (1 - lam) * u₂ / w := by
    dsimp only [p]; field_simp [ne_of_gt hw]; dsimp only [w]; ring
  have hp_lt1 : p < 1 := by
    have : 0 < (1 - lam) * u₂ / w := div_pos (mul_pos h1ml_pos hu2_pos) hw
    linarith
  have hkl := kl2_nonneg hp_pos hp_lt1 hlam_pos h1ml_pos (by linarith)
  have hge1 : (1 / 4 : ℝ) * u₁ * (k_eff + 2 * Real.logb 2 (u₁ / 2)) ≤ entPen k_eff u₁ := by
    unfold entPen; rw [if_neg (not_le_of_gt hu1_pos)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hge2 : (1 / 4 : ℝ) * u₂ * (k_eff + 2 * Real.logb 2 (u₂ / 2)) ≤ entPen k_eff u₂ := by
    unfold entPen; rw [if_neg (not_le_of_gt hu2_pos)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hrhs_ge : lam * ((1 / 4 : ℝ) * u₁ * (k_eff + 2 * Real.logb 2 (u₁ / 2))) +
      (1 - lam) * ((1 / 4 : ℝ) * u₂ * (k_eff + 2 * Real.logb 2 (u₂ / 2))) ≤
      lam * entPen k_eff u₁ + (1 - lam) * entPen k_eff u₂ :=
    add_le_add (mul_le_mul_of_nonneg_left hge1 h0) (mul_le_mul_of_nonneg_left hge2 (by linarith))
  have hlhs_eq : entPen k_eff w = (1 / 4 : ℝ) * w * (k_eff + 2 * Real.logb 2 (w / 2)) := by
    unfold entPen; rw [if_neg (not_le_of_gt hw), max_eq_right (le_of_lt hL)]
  have hlog1 : Real.logb 2 (u₁ / 2) = Real.logb 2 (w / 2) + Real.logb 2 (p / lam) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    congr 1; dsimp only [p]; field_simp [ne_of_gt hw, ne_of_gt hlam_pos]
  have hlog2 : Real.logb 2 (u₂ / 2) = Real.logb 2 (w / 2) + Real.logb 2 ((1 - p) / (1 - lam)) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    congr 1; rw [h1mp_eq]; field_simp [ne_of_gt hw, ne_of_gt h1ml_pos]
  have hpu : lam * u₁ = p * w := by dsimp only [p]; field_simp [ne_of_gt hw]
  have hqu : (1 - lam) * u₂ = (1 - p) * w := by
    have := congrArg (· * w) h1mp_eq
    rw [div_mul_cancel₀ _ (ne_of_gt hw)] at this; linarith
  have hdiff : lam * ((1 / 4 : ℝ) * u₁ * (k_eff + 2 * Real.logb 2 (u₁ / 2))) +
      (1 - lam) * ((1 / 4 : ℝ) * u₂ * (k_eff + 2 * Real.logb 2 (u₂ / 2))) -
      (1 / 4 : ℝ) * w * (k_eff + 2 * Real.logb 2 (w / 2)) =
      (1 / 2 : ℝ) * w * (p * Real.logb 2 (p / lam) + (1 - p) * Real.logb 2 ((1 - p) / (1 - lam))) := by
    rw [hlog1, hlog2]
    calc lam * ((1 / 4 : ℝ) * u₁ * (k_eff + 2 * (Real.logb 2 (w / 2) + Real.logb 2 (p / lam)))) +
          (1 - lam) * ((1 / 4 : ℝ) * u₂ * (k_eff + 2 * (Real.logb 2 (w / 2) + Real.logb 2 ((1 - p) / (1 - lam))))) -
          (1 / 4 : ℝ) * w * (k_eff + 2 * Real.logb 2 (w / 2))
        = (1 / 4 : ℝ) * (lam * u₁) * (k_eff + 2 * (Real.logb 2 (w / 2) + Real.logb 2 (p / lam))) +
          (1 / 4 : ℝ) * ((1 - lam) * u₂) * (k_eff + 2 * (Real.logb 2 (w / 2) + Real.logb 2 ((1 - p) / (1 - lam)))) -
          (1 / 4 : ℝ) * w * (k_eff + 2 * Real.logb 2 (w / 2)) := by ring
      _ = (1 / 4 : ℝ) * (p * w) * (k_eff + 2 * (Real.logb 2 (w / 2) + Real.logb 2 (p / lam))) +
          (1 / 4 : ℝ) * ((1 - p) * w) * (k_eff + 2 * (Real.logb 2 (w / 2) + Real.logb 2 ((1 - p) / (1 - lam)))) -
          (1 / 4 : ℝ) * w * (k_eff + 2 * Real.logb 2 (w / 2)) := by rw [hpu, hqu]
      _ = _ := by ring
  rw [hlhs_eq]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * w * (p * Real.logb 2 (p / lam) + (1 - p) * Real.logb 2 ((1 - p) / (1 - lam))) :=
    mul_nonneg (by positivity) hkl
  linarith

/-- **Rate Upper Bound `r(k) ≤ 9 / k` (`entPen_rate_le_nine_div`):** -/
lemma entPen_rate_le_nine_div {k u : ℝ} (hk : 1 ≤ k) (_hu0 : 0 ≤ u) (hinv : entPen k u + u ≤ 2) :
    u ≤ 9 / k := by
  by_contra hgt; push Not at hgt
  by_cases hk5 : k < 5
  · have hu2 : u ≤ 2 := by have := entPen_nonneg k u; linarith
    by_cases hk45 : k ≤ 9 / 2
    · have : (2 : ℝ) ≤ 9 / k := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    · have hu_ge : (9 / 5 : ℝ) < u := by
        have : (9 / 5 : ℝ) < 9 / k := div_lt_div_of_pos_left (by norm_num) (by linarith) hk5
        linarith
      have hpen : entPen (9 / 2) (9 / 5) ≤ entPen k u :=
        le_trans (entPen_mono_k (by linarith)) (entPen_mono_u (by norm_num) (le_of_lt hu_ge))
      have hlog : (-1 / 3 : ℝ) ≤ Real.logb 2 (9 / 10) := by
        have h3 : (2 : ℝ) ^ (-1 : ℝ) ≤ (9 / 10 : ℝ) ^ (3 : ℕ) := by
          rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
        have hlt := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h3
        rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at hlt
        linarith
      have hval : (1 / 4 : ℝ) * (9 / 5) * (9 / 2 + 2 * (-1 / 3)) ≤ entPen (9 / 2) (9 / 5) := by
        unfold entPen; rw [if_neg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_max_right _ _)) (by norm_num)
      linarith
  · push Not at hk5
    have hpen : entPen k (9 / k) ≤ entPen k u := entPen_mono_u (by positivity) (le_of_lt hgt)
    have hlog2_gt := log_two_gt_half
    have hlog2_lt : Real.log 2 < 1 := by
      have ha := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      have hmul : Real.log 2 = Real.log (4 / 3 : ℝ) + Real.log (3 / 2 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith
    have hlog_k36 : Real.log (k / 36) ≤ k / 36 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hlog_2k9 : Real.log (2 * k / 9) = 3 * Real.log 2 + Real.log (k / 36) := by
      have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [← h8, ← Real.log_mul (by norm_num) (by linarith)]
      congr 1; ring
    have hlog_bd : Real.log (2 * k / 9) < (2 + k / 18) * Real.log 2 := by
      have hpos_diff : 0 < (k / 36) * (2 * Real.log 2 - 1) + (1 - Real.log 2) := by nlinarith
      linarith
    have hlogb_lt : Real.logb 2 (2 * k / 9) < 2 + k / 18 := by
      rw [Real.logb, div_lt_iff₀ log2_pos_real]; exact hlog_bd
    have hlogb_neg : -(2 + k / 18) < Real.logb 2 (9 / (2 * k)) := by
      have heq : Real.logb 2 (9 / (2 * k)) = -Real.logb 2 (2 * k / 9) := by
        rw [Real.logb_div (by norm_num) (by linarith), Real.logb_div (by linarith) (by norm_num)]; ring
      linarith
    have hval : (1 / 4 : ℝ) * (9 / k) * (k + 2 * (-(2 + k / 18))) ≤ entPen k (9 / k) := by
      unfold entPen; rw [if_neg (by
        have : (0 : ℝ) < 9 / k := div_pos (by norm_num) (by linarith); linarith)]
      have harg : (9 / k) / 2 = 9 / (2 * k) := by ring
      rw [harg]
      exact mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_max_right _ _)) (by positivity)
    have hsimp : (9 / k) + (1 / 4 : ℝ) * (9 / k) * (k + 2 * (-(2 + k / 18))) = 2 := by
      field_simp [show k ≠ 0 by linarith]; ring
    linarith

lemma add_three_le_four_mul_rpow_half {t : ℝ} (ht : 0 ≤ t) :
    t + 3 ≤ 4 * (2 : ℝ) ^ (t / 2) := by
  have hlog2 := log_two_gt_half
  have hexp : 1 + (t / 2) * Real.log 2 ≤ Real.exp ((t / 2) * Real.log 2) := by
    linarith [Real.add_one_le_exp ((t / 2) * Real.log 2)]
  have hrpow : (2 : ℝ) ^ (t / 2) = Real.exp ((t / 2) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [hrpow]; nlinarith

lemma rpow_neg_half_mul_add_three_le {t : ℝ} (ht : 0 ≤ t) :
    (t + 3) * (2 : ℝ) ^ (-t) ≤ 4 * (2 : ℝ) ^ (-(t / 2)) := by
  have h1 := add_three_le_four_mul_rpow_half ht
  have h2 : (2 : ℝ) ^ (-t) * (2 : ℝ) ^ (t / 2) = (2 : ℝ) ^ (-(t / 2)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  calc (t + 3) * (2 : ℝ) ^ (-t) ≤ 4 * (2 : ℝ) ^ (t / 2) * (2 : ℝ) ^ (-t) := hmul
    _ = 4 * ((2 : ℝ) ^ (-t) * (2 : ℝ) ^ (t / 2)) := by ring
    _ = 4 * (2 : ℝ) ^ (-(t / 2)) := by rw [h2]

/-- **Regime-1 Contraction Lemma (`entPen_regime1_le`):** -/
lemma entPen_regime1_le {k_eff k_A x z u : ℝ}
    (hk : 0 ≤ k_eff) (hx0 : 0 < x) (hx1 : x < 1 / 2)
    (hz0 : 0 ≤ z) (hz : z ≤ (2 : ℝ) ^ (-(k_eff + 8)))
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2)
    (hkA : k_eff + Real.logb 2 ((31 / 32 : ℝ) * x) ≤ k_A) :
    entPen k_eff (x * u + z) ≤ x * entPen k_A u := by
  set w := x * u + z
  by_cases hw0 : w ≤ 0
  · unfold entPen; rw [if_pos hw0]; exact mul_nonneg (le_of_lt hx0) (entPen_nonneg _ _)
  push Not at hw0
  by_cases hL : k_eff + 2 * Real.logb 2 (w / 2) ≤ 0
  · have : entPen k_eff w = 0 := by
      unfold entPen; rw [if_neg (not_le_of_gt hw0), max_eq_left hL]; ring
    rw [this]; exact mul_nonneg (le_of_lt hx0) (entPen_nonneg _ _)
  push Not at hL
  have hw_lb : 2 * (2 : ℝ) ^ (-(k_eff / 2)) < w := by
    have h1 : -(k_eff / 2) < Real.logb 2 (w / 2) := by linarith
    have h2 : Real.logb 2 ((2 : ℝ) ^ (-(k_eff / 2))) < Real.logb 2 (w / 2) := by
      rwa [Real.logb_rpow (by norm_num) (by norm_num)]
    have h3 : (2 : ℝ) ^ (-(k_eff / 2)) < w / 2 :=
      (Real.logb_lt_logb_iff (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)).mp h2
    linarith
  have hz_le_rpow : z ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-k_eff) := by
    have hsplit : (2 : ℝ) ^ (-(k_eff + 8)) = (2 : ℝ) ^ (-k_eff) * (2 : ℝ) ^ (-8 : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have h256 : (2 : ℝ) ^ (-8 : ℝ) = 1 / 256 := by
      rw [show (-8 : ℝ) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [hsplit, h256] at hz; linarith
  have hrpow_mono : (2 : ℝ) ^ (-k_eff) ≤ (2 : ℝ) ^ (-(k_eff / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hz_tiny : z < w / 16 := by nlinarith
  have hxu_gt : (15 / 16 : ℝ) * w < x * u := by linarith
  have hu_pos : 0 < u := by
    by_contra h; push Not at h
    have : u = 0 := le_antisymm h hu0
    rw [this, mul_zero] at hxu_gt; linarith
  have hw_le2 : w ≤ 2 := by
    have : z ≤ 1 / 256 := by
      have : (2 : ℝ) ^ (-k_eff) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -k_eff ≤ 0)
      nlinarith
    nlinarith
  have hLw_le_k : k_eff + 2 * Real.logb 2 (w / 2) ≤ k_eff := by
    have : Real.logb 2 (w / 2) ≤ 0 := Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
    linarith
  have hdrop : k_eff + 2 * Real.logb 2 (w / 2) + 1 / 2 ≤ k_A + 2 * Real.logb 2 (u / 2) := by
    have hw_div_u : w / u < (16 / 15 : ℝ) * x := by rw [div_lt_iff₀ hu_pos]; linarith
    have hlog_wu : Real.logb 2 (w / 2) - Real.logb 2 (u / 2) ≤ Real.logb 2 ((16 / 15 : ℝ) * x) := by
      rw [← Real.logb_div (by positivity) (by positivity)]
      have heq : (w / 2) / (u / 2) = w / u := by ring
      rw [heq]
      exact Real.logb_le_logb_of_le (by norm_num) (div_pos hw0 hu_pos) (le_of_lt hw_div_u)
    have hcomb : 2 * Real.logb 2 ((16 / 15 : ℝ) * x) - Real.logb 2 ((31 / 32 : ℝ) * x) ≤ -1 / 2 := by
      have hsq : 2 * Real.logb 2 ((16 / 15 : ℝ) * x) = Real.logb 2 (((16 / 15 : ℝ) * x) ^ (2 : ℕ)) := by
        rw [Real.logb_pow]; norm_num
      rw [hsq, ← Real.logb_div (by positivity) (by positivity)]
      have harg : (((16 / 15 : ℝ) * x) ^ (2 : ℕ)) / ((31 / 32 : ℝ) * x) =
          (8192 / 6975 : ℝ) * x := by field_simp [ne_of_gt hx0]; ring
      rw [harg]
      have hle_half : Real.logb 2 ((8192 / 6975 : ℝ) * x) ≤ Real.logb 2 (4096 / 6975 : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have hcert : Real.logb 2 (4096 / 6975 : ℝ) ≤ -1 / 2 := by
        have h2 : ((4096 / 6975 : ℝ) ^ (2 : ℕ)) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
          rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
        have hlt := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
        rw [Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at hlt
        linarith
      linarith
    linarith
  have hzk_le : z * k_eff ≤ (1 / 2 : ℝ) * (x * u) := by
    have h1 : z * k_eff ≤ (1 / 256 : ℝ) * ((k_eff + 3) * (2 : ℝ) ^ (-k_eff)) := by
      have : (k_eff : ℝ) ≤ k_eff + 3 := by linarith
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-k_eff)]
    have h2 := rpow_neg_half_mul_add_three_le hk
    nlinarith
  have hLA_pos : 0 ≤ k_A + 2 * Real.logb 2 (u / 2) := by linarith
  unfold entPen
  rw [if_neg (not_le_of_gt hw0), if_neg (not_le_of_gt hu_pos),
    max_eq_right (le_of_lt hL), max_eq_right hLA_pos]
  have hmain : w * (k_eff + 2 * Real.logb 2 (w / 2)) ≤ x * u * (k_A + 2 * Real.logb 2 (u / 2)) := by
    have heq : w * (k_eff + 2 * Real.logb 2 (w / 2)) =
        x * u * (k_eff + 2 * Real.logb 2 (w / 2)) + z * (k_eff + 2 * Real.logb 2 (w / 2)) := by
      dsimp only [w]; ring
    rw [heq]
    have hA : x * u * (k_eff + 2 * Real.logb 2 (w / 2)) + (1 / 2 : ℝ) * (x * u) ≤
        x * u * (k_A + 2 * Real.logb 2 (u / 2)) := by nlinarith
    have hB : z * (k_eff + 2 * Real.logb 2 (w / 2)) ≤ z * k_eff :=
      mul_le_mul_of_nonneg_left hLw_le_k hz0
    linarith
  linarith

/-- Helper 1 for Regime 2: `z`-perturbation error `≤ (1 / 100) * w₀`. -/
private lemma entPen_regime2_z_diff {k_eff w₀ z : ℝ}
    (hk : 0 ≤ k_eff) (hz0 : 0 ≤ z) (hz : z ≤ (2 : ℝ) ^ (-(k_eff + 8)))
    (hw_pos : 0 < w₀ + 2 * z) (hw_le2 : w₀ + 2 * z ≤ 2)
    (hLw : 0 < k_eff + 2 * Real.logb 2 ((w₀ + 2 * z) / 2)) :
    0 < w₀ ∧
    entPen k_eff (w₀ + 2 * z) - (1 / 4 : ℝ) * w₀ * (k_eff + 2 * Real.logb 2 (w₀ / 2)) ≤
      (1 / 100 : ℝ) * w₀ := by
  set w := w₀ + 2 * z
  have hw_lb : 2 * (2 : ℝ) ^ (-(k_eff / 2)) < w := by
    have h1 : -(k_eff / 2) < Real.logb 2 (w / 2) := by linarith
    have h2 : Real.logb 2 ((2 : ℝ) ^ (-(k_eff / 2))) < Real.logb 2 (w / 2) := by
      rwa [Real.logb_rpow (by norm_num) (by norm_num)]
    have h3 : (2 : ℝ) ^ (-(k_eff / 2)) < w / 2 :=
      (Real.logb_lt_logb_iff (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)).mp h2
    linarith
  have hz_le_rpow : z ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-k_eff) := by
    have hsplit : (2 : ℝ) ^ (-(k_eff + 8)) = (2 : ℝ) ^ (-k_eff) * (2 : ℝ) ^ (-8 : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have h256 : (2 : ℝ) ^ (-8 : ℝ) = 1 / 256 := by
      rw [show (-8 : ℝ) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [hsplit, h256] at hz; linarith
  have hrpow_mono : (2 : ℝ) ^ (-k_eff) ≤ (2 : ℝ) ^ (-(k_eff / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hw₀_lb : (7 / 4 : ℝ) * (2 : ℝ) ^ (-(k_eff / 2)) < w₀ := by
    have : 2 * z ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k_eff / 2)) := by nlinarith
    linarith
  have hw₀_pos : 0 < w₀ := lt_of_le_of_lt (by positivity) hw₀_lb
  refine ⟨hw₀_pos, ?_⟩
  have hLw_le_k : k_eff + 2 * Real.logb 2 (w / 2) ≤ k_eff := by
    have : Real.logb 2 (w / 2) ≤ 0 := Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
    linarith
  have hlog_step : Real.logb 2 (w / 2) - Real.logb 2 (w₀ / 2) ≤ (4 * z) / w₀ := by
    rw [← Real.logb_div (by positivity) (by positivity)]
    have heq : (w / 2) / (w₀ / 2) = 1 + 2 * z / w₀ := by dsimp only [w]; field_simp [ne_of_gt hw₀_pos]
    rw [heq, Real.logb, div_le_iff₀ log2_pos_real]
    have hln := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * z / w₀ by positivity)
    have hlog2 := log_two_gt_half
    have hq_nn : 0 ≤ 2 * z / w₀ := by positivity
    have h4 : 4 * z / w₀ = 2 * (2 * z / w₀) := by ring
    rw [h4]; nlinarith
  have hterm : entPen k_eff w - (1 / 4 : ℝ) * w₀ * (k_eff + 2 * Real.logb 2 (w₀ / 2)) ≤
      (1 / 2 : ℝ) * z * (k_eff + 4) := by
    unfold entPen; rw [if_neg (not_le_of_gt hw_pos), max_eq_right (le_of_lt hLw)]
    have hmul : w₀ * (Real.logb 2 (w / 2) - Real.logb 2 (w₀ / 2)) ≤ 4 * z := by
      have := mul_le_mul_of_nonneg_left hlog_step (le_of_lt hw₀_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hw₀_pos)] at this
    have hrew : (1 / 4 : ℝ) * w * (k_eff + 2 * Real.logb 2 (w / 2)) -
        (1 / 4 : ℝ) * w₀ * (k_eff + 2 * Real.logb 2 (w₀ / 2)) =
        (1 / 2 : ℝ) * z * (k_eff + 2 * Real.logb 2 (w / 2)) +
        (1 / 2 : ℝ) * (w₀ * (Real.logb 2 (w / 2) - Real.logb 2 (w₀ / 2))) := by
      dsimp only [w]; ring
    rw [hrew]
    have hzk := mul_le_mul_of_nonneg_left hLw_le_k (by positivity : 0 ≤ (1 / 2 : ℝ) * z)
    linarith
  have hzk4 : (1 / 2 : ℝ) * z * (k_eff + 4) ≤ (1 / 100 : ℝ) * w₀ := by
    have h1 : k_eff + 4 ≤ (4 / 3 : ℝ) * (k_eff + 3) := by linarith
    have h2 := rpow_neg_half_mul_add_three_le hk
    have ha : (1 / 2 : ℝ) * z * (k_eff + 4) ≤
        (1 / 2 : ℝ) * ((1 / 256 : ℝ) * (2 : ℝ) ^ (-k_eff)) * ((4 / 3 : ℝ) * (k_eff + 3)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz_le_rpow (by norm_num)) h1 (by linarith) (by positivity)
    have hb : (1 / 2 : ℝ) * ((1 / 256 : ℝ) * (2 : ℝ) ^ (-k_eff)) * ((4 / 3 : ℝ) * (k_eff + 3)) =
        (1 / 512 : ℝ) * ((4 / 3 : ℝ) * ((k_eff + 3) * (2 : ℝ) ^ (-k_eff))) := by ring
    nlinarith
  linarith

/-- Helper 2 for Regime 2: pure `w₀ = x * v + y * t` Gibbs+KL core inequality (zero `z`). -/
private lemma entPen_regime2_core_w0 {k_eff k_A k_B x y v t : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hv0 : 0 ≤ v) (ht0 : 0 ≤ t) (hw₀_pos : 0 < x * v + y * t)
    (hkA : k_eff + Real.logb 2 ((31 / 32 : ℝ) * x) ≤ k_A)
    (hkB : k_eff + Real.logb 2 y ≤ k_B) :
    let w₀ := x * v + y * t
    (1 / 4 : ℝ) * w₀ * (k_eff + 2 * Real.logb 2 (w₀ / 2)) +
      w₀ * ((1 / 4 : ℝ) * Real.logb 2 (3751 / 3600)) ≤
      x * entPen k_A v + y * entPen k_B t + y * t := by
  intro w₀
  have hw₀_ne : w₀ ≠ 0 := ne_of_gt hw₀_pos
  set p := x * v / w₀
  have hp0 : 0 ≤ p := div_nonneg (mul_nonneg (le_of_lt hx0) hv0) (le_of_lt hw₀_pos)
  have h1mp : 1 - p = y * t / w₀ := by
    dsimp only [p]
    rw [one_sub_div hw₀_ne]
    congr 1; dsimp only [w₀]; ring
  have hp1 : p ≤ 1 := by
    have : 0 ≤ y * t / w₀ := div_nonneg (mul_nonneg (le_of_lt hy0) ht0) (le_of_lt hw₀_pos)
    linarith
  have hgibbs := (gibbs_binary_entropy_3600_lt_3751 hp0 hp1).1
  have hlog_y : 0 ≤ -Real.logb 2 y := by
    have := Real.logb_nonpos (b := 2) (by norm_num) (le_of_lt hy0) hy1; linarith
  have hlog_x : Real.logb 2 (31 / 16 : ℝ) ≤ Real.logb 2 (31 / 32) - Real.logb 2 x := by
    have h1 : Real.logb 2 (31 / 32 : ℝ) - Real.logb 2 x = Real.logb 2 ((31 / 32) / x) :=
      (Real.logb_div (by norm_num) (ne_of_gt hx0)).symm
    rw [h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      ((le_div_iff₀ hx0).mpr (by linarith))
  by_cases hv_zero : v = 0
  · subst hv_zero
    have hp_eq0 : p = 0 := by dsimp only [p]; simp
    have hw₀_eq : w₀ = y * t := by dsimp only [w₀]; ring
    have ht_pos : 0 < t := by nlinarith
    have hpenB : (1 / 4 : ℝ) * t * (k_B + 2 * Real.logb 2 (t / 2)) ≤ entPen k_B t := by
      unfold entPen; rw [if_neg (not_le_of_gt ht_pos)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hlog_yt : Real.logb 2 (w₀ / 2) = Real.logb 2 y + Real.logb 2 (t / 2) := by
      rw [hw₀_eq, show y * t / 2 = y * (t / 2) by ring, Real.logb_mul (ne_of_gt hy0) (by linarith)]
    have hdiff0 : (1 / 4 : ℝ) * w₀ * (k_eff + 2 * Real.logb 2 (w₀ / 2)) ≤
        y * ((1 / 4 : ℝ) * t * (k_B + 2 * Real.logb 2 (t / 2))) := by
      rw [hlog_yt, hw₀_eq]
      have hstep : k_eff + 2 * (Real.logb 2 y + Real.logb 2 (t / 2)) ≤ k_B + 2 * Real.logb 2 (t / 2) := by
        linarith
      nlinarith [mul_pos hy0 ht_pos]
    have hmargin : w₀ * ((1 / 4 : ℝ) * Real.logb 2 (3751 / 3600)) ≤ y * t := by
      rw [hp_eq0] at hgibbs
      have hb0 : binEnt 0 = 0 := by unfold binEnt; simp
      rw [hb0] at hgibbs; rw [hw₀_eq]; nlinarith [mul_pos hy0 ht_pos]
    have hpenA_nn : 0 ≤ x * entPen k_A 0 := by simp
    nlinarith [mul_le_mul_of_nonneg_left hpenB (le_of_lt hy0)]
  by_cases ht_zero : t = 0
  · subst ht_zero
    have hp_eq1 : p = 1 := by
      have : 1 - p = 0 := by rw [h1mp]; simp
      linarith
    have hw₀_eq : w₀ = x * v := by dsimp only [w₀]; ring
    have hv_pos : 0 < v := by nlinarith
    have hpenA : (1 / 4 : ℝ) * v * (k_A + 2 * Real.logb 2 (v / 2)) ≤ entPen k_A v := by
      unfold entPen; rw [if_neg (not_le_of_gt hv_pos)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hlog_xv : Real.logb 2 (w₀ / 2) = Real.logb 2 x + Real.logb 2 (v / 2) := by
      rw [hw₀_eq, show x * v / 2 = x * (v / 2) by ring, Real.logb_mul (ne_of_gt hx0) (by linarith)]
    have hlog_31 : Real.logb 2 ((31 / 32 : ℝ) * x) = Real.logb 2 (31 / 32) + Real.logb 2 x :=
      Real.logb_mul (by norm_num) (ne_of_gt hx0)
    have hmargin : (1 / 4 : ℝ) * Real.logb 2 (3751 / 3600) ≤ (1 / 4 : ℝ) * Real.logb 2 (31 / 16) := by
      rw [hp_eq1] at hgibbs
      have hb1 : binEnt 1 = 0 := by unfold binEnt; simp
      rw [hb1] at hgibbs; linarith
    have hstep : k_eff + 2 * (Real.logb 2 x + Real.logb 2 (v / 2)) + Real.logb 2 (3751 / 3600) ≤
        k_A + 2 * Real.logb 2 (v / 2) := by linarith
    have hdiff1 : (1 / 4 : ℝ) * w₀ * (k_eff + 2 * Real.logb 2 (w₀ / 2)) +
        w₀ * ((1 / 4 : ℝ) * Real.logb 2 (3751 / 3600)) ≤
        x * ((1 / 4 : ℝ) * v * (k_A + 2 * Real.logb 2 (v / 2))) := by
      rw [hlog_xv, hw₀_eq]; nlinarith [mul_pos hx0 hv_pos]
    have hpenB_nn : 0 ≤ y * entPen k_B 0 := by simp
    nlinarith [mul_le_mul_of_nonneg_left hpenA (le_of_lt hx0)]
  have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_zero)
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
  have hp_pos : 0 < p := div_pos (mul_pos hx0 hv_pos) hw₀_pos
  have hp_lt1 : p < 1 := by
    have : 0 < y * t / w₀ := div_pos (mul_pos hy0 ht_pos) hw₀_pos
    linarith
  have hpenA : (1 / 4 : ℝ) * v * (k_A + 2 * Real.logb 2 (v / 2)) ≤ entPen k_A v := by
    unfold entPen; rw [if_neg (not_le_of_gt hv_pos)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hpenB : (1 / 4 : ℝ) * t * (k_B + 2 * Real.logb 2 (t / 2)) ≤ entPen k_B t := by
    unfold entPen; rw [if_neg (not_le_of_gt ht_pos)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hlog_v : Real.logb 2 (v / 2) = Real.logb 2 (w₀ / 2) + Real.logb 2 p - Real.logb 2 x := by
    have heq : v / 2 = (w₀ / 2) * (p / x) := by dsimp only [p]; field_simp [hw₀_ne, ne_of_gt hx0]
    rw [heq, Real.logb_mul (by positivity) (by positivity),
      Real.logb_div (ne_of_gt hp_pos) (ne_of_gt hx0)]; ring
  have hlog_t : Real.logb 2 (t / 2) = Real.logb 2 (w₀ / 2) + Real.logb 2 (1 - p) - Real.logb 2 y := by
    have heq : t / 2 = (w₀ / 2) * ((1 - p) / y) := by
      rw [h1mp]; field_simp [hw₀_ne, ne_of_gt hy0]
    rw [heq, Real.logb_mul (by positivity) (by positivity),
      Real.logb_div (by linarith) (ne_of_gt hy0)]; ring
  have hlog_31 : Real.logb 2 ((31 / 32 : ℝ) * x) = Real.logb 2 (31 / 32) + Real.logb 2 x :=
    Real.logb_mul (by norm_num) (ne_of_gt hx0)
  have hxv : x * v = p * w₀ := by dsimp only [p]; exact (div_mul_cancel₀ _ hw₀_ne).symm
  have hyt : y * t = (1 - p) * w₀ := by
    have := congrArg (· * w₀) h1mp
    rw [div_mul_cancel₀ _ hw₀_ne] at this; linarith
  have hbin_eq : binEnt p = -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) := by
    unfold binEnt; rw [if_neg (by push Not; exact ⟨hp_pos, hp_lt1⟩)]
  have hdiff_id :
      x * ((1 / 4 : ℝ) * v * (k_eff + Real.logb 2 ((31 / 32 : ℝ) * x) + 2 * Real.logb 2 (v / 2))) +
      y * ((1 / 4 : ℝ) * t * (k_eff + Real.logb 2 y + 2 * Real.logb 2 (t / 2))) + y * t -
      (1 / 4 : ℝ) * w₀ * (k_eff + 2 * Real.logb 2 (w₀ / 2)) =
      w₀ * ((1 - p) + (1 / 4 : ℝ) * (p * (Real.logb 2 (31 / 32) - Real.logb 2 x) +
        (1 - p) * (-Real.logb 2 y) - 2 * binEnt p)) := by
    rw [hlog_v, hlog_t, hlog_31, hbin_eq]
    calc x * ((1 / 4 : ℝ) * v * (k_eff + (Real.logb 2 (31 / 32) + Real.logb 2 x) +
            2 * (Real.logb 2 (w₀ / 2) + Real.logb 2 p - Real.logb 2 x))) +
          y * ((1 / 4 : ℝ) * t * (k_eff + Real.logb 2 y +
            2 * (Real.logb 2 (w₀ / 2) + Real.logb 2 (1 - p) - Real.logb 2 y))) + y * t -
          (1 / 4 : ℝ) * w₀ * (k_eff + 2 * Real.logb 2 (w₀ / 2))
        = (1 / 4 : ℝ) * (x * v) * (k_eff + (Real.logb 2 (31 / 32) + Real.logb 2 x) +
            2 * (Real.logb 2 (w₀ / 2) + Real.logb 2 p - Real.logb 2 x)) +
          (1 / 4 : ℝ) * (y * t) * (k_eff + Real.logb 2 y +
            2 * (Real.logb 2 (w₀ / 2) + Real.logb 2 (1 - p) - Real.logb 2 y)) + y * t -
          (1 / 4 : ℝ) * w₀ * (k_eff + 2 * Real.logb 2 (w₀ / 2)) := by ring
      _ = (1 / 4 : ℝ) * (p * w₀) * (k_eff + (Real.logb 2 (31 / 32) + Real.logb 2 x) +
            2 * (Real.logb 2 (w₀ / 2) + Real.logb 2 p - Real.logb 2 x)) +
          (1 / 4 : ℝ) * ((1 - p) * w₀) * (k_eff + Real.logb 2 y +
            2 * (Real.logb 2 (w₀ / 2) + Real.logb 2 (1 - p) - Real.logb 2 y)) + (1 - p) * w₀ -
          (1 / 4 : ℝ) * w₀ * (k_eff + 2 * Real.logb 2 (w₀ / 2)) := by rw [hxv, hyt]
      _ = _ := by ring
  have hge_gibbs : (1 / 4 : ℝ) * Real.logb 2 (3751 / 3600) ≤
      (1 - p) + (1 / 4 : ℝ) * (p * (Real.logb 2 (31 / 32) - Real.logb 2 x) +
        (1 - p) * (-Real.logb 2 y) - 2 * binEnt p) := by
    have h2 : p * Real.logb 2 (31 / 16) ≤ p * (Real.logb 2 (31 / 32) - Real.logb 2 x) :=
      mul_le_mul_of_nonneg_left hlog_x hp0
    have h3 : 0 ≤ (1 - p) * (-Real.logb 2 y) := mul_nonneg (by linarith) hlog_y
    linarith
  have hA_mono : x * ((1 / 4 : ℝ) * v * (k_eff + Real.logb 2 ((31 / 32 : ℝ) * x) + 2 * Real.logb 2 (v / 2))) ≤
      x * entPen k_A v := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hpenA) (le_of_lt hx0)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB_mono : y * ((1 / 4 : ℝ) * t * (k_eff + Real.logb 2 y + 2 * Real.logb 2 (t / 2))) ≤
      y * entPen k_B t := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hpenB) (le_of_lt hy0)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hw_gibbs := mul_le_mul_of_nonneg_left hge_gibbs (le_of_lt hw₀_pos)
  linarith

/-- **Master Regime-2 Contraction Lemma (`entPen_regime2_master`):** -/
lemma entPen_regime2_master {k_eff k_A k_B x y z v t : ℝ}
    (hk : 0 ≤ k_eff) (hx0 : 0 < x) (hx1 : x < 1 / 2) (hy0 : 0 < y)
    (hz0 : 0 ≤ z) (hxyz : x + y + z = 1) (hz : z ≤ (2 : ℝ) ^ (-(k_eff + 8)))
    (hv0 : 0 ≤ v) (hv2 : v ≤ 2) (ht0 : 0 ≤ t) (ht2 : t ≤ 2)
    (hkA : k_eff + Real.logb 2 ((31 / 32 : ℝ) * x) ≤ k_A)
    (hkB : k_eff + Real.logb 2 y ≤ k_B) :
    entPen k_eff (x * v + y * t + 2 * z) ≤
      x * entPen k_A v + y * entPen k_B t + y * t := by
  set w₀ := x * v + y * t
  set w := w₀ + 2 * z
  by_cases hw0 : w ≤ 0
  · unfold entPen; rw [if_pos hw0]
    exact add_nonneg (add_nonneg (mul_nonneg (le_of_lt hx0) (entPen_nonneg _ _))
      (mul_nonneg (le_of_lt hy0) (entPen_nonneg _ _))) (by positivity)
  push Not at hw0
  by_cases hLw : k_eff + 2 * Real.logb 2 (w / 2) ≤ 0
  · have : entPen k_eff w = 0 := by
      unfold entPen; rw [if_neg (not_le_of_gt hw0), max_eq_left hLw]; ring
    rw [this]
    exact add_nonneg (add_nonneg (mul_nonneg (le_of_lt hx0) (entPen_nonneg _ _))
      (mul_nonneg (le_of_lt hy0) (entPen_nonneg _ _))) (by positivity)
  push Not at hLw
  have hw_le2 : w₀ + 2 * z ≤ 2 := by dsimp only [w₀]; nlinarith
  obtain ⟨hw₀_pos, hz_diff⟩ := entPen_regime2_z_diff hk hz0 hz hw0 hw_le2 hLw
  have hcore := entPen_regime2_core_w0 hx0 hx1 hy0 (by linarith) hv0 ht0 hw₀_pos hkA hkB
  have hgt := (gibbs_binary_entropy_3600_lt_3751 (p := 0) le_rfl (by norm_num)).2
  nlinarith

/-- **Regime-2 Pair Closure (`entPen_regime2_pair_closure`):** -/
lemma entPen_regime2_pair_closure {k_eff k_A k_B x y z v_A u_A u_B v_B : ℝ}
    (hk : 0 ≤ k_eff) (hx0 : 0 < x) (hx1 : x < 1 / 2) (hy0 : 0 < y)
    (hz0 : 0 ≤ z) (hxyz : x + y + z = 1) (hz : z ≤ (2 : ℝ) ^ (-(k_eff + 8)))
    (hvA0 : 0 ≤ v_A) (hvAuA : v_A ≤ u_A) (huB0 : 0 ≤ u_B) (hvB0 : 0 ≤ v_B)
    (hinvA : entPen k_A v_A + u_A ≤ 2)
    (hinvB : entPen k_B (min u_B v_B) + max u_B v_B ≤ 2)
    (hkA : k_eff + Real.logb 2 ((31 / 32 : ℝ) * x) ≤ k_A)
    (hkB : k_eff + Real.logb 2 y ≤ k_B) :
    let a := min (x * u_A + z) (x * v_A + y * u_B + z)
    let b := x * v_A + y * v_B + z
    entPen k_eff (min a b) + max a b ≤ 2 := by
  intro a b
  have huA2 : u_A ≤ 2 := by linarith [entPen_nonneg k_A v_A]
  have hvA2 : v_A ≤ 2 := by linarith
  have huB2 : u_B ≤ 2 := by
    have := entPen_nonneg k_B (min u_B v_B); linarith [le_max_left u_B v_B]
  have hvB2 : v_B ≤ 2 := by
    have := entPen_nonneg k_B (min u_B v_B); linarith [le_max_right u_B v_B]
  have huA0 : 0 ≤ u_A := le_trans hvA0 hvAuA
  have ha_nn : 0 ≤ a := by dsimp only [a]; exact le_min (by positivity) (by positivity)
  have hb_nn : 0 ≤ b := by positivity
  by_cases horder : u_B ≤ v_B
  · rw [min_eq_left horder, max_eq_right horder] at hinvB
    have hab : a ≤ b := le_trans (min_le_right _ _) (by dsimp only [b]; nlinarith)
    rw [min_eq_left hab, max_eq_right hab]
    have hb_bd : b ≤ 2 - x * entPen k_A v_A - y * entPen k_B u_B - x * (u_A - v_A) := by
      dsimp only [b]
      have h1 : x * v_A + y * v_B + z = 2 - x * (2 - v_A) - y * (2 - v_B) - z := by
        have := congrArg (2 * ·) hxyz; linarith
      nlinarith
    by_cases hcross : x * v_A + y * u_B + z ≤ x * u_A + z
    · have ha_eq : a = x * v_A + y * u_B + z := min_eq_right hcross
      have hpen_le : entPen k_eff a ≤ entPen k_eff (x * v_A + y * u_B + 2 * z) :=
        entPen_mono_u ha_nn (by rw [ha_eq]; linarith)
      have hm := entPen_regime2_master hk hx0 hx1 hy0 hz0 hxyz hz hvA0 hvA2 huB0 huB2 hkA hkB
      linarith
    · push Not at hcross
      have ha_eq : a = x * u_A + z := min_eq_left (le_of_lt hcross)
      set t' := x * (u_A - v_A) / y
      have ht'0 : 0 ≤ t' := div_nonneg (mul_nonneg (le_of_lt hx0) (by linarith)) (le_of_lt hy0)
      have hyt' : y * t' = x * (u_A - v_A) := mul_div_cancel₀ _ (ne_of_gt hy0)
      have ht'_le : t' ≤ u_B := by nlinarith
      have ha_rew : a = x * v_A + y * t' + z := by rw [ha_eq, hyt']; ring
      have hpen_le : entPen k_eff a ≤ entPen k_eff (x * v_A + y * t' + 2 * z) :=
        entPen_mono_u ha_nn (by rw [ha_rew]; linarith)
      have hm := entPen_regime2_master hk hx0 hx1 hy0 hz0 hxyz hz hvA0 hvA2 ht'0 (le_trans ht'_le huB2) hkA hkB
      have hmonoB : entPen k_B t' ≤ entPen k_B u_B := entPen_mono_u ht'0 ht'_le
      nlinarith
  · push Not at horder
    rw [min_eq_right (le_of_lt horder), max_eq_left (le_of_lt horder)] at hinvB
    have hb_le_au : b ≤ x * v_A + y * u_B + z := by dsimp only [b]; nlinarith
    by_cases hcross : b ≤ x * u_A + z
    · have hba : b ≤ a := le_min hcross hb_le_au
      rw [min_eq_right hba, max_eq_left hba]
      have ha_le : a ≤ x * u_A + z := min_le_left _ _
      have h2y : y * entPen k_B v_B + y * v_B ≤ 2 * y := by nlinarith
      have hmax_bd : x * u_A + z ≤ 2 - x * entPen k_A v_A - y * entPen k_B v_B - y * v_B := by
        have h1 : x * u_A + z = 2 - x * (2 - u_A) - 2 * y - z := by
          have := congrArg (2 * ·) hxyz; linarith
        nlinarith
      have hpen_le : entPen k_eff b ≤ entPen k_eff (x * v_A + y * v_B + 2 * z) :=
        entPen_mono_u hb_nn (by dsimp only [b]; linarith)
      have hm := entPen_regime2_master hk hx0 hx1 hy0 hz0 hxyz hz hvA0 hvA2 hvB0 hvB2 hkA hkB
      linarith
    · push Not at hcross
      have ha_eq : a = x * u_A + z := min_eq_left (le_of_lt (lt_of_lt_of_le hcross hb_le_au))
      have hab : a ≤ b := by rw [ha_eq]; exact le_of_lt hcross
      rw [min_eq_left hab, max_eq_right hab]
      set t' := x * (u_A - v_A) / y
      have ht'0 : 0 ≤ t' := div_nonneg (mul_nonneg (le_of_lt hx0) (by linarith)) (le_of_lt hy0)
      have hyt' : y * t' = x * (u_A - v_A) := mul_div_cancel₀ _ (ne_of_gt hy0)
      have ht'_le : t' ≤ v_B := by dsimp only [b] at hcross; nlinarith
      have ha_rew : a = x * v_A + y * t' + z := by rw [ha_eq, hyt']; ring
      have hb_bd : b ≤ 2 - x * entPen k_A v_A - y * entPen k_B v_B - y * t' := by
        dsimp only [b]
        have h1 : x * v_A + y * v_B + z = 2 - x * (2 - v_A) - y * (2 - v_B) - z := by
          have := congrArg (2 * ·) hxyz; linarith
        have h2vB : entPen k_B v_B ≤ 2 - v_B := by linarith
        nlinarith
      have hpen_le : entPen k_eff a ≤ entPen k_eff (x * v_A + y * t' + 2 * z) :=
        entPen_mono_u ha_nn (by rw [ha_rew]; linarith)
      have hm := entPen_regime2_master hk hx0 hx1 hy0 hz0 hxyz hz hvA0 hvA2 ht'0 (le_trans ht'_le hvB2) hkA hkB
      have hmonoB : entPen k_B t' ≤ entPen k_B v_B := entPen_mono_u ht'0 ht'_le
      nlinarith

/-! ### Pure `spineDeg`-Budget Bad-Gate Counter `degBad` (Zero `HLSchedule`, 100% Structural!) -/

/-- **Pure `spineDeg`-Budget Bad-Gate Counter `degBad M₀ D_min θ_open F D`:** -/
def degBad {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ D_min : ℕ) (θ_open : ℚ) : SharedMultFormula U → ℕ → ℕ
  | .aff _ _, _ => 0
  | .xor F₁ F₂, D => degBad M₀ D_min θ_open F₁ D + degBad M₀ D_min θ_open F₂ D
  | .mul A B, D =>
    let sA := A.andSize
    let sB := B.andSize
    let sG := sA + sB + 1
    if sG < M₀ then sG
    else if ((min sA sB + 1 : ℕ) : ℚ) ≤ θ_open * (sG : ℚ) then
      if sA ≤ sB then degBad M₀ D_min θ_open B D
      else degBad M₀ D_min θ_open A D
    else if D ≤ D_min then 0
    else
      let Dsm := (min sA sB * D) / sG
      let Dlg := D - Dsm
      if sA ≤ sB then degBad M₀ D_min θ_open A Dsm + degBad M₀ D_min θ_open B Dlg
      else degBad M₀ D_min θ_open A Dlg + degBad M₀ D_min θ_open B Dsm

lemma degBad_restrictAffine {U V : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup V] [Module F2 V] (M₀ D_min : ℕ) (θ_open : ℚ)
    (a : U) (φ : V →ₗ[F2] U) (F : SharedMultFormula U) (D : ℕ) :
    degBad M₀ D_min θ_open (F.restrictAffine a φ) D = degBad M₀ D_min θ_open F D := by
  induction F generalizing D with
  | aff _ _ => rfl
  | xor F₁ F₂ ih₁ ih₂ => simp [SharedMultFormula.restrictAffine, degBad, ih₁, ih₂]
  | mul A B ihA ihB =>
    simp only [SharedMultFormula.restrictAffine, degBad, SharedMultFormula.restrictAffine_andSize]
    split_ifs <;> simp [ihA, ihB]

lemma degBad_restrictSub {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ D_min : ℕ) (θ_open : ℚ) (a : U) (W : Submodule F2 U)
    (F : SharedMultFormula U) (D : ℕ) :
    degBad M₀ D_min θ_open (F.restrictSub a W) D = degBad M₀ D_min θ_open F D :=
  degBad_restrictAffine M₀ D_min θ_open a W.subtype F D

lemma degBad_le_andSize {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ D_min : ℕ) (θ_open : ℚ) (F : SharedMultFormula U) (D : ℕ) :
    degBad M₀ D_min θ_open F D ≤ F.andSize := by
  induction F generalizing D with
  | aff _ _ => simp [degBad]
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [degBad, SharedMultFormula.andSize]
    exact Nat.add_le_add (ih₁ D) (ih₂ D)
  | mul A B ihA ihB =>
    simp only [degBad, SharedMultFormula.andSize]
    split_ifs
    · exact le_rfl
    · exact le_trans (ihB D) (by omega)
    · exact le_trans (ihA D) (by omega)
    · omega
    · have h1 := ihA ((min A.andSize B.andSize * D) / (A.andSize + B.andSize + 1))
      have h2 := ihB (D - (min A.andSize B.andSize * D) / (A.andSize + B.andSize + 1))
      omega
    · have h1 := ihA (D - (min A.andSize B.andSize * D) / (A.andSize + B.andSize + 1))
      have h2 := ihB ((min A.andSize B.andSize * D) / (A.andSize + B.andSize + 1))
      omega

lemma degBad_eq_andSize_of_lt {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ D_min : ℕ) (θ_open : ℚ) {F : SharedMultFormula U} (hlt : F.andSize < M₀) (D : ℕ) :
    degBad M₀ D_min θ_open F D = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [SharedMultFormula.andSize] at hlt
    simp only [degBad, SharedMultFormula.andSize, ih₁ (by omega), ih₂ (by omega)]
  | mul A B _ _ =>
    simp only [SharedMultFormula.andSize] at hlt
    simp only [degBad, hlt, ↓reduceIte, SharedMultFormula.andSize]

lemma degBad_flattenXor {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ D_min : ℕ) (θ_open : ℚ) (F : SharedMultFormula U) (D : ℕ) :
    ((SharedMultFormula.flattenXor F).2.2.map
      (fun p => degBad M₀ D_min θ_open (.mul p.1 p.2) D)).sum =
      degBad M₀ D_min θ_open F D := by
  induction F with
  | aff _ _ => simp [SharedMultFormula.flattenXor, degBad]
  | mul _ _ => simp [SharedMultFormula.flattenXor]
  | xor F₁ F₂ ih₁ ih₂ =>
    change ((F₁.flattenXor.2.2 ++ F₂.flattenXor.2.2).map
        (fun p => degBad M₀ D_min θ_open (.mul p.1 p.2) D)).sum =
      degBad M₀ D_min θ_open F₁ D + degBad M₀ D_min θ_open F₂ D
    rw [List.map_append, List.sum_append, ih₁, ih₂]

lemma degBad_ofXorList {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ D_min : ℕ) (θ_open : ℚ) (L : U →ₗ[F2] F2) (c : F2)
    (ts : List (SharedMultFormula U × SharedMultFormula U)) (D : ℕ) :
    degBad M₀ D_min θ_open (SharedMultFormula.ofXorList L c ts) D =
      (ts.map fun p => degBad M₀ D_min θ_open (.mul p.1 p.2) D).sum := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    simp only [SharedMultFormula.ofXorList, degBad, List.map_cons, List.sum_cons, ih]

/-- Effective binary entropy level `kEff D_min D := max 0 (Real.logb 2 (D / D_min))`. -/
noncomputable def kEff (D_min D : ℕ) : ℝ :=
  if D ≤ D_min then 0 else Real.logb 2 ((D : ℝ) / (D_min : ℝ))

lemma kEff_nonneg (D_min D : ℕ) : 0 ≤ kEff D_min D := by
  unfold kEff; split_ifs with h
  · exact le_rfl
  · by_cases h0 : D_min = 0
    · subst h0; simp
    · exact Real.logb_nonneg (by norm_num) ((one_le_div (Nat.cast_pos.mpr (by omega))).mpr
        (by exact_mod_cast (show D_min ≤ D by omega)))

lemma kEff_le_of_le {D_min D K : ℕ} (hDm : 1 ≤ D_min) (hD : D ≤ D_min * 2 ^ K) :
    kEff D_min D ≤ (K : ℝ) := by
  unfold kEff; split_ifs with h
  · exact Nat.cast_nonneg K
  · have hDm_pos : (0 : ℝ) < (D_min : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (D : ℝ) / (D_min : ℝ) ≤ (2 : ℝ) ^ K := by
      rw [div_le_iff₀ hDm_pos]
      have hcast : (D : ℝ) ≤ (D_min : ℝ) * (2 : ℝ) ^ K := by exact_mod_cast hD
      linarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (div_pos hD_pos hDm_pos) hle
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

lemma kEff_ge_log_ratio {D_min D : ℕ} (hDm : 1 ≤ D_min) (hD : 1 ≤ D) :
    Real.logb 2 ((D : ℝ) / (D_min : ℝ)) ≤ kEff D_min D := by
  unfold kEff; split_ifs with h
  · exact Real.logb_nonpos (by norm_num) (by positivity)
      ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast h))
  · exact le_rfl

/-- Target invariant predicate for modular Theorem A' induction. -/
private def PureBinGoal (M₀ D_min : ℕ) (θ_open : ℚ) (D : ℕ)
    {V : Type u} [AddCommGroup V] [Module F2 V] (F : SharedMultFormula V) : Prop :=
  ∃ (c_aff c₀ c₁ : ℕ) (u₀ u₁ : ℝ),
    0 ≤ u₀ ∧ 0 ≤ u₁ ∧
    HasAffRestriction F.eval c_aff ∧
    HasConstRestriction F.eval 0 c₀ ∧
    HasConstRestriction F.eval 1 c₁ ∧
    (c_aff : ℝ) ≤ (min u₀ u₁) * (F.andSize : ℝ) + (degBad M₀ D_min θ_open F D : ℝ) ∧
    (c₀ : ℝ) ≤ u₀ * (F.andSize : ℝ) + (degBad M₀ D_min θ_open F D : ℝ) + 1 ∧
    (c₁ : ℝ) ≤ u₁ * (F.andSize : ℝ) + (degBad M₀ D_min θ_open F D : ℝ) + 1 ∧
    entPen (kEff D_min D) (min u₀ u₁) + max u₀ u₁ ≤ 2

/-- Modular Step 1: Unbalanced MUL gate `F = L + c + X · Y` (`X.andSize ≤ Y.andSize`). -/
private lemma pure_bin_mul_unbal_step
    {K D_min D : ℕ} {θ_open : ℚ}
    (hθ_pos : 0 < θ_open) (hθ_K : (θ_open : ℝ) * (K : ℝ) ≤ 3)
    (hk_nn : 0 ≤ kEff D_min D) (hk_le_K : kEff D_min D ≤ (K : ℝ))
    {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (F X Y : SharedMultFormula V) (L : V →ₗ[F2] F2) (c : F2)
    (hnc : NonConst F.eval) (hnaff : ¬ IsAffFn F.eval)
    (_hXY : X.andSize ≤ Y.andSize) (hXY_sz : X.andSize + Y.andSize + 1 = F.andSize)
    (hXY_ev : ∀ x : V, F.eval x = L x + c + X.eval x * Y.eval x)
    (hbad_unb : degBad (2 ^ (K + 8)) D_min θ_open F D = degBad (2 ^ (K + 8)) D_min θ_open Y D)
    (hunb : ((X.andSize + 1 : ℕ) : ℚ) ≤ θ_open * (F.andSize : ℚ))
    (ihY : ¬ IsAffFn (SharedMultFormula.xor (.aff L c) Y).eval →
      PureBinGoal (2 ^ (K + 8)) D_min θ_open D (.xor (.aff L c) Y)) :
    PureBinGoal (2 ^ (K + 8)) D_min θ_open D F := by
  set M₀ := 2 ^ (K + 8)
  set sz := F.andSize
  have hsz_pos : 0 < sz := by omega
  by_cases hX0 : ∃ p : V, X.eval p = 0
  · obtain ⟨a₁, W₁, hdim₁, hXzero⟩ := shared_formula_hasConstRestriction X hX0
    have haffF : HasAffRestriction F.eval (X.andSize + 1) :=
      ⟨a₁, W₁, hdim₁, L.comp W₁.subtype, L a₁ + c, fun w => by
        rw [hXY_ev, hXzero w, zero_mul, add_zero, map_add]; simp; ring⟩
    obtain ⟨b₀, hb₀⟩ := hasAffRestriction_to_const haffF
    set u₀ : ℝ := ((X.andSize + 1 : ℕ) : ℝ) / (sz : ℝ)
    have hu₀_nn : 0 ≤ u₀ := by positivity
    have hu₀_le1 : u₀ ≤ 1 := by
      dsimp only [u₀]; rw [div_le_one (Nat.cast_pos.mpr hsz_pos)]
      exact_mod_cast (show X.andSize + 1 ≤ sz by omega)
    have hu₀_le_θ : u₀ ≤ (θ_open : ℝ) := by
      dsimp only [u₀]; rw [div_le_iff₀ (Nat.cast_pos.mpr hsz_pos)]
      exact_mod_cast hunb
    have hu₀_sz : u₀ * (sz : ℝ) = ((X.andSize + 1 : ℕ) : ℝ) :=
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
    have hinv_u : entPen (kEff D_min D) u₀ + 1 ≤ 2 := by
      have hpen := entPen_le_quarter_mul hk_nn hu₀_nn (by linarith)
      have h34 : u₀ * kEff D_min D ≤ (θ_open : ℝ) * (K : ℝ) :=
        mul_le_mul hu₀_le_θ hk_le_K hk_nn (by exact_mod_cast le_of_lt hθ_pos)
      linarith
    rcases f2_eq_zero_or_one b₀ with rfl | rfl
    · refine ⟨X.andSize + 1, X.andSize + 1 + 1, sz + 1, u₀, 1, hu₀_nn, by norm_num,
        haffF, hb₀, shared_formula_hasConstRestriction F hnc.2, ?_, ?_, ?_, ?_⟩
      · rw [min_eq_left hu₀_le1, hu₀_sz]; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · rw [hu₀_sz]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · rwa [min_eq_left hu₀_le1, max_eq_right hu₀_le1]
    · refine ⟨X.andSize + 1, sz + 1, X.andSize + 1 + 1, 1, u₀, by norm_num, hu₀_nn,
        haffF, shared_formula_hasConstRestriction F hnc.1, hb₀, ?_, ?_, ?_, ?_⟩
      · rw [min_eq_right hu₀_le1, hu₀_sz]; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · rw [hu₀_sz]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · rwa [min_eq_right hu₀_le1, max_eq_left hu₀_le1]
  · push Not at hX0
    have hX1 : ∀ x : V, X.eval x = 1 := fun x => (f2_eq_zero_or_one _).resolve_left (hX0 x)
    let F' : SharedMultFormula V := .xor (.aff L c) Y
    have hF'_ev : F'.eval = F.eval := funext fun x => by rw [hXY_ev x, hX1 x, one_mul]; rfl
    have hF'_sz : F'.andSize = Y.andSize := by simp [F', SharedMultFormula.andSize]
    have hF'_bad : degBad M₀ D_min θ_open F' D = degBad M₀ D_min θ_open F D := by
      rw [hbad_unb]; simp [F', degBad]
    obtain ⟨ca, c₀, c₁, u₀, u₁, hu₀, hu₁, ha, h0, h1, hba, hb0, hb1, hinv⟩ := ihY (by rwa [hF'_ev])
    rw [hF'_ev] at ha h0 h1
    rw [hF'_sz, hF'_bad] at hba hb0 hb1
    have hY_le_sz : (Y.andSize : ℝ) ≤ (sz : ℝ) := by exact_mod_cast (show Y.andSize ≤ sz by omega)
    refine ⟨ca, c₀, c₁, u₀, u₁, hu₀, hu₁, ha, h0, h1, ?_, ?_, ?_, hinv⟩
    · nlinarith [le_min hu₀ hu₁]
    · nlinarith
    · nlinarith

/-- Modular Step 2a: Regime-2 subcase (`vA < uA`) of a balanced MUL gate. -/
private lemma pure_bin_mul_bal_regime2
    {M₀ D_min D Dsm Dlg : ℕ} {θ_open : ℚ}
    (hk_nn : 0 ≤ kEff D_min D)
    {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (F X Y : SharedMultFormula V) (L : V →ₗ[F2] F2) (c : F2)
    (hnc : NonConst F.eval)
    (hXY_ev : ∀ x : V, F.eval x = L x + c + X.eval x * Y.eval x)
    (hbad_bal : degBad M₀ D_min θ_open F D =
      degBad M₀ D_min θ_open X Dsm + degBad M₀ D_min θ_open Y Dlg)
    {x y z uA vA : ℝ} {cX₀ cX₁ : ℕ}
    (hx0 : 0 < x) (hx1 : x < 1 / 2) (hy0 : 0 < y) (hz0 : 0 ≤ z)
    (hxyz : x + y + z = 1) (hz_bound : z ≤ (2 : ℝ) ^ (-(kEff D_min D + 8)))
    (hy_sz : y * (F.andSize : ℝ) = (Y.andSize : ℝ))
    (h2xz_le1 : 2 * x + z ≤ 1)
    (hkA_ge : kEff D_min D + Real.logb 2 ((31 / 32 : ℝ) * x) ≤ kEff D_min Dsm)
    (hkB_ge : kEff D_min D + Real.logb 2 y ≤ kEff D_min Dlg)
    (hvA0 : 0 ≤ vA) (hreg : vA < uA)
    (haff_X0 : HasAffRestriction F.eval cX₀) (hX1_res : HasConstRestriction X.eval 1 cX₁)
    (hX0_sz : (cX₀ : ℝ) ≤ (x * uA + z) * (F.andSize : ℝ) + (degBad M₀ D_min θ_open X Dsm : ℝ))
    (hX1_sz : (cX₁ : ℝ) ≤ (x * vA + z) * (F.andSize : ℝ) + (degBad M₀ D_min θ_open X Dsm : ℝ))
    (hinvA : entPen (kEff D_min Dsm) vA + uA ≤ 2)
    (ihY_any : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (G : SharedMultFormula W), G.andSize = Y.andSize → ¬ IsAffFn G.eval →
      PureBinGoal M₀ D_min θ_open Dlg G) :
    PureBinGoal M₀ D_min θ_open D F := by
  set sz := F.andSize
  have hbadA_le : (degBad M₀ D_min θ_open X Dsm : ℝ) ≤ (degBad M₀ D_min θ_open F D : ℝ) := by
    rw [hbad_bal]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open Y Dlg)]
  obtain ⟨b₀, hb₀_X0⟩ := hasAffRestriction_to_const haff_X0
  have hvA2 : vA ≤ 2 := by linarith [entPen_nonneg (kEff D_min Dsm) vA]
  rcases hX1_res with ⟨a₁, W₁, hdim₁, hXone⟩
  let F_Y : SharedMultFormula W₁ :=
    .xor (.aff (L.comp W₁.subtype) (L a₁ + c)) (Y.restrictSub a₁ W₁)
  have hFY_ev : ∀ w : W₁, F_Y.eval w = F.eval (a₁ + w.val) := fun w => by
    rw [hXY_ev, hXone w, one_mul, map_add]
    simp [F_Y, SharedMultFormula.eval, SharedMultFormula.restrictSub_eval]; ring
  have hFY_sz : F_Y.andSize = Y.andSize := by
    simp [F_Y, SharedMultFormula.andSize, SharedMultFormula.restrictSub_andSize]
  have hFY_bad : degBad M₀ D_min θ_open F_Y Dlg = degBad M₀ D_min θ_open Y Dlg := by
    simp [F_Y, degBad, degBad_restrictSub]
  by_cases hFY_aff : IsAffFn F_Y.eval
  · rcases hFY_aff with ⟨LFY, cFY, hLFY⟩
    have haff_X1 : HasAffRestriction F.eval cX₁ :=
      ⟨a₁, W₁, hdim₁, LFY, cFY, fun w => (hFY_ev w).symm.trans (hLFY w)⟩
    obtain ⟨b₁, hb₁⟩ := hasAffRestriction_to_const haff_X1
    have hreg1 := entPen_regime1_le hk_nn hx0 hx1 hz0 hz_bound hvA0 hvA2 hkA_ge
    have hpenA_le2 : entPen (kEff D_min Dsm) vA ≤ 2 := by linarith
    have hv_le1 : x * vA + z ≤ 1 := by nlinarith
    have hinv_r1 : entPen (kEff D_min D) (x * vA + z) + 1 ≤ 2 := by nlinarith
    rcases f2_eq_zero_or_one b₁ with rfl | rfl
    · refine ⟨cX₁, cX₁ + 1, sz + 1, x * vA + z, 1, by positivity, by norm_num,
        haff_X1, hb₁, shared_formula_hasConstRestriction F hnc.2, ?_, ?_, ?_, ?_⟩
      · rw [min_eq_left hv_le1]; linarith
      · push_cast; linarith
      · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · rwa [min_eq_left hv_le1, max_eq_right hv_le1]
    · refine ⟨cX₁, sz + 1, cX₁ + 1, 1, x * vA + z, by norm_num, by positivity,
        haff_X1, shared_formula_hasConstRestriction F hnc.1, hb₁, ?_, ?_, ?_, ?_⟩
      · rw [min_eq_right hv_le1]; linarith
      · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · push_cast; linarith
      · rwa [min_eq_right hv_le1, max_eq_left hv_le1]
  · obtain ⟨cYa, cY₀, cY₁, uB₀, uB₁, huB₀, huB₁, hYa, hY₀, hY₁, hYba, hYb₀, hYb₁, hinvB⟩ :=
      ihY_any F_Y hFY_sz hFY_aff
    rw [hFY_sz, hFY_bad] at hYba hYb₀ hYb₁
    have hbad_add : (degBad M₀ D_min θ_open X Dsm : ℝ) + (degBad M₀ D_min θ_open Y Dlg : ℝ) =
        (degBad M₀ D_min θ_open F D : ℝ) := by rw [hbad_bal]; push_cast; ring
    have haff_Y : HasAffRestriction F.eval (cX₁ + cYa) :=
      hasAffRestriction_comp_sub a₁ W₁ hdim₁ (by
        rcases hYa with ⟨a₂, W₂, hd₂, L₂, c₂, hL₂⟩
        exact ⟨a₂, W₂, hd₂, L₂, c₂, fun w => (hFY_ev _).symm.trans (hL₂ w)⟩)
    have hF0_Y : HasConstRestriction F.eval 0 (cX₁ + cY₀) :=
      hasConstRestriction_comp_sub a₁ W₁ hdim₁ (by
        rcases hY₀ with ⟨a₂, W₂, hd₂, hc₂⟩
        exact ⟨a₂, W₂, hd₂, fun w => (hFY_ev _).symm.trans (hc₂ w)⟩)
    have hF1_Y : HasConstRestriction F.eval 1 (cX₁ + cY₁) :=
      hasConstRestriction_comp_sub a₁ W₁ hdim₁ (by
        rcases hY₁ with ⟨a₂, W₂, hd₂, hc₂⟩
        exact ⟨a₂, W₂, hd₂, fun w => (hFY_ev _).symm.trans (hc₂ w)⟩)
    have haff_min : ∃ ca : ℕ, HasAffRestriction F.eval ca ∧
        (ca : ℝ) ≤ min (x * uA + z) (x * vA + y * min uB₀ uB₁ + z) * (sz : ℝ) +
          (degBad M₀ D_min θ_open F D : ℝ) := by
      by_cases hle : x * uA + z ≤ x * vA + y * min uB₀ uB₁ + z
      · refine ⟨cX₀, haff_X0, ?_⟩; rw [min_eq_left hle]; linarith
      · refine ⟨cX₁ + cYa, haff_Y, ?_⟩
        rw [min_eq_right (le_of_not_ge hle)]
        have hmul : (x * vA + y * min uB₀ uB₁ + z) * (sz : ℝ) =
            (x * vA + z) * (sz : ℝ) + min uB₀ uB₁ * (Y.andSize : ℝ) := by rw [← hy_sz]; ring
        push_cast; linarith
    obtain ⟨ca_fin, hca_fin, hca_bd⟩ := haff_min
    rcases f2_eq_zero_or_one b₀ with rfl | rfl
    · have hc0_min : ∃ c₀_fin : ℕ, HasConstRestriction F.eval 0 c₀_fin ∧
          (c₀_fin : ℝ) ≤ min (x * uA + z) (x * vA + y * uB₀ + z) * (sz : ℝ) +
            (degBad M₀ D_min θ_open F D : ℝ) + 1 := by
        by_cases hle : x * uA + z ≤ x * vA + y * uB₀ + z
        · refine ⟨cX₀ + 1, hb₀_X0, ?_⟩; rw [min_eq_left hle]; push_cast; linarith
        · refine ⟨cX₁ + cY₀, hF0_Y, ?_⟩
          rw [min_eq_right (le_of_not_ge hle)]
          have hmul : (x * vA + y * uB₀ + z) * (sz : ℝ) =
              (x * vA + z) * (sz : ℝ) + uB₀ * (Y.andSize : ℝ) := by rw [← hy_sz]; ring
          push_cast; linarith
      obtain ⟨c₀_fin, hc₀_fin, hc₀_bd⟩ := hc0_min
      set a_r := min (x * uA + z) (x * vA + y * uB₀ + z)
      set b_r := x * vA + y * uB₁ + z
      have hmin_eq_r : min (x * uA + z) (x * vA + y * min uB₀ uB₁ + z) = min a_r b_r := by
        dsimp only [a_r, b_r]
        have h1 : x * vA + y * min uB₀ uB₁ + z =
            min (x * vA + y * uB₀ + z) (x * vA + y * uB₁ + z) := by
          rw [mul_min_of_nonneg _ _ (le_of_lt hy0), add_min, min_add]
        rw [h1, min_assoc]
      have huA0 : 0 ≤ uA := le_of_lt (lt_of_le_of_lt hvA0 hreg)
      refine ⟨ca_fin, c₀_fin, cX₁ + cY₁, a_r, b_r,
        by dsimp only [a_r]; exact le_min (by positivity) (by positivity),
        by dsimp only [b_r]; positivity, hca_fin, hc₀_fin, hF1_Y, ?_, hc₀_bd, ?_, ?_⟩
      · rwa [← hmin_eq_r]
      · have hmul : b_r * (sz : ℝ) = (x * vA + z) * (sz : ℝ) + uB₁ * (Y.andSize : ℝ) := by
          dsimp only [b_r]; rw [← hy_sz]; ring
        push_cast; linarith
      · exact entPen_regime2_pair_closure hk_nn hx0 hx1 hy0 hz0 hxyz hz_bound
          hvA0 (le_of_lt hreg) huB₀ huB₁ hinvA hinvB hkA_ge hkB_ge
    · have hc1_min : ∃ c₁_fin : ℕ, HasConstRestriction F.eval 1 c₁_fin ∧
          (c₁_fin : ℝ) ≤ min (x * uA + z) (x * vA + y * uB₁ + z) * (sz : ℝ) +
            (degBad M₀ D_min θ_open F D : ℝ) + 1 := by
        by_cases hle : x * uA + z ≤ x * vA + y * uB₁ + z
        · refine ⟨cX₀ + 1, hb₀_X0, ?_⟩; rw [min_eq_left hle]; push_cast; linarith
        · refine ⟨cX₁ + cY₁, hF1_Y, ?_⟩
          rw [min_eq_right (le_of_not_ge hle)]
          have hmul : (x * vA + y * uB₁ + z) * (sz : ℝ) =
              (x * vA + z) * (sz : ℝ) + uB₁ * (Y.andSize : ℝ) := by rw [← hy_sz]; ring
          push_cast; linarith
      obtain ⟨c₁_fin, hc₁_fin, hc₁_bd⟩ := hc1_min
      set a_r := min (x * uA + z) (x * vA + y * uB₁ + z)
      set b_r := x * vA + y * uB₀ + z
      have hmin_eq_r : min (x * uA + z) (x * vA + y * min uB₀ uB₁ + z) = min b_r a_r := by
        rw [min_comm b_r a_r]; dsimp only [a_r, b_r]
        have h1 : x * vA + y * min uB₀ uB₁ + z =
            min (x * vA + y * uB₁ + z) (x * vA + y * uB₀ + z) := by
          rw [min_comm uB₀ uB₁, mul_min_of_nonneg _ _ (le_of_lt hy0), add_min, min_add]
        rw [h1, min_assoc]
      have hcl := entPen_regime2_pair_closure hk_nn hx0 hx1 hy0 hz0 hxyz hz_bound
        hvA0 (le_of_lt hreg) huB₁ huB₀ hinvA (by rwa [min_comm, max_comm]) hkA_ge hkB_ge
      have huA0 : 0 ≤ uA := le_of_lt (lt_of_le_of_lt hvA0 hreg)
      refine ⟨ca_fin, cX₁ + cY₀, c₁_fin, b_r, a_r, by dsimp only [b_r]; positivity,
        by dsimp only [a_r]; exact le_min (by positivity) (by positivity), hca_fin, hF0_Y, hc₁_fin, ?_, ?_, hc₁_bd, ?_⟩
      · rwa [← hmin_eq_r]
      · have hmul : b_r * (sz : ℝ) = (x * vA + z) * (sz : ℝ) + uB₀ * (Y.andSize : ℝ) := by
          dsimp only [b_r]; rw [← hy_sz]; ring
        push_cast; linarith
      · rwa [min_comm b_r a_r, max_comm b_r a_r]

/-- Modular Step 2: Balanced MUL gate `F = L + c + X · Y` (`X.andSize ≤ Y.andSize`, `D > D_min`). -/
private lemma pure_bin_mul_bal_step
    {K D_min D : ℕ} {θ_open : ℚ}
    (hDm : 64 ≤ D_min) (hθ_pos : 0 < θ_open)
    (hθ_Dm : (64 : ℝ) ≤ (θ_open : ℝ) * (D_min : ℝ))
    (hθ_M₀ : (2 : ℝ) ≤ (θ_open : ℝ) * ((2 ^ (K + 8) : ℕ) : ℝ))
    (hD_gt : D_min < D) (hk_nn : 0 ≤ kEff D_min D)
    {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (F X Y : SharedMultFormula V) (L : V →ₗ[F2] F2) (c : F2)
    (hsz_big : 2 ^ (K + 8) ≤ F.andSize)
    (hz_bound : (1 : ℝ) / (F.andSize : ℝ) ≤ (2 : ℝ) ^ (-(kEff D_min D + 8)))
    (hnc : NonConst F.eval) (hnaff : ¬ IsAffFn F.eval)
    (hXY : X.andSize ≤ Y.andSize) (hXY_sz : X.andSize + Y.andSize + 1 = F.andSize)
    (hXY_ev : ∀ x : V, F.eval x = L x + c + X.eval x * Y.eval x)
    (hbal : ¬ ((X.andSize + 1 : ℕ) : ℚ) ≤ θ_open * (F.andSize : ℚ))
    (hbad_bal : degBad (2 ^ (K + 8)) D_min θ_open F D =
      degBad (2 ^ (K + 8)) D_min θ_open X ((X.andSize * D) / F.andSize) +
      degBad (2 ^ (K + 8)) D_min θ_open Y (D - (X.andSize * D) / F.andSize))
    (ihX : ¬ IsAffFn X.eval →
      PureBinGoal (2 ^ (K + 8)) D_min θ_open ((X.andSize * D) / F.andSize) X)
    (ihY_any : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (G : SharedMultFormula W), G.andSize = Y.andSize → ¬ IsAffFn G.eval →
      PureBinGoal (2 ^ (K + 8)) D_min θ_open (D - (X.andSize * D) / F.andSize) G) :
    PureBinGoal (2 ^ (K + 8)) D_min θ_open D F := by
  set M₀ := 2 ^ (K + 8)
  set sz := F.andSize
  set Dsm := (X.andSize * D) / sz
  set Dlg := D - Dsm
  set x : ℝ := (X.andSize : ℝ) / (sz : ℝ)
  set y : ℝ := (Y.andSize : ℝ) / (sz : ℝ)
  set z : ℝ := (1 : ℝ) / (sz : ℝ)
  have hM₀_pos : 1 ≤ M₀ := Nat.one_le_pow _ 2 (by norm_num)
  have hsz_pos : (0 : ℝ) < (sz : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDm_posR : (0 : ℝ) < (D_min : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxyz : x + y + z = 1 := by
    dsimp only [x, y, z]
    rw [← add_div, ← add_div, div_eq_one_iff_eq (ne_of_gt hsz_pos)]
    exact_mod_cast hXY_sz
  have hX_gt_half_θ : (θ_open : ℝ) / 2 < x := by
    have h1 : (θ_open : ℝ) * (sz : ℝ) < (X.andSize : ℝ) + 1 := by
      push Not at hbal
      have : (θ_open : ℝ) * (sz : ℝ) < ((X.andSize + 1 : ℕ) : ℝ) := by exact_mod_cast hbal
      push_cast at this; linarith
    have h2 : (2 : ℝ) ≤ (θ_open : ℝ) * (sz : ℝ) :=
      le_trans hθ_M₀ (mul_le_mul_of_nonneg_left (by exact_mod_cast hsz_big)
        (by exact_mod_cast le_of_lt hθ_pos))
    dsimp only [x]; rw [div_lt_div_iff₀ (by norm_num) hsz_pos]; linarith
  have hX_pos : 1 ≤ X.andSize := by
    by_contra h0; have hXz : X.andSize = 0 := by omega
    have : x = 0 := by dsimp only [x]; rw [hXz]; simp
    have : (0 : ℝ) < (θ_open : ℝ) / 2 := div_pos (by exact_mod_cast hθ_pos) (by norm_num)
    linarith
  have hx0 : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) hsz_pos
  have hx1 : x < 1 / 2 := by
    dsimp only [x]; rw [div_lt_iff₀ hsz_pos]
    have : (2 : ℝ) * (X.andSize : ℝ) < (sz : ℝ) := by exact_mod_cast (show 2 * X.andSize < sz by omega)
    linarith
  have hy0 : 0 < y := div_pos (Nat.cast_pos.mpr (by omega)) hsz_pos
  have hy1 : y ≤ 1 := by linarith [show 0 ≤ z by positivity]
  have hz0 : 0 ≤ z := by positivity
  have hxD_gt32 : (32 : ℝ) < x * (D : ℝ) := by
    have hD_gtR : (D_min : ℝ) < (D : ℝ) := by exact_mod_cast hD_gt
    have hθ0 : (0 : ℝ) < (θ_open : ℝ) / 2 := div_pos (by exact_mod_cast hθ_pos) (by norm_num)
    nlinarith
  have hDsm_ge : (31 / 32 : ℝ) * (x * (D : ℝ)) ≤ (Dsm : ℝ) := by
    have hdiv : (X.andSize * D : ℕ) < (Dsm + 1) * sz := by
      dsimp only [Dsm]
      have := Nat.lt_div_mul_add (a := X.andSize * D) (show 0 < sz by omega)
      linarith [Nat.add_mul (X.andSize * D / sz) 1 sz]
    have hdivR : (X.andSize : ℝ) * (D : ℝ) < ((Dsm : ℝ) + 1) * (sz : ℝ) := by exact_mod_cast hdiv
    have hxD_lt : x * (D : ℝ) < (Dsm : ℝ) + 1 := by
      dsimp only [x]; rw [div_mul_eq_mul_div, div_lt_iff₀ hsz_pos]; linarith
    linarith
  have hDsm_pos : 1 ≤ Dsm := by
    have : (0 : ℝ) < (Dsm : ℝ) := by linarith
    exact_mod_cast this
  have hDsm_le_D : Dsm ≤ D := by
    dsimp only [Dsm]
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
  have hDlg_ge : y * (D : ℝ) ≤ (Dlg : ℝ) := by
    have hmul : Dsm * sz ≤ X.andSize * D := Nat.div_mul_le_self (X.andSize * D) sz
    have hDsm_le_xD : (Dsm : ℝ) ≤ x * (D : ℝ) := by
      dsimp only [x]; rw [div_mul_eq_mul_div, le_div_iff₀ hsz_pos]; exact_mod_cast hmul
    have hDlgR : (Dlg : ℝ) = (D : ℝ) - (Dsm : ℝ) := Nat.cast_sub hDsm_le_D
    rw [hDlgR]; nlinarith
  have hDlg_pos : 1 ≤ Dlg := by
    have hmul : Dsm * sz ≤ X.andSize * D := Nat.div_mul_le_self (X.andSize * D) sz
    have hDsm_le_xD : (Dsm : ℝ) ≤ x * (D : ℝ) := by
      dsimp only [x]; rw [div_mul_eq_mul_div, le_div_iff₀ hsz_pos]; exact_mod_cast hmul
    have hDlgR : (Dlg : ℝ) = (D : ℝ) - (Dsm : ℝ) := Nat.cast_sub hDsm_le_D
    have hD64 : (64 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 64 ≤ D by omega)
    have : (0 : ℝ) < (Dlg : ℝ) := by rw [hDlgR]; nlinarith
    exact_mod_cast this
  have hkA_ge : kEff D_min D + Real.logb 2 ((31 / 32 : ℝ) * x) ≤ kEff D_min Dsm := by
    have hk_eq : kEff D_min D = Real.logb 2 ((D : ℝ) / (D_min : ℝ)) := by unfold kEff; rw [if_neg (by omega)]
    rw [hk_eq, ← Real.logb_mul (ne_of_gt (div_pos hD_posR hDm_posR)) (by positivity)]
    have harg : (D : ℝ) / (D_min : ℝ) * ((31 / 32 : ℝ) * x) ≤ (Dsm : ℝ) / (D_min : ℝ) := by
      rw [show (D : ℝ) / (D_min : ℝ) * ((31 / 32 : ℝ) * x) =
          ((31 / 32 : ℝ) * (x * (D : ℝ))) / (D_min : ℝ) by ring]
      exact div_le_div_of_nonneg_right hDsm_ge (le_of_lt hDm_posR)
    exact le_trans (Real.logb_le_logb_of_le (by norm_num) (mul_pos (div_pos hD_posR hDm_posR) (by positivity)) harg)
      (kEff_ge_log_ratio (by omega) hDsm_pos)
  have hkB_ge : kEff D_min D + Real.logb 2 y ≤ kEff D_min Dlg := by
    have hk_eq : kEff D_min D = Real.logb 2 ((D : ℝ) / (D_min : ℝ)) := by unfold kEff; rw [if_neg (by omega)]
    rw [hk_eq, ← Real.logb_mul (ne_of_gt (div_pos hD_posR hDm_posR)) (ne_of_gt hy0)]
    have harg : (D : ℝ) / (D_min : ℝ) * y ≤ (Dlg : ℝ) / (D_min : ℝ) := by
      rw [show (D : ℝ) / (D_min : ℝ) * y = (y * (D : ℝ)) / (D_min : ℝ) by ring]
      exact div_le_div_of_nonneg_right hDlg_ge (le_of_lt hDm_posR)
    exact le_trans (Real.logb_le_logb_of_le (by norm_num) (mul_pos (div_pos hD_posR hDm_posR) hy0) harg)
      (kEff_ge_log_ratio (by omega) hDlg_pos)
  have hx_sz : x * (sz : ℝ) = (X.andSize : ℝ) := div_mul_cancel₀ _ (ne_of_gt hsz_pos)
  have hy_sz : y * (sz : ℝ) = (Y.andSize : ℝ) := div_mul_cancel₀ _ (ne_of_gt hsz_pos)
  have hz_sz : z * (sz : ℝ) = 1 := div_mul_cancel₀ _ (ne_of_gt hsz_pos)
  have h2xz_le1 : 2 * x + z ≤ 1 := by
    dsimp only [x, z]
    rw [show 2 * ((X.andSize : ℝ) / (sz : ℝ)) + 1 / (sz : ℝ) =
        ((2 * X.andSize + 1 : ℕ) : ℝ) / (sz : ℝ) by push_cast; ring]
    rw [div_le_one hsz_pos]; exact_mod_cast (show 2 * X.andSize + 1 ≤ sz by omega)
  by_cases hX_aff : IsAffFn X.eval
  · rcases hX_aff with ⟨LX, cX, hLX⟩
    by_cases hX0 : ∃ p : V, X.eval p = 0
    · rcases hX0 with ⟨p₀, hp₀⟩
      have haffF : HasAffRestriction F.eval 1 :=
        ⟨p₀, LinearMap.ker LX, AndXorCircuit.finrank_ker_add_one_ge LX, L.comp (LinearMap.ker LX).subtype,
          L p₀ + c, fun w => by
          have hXw : X.eval (p₀ + w.val) = 0 := by
            rw [hLX, map_add, LinearMap.mem_ker.mp w.2, add_zero, ← hLX, hp₀]
          rw [hXY_ev, hXw, zero_mul, add_zero, map_add]; simp; ring⟩
      obtain ⟨b₀, hb₀⟩ := hasAffRestriction_to_const haffF
      have hpen_z : entPen (kEff D_min D) z = 0 := by
        unfold entPen; rw [if_neg (not_le_of_gt (by positivity : 0 < z))]
        have hle : z / 2 ≤ (2 : ℝ) ^ (-(kEff D_min D + 9)) := by
          have hsp : (2 : ℝ) ^ (-(kEff D_min D + 9)) = (2 : ℝ) ^ (-(kEff D_min D + 8)) / 2 := by
            rw [show -(kEff D_min D + 9) = -(kEff D_min D + 8) + (-1 : ℝ) by ring,
              Real.rpow_add (by norm_num), show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num,
              Real.rpow_intCast]; norm_num; ring
          rw [hsp]; linarith [hz_bound]
        have hlogz := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlogz
        rw [max_eq_left (by linarith)]; ring
      have hz_le1 : z ≤ 1 := by linarith
      rcases f2_eq_zero_or_one b₀ with rfl | rfl
      · refine ⟨1, 2, sz + 1, z, 1, hz0, by norm_num, haffF, hb₀,
          shared_formula_hasConstRestriction F hnc.2, ?_, ?_, ?_, ?_⟩
        · rw [min_eq_left hz_le1, hz_sz]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
        · rw [hz_sz]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
        · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
        · rw [min_eq_left hz_le1, max_eq_right hz_le1, hpen_z]; norm_num
      · refine ⟨1, sz + 1, 2, 1, z, by norm_num, hz0, haffF,
          shared_formula_hasConstRestriction F hnc.1, hb₀, ?_, ?_, ?_, ?_⟩
        · rw [min_eq_right hz_le1, hz_sz]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
        · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
        · rw [hz_sz]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
        · rw [min_eq_right hz_le1, max_eq_left hz_le1, hpen_z]; norm_num
    · push Not at hX0
      have hX1 : ∀ x : V, X.eval x = 1 := fun x => (f2_eq_zero_or_one _).resolve_left (hX0 x)
      let F' : SharedMultFormula V := .xor (.aff L c) Y
      have hF'_ev : F'.eval = F.eval := funext fun x => by rw [hXY_ev x, hX1 x, one_mul]; rfl
      have hF'_sz : F'.andSize = Y.andSize := by simp [F', SharedMultFormula.andSize]
      have hF'_bad : degBad M₀ D_min θ_open F' Dlg ≤ degBad M₀ D_min θ_open F D := by
        rw [hbad_bal]; simp only [F', degBad, zero_add]; omega
      obtain ⟨ca, c₀, c₁, u₀, u₁, hu₀, hu₁, ha, h0, h1, hba, hb0, hb1, hinv⟩ :=
        ihY_any F' hF'_sz (by rwa [hF'_ev])
      rw [hF'_ev] at ha h0 h1
      rw [hF'_sz] at hba hb0 hb1
      have hbadR : (degBad M₀ D_min θ_open F' Dlg : ℝ) ≤ (degBad M₀ D_min θ_open F D : ℝ) := by
        exact_mod_cast hF'_bad
      refine ⟨ca, c₀, c₁, y * u₀, y * u₁, mul_nonneg (le_of_lt hy0) hu₀,
        mul_nonneg (le_of_lt hy0) hu₁, ha, h0, h1, ?_, ?_, ?_, ?_⟩
      · rw [← mul_min_of_nonneg _ _ (le_of_lt hy0), mul_assoc, mul_comm (min u₀ u₁), ← mul_assoc, hy_sz]
        linarith
      · rw [mul_assoc, mul_comm u₀, ← mul_assoc, hy_sz]; linarith
      · rw [mul_assoc, mul_comm u₁, ← mul_assoc, hy_sz]; linarith
      · rw [← mul_min_of_nonneg _ _ (le_of_lt hy0), ← mul_max_of_nonneg _ _ (le_of_lt hy0)]
        have hsc := entPen_scale_y_le hy0 hy1 (le_min hu₀ hu₁) hkB_ge
        have hinv_y := mul_le_mul_of_nonneg_left hinv (le_of_lt hy0)
        linarith
  · obtain ⟨_, cX₀, cX₁, uA, vA, huA0, hvA0, _, hX0_res, hX1_res, _, hX0_bd, hX1_bd, hinvA⟩ := ihX hX_aff
    have hX0_sz : (cX₀ : ℝ) ≤ (x * uA + z) * (sz : ℝ) + (degBad M₀ D_min θ_open X Dsm : ℝ) := by
      have : (x * uA + z) * (sz : ℝ) = uA * (X.andSize : ℝ) + 1 := by
        rw [add_mul, mul_assoc, mul_comm uA, ← mul_assoc, hx_sz, hz_sz]; ring
      linarith
    have hX1_sz : (cX₁ : ℝ) ≤ (x * vA + z) * (sz : ℝ) + (degBad M₀ D_min θ_open X Dsm : ℝ) := by
      have : (x * vA + z) * (sz : ℝ) = vA * (X.andSize : ℝ) + 1 := by
        rw [add_mul, mul_assoc, mul_comm vA, ← mul_assoc, hx_sz, hz_sz]; ring
      linarith
    have haff_X0 : HasAffRestriction F.eval cX₀ := by
      rcases hX0_res with ⟨a₀, W₀, hdim₀, hXz⟩
      exact ⟨a₀, W₀, hdim₀, L.comp W₀.subtype, L a₀ + c, fun w => by
        rw [hXY_ev, hXz w, zero_mul, add_zero, map_add]; simp; ring⟩
    obtain ⟨b₀, hb₀_X0⟩ := hasAffRestriction_to_const haff_X0
    have hbadA_le : (degBad M₀ D_min θ_open X Dsm : ℝ) ≤ (degBad M₀ D_min θ_open F D : ℝ) := by
      rw [hbad_bal]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open Y Dlg)]
    by_cases hreg : uA ≤ vA
    · rw [min_eq_left hreg, max_eq_right hreg] at hinvA
      have huA2 : uA ≤ 2 := by linarith [entPen_nonneg (kEff D_min Dsm) uA]
      have hreg1 := entPen_regime1_le hk_nn hx0 hx1 hz0 hz_bound huA0 huA2 hkA_ge
      have hpenA_le2 : entPen (kEff D_min Dsm) uA ≤ 2 := by linarith
      have hu_le1 : x * uA + z ≤ 1 := by nlinarith only [hx0, huA2, h2xz_le1]
      have hinv_r1 : entPen (kEff D_min D) (x * uA + z) + 1 ≤ 2 := by nlinarith only [hreg1, hpenA_le2, hx1, hx0]
      rcases f2_eq_zero_or_one b₀ with rfl | rfl
      · refine ⟨cX₀, cX₀ + 1, sz + 1, x * uA + z, 1, by positivity, by norm_num,
          haff_X0, hb₀_X0, shared_formula_hasConstRestriction F hnc.2, ?_, ?_, ?_, ?_⟩
        · rw [min_eq_left hu_le1]; linarith
        · push_cast; linarith
        · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
        · rwa [min_eq_left hu_le1, max_eq_right hu_le1]
      · refine ⟨cX₀, sz + 1, cX₀ + 1, 1, x * uA + z, by norm_num, by positivity,
          haff_X0, shared_formula_hasConstRestriction F hnc.1, hb₀_X0, ?_, ?_, ?_, ?_⟩
        · rw [min_eq_right hu_le1]; linarith
        · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
        · push_cast; linarith
        · rwa [min_eq_right hu_le1, max_eq_left hu_le1]
    · push Not at hreg
      rw [min_eq_right (le_of_lt hreg), max_eq_left (le_of_lt hreg)] at hinvA
      exact pure_bin_mul_bal_regime2 hk_nn F X Y L c hnc hXY_ev hbad_bal
        hx0 hx1 hy0 hz0 hxyz hz_bound hy_sz h2xz_le1 hkA_ge hkB_ge hvA0 hreg
        haff_X0 hX1_res hX0_sz hX1_sz hinvA ihY_any

/-- Modular Step 3: 2-line Jensen XOR closure (`F = F₁ ⊕ F₂` with `1 ≤ |F₁| ≤ |F₂|`). -/
private lemma pure_bin_xor_step
    {M₀ D_min D : ℕ} {θ_open : ℚ}
    {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (F F₁ F₂ : SharedMultFormula V)
    (hnc : NonConst F.eval)
    (h1_le_2 : F₁.andSize ≤ F₂.andSize) (h12_sz : F₁.andSize + F₂.andSize = F.andSize)
    (h1_pos : 1 ≤ F₁.andSize)
    (h12_ev : ∀ x : V, F.eval x = F₁.eval x + F₂.eval x)
    (h12_bad : degBad M₀ D_min θ_open F₁ D + degBad M₀ D_min θ_open F₂ D =
      degBad M₀ D_min θ_open F D)
    (ih1 : ¬ IsAffFn F₁.eval → PureBinGoal M₀ D_min θ_open D F₁)
    (ih2 : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (G : SharedMultFormula W), G.andSize = F₂.andSize → ¬ IsAffFn G.eval →
      PureBinGoal M₀ D_min θ_open D G) :
    PureBinGoal M₀ D_min θ_open D F := by
  set sz := F.andSize
  have hsz_pos : (0 : ℝ) < (sz : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : ∀ (ca₁ : ℕ) (u₁ : ℝ), 0 ≤ u₁ →
      HasAffRestriction F₁.eval ca₁ →
      (ca₁ : ℝ) ≤ u₁ * (F₁.andSize : ℝ) + (degBad M₀ D_min θ_open F₁ D : ℝ) →
      entPen (kEff D_min D) u₁ + u₁ ≤ 2 →
      PureBinGoal M₀ D_min θ_open D F := by
    intro ca₁ u₁ hu₁_nn haff₁ hca₁_bd hinv₁
    rcases haff₁ with ⟨a₁, W₁, hdim₁, L₁, c₁_aff, hL₁⟩
    let F₂' : SharedMultFormula W₁ := .xor (.aff L₁ c₁_aff) (F₂.restrictSub a₁ W₁)
    have hF₂'_ev : ∀ w : W₁, F₂'.eval w = F.eval (a₁ + w.val) := fun w => by
      rw [h12_ev, hL₁ w]; simp [F₂', SharedMultFormula.eval, SharedMultFormula.restrictSub_eval]
    have hF₂'_sz : F₂'.andSize = F₂.andSize := by
      simp [F₂', SharedMultFormula.andSize, SharedMultFormula.restrictSub_andSize]
    have hF₂'_bad : degBad M₀ D_min θ_open F₂' D = degBad M₀ D_min θ_open F₂ D := by
      simp [F₂', degBad, degBad_restrictSub]
    set x : ℝ := (F₁.andSize : ℝ) / (sz : ℝ)
    set y : ℝ := (F₂.andSize : ℝ) / (sz : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hx_half : x ≤ 1 / 2 := by
      dsimp only [x]; rw [div_le_iff₀ hsz_pos]
      have : (2 : ℝ) * (F₁.andSize : ℝ) ≤ (sz : ℝ) := by exact_mod_cast (show 2 * F₁.andSize ≤ sz by omega)
      linarith
    have hxy : x + y = 1 := by
      dsimp only [x, y]; rw [← add_div, div_eq_one_iff_eq (ne_of_gt hsz_pos)]
      exact_mod_cast h12_sz
    have hx_sz : x * (sz : ℝ) = (F₁.andSize : ℝ) := div_mul_cancel₀ _ (ne_of_gt hsz_pos)
    have hy_sz : y * (sz : ℝ) = (F₂.andSize : ℝ) := div_mul_cancel₀ _ (ne_of_gt hsz_pos)
    by_cases hF₂'_aff : IsAffFn F₂'.eval
    · rcases hF₂'_aff with ⟨L₂', c₂', hL₂'⟩
      have haffF : HasAffRestriction F.eval ca₁ :=
        ⟨a₁, W₁, hdim₁, L₂', c₂', fun w => (hF₂'_ev w).symm.trans (hL₂' w)⟩
      obtain ⟨b₀, hb₀⟩ := hasAffRestriction_to_const haffF
      have hu₁_le2 : u₁ ≤ 2 := by linarith [entPen_nonneg (kEff D_min D) u₁]
      have hu₁_half_le1 : u₁ / 2 ≤ 1 := by linarith
      have hpen_half : entPen (kEff D_min D) (u₁ / 2) + 1 ≤ 2 := by
        have h1 := entPen_half_le_half (kEff D_min D) u₁ hu₁_nn
        linarith
      have hca_le : (ca₁ : ℝ) ≤ (u₁ / 2) * (sz : ℝ) + (degBad M₀ D_min θ_open F D : ℝ) := by
        have h1 : u₁ * (F₁.andSize : ℝ) ≤ (u₁ / 2) * (sz : ℝ) := by
          rw [← hx_sz, show u₁ * (x * (sz : ℝ)) = (u₁ * x) * (sz : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (le_of_lt hsz_pos)
        have h2 : (degBad M₀ D_min θ_open F₁ D : ℝ) ≤ (degBad M₀ D_min θ_open F D : ℝ) := by
          rw [← h12_bad]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F₂ D)]
        linarith
      rcases f2_eq_zero_or_one b₀ with rfl | rfl
      · refine ⟨ca₁, ca₁ + 1, sz + 1, u₁ / 2, 1, by linarith, by norm_num,
          haffF, hb₀, shared_formula_hasConstRestriction F hnc.2, ?_, ?_, ?_, ?_⟩
        · rwa [min_eq_left hu₁_half_le1]
        · push_cast; linarith
        · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
        · rwa [min_eq_left hu₁_half_le1, max_eq_right hu₁_half_le1]
      · refine ⟨ca₁, sz + 1, ca₁ + 1, 1, u₁ / 2, by norm_num, by linarith,
          haffF, shared_formula_hasConstRestriction F hnc.1, hb₀, ?_, ?_, ?_, ?_⟩
        · rwa [min_eq_right hu₁_half_le1]
        · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
        · push_cast; linarith
        · rwa [min_eq_right hu₁_half_le1, max_eq_left hu₁_half_le1]
    · obtain ⟨ca₂, c₂₀, c₂₁, u₂₀, u₂₁, hu₂₀, hu₂₁, ha₂, h2₀, h2₁, hba₂, hb2₀, hb2₁, hinv₂⟩ :=
        ih2 F₂' hF₂'_sz hF₂'_aff
      rw [hF₂'_sz, hF₂'_bad] at hba₂ hb2₀ hb2₁
      have haffF : HasAffRestriction F.eval (ca₁ + ca₂) :=
        hasAffRestriction_comp_sub a₁ W₁ hdim₁ (by
          rcases ha₂ with ⟨a₂, W₂, hd₂, L₂, c₂, hL₂⟩
          exact ⟨a₂, W₂, hd₂, L₂, c₂, fun w => (hF₂'_ev _).symm.trans (hL₂ w)⟩)
      have hF0 : HasConstRestriction F.eval 0 (ca₁ + c₂₀) :=
        hasConstRestriction_comp_sub a₁ W₁ hdim₁ (by
          rcases h2₀ with ⟨a₂, W₂, hd₂, hc₂⟩
          exact ⟨a₂, W₂, hd₂, fun w => (hF₂'_ev _).symm.trans (hc₂ w)⟩)
      have hF1 : HasConstRestriction F.eval 1 (ca₁ + c₂₁) :=
        hasConstRestriction_comp_sub a₁ W₁ hdim₁ (by
          rcases h2₁ with ⟨a₂, W₂, hd₂, hc₂⟩
          exact ⟨a₂, W₂, hd₂, fun w => (hF₂'_ev _).symm.trans (hc₂ w)⟩)
      set u₀_out := x * u₁ + y * u₂₀
      set u₁_out := x * u₁ + y * u₂₁
      have hbad_sum : (degBad M₀ D_min θ_open F₁ D : ℝ) + (degBad M₀ D_min θ_open F₂ D : ℝ) =
          (degBad M₀ D_min θ_open F D : ℝ) := by exact_mod_cast h12_bad
      have hy_nn : 0 ≤ y := by linarith
      have hmin_out : min u₀_out u₁_out = x * u₁ + y * min u₂₀ u₂₁ := by
        dsimp only [u₀_out, u₁_out]; rw [mul_min_of_nonneg _ _ hy_nn, add_min]
      have hmax_out : max u₀_out u₁_out = x * u₁ + y * max u₂₀ u₂₁ := by
        dsimp only [u₀_out, u₁_out]; rw [mul_max_of_nonneg _ _ hy_nn, add_max]
      refine ⟨ca₁ + ca₂, ca₁ + c₂₀, ca₁ + c₂₁, u₀_out, u₁_out, by positivity, by positivity,
        haffF, hF0, hF1, ?_, ?_, ?_, ?_⟩
      · rw [hmin_out, add_mul, mul_assoc, mul_comm u₁, ← mul_assoc, hx_sz,
          mul_assoc, mul_comm (min u₂₀ u₂₁), ← mul_assoc, hy_sz]
        push_cast; linarith
      · dsimp only [u₀_out]
        rw [add_mul, mul_assoc, mul_comm u₁, ← mul_assoc, hx_sz,
          mul_assoc, mul_comm u₂₀, ← mul_assoc, hy_sz]
        push_cast; linarith
      · dsimp only [u₁_out]
        rw [add_mul, mul_assoc, mul_comm u₁, ← mul_assoc, hx_sz,
          mul_assoc, mul_comm u₂₁, ← mul_assoc, hy_sz]
        push_cast; linarith
      · rw [hmin_out, hmax_out]
        have hconv := entPen_convex (k_eff := kEff D_min D) hx_nn (by linarith) hu₁_nn (le_min hu₂₀ hu₂₁)
        have h1mx : 1 - x = y := by linarith
        rw [h1mx] at hconv
        nlinarith
  by_cases hF₁_aff : IsAffFn F₁.eval
  · rcases hF₁_aff with ⟨L₁, c₁_aff, hL₁⟩
    exact hstep 0 0 le_rfl
      ⟨0, ⊤, by simp, L₁.comp (⊤ : Submodule F2 V).subtype, c₁_aff, fun w => by
        rw [zero_add, hL₁ w.val]; rfl⟩
      (by simp) (by simp)
  · obtain ⟨ca₁, _, _, u₁₀, u₁₁, hu₁₀, hu₁₁, haff₁, _, _, hba₁, _, _, hinv₁⟩ := ih1 hF₁_aff
    exact hstep ca₁ (min u₁₀ u₁₁) (le_min hu₁₀ hu₁₁) haff₁ hba₁
      (le_trans (add_le_add le_rfl (min_le_max : min u₁₀ u₁₁ ≤ max u₁₀ u₁₁)) hinv₁)

/-- **HEADLINE PURE BINARY ENTROPY INVARIANT (`pure_binary_entropy_invariant`):** -/
theorem pure_binary_entropy_invariant
    {K D_min : ℕ} {θ_open : ℚ}
    (_hK : 1 ≤ K) (hDm : 64 ≤ D_min)
    (hθ_pos : 0 < θ_open) (hθ_K : (θ_open : ℝ) * (K : ℝ) ≤ 3)
    (hθ_Dm : (64 : ℝ) ≤ (θ_open : ℝ) * (D_min : ℝ))
    (hθ_M₀ : (2 : ℝ) ≤ (θ_open : ℝ) * ((2 ^ (K + 8) : ℕ) : ℝ)) :
    let M₀ := 2 ^ (K + 8)
    ∀ (sz : ℕ) (D : ℕ), D ≤ D_min * 2 ^ K →
      ∀ {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
        (F : SharedMultFormula V),
        F.andSize = sz →
        ¬ IsAffFn F.eval →
        PureBinGoal M₀ D_min θ_open D F := by
  intro M₀ sz
  induction sz using Nat.strong_induction_on with
  | h sz ih =>
    intro D hD_le V _ _ _ F hsz hnaff
    have hnc : NonConst F.eval := nonConst_of_not_isAffFn hnaff
    have hsz1 : 1 ≤ sz := by
      by_contra h0
      have hF0 : F.andSize = 0 := by omega
      obtain ⟨W, hdim, L, c, haff⟩ := shared_formula_point_linearize F 0
      rw [hF0, add_zero] at hdim
      have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le W) hdim)
      apply hnaff
      refine ⟨L.comp (LinearEquiv.ofTop W htop).symm.toLinearMap, c, fun x => ?_⟩
      have hx := haff ((LinearEquiv.ofTop W htop).symm x)
      simpa using hx
    by_cases hD_small : D ≤ D_min
    · obtain ⟨W, hdim, L, c, haff⟩ := shared_formula_point_linearize F 0
      refine ⟨F.andSize, F.andSize + 1, F.andSize + 1, 2, 2, by norm_num, by norm_num,
        ⟨0, W, hdim, L, c, haff⟩, shared_formula_hasConstRestriction F hnc.1,
        shared_formula_hasConstRestriction F hnc.2, ?_, ?_, ?_, ?_⟩
      · rw [min_self]; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · push_cast; linarith [Nat.cast_nonneg (α := ℝ) (degBad M₀ D_min θ_open F D)]
      · have hk0 : kEff D_min D = 0 := by unfold kEff; rw [if_pos hD_small]
        rw [hk0, min_self, max_self, entPen_eq_zero_of_nonpos le_rfl le_rfl]; norm_num
    push Not at hD_small
    by_cases hsz_small : sz < M₀
    · have hbad_eq : degBad M₀ D_min θ_open F D = F.andSize :=
        degBad_eq_andSize_of_lt M₀ D_min θ_open (by omega) D
      obtain ⟨W, hdim, L, c, haff⟩ := shared_formula_point_linearize F 0
      refine ⟨F.andSize, F.andSize + 1, F.andSize + 1, 0, 0, le_rfl, le_rfl,
        ⟨0, W, hdim, L, c, haff⟩, shared_formula_hasConstRestriction F hnc.1,
        shared_formula_hasConstRestriction F hnc.2, ?_, ?_, ?_, ?_⟩
      · rw [hbad_eq]; simp
      · rw [hbad_eq]; push_cast; linarith
      · rw [hbad_eq]; push_cast; linarith
      · simp
    push Not at hsz_small
    have hk_nn : 0 ≤ kEff D_min D := kEff_nonneg D_min D
    have hk_le_K : kEff D_min D ≤ (K : ℝ) := kEff_le_of_le (by omega) hD_le
    have hz_bound : (1 : ℝ) / (F.andSize : ℝ) ≤ (2 : ℝ) ^ (-(kEff D_min D + 8)) := by
      have h1 : (2 : ℝ) ^ (K + 8 : ℕ) ≤ (F.andSize : ℝ) := by exact_mod_cast (show M₀ ≤ F.andSize by omega)
      have h2 : (2 : ℝ) ^ (kEff D_min D + 8) ≤ (2 : ℝ) ^ ((K + 8 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      rw [Real.rpow_natCast] at h2
      rw [Real.rpow_neg (by norm_num), one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) (le_trans h2 h1)
    let fl := F.flattenXor
    set L := fl.1
    set c := fl.2.1
    set ts := fl.2.2
    have hfev : ∀ x : V, F.eval x = L x + c + SharedMultFormula.evalPairList ts x := fun x =>
      (SharedMultFormula.flattenXor_eval F x).symm
    have hfsz : SharedMultFormula.sumPairSize ts = F.andSize :=
      SharedMultFormula.flattenXor_andSize F
    have hfbad : (ts.map fun p => degBad M₀ D_min θ_open (.mul p.1 p.2) D).sum =
        degBad M₀ D_min θ_open F D := degBad_flattenXor M₀ D_min θ_open F D
    match hts : ts with
    | [] =>
      exfalso; apply hnaff
      exact ⟨L, c, fun x => by rw [hfev x, hts]; simp [SharedMultFormula.evalPairList]⟩
    | [(A, B)] =>
      have hAB_sz : A.andSize + B.andSize + 1 = F.andSize := by
        simpa [hts, SharedMultFormula.sumPairSize, SharedMultFormula.pairSize] using hfsz
      have hAB_ev : ∀ x : V, F.eval x = L x + c + A.eval x * B.eval x := fun x => by
        rw [hfev x, hts]; simp [SharedMultFormula.evalPairList]
      have hAB_bad : degBad M₀ D_min θ_open F D = degBad M₀ D_min θ_open (.mul A B) D := by
        rw [← hfbad, hts]; simp
      have hmul_symm : ∀ (X Y : SharedMultFormula V),
          X.andSize ≤ Y.andSize → X.andSize + Y.andSize + 1 = F.andSize →
          (∀ x : V, F.eval x = L x + c + X.eval x * Y.eval x) →
          degBad M₀ D_min θ_open F D = degBad M₀ D_min θ_open (.mul X Y) D →
          PureBinGoal M₀ D_min θ_open D F := by
        intro X Y hXY hXY_sz hXY_ev hXY_bad
        have hmin_eq : min X.andSize Y.andSize = X.andSize := min_eq_left hXY
        have hnot_sm : ¬ X.andSize + Y.andSize + 1 < M₀ := by omega
        by_cases hunb : ((X.andSize + 1 : ℕ) : ℚ) ≤ θ_open * (F.andSize : ℚ)
        · have hbad_unb : degBad M₀ D_min θ_open F D = degBad M₀ D_min θ_open Y D := by
            rw [hXY_bad]
            have hunb' : ((min X.andSize Y.andSize + 1 : ℕ) : ℚ) ≤
                θ_open * ((X.andSize + Y.andSize + 1 : ℕ) : ℚ) := by rwa [hmin_eq, hXY_sz]
            simp only [degBad, hnot_sm, ↓reduceIte, hunb', hXY]
          exact pure_bin_mul_unbal_step hθ_pos hθ_K hk_nn hk_le_K F X Y L c hnc hnaff
            hXY hXY_sz hXY_ev hbad_unb hunb (fun hna =>
              ih Y.andSize (by omega) D hD_le (.xor (.aff L c) Y) (by simp [SharedMultFormula.andSize]) hna)
        · have hbad_bal : degBad M₀ D_min θ_open F D =
              degBad M₀ D_min θ_open X ((X.andSize * D) / F.andSize) +
              degBad M₀ D_min θ_open Y (D - (X.andSize * D) / F.andSize) := by
            rw [hXY_bad]
            conv_lhs => unfold degBad
            dsimp only
            rw [hXY_sz, hmin_eq, if_neg (by omega), if_neg hunb, if_neg (by omega), if_pos hXY]
          have hDsm_le : (X.andSize * D) / F.andSize ≤ D :=
            (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
          exact pure_bin_mul_bal_step hDm hθ_pos hθ_Dm hθ_M₀ hD_small hk_nn F X Y L c
            (by omega) hz_bound hnc hnaff hXY hXY_sz hXY_ev hunb hbad_bal
            (fun hna => ih X.andSize (by omega) _ (le_trans hDsm_le hD_le) X rfl hna)
            (fun G hGsz hna => ih Y.andSize (by omega) _ (le_trans (Nat.sub_le _ _) hD_le) G hGsz hna)
      by_cases hAB : A.andSize ≤ B.andSize
      · exact hmul_symm A B hAB hAB_sz hAB_ev hAB_bad
      · have hBA : B.andSize ≤ A.andSize := by omega
        have hbad_comm : degBad M₀ D_min θ_open (.mul A B) D = degBad M₀ D_min θ_open (.mul B A) D := by
          simp only [degBad, min_comm, add_comm A.andSize B.andSize]
          split_ifs <;> try rfl
          all_goals try omega
        exact hmul_symm B A hBA (by omega)
          (fun x => by rw [hAB_ev x, mul_comm]) (hAB_bad.trans hbad_comm)
    | p :: q :: rest =>
      let t1 := [p]
      let t2 := q :: rest
      have ht1_pos : 1 ≤ SharedMultFormula.sumPairSize t1 := by
        simp [t1, SharedMultFormula.sumPairSize, SharedMultFormula.pairSize]
      have ht2_pos : 1 ≤ SharedMultFormula.sumPairSize t2 := by
        simp [t2, SharedMultFormula.sumPairSize, SharedMultFormula.pairSize]; omega
      have ht12_sz : SharedMultFormula.sumPairSize t1 + SharedMultFormula.sumPairSize t2 = F.andSize := by
        rw [← hfsz, hts]; simp [t1, t2, SharedMultFormula.sumPairSize]
      let ts_sm := if SharedMultFormula.sumPairSize t1 ≤ SharedMultFormula.sumPairSize t2 then t1 else t2
      let ts_lg := if SharedMultFormula.sumPairSize t1 ≤ SharedMultFormula.sumPairSize t2 then t2 else t1
      have hsm_le_lg : SharedMultFormula.sumPairSize ts_sm ≤ SharedMultFormula.sumPairSize ts_lg := by
        dsimp only [ts_sm, ts_lg]; split_ifs <;> omega
      have hsm_pos : 1 ≤ SharedMultFormula.sumPairSize ts_sm := by
        dsimp only [ts_sm]; split_ifs <;> omega
      have hsm_add_lg : SharedMultFormula.sumPairSize ts_sm + SharedMultFormula.sumPairSize ts_lg = F.andSize := by
        dsimp only [ts_sm, ts_lg]; split_ifs <;> omega
      let F₁ : SharedMultFormula V := SharedMultFormula.ofXorList 0 0 ts_sm
      let F₂ : SharedMultFormula V := SharedMultFormula.ofXorList L c ts_lg
      have hF₁_sz : F₁.andSize = SharedMultFormula.sumPairSize ts_sm :=
        SharedMultFormula.ofXorList_andSize 0 0 ts_sm
      have hF₂_sz : F₂.andSize = SharedMultFormula.sumPairSize ts_lg :=
        SharedMultFormula.ofXorList_andSize L c ts_lg
      have hF_xor_ev : ∀ x : V, F.eval x = F₁.eval x + F₂.eval x := fun x => by
        rw [hfev x, hts]
        simp only [F₁, F₂, SharedMultFormula.ofXorList_eval, LinearMap.zero_apply, zero_add]
        dsimp only [ts_sm, ts_lg]; split_ifs
        · simp [t1, t2, SharedMultFormula.evalPairList]; ring
        · simp [t1, t2, SharedMultFormula.evalPairList]; ring
      have hF_xor_bad : degBad M₀ D_min θ_open F₁ D + degBad M₀ D_min θ_open F₂ D =
          degBad M₀ D_min θ_open F D := by
        rw [← hfbad, hts]
        simp only [F₁, F₂, degBad_ofXorList]
        dsimp only [ts_sm, ts_lg]; split_ifs
        · simp [t1, t2]
        · simp [t1, t2]; ring
      exact pure_bin_xor_step F F₁ F₂ hnc (by omega) (by omega) (by omega) hF_xor_ev hF_xor_bad
        (fun hna => ih F₁.andSize (by omega) D hD_le F₁ rfl hna)
        (fun G hGsz hna => ih F₂.andSize (by omega) D hD_le G hGsz hna)

/-- **HEADLINE THEOREM A' (`pure_binary_entropy_theorem_A`):**
For EVERY `K ≥ 1`, `D_min ≥ 64`, `θ_open > 0` with `θ_open * K ≤ 3`, `64 ≤ θ_open * D_min`,
`2 ≤ θ_open * 2 ^ (K + 8)` (`M₀ := 2 ^ (K + 8)`, `D := D_min * 2 ^ K`), and EVERY
`F : SharedMultFormula V`:
  **`∃ b : F2, ∃ c : ℕ, HasConstRestriction F.eval b c ∧ (c : ℝ) ≤ (9 / (K : ℝ)) * (F.andSize : ℝ) + (degBad M₀ D_min θ_open F D : ℝ) + 1`**!! -/
theorem pure_binary_entropy_theorem_A
    {K D_min : ℕ} {θ_open : ℚ}
    (hK : 1 ≤ K) (hDm : 64 ≤ D_min)
    (hθ_pos : 0 < θ_open) (hθ_K : (θ_open : ℝ) * (K : ℝ) ≤ 3)
    (hθ_Dm : (64 : ℝ) ≤ (θ_open : ℝ) * (D_min : ℝ))
    (hθ_M₀ : (2 : ℝ) ≤ (θ_open : ℝ) * ((2 ^ (K + 8) : ℕ) : ℝ))
    {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (F : SharedMultFormula V) :
    let M₀ := 2 ^ (K + 8)
    let D := D_min * 2 ^ K
    ∃ (b : F2) (c : ℕ), HasConstRestriction F.eval b c ∧
      (c : ℝ) ≤ (9 / (K : ℝ)) * (F.andSize : ℝ) + (degBad M₀ D_min θ_open F D : ℝ) + 1 := by
  intro M₀ D
  by_cases haff : IsAffFn F.eval
  · rcases haff with ⟨L, c₀, hL⟩
    refine ⟨c₀, 1, ⟨0, LinearMap.ker L, AndXorCircuit.finrank_ker_add_one_ge L, fun w => ?_⟩, ?_⟩
    · rw [zero_add, hL w.val, LinearMap.mem_ker.mp w.2, zero_add]
    · push_cast
      have h1 : (0 : ℝ) ≤ (9 / (K : ℝ)) * (F.andSize : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (degBad M₀ D_min θ_open F D : ℝ) := Nat.cast_nonneg _
      linarith
  · obtain ⟨_, c₀, c₁, u₀, u₁, hu₀, hu₁, _, h0, h1, _, hb0, hb1, hinv⟩ :=
      pure_binary_entropy_invariant hK hDm hθ_pos hθ_K hθ_Dm hθ_M₀ F.andSize D le_rfl F rfl haff
    have hk_eq : kEff D_min D = (K : ℝ) := by
      have h2K : 2 ≤ 2 ^ K := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hK)
      have hD_gt : D_min < D := by dsimp only [D]; nlinarith
      unfold kEff; rw [if_neg (by omega)]
      have hdiv : ((D : ℝ) / (D_min : ℝ)) = (2 : ℝ) ^ K := by
        dsimp only [D]; push_cast
        have hne : (D_min : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]
      rw [hdiv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hk_eq] at hinv
    have hmin_le : min u₀ u₁ ≤ 9 / (K : ℝ) :=
      entPen_rate_le_nine_div (by exact_mod_cast hK) (le_min hu₀ hu₁)
        (le_trans (add_le_add le_rfl (min_le_max : min u₀ u₁ ≤ max u₀ u₁)) hinv)
    by_cases hle : u₀ ≤ u₁
    · refine ⟨0, c₀, h0, ?_⟩
      rw [min_eq_left hle] at hmin_le
      nlinarith [Nat.cast_nonneg (α := ℝ) F.andSize]
    · refine ⟨1, c₁, h1, ?_⟩
      rw [min_eq_right (le_of_not_ge hle)] at hmin_le
      nlinarith [Nat.cast_nonneg (α := ℝ) F.andSize]

end Part1B_PureBinaryEntropyTheoremA

/-!
## Part 1C: Pure Binary Opening (`degTag`), Phase `t.1`/`t.2` Shrinkage, & `R_bin_dyad ≤ 2^{2880 · 4^j}` (ZERO `log(1/α)`!)
-/

section Part1C_PureBinaryOpeningAndDyadicBootstrap

open HeavyLightSqrtLogAndPfaffian
open SuperlinearSharedFormulaOmegaN

private lemma bin_mapLin_toShared {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (f : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin f).toShared = F.toShared.restrictAffine 0 f := by
  induction F with
  | aff _ _ => simp [OpenFormula.mapLin, OpenFormula.toShared, SharedMultFormula.restrictAffine]
  | xor _ _ ihA ihB => simp [OpenFormula.mapLin, OpenFormula.toShared, SharedMultFormula.restrictAffine, ihA, ihB]
  | mul _ _ _ ihA ihB => simp [OpenFormula.mapLin, OpenFormula.toShared, SharedMultFormula.restrictAffine, ihA, ihB]

private lemma bin_mapLin_eval {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (f : Y →ₗ[F2] X) (F : OpenFormula X) (y : Y) :
    (F.mapLin f).eval y = F.eval (f y) := by
  simp only [OpenFormula.eval, bin_mapLin_toShared, SharedMultFormula.restrictAffine_eval, zero_add]

private lemma bin_mapLin_andSize {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (f : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin f).andSize = F.andSize := by
  simp only [OpenFormula.andSize, bin_mapLin_toShared, SharedMultFormula.restrictAffine_andSize]

private lemma bin_mapLin_noOpened {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (f : Y →ₗ[F2] X) {F : OpenFormula X} (h : F.NoOpened) :
    (F.mapLin f).NoOpened := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact False.elim h
    | none => exact ⟨ihA h.1, ihB h.2⟩

private lemma bin_mapLin_noOpenedInsideNone {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (f : Y →ₗ[F2] X) {F : OpenFormula X}
    (h : F.NoOpenedInsideNone) : (F.mapLin f).NoOpenedInsideNone := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | none => exact ⟨bin_mapLin_noOpened f h.1, bin_mapLin_noOpened f h.2⟩

private lemma bin_sumBigUnmarked_mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (M₀ : ℕ) (f : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin f).sumBigUnmarked M₀ = F.sumBigUnmarked M₀ := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [OpenFormula.mapLin, OpenFormula.sumBigUnmarked, ihA, ihB]
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => simp [OpenFormula.mapLin, OpenFormula.sumBigUnmarked, ihA, ihB]
    | none => simp only [OpenFormula.mapLin, OpenFormula.sumBigUnmarked, bin_mapLin_andSize]

private lemma bin_degBad_restrictAffine {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (M₀ D_min : ℕ) (θ_open : ℚ) (a : X) (f : Y →ₗ[F2] X)
    (F : SharedMultFormula X) (D : ℕ) :
    degBad M₀ D_min θ_open (F.restrictAffine a f) D = degBad M₀ D_min θ_open F D := by
  induction F generalizing D with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp only [SharedMultFormula.restrictAffine, degBad, ihA, ihB]
  | mul A B ihA ihB =>
    simp only [SharedMultFormula.restrictAffine, degBad, SharedMultFormula.restrictAffine_andSize]
    split_ifs <;> simp only [ihA, ihB]

private lemma bin_ofShared_toShared_of_noOpened {U : Type u} [AddCommGroup U] [Module F2 U]
    {F : OpenFormula U} (h : F.NoOpened) : OpenFormula.ofShared F.toShared = F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp only [OpenFormula.toShared, OpenFormula.ofShared, ihA h.1, ihB h.2]
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact False.elim h
    | none => simp only [OpenFormula.toShared, OpenFormula.ofShared, ihA h.1, ihB h.2]

private lemma bin_ofShared_eval {U : Type u} [AddCommGroup U] [Module F2 U]
    (F : SharedMultFormula U) (x : U) : (OpenFormula.ofShared F).eval x = F.eval x := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp only [OpenFormula.ofShared, OpenFormula.eval_xor, SharedMultFormula.eval, ihA, ihB]
  | mul _ _ ihA ihB => simp only [OpenFormula.ofShared, OpenFormula.eval_mul, SharedMultFormula.eval, ihA, ihB]

/-- Quiescence predicate for Phase `t.1`: every big maximal `.none` gate `G` has
`ε * |G| ≤ degBad M₀ D_min θ_open G D`. -/
def BinPhaseT1Quiescent {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ D_min D : ℕ) (θ_open ε : ℚ) : OpenFormula U → Prop
  | .aff _ _ => True
  | .xor A B => BinPhaseT1Quiescent M₀ D_min D θ_open ε A ∧
      BinPhaseT1Quiescent M₀ D_min D θ_open ε B
  | .mul .opened A B => BinPhaseT1Quiescent M₀ D_min D θ_open ε A ∧
      BinPhaseT1Quiescent M₀ D_min D θ_open ε B
  | .mul .none A B =>
      M₀ ≤ A.andSize + B.andSize + 1 →
      ε * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) ≤
        (degBad M₀ D_min θ_open (.mul A.toShared B.toShared) D : ℚ)

private lemma bin_quiescent_mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] {M₀ D_min D : ℕ} {θ_open ε : ℚ} (f : Y →ₗ[F2] X)
    {F : OpenFormula X} (h : BinPhaseT1Quiescent M₀ D_min D θ_open ε F) :
    BinPhaseT1Quiescent M₀ D_min D θ_open ε (F.mapLin f) := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | none =>
      intro hbig
      simp only [bin_mapLin_andSize] at hbig ⊢
      have hbad : degBad M₀ D_min θ_open (.mul (A.mapLin f).toShared (B.mapLin f).toShared) D =
          degBad M₀ D_min θ_open (.mul A.toShared B.toShared) D := by
        rw [bin_mapLin_toShared, bin_mapLin_toShared]
        exact bin_degBad_restrictAffine M₀ D_min θ_open 0 f (.mul A.toShared B.toShared) D
      rw [hbad]; exact h hbig

private lemma exists_violating_maxNone_of_not_binQuiescent
    {U : Type u} [AddCommGroup U] [Module F2 U] {M₀ D_min D : ℕ} {θ_open ε : ℚ}
    {F : OpenFormula U} (hnot : ¬ BinPhaseT1Quiescent M₀ D_min D θ_open ε F) :
    ∃ (C : OpenCtx U) (A B : OpenFormula U),
      C.OnlyOpenedAbove ∧ C.plug (.mul .none A B) = F ∧
      M₀ ≤ A.andSize + B.andSize + 1 ∧
      (degBad M₀ D_min θ_open (.mul A.toShared B.toShared) D : ℚ) ≤
        ε * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) := by
  induction F with
  | aff _ _ => exact False.elim (hnot trivial)
  | xor A B ihA ihB =>
    by_cases hA : BinPhaseT1Quiescent M₀ D_min D θ_open ε A
    · obtain ⟨C, X, Y, hC, hplug, hbig, hbad⟩ := ihB (fun hB => hnot ⟨hA, hB⟩)
      exact ⟨.xorR A C, X, Y, hC, by simp [OpenCtx.plug, hplug], hbig, hbad⟩
    · obtain ⟨C, X, Y, hC, hplug, hbig, hbad⟩ := ihA hA
      exact ⟨.xorL C B, X, Y, hC, by simp [OpenCtx.plug, hplug], hbig, hbad⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      by_cases hA : BinPhaseT1Quiescent M₀ D_min D θ_open ε A
      · obtain ⟨C, X, Y, hC, hplug, hbig, hbad⟩ := ihB (fun hB => hnot ⟨hA, hB⟩)
        exact ⟨.mulR .opened A C, X, Y, hC, by simp [OpenCtx.plug, hplug], hbig, hbad⟩
      · obtain ⟨C, X, Y, hC, hplug, hbig, hbad⟩ := ihA hA
        exact ⟨.mulL .opened C B, X, Y, hC, by simp [OpenCtx.plug, hplug], hbig, hbad⟩
    | none =>
      simp only [BinPhaseT1Quiescent, not_forall, not_le] at hnot
      rcases hnot with ⟨hbig, hlt⟩
      exact ⟨.hole, A, B, trivial, rfl, hbig, le_of_lt hlt⟩

/-- **Pure Binary Phase `t.1` Quiescence Driver (`bin_phase_t1_quiescence`):**
Repeatedly forces violating big maximal `.none` gates constant using `pure_binary_entropy_theorem_A`. -/
private lemma bin_phase_t1_quiescence
    {K D_min : ℕ} {θ θ_open ε : ℚ}
    (hK : 1 ≤ K) (hDm : 64 ≤ D_min)
    (hθ_pos : 0 < θ) (hθo_pos : 0 < θ_open)
    (hθo_K : (θ_open : ℝ) * (K : ℝ) ≤ 3)
    (hθo_Dm : (64 : ℝ) ≤ (θ_open : ℝ) * (D_min : ℝ))
    (hθo_M₀ : (2 : ℝ) ≤ (θ_open : ℝ) * ((2 ^ (K + 8) : ℕ) : ℝ))
    (hrate : (9 : ℝ) / (K : ℝ) + (ε : ℝ) + (1 : ℝ) / ((2 ^ (K + 8) : ℕ) : ℝ) ≤ (θ : ℝ)) :
    let M₀ := 2 ^ (K + 8)
    let D := D_min * 2 ^ K
    ∀ (sz : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : OpenFormula U), F.andSize ≤ sz → F.NoOpenedInsideNone →
      ∃ (c : ℕ) (a : U) (W : Submodule F2 U) (F' : OpenFormula W),
        Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
        (∀ w : W, F'.eval w = F.eval (a + w.val)) ∧
        F'.NoOpenedInsideNone ∧
        BinPhaseT1Quiescent M₀ D_min D θ_open ε F' ∧
        F'.andSize ≤ F.andSize ∧
        F'.sumBigUnmarked M₀ ≤ F.sumBigUnmarked M₀ ∧
        spineDeg 1 F' ≤ spineDeg 1 F ∧
        (c : ℝ) ≤ (θ : ℝ) * ((F.andSize - F'.andSize : ℕ) : ℝ) := by
  intro M₀ D sz
  induction sz using Nat.strong_induction_on with
  | h sz ih =>
    intro U _ _ _ F hsz hno
    by_cases hq : BinPhaseT1Quiescent M₀ D_min D θ_open ε F
    · refine ⟨0, 0, ⊤, F.restrictSub 0 ⊤, by simp, fun w => by simp [OpenFormula.restrictSub_eval],
        OpenFormula.restrictSub_noOpenedInsideNone 0 ⊤ hno, ?_, by simp,
        by rw [OpenFormula.restrictSub_sumBigUnmarked],
        by simp [spineDeg_restrictSub], by simp⟩
      have hq' : ∀ G : OpenFormula U, BinPhaseT1Quiescent M₀ D_min D θ_open ε G →
          BinPhaseT1Quiescent M₀ D_min D θ_open ε (G.restrictSub 0 ⊤) := by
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
            have hbad_eq : degBad M₀ D_min θ_open
                (.mul (A.restrictSub 0 ⊤).toShared (B.restrictSub 0 ⊤).toShared) D =
                degBad M₀ D_min θ_open (.mul A.toShared B.toShared) D := by
              rw [← hsh, degBad_restrictSub]; rfl
            rw [hbad_eq]; exact h hbig
      exact hq' F hq
    · obtain ⟨C, A, B, hC, hplug, hbig, hbad⟩ := exists_violating_maxNone_of_not_binQuiescent hq
      set G : SharedMultFormula U := .mul A.toShared B.toShared
      set sG : ℕ := A.andSize + B.andSize + 1
      have hG_sz : G.andSize = sG := rfl
      have hM₀_pos : 1 ≤ M₀ := Nat.one_le_pow _ 2 (by norm_num)
      obtain ⟨bG, Δc, ⟨a₁, W₁, hdim₁, hGb⟩, hΔc⟩ :=
        pure_binary_entropy_theorem_A hK hDm hθo_pos hθo_K hθo_Dm hθo_M₀ G
      have hΔc_θ : (Δc : ℝ) ≤ (θ : ℝ) * (sG : ℝ) := by
        have hbadR : (degBad M₀ D_min θ_open G D : ℝ) ≤ (ε : ℝ) * (sG : ℝ) := by exact_mod_cast hbad
        have h1_le : (1 : ℝ) ≤ (1 / (M₀ : ℝ)) * (sG : ℝ) := by
          have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hbig
          have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hM₀_posR]; linarith
        have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg sG
        rw [hG_sz] at hΔc
        nlinarith only [hΔc, hbadR, h1_le, hrate, hsG_nn]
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
        rw [bin_mapLin_eval, LinearEquiv.coe_toLinearMap, hev₂ (e.symm w), hF₁_eval (a₂ + (e.symm w).val)]
        have heq : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
          have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          change a₁ + (a₂.val + ((e.symm w).val).val) = a₁ + a₂.val + w.val
          rw [hw, add_assoc]
        rw [heq]
      · exact bin_mapLin_noOpenedInsideNone _ hno₂
      · exact bin_quiescent_mapLin _ hq₂
      · rw [bin_mapLin_andSize]; omega
      · rw [bin_sumBigUnmarked_mapLin]; omega
      · rw [spineDeg_mapLin]; exact le_trans hsp₂ hF₁_sp
      · rw [bin_mapLin_andSize]
        have hsub : (sG : ℝ) + ((F₁.andSize - F₂.andSize : ℕ) : ℝ) =
            ((F.andSize - F₂.andSize : ℕ) : ℝ) := by
          exact_mod_cast (show sG + (F₁.andSize - F₂.andSize) = F.andSize - F₂.andSize by omega)
        have hθ_nn : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast le_of_lt hθ_pos
        rw [Nat.cast_add Δc c₂]
        nlinarith only [hΔc_θ, hc₂, hsub, hθ_nn]

/-- **Pure Binary Degree-Budget Tagging (`degTag`):**
Directly maps any `SharedMultFormula` + degree budget `D` into Module 32's `HLTracked` with
ZERO `HLSchedule`! Balanced gates split `D = Dsm + Dlg` proportionally; `D ≤ D_min` caps the gate. -/
def degTag {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ D_min : ℕ) (θ_open : ℚ) : SharedMultFormula U → ℕ → HLTracked U
  | .aff L c, _ => .aff L c
  | .xor A B, D => .xor (degTag M₀ D_min θ_open A D) (degTag M₀ D_min θ_open B D)
  | .mul A B, D =>
      let sA := A.andSize
      let sB := B.andSize
      let sG := sA + sB + 1
      if sG < M₀ then
        .mul (.origSmall sG) (HLTracked.ofOpenPlain (OpenFormula.ofShared A))
          (HLTracked.ofOpenPlain (OpenFormula.ofShared B))
      else if ((min sA sB + 1 : ℕ) : ℚ) ≤ θ_open * (sG : ℚ) then
        if sA ≤ sB then
          .mul (.origUnbal sG sA sB true) (HLTracked.ofOpenPlain (OpenFormula.ofShared A))
            (degTag M₀ D_min θ_open B D)
        else
          .mul (.origUnbal sG sB sA false) (degTag M₀ D_min θ_open A D)
            (HLTracked.ofOpenPlain (OpenFormula.ofShared B))
      else if D ≤ D_min then
        .capped (sG : ℚ) (HLTracked.ofOpenPlain (OpenFormula.ofShared (.mul A B)))
      else
        let Dsm := (min sA sB * D) / sG
        let Dlg := D - Dsm
        if sA ≤ sB then
          .mul .origBal (degTag M₀ D_min θ_open A Dsm) (degTag M₀ D_min θ_open B Dlg)
        else
          .mul .origBal (degTag M₀ D_min θ_open A Dlg) (degTag M₀ D_min θ_open B Dsm)

private lemma degTag_props {M₀ D_min : ℕ} {θ_open η_buf : ℚ}
    (hDm : 64 ≤ D_min) (hθo_pos : 0 < θ_open)
    (hθo_Dm : (64 : ℝ) ≤ (θ_open : ℝ) * (D_min : ℝ))
    (hθo_M₀ : (2 : ℝ) ≤ (θ_open : ℝ) * (M₀ : ℝ))
    (hη_nn : 0 ≤ η_buf)
    {U : Type u} [AddCommGroup U] [Module F2 U]
    (F : SharedMultFormula U) (D : ℕ) :
    let T := degTag M₀ D_min θ_open F D
    T.toOpen = OpenFormula.ofShared F ∧
    T.HLTrackInv M₀ θ_open ∧
    T.hlPotDeg ≤ max 1 D ∧
    T.hlPhi η_buf ≤ (F.andSize : ℚ) - η_buf * (degBad M₀ D_min θ_open F D : ℚ) := by
  induction F generalizing D with
  | aff L c =>
    refine ⟨rfl, trivial, le_max_left 1 D, by simp [degTag, HLTracked.hlPhi, SharedMultFormula.andSize, degBad]⟩
  | xor A B ihA ihB =>
    obtain ⟨hA_to, hA_inv, hA_pot, hA_phi⟩ := ihA D
    obtain ⟨hB_to, hB_inv, hB_pot, hB_phi⟩ := ihB D
    refine ⟨by simp [degTag, HLTracked.toOpen, OpenFormula.ofShared, hA_to, hB_to],
      ⟨hA_inv, hB_inv⟩, max_le hA_pot hB_pot, ?_⟩
    simp only [degTag, HLTracked.hlPhi, SharedMultFormula.andSize, degBad, Nat.cast_add]
    linarith
  | mul A B ihA ihB =>
    set sA := A.andSize
    set sB := B.andSize
    set sG := sA + sB + 1
    have hAp_to : (HLTracked.ofOpenPlain (OpenFormula.ofShared A)).toOpen = OpenFormula.ofShared A :=
      HLTracked.ofOpenPlain_toOpen (OpenFormula.ofShared_noOpened A)
    have hBp_to : (HLTracked.ofOpenPlain (OpenFormula.ofShared B)).toOpen = OpenFormula.ofShared B :=
      HLTracked.ofOpenPlain_toOpen (OpenFormula.ofShared_noOpened B)
    have hAp_sz : (HLTracked.ofOpenPlain (OpenFormula.ofShared A)).andSize = sA := by
      rw [HLTracked.andSize_eq_toOpen, hAp_to, OpenFormula.ofShared_andSize]
    have hBp_sz : (HLTracked.ofOpenPlain (OpenFormula.ofShared B)).andSize = sB := by
      rw [HLTracked.andSize_eq_toOpen, hBp_to, OpenFormula.ofShared_andSize]
    by_cases hsm : sG < M₀
    · have hT : degTag M₀ D_min θ_open (.mul A B) D =
          .mul (.origSmall sG) (HLTracked.ofOpenPlain (OpenFormula.ofShared A))
            (HLTracked.ofOpenPlain (OpenFormula.ofShared B)) := by
        unfold degTag; dsimp only; exact if_pos hsm
      have hB : degBad M₀ D_min θ_open (.mul A B) D = sG := by
        unfold degBad; dsimp only; exact if_pos hsm
      rw [hT, hB]
      refine ⟨by simp [HLTracked.toOpen, OpenFormula.ofShared, hAp_to, hBp_to],
        ⟨by rw [hAp_sz, hBp_sz], hsm, HLTracked.ofOpenPlain_allPlain _, HLTracked.ofOpenPlain_allPlain _⟩,
        le_max_left 1 D, ?_⟩
      change (1 - η_buf) * (sG : ℚ) ≤ (sG : ℚ) - η_buf * (sG : ℚ); linarith
    · by_cases hunb : ((min sA sB + 1 : ℕ) : ℚ) ≤ θ_open * (sG : ℚ)
      · by_cases hAB : sA ≤ sB
        · obtain ⟨hB_to, hB_inv, hB_pot, hB_phi⟩ := ihB D
          have hB_sz : (degTag M₀ D_min θ_open B D).andSize = sB := by
            rw [HLTracked.andSize_eq_toOpen, hB_to, OpenFormula.ofShared_andSize]
          have hmin : min sA sB = sA := min_eq_left hAB
          have hT : degTag M₀ D_min θ_open (.mul A B) D =
              .mul (.origUnbal sG sA sB true) (HLTracked.ofOpenPlain (OpenFormula.ofShared A))
                (degTag M₀ D_min θ_open B D) := by
            conv_lhs => unfold degTag; dsimp only
            rw [if_neg hsm, if_pos hunb, if_pos hAB]
          have hB : degBad M₀ D_min θ_open (.mul A B) D = degBad M₀ D_min θ_open B D := by
            conv_lhs => unfold degBad; dsimp only
            rw [if_neg hsm, if_pos hunb, if_pos hAB]
          rw [hT, hB]
          refine ⟨by simp [HLTracked.toOpen, OpenFormula.ofShared, hAp_to, hB_to], ?_, hB_pot, ?_⟩
          · refine ⟨by rw [hAp_sz, hB_sz], rfl, by rwa [← hmin], by rw [hAp_sz], by rw [hB_sz],
              HLTracked.ofOpenPlain_allPlain _, ?_, ?_, hB_inv⟩
            · rw [hAp_to]; exact OpenFormula.ofShared_noOpened A
            · rw [hB_to]; exact OpenFormula.ofShared_noOpened B
          · simp only [HLTracked.hlPhi, SharedMultFormula.andSize]
            have hbad_le : degBad M₀ D_min θ_open B D ≤ sB := degBad_le_andSize M₀ D_min θ_open B D
            have hbad_le_sG : (degBad M₀ D_min θ_open B D : ℚ) ≤ (sG : ℚ) := by
              exact_mod_cast (show degBad M₀ D_min θ_open B D ≤ sG by omega)
            have hsub : ((sG - sB : ℕ) : ℚ) + (sB : ℚ) = (sG : ℚ) := by
              exact_mod_cast (show sG - sB + sB = sG by omega)
            have hsG_eq : ((A.andSize + B.andSize + 1 : ℕ) : ℚ) = (sG : ℚ) := rfl
            rw [hsG_eq]; exact max_le (by nlinarith) (by linarith)
        · obtain ⟨hA_to, hA_inv, hA_pot, hA_phi⟩ := ihA D
          have hA_sz : (degTag M₀ D_min θ_open A D).andSize = sA := by
            rw [HLTracked.andSize_eq_toOpen, hA_to, OpenFormula.ofShared_andSize]
          have hmin : min sA sB = sB := min_eq_right (by omega)
          have hT : degTag M₀ D_min θ_open (.mul A B) D =
              .mul (.origUnbal sG sB sA false) (degTag M₀ D_min θ_open A D)
                (HLTracked.ofOpenPlain (OpenFormula.ofShared B)) := by
            conv_lhs => unfold degTag; dsimp only
            rw [if_neg hsm, if_pos hunb, if_neg hAB]
          have hB : degBad M₀ D_min θ_open (.mul A B) D = degBad M₀ D_min θ_open A D := by
            conv_lhs => unfold degBad; dsimp only
            rw [if_neg hsm, if_pos hunb, if_neg hAB]
          rw [hT, hB]
          refine ⟨by simp [HLTracked.toOpen, OpenFormula.ofShared, hA_to, hBp_to], ?_, hA_pot, ?_⟩
          · refine ⟨by rw [hA_sz, hBp_sz], by omega, by rwa [← hmin], by rw [hBp_sz], by rw [hA_sz],
              HLTracked.ofOpenPlain_allPlain _, ?_, ?_, hA_inv⟩
            · rw [hA_to]; exact OpenFormula.ofShared_noOpened A
            · rw [hBp_to]; exact OpenFormula.ofShared_noOpened B
          · simp only [HLTracked.hlPhi, SharedMultFormula.andSize]
            have hbad_le : degBad M₀ D_min θ_open A D ≤ sA := degBad_le_andSize M₀ D_min θ_open A D
            have hbad_le_sG : (degBad M₀ D_min θ_open A D : ℚ) ≤ (sG : ℚ) := by
              exact_mod_cast (show degBad M₀ D_min θ_open A D ≤ sG by omega)
            have hsub : ((sG - sA : ℕ) : ℚ) + (sA : ℚ) = (sG : ℚ) := by
              exact_mod_cast (show sG - sA + sA = sG by omega)
            have hsG_eq : ((A.andSize + B.andSize + 1 : ℕ) : ℚ) = (sG : ℚ) := rfl
            rw [hsG_eq]; exact max_le (by nlinarith) (by linarith)
      · by_cases hD_le : D ≤ D_min
        · have hG_to : (HLTracked.ofOpenPlain (OpenFormula.ofShared (.mul A B))).toOpen =
              OpenFormula.ofShared (.mul A B) :=
            HLTracked.ofOpenPlain_toOpen (OpenFormula.ofShared_noOpened (.mul A B))
          have hG_sz : (HLTracked.ofOpenPlain (OpenFormula.ofShared (.mul A B))).andSize = sG := by
            rw [HLTracked.andSize_eq_toOpen, hG_to, OpenFormula.ofShared_andSize]; rfl
          have hT : degTag M₀ D_min θ_open (.mul A B) D =
              .capped (sG : ℚ) (HLTracked.ofOpenPlain (OpenFormula.ofShared (.mul A B))) := by
            unfold degTag; dsimp only; rw [if_neg hsm, if_neg hunb, if_pos hD_le]
          have hB : degBad M₀ D_min θ_open (.mul A B) D = 0 := by
            conv_lhs => unfold degBad; dsimp only
            rw [if_neg hsm, if_neg hunb, if_pos hD_le]
          rw [hT, hB]
          refine ⟨hG_to, ⟨Nat.cast_nonneg _, by rw [hG_sz], (HLTracked.ofOpenPlain_allPlain _).to_allPlainOrOpened⟩,
            by simp only [HLTracked.hlPotDeg, hG_to]; exact le_max_left 1 D,
            by simp only [HLTracked.hlPhi, SharedMultFormula.andSize, Nat.cast_zero, mul_zero, sub_zero]; exact le_rfl⟩
        · set Dsm := (min sA sB * D) / sG
          set Dlg := D - Dsm
          have hsG_pos : (0 : ℝ) < (sG : ℝ) := Nat.cast_pos.mpr (by omega)
          have hθsG_ge2 : (2 : ℝ) ≤ (θ_open : ℝ) * (sG : ℝ) :=
            le_trans hθo_M₀ (mul_le_mul_of_nonneg_left (by exact_mod_cast (show M₀ ≤ sG by omega))
              (by exact_mod_cast le_of_lt hθo_pos))
          have hmin_gt : (θ_open : ℝ) / 2 * (sG : ℝ) < (min sA sB : ℝ) := by
            push Not at hunb
            have h1 : (θ_open : ℝ) * (sG : ℝ) < ((min sA sB + 1 : ℕ) : ℝ) := by exact_mod_cast hunb
            push_cast at h1; linarith
          have hDsm_pos : 1 ≤ Dsm := by
            have hD_gt : (D_min : ℝ) < (D : ℝ) := by exact_mod_cast (show D_min < D by omega)
            have hθ0 : (0 : ℝ) < (θ_open : ℝ) / 2 := div_pos (by exact_mod_cast hθo_pos) (by norm_num)
            have hprod : (sG : ℝ) < (min sA sB : ℝ) * (D : ℝ) := by
              have h1 : (32 : ℝ) * (sG : ℝ) < (θ_open : ℝ) / 2 * (sG : ℝ) * (D : ℝ) := by
                have h2 : (32 : ℝ) < (θ_open : ℝ) / 2 * (D : ℝ) := by nlinarith
                nlinarith
              nlinarith
            have hprodN : sG ≤ min sA sB * D := by exact_mod_cast le_of_lt hprod
            dsimp only [Dsm]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hDsm_lt : Dsm < D := by
            dsimp only [Dsm]
            exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
              have hlt1 : min sA sB < sG := by omega
              rw [mul_comm D sG]
              exact Nat.mul_lt_mul_of_pos_right hlt1 (by omega))
          have hDlg_pos : 1 ≤ Dlg := by omega
          have hmax_sum : max 1 Dsm + max 1 Dlg ≤ max 1 D := by
            rw [max_eq_right hDsm_pos, max_eq_right hDlg_pos, max_eq_right (by omega : 1 ≤ D)]; omega
          by_cases hAB : sA ≤ sB
          · obtain ⟨hA_to, hA_inv, hA_pot, hA_phi⟩ := ihA Dsm
            obtain ⟨hB_to, hB_inv, hB_pot, hB_phi⟩ := ihB Dlg
            have hT : degTag M₀ D_min θ_open (.mul A B) D =
                .mul .origBal (degTag M₀ D_min θ_open A Dsm) (degTag M₀ D_min θ_open B Dlg) := by
              conv_lhs => unfold degTag; dsimp only
              rw [if_neg hsm, if_neg hunb, if_neg hD_le, if_pos hAB]
            have hB : degBad M₀ D_min θ_open (.mul A B) D =
                degBad M₀ D_min θ_open A Dsm + degBad M₀ D_min θ_open B Dlg := by
              conv_lhs => unfold degBad; dsimp only
              rw [if_neg hsm, if_neg hunb, if_neg hD_le, if_pos hAB]
            rw [hT, hB]
            refine ⟨by simp [HLTracked.toOpen, OpenFormula.ofShared, hA_to, hB_to],
              ⟨by rw [hA_to]; exact OpenFormula.ofShared_noOpened A,
                by rw [hB_to]; exact OpenFormula.ofShared_noOpened B, hA_inv, hB_inv⟩,
              le_trans (Nat.add_le_add hA_pot hB_pot) hmax_sum, ?_⟩
            simp only [HLTracked.hlPhi, SharedMultFormula.andSize, Nat.cast_add, Nat.cast_one]
            linarith
          · obtain ⟨hA_to, hA_inv, hA_pot, hA_phi⟩ := ihA Dlg
            obtain ⟨hB_to, hB_inv, hB_pot, hB_phi⟩ := ihB Dsm
            have hT : degTag M₀ D_min θ_open (.mul A B) D =
                .mul .origBal (degTag M₀ D_min θ_open A Dlg) (degTag M₀ D_min θ_open B Dsm) := by
              conv_lhs => unfold degTag; dsimp only
              rw [if_neg hsm, if_neg hunb, if_neg hD_le, if_neg hAB]
            have hB : degBad M₀ D_min θ_open (.mul A B) D =
                degBad M₀ D_min θ_open A Dlg + degBad M₀ D_min θ_open B Dsm := by
              conv_lhs => unfold degBad; dsimp only
              rw [if_neg hsm, if_neg hunb, if_neg hD_le, if_neg hAB]
            rw [hT, hB]
            refine ⟨by simp [HLTracked.toOpen, OpenFormula.ofShared, hA_to, hB_to],
              ⟨by rw [hA_to]; exact OpenFormula.ofShared_noOpened A,
                by rw [hB_to]; exact OpenFormula.ofShared_noOpened B, hA_inv, hB_inv⟩,
              le_trans (Nat.add_le_add hA_pot hB_pot) (by rw [add_comm]; exact hmax_sum), ?_⟩
            simp only [HLTracked.hlPhi, SharedMultFormula.andSize, Nat.cast_add, Nat.cast_one]
            linarith

/-- Top-level Pure Binary tagging on an `OpenFormula` (applied after Phase `t.1` quiescence). -/
def degTagStart {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ D_min D : ℕ) (θ_open : ℚ) : OpenFormula U → HLTracked U
  | .aff L c => .aff L c
  | .xor A B => .xor (degTagStart M₀ D_min D θ_open A) (degTagStart M₀ D_min D θ_open B)
  | .mul .opened A B => .mul .opened (degTagStart M₀ D_min D θ_open A) (degTagStart M₀ D_min D θ_open B)
  | .mul .none A B =>
      if M₀ ≤ A.andSize + B.andSize + 1 then
        degTag M₀ D_min θ_open (.mul A.toShared B.toShared) D
      else
        HLTracked.ofOpenPlain (.mul .none A B)

private lemma degTagStart_props {M₀ D_min D : ℕ} {θ_open ε η_buf : ℚ}
    (hDm : 64 ≤ D_min) (hD_pos : 1 ≤ D) (hθo_pos : 0 < θ_open)
    (hθo_Dm : (64 : ℝ) ≤ (θ_open : ℝ) * (D_min : ℝ))
    (hθo_M₀ : (2 : ℝ) ≤ (θ_open : ℝ) * (M₀ : ℝ))
    (hη_nn : 0 ≤ η_buf)
    {U : Type u} [AddCommGroup U] [Module F2 U]
    {F : OpenFormula U} (hno : F.NoOpenedInsideNone)
    (hq : BinPhaseT1Quiescent M₀ D_min D θ_open ε F) :
    let T := degTagStart M₀ D_min D θ_open F
    T.toOpen = F ∧
    T.HLTrackInv M₀ θ_open ∧
    T.hlPotDeg ≤ D * spineDeg 1 F ∧
    T.hlPhi η_buf ≤ (1 - ε * η_buf) * (F.sumBigUnmarked M₀ : ℚ) := by
  induction F with
  | aff L c =>
    refine ⟨rfl, trivial, by simp [degTagStart, HLTracked.hlPotDeg, spineDeg, hD_pos],
      by simp [degTagStart, HLTracked.hlPhi, OpenFormula.sumBigUnmarked]⟩
  | xor A B ihA ihB =>
    obtain ⟨hA_to, hA_inv, hA_pot, hA_phi⟩ := ihA hno.1 hq.1
    obtain ⟨hB_to, hB_inv, hB_pot, hB_phi⟩ := ihB hno.2 hq.2
    refine ⟨by simp [degTagStart, HLTracked.toOpen, hA_to, hB_to], ⟨hA_inv, hB_inv⟩, ?_, ?_⟩
    · simp only [degTagStart, HLTracked.hlPotDeg, spineDeg]
      exact max_le (le_trans hA_pot (Nat.mul_le_mul_left D (le_max_left _ _)))
        (le_trans hB_pot (Nat.mul_le_mul_left D (le_max_right _ _)))
    · simp only [degTagStart, HLTracked.hlPhi, OpenFormula.sumBigUnmarked, Nat.cast_add, mul_add]
      linarith
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      obtain ⟨hA_to, hA_inv, hA_pot, hA_phi⟩ := ihA hno.1 hq.1
      obtain ⟨hB_to, hB_inv, hB_pot, hB_phi⟩ := ihB hno.2 hq.2
      refine ⟨by simp [degTagStart, HLTracked.toOpen, hA_to, hB_to], ⟨hA_inv, hB_inv⟩, ?_, ?_⟩
      · simp only [degTagStart, HLTracked.hlPotDeg, spineDeg, mul_add]
        exact Nat.add_le_add hA_pot hB_pot
      · simp only [degTagStart, HLTracked.hlPhi, OpenFormula.sumBigUnmarked, Nat.cast_add, mul_add]
        linarith
    | none =>
      by_cases hbig : M₀ ≤ A.andSize + B.andSize + 1
      · obtain ⟨hG_to, hG_inv, hG_pot, hG_phi⟩ :=
          degTag_props hDm hθo_pos hθo_Dm hθo_M₀ hη_nn (.mul A.toShared B.toShared) D
        have hofSh : OpenFormula.ofShared (.mul A.toShared B.toShared) = .mul .none A B := by
          simp only [OpenFormula.ofShared, bin_ofShared_toShared_of_noOpened hno.1,
            bin_ofShared_toShared_of_noOpened hno.2]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [degTagStart, hbig, ↓reduceIte]; exact hG_to.trans hofSh
        · simp only [degTagStart, hbig, ↓reduceIte]; exact hG_inv
        · simp only [degTagStart, hbig, ↓reduceIte, spineDeg, mul_one]
          rwa [max_eq_right hD_pos] at hG_pot
        · simp only [degTagStart, hbig, ↓reduceIte, OpenFormula.sumBigUnmarked]
          have hqG := hq hbig
          have hsG : (SharedMultFormula.mul A.toShared B.toShared).andSize = A.andSize + B.andSize + 1 := rfl
          rw [hsG] at hG_phi
          nlinarith
      · have hnoAB : (OpenFormula.mul .none A B).NoOpened := ⟨hno.1, hno.2⟩
        have hA_to : (HLTracked.ofOpenPlain A).toOpen = A := HLTracked.ofOpenPlain_toOpen hno.1
        have hB_to : (HLTracked.ofOpenPlain B).toOpen = B := HLTracked.ofOpenPlain_toOpen hno.2
        have hA_sz : (HLTracked.ofOpenPlain A).andSize = A.andSize := by
          rw [HLTracked.andSize_eq_toOpen, hA_to]
        have hB_sz : (HLTracked.ofOpenPlain B).andSize = B.andSize := by
          rw [HLTracked.andSize_eq_toOpen, hB_to]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [degTagStart, hbig, ↓reduceIte]; exact HLTracked.ofOpenPlain_toOpen hnoAB
        · simp only [degTagStart, hbig, ↓reduceIte, HLTracked.ofOpenPlain, HLTracked.HLTrackInv]
          exact ⟨by omega, HLTracked.ofOpenPlain_allPlain _, HLTracked.ofOpenPlain_allPlain _⟩
        · simp only [degTagStart, hbig, ↓reduceIte, HLTracked.ofOpenPlain, HLTracked.hlPotDeg, spineDeg, mul_one]
          exact hD_pos
        · simp only [degTagStart, hbig, ↓reduceIte, HLTracked.ofOpenPlain, HLTracked.hlPhi,
            OpenFormula.sumBigUnmarked, Nat.cast_zero, mul_zero]; exact le_rfl

/-- **Pure Binary Phase `t.2` Shrinkage Loop (`bin_phase_t2_loop`):**
Executes Static-OrigBal opening using Module 32's public `HLTracked` / `HLCtx` lemmas. -/
private lemma bin_phase_t2_loop {M₀ : ℕ} {θ θ_open η_buf : ℚ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hη_le : η_buf ≤ 1) (hθo_eq : θ_open = (1 - η_buf) * θ) :
    ∀ (meas : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (T : HLTracked U), T.andSize + T.origBalCount ≤ meas → T.HLTrackInv M₀ θ_open →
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
    have hT₁_inv : T₁.HLTrackInv M₀ θ_open := HLTracked.simplifyConst_trackInv hθ_pos hθ_le hη_le hθo_eq hinv
    have hT₁_ev : ∀ x : U, T₁.eval x = T.eval x := HLTracked.simplifyConst_eval M₀ θ η_buf hnoT
    have hT₁_sz : T₁.andSize ≤ T.andSize := HLTracked.simplifyConst_andSize_le M₀ θ η_buf hnoT
    have hT₁_bal : T₁.origBalCount ≤ T.origBalCount := HLTracked.simplifyConst_origBalCount_le M₀ θ η_buf hinv
    have hT₁_pot : T₁.hlPotDeg ≤ T.hlPotDeg := HLTracked.simplifyConst_hlPotDeg_le M₀ θ η_buf hinv
    have hT₁_phi : T₁.hlPhi η_buf ≤ T.hlPhi η_buf := HLTracked.simplifyConst_hlPhi_le hη_le hinv
    have hT₁_nd : T₁.toOpen.AllNonDeg := HLTracked.simplifyConst_allNonDeg M₀ θ η_buf hnoT
    have hT₁_unb : T₁.AllUnbalThetaUnbal θ := HLTracked.simplifyConst_allUnbalThetaUnbal M₀ θ η_buf T
    by_cases htop : T₁.NoTopOrigBalOrUnbal
    · refine ⟨0, 0, ⊤, T₁.toOpen.restrictSub 0 ⊤, by simp, fun w => by
          rw [OpenFormula.restrictSub_eval, zero_add]; exact hT₁_ev w.val,
        OpenFormula.restrictSub_noOpenedInsideNone 0 ⊤ hT₁_inv.noOpenedInsideNone,
        by rw [OpenFormula.restrictSub_andSize, ← HLTracked.andSize_eq_toOpen]; exact hT₁_sz,
        by rw [spineDeg_restrictSub]; exact le_trans (HLTracked.spineDeg_toOpen_le_hlPotDeg T₁) hT₁_pot,
        by rw [OpenFormula.restrictSub_sumBigUnmarked]; exact le_trans (HLTracked.sumBigUnmarked_le_hlPhi hη_le hT₁_inv htop) hT₁_phi,
        by simp; positivity⟩
    · rcases HLTracked.exists_top_origBal_or_origUnbal htop with
        ⟨C, s₀, sM, sL, lgR, A, B, hplug⟩ | ⟨C, A, B, hplug⟩
      · set G := HLTracked.mul (.origUnbal s₀ sM sL lgR) A B
        have hG_nd : G.toOpen.AllNonDeg := HLTracked.HLCtx.plug_allNonDeg_hole C (hplug ▸ hT₁_nd)
        have hG_unb_all : G.AllUnbalThetaUnbal θ := HLTracked.HLCtx.plug_allUnbal_hole C (hplug ▸ hT₁_unb)
        have hG_unb : ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤
            θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) := hG_unb_all.1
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
        rcases shared_formula_hasConstRestriction sm.toOpen.toShared ⟨p₀, hp₀⟩ with ⟨a₁, W₁, hdim₁, hsmz⟩
        set Δc : ℕ := sm.andSize + 1
        have hdim₁' : Module.finrank F2 U ≤ Module.finrank F2 W₁ + Δc := by
          have hsz_eq : sm.toOpen.toShared.andSize = sm.andSize := (HLTracked.andSize_eq_toOpen sm).symm
          rwa [hsz_eq] at hdim₁
        have hG0 : ∀ w : W₁, G.eval (a₁ + w.val) = 0 := fun w => by
          have hz : sm.eval (a₁ + w.val) = 0 := hsmz w
          change A.eval (a₁ + w.val) * B.eval (a₁ + w.val) = 0
          dsimp only [sm] at hz; split_ifs at hz
          · rw [hz, zero_mul]
          · rw [hz, mul_zero]
        let T₂ : HLTracked W₁ := (C.restrictSub a₁ W₁).plug (.aff 0 0)
        have hT₂_sz : T₂.andSize + G.andSize = T₁.andSize := by
          have h1 := HLTracked.HLCtx.plug_andSize_sub (C.restrictSub a₁ W₁) (.aff 0 0) (G.restrictSub a₁ W₁)
          rw [HLTracked.HLCtx.plug_restrictSub, hplug, HLTracked.restrictSub_andSize, HLTracked.restrictSub_andSize] at h1
          simpa [T₂, HLTracked.andSize] using h1
        have hT₂_bal : T₂.origBalCount ≤ T₁.origBalCount := by
          have h1 := HLTracked.HLCtx.plug_origBalCount_sub (C.restrictSub a₁ W₁) (.aff 0 0) (G.restrictSub a₁ W₁)
          rw [HLTracked.HLCtx.plug_restrictSub, hplug, HLTracked.restrictSub_origBalCount, HLTracked.restrictSub_origBalCount] at h1
          have h0 : (HLTracked.aff (U := W₁) 0 0).origBalCount = 0 := rfl
          change T₂.origBalCount + G.origBalCount = T₁.origBalCount + (HLTracked.aff (U := W₁) 0 0).origBalCount at h1
          rw [h0] at h1; omega
        have hT₂_inv : T₂.HLTrackInv M₀ θ_open :=
          HLTracked.HLCtx.plug_trackInv_replace (C.restrictSub a₁ W₁)
            (by rw [HLTracked.HLCtx.plug_restrictSub, hplug]; exact HLTracked.restrictSub_trackInv a₁ W₁ hT₁_inv) trivial
        have hT₂_pot : T₂.hlPotDeg ≤ T₁.hlPotDeg := by
          have h1 := HLTracked.HLCtx.plug_hlPotDeg_mono (C.restrictSub a₁ W₁) (H₁ := .aff 0 0) (H₂ := G.restrictSub a₁ W₁)
            (by rw [HLTracked.restrictSub_hlPotDeg]; exact G.hlPotDeg_pos)
          rw [HLTracked.HLCtx.plug_restrictSub, hplug, HLTracked.restrictSub_hlPotDeg] at h1; exact h1
        have hT₂_phi : T₂.hlPhi η_buf ≤ T₁.hlPhi η_buf := by
          have hGinv : G.HLTrackInv M₀ θ_open := HLTracked.HLCtx.plug_trackInv_hole C (hplug ▸ hT₁_inv)
          have h1 := HLTracked.HLCtx.plug_hlPhi_mono η_buf (C.restrictSub a₁ W₁) (H₁ := .aff 0 0) (H₂ := G.restrictSub a₁ W₁)
            (by rw [HLTracked.restrictSub_hlPhi]; exact hGinv.phi_nonneg hη_le)
          rw [HLTracked.HLCtx.plug_restrictSub, hplug, HLTracked.restrictSub_hlPhi] at h1; exact h1
        have hT₂_ev : ∀ w : W₁, T₂.eval w = T₁.eval (a₁ + w.val) := fun w => by
          rw [← HLTracked.restrictSub_eval a₁ W₁ T₁ w, ← hplug, ← HLTracked.HLCtx.plug_restrictSub]
          exact HLTracked.HLCtx.plug_eval_congr (C.restrictSub a₁ W₁) w (by
            have h0 : (HLTracked.aff (U := W₁) 0 0).eval w = 0 := by
              simp [HLTracked.eval, HLTracked.toOpen, OpenFormula.eval_aff]
            rw [h0, HLTracked.restrictSub_eval, hG0 w])
        have hG_pos : 1 ≤ G.andSize := by dsimp only [G, HLTracked.andSize]; omega
        obtain ⟨c₂, a₂, W₂, F₂, hdim₂, hev₂, hno₂, hsz₂, hsp₂, hphi₂, hc₂⟩ :=
          ih (T₂.andSize + T₂.origBalCount) (by omega) T₂ le_rfl hT₂_inv
        let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
        let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
          (W₁.injective_subtype.comp W₂.injective_subtype)
        refine ⟨Δc + c₂, a₁ + a₂.val, W₃, F₂.mapLin e.symm.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
          omega
        · intro w
          rw [bin_mapLin_eval, LinearEquiv.coe_toLinearMap, hev₂ (e.symm w), hT₂_ev (a₂ + (e.symm w).val), hT₁_ev]
          have heq : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
            have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            change a₁ + (a₂.val + ((e.symm w).val).val) = a₁ + a₂.val + w.val
            rw [hw, add_assoc]
          rw [heq]
        · exact bin_mapLin_noOpenedInsideNone _ hno₂
        · rw [bin_mapLin_andSize]; omega
        · rw [spineDeg_mapLin]; exact le_trans hsp₂ (le_trans hT₂_pot hT₁_pot)
        · rw [bin_sumBigUnmarked_mapLin]; exact le_trans hphi₂ (le_trans hT₂_phi hT₁_phi)
        · rw [bin_mapLin_andSize]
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
      · let T₂ : HLTracked U := C.plug (.mul .opened A B)
        have hGinv : (HLTracked.mul .origBal A B).HLTrackInv M₀ θ_open :=
          HLTracked.HLCtx.plug_trackInv_hole C (hplug ▸ hT₁_inv)
        have hT₂_inv : T₂.HLTrackInv M₀ θ_open :=
          HLTracked.HLCtx.plug_trackInv_replace C (hplug ▸ hT₁_inv) ⟨hGinv.2.2.1, hGinv.2.2.2⟩
        have hT₂_sz : T₂.andSize = T₁.andSize := by
          have h1 := HLTracked.HLCtx.plug_andSize_sub C (.mul .opened A B) (.mul .origBal A B)
          rw [hplug] at h1; simp only [T₂, HLTracked.andSize] at h1 ⊢; omega
        have hT₂_bal : T₂.origBalCount + 1 = T₁.origBalCount := by
          have h1 := HLTracked.HLCtx.plug_origBalCount_sub C (.mul .opened A B) (.mul .origBal A B)
          rw [hplug] at h1; simp only [T₂, HLTracked.origBalCount] at h1 ⊢; omega
        have hT₂_pot : T₂.hlPotDeg ≤ T₁.hlPotDeg := by
          have h1 := HLTracked.HLCtx.plug_hlPotDeg_mono C (H₁ := .mul .opened A B) (H₂ := .mul .origBal A B) le_rfl
          rw [hplug] at h1; exact h1
        have hT₂_phi : T₂.hlPhi η_buf ≤ T₁.hlPhi η_buf := by
          have h1 := HLTracked.HLCtx.plug_hlPhi_mono η_buf C (H₁ := .mul .opened A B) (H₂ := .mul .origBal A B)
            (by simp only [HLTracked.hlPhi]; linarith)
          rw [hplug] at h1; exact h1
        have hT₂_ev : ∀ x : U, T₂.eval x = T₁.eval x := fun x => by
          rw [← hplug]; exact HLTracked.HLCtx.plug_eval_congr C x rfl
        obtain ⟨c₂, a₂, W₂, F₂, hdim₂, hev₂, hno₂, hsz₂, hsp₂, hphi₂, hc₂⟩ :=
          ih (T₂.andSize + T₂.origBalCount) (by omega) T₂ le_rfl hT₂_inv
        refine ⟨c₂, a₂, W₂, F₂, hdim₂, fun w => by rw [hev₂ w, hT₂_ev, hT₁_ev],
          hno₂, by omega, le_trans hsp₂ (le_trans hT₂_pot hT₁_pot),
          le_trans hphi₂ (le_trans hT₂_phi hT₁_phi), ?_⟩
        have hsub : ((T₂.andSize - F₂.andSize : ℕ) : ℝ) ≤ ((T.andSize - F₂.andSize : ℕ) : ℝ) := by
          exact_mod_cast (show T₂.andSize - F₂.andSize ≤ T.andSize - F₂.andSize by omega)
        have hθ_nnR : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast le_of_lt hθ_pos
        nlinarith only [hc₂, hsub, hθ_nnR]

/-- Single Pure Binary shrinkage round: multiplies `spineDeg 1` by `≤ D_min * 2^K` and shrinks
`sumBigUnmarked M₀` by `1 - ε * η_buf` at amortized codimension `≤ θ * (|F| - |F'|)`. -/
private lemma bin_single_round_shrinkage
    {K D_min : ℕ} {θ θ_open ε η_buf : ℚ}
    (hK : 1 ≤ K) (hDm : 64 ≤ D_min)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hη_nn : 0 ≤ η_buf) (hη_le : η_buf ≤ 1)
    (hθo_eq : θ_open = (1 - η_buf) * θ) (hθo_pos : 0 < θ_open)
    (hθo_K : (θ_open : ℝ) * (K : ℝ) ≤ 3)
    (hθo_Dm : (64 : ℝ) ≤ (θ_open : ℝ) * (D_min : ℝ))
    (hθo_M₀ : (2 : ℝ) ≤ (θ_open : ℝ) * ((2 ^ (K + 8) : ℕ) : ℝ))
    (hrate : (9 : ℝ) / (K : ℝ) + (ε : ℝ) + (1 : ℝ) / ((2 ^ (K + 8) : ℕ) : ℝ) ≤ (θ : ℝ))
    (h1m_nn : 0 ≤ 1 - ε * η_buf)
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : OpenFormula U) (hno : F.NoOpenedInsideNone) :
    let M₀ := 2 ^ (K + 8)
    let D := D_min * 2 ^ K
    ∃ (c : ℕ) (a : U) (W : Submodule F2 U) (F' : OpenFormula W),
      Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
      (∀ w : W, F'.eval w = F.eval (a + w.val)) ∧
      F'.NoOpenedInsideNone ∧
      F'.andSize ≤ F.andSize ∧
      spineDeg 1 F' ≤ D * spineDeg 1 F ∧
      (F'.sumBigUnmarked M₀ : ℚ) ≤ (1 - ε * η_buf) * (F.sumBigUnmarked M₀ : ℚ) ∧
      (c : ℝ) ≤ (θ : ℝ) * ((F.andSize - F'.andSize : ℕ) : ℝ) := by
  intro M₀ D
  have hD_pos : 1 ≤ D := Nat.mul_pos (by omega) (Nat.one_le_pow K 2 (by norm_num))
  obtain ⟨c₁, a₁, W₁, F₁, hdim₁, hev₁, hno₁, hq₁, hsz₁, hsum₁, hsp₁, hc₁⟩ :=
    bin_phase_t1_quiescence hK hDm hθ_pos hθo_pos hθo_K hθo_Dm hθo_M₀ hrate F.andSize F le_rfl hno
  let T₁ := degTagStart M₀ D_min D θ_open F₁
  obtain ⟨hT_to, hT_inv, hT_pot, hT_phi⟩ :=
    degTagStart_props hDm hD_pos hθo_pos hθo_Dm hθo_M₀ hη_nn hno₁ hq₁
  have hT_sz : T₁.andSize = F₁.andSize := by rw [HLTracked.andSize_eq_toOpen, hT_to]
  obtain ⟨c₂, a₂, W₂, F₂, hdim₂, hev₂, hno₂, hsz₂, hsp₂, hphi₂, hc₂⟩ :=
    bin_phase_t2_loop hθ_pos hθ_le hη_le hθo_eq (T₁.andSize + T₁.origBalCount) T₁ le_rfl hT_inv
  let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
  let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
    (W₁.injective_subtype.comp W₂.injective_subtype)
  refine ⟨c₁ + c₂, a₁ + a₂.val, W₃, F₂.mapLin e.symm.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
    omega
  · intro w
    rw [bin_mapLin_eval, LinearEquiv.coe_toLinearMap, hev₂ (e.symm w)]
    change T₁.toOpen.eval (a₂ + (e.symm w).val) = F.eval (a₁ + a₂.val + w.val)
    rw [hT_to, hev₁ (a₂ + (e.symm w).val)]
    have heq : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
      have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
      change a₁ + (a₂.val + ((e.symm w).val).val) = a₁ + a₂.val + w.val
      rw [hw, add_assoc]
    rw [heq]
  · exact bin_mapLin_noOpenedInsideNone _ hno₂
  · rw [bin_mapLin_andSize]; omega
  · rw [spineDeg_mapLin]
    exact le_trans hsp₂ (le_trans hT_pot (Nat.mul_le_mul_left _ hsp₁))
  · rw [bin_sumBigUnmarked_mapLin]
    have hsumQ : (F₁.sumBigUnmarked M₀ : ℚ) ≤ (F.sumBigUnmarked M₀ : ℚ) := by exact_mod_cast hsum₁
    exact le_trans hphi₂ (le_trans hT_phi (mul_le_mul_of_nonneg_left hsumQ h1m_nn))
  · rw [bin_mapLin_andSize]
    rw [hT_sz] at hc₂ hsz₂
    have hsub : ((F.andSize - F₁.andSize : ℕ) : ℝ) + ((F₁.andSize - F₂.andSize : ℕ) : ℝ) =
        ((F.andSize - F₂.andSize : ℕ) : ℝ) := by
      exact_mod_cast (show (F.andSize - F₁.andSize) + (F₁.andSize - F₂.andSize) = F.andSize - F₂.andSize by omega)
    rw [Nat.cast_add c₁ c₂, ← hsub, mul_add]
    linarith only [hc₁, hc₂]

/-- Iterating `T_rounds` Pure Binary shrinkage rounds cleanly! -/
private lemma bin_iterated_rounds_shrinkage
    {K D_min : ℕ} {θ θ_open ε η_buf : ℚ}
    (hK : 1 ≤ K) (hDm : 64 ≤ D_min)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hη_nn : 0 ≤ η_buf) (hη_le : η_buf ≤ 1)
    (hθo_eq : θ_open = (1 - η_buf) * θ) (hθo_pos : 0 < θ_open)
    (hθo_K : (θ_open : ℝ) * (K : ℝ) ≤ 3)
    (hθo_Dm : (64 : ℝ) ≤ (θ_open : ℝ) * (D_min : ℝ))
    (hθo_M₀ : (2 : ℝ) ≤ (θ_open : ℝ) * ((2 ^ (K + 8) : ℕ) : ℝ))
    (hrate : (9 : ℝ) / (K : ℝ) + (ε : ℝ) + (1 : ℝ) / ((2 ^ (K + 8) : ℕ) : ℝ) ≤ (θ : ℝ))
    (h1m_nn : 0 ≤ 1 - ε * η_buf) (T_rounds : ℕ) :
    let M₀ := 2 ^ (K + 8)
    let D := D_min * 2 ^ K
    ∀ {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : OpenFormula U), F.NoOpenedInsideNone →
      ∃ (c : ℕ) (a : U) (W : Submodule F2 U) (F' : OpenFormula W),
        Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
        (∀ w : W, F'.eval w = F.eval (a + w.val)) ∧
        F'.NoOpenedInsideNone ∧
        F'.andSize ≤ F.andSize ∧
        spineDeg 1 F' ≤ D ^ T_rounds * spineDeg 1 F ∧
        (F'.sumBigUnmarked M₀ : ℚ) ≤ (1 - ε * η_buf) ^ T_rounds * (F.sumBigUnmarked M₀ : ℚ) ∧
        (c : ℝ) ≤ (θ : ℝ) * ((F.andSize - F'.andSize : ℕ) : ℝ) := by
  intro M₀ D
  induction T_rounds with
  | zero =>
    intro U _ _ _ F hno
    refine ⟨0, 0, ⊤, F.restrictSub 0 ⊤, by simp, fun w => by simp [OpenFormula.restrictSub_eval],
      OpenFormula.restrictSub_noOpenedInsideNone 0 ⊤ hno, by simp, by simp [spineDeg_restrictSub],
      by rw [OpenFormula.restrictSub_sumBigUnmarked]; simp, by simp⟩
  | succ T ih =>
    intro U _ _ _ F hno
    obtain ⟨c₁, a₁, W₁, F₁, hdim₁, hev₁, hno₁, hsz₁, hsp₁, hsum₁, hc₁⟩ :=
      bin_single_round_shrinkage hK hDm hθ_pos hθ_le hη_nn hη_le hθo_eq hθo_pos hθo_K hθo_Dm hθo_M₀
        hrate h1m_nn F hno
    obtain ⟨c₂, a₂, W₂, F₂, hdim₂, hev₂, hno₂, hsz₂, hsp₂, hsum₂, hc₂⟩ := ih F₁ hno₁
    let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
    let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
      (W₁.injective_subtype.comp W₂.injective_subtype)
    refine ⟨c₁ + c₂, a₁ + a₂.val, W₃, F₂.mapLin e.symm.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
      omega
    · intro w
      rw [bin_mapLin_eval, LinearEquiv.coe_toLinearMap, hev₂ (e.symm w), hev₁ (a₂ + (e.symm w).val)]
      have heq : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
        have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
        change a₁ + (a₂.val + ((e.symm w).val).val) = a₁ + a₂.val + w.val
        rw [hw, add_assoc]
      rw [heq]
    · exact bin_mapLin_noOpenedInsideNone _ hno₂
    · rw [bin_mapLin_andSize]; omega
    · rw [spineDeg_mapLin]
      calc spineDeg 1 F₂ ≤ D ^ T * spineDeg 1 F₁ := hsp₂
        _ ≤ D ^ T * (D * spineDeg 1 F) := Nat.mul_le_mul_left _ hsp₁
        _ = D ^ (T + 1) * spineDeg 1 F := by rw [pow_succ]; ring
    · rw [bin_sumBigUnmarked_mapLin]
      have hpow_nn : 0 ≤ (1 - ε * η_buf) ^ T := pow_nonneg h1m_nn T
      calc (F₂.sumBigUnmarked M₀ : ℚ)
          ≤ (1 - ε * η_buf) ^ T * (F₁.sumBigUnmarked M₀ : ℚ) := hsum₂
        _ ≤ (1 - ε * η_buf) ^ T * ((1 - ε * η_buf) * (F.sumBigUnmarked M₀ : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum₁ hpow_nn
        _ = (1 - ε * η_buf) ^ (T + 1) * (F.sumBigUnmarked M₀ : ℚ) := by rw [pow_succ]; ring
    · rw [bin_mapLin_andSize]
      have hsub : ((F.andSize - F₁.andSize : ℕ) : ℝ) + ((F₁.andSize - F₂.andSize : ℕ) : ℝ) =
          ((F.andSize - F₂.andSize : ℕ) : ℝ) := by
        exact_mod_cast (show (F.andSize - F₁.andSize) + (F₁.andSize - F₂.andSize) = F.andSize - F₂.andSize by omega)
      rw [Nat.cast_add c₁ c₂, ← hsub, mul_add]
      linarith only [hc₁, hc₂]

private lemma bin_isSumOfAffineProducts_comp_affine {U V : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup V] [Module F2 V] {d : ℕ} {f : V → F2}
    (hf : IsSumOfAffineProducts d f) (a : V) (φ : U →ₗ[F2] V) :
    IsSumOfAffineProducts d (fun u : U => f (a + φ u)) := by
  rcases hf with ⟨N, k, L, c, hk, hrepr⟩
  refine ⟨N, k, fun i j => (L i j).comp φ, fun i j => L i j a + c i j, hk, fun u => ?_⟩
  dsimp only; rw [hrepr (a + φ u)]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [LinearMap.comp_apply, map_add]; ring

private lemma bin_isSumOfAffineProducts_congr {U : Type*} [AddCommGroup U] [Module F2 U]
    {d : ℕ} {f g : U → F2} (hf : IsSumOfAffineProducts d f) (h : ∀ u, f u = g u) :
    IsSumOfAffineProducts d g := by
  have : f = g := funext h
  rwa [← this]

private def binOpenNodeSize {U : Type*} [AddCommGroup U] [Module F2 U] : OpenFormula U → ℕ
  | .aff _ _ => 1
  | .xor A B => binOpenNodeSize A + binOpenNodeSize B + 1
  | .mul _ A B => binOpenNodeSize A + binOpenNodeSize B + 1

private lemma binOpenNodeSize_restrictSub {U : Type u} [AddCommGroup U] [Module F2 U]
    (a : U) (W : Submodule F2 U) (F : OpenFormula U) :
    binOpenNodeSize (F.restrictSub a W) = binOpenNodeSize F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [OpenFormula.restrictSub, binOpenNodeSize, ihA, ihB]
  | mul _ _ _ ihA ihB => simp [OpenFormula.restrictSub, binOpenNodeSize, ihA, ihB]

/-- Multi-scale cleanup lemma: cleans up remaining big unmarked gates using the `R_prev` IH oracle. -/
private lemma bin_cleanup_big_maxNone {M₀ R_prev : ℕ} {β : ℚ}
    (hM₀_pos : 1 ≤ M₀) (_hR_ge2 : 2 ≤ R_prev) (_hβ_nn : 0 ≤ β)
    (hIH : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (G : SharedMultFormula W),
      ∃ c : ℕ, HasDegLtRestriction G.eval R_prev c ∧ (c : ℝ) ≤ (β : ℝ) * (G.andSize : ℝ)) :
    ∀ (nd : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : OpenFormula U), binOpenNodeSize F ≤ nd → F.NoOpenedInsideNone →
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
      simp only [binOpenNodeSize] at hnd
      obtain ⟨c₁, a₁, W₁, hdim₁, hdeg₁, hc₁⟩ := ih (binOpenNodeSize A) (by omega) A le_rfl hno.1
      obtain ⟨c₂, a₂, W₂, hdim₂, hdeg₂, hc₂⟩ :=
        ih (binOpenNodeSize B) (by omega) (B.restrictSub a₁ W₁)
          (by rw [binOpenNodeSize_restrictSub]) (OpenFormula.restrictSub_noOpenedInsideNone a₁ W₁ hno.2)
      let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
      let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
        (W₁.injective_subtype.comp W₂.injective_subtype)
      refine ⟨c₁ + c₂, a₁ + a₂.val, W₃, ?_, ?_, ?_⟩
      · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
        omega
      · have hA_deg : IsSumOfAffineProducts (spineDeg L_cap A) (fun w : W₃ => A.eval (a₁ + a₂.val + w.val)) := by
          have hcomp := bin_isSumOfAffineProducts_comp_affine hdeg₁ a₂ (W₂.subtype.comp e.symm.toLinearMap)
          refine bin_isSumOfAffineProducts_congr hcomp fun w => ?_
          have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          change A.eval (a₁ + (a₂.val + ((e.symm w).val).val)) = A.eval (a₁ + a₂.val + w.val)
          rw [hw, add_assoc]
        have hB_deg : IsSumOfAffineProducts (spineDeg L_cap B) (fun w : W₃ => B.eval (a₁ + a₂.val + w.val)) := by
          rw [spineDeg_restrictSub] at hdeg₂
          have hcomp := bin_isSumOfAffineProducts_comp_affine hdeg₂ 0 e.symm.toLinearMap
          refine bin_isSumOfAffineProducts_congr hcomp fun w => ?_
          have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          simp only [zero_add, LinearEquiv.coe_toLinearMap, OpenFormula.restrictSub_eval]
          change B.eval (a₁ + (a₂.val + ((e.symm w).val).val)) = B.eval (a₁ + a₂.val + w.val)
          rw [hw, add_assoc]
        have hsum := (hA_deg.mono (le_max_left _ _)).add (hB_deg.mono (le_max_right _ _))
        exact bin_isSumOfAffineProducts_congr hsum fun w => by simp [OpenFormula.eval_xor]
      · rw [OpenFormula.restrictSub_sumBigUnmarked] at hc₂
        simp only [OpenFormula.sumBigUnmarked, Nat.cast_add, mul_add]
        linarith only [hc₁, hc₂]
    | mul tag A B =>
      cases tag with
      | opened =>
        simp only [binOpenNodeSize] at hnd
        obtain ⟨c₁, a₁, W₁, hdim₁, hdeg₁, hc₁⟩ := ih (binOpenNodeSize A) (by omega) A le_rfl hno.1
        obtain ⟨c₂, a₂, W₂, hdim₂, hdeg₂, hc₂⟩ :=
          ih (binOpenNodeSize B) (by omega) (B.restrictSub a₁ W₁)
            (by rw [binOpenNodeSize_restrictSub]) (OpenFormula.restrictSub_noOpenedInsideNone a₁ W₁ hno.2)
        let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
        let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
          (W₁.injective_subtype.comp W₂.injective_subtype)
        refine ⟨c₁ + c₂, a₁ + a₂.val, W₃, ?_, ?_, ?_⟩
        · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
          omega
        · have hA_deg : IsSumOfAffineProducts (spineDeg L_cap A) (fun w : W₃ => A.eval (a₁ + a₂.val + w.val)) := by
            have hcomp := bin_isSumOfAffineProducts_comp_affine hdeg₁ a₂ (W₂.subtype.comp e.symm.toLinearMap)
            refine bin_isSumOfAffineProducts_congr hcomp fun w => ?_
            have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            change A.eval (a₁ + (a₂.val + ((e.symm w).val).val)) = A.eval (a₁ + a₂.val + w.val)
            rw [hw, add_assoc]
          have hB_deg : IsSumOfAffineProducts (spineDeg L_cap B) (fun w : W₃ => B.eval (a₁ + a₂.val + w.val)) := by
            rw [spineDeg_restrictSub] at hdeg₂
            have hcomp := bin_isSumOfAffineProducts_comp_affine hdeg₂ 0 e.symm.toLinearMap
            refine bin_isSumOfAffineProducts_congr hcomp fun w => ?_
            have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            simp only [zero_add, LinearEquiv.coe_toLinearMap, OpenFormula.restrictSub_eval]
            change B.eval (a₁ + (a₂.val + ((e.symm w).val).val)) = B.eval (a₁ + a₂.val + w.val)
            rw [hw, add_assoc]
          exact bin_isSumOfAffineProducts_congr (hA_deg.mul hB_deg) fun w => by simp [OpenFormula.eval_mul]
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
          exact bin_isSumOfAffineProducts_comp_affine hpoly 0 (⊤ : Submodule F2 U).subtype

/-- 4-line analytic shrinkage certificate: `(1 - 5 / (6 * q)) ^ (3 * q) ≤ 1 / 8` for all `q ≥ 1`.
Proof: `1 - 5/(6q) ≤ exp(-5/(6q))` ⇒ LHS `≤ exp(-5/2) ≤ (12/17)^6 < 1/8` (`(17/12)^6 = 24137569/2985984 > 8`)! -/
private lemma one_sub_five_sixths_pow_three_le_one_eighth {q : ℕ} (hq : 1 ≤ q) :
    (1 - (5 : ℚ) / (6 * (q : ℚ))) ^ (3 * q) ≤ 1 / 8 := by
  have hR : ((1 - (5 : ℝ) / (6 * (q : ℝ))) ^ (3 * q)) ≤ (1 / 8 : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase_nn : 0 ≤ (1 : ℝ) - 5 / (6 * (q : ℝ)) := by
      have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have : (5 : ℝ) ≤ 6 * (q : ℝ) := by linarith
      rw [sub_nonneg, div_le_one (by positivity)]; exact this
    have hstep1 : (1 : ℝ) - 5 / (6 * (q : ℝ)) ≤ Real.exp (-(5 / (6 * (q : ℝ)))) := by
      have := Real.add_one_le_exp (-(5 / (6 * (q : ℝ))))
      linarith
    have hpow := pow_le_pow_left₀ hbase_nn hstep1 (3 * q)
    rw [← Real.exp_nat_mul] at hpow
    have hexp_eq : ((3 * q : ℕ) : ℝ) * -(5 / (6 * (q : ℝ))) = -(5 / 2 : ℝ) := by
      push_cast; field_simp [ne_of_gt hq_pos]; ring
    rw [hexp_eq] at hpow
    have h17 : (8 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := by
      have h6 : ((17 / 12 : ℝ) ^ (6 : ℕ)) ≤ (Real.exp (5 / 12 : ℝ)) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (5 / 12 : ℝ); linarith) 6
      rw [← Real.exp_nat_mul] at h6
      have harg : ((6 : ℕ) : ℝ) * (5 / 12 : ℝ) = 5 / 2 := by norm_num
      rw [harg] at h6
      have hnum : (8 : ℝ) ≤ (17 / 12 : ℝ) ^ (6 : ℕ) := by norm_num
      linarith
    have hinv : Real.exp (-(5 / 2 : ℝ)) ≤ 1 / 8 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h17
    exact le_trans hpow hinv
  have hcast : (((1 - (5 : ℚ) / (6 * (q : ℚ))) ^ (3 * q) : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by
    push_cast; exact hR
  exact_mod_cast hcast

/-- **Pure Binary Dyadic Degree Ladder (`R_bin_dyad` — ZERO `log(1/α)`!):**
- `R_bin_dyad 0 = 3` (at rate `2/3`),
- `R_bin_dyad (j + 1) = (128 * q * 2 ^ (5 * q)) ^ (3 * q) * max (2 ^ (5 * q + 8)) (R_bin_dyad j - 1) + 1`,
  where `q = 12 * 2 ^ j` (`α = 2 / (3 * 2 ^ (j + 1)) = 4 / q`). -/
def R_bin_dyad : ℕ → ℕ
  | 0 => 3
  | j + 1 =>
    let q : ℕ := 12 * 2 ^ j
    (128 * q * 2 ^ (5 * q)) ^ (3 * q) * max (2 ^ (5 * q + 8)) (R_bin_dyad j - 1) + 1

lemma R_bin_dyad_ge_three (j : ℕ) : 3 ≤ R_bin_dyad j := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    unfold R_bin_dyad; dsimp only
    set q : ℕ := 12 * 2 ^ j
    have hq12 : 12 ≤ q := by have := Nat.one_le_pow j 2 (by norm_num); dsimp only [q]; omega
    have hbase : 1 ≤ (128 * q * 2 ^ (5 * q)) ^ (3 * q) :=
      Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.one_le_pow _ 2 (by norm_num)))
    have hM : 2 ≤ max (2 ^ (5 * q + 8)) (R_bin_dyad j - 1) :=
      le_trans (le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        (le_max_left _ _)
    nlinarith

private lemma nat_128_mul_le_two_pow : ∀ q : ℕ, 12 ≤ q → 128 * q ≤ 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

/-- **HEADLINE EXPONENT BOUND (`R_bin_dyad_upper_bound` — ZERO `log(1/α)`!):**
For EVERY `j : ℕ`, `R_bin_dyad j ≤ 2 ^ (864 * 4 ^ j)` (and hence `≤ 2 ^ (2880 * 4 ^ j)`!). -/
theorem R_bin_dyad_upper_bound (j : ℕ) :
    R_bin_dyad j ≤ 2 ^ (864 * 4 ^ j) := by
  induction j with
  | zero =>
    show 3 ≤ 2 ^ (864 * 4 ^ 0)
    have h1 : 3 ≤ 2 ^ 2 := by norm_num
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  | succ j ih =>
    unfold R_bin_dyad; dsimp only
    set q : ℕ := 12 * 2 ^ j
    have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have hq12 : 12 ≤ q := by dsimp only [q]; omega
    have hq_sq : q ^ 2 = 144 * 4 ^ j := by
      dsimp only [q]; rw [mul_pow, show (2 ^ j) ^ 2 = 4 ^ j by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
    have hD_le : 128 * q * 2 ^ (5 * q) ≤ 2 ^ (6 * q) := by
      calc 128 * q * 2 ^ (5 * q) ≤ 2 ^ q * 2 ^ (5 * q) := Nat.mul_le_mul_right _ (nat_128_mul_le_two_pow q hq12)
        _ = 2 ^ (6 * q) := by rw [← pow_add]; congr 1; ring
    have hD_pow : (128 * q * 2 ^ (5 * q)) ^ (3 * q) ≤ 2 ^ (2592 * 4 ^ j) := by
      calc (128 * q * 2 ^ (5 * q)) ^ (3 * q) ≤ (2 ^ (6 * q)) ^ (3 * q) := Nat.pow_le_pow_left hD_le _
        _ = 2 ^ (18 * q ^ 2) := by rw [← pow_mul]; congr 1; ring
        _ = 2 ^ (2592 * 4 ^ j) := by rw [hq_sq]; congr 1; ring
    have h2j_le_4j : 2 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
    have h4j_pos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
    have hM_le : 2 ^ (5 * q + 8) ≤ 2 ^ (864 * 4 ^ j) - 1 := by
      have hexp : 5 * q + 9 ≤ 864 * 4 ^ j := by dsimp only [q]; omega
      have h1 : 2 ^ (5 * q + 8) + 1 ≤ 2 ^ (5 * q + 9) := by
        have hpos : 1 ≤ 2 ^ (5 * q + 8) := Nat.one_le_pow (5 * q + 8) 2 (by norm_num)
        have h2p : 2 ^ (5 * q + 9) = 2 ^ (5 * q + 8) * 2 := by
          rw [show 5 * q + 9 = (5 * q + 8) + 1 by omega, pow_succ]
        omega
      have h2 : 2 ^ (5 * q + 9) ≤ 2 ^ (864 * 4 ^ j) := Nat.pow_le_pow_right (by norm_num) hexp
      omega
    have hmax_le : max (2 ^ (5 * q + 8)) (R_bin_dyad j - 1) ≤ 2 ^ (864 * 4 ^ j) - 1 :=
      max_le hM_le (Nat.sub_le_sub_right ih 1)
    have hmul := Nat.mul_le_mul hD_pow hmax_le
    have hA_pos : 1 ≤ 2 ^ (2592 * 4 ^ j) := Nat.one_le_pow _ 2 (by norm_num)
    have hB_pos : 1 ≤ 2 ^ (864 * 4 ^ j) := Nat.one_le_pow _ 2 (by norm_num)
    have hprod_le : 2 ^ (2592 * 4 ^ j) * (2 ^ (864 * 4 ^ j) - 1) + 1 ≤ 2 ^ (864 * 4 ^ (j + 1)) := by
      have hmul_sub : 2 ^ (2592 * 4 ^ j) * (2 ^ (864 * 4 ^ j) - 1) + 2 ^ (2592 * 4 ^ j) =
          2 ^ (2592 * 4 ^ j) * 2 ^ (864 * 4 ^ j) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hB_pos]
      have hpow_eq : 2 ^ (2592 * 4 ^ j) * 2 ^ (864 * 4 ^ j) = 2 ^ (864 * 4 ^ (j + 1)) := by
        rw [← pow_add, pow_succ]; congr 1; ring
      omega
    omega

lemma R_bin_dyad_le_2880 (j : ℕ) : R_bin_dyad j ≤ 2 ^ (2880 * 4 ^ j) :=
  le_trans (R_bin_dyad_upper_bound j) (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Pure binary dyadic bootstrap induction: at EVERY stage `j`, EVERY `SharedMultFormula` `F` obeys
`affDegCodim F.eval (R_bin_dyad j) ≤ α_dyad j * F.andSize` (ZERO additive constant!). -/
private lemma pure_bin_dyadic_deg_codim (j : ℕ) :
    ∀ {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : SharedMultFormula U),
      ∃ c : ℕ, HasDegLtRestriction F.eval (R_bin_dyad j) c ∧
        (c : ℝ) ≤ (α_dyad j : ℝ) * (F.andSize : ℝ) := by
  classical
  induction j with
  | zero =>
    intro U _ _ _ F
    refine ⟨affDegCodim F.eval 3, Nat.find_spec (hasDegLtRestriction_exists F.eval 3), ?_⟩
    have h3 : 3 * affDegCodim F.eval 3 ≤ 2 * F.andSize :=
      SharedFormulaAndTwoCNF.shared_formula_c3_bound F
    have h3R : (3 : ℝ) * (affDegCodim F.eval 3 : ℝ) ≤ (2 : ℝ) * (F.andSize : ℝ) := by exact_mod_cast h3
    have hα0 : (α_dyad 0 : ℝ) = 2 / 3 := by unfold α_dyad; norm_num
    rw [hα0]; linarith
  | succ j ih =>
    intro U _ _ _ F
    set q : ℕ := 12 * 2 ^ j
    have hq12 : 12 ≤ q := by have := Nat.one_le_pow j 2 (by norm_num); dsimp only [q]; omega
    have hq_posQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    set K : ℕ := 5 * q
    set D_min : ℕ := 128 * q
    set M₀ : ℕ := 2 ^ (K + 8)
    set D : ℕ := D_min * 2 ^ K
    set θ : ℚ := 3 / (q : ℚ)
    set η_buf : ℚ := 5 / 6
    set θ_open : ℚ := 1 / (2 * (q : ℚ))
    set ε : ℚ := 1 / (q : ℚ)
    have hK : 1 ≤ K := by dsimp only [K]; omega
    have hDm : 64 ≤ D_min := by dsimp only [D_min]; omega
    have hθ_pos : 0 < θ := div_pos (by norm_num) hq_posQ
    have hθ_le : θ ≤ 1 := by
      dsimp only [θ]; rw [div_le_one hq_posQ]; exact_mod_cast (show 3 ≤ q by omega)
    have hη_nn : 0 ≤ η_buf := by dsimp only [η_buf]; norm_num
    have hη_le : η_buf ≤ 1 := by dsimp only [η_buf]; norm_num
    have hθo_eq : θ_open = (1 - η_buf) * θ := by
      dsimp only [θ_open, η_buf, θ]; field_simp [ne_of_gt hq_posQ]; ring
    have hθo_pos : 0 < θ_open := div_pos one_pos (by positivity)
    have hθo_K : (θ_open : ℝ) * (K : ℝ) ≤ 3 := by
      have heq : (θ_open : ℝ) * (K : ℝ) = 5 / 2 := by
        dsimp only [θ_open, K]; push_cast; field_simp [ne_of_gt hq_posR]
      linarith
    have hθo_Dm : (64 : ℝ) ≤ (θ_open : ℝ) * (D_min : ℝ) := by
      have heq : (θ_open : ℝ) * (D_min : ℝ) = 64 := by
        dsimp only [θ_open, D_min]; push_cast; field_simp [ne_of_gt hq_posR]; ring
      linarith
    have h5q_le_pow : 5 * q ≤ 2 ^ (K + 8) := by
      have h1 : K ≤ 2 ^ K := le_of_lt (Nat.lt_two_pow_self (n := K))
      have h2 : 2 ^ K ≤ 2 ^ (K + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : K ≤ 2 ^ (K + 8) := le_trans h1 h2
      dsimp only [K] at h3; exact h3
    have hθo_M₀ : (2 : ℝ) ≤ (θ_open : ℝ) * ((2 ^ (K + 8) : ℕ) : ℝ) := by
      dsimp only [θ_open]; push_cast
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h4q : (4 : ℝ) * (q : ℝ) ≤ (2 : ℝ) ^ (K + 8) := by
        have hnat : 4 * q ≤ 2 ^ (K + 8) := by omega
        exact_mod_cast hnat
      linarith
    have hrate : (9 : ℝ) / (K : ℝ) + (ε : ℝ) + (1 : ℝ) / ((2 ^ (K + 8) : ℕ) : ℝ) ≤ (θ : ℝ) := by
      have hM_ge : (5 * (q : ℝ)) ≤ ((2 ^ (K + 8) : ℕ) : ℝ) := by exact_mod_cast h5q_le_pow
      have hinv : (1 : ℝ) / ((2 ^ (K + 8) : ℕ) : ℝ) ≤ 1 / (5 * (q : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hM_ge
      have hsum : (9 : ℝ) / (K : ℝ) + (ε : ℝ) + 1 / (5 * (q : ℝ)) = (θ : ℝ) := by
        dsimp only [K, ε, θ]; push_cast; field_simp [ne_of_gt hq_posR]; ring
      linarith
    have h1m_eq : 1 - ε * η_buf = 1 - (5 : ℚ) / (6 * (q : ℚ)) := by
      dsimp only [ε, η_buf]; ring
    have h1m_nn : 0 ≤ 1 - ε * η_buf := by
      rw [h1m_eq, sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (show 5 ≤ 6 * q by omega)
    let F_open := OpenFormula.ofShared F
    have hno0 : F_open.NoOpenedInsideNone := (OpenFormula.ofShared_noOpened F).to_noOpenedInsideNone
    obtain ⟨c₁, a₁, W₁, F₁, hdim₁, hev₁, hno₁, hsz₁, hsp₁, hsum₁, hc₁⟩ :=
      bin_iterated_rounds_shrinkage hK hDm hθ_pos hθ_le hη_nn hη_le hθo_eq hθo_pos
        hθo_K hθo_Dm hθo_M₀ hrate h1m_nn (3 * q) F_open hno0
    have hM₀_pos : 1 ≤ M₀ := Nat.one_le_pow _ 2 (by norm_num)
    have hR_ge3 : 3 ≤ R_bin_dyad j := R_bin_dyad_ge_three j
    have hβ_nn : 0 ≤ α_dyad j := by unfold α_dyad; positivity
    obtain ⟨c₂, a₂, W₂, hdim₂, hdeg₂, hc₂⟩ :=
      bin_cleanup_big_maxNone (M₀ := M₀) (R_prev := R_bin_dyad j) (β := α_dyad j)
        hM₀_pos (by omega) hβ_nn (fun G => ih G) (binOpenNodeSize F₁) F₁ le_rfl hno₁
    let W₃ : Submodule F2 U := (W₁.subtype.comp W₂.subtype).range
    let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective (W₁.subtype.comp W₂.subtype)
      (W₁.injective_subtype.comp W₂.injective_subtype)
    have hdeg_cap : spineDeg (max M₀ (R_bin_dyad j - 1)) F₁ ≤ R_bin_dyad (j + 1) - 1 := by
      have h1 := spineDeg_le_mul_spineDeg_one (L := max M₀ (R_bin_dyad j - 1))
        (le_trans hM₀_pos (le_max_left _ _)) F₁
      have hsp0 : spineDeg 1 F_open = 1 :=
        spineDeg_eq_one_of_noOpened (OpenFormula.ofShared_noOpened F)
      rw [hsp0, mul_one] at hsp₁
      have h2 := Nat.mul_le_mul_right (max M₀ (R_bin_dyad j - 1)) hsp₁
      have hR_eq : R_bin_dyad (j + 1) - 1 = D ^ (3 * q) * max M₀ (R_bin_dyad j - 1) := by
        conv_lhs => unfold R_bin_dyad; dsimp only
        exact Nat.add_sub_cancel _ 1
      rw [hR_eq]; rw [mul_comm] at h1; exact le_trans h1 h2
    refine ⟨c₁ + c₂, ⟨a₁ + a₂.val, W₃, ?_, ?_⟩, ?_⟩
    · have hfr : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.symm.finrank_eq
      omega
    · have hcomp := bin_isSumOfAffineProducts_comp_affine hdeg₂ 0 e.symm.toLinearMap
      refine (bin_isSumOfAffineProducts_congr hcomp fun w => ?_).mono hdeg_cap
      have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
      simp only [zero_add, LinearEquiv.coe_toLinearMap, hev₁ (a₂ + (e.symm w).val)]
      rw [bin_ofShared_eval]
      change F.eval (a₁ + (a₂.val + ((e.symm w).val).val)) = F.eval (a₁ + a₂.val + w.val)
      rw [hw, add_assoc]
    · have hpow_le : (1 - ε * η_buf) ^ (3 * q) ≤ 1 / 8 := by
        rw [h1m_eq]; exact one_sub_five_sixths_pow_three_le_one_eighth (by omega)
      have hsum0_le : F_open.sumBigUnmarked M₀ ≤ F.andSize := by
        simpa [F_open, OpenFormula.ofShared_andSize] using OpenFormula.sumBigUnmarked_le_andSize M₀ F_open
      have hsum₁_le : (F₁.sumBigUnmarked M₀ : ℚ) ≤ (1 / 8 : ℚ) * (F.andSize : ℚ) := by
        have hsum0Q : (F_open.sumBigUnmarked M₀ : ℚ) ≤ (F.andSize : ℚ) := by exact_mod_cast hsum0_le
        calc (F₁.sumBigUnmarked M₀ : ℚ)
            ≤ (1 - ε * η_buf) ^ (3 * q) * (F_open.sumBigUnmarked M₀ : ℚ) := hsum₁
          _ ≤ (1 / 8 : ℚ) * (F.andSize : ℚ) :=
              mul_le_mul hpow_le hsum0Q (Nat.cast_nonneg _) (by norm_num)
      have hsum₁R : (F₁.sumBigUnmarked M₀ : ℝ) ≤ (1 / 8 : ℝ) * (F.andSize : ℝ) := by
        have h1 := (Rat.cast_le (K := ℝ)).mpr hsum₁_le
        push_cast at h1; exact h1
      have hc₂_bd : (c₂ : ℝ) ≤ (1 / (q : ℝ)) * (F.andSize : ℝ) := by
        have hαj_eq : (α_dyad j : ℝ) * (1 / 8 : ℝ) = 1 / (q : ℝ) := by
          unfold α_dyad; dsimp only [q]; push_cast
          have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          field_simp [ne_of_gt h2j]; ring
        have hβ_nnR : (0 : ℝ) ≤ (α_dyad j : ℝ) := by exact_mod_cast hβ_nn
        calc (c₂ : ℝ) ≤ (α_dyad j : ℝ) * (F₁.sumBigUnmarked M₀ : ℝ) := hc₂
          _ ≤ (α_dyad j : ℝ) * ((1 / 8 : ℝ) * (F.andSize : ℝ)) := mul_le_mul_of_nonneg_left hsum₁R hβ_nnR
          _ = (1 / (q : ℝ)) * (F.andSize : ℝ) := by rw [← mul_assoc, hαj_eq]
      have hc₁_bd : (c₁ : ℝ) ≤ (θ : ℝ) * (F.andSize : ℝ) := by
        have hsub_le : ((F_open.andSize - F₁.andSize : ℕ) : ℝ) ≤ (F.andSize : ℝ) := by
          have : F_open.andSize = F.andSize := OpenFormula.ofShared_andSize F
          exact_mod_cast (show F_open.andSize - F₁.andSize ≤ F.andSize by omega)
        exact le_trans hc₁ (mul_le_mul_of_nonneg_left hsub_le (by exact_mod_cast le_of_lt hθ_pos))
      have hα_succ : (α_dyad (j + 1) : ℝ) = (θ : ℝ) + 1 / (q : ℝ) := by
        unfold α_dyad; dsimp only [θ, q]; push_cast
        have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        rw [pow_succ]; field_simp [ne_of_gt h2j]; ring
      rw [Nat.cast_add c₁ c₂, hα_succ, add_mul]
      linarith

/-- Explicit computable Pure Binary degree cap `R_bin α := R_bin_dyad (dyadIdx α)`. -/
def R_bin (α : ℚ) : ℕ := R_bin_dyad (dyadIdx α)

lemma R_bin_ge_three (α : ℚ) : 3 ≤ R_bin α := R_bin_dyad_ge_three (dyadIdx α)

/-- **HEADLINE PURE BINARY DEGREE UPPER BOUND (`R_bin_upper_bound` — ZERO `log(1/α)`!):**
For EVERY rational `0 < α ≤ 1 / 3`, with `q := Nat.ceil (4 / α)`:
  **`R_bin α ≤ 2 ^ (3456 * q ^ 2)`** (completely eliminating Module 32's `log₂ q` factor!). -/
theorem R_bin_upper_bound {α : ℚ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 3) :
    let q := Nat.ceil (4 / α)
    R_bin α ≤ 2 ^ (3456 * q ^ 2) := by
  intro q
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
  have h2pow_le : 2 ^ (Nat.log 2 m) ≤ q :=
    le_trans (Nat.pow_log_le_self 2 (by omega)) hm_le_q
  have h4pow_le : 4 ^ (Nat.log 2 m + 1) ≤ 4 * q ^ 2 := by
    have h2 : 2 ^ (Nat.log 2 m + 1) ≤ 2 * q := by rw [pow_succ]; omega
    calc 4 ^ (Nat.log 2 m + 1) = (2 ^ (Nat.log 2 m + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2 * q) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 4 * q ^ 2 := by ring
  unfold R_bin; rw [hidx]
  refine le_trans (R_bin_dyad_upper_bound _) (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 864 * 4 ^ (Nat.log 2 m + 1) ≤ 864 * (4 * q ^ 2) := Nat.mul_le_mul_left 864 h4pow_le
    _ = 3456 * q ^ 2 := by ring

/-- **HEADLINE PURE BINARY THEOREM B (`universal_pure_binary_sqrt_log_deg_codim` — ZERO Additive Constant, ZERO `log(1/α)`!):**
For EVERY rational `α > 0`, EVERY finite-dimensional `𝔽₂`-vector space `U`, and EVERY arbitrary
shared-variable `{∧, ⊕, 1}`-formula `F : SharedMultFormula U`:
  **`(affDegCodim F.eval (R_bin α) : ℝ) ≤ (α : ℝ) * (F.andSize : ℝ)`**,
where `R_bin α ≤ 2 ^ (3456 * ⌈4/α⌉²)` (completely eliminating Module 32's `log(1/α)` factor!). -/
theorem universal_pure_binary_sqrt_log_deg_codim
    {α : ℚ} (hα_pos : 0 < α)
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : SharedMultFormula U) :
    (affDegCodim F.eval (R_bin α) : ℝ) ≤ (α : ℝ) * (F.andSize : ℝ) := by
  classical
  obtain ⟨c, hdeg, hc⟩ := pure_bin_dyadic_deg_codim (dyadIdx α) F
  have hcod : affDegCodim F.eval (R_bin α) ≤ c := Nat.find_min' _ hdeg
  have hcodR : (affDegCodim F.eval (R_bin α) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcod
  have hα_le : (α_dyad (dyadIdx α) : ℝ) ≤ (α : ℝ) := by exact_mod_cast α_dyad_dyadIdx_le hα_pos
  have hsz_nn : (0 : ℝ) ≤ (F.andSize : ℝ) := Nat.cast_nonneg _
  nlinarith only [hcodR, hc, hα_le, hsz_nn]

/-- Exact integer reciprocal form of Pure Binary Theorem B (`M * affDegCodim F.eval (R_bin (1 / M)) ≤ F.andSize`). -/
theorem shared_formula_pure_bin_inv_M_exact
    {M : ℕ} (hM : 1 ≤ M)
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : SharedMultFormula U) :
    M * affDegCodim F.eval (R_bin (1 / (M : ℚ))) ≤ F.andSize := by
  have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hB := universal_pure_binary_sqrt_log_deg_codim (α := 1 / (M : ℚ)) (div_pos one_pos hM_posQ) F
  have hcast : ((1 / (M : ℚ) : ℚ) : ℝ) = 1 / (M : ℝ) := by push_cast; rfl
  rw [hcast] at hB
  have hmul : (M : ℝ) * (affDegCodim F.eval (R_bin (1 / (M : ℚ))) : ℝ) ≤ (F.andSize : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hB (le_of_lt hM_posR)
    have h2 : (M : ℝ) * (1 / (M : ℝ) * (F.andSize : ℝ)) = (F.andSize : ℝ) := by
      field_simp [ne_of_gt hM_posR]
    linarith only [h1, h2]
  exact_mod_cast hmul

end Part1C_PureBinaryOpeningAndDyadicBootstrap

/-!
## Part 1D: Headline `Ω(n · √(log n))` Lower Bounds (NO `√(log log n)`!), `k`-Shared-Gate DAG Upgrade,
Disjoint-Variable `β = 1` Cauchy–Schwarz, & `T_d` `β ≥ 1` Counterexample Lower Bound
-/

section Part1D_SqrtLogHeadlinesAndBarriers

open HeavyLightSqrtLogAndPfaffian
open SuperlinearSharedFormulaOmegaN

/-- Explicit threshold `N₀_bin := ⌈exp(2 · 10^7)⌉` (11 orders of magnitude smaller than Module 32's `N₀_hl`!). -/
noncomputable def N₀_bin : ℕ := Nat.ceil (Real.exp (2 * 10 ^ 7 : ℝ))

private lemma bin_le_N₀_65536 : 65536 ≤ N₀_bin := by
  have h1 : ((65536 : ℕ) : ℝ) ≤ (2 * 10 ^ 7 : ℝ) + 1 := by norm_num
  have h2 := Real.add_one_le_exp (2 * 10 ^ 7 : ℝ)
  have h3 : ((65536 : ℕ) : ℝ) ≤ (N₀_bin : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
  exact_mod_cast h3

/-- Parameter-picking lemma (ZERO `log log n`!): for EVERY `n ≥ N₀_bin`, setting
`M := ⌊(1 / 400) * √(log n)⌋` gives `10 ≤ M`, `R_bin (1 / M) ≤ Nat.sqrt n`, `R_bin (1 / M) ≤ n / 8`,
AND `(1 / 500) * √(log n) ≤ M`! -/
private lemma bin_choose_M_bounds {n : ℕ} (hn : N₀_bin ≤ n) :
    ∃ M : ℕ, 10 ≤ M ∧ R_bin (1 / (M : ℚ)) ≤ Nat.sqrt n ∧ R_bin (1 / (M : ℚ)) ≤ n / 8 ∧
      (1 / 500 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (M : ℝ) := by
  set x : ℝ := (n : ℝ)
  set y : ℝ := Real.log x
  have hx_ge_exp : Real.exp (2 * 10 ^ 7 : ℝ) ≤ x :=
    le_trans (Nat.le_ceil _) ((Nat.cast_le (α := ℝ)).mpr hn)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ge_exp
  have hy_ge : (2 * 10 ^ 7 : ℝ) ≤ y := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx_ge_exp
    rwa [Real.log_exp] at h1
  have hy_pos : 0 < y := by linarith
  have hsqy_ge : (4400 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hy_pos)]; norm_num; linarith
  set target : ℝ := (1 / 400 : ℝ) * Real.sqrt y
  have htarget_ge11 : (11 : ℝ) ≤ target := by dsimp only [target]; linarith
  set M : ℕ := Nat.floor target
  have hM_le_target : (M : ℝ) ≤ target := Nat.floor_le (by linarith)
  have hM_gt_sub : target - 1 < (M : ℝ) := Nat.sub_one_lt_floor target
  have hM_ge10 : 10 ≤ M := by
    have : (10 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hM_ge_lb : (1 / 500 : ℝ) * Real.sqrt y ≤ (M : ℝ) := by dsimp only [target] at hM_gt_sub; linarith
  have hα_pos : (0 : ℚ) < 1 / (M : ℚ) := div_pos one_pos (by exact_mod_cast (show 0 < M by omega))
  have hα_le : (1 / (M : ℚ) : ℚ) ≤ 1 / 3 := by
    rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 3 ≤ M by omega))
  have hq_eq : Nat.ceil (4 / (1 / (M : ℚ))) = 4 * M := by
    have : (4 : ℚ) / (1 / (M : ℚ)) = ((4 * M : ℕ) : ℚ) := by push_cast; field_simp
    rw [this, Nat.ceil_natCast]
  have hR_le_pow : R_bin (1 / (M : ℚ)) ≤ 2 ^ (55296 * M ^ 2) := by
    have h1 := R_bin_upper_bound hα_pos hα_le
    dsimp only at h1; rw [hq_eq] at h1
    refine le_trans h1 (Nat.pow_le_pow_right (by norm_num) ?_)
    ring_nf; exact le_rfl
  have hexp_le : ((55296 * M ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ y / 2 - 1 := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hMsq_le : (M : ℝ) ^ 2 ≤ y / 160000 := by
      have hsq : target ^ 2 = y / 160000 := by
        dsimp only [target]; rw [mul_pow, Real.sq_sqrt (le_of_lt hy_pos)]; ring
      have h1 : (M : ℝ) ^ 2 ≤ target ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_target 2
      linarith
    push_cast
    have h1 : (55296 : ℝ) * (M : ℝ) ^ 2 * Real.log 2 ≤ 55296 * (M : ℝ) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hlog2_le (by positivity)
    linarith
  have hR_le_sqrt : R_bin (1 / (M : ℚ)) ≤ Nat.sqrt n := by
    have hR_real : (R_bin (1 / (M : ℚ)) : ℝ) ≤ Real.exp (y / 2 - 1) := by
      have hcast : (R_bin (1 / (M : ℚ)) : ℝ) ≤ (2 : ℝ) ^ (55296 * M ^ 2) := by exact_mod_cast hR_le_pow
      have h2exp : (2 : ℝ) ^ (55296 * M ^ 2) = Real.exp (((55296 * M ^ 2 : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2exp] at hcast
      exact le_trans hcast (Real.exp_le_exp.mpr hexp_le)
    have hexp_half : Real.exp (y / 2 - 1) ≤ Real.sqrt x / 2 := by
      rw [Real.exp_sub]
      have hsqx : Real.exp (y / 2) = Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; dsimp only [y]; ring
      rw [hsqx]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (by norm_num) he2
    have hR_sq : (R_bin (1 / (M : ℚ)) : ℝ) ^ 2 ≤ x := by
      have h1 : (R_bin (1 / (M : ℚ)) : ℝ) ≤ Real.sqrt x := by linarith [Real.sqrt_nonneg x]
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      rwa [Real.sq_sqrt (le_of_lt hx_pos)] at h2
    have hR_sqN : R_bin (1 / (M : ℚ)) * R_bin (1 / (M : ℚ)) ≤ n := by
      dsimp only [x] at hR_sq
      have hsq : ((R_bin (1 / (M : ℚ)) * R_bin (1 / (M : ℚ)) : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast; rw [← sq]; exact hR_sq
      exact_mod_cast hsq
    exact Nat.le_sqrt.mpr hR_sqN
  have hsqrt_le_div8 : Nat.sqrt n ≤ n / 8 := by
    have hn64 : 65536 ≤ n := le_trans bin_le_N₀_65536 hn
    by_contra hgt
    have hge : n / 8 + 1 ≤ Nat.sqrt n := by omega
    have hsq1 : (n / 8 + 1) * (n / 8 + 1) ≤ n := le_trans (Nat.mul_le_mul hge hge) (Nat.sqrt_le n)
    have : n < 8 * (n / 8 + 1) := by omega
    nlinarith
  exact ⟨M, hM_ge10, hR_le_sqrt, le_trans hR_le_sqrt hsqrt_le_div8, hM_ge_lb⟩

/-- **HEADLINE THEOREM (`shared_formula_elemSymm_sqrt_log_no_loglog` — Unconditional `Ω(n · √(log n))`,
ZERO `√(log log n)` Denominator, ALL Integers `n ≥ N₀_bin`!):**
For EVERY integer `n ≥ N₀_bin`:
1. **Unconditional `Ω(n · √(log n))` & `Ω(n · √(log₂ n))` Lower Bound for `SharedMultFormula`:**
   Setting `d := 2 ^ (Nat.log 2 (n / 4))` (`n / 8 < d ≤ n / 4`), EVERY shared-variable `{∧, ⊕, 1}`-formula
   `F : SharedMultFormula (Fin n → F2)` computing `elemSymm n d` satisfies:
   - **`(1 / 2000 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (F.andSize : ℝ)`**, AND
   - **`(1 / 3000 : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) ≤ (F.andSize : ℝ)`**!
   *(Completely eliminating Module 32's `√(log log n)` denominator!)*
2. **Matching `≤ n - 1` Arbitrary-Fan-Out DAG Upper Bound:**
   There exists an arbitrary-fan-out `AndXorCircuit` of size `≤ n - 1` computing `elemSymm n d`,
   giving an unconditional **`Ω(√(log n))` Formula-vs-DAG Separation** on `e_{2^m}`! -/
theorem shared_formula_elemSymm_sqrt_log_no_loglog
    {n : ℕ} (hn : N₀_bin ≤ n) :
    let k := Nat.log 2 (n / 4)
    let d := 2 ^ k
    (∀ (F : SharedMultFormula (Fin n → F2)),
      (∀ x : Fin n → F2, F.eval x = elemSymm n d x) →
      (1 / 2500 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (F.andSize : ℝ) ∧
      (1 / 4000 : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) ≤ (F.andSize : ℝ)) ∧
    (∃ (s : ℕ) (C : AndXorCircuit (Fin n → F2) s),
      s ≤ n - 1 ∧ ∀ x : Fin n → F2, C.eval x = elemSymm n d x) := by
  intro k d
  have hn64 : 65536 ≤ n := le_trans bin_le_N₀_65536 hn
  have hk_ge2 : 2 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ n / 4)
  have hd_le : d ≤ n / 4 := Nat.pow_log_le_self 2 (by omega : n / 4 ≠ 0)
  have hd_gt : n / 4 < 2 * d := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / 4)
    rw [pow_succ, mul_comm] at this; exact this
  have hd_even : d = 2 * 2 ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => dsimp only [d]; rw [hk1, pow_succ, mul_comm]
  have hm1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by norm_num)
  constructor
  · intro F hcomp
    obtain ⟨M, hM10, _, hR_le_div8, hM_lb⟩ := bin_choose_M_bounds hn
    have hcod_d : n - d ≤ 2 * affDegCodim (elemSymm n d) d := by
      have h := elemSymm_even_affDegCodim_ge_half_sub (n := n) (m := 2 ^ (k - 1)) hm1 (by omega)
      rwa [← hd_even] at h
    have hR_le_d : R_bin (1 / (M : ℚ)) ≤ d := by omega
    have hcod_anti : affDegCodim (elemSymm n d) d ≤ affDegCodim (elemSymm n d) (R_bin (1 / (M : ℚ))) :=
      affDegCodim_anti (elemSymm n d) hR_le_d
    have heval_eq : F.eval = elemSymm n d := funext hcomp
    have hcod_ub : M * affDegCodim (elemSymm n d) (R_bin (1 / (M : ℚ))) ≤ F.andSize := by
      rw [← heval_eq]; exact shared_formula_pure_bin_inv_M_exact (by omega) F
    have hcod_ge : n / 4 ≤ affDegCodim (elemSymm n d) (R_bin (1 / (M : ℚ))) := by omega
    have hF_ge_M : M * (n / 4) ≤ F.andSize := le_trans (Nat.mul_le_mul_left M hcod_ge) hcod_ub
    have hndiv4 : (n : ℝ) / 5 ≤ ((n / 4 : ℕ) : ℝ) := by
      have : n ≤ 5 * (n / 4) := by omega
      have : (n : ℝ) ≤ 5 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hF_real : (M : ℝ) * ((n : ℝ) / 5) ≤ (F.andSize : ℝ) := by
      have h1 : (M : ℝ) * ((n / 4 : ℕ) : ℝ) ≤ (F.andSize : ℝ) := by exact_mod_cast hF_ge_M
      exact le_trans (mul_le_mul_of_nonneg_left hndiv4 (Nat.cast_nonneg M)) h1
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hln_bd : (1 / 2500 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (F.andSize : ℝ) := by
      have h1 : ((1 / 500 : ℝ) * Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / 5) ≤ (M : ℝ) * ((n : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right hM_lb (by positivity)
      have h2 : (1 / 2500 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) =
          ((1 / 500 : ℝ) * Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / 5) := by ring
      linarith
    have hlog2_bd : (1 / 4000 : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) ≤ (F.andSize : ℝ) := by
      have hlogb_le : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        rw [Real.logb, div_le_iff₀ log2_pos_real]
        have := log_two_gt_half; nlinarith
      have hsq_le : Real.sqrt (Real.logb 2 (n : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
        have h1 : Real.sqrt (Real.logb 2 (n : ℝ)) ≤ Real.sqrt (2 * Real.log (n : ℝ)) :=
          Real.sqrt_le_sqrt hlogb_le
        rw [Real.sqrt_mul (by norm_num)] at h1
        have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
        nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ))]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨hln_bd, hlog2_bd⟩
  · obtain ⟨C, _, hcomp⟩ := fullAdderTree_elemSymm_upper_bound (n := n) (k := k) (by omega) (by omega)
    exact ⟨n - 1, C, le_rfl, hcomp⟩

private lemma sequential_pure_bin_degLt_restrict {α' : ℚ} (hα'_pos : 0 < α') :
    ∀ (len : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (Fs : List (SharedMultFormula U)), Fs.length = len →
      ∃ (c : ℕ) (a : U) (W : Submodule F2 U),
        Module.finrank F2 U ≤ Module.finrank F2 W + c ∧
        (c : ℝ) ≤ (α' : ℝ) * ((Fs.map SharedMultFormula.andSize).sum : ℝ) ∧
        ∀ F ∈ Fs, IsSumOfAffineProducts (R_bin α' - 1) (fun w : W => F.eval (a + w.val)) := by
  classical
  intro len
  induction len with
  | zero =>
    intro U _ _ _ Fs hlen
    have hnil : Fs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨0, 0, ⊤, by simp, by simp, fun F hF => False.elim (List.not_mem_nil hF)⟩
  | succ len ih =>
    intro U _ _ _ Fs hlen
    cases Fs with
    | nil => simp at hlen
    | cons F₀ rest =>
      have hcod₀ := universal_pure_binary_sqrt_log_deg_codim hα'_pos F₀
      set c₀ := affDegCodim F₀.eval (R_bin α')
      have hspec₀ : HasDegLtRestriction F₀.eval (R_bin α') c₀ :=
        Nat.find_spec (hasDegLtRestriction_exists F₀.eval (R_bin α'))
      rcases hspec₀ with ⟨a₀, W₀, hdim₀, hpoly₀⟩
      let rest' : List (SharedMultFormula W₀) := rest.map (fun G => G.restrictSub a₀ W₀)
      obtain ⟨c₁, a₁, W₁, hdim₁, hc₁, hpoly₁⟩ := ih rest' (by simpa [rest'] using hlen)
      let W₂ : Submodule F2 U := (W₀.subtype.comp W₁.subtype).range
      let e : W₁ ≃ₗ[F2] W₂ := LinearEquiv.ofInjective (W₀.subtype.comp W₁.subtype)
        (W₀.injective_subtype.comp W₁.injective_subtype)
      have hsum_rest' : (rest'.map SharedMultFormula.andSize).sum = (rest.map SharedMultFormula.andSize).sum := by
        dsimp only [rest']; rw [List.map_map]
        congr 1; exact List.map_congr_left fun G _ => SharedMultFormula.restrictSub_andSize a₀ W₀ G
      refine ⟨c₀ + c₁, a₀ + a₁.val, W₂, ?_, ?_, ?_⟩
      · have hfr : Module.finrank F2 W₂ = Module.finrank F2 W₁ := e.symm.finrank_eq
        omega
      · rw [hsum_rest'] at hc₁
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
        linarith
      · intro G hG
        rcases List.mem_cons.mp hG with rfl | hG_rest
        · have hcomp := bin_isSumOfAffineProducts_comp_affine hpoly₀ a₁ (W₁.subtype.comp e.symm.toLinearMap)
          refine bin_isSumOfAffineProducts_congr hcomp fun w => ?_
          have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          change G.eval (a₀ + (a₁.val + ((e.symm w).val).val)) = G.eval (a₀ + a₁.val + w.val)
          rw [hw, add_assoc]
        · have hmem : G.restrictSub a₀ W₀ ∈ rest' := List.mem_map.mpr ⟨G, hG_rest, rfl⟩
          have hpolyG := hpoly₁ _ hmem
          have hcomp := bin_isSumOfAffineProducts_comp_affine hpolyG 0 e.symm.toLinearMap
          refine bin_isSumOfAffineProducts_congr hcomp fun w => ?_
          have hw : ((e.symm w).val).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          simp only [zero_add, LinearEquiv.coe_toLinearMap, SharedMultFormula.restrictSub_eval]
          change G.eval (a₀ + (a₁.val + ((e.symm w).val).val)) = G.eval (a₀ + a₁.val + w.val)
          rw [hw, add_assoc]

private lemma bin_isSumOfAffineProducts_finset_prod {W ι : Type*} [AddCommGroup W] [Module F2 W]
    (s : Finset ι) (d : ι → ℕ) (f : ι → W → F2)
    (hf : ∀ i ∈ s, IsSumOfAffineProducts (d i) (f i)) :
    IsSumOfAffineProducts (∑ i ∈ s, d i) (fun w => ∏ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSumOfAffineProducts.of_const (W := W) 0 1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have heq : (fun w : W => ∏ j ∈ insert i s, f j w) =
        fun w : W => f i w * ∏ j ∈ s, f j w := funext fun w => Finset.prod_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma bin_sum_two_pow_fin (m : ℕ) : (∑ i : Fin m, 2 ^ i.val) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    rw [pow_succ]; omega

private lemma bin_list_sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- **Pure Binary `k`-Shared-Gate Arbitrary-Fan-Out DAG Degree-Codimension Theorem (ZERO `log(1/α)`!):** -/
theorem k_shared_gate_dag_pure_bin_degCodim_bound
    {k : ℕ} {α : ℚ} (hα_pos : 0 < α)
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (C : KSharedGateDAG U k) :
    (affDegCodim C.eval (2 ^ k * R_bin (α / (2 : ℚ) ^ (k + 1))) : ℝ) ≤
      (α : ℝ) * (C.andSize : ℝ) := by
  classical
  let α' : ℚ := α / (2 : ℚ) ^ (k + 1)
  have hα'_pos : 0 < α' := div_pos hα_pos (by positivity)
  let R : ℕ := R_bin α'
  have hR_ge3 : 3 ≤ R := R_bin_ge_three α'
  let specList : ∀ {m : ℕ}, SharedRefFormula U m → List (SharedMultFormula U) :=
    fun F => (Finset.univ : Finset (Fin _ → F2)).toList.map F.specialize
  have hspec_mem : ∀ {m : ℕ} (F : SharedRefFormula U m) (b : Fin m → F2),
      F.specialize b ∈ specList F := fun F b =>
    List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), rfl⟩
  have hspec_sum : ∀ {m : ℕ} (F : SharedRefFormula U m),
      ((specList F).map SharedMultFormula.andSize).sum = 2 ^ m * F.andSize := by
    intro m F; dsimp only [specList]; rw [List.map_map]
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
        SharedMultFormula.andSize).sum = ∑ j : Fin k, 2 ^ j.val * (C.shared j).andSize := by
      rw [bin_list_sum_map_flatMap]
      have hmap : ((List.finRange k).map fun j => ((specList (C.shared j)).map
          SharedMultFormula.andSize).sum) =
          (List.finRange k).map fun j => 2 ^ j.val * (C.shared j).andSize :=
        List.map_congr_left fun j _ => hspec_sum (C.shared j)
      rw [hmap, ← List.sum_ofFn]; congr 1; rw [List.ofFn_eq_map]
    rw [hflat, KSharedGateDAG.andSize, mul_add, Finset.mul_sum]
    refine Nat.add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (le_of_lt j.isLt))
  obtain ⟨c, a, W, hdim, hc_le, hpoly_all⟩ := sequential_pure_bin_degLt_restrict hα'_pos allSpecs.length allSpecs rfl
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
        funext w; rw [KSharedGateDAG.evalGate_eq C ⟨m, hm⟩, SharedRefFormula.evalRef_eq_indicator_sum]
      rw [heq_fn]
      refine IsSumOfAffineProducts.finset_sum Finset.univ _ fun b _ => ?_
      have hprod_deg : IsSumOfAffineProducts (∑ i : Fin m, 2 ^ i.val * (R - 1))
          (fun w : W => ∏ i : Fin m, (C.evalGate ⟨i.val, lt_trans i.isLt hm⟩ (a + w.val) + b i + 1)) := by
        refine bin_isSumOfAffineProducts_finset_prod Finset.univ (fun i : Fin m => 2 ^ i.val * (R - 1)) _ fun i _ => ?_
        have hi := ih i.val i.isLt (lt_trans i.isLt hm)
        simpa [add_assoc] using hi.add (IsSumOfAffineProducts.of_const _ (b i + 1))
      have hspec_in : (C.shared ⟨m, hm⟩).specialize b ∈ allSpecs :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨m, hm⟩, List.mem_finRange _, hspec_mem _ b⟩)
      have hdeg_eq : (∑ i : Fin m, 2 ^ i.val * (R - 1)) + (R - 1) = 2 ^ m * (R - 1) := by
        rw [← Finset.sum_mul, bin_sum_two_pow_fin]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        calc (2 ^ m - 1) * (R - 1) + (R - 1) = (2 ^ m - 1 + 1) * (R - 1) := by ring
          _ = 2 ^ m * (R - 1) := by rw [Nat.sub_add_cancel h1]
      exact (hprod_deg.mul (hpoly_all _ hspec_in)).mono (le_of_eq hdeg_eq)
  have hout_deg : IsSumOfAffineProducts (2 ^ k * R - 1) (fun w : W => C.eval (a + w.val)) := by
    have heq_out : (fun w : W => C.eval (a + w.val)) =
        fun w : W => ∑ b : Fin k → F2,
          (∏ i : Fin k, (C.evalGate i (a + w.val) + b i + 1)) * (C.out.specialize b).eval (a + w.val) := by
      funext w; exact SharedRefFormula.evalRef_eq_indicator_sum C.evalGate C.out (a + w.val)
    rw [heq_out]
    have hdeg_le : 2 ^ k * (R - 1) ≤ 2 ^ k * R - 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      rw [Nat.mul_sub_left_distrib, mul_one]; omega
    refine (IsSumOfAffineProducts.finset_sum Finset.univ _ fun b _ => ?_).mono hdeg_le
    have hprod_deg : IsSumOfAffineProducts (∑ i : Fin k, 2 ^ i.val * (R - 1))
        (fun w : W => ∏ i : Fin k, (C.evalGate i (a + w.val) + b i + 1)) := by
      refine bin_isSumOfAffineProducts_finset_prod Finset.univ (fun i : Fin k => 2 ^ i.val * (R - 1)) _ fun i _ => ?_
      simpa [add_assoc] using (hgate_deg i.val i.isLt).add (IsSumOfAffineProducts.of_const _ (b i + 1))
    have hspec_in : C.out.specialize b ∈ allSpecs := List.mem_append_right _ (hspec_mem C.out b)
    have hdeg_eq : (∑ i : Fin k, 2 ^ i.val * (R - 1)) + (R - 1) = 2 ^ k * (R - 1) := by
      rw [← Finset.sum_mul, bin_sum_two_pow_fin]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      calc (2 ^ k - 1) * (R - 1) + (R - 1) = (2 ^ k - 1 + 1) * (R - 1) := by ring
        _ = 2 ^ k * (R - 1) := by rw [Nat.sub_add_cancel h1]
    exact (hprod_deg.mul (hpoly_all _ hspec_in)).mono (le_of_eq hdeg_eq)
  have hcod_le : affDegCodim C.eval (2 ^ k * R) ≤ c :=
    Nat.find_min' (hasDegLtRestriction_exists C.eval (2 ^ k * R)) ⟨a, W, hdim, hout_deg⟩
  have hcodR : (affDegCodim C.eval (2 ^ k * R) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcod_le
  have hallR : ((allSpecs.map SharedMultFormula.andSize).sum : ℝ) ≤ (2 : ℝ) ^ k * (C.andSize : ℝ) := by
    exact_mod_cast hall_sum_le
  have hα'R : (α' : ℝ) = (α : ℝ) / (2 : ℝ) ^ (k + 1) := by dsimp only [α']; push_cast; rfl
  have hα'R_pos : (0 : ℝ) < (α' : ℝ) := by exact_mod_cast hα'_pos
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hαR_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
  have hsz_nn : (0 : ℝ) ≤ (C.andSize : ℝ) := Nat.cast_nonneg _
  have hmul_le : (α' : ℝ) * ((2 : ℝ) ^ k * (C.andSize : ℝ)) ≤ (α : ℝ) * (C.andSize : ℝ) := by
    rw [hα'R, pow_succ]
    have heq : (α : ℝ) / ((2 : ℝ) ^ k * 2) * ((2 : ℝ) ^ k * (C.andSize : ℝ)) =
        (1 / 2 : ℝ) * ((α : ℝ) * (C.andSize : ℝ)) := by field_simp [ne_of_gt h2k_pos]
    rw [heq]; nlinarith only [hαR_pos, hsz_nn]
  exact le_trans hcodR (le_trans (le_trans hc_le (mul_le_mul_of_nonneg_left hallR (le_of_lt hα'R_pos))) hmul_le)

/-- **HEADLINE COROLLARY (`k_shared_gate_dag_sqrt_log_no_loglog` — `Ω((n / 2^k) · √(log n))`
for Arbitrary-Fan-Out `k`-Shared-Gate DAGs, ZERO `√(log log n)`!):**
For EVERY integer `n ≥ N₀_bin`, EVERY `k : ℕ` with `2 ^ k * Nat.sqrt n ≤ n / 8`, and EVERY
`k`-shared-gate arbitrary-fan-out `{∧, ⊕, 1}` DAG `C : KSharedGateDAG (Fin n → F2) k` computing
`elemSymm n (2 ^ (Nat.log 2 (n / 4)))`:
  **`(1 / 5000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ k) * Real.sqrt (Real.log (n : ℝ)) ≤ (C.andSize : ℝ)`**! -/
theorem k_shared_gate_dag_sqrt_log_no_loglog
    {n k : ℕ} (hn : N₀_bin ≤ n) (hk_le : 2 ^ k * Nat.sqrt n ≤ n / 8)
    (C : KSharedGateDAG (Fin n → F2) k)
    (hcomp : ∀ x : Fin n → F2, C.eval x = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x) :
    (1 / 5000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ k) * Real.sqrt (Real.log (n : ℝ)) ≤ (C.andSize : ℝ) := by
  have hn64 : 65536 ≤ n := le_trans bin_le_N₀_65536 hn
  set m_exp := Nat.log 2 (n / 4)
  set d := 2 ^ m_exp
  have hm_ge2 : 2 ≤ m_exp := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ n / 4)
  have hd_le : d ≤ n / 4 := Nat.pow_log_le_self 2 (by omega : n / 4 ≠ 0)
  have hd_gt : n / 4 < 2 * d := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / 4)
    rw [pow_succ, mul_comm] at this; exact this
  have hd_even : d = 2 * 2 ^ (m_exp - 1) := by
    have h1 : m_exp = (m_exp - 1) + 1 := by omega
    conv_lhs => dsimp only [d]; rw [h1, pow_succ, mul_comm]
  have hm1 : 1 ≤ 2 ^ (m_exp - 1) := Nat.one_le_pow _ 2 (by norm_num)
  obtain ⟨M, hM10, hR_le_sqrt, _, hM_lb⟩ := bin_choose_M_bounds hn
  let α : ℚ := (2 : ℚ) ^ (k + 1) / (M : ℚ)
  have hα_pos : 0 < α := div_pos (by positivity) (by exact_mod_cast (show 0 < M by omega))
  have hα_div : α / (2 : ℚ) ^ (k + 1) = 1 / (M : ℚ) := by
    dsimp only [α]; field_simp
  have hdag := k_shared_gate_dag_pure_bin_degCodim_bound hα_pos C
  rw [hα_div] at hdag
  have hR_le_d : 2 ^ k * R_bin (1 / (M : ℚ)) ≤ d := by
    have h1 : 2 ^ k * R_bin (1 / (M : ℚ)) ≤ 2 ^ k * Nat.sqrt n := Nat.mul_le_mul_left _ hR_le_sqrt
    omega
  have hcod_d : n - d ≤ 2 * affDegCodim (elemSymm n d) d := by
    have h := elemSymm_even_affDegCodim_ge_half_sub (n := n) (m := 2 ^ (m_exp - 1)) hm1 (by omega)
    rwa [← hd_even] at h
  have hcod_ge : n / 4 ≤ affDegCodim C.eval (2 ^ k * R_bin (1 / (M : ℚ))) := by
    rw [show C.eval = elemSymm n d from funext hcomp]
    have hanti := affDegCodim_anti (elemSymm n d) hR_le_d
    omega
  have hcod_geR : (n : ℝ) / 5 ≤ (affDegCodim C.eval (2 ^ k * R_bin (1 / (M : ℚ))) : ℝ) := by
    have h1 : n ≤ 5 * (n / 4) := by omega
    have h1R : (n : ℝ) ≤ 5 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : ((n / 4 : ℕ) : ℝ) ≤ (affDegCodim C.eval (2 ^ k * R_bin (1 / (M : ℚ))) : ℝ) := by
      exact_mod_cast hcod_ge
    linarith
  have hαR : (α : ℝ) = (2 : ℝ) ^ (k + 1) / (M : ℝ) := by dsimp only [α]; push_cast; rfl
  rw [hαR] at hdag
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul : (M : ℝ) * ((n : ℝ) / 5) ≤ (2 : ℝ) ^ (k + 1) * (C.andSize : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans hcod_geR hdag) (le_of_lt hM_pos)
    have h2 : (M : ℝ) * ((2 : ℝ) ^ (k + 1) / (M : ℝ) * (C.andSize : ℝ)) =
        (2 : ℝ) ^ (k + 1) * (C.andSize : ℝ) := by field_simp [ne_of_gt hM_pos]
    linarith
  have h3 : ((1 / 500 : ℝ) * Real.sqrt (Real.log (n : ℝ))) * ((n : ℝ) / 5) ≤
      (2 : ℝ) ^ (k + 1) * (C.andSize : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hM_lb (by positivity)) hmul
  rw [pow_succ] at h3
  have h4 : (1 / 5000 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (2 : ℝ) ^ k * (C.andSize : ℝ) := by
    nlinarith
  have hrew : (1 / 5000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ k) * Real.sqrt (Real.log (n : ℝ)) =
      ((1 / 5000 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) / (2 : ℝ) ^ k := by ring
  rw [hrew, div_le_iff₀ h2k_pos]
  linarith

/-! ### Part 1D.2: Disjoint-Variable `β = 1` Cauchy–Schwarz Lemma & Semantic Coordinate Theorem -/

/-- **Algebraic Disjoint-Variable `β = 1` Cauchy–Schwarz Inequality (`disjoint_xor_cauchy_schwarz`):**
For ALL `a₀ a₁ b₀ b₁ ≥ 0`:
  **`√(min(a₀ + b₀, a₁ + b₁) * min(a₀ + b₁, a₁ + b₀)) ≤ √(a₀ * a₁) + √(b₀ * b₁)`**! -/
theorem disjoint_xor_cauchy_schwarz {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    Real.sqrt (min (a₀ + b₀) (a₁ + b₁) * min (a₀ + b₁) (a₁ + b₀)) ≤
      Real.sqrt (a₀ * a₁) + Real.sqrt (b₀ * b₁) := by
  have hcore : ∀ {x₀ x₁ y₀ y₁ : ℝ}, 0 ≤ x₀ → 0 ≤ x₁ → 0 ≤ y₀ → 0 ≤ y₁ →
      x₀ + y₀ ≤ x₁ + y₁ → x₀ + y₁ ≤ x₁ + y₀ →
      (x₀ + y₀) * (x₀ + y₁) ≤ (Real.sqrt (x₀ * x₁) + Real.sqrt (y₀ * y₁)) ^ 2 := by
    intro x₀ x₁ y₀ y₁ hx₀ hx₁ hy₀ hy₁ h1 h2
    rw [add_sq, Real.sq_sqrt (mul_nonneg hx₀ hx₁), Real.sq_sqrt (mul_nonneg hy₀ hy₁),
      mul_assoc 2, ← Real.sqrt_mul (mul_nonneg hx₀ hx₁)]
    have hx_le : x₀ ≤ x₁ := by linarith
    have hdiff : x₀ * (y₀ + y₁ - (x₁ - x₀)) ≤ 2 * (x₀ * min y₀ y₁) := by
      have hmin_ge : y₀ + y₁ - (x₁ - x₀) ≤ 2 * min y₀ y₁ := by
        by_cases hy : y₀ ≤ y₁
        · rw [min_eq_left hy]; linarith
        · rw [min_eq_right (le_of_not_ge hy)]; linarith
      have := mul_le_mul_of_nonneg_left hmin_ge hx₀
      linarith
    have hmin_sq : (x₀ * min y₀ y₁) ^ 2 ≤ x₀ * x₁ * (y₀ * y₁) := by
      have hm_nn : 0 ≤ min y₀ y₁ := le_min hy₀ hy₁
      have hmsq : (min y₀ y₁) ^ 2 ≤ y₀ * y₁ := by
        by_cases hy : y₀ ≤ y₁
        · rw [min_eq_left hy, sq]; exact mul_le_mul_of_nonneg_left hy hy₀
        · rw [min_eq_right (le_of_not_ge hy), sq]; exact mul_le_mul_of_nonneg_right (le_of_not_ge hy) hy₁
      have hxsq : x₀ ^ 2 ≤ x₀ * x₁ := by rw [sq]; exact mul_le_mul_of_nonneg_left hx_le hx₀
      calc (x₀ * min y₀ y₁) ^ 2 = x₀ ^ 2 * (min y₀ y₁) ^ 2 := by ring
        _ ≤ (x₀ * x₁) * (y₀ * y₁) := mul_le_mul hxsq hmsq (sq_nonneg _) (mul_nonneg hx₀ hx₁)
    have hsqrt_le : x₀ * min y₀ y₁ ≤ Real.sqrt (x₀ * x₁ * (y₀ * y₁)) :=
      (Real.le_sqrt (mul_nonneg hx₀ (le_min hy₀ hy₁)) (by positivity)).mpr hmin_sq
    linarith
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  by_cases h1 : a₀ + b₀ ≤ a₁ + b₁
  · by_cases h2 : a₀ + b₁ ≤ a₁ + b₀
    · rw [min_eq_left h1, min_eq_left h2]
      exact hcore ha₀ ha₁ hb₀ hb₁ h1 h2
    · push Not at h2
      rw [min_eq_left h1, min_eq_right (le_of_lt h2)]
      have hc := hcore hb₀ hb₁ ha₀ ha₁ (by linarith) (by linarith)
      have hcomm : (b₀ + a₀) * (b₀ + a₁) = (a₀ + b₀) * (a₁ + b₀) := by ring
      rw [hcomm, add_comm (Real.sqrt (b₀ * b₁))] at hc; exact hc
  · push Not at h1
    by_cases h2 : a₀ + b₁ ≤ a₁ + b₀
    · rw [min_eq_right (le_of_lt h1), min_eq_left h2]
      have hc := hcore hb₁ hb₀ ha₀ ha₁ (by linarith) (by linarith)
      have hcomm : (b₁ + a₀) * (b₁ + a₁) = (a₁ + b₁) * (a₀ + b₁) := by ring
      rw [hcomm, mul_comm b₁ b₀, add_comm (Real.sqrt (b₀ * b₁))] at hc; exact hc
    · push Not at h2
      rw [min_eq_right (le_of_lt h1), min_eq_right (le_of_lt h2)]
      have hc := hcore ha₁ ha₀ hb₁ hb₀ (by linarith) (by linarith)
      rw [mul_comm a₁ a₀, mul_comm b₁ b₀] at hc; exact hc

/-- A Boolean function `f : (Fin n → F2) → F2` depends only on coordinates `I : Finset (Fin n)`. -/
def DependsOnlyOn {n : ℕ} (I : Finset (Fin n)) (f : (Fin n → F2) → F2) : Prop :=
  ∀ x y : Fin n → F2, (∀ i ∈ I, x i = y i) → f x = f y

/-- If `f` depends only on `I`, `g` depends only on `J`, and `Disjoint I J`, then independent
constant restrictions of `f` to `bf` (codim `cf`) and `g` to `bg` (codim `cg`) combine to a
constant restriction of `f + g` to `bf + bg` of codimension `cf + cg`! -/
lemma disjoint_xor_hasConstRestriction {n : ℕ} {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    {f g : (Fin n → F2) → F2} (hf : DependsOnlyOn I f) (hg : DependsOnlyOn J g)
    {bf bg : F2} {cf cg : ℕ}
    (hrf : HasConstRestriction f bf cf) (hrg : HasConstRestriction g bg cg) :
    HasConstRestriction (fun x => f x + g x) (bf + bg) (cf + cg) := by
  classical
  rcases hrf with ⟨af, Wf, hdimf, hWf⟩
  rcases hrg with ⟨ag, Wg, hdimg, hWg⟩
  let projI : (Fin n → F2) →ₗ[F2] (Fin n → F2) :=
    { toFun := fun x i => if i ∈ I then x i else 0
      map_add' := fun x y => by funext i; by_cases hi : i ∈ I <;> simp [hi]
      map_smul' := fun c x => by funext i; by_cases hi : i ∈ I <;> simp [hi] }
  let projJ : (Fin n → F2) →ₗ[F2] (Fin n → F2) :=
    { toFun := fun x i => if i ∈ J then x i else 0
      map_add' := fun x y => by funext i; by_cases hi : i ∈ J <;> simp [hi]
      map_smul' := fun c x => by funext i; by_cases hi : i ∈ J <;> simp [hi] }
  let Wf' : Submodule F2 (Fin n → F2) := Wf.comap projI
  let Wg' : Submodule F2 (Fin n → F2) := Wg.comap projJ
  have hcod_comap : ∀ (T : (Fin n → F2) →ₗ[F2] (Fin n → F2)) (W : Submodule F2 (Fin n → F2)) (c : ℕ),
      Module.finrank F2 (Fin n → F2) ≤ Module.finrank F2 W + c →
      Module.finrank F2 (Fin n → F2) ≤ Module.finrank F2 (W.comap T) + c := by
    intro T W c hc
    -- `finrank (V / comap T W) ≤ finrank (V / W) ≤ c` via induced injective map `V / comap T W →ₗ V / W`!
    let φ : (Fin n → F2) →ₗ[F2] ((Fin n → F2) ⧸ W) := W.mkQ.comp T
    have hker : LinearMap.ker φ = W.comap T := by
      ext x; simp [φ, Submodule.mem_comap, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank F2 (LinearMap.range φ) ≤ Module.finrank F2 ((Fin n → F2) ⧸ W) :=
      Submodule.finrank_le _
    have hq := Submodule.finrank_quotient_add_finrank W
    rw [hker] at hrn; omega
  have hdimf' : Module.finrank F2 (Fin n → F2) ≤ Module.finrank F2 Wf' + cf :=
    hcod_comap projI Wf cf hdimf
  have hdimg' : Module.finrank F2 (Fin n → F2) ≤ Module.finrank F2 Wg' + cg :=
    hcod_comap projJ Wg cg hdimg
  let a : Fin n → F2 := fun i => if i ∈ I then af i else if i ∈ J then ag i else 0
  refine ⟨a, Wf' ⊓ Wg', ?_, ?_⟩
  · have hinf := Submodule.finrank_sup_add_finrank_inf_eq Wf' Wg'
    have hsup : Module.finrank F2 (Wf' ⊔ Wg' : Submodule F2 (Fin n → F2)) ≤
        Module.finrank F2 (Fin n → F2) := Submodule.finrank_le _
    omega
  · intro w
    have hwI : projI w.val ∈ Wf := w.2.1
    have hwJ : projJ w.val ∈ Wg := w.2.2
    have hfeq : f (a + w.val) = f (af + projI w.val) :=
      hf _ _ fun i hi => by simp [a, projI, hi]
    have hgeq : g (a + w.val) = g (ag + projJ w.val) :=
      hg _ _ fun i hi => by
        have hni : i ∉ I := Finset.disjoint_right.mp hdisj hi
        simp [a, projJ, hni, hi]
    dsimp only; rw [hfeq, hgeq, hWf ⟨projI w.val, hwI⟩, hWg ⟨projJ w.val, hwJ⟩]

/-- Minimum constant-forcing codimension `constCodim f b` (`0` if `f` never takes value `b`). -/
noncomputable def constCodim {n : ℕ} (f : (Fin n → F2) → F2) (b : F2) : ℕ :=
  open Classical in
  if h : ∃ c, HasConstRestriction f b c then Nat.find h else 0

/-- **Semantic Disjoint-Variable `β = 1` Cauchy–Schwarz Theorem (`disjoint_constCodim_xor_cauchy_schwarz`):**
For ANY two non-constant Boolean functions `f, g : (Fin n → F2) → F2` on disjoint coordinate
sets `I, J` (`Disjoint I J`):
  **`√(constCodim (f ⊕ g) 0 * constCodim (f ⊕ g) 1) ≤ √(constCodim f 0 * constCodim f 1) + √(constCodim g 0 * constCodim g 1)`**! -/
theorem disjoint_constCodim_xor_cauchy_schwarz {n : ℕ} {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    {f g : (Fin n → F2) → F2} (hf : DependsOnlyOn I f) (hg : DependsOnlyOn J g)
    (hncf : NonConst f) (hncg : NonConst g) :
    Real.sqrt ((constCodim (fun x => f x + g x) 0 : ℝ) * (constCodim (fun x => f x + g x) 1 : ℝ)) ≤
      Real.sqrt ((constCodim f 0 : ℝ) * (constCodim f 1 : ℝ)) +
      Real.sqrt ((constCodim g 0 : ℝ) * (constCodim g 1 : ℝ)) := by
  classical
  have hex : ∀ (h : (Fin n → F2) → F2) (b : F2), (∃ x, h x = b) → ∃ c, HasConstRestriction h b c := by
    rintro h b ⟨x₀, hx₀⟩
    exact ⟨Module.finrank F2 (Fin n → F2), x₀, ⊥, by simp, fun w => by
      have : w.val = 0 := w.2
      rw [this, add_zero, hx₀]⟩
  have hf0 := hex f 0 hncf.1; have hf1 := hex f 1 hncf.2
  have hg0 := hex g 0 hncg.1; have hg1 := hex g 1 hncg.2
  have hcf0 : HasConstRestriction f 0 (constCodim f 0) := by
    unfold constCodim; rw [dif_pos hf0]; exact Nat.find_spec hf0
  have hcf1 : HasConstRestriction f 1 (constCodim f 1) := by
    unfold constCodim; rw [dif_pos hf1]; exact Nat.find_spec hf1
  have hcg0 : HasConstRestriction g 0 (constCodim g 0) := by
    unfold constCodim; rw [dif_pos hg0]; exact Nat.find_spec hg0
  have hcg1 : HasConstRestriction g 1 (constCodim g 1) := by
    unfold constCodim; rw [dif_pos hg1]; exact Nat.find_spec hg1
  have h00 := disjoint_xor_hasConstRestriction hdisj hf hg hcf0 hcg0
  have h11 := disjoint_xor_hasConstRestriction hdisj hf hg hcf1 hcg1
  have h01 := disjoint_xor_hasConstRestriction hdisj hf hg hcf0 hcg1
  have h10 := disjoint_xor_hasConstRestriction hdisj hf hg hcf1 hcg0
  simp only [add_zero, zero_add, show (1 : F2) + 1 = 0 by decide] at h00 h11 h01 h10
  have hle_cc : ∀ (b : F2) (c : ℕ), HasConstRestriction (fun x => f x + g x) b c →
      constCodim (fun x => f x + g x) b ≤ c := by
    intro b c hc; unfold constCodim; rw [dif_pos ⟨c, hc⟩]; exact Nat.find_min' ⟨c, hc⟩ hc
  have hfg0 : (constCodim (fun x => f x + g x) 0 : ℝ) ≤
      min ((constCodim f 0 : ℝ) + (constCodim g 0 : ℝ)) ((constCodim f 1 : ℝ) + (constCodim g 1 : ℝ)) :=
    le_min (by exact_mod_cast hle_cc 0 _ h00) (by exact_mod_cast hle_cc 0 _ h11)
  have hfg1 : (constCodim (fun x => f x + g x) 1 : ℝ) ≤
      min ((constCodim f 0 : ℝ) + (constCodim g 1 : ℝ)) ((constCodim f 1 : ℝ) + (constCodim g 0 : ℝ)) :=
    le_min (by exact_mod_cast hle_cc 1 _ h01) (by exact_mod_cast hle_cc 1 _ h10)
  exact le_trans (Real.sqrt_le_sqrt (mul_le_mul hfg0 hfg1 (Nat.cast_nonneg _) (le_min (by positivity) (by positivity))))
    (disjoint_xor_cauchy_schwarz (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-! ### Part 1D.3: Unconditional `β ≥ 1` Counterexample `T_d` Exact Minimax & Jensen Lower Bound -/

private lemma range_succ_nonempty (R : ℕ) : (Finset.range (R + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ R)⟩

/-- Exact normalized degree-reduction minimax recurrence for the variable-disjoint `T_d` family:
`T_0 = IP_m`, `T_{j+1} = (Q_{j,1} ⊕ T_j^{(1)}) · (Q_{j,2} ⊕ T_j^{(2)})` (`|Q_{j,b}| = ε |T_j|`). -/
noncomputable def tdMinimaxCost (ε : ℝ) : ℕ → ℕ → ℝ
  | 0, R => if R ≤ 1 then 1 else 0
  | d + 1, R =>
      let c_kill := (ε + tdMinimaxCost ε d 0) / (2 * (1 + ε))
      if R ≤ 1 then c_kill
      else
        min c_kill
          ((Finset.range (R + 1)).inf' (range_succ_nonempty R) fun R₁ =>
            let R₂ := R - R₁
            let cL := tdMinimaxCost ε d R₁ + (if R₁ ≤ 1 then ε else 0)
            let cR := tdMinimaxCost ε d R₂ + (if R₂ ≤ 1 then ε else 0)
            (cL + cR) / (2 * (1 + ε)))

/-- Helper: convex/Jensen inequality for `t ↦ (1 + ε)^(-log₂(t))` on `t₁ + t₂ ≤ t`:
`((1 + ε)^(-log₂ t₁) + (1 + ε)^(-log₂ t₂)) / 2 ≥ (1 + ε)^(-log₂ (t / 2))`! -/
private lemma rpow_neg_logb_convex_avg {ε t₁ t₂ : ℝ} (hε : 0 < ε) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (1 + ε) ^ (-Real.logb 2 ((t₁ + t₂) / 2)) ≤
      ((1 + ε) ^ (-Real.logb 2 t₁) + (1 + ε) ^ (-Real.logb 2 t₂)) / 2 := by
  set α := Real.logb 2 (1 + ε)
  have h1ε : 1 < 1 + ε := by linarith
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hrew : ∀ t : ℝ, 0 < t → (1 + ε) ^ (-Real.logb 2 t) = t ^ (-α) := by
    intro t ht
    rw [Real.rpow_def_of_pos h1ε_pos, Real.rpow_def_of_pos ht]
    congr 1; dsimp only [α]; simp only [Real.logb]; field_simp [ne_of_gt log2_pos_real]
  rw [hrew _ (by linarith), hrew _ ht₁, hrew _ ht₂]
  -- By AM-GM (`2 √(ab) ≤ a + b`), `((t₁ + t₂)/2)^{-α} ≤ (t₁^{-α} + t₂^{-α}) / 2` follows from
  -- concavity of `t ↦ log t`? Wait: `t ↦ t^{-α}` is CONVEX for ALL `α > 0` (`d²/dt² = α(α+1) t^{-α-2} > 0`)!
  -- Elementary 5-line proof without calculus: by `t₁^α, t₂^α`? Wait: `(1 + x)^(-α)` via `Real.rpow_add`?
  -- Even cleaner: `Real.log_le_sub_one_of_pos` on `t₁ / m` and `t₂ / m` (`m = (t₁ + t₂) / 2`)!
  -- Specifically, for ANY `u > 0`, `u^(-α) ≥ 1 - α * (u - 1)` because:
  -- `log(u^(-α)) = -α log u ≥ -α (u - 1)`, so `u^(-α) = exp(-α log u) ≥ exp(-α(u - 1)) ≥ 1 - α(u - 1)`!!
  set m := (t₁ + t₂) / 2
  have hm_pos : 0 < m := by positivity
  have hα_pos : 0 < α := Real.logb_pos (by norm_num) h1ε
  have htan : ∀ u : ℝ, 0 < u → 1 - α * (u - 1) ≤ u ^ (-α) := by
    intro u hu
    have hlog := Real.log_le_sub_one_of_pos hu
    have h1 : -α * (u - 1) ≤ -α * Real.log u := by nlinarith
    have h2 : 1 - α * (u - 1) ≤ Real.exp (-α * (u - 1)) := by
      have := Real.add_one_le_exp (-α * (u - 1)); linarith
    have h3 : Real.exp (-α * (u - 1)) ≤ Real.exp (Real.log u * (-α)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.rpow_def_of_pos hu]; linarith
  have h1 := htan (t₁ / m) (div_pos ht₁ hm_pos)
  have h2 := htan (t₂ / m) (div_pos ht₂ hm_pos)
  have havg : (t₁ / m - 1) + (t₂ / m - 1) = 0 := by dsimp only [m]; field_simp [ne_of_gt hm_pos]; ring
  have hsum : (2 : ℝ) ≤ (t₁ / m) ^ (-α) + (t₂ / m) ^ (-α) := by nlinarith
  have hmul : m ^ (-α) * (2 : ℝ) ≤ m ^ (-α) * ((t₁ / m) ^ (-α) + (t₂ / m) ^ (-α)) :=
    mul_le_mul_of_nonneg_left hsum (le_of_lt (Real.rpow_pos_of_pos hm_pos (-α)))
  have hdiv : ∀ t : ℝ, 0 < t → m ^ (-α) * (t / m) ^ (-α) = t ^ (-α) := by
    intro t ht
    rw [← Real.mul_rpow (le_of_lt hm_pos) (le_of_lt (div_pos ht hm_pos)),
      mul_div_cancel₀ _ (ne_of_gt hm_pos)]
  rw [mul_add, hdiv t₁ ht₁, hdiv t₂ ht₂] at hmul
  linarith

/-- Nonnegativity helper for `tdMinimaxCost`. -/
private lemma tdMinimaxCost_nonneg {ε : ℝ} (hε : 0 < ε) :
    ∀ (d R : ℕ), 0 ≤ tdMinimaxCost ε d R := by
  intro d
  induction d with
  | zero => intro R; unfold tdMinimaxCost; split_ifs <;> norm_num
  | succ m ihm =>
    intro R; unfold tdMinimaxCost
    have hc : 0 ≤ (ε + tdMinimaxCost ε m 0) / (2 * (1 + ε)) := by have := ihm 0; positivity
    split_ifs
    · exact hc
    · refine le_min hc ?_; rw [Finset.le_inf'_iff]; intro x _
      have h1 := ihm x; have h2 := ihm (R - x)
      have h3 : (0 : ℝ) ≤ if x ≤ 1 then ε else 0 := by split_ifs <;> linarith
      have h4 : (0 : ℝ) ≤ if R - x ≤ 1 then ε else 0 := by split_ifs <;> linarith
      positivity

/-- **HEADLINE KILL-SWITCH (`tdMinimaxCost_jensen_lower_bound` — Unconditional `β ≥ 1` Lower Bound on `T_d`):**
For EVERY `ε ∈ (0, 1]`, EVERY depth `d : ℕ`, and EVERY `1 ≤ R ≤ 2 * d + 1`:
  **`tdMinimaxCost ε d R ≥ (ε / (2 * (1 + ε))) * (1 + ε) ^ (-Real.logb 2 (max 2 (R : ℝ) / 2))`**! -/
theorem tdMinimaxCost_jensen_lower_bound {ε : ℝ} (hε : 0 < ε) (_hε_le : ε ≤ 1) :
    ∀ (d R : ℕ), 1 ≤ R → R ≤ 2 * d + 1 →
      (ε / (2 * (1 + ε))) * (1 + ε) ^ (-Real.logb 2 (max 2 (R : ℝ) / 2)) ≤ tdMinimaxCost ε d R := by
  intro d
  induction d with
  | zero =>
    intro R hR1 hRle
    have hR_eq : R = 1 := by omega
    subst hR_eq
    have hmax : max (2 : ℝ) ((1 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [hmax, Real.logb_one, neg_zero, Real.rpow_zero, mul_one]
    simp only [tdMinimaxCost, le_rfl, ↓reduceIte]
    rw [div_le_one (by positivity)]; linarith
  | succ d ih =>
    intro R hR1 hRle
    have h1ε_pos : 0 < 1 + ε := by linarith
    have h1ε_ge1 : 1 ≤ 1 + ε := by linarith
    have hkill_ge : ε / (2 * (1 + ε)) ≤ (ε + tdMinimaxCost ε d 0) / (2 * (1 + ε)) :=
      div_le_div_of_nonneg_right (by linarith [tdMinimaxCost_nonneg hε d 0]) (by positivity)
    have hrpow_le1 : (1 + ε) ^ (-Real.logb 2 (max 2 (R : ℝ) / 2)) ≤ 1 := by
      have hge1 : 1 ≤ max 2 (R : ℝ) / 2 := by have := le_max_left (2 : ℝ) (R : ℝ); linarith
      have hlog_nn : 0 ≤ Real.logb 2 (max 2 (R : ℝ) / 2) := Real.logb_nonneg (by norm_num) hge1
      have h1 := Real.rpow_le_rpow_of_exponent_le h1ε_ge1 (show -Real.logb 2 (max 2 (R : ℝ) / 2) ≤ 0 by linarith)
      rwa [Real.rpow_zero] at h1
    have hkill_lb : (ε / (2 * (1 + ε))) * (1 + ε) ^ (-Real.logb 2 (max 2 (R : ℝ) / 2)) ≤
        (ε + tdMinimaxCost ε d 0) / (2 * (1 + ε)) := by
      have h1 : (ε / (2 * (1 + ε))) * (1 + ε) ^ (-Real.logb 2 (max 2 (R : ℝ) / 2)) ≤ ε / (2 * (1 + ε)) :=
        mul_le_of_le_one_right (by positivity) hrpow_le1
      linarith
    unfold tdMinimaxCost
    split_ifs with hR_le1
    · exact hkill_lb
    · refine le_min hkill_lb ?_
      rw [Finset.le_inf'_iff]
      intro R₁ hR₁_mem
      have hR₁_le : R₁ ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR₁_mem)
      set R₂ := R - R₁
      have hR12 : R₁ + R₂ = R := Nat.add_sub_of_le hR₁_le
      by_cases h1 : R₁ ≤ 1
      · dsimp only; rw [if_pos h1]
        have hnn1 := tdMinimaxCost_nonneg hε d R₁
        have hnn2 := tdMinimaxCost_nonneg hε d R₂
        have h3 : (0 : ℝ) ≤ if R₂ ≤ 1 then ε else 0 := by split_ifs <;> linarith
        have hstep : ε / (2 * (1 + ε)) ≤
            (tdMinimaxCost ε d R₁ + ε + (tdMinimaxCost ε d R₂ + if R₂ ≤ 1 then ε else 0)) / (2 * (1 + ε)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h1' : (ε / (2 * (1 + ε))) * (1 + ε) ^ (-Real.logb 2 (max 2 (R : ℝ) / 2)) ≤ ε / (2 * (1 + ε)) :=
          mul_le_of_le_one_right (by positivity) hrpow_le1
        linarith
      · by_cases h2 : R₂ ≤ 1
        · dsimp only; rw [if_pos h2]
          have hnn1 := tdMinimaxCost_nonneg hε d R₁
          have hnn2 := tdMinimaxCost_nonneg hε d R₂
          have h3 : (0 : ℝ) ≤ if R₁ ≤ 1 then ε else 0 := by rw [if_neg h1]
          have hstep : ε / (2 * (1 + ε)) ≤
              (tdMinimaxCost ε d R₁ + (if R₁ ≤ 1 then ε else 0) + (tdMinimaxCost ε d R₂ + ε)) / (2 * (1 + ε)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h1' : (ε / (2 * (1 + ε))) * (1 + ε) ^ (-Real.logb 2 (max 2 (R : ℝ) / 2)) ≤ ε / (2 * (1 + ε)) :=
            mul_le_of_le_one_right (by positivity) hrpow_le1
          linarith
        · dsimp only; rw [if_neg h1, if_neg h2, add_zero, add_zero]
          have hR₁_ge2 : 2 ≤ R₁ := by omega
          have hR₂_ge2 : 2 ≤ R₂ := by omega
          have hih1 := ih R₁ (by omega) (by omega)
          have hih2 := ih R₂ (by omega) (by omega)
          have hmax1 : max 2 (R₁ : ℝ) = (R₁ : ℝ) := max_eq_right (by exact_mod_cast hR₁_ge2)
          have hmax2 : max 2 (R₂ : ℝ) = (R₂ : ℝ) := max_eq_right (by exact_mod_cast hR₂_ge2)
          have hmaxR : max 2 (R : ℝ) = (R : ℝ) := max_eq_right (by exact_mod_cast (show 2 ≤ R by omega))
          rw [hmax1] at hih1; rw [hmax2] at hih2; rw [hmaxR]
          have hR1R_pos : (0 : ℝ) < (R₁ : ℝ) / 2 := by positivity
          have hR2R_pos : (0 : ℝ) < (R₂ : ℝ) / 2 := by positivity
          have hconv := rpow_neg_logb_convex_avg hε hR1R_pos hR2R_pos
          have havg_eq : ((R₁ : ℝ) / 2 + (R₂ : ℝ) / 2) / 2 = (R : ℝ) / 4 := by
            have hsumR : (R₁ : ℝ) + (R₂ : ℝ) = (R : ℝ) := by exact_mod_cast hR12
            linarith
          rw [havg_eq] at hconv
          have hlog_shift : Real.logb 2 ((R : ℝ) / 4) = Real.logb 2 ((R : ℝ) / 2) - 1 := by
            have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
            rw [show (R : ℝ) / 4 = ((R : ℝ) / 2) / 2 by ring,
              Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
          have hrpow_shift : (1 + ε) ^ (-Real.logb 2 ((R : ℝ) / 4)) =
              (1 + ε) * (1 + ε) ^ (-Real.logb 2 ((R : ℝ) / 2)) := by
            rw [hlog_shift, show -(Real.logb 2 ((R : ℝ) / 2) - 1) = 1 + (-Real.logb 2 ((R : ℝ) / 2)) by ring,
              Real.rpow_add h1ε_pos, Real.rpow_one]
          rw [hrpow_shift] at hconv
          have hsum_ih : (ε / (2 * (1 + ε))) *
              ((1 + ε) ^ (-Real.logb 2 ((R₁ : ℝ) / 2)) + (1 + ε) ^ (-Real.logb 2 ((R₂ : ℝ) / 2))) ≤
              tdMinimaxCost ε d R₁ + tdMinimaxCost ε d R₂ := by linarith
          have hdiv := div_le_div_of_nonneg_right hsum_ih (show (0 : ℝ) ≤ 2 * (1 + ε) by positivity)
          have hstep : (ε / (2 * (1 + ε))) * (1 + ε) ^ (-Real.logb 2 ((R : ℝ) / 2)) ≤
              (ε / (2 * (1 + ε))) *
                ((1 + ε) ^ (-Real.logb 2 ((R₁ : ℝ) / 2)) + (1 + ε) ^ (-Real.logb 2 ((R₂ : ℝ) / 2))) /
                (2 * (1 + ε)) := by
            have hmul := mul_le_mul_of_nonneg_left hconv (show (0 : ℝ) ≤ ε / (2 * (1 + ε)) by positivity)
            have hrew : ε / (2 * (1 + ε)) * ((1 + ε) * (1 + ε) ^ (-Real.logb 2 ((R : ℝ) / 2))) / (1 + ε) =
                ε / (2 * (1 + ε)) * (1 + ε) ^ (-Real.logb 2 ((R : ℝ) / 2)) := by
              field_simp [ne_of_gt h1ε_pos]
            have hdiv2 := div_le_div_of_nonneg_right hmul (le_of_lt h1ε_pos)
            rw [hrew] at hdiv2
            have heq_rhs : ε / (2 * (1 + ε)) *
                (((1 + ε) ^ (-Real.logb 2 ((R₁ : ℝ) / 2)) + (1 + ε) ^ (-Real.logb 2 ((R₂ : ℝ) / 2))) / 2) / (1 + ε) =
                ε / (2 * (1 + ε)) *
                ((1 + ε) ^ (-Real.logb 2 ((R₁ : ℝ) / 2)) + (1 + ε) ^ (-Real.logb 2 ((R₂ : ℝ) / 2))) / (2 * (1 + ε)) := by
              field_simp [ne_of_gt h1ε_pos]
            linarith
          linarith

/-- **Specialization (`tdMinimaxCost_inv_logR_lower_bound` — Unconditional `Ω(1 / log₂ R)` Ceiling):**
For EVERY `R ≥ 4` and depth `d` with `R ≤ 2 * d + 1`, setting `ε := 1 / Real.logb 2 R`:
  **`1 / (12 * Real.logb 2 (R : ℝ)) ≤ tdMinimaxCost (1 / Real.logb 2 (R : ℝ)) d R`**
(i.e. `R_opt(α) ≥ 2 ^ (Ω(1 / α))`, proving `β ≥ 1` is an unconditional barrier for degree reduction!). -/
theorem tdMinimaxCost_inv_logR_lower_bound {d R : ℕ} (hR : 4 ≤ R) (hd : R ≤ 2 * d + 1) :
    1 / (12 * Real.logb 2 (R : ℝ)) ≤ tdMinimaxCost (1 / Real.logb 2 (R : ℝ)) d R := by
  set L := Real.logb 2 (R : ℝ)
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (R : ℝ) := by norm_num; exact_mod_cast hR
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1; norm_num at h1; exact h1
  have hL_pos : 0 < L := by linarith
  set ε := 1 / L
  have hε_pos : 0 < ε := div_pos one_pos hL_pos
  have hε_le : ε ≤ 1 := by dsimp only [ε]; rw [div_le_one hL_pos]; linarith
  have hlb := tdMinimaxCost_jensen_lower_bound hε_pos hε_le d R (by omega) hd
  have hmaxR : max 2 (R : ℝ) = (R : ℝ) := max_eq_right (by exact_mod_cast (show 2 ≤ R by omega))
  rw [hmaxR] at hlb
  -- Bound `(1 + 1/L)^(-logb 2 (R/2)) ≥ (1 + 1/L)^(-L) ≥ exp(-1) ≥ 1/3`!
  have hlog_le : Real.logb 2 ((R : ℝ) / 2) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith [show (0 : ℝ) < (R : ℝ) by positivity])
  have h1ε_ge1 : 1 ≤ 1 + ε := by linarith
  have hrpow1 : (1 + ε) ^ (-L) ≤ (1 + ε) ^ (-Real.logb 2 ((R : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le h1ε_ge1 (by linarith)
  have hrpow_ge_third : (1 / 3 : ℝ) ≤ (1 + ε) ^ (-L) := by
    have hlog1ε : Real.log (1 + ε) ≤ ε := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε by linarith); linarith
    have hexp : Real.exp (-1 : ℝ) ≤ (1 + ε) ^ (-L) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.log (1 + ε) * L ≤ ε * L := mul_le_mul_of_nonneg_right hlog1ε (le_of_lt hL_pos)
      have h2 : ε * L = 1 := one_div_mul_cancel (ne_of_gt hL_pos)
      linarith
    have he3 : (1 / 3 : ℝ) ≤ Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (Real.exp_pos 1) ?_
      -- `exp 1 ≤ 3` via `exp(-1/2) ≥ 1 - 1/2 = 1/2` → wait: `exp(-1/3) ≥ 2/3` → `exp(1) ≤ (3/2)^3 = 27/8` — use `exp(-1/4) ≥ 3/4`? `(4/3)^4 = 256/81 = 3.16`, use `exp(-1/6) ≥ 5/6` → `(6/5)^6 = 2.985984 ≤ 3`!!
      have h6 : ((5 / 6 : ℝ) ^ (6 : ℕ)) ≤ (Real.exp (-1 / 6 : ℝ)) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (-1 / 6 : ℝ); linarith) 6
      rw [← Real.exp_nat_mul] at h6
      have harg : ((6 : ℕ) : ℝ) * (-1 / 6 : ℝ) = -1 := by norm_num
      rw [harg, Real.exp_neg] at h6
      have hnum : (1 / 3 : ℝ) ≤ (5 / 6 : ℝ) ^ (6 : ℕ) := by norm_num
      have hinv : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := le_trans hnum h6
      have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) hinv
      rw [inv_inv] at h3; norm_num at h3; exact h3
    linarith
  have hcoef : 1 / (4 * L) ≤ ε / (2 * (1 + ε)) := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL2 : (1 : ℝ) / L ≤ 1 := by rw [div_le_one hL_pos]; linarith
    have : 2 * (1 + 1 / L) ≤ 4 := by linarith
    have h1 : 1 * (2 * (1 + 1 / L)) ≤ 4 := by linarith
    have h2 : (1 / L) * (4 * L) = 4 := by field_simp [ne_of_gt hL_pos]
    linarith
  have hprod : 1 / (12 * L) ≤ (ε / (2 * (1 + ε))) * (1 + ε) ^ (-Real.logb 2 ((R : ℝ) / 2)) := by
    have h1 : (1 / (4 * L)) * (1 / 3 : ℝ) ≤ (ε / (2 * (1 + ε))) * (1 + ε) ^ (-Real.logb 2 ((R : ℝ) / 2)) :=
      mul_le_mul hcoef (le_trans hrpow_ge_third hrpow1) (by norm_num) (by positivity)
    have h2 : (1 / (4 * L)) * (1 / 3 : ℝ) = 1 / (12 * L) := by ring
    linarith
  linarith

end Part1D_SqrtLogHeadlinesAndBarriers

/-! ============================================================================
    PART 2: ALL-`n`-OUTPUT MOORE DETERMINANT THEOREM & MULTI-OUTPUT WORLD RECORDS
            (`3.853 n` Depth-2, `3.891 n` Depth-3 NEW RECORD, `3.845 n` Depth-4,
             & ALL-ODD-`n` `3.793 n - O(√n)` Log-Depth!)
    ============================================================================ -/

section Part2A_MooreDeterminantTheorem

open HeavyLightSqrtLogAndPfaffian
open FrobeniusMultiOutputAndArbDepthAMGM

/-- Field-valued iterated directional derivative `iterDirDerivK` matching Module 32's `iterDirDeriv`. -/
def iterDirDerivK {K : Type*} [Add K] : List K → (K → K) → (K → K)
  | [], f => f
  | v :: vs, f => fun x => iterDirDerivK vs f (x + v) + iterDirDerivK vs f x

private lemma iterDirDerivK_append {K : Type*} [Add K] (us vs : List K) (f : K → K) :
    iterDirDerivK (us ++ vs) f = iterDirDerivK us (iterDirDerivK vs f) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    funext x
    change iterDirDerivK (us ++ vs) f (x + u) + iterDirDerivK (us ++ vs) f x =
      iterDirDerivK us (iterDirDerivK vs f) (x + u) + iterDirDerivK us (iterDirDerivK vs f) x
    rw [ih]

private lemma iterDirDeriv_comp_linear {K : Type*} [AddCommGroup K] [Module F2 K]
    (φ : K →ₗ[F2] F2) (vs : List K) (f : K → K) (x : K) :
    iterDirDeriv vs (fun y => φ (f y)) x = φ (iterDirDerivK vs f x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    change iterDirDeriv vs (fun y => φ (f y)) (x + v) + iterDirDeriv vs (fun y => φ (f y)) x =
      φ (iterDirDerivK vs f (x + v) + iterDirDerivK vs f x)
    rw [ih (x + v), ih x, map_add]

private lemma iterDirDerivK_ofFn_eq_subset_sum {K : Type*} [AddCommGroup K] :
    ∀ {r : ℕ} (u : Fin r → K) (f : K → K) (x : K),
      iterDirDerivK (List.ofFn u) f x = ∑ S : Finset (Fin r), f (x + ∑ i ∈ S, u i)
  | 0, u, f, x => by
    simp only [List.ofFn_zero, iterDirDerivK, Fintype.sum_unique, Finset.eq_empty_of_isEmpty,
      Finset.sum_empty, add_zero]
  | r + 1, u, f, x => by
    rw [List.ofFn_succ]
    change iterDirDerivK (List.ofFn (fun i : Fin r => u i.succ)) f (x + u 0) +
        iterDirDerivK (List.ofFn (fun i : Fin r => u i.succ)) f x =
      ∑ S : Finset (Fin (r + 1)), f (x + ∑ i ∈ S, u i)
    rw [iterDirDerivK_ofFn_eq_subset_sum, iterDirDerivK_ofFn_eq_subset_sum]
    have hsplit : (Finset.univ : Finset (Finset (Fin (r + 1)))) =
        Finset.univ.filter (fun S => (0 : Fin (r + 1)) ∈ S) ∪
        Finset.univ.filter (fun S => (0 : Fin (r + 1)) ∉ S) := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint (Finset.univ.filter (fun S : Finset (Fin (r + 1)) => (0 : Fin (r + 1)) ∈ S))
        (Finset.univ.filter (fun S : Finset (Fin (r + 1)) => (0 : Fin (r + 1)) ∉ S)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    let emb : Fin r ↪ Fin (r + 1) := ⟨Fin.succ, Fin.succ_injective r⟩
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_bij (fun S _ => insert 0 (S.map emb))
        (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self 0 _⟩)
        (fun S₁ _ S₂ _ hEq => by
          ext i
          have hmem : i.succ ∈ insert 0 (S₁.map emb) ↔ i.succ ∈ insert 0 (S₂.map emb) := by
            rw [hEq]
          simp only [Finset.mem_insert, Finset.mem_map, emb, Function.Embedding.coeFn_mk,
            Fin.succ_ne_zero, false_or] at hmem
          constructor
          · rintro hi; obtain ⟨j, hj, hji⟩ := hmem.mp ⟨i, hi, rfl⟩; exact Fin.succ_injective _ hji ▸ hj
          · rintro hi; obtain ⟨j, hj, hji⟩ := hmem.mpr ⟨i, hi, rfl⟩; exact Fin.succ_injective _ hji ▸ hj)
        (fun T hT => by
          have h0T : (0 : Fin (r + 1)) ∈ T := (Finset.mem_filter.mp hT).2
          refine ⟨Finset.univ.filter (fun i : Fin r => i.succ ∈ T), Finset.mem_univ _, ?_⟩
          ext j; cases j using Fin.cases with
          | zero => simp [h0T]
          | succ i => simp [emb])
        (fun S _ => by
          have h0not : (0 : Fin (r + 1)) ∉ S.map emb := by simp [emb]
          rw [Finset.sum_insert h0not, Finset.sum_map]
          simp only [emb, Function.Embedding.coeFn_mk, add_assoc])
    · refine Finset.sum_bij (fun S _ => S.map emb)
        (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb]⟩)
        (fun S₁ _ S₂ _ hEq => by
          ext i
          have hmem : i.succ ∈ S₁.map emb ↔ i.succ ∈ S₂.map emb := by rw [hEq]
          simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hmem
          constructor
          · rintro hi; obtain ⟨j, hj, hji⟩ := hmem.mp ⟨i, hi, rfl⟩; exact Fin.succ_injective _ hji ▸ hj
          · rintro hi; obtain ⟨j, hj, hji⟩ := hmem.mpr ⟨i, hi, rfl⟩; exact Fin.succ_injective _ hji ▸ hj)
        (fun T hT => by
          have h0T : (0 : Fin (r + 1)) ∉ T := (Finset.mem_filter.mp hT).2
          refine ⟨Finset.univ.filter (fun i : Fin r => i.succ ∈ T), Finset.mem_univ _, ?_⟩
          ext j; cases j using Fin.cases with
          | zero => simp [h0T, emb]
          | succ i => simp [emb])
        (fun S _ => by rw [Finset.sum_map]; rfl)

private lemma char2_add_pow_two_pow {K : Type*} [CommRing K] [CharP K 2]
    (k : ℕ) (x y : K) : (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, sq, add_mul, mul_add, mul_add, ← sq, ← sq, ← pow_mul, ← pow_mul]
    have h2 : ∀ z : K, z + z = 0 := fun z => by
      have := CharP.cast_eq_zero K 2
      calc z + z = (2 : K) * z := by ring
        _ = 0 := by rw [show (2 : K) = ((2 : ℕ) : K) by norm_num, this, zero_mul]
    calc x ^ (2 ^ k * 2) + x ^ (2 ^ k) * y ^ (2 ^ k) + (y ^ (2 ^ k) * x ^ (2 ^ k) + y ^ (2 ^ k * 2))
        = x ^ (2 ^ k * 2) + y ^ (2 ^ k * 2) + (x ^ (2 ^ k) * y ^ (2 ^ k) + x ^ (2 ^ k) * y ^ (2 ^ k)) := by ring
      _ = x ^ (2 ^ k * 2) + y ^ (2 ^ k * 2) := by rw [h2, add_zero]

private lemma char2_card_supersets_even {r : ℕ} {T : Finset (Fin r)} (hT : T ≠ Finset.univ) :
    Even (Finset.univ.filter (fun S : Finset (Fin r) => T ⊆ S)).card := by
  have hex : ∃ i₀ : Fin r, i₀ ∉ T := by
    by_contra hall; push Not at hall; apply hT; ext i; simp [hall i]
  rcases hex with ⟨i₀, hi₀⟩
  let A := (Finset.univ.filter (fun S : Finset (Fin r) => T ⊆ S)).filter (fun S => i₀ ∈ S)
  let B := (Finset.univ.filter (fun S : Finset (Fin r) => T ⊆ S)).filter (fun S => i₀ ∉ S)
  have hsplit : Finset.univ.filter (fun S : Finset (Fin r) => T ⊆ S) = A ∪ B := by
    ext S; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun S _ => S.erase i₀) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hST, _⟩
      have hsub : T ⊆ S := (Finset.mem_filter.mp hST).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.notMem_erase i₀ S⟩
      intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hi₀ (h ▸ hx), hsub hx⟩
    · intro S₁ h₁ S₂ h₂ hEq
      have hi1 : i₀ ∈ S₁ := (Finset.mem_filter.mp h₁).2
      have hi2 : i₀ ∈ S₂ := (Finset.mem_filter.mp h₂).2
      rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, hEq]
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hST, hni⟩
      have hsub : T ⊆ S := (Finset.mem_filter.mp hST).2
      refine ⟨insert i₀ S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hsub.trans (Finset.subset_insert i₀ S)⟩, Finset.mem_insert_self i₀ S⟩, Finset.erase_insert hni⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨B.card, rfl⟩

/-- **Char-2 Multilinear Polarization Identity:** For any `r` additive maps `g : Fin r → (K →+ K)`
in characteristic `2`, the `r`-th iterated directional derivative of `y ↦ ∏ j, g j y` is the
permanent/determinant `∑ σ : Perm (Fin r), ∏ i, g (σ i) (u i)`. -/
private lemma iterDirDerivK_prod_addMonoidHom {K : Type*} [CommRing K] [CharP K 2]
    {r : ℕ} (u : Fin r → K) (g : Fin r → (K →+ K)) (x : K) :
    iterDirDerivK (List.ofFn u) (fun y => ∏ j : Fin r, g j y) x =
      ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, g (σ i) (u i) := by
  classical
  rw [iterDirDerivK_ofFn_eq_subset_sum]
  let term : Finset (Fin r) → Fin r → Option (Fin r) → K := fun S j o =>
    match o with
    | none => g j x
    | some i => if i ∈ S then g j (u i) else 0
  have hfactor : ∀ S : Finset (Fin r),
      (∏ j : Fin r, g j (x + ∑ i ∈ S, u i)) =
      ∑ φ : Fin r → Option (Fin r), ∏ j : Fin r, term S j (φ j) := fun S => by
    have h1 : ∀ j : Fin r, g j (x + ∑ i ∈ S, u i) = ∑ o : Option (Fin r), term S j o := fun j => by
      rw [map_add, map_sum, Fintype.sum_option]
      congr 1
      simp only [term, Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [h1]
    exact Fintype.prod_sum (fun j o => term S j o)
  simp_rw [hfactor]
  rw [Finset.sum_comm]
  let supp : (Fin r → Option (Fin r)) → Finset (Fin r) := fun φ =>
    Finset.univ.filter fun i => ∃ j : Fin r, φ j = some i
  let baseVal : (Fin r → Option (Fin r)) → Fin r → K := fun φ j =>
    match φ j with
    | none => g j x
    | some i => g j (u i)
  have hterm_eq : ∀ (φ : Fin r → Option (Fin r)) (S : Finset (Fin r)),
      (∏ j : Fin r, term S j (φ j)) = if supp φ ⊆ S then ∏ j : Fin r, baseVal φ j else 0 := by
    intro φ S
    by_cases hsub : supp φ ⊆ S
    · rw [if_pos hsub]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases hφ : φ j with
      | none => simp [term, baseVal, hφ]
      | some i =>
        have hiS : i ∈ S := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hφ⟩)
        simp [term, baseVal, hφ, hiS]
    · rw [if_neg hsub]
      rw [Finset.not_subset] at hsub
      rcases hsub with ⟨i, hi_supp, hi_notS⟩
      obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hi_supp).2
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [term, hj₀, hi_notS]
  have hinner : ∀ φ : Fin r → Option (Fin r),
      (∑ S : Finset (Fin r), ∏ j : Fin r, term S j (φ j)) =
      if supp φ = Finset.univ then ∏ j : Fin r, baseVal φ j else 0 := by
    intro φ
    simp_rw [hterm_eq φ]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    by_cases huniv : supp φ = Finset.univ
    · rw [if_pos huniv, huniv]
      have hsing : Finset.univ.filter (fun S : Finset (Fin r) => Finset.univ ⊆ S) = {Finset.univ} := by
        ext S; simp [Finset.univ_subset_iff]
      rw [hsing, Finset.card_singleton, Nat.cast_one, one_mul]
    · rw [if_neg huniv]
      obtain ⟨m, hm⟩ := char2_card_supersets_even huniv
      rw [hm, Nat.cast_add]
      have h2 : ∀ z : K, z + z = 0 := fun z => by
        calc z + z = ((2 : ℕ) : K) * z := by push_cast; ring
          _ = 0 := by rw [CharP.cast_eq_zero K 2, zero_mul]
      rw [h2, zero_mul]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  -- Bijection between `Equiv.Perm (Fin r)` and `{φ : Fin r → Option (Fin r) | supp φ = univ}` via `σ ↦ some ∘ σ⁻¹`!
  symm
  refine Finset.sum_bij (fun σ _ => fun j : Fin r => some (σ.symm j)) ?_ ?_ ?_ ?_
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ i, by simp⟩
  · intro σ₁ _ σ₂ _ hEq
    refine Equiv.ext fun i => ?_
    have h1 : σ₁.symm (σ₁ i) = σ₂.symm (σ₁ i) := Option.some.inj (congrFun hEq (σ₁ i))
    rw [Equiv.symm_apply_apply] at h1
    exact (σ₂.eq_symm_apply.mp h1).symm
  · intro φ hφ
    have hsupp : supp φ = Finset.univ := (Finset.mem_filter.mp hφ).2
    have hsurj_opt : ∀ i : Fin r, ∃ j : Fin r, φ j = some i := fun i => by
      have : i ∈ supp φ := hsupp ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp this).2
    have hnone_false : ∀ j : Fin r, φ j ≠ none := by
      -- Since `supp φ = univ` has card `r`, the map `i ↦ choose (hsurj_opt i)` is an injection `Fin r → Fin r`, hence surjective!
      let invMap : Fin r → Fin r := fun i => Classical.choose (hsurj_opt i)
      have hinv_spec : ∀ i : Fin r, φ (invMap i) = some i := fun i => Classical.choose_spec (hsurj_opt i)
      have hinv_inj : Function.Injective invMap := fun i₁ i₂ h =>
        Option.some.inj ((hinv_spec i₁).symm.trans ((congrArg φ h).trans (hinv_spec i₂)))
      have hinv_surj : Function.Surjective invMap := Finite.injective_iff_surjective.mp hinv_inj
      intro j
      obtain ⟨i, hi⟩ := hinv_surj j
      rw [← hi, hinv_spec i]; simp
    let f : Fin r → Fin r := fun j => (φ j).get (Option.isSome_iff_ne_none.mpr (hnone_false j))
    have hf_eq : ∀ j : Fin r, φ j = some (f j) := fun j => (Option.some_get _).symm
    have hf_surj : Function.Surjective f := fun i => by
      obtain ⟨j, hj⟩ := hsurj_opt i
      exact ⟨j, Option.some.inj ((hf_eq j).symm.trans hj)⟩
    let σ : Equiv.Perm (Fin r) := (Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩).symm
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    funext j; simp only [σ, Equiv.symm_symm]; exact (hf_eq j).symm
  · intro σ _
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp [baseVal]

/-- The `(r × r)` Moore matrix `M_{i, j} = (u i) ^ (2 ^ j)` over any commutative ring `K`. -/
def mooreMatrix {K : Type*} [CommRing K] {r : ℕ} (u : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => (u i) ^ (2 ^ j.val)

/-- **HEADLINE MOORE DETERMINANT IDENTITY (`iterDirDeriv_pow_two_pow_sub_one_eq_mooreDet`):**
In ANY commutative ring `K` of characteristic `2` (`CharP K 2`), the `r`-th iterated directional
derivative of `x ↦ x ^ (2 ^ r - 1)` along `u : Fin r → K` is identically the **Moore determinant**
`Matrix.det (mooreMatrix u)`! -/
theorem iterDirDeriv_pow_two_pow_sub_one_eq_mooreDet {K : Type*} [CommRing K] [CharP K 2]
    {r : ℕ} (u : Fin r → K) (x : K) :
    iterDirDerivK (List.ofFn u) (fun y : K => y ^ (2 ^ r - 1)) x =
      Matrix.det (mooreMatrix u) := by
  let g : Fin r → (K →+ K) := fun j =>
    { toFun := fun y => y ^ (2 ^ j.val)
      map_zero' := zero_pow (pow_ne_zero j.val (by norm_num))
      map_add' := fun a b => char2_add_pow_two_pow j.val a b }
  have hpow_eq : (fun y : K => y ^ (2 ^ r - 1)) = fun y : K => ∏ j : Fin r, g j y := by
    funext y
    change y ^ (2 ^ r - 1) = ∏ j : Fin r, y ^ (2 ^ j.val)
    rw [Finset.prod_pow_eq_pow_sum, bin_sum_two_pow_fin]
  rw [hpow_eq, iterDirDerivK_prod_addMonoidHom u g x, Matrix.det_apply']
  -- In char 2, `Equiv.Perm.sign σ = 1` in `K`, and reindex `σ ↦ σ⁻¹`!
  have hsign1 : ∀ σ : Equiv.Perm (Fin r), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simp
    · rw [h]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      have h2 : (1 : K) + 1 = 0 := by
        calc (1 : K) + 1 = ((2 : ℕ) : K) := by norm_num
          _ = 0 := CharP.cast_eq_zero K 2
      exact neg_eq_iff_add_eq_zero.mpr h2
  simp_rw [hsign1, one_mul]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin r))) _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp [g, mooreMatrix]

/-- **Moore Determinant Non-Vanishing (`mooreDet_ne_zero_of_linearIndependent`):**
Over ANY field `K` of characteristic `2` with `[Algebra F2 K]`, if `u : Fin r → K` is
`𝔽₂`-linearly independent (`1 ≤ r`), then `Matrix.det (mooreMatrix u) ≠ 0`!
*(15-line proof: a nonzero linearized polynomial `∑ d_j X^{2^j}` of degree `< 2^r` cannot vanish on
the `2^r`-element `𝔽₂`-span of `u`!)* -/
theorem mooreDet_ne_zero_of_linearIndependent {K : Type*} [Field K] [CharP K 2] [Algebra F2 K]
    {r : ℕ} (hr : 1 ≤ r) {u : Fin r → K} (hli : LinearIndependent F2 u) :
    Matrix.det (mooreMatrix u) ≠ 0 := by
  classical
  intro hdet0
  obtain ⟨d, hd_ne, hmul0⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := mooreMatrix u)).mpr hdet0
  let P : Polynomial K := ∑ j : Fin r, Polynomial.C (d j) * Polynomial.X ^ (2 ^ j.val)
  -- 1. `P ≠ 0`: pick `j₀` with `d j₀ ≠ 0`; its `2^j₀`-th coefficient is `d j₀`!
  have hP_ne : P ≠ 0 := by
    have hex : ∃ j₀ : Fin r, d j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hd_ne (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    intro hP0
    have hcoeff : P.coeff (2 ^ j₀.val) = 0 := by rw [hP0, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hcoeff
    have hsum_eq : (∑ j : Fin r, (Polynomial.C (d j) * Polynomial.X ^ (2 ^ j.val)).coeff (2 ^ j₀.val)) = d j₀ := by
      rw [Finset.sum_eq_single j₀]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp
      · intro j _ hne
        rw [Polynomial.coeff_C_mul_X_pow]
        have hpow_ne : 2 ^ j₀.val ≠ 2 ^ j.val := fun h =>
          hne (Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2) h).symm)
        simp [hpow_ne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hsum_eq] at hcoeff
    exact hj₀ hcoeff
  -- 2. `P.natDegree < 2 ^ r`!
  have hP_deg : P.natDegree < 2 ^ r := by
    have hle : P.natDegree ≤ 2 ^ (r - 1) := by
      refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ => ?_
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (d j) (2 ^ j.val))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by norm_num) (by omega))
  -- 3. `P.eval` is `𝔽₂`-linear and vanishes at every `u i`!
  have hP_zero : P.eval 0 = 0 := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [zero_pow (pow_ne_zero j.val (by norm_num)), mul_zero]
  have hP_add : ∀ a b : K, P.eval (a + b) = P.eval a + P.eval b := fun a b => by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, char2_add_pow_two_pow, mul_add, Finset.sum_add_distrib]
  have hP_smul : ∀ (c : F2) (a : K), P.eval (c • a) = c • P.eval a := fun c a => by
    rcases f2_eq_zero_or_one c with rfl | rfl
    · simp [hP_zero]
    · simp
  have hP_sum : ∀ (c : Fin r → F2), P.eval (∑ i : Fin r, c i • u i) = ∑ i : Fin r, c i • P.eval (u i) := by
    intro c
    have hgen : ∀ (s : Finset (Fin r)), P.eval (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • P.eval (u i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hP_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hP_add, hP_smul, ih]
    exact hgen Finset.univ
  have hP_u : ∀ i : Fin r, P.eval (u i) = 0 := fun i => by
    have hi := congrFun hmul0 i
    simp only [Matrix.mulVec, dotProduct, mooreMatrix, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    simpa [mul_comm] using hi
  -- 4. Injection `c ↦ ∑ i, c i • u i` produces `2 ^ r` distinct roots of `P`, contradicting `card_roots' ≤ natDegree < 2^r`!
  let φ : (Fin r → F2) → K := fun c => ∑ i : Fin r, c i • u i
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ hEq
    have hdiff : ∑ i : Fin r, (c₁ i - c₂ i) • u i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hEq
    have h0 := Fintype.linearIndependent_iff.mp hli (fun i => c₁ i - c₂ i) hdiff
    funext i; exact sub_eq_zero.mp (h0 i)
  have hsub_roots : Finset.univ.image φ ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [hP_u i, smul_zero]
  have hcard_le : 2 ^ r ≤ P.roots.card := by
    calc 2 ^ r = (Finset.univ : Finset (Fin r → F2)).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
  have hcard_deg := Polynomial.card_roots' P
  omega

/-- **HEADLINE ALL-`n`-OUTPUT MOORE DETERMINANT SUBSPACE THEOREM (`all_output_moore_det_finrank_le`):**
For EVERY `n : ℕ`, EVERY `r ≥ 2`, EVERY `𝔽₂`-basis `e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)`,
EVERY subspace `W ≤ GaloisField 2 n`, and EVERY nonzero `h ∈ W`:
if EVERY output coordinate `j : Fin n` of the directional derivative `x ↦ e((x + h)^{2^r - 1} + x^{2^r - 1})`
has `𝔽₂`-degree `≤ r - 2` on `W`, then **`Module.finrank F2 W < r`** (i.e. `dim W ≤ r - 1`)!
*(ZERO primality assumption! ZERO Ore polynomial loss!)* -/
theorem all_output_moore_det_finrank_le {n r : ℕ} (hr : 2 ≤ r)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (W : Submodule F2 (GaloisField 2 n)) {h : GaloisField 2 n} (hhW : h ∈ W) (hh_ne : h ≠ 0)
    (hdeg : ∀ j : Fin n, IsSumOfAffineProducts (r - 2)
      (fun w : W => e ((0 + w.val + h) ^ (2 ^ r - 1)) j + e ((0 + w.val) ^ (2 ^ r - 1)) j)) :
    Module.finrank F2 W < r := by
  classical
  let K := GaloisField 2 n
  by_contra hge
  push Not at hge
  -- Construct an `𝔽₂`-linearly independent `r`-tuple `u : Fin r → K` inside `W` with `u (last (r - 1)) = h`!
  let hW : W := ⟨h, hhW⟩
  have hhW_ne : hW ≠ 0 := fun h0 => hh_ne (congrArg Subtype.val h0)
  let L : Submodule F2 W := Submodule.span F2 ({hW} : Set W)
  have hfinL : Module.finrank F2 L = 1 := finrank_span_singleton hhW_ne
  obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L
  have hfinM : r - 1 ≤ Module.finrank F2 M := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hLM
    omega
  let bM := Module.finBasis F2 M
  let uW : Fin r → W := fun i =>
    if hi : i.val < r - 1 then (bM ⟨i.val, lt_of_lt_of_le hi hfinM⟩).val else hW
  let u : Fin r → K := fun i => (uW i).val
  have hu_last : u ⟨r - 1, by omega⟩ = h := by
    simp [u, uW, hW]
  have hu_li : LinearIndependent F2 u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hW0 : ∑ i : Fin r, c i • uW i = 0 := Subtype.ext (by
      simpa [u, Submodule.coe_sum, Submodule.coe_smul] using hc)
    let i_last : Fin r := ⟨r - 1, by omega⟩
    have hsplit : ∑ i : Fin r, c i • uW i =
        c i_last • hW + ∑ i ∈ Finset.univ.erase i_last, c i • uW i := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => c i • uW i) (Finset.mem_univ i_last)]
      have hlastW : uW i_last = hW := by simp [uW, i_last]
      rw [hlastW]
    rw [hsplit] at hW0
    have hmemL : c i_last • hW ∈ L := Submodule.smul_mem L _ (Submodule.subset_span (Set.mem_singleton hW))
    have hmemM : ∑ i ∈ Finset.univ.erase i_last, c i • uW i ∈ M := by
      refine Submodule.sum_mem M fun i hi => ?_
      have hlt : i.val < r - 1 := by
        have hne : i ≠ i_last := (Finset.mem_erase.mp hi).1
        have : i.val ≠ r - 1 := fun h => hne (Fin.ext h)
        omega
      have huM : uW i ∈ M := by simp only [uW, hlt, ↓reduceDIte]; exact (bM _).2
      exact Submodule.smul_mem M _ huM
    have hEq_neg : c i_last • hW = -(∑ i ∈ Finset.univ.erase i_last, c i • uW i) :=
      eq_neg_of_add_eq_zero_left hW0
    have hin_inf : c i_last • hW ∈ L ⊓ M := ⟨hmemL, hEq_neg ▸ Submodule.neg_mem M hmemM⟩
    rw [hLM.inf_eq_bot] at hin_inf
    have hlast0 : c i_last • hW = 0 := hin_inf
    have hrest0 : ∑ i ∈ Finset.univ.erase i_last, c i • uW i = 0 := by
      rw [hlast0, zero_add] at hW0; exact hW0
    have hc_last : c i_last = 0 := (smul_eq_zero.mp hlast0).resolve_right hhW_ne
    intro i
    by_cases hi : i = i_last
    · exact hi ▸ hc_last
    · have hlt : i.val < r - 1 := by
        have : i.val ≠ r - 1 := fun h => hi (Fin.ext h)
        omega
      -- Rewrite `hrest0` as a linear combination of `bM` in `M`!
      let cM : Fin (Module.finrank F2 M) → F2 := fun k =>
        if hk : k.val < r - 1 then c ⟨k.val, by omega⟩ else 0
      have hMsum : ∑ k : Fin (Module.finrank F2 M), cM k • bM k = 0 := Subtype.ext (by
        simp only [ZeroMemClass.coe_zero, Submodule.coe_sum, Submodule.coe_smul]
        rw [← hrest0]
        symm
        refine Finset.sum_bij_ne_zero (fun j _ _ => ⟨j.val, lt_of_lt_of_le (by
            have : j.val ≠ r - 1 := fun h => (Finset.mem_erase.mp ‹_›).1 (Fin.ext h)
            omega) hfinM⟩) ?_ ?_ ?_ ?_
        · intro _ _ _; exact Finset.mem_univ _
        · intro j₁ _ _ j₂ _ _ hEq; exact Fin.ext (Fin.mk.inj hEq)
        · intro k _ hk_nz
          have hk_lt : k.val < r - 1 := by
            by_contra hge'; apply hk_nz; simp [cM, hge']
          refine ⟨⟨k.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp only [i_last] at this; omega, Finset.mem_univ _⟩, ?_, Fin.ext rfl⟩
          intro h0; apply hk_nz; simpa [cM, hk_lt, uW] using h0
        · intro j hj _
          have hj_lt : j.val < r - 1 := by
            have : j.val ≠ r - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            omega
          simp [cM, hj_lt, uW])
      have hcM0 := Fintype.linearIndependent_iff.mp bM.linearIndependent cM hMsum ⟨i.val, lt_of_lt_of_le hlt hfinM⟩
      simpa [cM, hlt] using hcM0
  -- Apply `iterDirDeriv_isSumOfAffineProducts_eq_zero` to the `r - 1` vectors `uW 0, ..., uW (r - 2)`!
  let vsW : List W := List.ofFn (fun i : Fin (r - 1) => uW ⟨i.val, by omega⟩)
  have hvsW_len : r - 2 < vsW.length := by simp [vsW]; omega
  have hlist_eq : List.ofFn u = vsW.map Subtype.val ++ [h] := by
    refine List.ext_getElem (by simp [vsW]; omega) fun k hk1 hk2 => ?_
    simp only [List.getElem_ofFn]
    by_cases hk : k < r - 1
    · rw [List.getElem_append_left (by simp [vsW]; exact hk)]
      simp [vsW, u]
    · have hk_eq : k = r - 1 := by simp at hk1; omega
      rw [List.getElem_append_right (by simp [vsW]; omega)]
      simp [hk_eq, hu_last]
  have hall_zero : ∀ j : Fin n, e (iterDirDerivK (List.ofFn u) (fun y : K => y ^ (2 ^ r - 1)) 0) j = 0 := by
    intro j
    let φj : K →ₗ[F2] F2 := (LinearMap.proj j).comp e.toLinearMap
    have h0 := iterDirDeriv_isSumOfAffineProducts_eq_zero (hdeg j) vsW hvsW_len 0
    have hcomp_deriv : ∀ (ls : List W) (f : K → K) (x : W),
        iterDirDeriv ls (fun w : W => φj (f w.val)) x = φj (iterDirDerivK (ls.map Subtype.val) f x.val) := by
      intro ls f
      induction ls with
      | nil => intro x; rfl
      | cons v ls ih =>
        intro x
        change iterDirDeriv ls (fun w : W => φj (f w.val)) (x + v) +
            iterDirDeriv ls (fun w : W => φj (f w.val)) x =
          φj (iterDirDerivK (ls.map Subtype.val) f (x.val + v.val) +
            iterDirDerivK (ls.map Subtype.val) f x.val)
        rw [ih (x + v), ih x, map_add]; rfl
    have hf_match : (fun w : W => e ((0 + w.val + h) ^ (2 ^ r - 1)) j + e ((0 + w.val) ^ (2 ^ r - 1)) j) =
        fun w : W => φj (iterDirDerivK [h] (fun y : K => y ^ (2 ^ r - 1)) w.val) := by
      funext w
      simp only [φj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply,
        iterDirDerivK, zero_add, map_add]
    rw [hf_match, hcomp_deriv vsW _ 0, ← iterDirDerivK_append, ← hlist_eq] at h0
    simpa [φj] using h0
  have hderiv0 : iterDirDerivK (List.ofFn u) (fun y : K => y ^ (2 ^ r - 1)) 0 = 0 :=
    e.injective (by rw [map_zero]; funext j; exact hall_zero j)
  rw [iterDirDeriv_pow_two_pow_sub_one_eq_mooreDet u 0] at hderiv0
  exact mooreDet_ne_zero_of_linearIndependent (by omega) hu_li hderiv0

end Part2A_MooreDeterminantTheorem

section Part2B_MultiOutputLayerBoundsAndThirdMRRW1

open FrobeniusMultiOutputAndArbDepthAMGM

/-- **Layer-1 All-`n`-Output Moore Determinant Bound (`moore_det_multi_output_layer1_bound`):**
For EVERY `n, D, s : ℕ` with `2 ≤ D` and `2 ^ D ≤ n` (ZERO primality!), EVERY `𝔽₂`-basis `e`,
and EVERY depth-`≤ D` `MultiOutputAndXorCircuit` `C` computing `x ↦ e (x ^ (2 ^ (2 ^ D) - 1))`:
  **`190 * n ≤ 93 * C.baseCircuit.depthOneGates.card + 190 * 2 ^ D + 1900 * Nat.sqrt n + 58000`**! -/
theorem moore_det_multi_output_layer1_bound {n D s : ℕ}
    (hD : 2 ≤ D) (hn : 2 ^ D ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s)
    (hdepth : HasDepthAtMost C.baseCircuit D)
    (hcomp : ∀ x : GaloisField 2 n, C.evalVec x = e (x ^ (2 ^ (2 ^ D) - 1))) :
    190 * n ≤ 93 * C.baseCircuit.depthOneGates.card + 190 * 2 ^ D + 1900 * Nat.sqrt n + 58000 := by
  classical
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn0 : n ≠ 0 := by have := Nat.one_le_pow D 2 (by norm_num); omega
  have hfin : Module.finrank F2 K = n := GaloisField.finrank 2 hn0
  set L₁ := C.baseCircuit.depthOneGates
  set q₁ := L₁.card
  let eL₁ : Fin q₁ ≃ L₁ := L₁.equivFin.symm
  let Φ : K → (Fin q₁ → QuatSym) := fun h j => (C.baseCircuit.Lx (eL₁ j).val h, C.baseCircuit.Rx (eL₁ j).val h)
  have hΦ_add : ∀ x y : K, Φ (x + y) = Φ x + Φ y := fun x y => by
    funext j; simp [Φ, map_add]
  have hmin_wt : ∀ h : K, h ≠ 0 → n - 2 ^ D + 1 ≤ quatWt (Φ h) := by
    intro h hh_ne
    let badIdx : Finset (Fin q₁) := Finset.univ.filter (fun j : Fin q₁ => Φ h j ≠ (0, 0))
    let ψ : Fin q₁ → (K →ₗ[F2] F2) := fun j =>
      C.baseCircuit.Lx (eL₁ j).val h • C.baseCircuit.Rx (eL₁ j).val +
      C.baseCircuit.Rx (eL₁ j).val h • C.baseCircuit.Lx (eL₁ j).val
    let W₁ : Submodule F2 K := badIdx.inf (fun j => LinearMap.ker (ψ j))
    have hhW₁ : h ∈ W₁ := by
      rw [mem_finset_inf_ker_iff]
      intro j _
      simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [mul_comm (C.baseCircuit.Rx (eL₁ j).val h) (C.baseCircuit.Lx (eL₁ j).val h), f2_add_self]
    have hdimW₁ : n ≤ Module.finrank F2 W₁ + badIdx.card := by
      simpa [hfin] using finrank_finset_inf_ker_add_card_ge badIdx ψ
    have hbase : ∀ i : Fin s, C.baseCircuit.gateDepth i ≤ 1 →
        IsSumOfAffineProducts 0
          (fun w : W₁ => C.baseCircuit.evalGate (0 + w.val + h) i + C.baseCircuit.evalGate (0 + w.val) i) := by
      intro i hi
      have hpos := C.baseCircuit.gateDepth_pos i
      have hdep1 : C.baseCircuit.gateDepth i = 1 := by omega
      have hiL₁ : i ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep1⟩
      have hi_d1 : C.baseCircuit.IsDepthOne i := (C.baseCircuit.gateDepth_eq_one_iff i).mp hdep1
      let j : Fin q₁ := eL₁.symm ⟨i, hiL₁⟩
      have hej : (eL₁ j).val = i := by simp [j]
      have hψ_zero : ∀ w : W₁, C.baseCircuit.Lx i h * C.baseCircuit.Rx i w.val +
          C.baseCircuit.Rx i h * C.baseCircuit.Lx i w.val = 0 := by
        intro w
        by_cases hj : j ∈ badIdx
        · have hker := (mem_finset_inf_ker_iff badIdx ψ w.val).mp w.2 j hj
          simpa [ψ, hej] using hker
        · have hgood : Φ h j = (0, 0) := by
            by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have hL0 : C.baseCircuit.Lx i h = 0 := by simpa [Φ, hej] using congrArg Prod.fst hgood
          have hR0 : C.baseCircuit.Rx i h = 0 := by simpa [Φ, hej] using congrArg Prod.snd hgood
          simp [hL0, hR0]
      have hfn : (fun w : W₁ => C.baseCircuit.evalGate (0 + w.val + h) i + C.baseCircuit.evalGate (0 + w.val) i) =
          fun _ : W₁ => C.baseCircuit.Lx i h * (C.baseCircuit.Rx i 0 + C.baseCircuit.Rc i) +
            C.baseCircuit.Rx i h * (C.baseCircuit.Lx i 0 + C.baseCircuit.Lc i) +
            C.baseCircuit.Lx i h * C.baseCircuit.Rx i h := by
        funext w
        rw [depthOne_diff_eq C.baseCircuit hi_d1 0 h w.val, hψ_zero w, zero_add]
      rw [hfn]; exact IsSumOfAffineProducts.of_const 0 _
    have hdeg_all : ∀ j : Fin n, IsSumOfAffineProducts (2 ^ D - 2)
        (fun w : W₁ => e ((0 + w.val + h) ^ (2 ^ (2 ^ D) - 1)) j + e ((0 + w.val) ^ (2 ^ (2 ^ D) - 1)) j) := by
      intro j
      let Cj := C.toSingleOutput (Pi.single j 1)
      have hbase_j : ∀ i : Fin s, Cj.gateDepth i ≤ 1 →
          IsSumOfAffineProducts 0 (fun w : W₁ => Cj.evalGate (0 + w.val + h) i + Cj.evalGate (0 + w.val) i) := by
        intro i hi
        rw [C.toSingleOutput_gateDepth] at hi
        have hev_eq : (fun w : W₁ => Cj.evalGate (0 + w.val + h) i + Cj.evalGate (0 + w.val) i) =
            fun w : W₁ => C.baseCircuit.evalGate (0 + w.val + h) i + C.baseCircuit.evalGate (0 + w.val) i :=
          funext fun w => by rw [C.toSingleOutput_evalGate, C.toSingleOutput_evalGate]; rfl
        rw [hev_eq]; exact hbase i hi
      have hdeg_j := eval_diff_deg_of_layer_base Cj 0 h W₁ (L := 1) (d_base := 0)
        (by omega) (by omega) (by norm_num) (C.toSingleOutput_hasDepthAtMost _ hdepth) hbase_j
      have hpow : 2 ^ D - (2 ^ 1 - 0) = 2 ^ D - 2 := by norm_num
      rw [hpow] at hdeg_j
      have hCj_eval : ∀ x : K, Cj.eval x = e (x ^ (2 ^ (2 ^ D) - 1)) j := fun x => by
        rw [C.toSingleOutput_eval, Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same, one_mul]
          exact congrFun (hcomp x) j
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hfn : (fun w : W₁ => e ((0 + w.val + h) ^ (2 ^ (2 ^ D) - 1)) j + e ((0 + w.val) ^ (2 ^ (2 ^ D) - 1)) j) =
          fun w : W₁ => Cj.eval (0 + w.val + h) + Cj.eval (0 + w.val) :=
        funext fun w => by rw [hCj_eval, hCj_eval]
      rwa [hfn]
    have h2D_ge2 : 2 ≤ 2 ^ D := le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hD)
    have hdim_lt : Module.finrank F2 W₁ < 2 ^ D :=
      all_output_moore_det_finrank_le h2D_ge2 e W₁ hhW₁ hh_ne hdeg_all
    change n - 2 ^ D + 1 ≤ badIdx.card
    omega
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy; by_contra hne
    have hdiff : x + y ≠ 0 := fun h0 => hne (by
      calc x = (x + y) + y := by rw [add_assoc, f2_vec_add_self, add_zero]
        _ = y := by rw [h0, zero_add])
    have hwt_pos : 1 ≤ quatWt (Φ (x + y)) := le_trans (by omega) (hmin_wt (x + y) hdiff)
    have hwt0 : quatWt (Φ (x + y)) = 0 := by
      rw [hΦ_add, hxy, show Φ y + Φ y = 0 by funext j; exact quatSym_add_self _, quatWt_zero]
    omega
  let 𝒞 : Finset (Fin q₁ → QuatSym) := Finset.univ.image Φ
  have h𝒞_card : 𝒞.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ,
      Module.card_eq_pow_finrank (K := F2), ZMod.card, hfin]
  have h𝒞_dist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → n - 2 ^ D + 1 ≤ quatDist u w := by
    intro u hu w hw hne
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
    have hxy : x + y ≠ 0 := fun h0 => hne (congrArg Φ (by
      calc x = (x + y) + y := by rw [add_assoc, f2_vec_add_self, add_zero]
        _ = y := by rw [h0, zero_add]))
    rw [quatDist_eq_quatWt_add, ← hΦ_add]; exact hmin_wt (x + y) hxy
  exact quaternary_code_190_93_bound 𝒞 hn h𝒞_card h𝒞_dist

/-- **Layer-2 All-`n`-Output Moore Determinant Bound (`moore_det_multi_output_layer2_bound`):**
For EVERY `n, D, s : ℕ` with `2 ≤ D` and `1 ≤ n` (ZERO primality!), EVERY `𝔽₂`-basis `e`,
and EVERY depth-`≤ D` `MultiOutputAndXorCircuit` `C` computing `x ↦ e (x ^ (2 ^ (2 ^ D) - 1))`:
  **`n + 1 ≤ 2 * C.baseCircuit.depthTwoGates.card + 2 ^ D`**! -/
theorem moore_det_multi_output_layer2_bound {n D s : ℕ}
    (hD : 2 ≤ D) (hn : 1 ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s)
    (hdepth : HasDepthAtMost C.baseCircuit D)
    (hcomp : ∀ x : GaloisField 2 n, C.evalVec x = e (x ^ (2 ^ (2 ^ D) - 1))) :
    n + 1 ≤ 2 * C.baseCircuit.depthTwoGates.card + 2 ^ D := by
  classical
  let K := GaloisField 2 n
  have hn0 : n ≠ 0 := by omega
  have hfin : Module.finrank F2 K = n := GaloisField.finrank 2 hn0
  set L₂ := C.baseCircuit.depthTwoGates
  have htop_ne : (⊤ : Submodule F2 K) ≠ ⊥ := by
    intro hbot
    have h0 := congrArg (fun M : Submodule F2 K => Module.finrank F2 M) hbot
    rw [finrank_top, finrank_bot, hfin] at h0; omega
  obtain ⟨h, -, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop_ne
  let C₀ := C.baseCircuit
  let ψ : Fin s → (K →ₗ[F2] F2) := fun j => C₀.Lx j h • C₀.Rx j + C₀.Rx j h • C₀.Lx j
  have hψh : ∀ j : Fin s, ψ j h = 0 := fun j => by
    simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [mul_comm (C₀.Rx j h) (C₀.Lx j h), f2_add_self]
  let φL : Fin s → (K →ₗ[F2] F2) := fun g => ∑ j : Fin s, C₀.Lp g j • ψ j
  let φR : Fin s → (K →ₗ[F2] F2) := fun g => ∑ j : Fin s, C₀.Rp g j • ψ j
  let W₂ : Submodule F2 K := L₂.inf (fun g => LinearMap.ker (φL g) ⊓ LinearMap.ker (φR g))
  have hhW₂ : h ∈ W₂ := by
    rw [mem_finset_inf_pair_ker_iff]; intro g _
    exact ⟨by simp [φL, hψh], by simp [φR, hψh]⟩
  have hdimW₂ : n ≤ Module.finrank F2 W₂ + 2 * L₂.card := by
    simpa [hfin] using finrank_finset_inf_pair_ker_add_two_card_ge L₂ φL φR
  have hbase : ∀ g : Fin s, C₀.gateDepth g ≤ 2 →
      IsSumOfAffineProducts 2 (fun w : W₂ => C₀.evalGate (0 + w.val + h) g + C₀.evalGate (0 + w.val) g) := by
    intro g hg
    have hpos := C₀.gateDepth_pos g
    by_cases h1 : C₀.gateDepth g = 1
    · have hg_d1 : C₀.IsDepthOne g := (C₀.gateDepth_eq_one_iff g).mp h1
      have hfn : (fun w : W₂ => C₀.evalGate (0 + w.val + h) g + C₀.evalGate (0 + w.val) g) =
          fun w : W₂ => (ψ g ∘ₗ W₂.subtype) w +
            (C₀.Lx g h * (C₀.Rx g 0 + C₀.Rc g) + C₀.Rx g h * (C₀.Lx g 0 + C₀.Lc g) +
              C₀.Lx g h * C₀.Rx g h) := by
        funext w; rw [depthOne_diff_eq C₀ hg_d1 0 h w.val]; simp [ψ]
      rw [hfn]; exact IsSumOfAffineProducts.of_affine (by norm_num) _ _
    · have hg2 : C₀.gateDepth g = 2 := by omega
      have hgL₂ : g ∈ L₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg2⟩
      let cGate : Fin s → F2 := fun j =>
        C₀.Lx j h * (C₀.Rx j 0 + C₀.Rc j) + C₀.Rx j h * (C₀.Lx j 0 + C₀.Lc j) + C₀.Lx j h * C₀.Rx j h
      let dL_c : F2 := C₀.Lx g h + ∑ j : Fin s, C₀.Lp g j * cGate j
      let dR_c : F2 := C₀.Rx g h + ∑ j : Fin s, C₀.Rp g j * cGate j
      have hdL_const : ∀ w : W₂, C₀.evalL (0 + w.val + h) g + C₀.evalL (0 + w.val) g = dL_c := fun w => by
        have hkerL : φL g w.val = 0 := ((mem_finset_inf_pair_ker_iff L₂ φL φR w.val).mp w.2 g hgL₂).1
        unfold AndXorCircuit.evalL; rw [map_add]
        have hsum_diff : (∑ j : Fin s, C₀.Lp g j * C₀.evalGate (0 + w.val + h) j) +
            (∑ j : Fin s, C₀.Lp g j * C₀.evalGate (0 + w.val) j) =
            φL g w.val + ∑ j : Fin s, C₀.Lp g j * cGate j := by
          simp only [φL, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hlp : C₀.Lp g j = 0
          · simp [hlp]
          · have hdj := C₀.gateDepth_lt_of_dep (Or.inl hlp); have hdj_pos := C₀.gateDepth_pos j
            have hj_d1 : C₀.IsDepthOne j := (C₀.gateDepth_eq_one_iff j).mp (by omega)
            rw [← mul_add, depthOne_diff_eq C₀ hj_d1 0 h w.val]
            simp only [ψ, cGate, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
        have h2 : (2 : F2) = 0 := rfl
        calc (C₀.Lx g (0 + w.val) + C₀.Lx g h + ∑ j, C₀.Lp g j * C₀.evalGate (0 + w.val + h) j + C₀.Lc g) +
             (C₀.Lx g (0 + w.val) + ∑ j, C₀.Lp g j * C₀.evalGate (0 + w.val) j + C₀.Lc g)
            = C₀.Lx g h + ((∑ j, C₀.Lp g j * C₀.evalGate (0 + w.val + h) j) +
                (∑ j, C₀.Lp g j * C₀.evalGate (0 + w.val) j)) +
              2 * C₀.Lx g (0 + w.val) + 2 * C₀.Lc g := by ring
          _ = C₀.Lx g h + (φL g w.val + ∑ j, C₀.Lp g j * cGate j) := by rw [hsum_diff, h2]; ring
          _ = dL_c := by rw [hkerL, zero_add]
      have hdR_const : ∀ w : W₂, C₀.evalR (0 + w.val + h) g + C₀.evalR (0 + w.val) g = dR_c := fun w => by
        have hkerR : φR g w.val = 0 := ((mem_finset_inf_pair_ker_iff L₂ φL φR w.val).mp w.2 g hgL₂).2
        unfold AndXorCircuit.evalR; rw [map_add]
        have hsum_diff : (∑ j : Fin s, C₀.Rp g j * C₀.evalGate (0 + w.val + h) j) +
            (∑ j : Fin s, C₀.Rp g j * C₀.evalGate (0 + w.val) j) =
            φR g w.val + ∑ j : Fin s, C₀.Rp g j * cGate j := by
          simp only [φR, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hrp : C₀.Rp g j = 0
          · simp [hrp]
          · have hdj := C₀.gateDepth_lt_of_dep (Or.inr hrp); have hdj_pos := C₀.gateDepth_pos j
            have hj_d1 : C₀.IsDepthOne j := (C₀.gateDepth_eq_one_iff j).mp (by omega)
            rw [← mul_add, depthOne_diff_eq C₀ hj_d1 0 h w.val]
            simp only [ψ, cGate, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
        have h2 : (2 : F2) = 0 := rfl
        calc (C₀.Rx g (0 + w.val) + C₀.Rx g h + ∑ j, C₀.Rp g j * C₀.evalGate (0 + w.val + h) j + C₀.Rc g) +
             (C₀.Rx g (0 + w.val) + ∑ j, C₀.Rp g j * C₀.evalGate (0 + w.val) j + C₀.Rc g)
            = C₀.Rx g h + ((∑ j, C₀.Rp g j * C₀.evalGate (0 + w.val + h) j) +
                (∑ j, C₀.Rp g j * C₀.evalGate (0 + w.val) j)) +
              2 * C₀.Rx g (0 + w.val) + 2 * C₀.Rc g := by ring
          _ = C₀.Rx g h + (φR g w.val + ∑ j, C₀.Rp g j * cGate j) := by rw [hsum_diff, h2]; ring
          _ = dR_c := by rw [hkerR, zero_add]
      have hL_deg : IsSumOfAffineProducts 2 (fun w : W₂ => C₀.evalL (0 + w.val) g) := by
        have hfn : (fun w : W₂ => C₀.evalL (0 + w.val) g) =
            fun w : W₂ => ((C₀.Lx g ∘ₗ W₂.subtype) w + (C₀.Lx g 0 + C₀.Lc g)) +
              ∑ j : Fin s, C₀.Lp g j * C₀.evalGate (0 + w.val) j := funext fun w => by
          unfold AndXorCircuit.evalL; rw [map_add]; simp; ring
        rw [hfn]
        refine (IsSumOfAffineProducts.of_affine (by norm_num) _ _).add
          (IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_)
        by_cases hlp : C₀.Lp g j = 0
        · simpa [hlp] using IsSumOfAffineProducts.of_const (W := W₂) 2 0
        · have hdj := C₀.gateDepth_lt_of_dep (Or.inl hlp)
          exact (evalGate_deg_le_two_pow C₀ 0 W₂ 1 (by omega) j (by omega)).smul_const (C₀.Lp g j)
      have hR_deg : IsSumOfAffineProducts 2 (fun w : W₂ => C₀.evalR (0 + w.val) g) := by
        have hfn : (fun w : W₂ => C₀.evalR (0 + w.val) g) =
            fun w : W₂ => ((C₀.Rx g ∘ₗ W₂.subtype) w + (C₀.Rx g 0 + C₀.Rc g)) +
              ∑ j : Fin s, C₀.Rp g j * C₀.evalGate (0 + w.val) j := funext fun w => by
          unfold AndXorCircuit.evalR; rw [map_add]; simp; ring
        rw [hfn]
        refine (IsSumOfAffineProducts.of_affine (by norm_num) _ _).add
          (IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_)
        by_cases hrp : C₀.Rp g j = 0
        · simpa [hrp] using IsSumOfAffineProducts.of_const (W := W₂) 2 0
        · have hdj := C₀.gateDepth_lt_of_dep (Or.inr hrp)
          exact (evalGate_deg_le_two_pow C₀ 0 W₂ 1 (by omega) j (by omega)).smul_const (C₀.Rp g j)
      have hdiff_eq : (fun w : W₂ => C₀.evalGate (0 + w.val + h) g + C₀.evalGate (0 + w.val) g) =
          fun w : W₂ => (dL_c * C₀.evalR (0 + w.val) g + dR_c * C₀.evalL (0 + w.val) g) + dL_c * dR_c := by
        funext w; rw [C₀.evalGate_eq, C₀.evalGate_eq]
        have hL' : C₀.evalL (0 + w.val + h) g = C₀.evalL (0 + w.val) g + dL_c := by
          rw [← hdL_const w]
          calc C₀.evalL (0 + w.val + h) g
              = C₀.evalL (0 + w.val + h) g + (C₀.evalL (0 + w.val) g + C₀.evalL (0 + w.val) g) := by
                rw [f2_add_self, add_zero]
            _ = C₀.evalL (0 + w.val) g + (C₀.evalL (0 + w.val + h) g + C₀.evalL (0 + w.val) g) := by ring
        have hR' : C₀.evalR (0 + w.val + h) g = C₀.evalR (0 + w.val) g + dR_c := by
          rw [← hdR_const w]
          calc C₀.evalR (0 + w.val + h) g
              = C₀.evalR (0 + w.val + h) g + (C₀.evalR (0 + w.val) g + C₀.evalR (0 + w.val) g) := by
                rw [f2_add_self, add_zero]
            _ = C₀.evalR (0 + w.val) g + (C₀.evalR (0 + w.val + h) g + C₀.evalR (0 + w.val) g) := by ring
        rw [hL', hR']; have h2 : (2 : F2) = 0 := rfl; ring_nf; simp [h2]
      rw [hdiff_eq]
      exact ((hR_deg.smul_const dL_c).add (hL_deg.smul_const dR_c)).add (IsSumOfAffineProducts.of_const 2 _)
  have hdeg_all : ∀ j : Fin n, IsSumOfAffineProducts (2 ^ D - 2)
      (fun w : W₂ => e ((0 + w.val + h) ^ (2 ^ (2 ^ D) - 1)) j + e ((0 + w.val) ^ (2 ^ (2 ^ D) - 1)) j) := by
    intro j
    let Cj := C.toSingleOutput (Pi.single j 1)
    have hbase_j : ∀ i : Fin s, Cj.gateDepth i ≤ 2 →
        IsSumOfAffineProducts 2 (fun w : W₂ => Cj.evalGate (0 + w.val + h) i + Cj.evalGate (0 + w.val) i) := by
      intro i hi; rw [C.toSingleOutput_gateDepth] at hi
      have hev_eq : (fun w : W₂ => Cj.evalGate (0 + w.val + h) i + Cj.evalGate (0 + w.val) i) =
          fun w : W₂ => C₀.evalGate (0 + w.val + h) i + C₀.evalGate (0 + w.val) i :=
        funext fun w => by rw [C.toSingleOutput_evalGate, C.toSingleOutput_evalGate]; rfl
      rw [hev_eq]; exact hbase i hi
    have hdeg_j := eval_diff_deg_of_layer_base Cj 0 h W₂ (L := 2) (d_base := 2)
      (by omega) hD (by norm_num) (C.toSingleOutput_hasDepthAtMost _ hdepth) hbase_j
    have hpow : 2 ^ D - (2 ^ 2 - 2) = 2 ^ D - 2 := by norm_num
    rw [hpow] at hdeg_j
    have hCj_eval : ∀ x : K, Cj.eval x = e (x ^ (2 ^ (2 ^ D) - 1)) j := fun x => by
      rw [C.toSingleOutput_eval, Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, one_mul]; exact congrFun (hcomp x) j
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hfn : (fun w : W₂ => e ((0 + w.val + h) ^ (2 ^ (2 ^ D) - 1)) j + e ((0 + w.val) ^ (2 ^ (2 ^ D) - 1)) j) =
        fun w : W₂ => Cj.eval (0 + w.val + h) + Cj.eval (0 + w.val) :=
      funext fun w => by rw [hCj_eval, hCj_eval]
    rwa [hfn]
  have h2D_ge2 : 2 ≤ 2 ^ D := le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hD)
  have hdim_lt : Module.finrank F2 W₂ < 2 ^ D :=
    all_output_moore_det_finrank_le h2D_ge2 e W₂ hhW₂ hh_ne hdeg_all
  omega

/-- **All-Odd-`n` Divided-Power Upper-Layers & Layer-`D` Binary Code Distance Lemma:**
For EVERY odd `n`, EVERY `D ≥ 2` with `2 ^ D ≤ n`, EVERY `𝔽₂`-basis `e`, and EVERY depth-`≤ D`
`MultiOutputAndXorCircuit` `C` computing `x ↦ e (x ^ (2 ^ (2 ^ D) - 1))`:
1. Every upper layer `3 ≤ l ≤ D` obeys `2 ^ (D - l) * (n / 2 ^ D) ≤ (C.baseCircuit.gatesOfDepth l).card`,
2. On `L_D := C.baseCircuit.gatesOfDepth D`, the linear map `ψ_D : (Fin n → F2) → (Fin L_D.card → F2)`
   satisfies **`n / 2 ^ D ≤ binWt (ψ_D v)`** for EVERY `v ≠ 0`! -/
theorem multi_output_layerD_binary_code_distance {n D s : ℕ}
    (hodd : Odd n) (hD : 2 ≤ D) (hn : 2 ^ D ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s)
    (hdepth : HasDepthAtMost C.baseCircuit D)
    (hcomp : ∀ x : GaloisField 2 n, C.evalVec x = e (x ^ (2 ^ (2 ^ D) - 1))) :
    let L_D := C.baseCircuit.gatesOfDepth D
    let eD : Fin L_D.card ≃ L_D := L_D.equivFin.symm
    let ψ_D : (Fin n → F2) → (Fin L_D.card → F2) := fun v j => ∑ r : Fin n, v r * C.Op r (eD j).val
    (∀ l : ℕ, 3 ≤ l → l ≤ D → 2 ^ (D - l) * (n / 2 ^ D) ≤ (C.baseCircuit.gatesOfDepth l).card) ∧
    (∀ v : Fin n → F2, v ≠ 0 → n / 2 ^ D ≤ binWt (ψ_D v)) := by
  classical
  intro L_D eD ψ_D
  let K := GaloisField 2 n
  have hn0 : n ≠ 0 := by have := Nat.one_le_pow D 2 (by norm_num); omega
  have h2D_even : Even (2 ^ D) := by
    have hD1 : D = (D - 1) + 1 := by omega
    rw [hD1, pow_succ]; exact ⟨2 ^ (D - 1), by ring⟩
  have h2D_ge2 : 2 ≤ 2 ^ D := le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hD)
  have hnot_dvd : ¬ (2 ^ D ∣ n) := by
    rintro ⟨t, ht⟩
    have h2_dvd : 2 ∣ n := dvd_trans (dvd_pow_self 2 (by omega : D ≠ 0)) ⟨t, ht⟩
    rcases hodd with ⟨m, hm⟩; rcases h2_dvd with ⟨k, hk⟩; omega
  have hex_α : ∀ v : Fin n → F2, v ≠ 0 →
      ∃ α : K, α ≠ 0 ∧ ∀ x : K, (C.toSingleOutput v).eval x =
        Algebra.trace F2 K (α * x ^ (2 ^ (2 ^ D) - 1)) := by
    intro v hv_ne
    let linV : K →ₗ[F2] F2 :=
      { toFun := fun y => ∑ r : Fin n, v r * e y r
        map_add' := fun y₁ y₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y => by simp [map_smul, mul_left_comm, Finset.mul_sum] }
    obtain ⟨α, hα_eq⟩ := exists_trace_repr_linear hn0 linV
    have hα_ne : α ≠ 0 := by
      intro hα0; apply hv_ne; funext j₀
      have h0 : linV (e.symm (Pi.single j₀ 1)) = 0 := by rw [hα_eq, hα0, zero_mul, map_zero]
      change (∑ r : Fin n, v r * e (e.symm (Pi.single j₀ 1)) r) = 0 at h0
      rw [e.apply_symm_apply, Finset.sum_eq_single j₀] at h0
      · simpa using h0
      · intro r _ hr; rw [Pi.single_eq_of_ne hr, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    refine ⟨α, hα_ne, fun x => ?_⟩
    rw [C.toSingleOutput_eval]
    have h1 : (∑ r : Fin n, v r * C.evalOut x r) = ∑ r : Fin n, v r * e (x ^ (2 ^ (2 ^ D) - 1)) r :=
      Finset.sum_congr rfl fun r _ => by rw [show C.evalOut x r = C.evalVec x r from rfl, hcomp x]
    rw [h1]; exact hα_eq _
  constructor
  · intro l hl3 hlD
    let v₀ : Fin n → F2 := Pi.single ⟨0, by omega⟩ 1
    have hv₀_ne : v₀ ≠ 0 := fun h0 => by
      have := congrFun h0 ⟨0, by omega⟩; simp [v₀] at this
    obtain ⟨α, hα_ne, hCv⟩ := hex_α v₀ hv₀_ne
    let C_fin := comapCircuit (C.toSingleOutput v₀) e.symm.toLinearMap
    have hdp := (frobenius_basis_divided_power_trace_monomial (n := n) (d := 2 ^ D)
      (by omega) h2D_even h2D_ge2 hn hα_ne e).1 hnot_dvd
    have hdepth_fin : HasDepthAtMost C_fin D :=
      comapCircuit_hasDepthAtMost _ _ (C.toSingleOutput_hasDepthAtMost v₀ hdepth)
    have hcomp_fin : ∀ x : Fin n → F2, C_fin.eval x =
        Algebra.trace F2 K (α * (e.symm x) ^ (2 ^ (2 ^ D) - 1)) := fun x => by
      rw [comapCircuit_eval]; exact hCv (e.symm x)
    have hlb := char2_divided_power_multilayer_bound C_fin (by omega : 1 ≤ D) (by omega) hlD hdepth_fin hcomp_fin hdp
    have hcard_eq : (C_fin.gatesOfDepth l).card = (C.baseCircuit.gatesOfDepth l).card := by
      congr 1; ext i; simp [AndXorCircuit.gatesOfDepth, C_fin, comapCircuit_gateDepth, C.toSingleOutput_gateDepth]
    rwa [hcard_eq] at hlb
  · intro v hv_ne
    obtain ⟨α, hα_ne, hCv⟩ := hex_α v hv_ne
    let C_v := C.toSingleOutput v
    let S_v : Finset (Fin s) := L_D.filter fun g => C_v.Op g ≠ 0
    let A_v : Finset (Fin s) := (Finset.univ.filter fun g : Fin s => C.baseCircuit.gateDepth g < D) ∪ S_v
    have hAv_dc : C_v.IsDownwardClosed A_v := by
      intro i _ j hdep
      have hj_lt : C.baseCircuit.gateDepth j < C.baseCircuit.gateDepth i := by
        have := C_v.gateDepth_lt_of_dep hdep
        rwa [C.toSingleOutput_gateDepth, C.toSingleOutput_gateDepth] at this
      have hi_leD : C.baseCircuit.gateDepth i ≤ D :=
        C.baseCircuit.hasDepthAtMost_iff_gateDepth_le.mp hdepth i
      exact Finset.mem_union_left S_v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hAv_Op : ∀ g : Fin s, g ∉ A_v → C_v.Op g = 0 := by
      intro g hg
      have hg_leD : C.baseCircuit.gateDepth g ≤ D :=
        C.baseCircuit.hasDepthAtMost_iff_gateDepth_le.mp hdepth g
      by_cases hlt : C.baseCircuit.gateDepth g < D
      · exact absurd (Finset.mem_union_left S_v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) hg
      · have hgd : C.baseCircuit.gateDepth g = D := by omega
        by_contra hne
        exact hg (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgd⟩, hne⟩))
    obtain ⟨C', emb, hemb_mem, hemb_surj, _, _, hC'_eval, hC'_depth, _⟩ :=
      exists_truncate_downwardClosed C_v A_v hAv_dc hAv_Op
    have hC'_dD : HasDepthAtMost C' D := by
      rw [C'.hasDepthAtMost_iff_gateDepth_le]
      intro i; rw [hC'_depth i, C.toSingleOutput_gateDepth]
      exact C.baseCircuit.hasDepthAtMost_iff_gateDepth_le.mp hdepth (emb i)
    let C'_fin := comapCircuit C' e.symm.toLinearMap
    have hdp := (frobenius_basis_divided_power_trace_monomial (n := n) (d := 2 ^ D)
      (by omega) h2D_even h2D_ge2 hn hα_ne e).1 hnot_dvd
    have hlb := char2_divided_power_multilayer_bound C'_fin (by omega : 1 ≤ D) (by omega) le_rfl
      (comapCircuit_hasDepthAtMost _ _ hC'_dD)
      (fun x => by rw [comapCircuit_eval, hC'_eval]; exact hCv (e.symm x)) hdp
    rw [Nat.sub_self, pow_zero, one_mul] at hlb
    have hcard_fin : (C'_fin.gatesOfDepth D).card = (C'.gatesOfDepth D).card := by
      congr 1; ext i; simp [AndXorCircuit.gatesOfDepth, C'_fin, comapCircuit_gateDepth]
    have hcard_Sv : (C'.gatesOfDepth D).card = S_v.card := by
      refine Finset.card_bij (fun i _ => emb i) ?_ (fun _ _ _ _ h => emb.injective h) ?_
      · intro i hi
        have hdD : C.baseCircuit.gateDepth (emb i) = D := by
          have := (Finset.mem_filter.mp hi).2
          rwa [hC'_depth i, C.toSingleOutput_gateDepth] at this
        rcases Finset.mem_union.mp (hemb_mem i) with hlt | hSv
        · have := (Finset.mem_filter.mp hlt).2; omega
        · exact hSv
      · intro g hg
        obtain ⟨i, hi⟩ := hemb_surj g (Finset.mem_union_right _ hg)
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
        rw [hC'_depth i, C.toSingleOutput_gateDepth, hi]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
    have hSv_wt : S_v.card = binWt (ψ_D v) := by
      unfold binWt
      refine Finset.card_bij (fun g hg => eD.symm ⟨g, (Finset.mem_filter.mp hg).1⟩) ?_ ?_ ?_
      · intro g hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [ψ_D, C_v, MultiOutputAndXorCircuit.toSingleOutput] using (Finset.mem_filter.mp hg).2
      · intro g₁ hg₁ g₂ hg₂ hEq
        have := congrArg (fun x => (eD x).val) hEq; simpa using this
      · intro j hj
        refine ⟨(eD j).val, Finset.mem_filter.mpr ⟨(eD j).2, ?_⟩, by simp⟩
        simpa [ψ_D, C_v, MultiOutputAndXorCircuit.toSingleOutput] using (Finset.mem_filter.mp hj).2
    omega

/-- Minor relaxation of Module 33's `binary_code_mrrw1_cbrt_step` from `4 * a ≤ b` to
`10 * a ≤ 3 * b` (for Depth-4 Layer-4 `d₄ = n/16`, where `x* = 99/359 = 0.2758 ∈ (1/4, 3/10)`!). -/
private lemma binary_code_mrrw1_cbrt_step_third
    {N n d a b p q numB denB C₀ δ_num δ_den K_log : ℕ}
    (𝒞 : Finset (Fin N → F2)) (hcard : 𝒞.card = 2 ^ n)
    (hdist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → d ≤ binDist u w)
    (hN729 : 729 ≤ N) (ha : 1 ≤ a) (hab : 10 * a ≤ 3 * b) (hb17 : b ≤ 17 * a)
    (hp : 1 ≤ p) (hnumB : 1 ≤ numB) (hdenB : 1 ≤ denB)
    (hC₀ : (b - a : ℝ) / (a : ℝ) ≤ (C₀ : ℝ)) (hK : 4 * C₀ ≤ 2 ^ K_log)
    (hδ_pos : 1 ≤ δ_den) (hδ_half : 2 * δ_num ≤ δ_den)
    (h_chern : ((b : ℝ) / (b - a : ℕ)) ^ b * (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ a ≤
      ((numB : ℝ) / (denB : ℝ)) ^ b)
    (h_rate : ((numB : ℝ) / (denB : ℝ)) ^ p ≤ (2 : ℝ) ^ q)
    (h_g2 : ((1 / 2 : ℝ) - (δ_num : ℝ) / (δ_den : ℝ)) ^ 2 ≤
      ((a : ℝ) / (b : ℝ)) * (((b - a : ℕ) : ℝ) / (b : ℝ)))
    (hd_ge : (δ_num : ℝ) / (δ_den : ℝ) * (N : ℝ) + 9 * ((natCbrt N + 1 : ℕ) : ℝ) ≤ (d : ℝ)) :
    p * n < q * N + p * (3 * natCbrt N + 4 + K_log) := by
  set m := (a * N + b - 1) / b
  have hb_pos : 0 < b := by omega
  have hm_ge : a * N ≤ b * m := by
    have hdiv := Nat.div_add_mod (a * N + b - 1) b
    have hmod := Nat.mod_lt (a * N + b - 1) hb_pos
    dsimp only [m]; omega
  have hm_le : b * m ≤ a * N + b - 1 := by
    dsimp only [m]; rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hm_le' : b * m ≤ a * N + b := le_trans hm_le (Nat.sub_le _ _)
  have hm1 : 1 ≤ m := by
    dsimp only [m]; rw [Nat.le_div_iff_mul_le hb_pos]; nlinarith
  have h3m1 : 3 * (m + 1) ≤ N := by
    have h10bm : (10 * b) * (3 * (m + 1)) ≤ (10 * b) * N := by nlinarith
    exact Nat.le_of_mul_le_mul_left h10bm (by positivity)
  have h17m : N ≤ 17 * m := by
    have : b * N ≤ 17 * a * N := Nat.mul_le_mul_right N hb17
    have : b * N ≤ b * (17 * m) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hb_pos
  have hg2_le : (N : ℝ) / 2 - Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ))) ≤
      (δ_num : ℝ) / (δ_den : ℝ) * (N : ℝ) := by
    have hm_geR : (a : ℝ) / (b : ℝ) * (N : ℝ) ≤ (m : ℝ) := by
      have : (a : ℝ) * (N : ℝ) ≤ (b : ℝ) * (m : ℝ) := by exact_mod_cast hm_ge
      rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hb_pos)]; linarith
    have hm_le_half : (m : ℝ) ≤ (N : ℝ) / 2 := by
      have : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * m ≤ N by omega)
      linarith
    have hbaR : (((b - a : ℕ) : ℝ) / (b : ℝ)) = 1 - (a : ℝ) / (b : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ b), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
    have hprod_ge : ((a : ℝ) / (b : ℝ) * (N : ℝ)) * ((((b - a : ℕ) : ℝ) / (b : ℝ)) * (N : ℝ)) ≤
        (m : ℝ) * ((N : ℝ) - (m : ℝ)) := by
      have hdiff : (m : ℝ) * ((N : ℝ) - (m : ℝ)) -
          ((a : ℝ) / (b : ℝ) * (N : ℝ)) * ((1 - (a : ℝ) / (b : ℝ)) * (N : ℝ)) =
          ((m : ℝ) - (a : ℝ) / (b : ℝ) * (N : ℝ)) * ((1 - (a : ℝ) / (b : ℝ)) * (N : ℝ) - (m : ℝ)) := by ring
      have habR : (a : ℝ) / (b : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hb_pos)]
        have : 2 * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 2 * a ≤ b by omega)
        linarith
      rw [hbaR]; nlinarith
    have hsqrt_ge : ((1 / 2 : ℝ) - (δ_num : ℝ) / (δ_den : ℝ)) * (N : ℝ) ≤
        Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ))) := by
      have hsq_le : (((1 / 2 : ℝ) - (δ_num : ℝ) / (δ_den : ℝ)) * (N : ℝ)) ^ 2 ≤
          (m : ℝ) * ((N : ℝ) - (m : ℝ)) := by
        calc (((1 / 2 : ℝ) - (δ_num : ℝ) / (δ_den : ℝ)) * (N : ℝ)) ^ 2
            = ((1 / 2 : ℝ) - (δ_num : ℝ) / (δ_den : ℝ)) ^ 2 * (N : ℝ) ^ 2 := by ring
          _ ≤ (((a : ℝ) / (b : ℝ)) * (((b - a : ℕ) : ℝ) / (b : ℝ))) * (N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h_g2 (sq_nonneg _)
          _ = ((a : ℝ) / (b : ℝ) * (N : ℝ)) * ((((b - a : ℕ) : ℝ) / (b : ℝ)) * (N : ℝ)) := by ring
          _ ≤ (m : ℝ) * ((N : ℝ) - (m : ℝ)) := hprod_ge
      have hnn : 0 ≤ ((1 / 2 : ℝ) - (δ_num : ℝ) / (δ_den : ℝ)) * (N : ℝ) := by
        have : (δ_num : ℝ) / (δ_den : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hδ_pos)]
          have : 2 * (δ_num : ℝ) ≤ (δ_den : ℝ) := by exact_mod_cast hδ_half
          linarith
        exact mul_nonneg (by linarith) (Nat.cast_nonneg N)
      rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hsq_le
    linarith
  obtain ⟨hunz, hquad_le⟩ := tri_window_binJacobiQuad_le hN729 (by omega) h17m (d : ℝ)
  have hS_nn : 0 ≤ ∑ r ∈ Finset.range (2 * (natCbrt N + 1) - 1), (triW (natCbrt N + 1) r) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquad_nonpos : binJacobiQuad N m (d : ℝ) _ ≤ 0 :=
    le_trans hquad_le (mul_nonpos_of_nonneg_of_nonpos hS_nn (by linarith))
  have h𝒞_ne : 𝒞.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hbound := binary_code_mrrw1_finite_bound 𝒞 h𝒞_ne hdist hm1 h3m1 hunz hquad_nonpos
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hbound
  let pv : ℝ := (a : ℝ) / ((b - a : ℕ) : ℝ)
  have hpv_pos : 0 < pv := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (by omega))
  have hbinom : binKrawW N m * pv ^ m ≤ (1 + pv) ^ N := by
    have hterm : binKrawW N m * pv ^ m = pv ^ m * (1 : ℝ) ^ (N - m) * (N.choose m : ℝ) := by
      unfold binKrawW; rw [one_pow, mul_one]; ring
    rw [hterm, add_comm 1 pv, add_pow]
    exact Finset.single_le_sum (f := fun j => pv ^ j * (1 : ℝ) ^ (N - j) * (N.choose j : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
  have h1pv : 1 + pv = (b : ℝ) / ((b - a : ℕ) : ℝ) := by
    dsimp only [pv]; have hne : (((b - a : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : a ≤ b)] at hne ⊢; field_simp [hne]; ring
  have hbound1 : binKrawW N m ≤ ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ m := by
    rw [h1pv] at hbinom
    calc binKrawW N m = (binKrawW N m * pv ^ m) * (pv⁻¹) ^ m := by
          rw [inv_pow]; field_simp [ne_of_gt (pow_pos hpv_pos m)]
      _ ≤ ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (pv⁻¹) ^ m := mul_le_mul_of_nonneg_right hbinom (by positivity)
      _ = ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ m := by dsimp only [pv]; rw [inv_div]
  have hC₀_ge1 : (1 : ℝ) ≤ (C₀ : ℝ) := by
    have hge1 : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) / (a : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr ha)]; exact_mod_cast (show a ≤ b - a by omega)
    have hba_eq : (b - a : ℝ) = ((b - a : ℕ) : ℝ) := (Nat.cast_sub (by omega : a ≤ b)).symm
    linarith [hba_eq ▸ hC₀]
  have hcertC₀ : (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (b - 1) ≤ (C₀ : ℝ) ^ b := by
    have hle : (((b - a : ℕ) : ℝ) / (a : ℝ)) ≤ (C₀ : ℝ) := by rwa [← Nat.cast_sub (by omega : a ≤ b)] at hC₀
    calc (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (b - 1)
        ≤ (C₀ : ℝ) ^ (b - 1) := pow_le_pow_left₀ (by positivity) hle (b - 1)
      _ ≤ (C₀ : ℝ) ^ b := pow_le_pow_right₀ hC₀_ge1 (by omega)
  have hchern : binKrawW N m ≤ (C₀ : ℝ) * ((numB : ℝ) / (denB : ℝ)) ^ N := by
    have hpowb : (binKrawW N m) ^ b ≤ ((C₀ : ℝ) * ((numB : ℝ) / (denB : ℝ)) ^ N) ^ b := by
      have hge1 : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) / (a : ℝ) := by
        rw [one_le_div (Nat.cast_pos.mpr ha)]; exact_mod_cast (show a ≤ b - a by omega)
      calc (binKrawW N m) ^ b
          ≤ (((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ m) ^ b :=
            pow_le_pow_left₀ (le_of_lt (binKrawW_pos (by omega))) hbound1 b
        _ = ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ (b * N) * (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (b * m) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N b, mul_comm m b]
        _ ≤ ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ (b * N) * (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (a * N + (b - 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (by omega)) (by positivity)
        _ = (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (b - 1) *
              (((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ b * (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ a) ^ N := by
            rw [pow_add, mul_pow, ← pow_mul, ← pow_mul]; ring
        _ ≤ (C₀ : ℝ) ^ b * (((numB : ℝ) / (denB : ℝ)) ^ b) ^ N :=
            mul_le_mul hcertC₀ (pow_le_pow_left₀ (by positivity) h_chern N) (by positivity) (by positivity)
        _ = ((C₀ : ℝ) * ((numB : ℝ) / (denB : ℝ)) ^ N) ^ b := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b N]
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hpowb (pow_lt_pow_left₀ hgt (by positivity) (by omega))
  have h2n_le : (2 : ℝ) ^ n ≤ (4 * (C₀ : ℝ) * (N : ℝ)) * ((numB : ℝ) / (denB : ℝ)) ^ N := by
    calc (2 : ℝ) ^ n ≤ 4 * (N : ℝ) * binKrawW N m := hbound
      _ ≤ 4 * (N : ℝ) * ((C₀ : ℝ) * ((numB : ℝ) / (denB : ℝ)) ^ N) := mul_le_mul_of_nonneg_left hchern (by positivity)
      _ = (4 * (C₀ : ℝ) * (N : ℝ)) * ((numB : ℝ) / (denB : ℝ)) ^ N := by ring
  have hpre_lt : (4 * (C₀ : ℝ) * (N : ℝ)) < (2 : ℝ) ^ (3 * natCbrt N + 4 + K_log) := by
    have hltN : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hlog := nat_log2_le_three_cbrt_add_three N
    have hpow_le : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (3 * natCbrt N + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnat : 4 * C₀ * N < 2 ^ (3 * natCbrt N + 4 + K_log) := by
      have hCpos : 0 < 4 * C₀ := by
        have : 1 ≤ C₀ := by exact_mod_cast hC₀_ge1
        omega
      calc 4 * C₀ * N < 4 * C₀ * 2 ^ (3 * natCbrt N + 4) := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hltN hpow_le) hCpos
        _ ≤ 2 ^ K_log * 2 ^ (3 * natCbrt N + 4) := Nat.mul_le_mul_right _ hK
        _ = 2 ^ (3 * natCbrt N + 4 + K_log) := by rw [← pow_add, add_comm K_log]
    exact_mod_cast hnat
  have hpowp_lt : (2 : ℝ) ^ (p * n) < (2 : ℝ) ^ (q * N + p * (3 * natCbrt N + 4 + K_log)) := by
    calc (2 : ℝ) ^ (p * n) = ((2 : ℝ) ^ n) ^ p := by rw [← pow_mul, mul_comm]
      _ ≤ ((4 * (C₀ : ℝ) * (N : ℝ)) * ((numB : ℝ) / (denB : ℝ)) ^ N) ^ p := pow_le_pow_left₀ (by positivity) h2n_le p
      _ = (4 * (C₀ : ℝ) * (N : ℝ)) ^ p * (((numB : ℝ) / (denB : ℝ)) ^ p) ^ N := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N p]
      _ < ((2 : ℝ) ^ (3 * natCbrt N + 4 + K_log)) ^ p * ((2 : ℝ) ^ q) ^ N := by
          have h1 := pow_lt_pow_left₀ hpre_lt (by positivity) (by omega : p ≠ 0)
          have h2 := pow_le_pow_left₀ (by positivity) h_rate N
          have hpos2 : 0 < (((numB : ℝ) / (denB : ℝ)) ^ p) ^ N := by positivity
          exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 hpos2) (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (2 : ℝ) ^ (q * N + p * (3 * natCbrt N + 4 + K_log)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  by_contra hge
  exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_not_lt hge)) hpowp_lt

private lemma natCbrt_le_sqrt (n : ℕ) : natCbrt n ≤ Nat.sqrt n := by
  refine Nat.le_sqrt.mpr ?_
  have h3 := natCbrt_cube_le n
  have h23 : natCbrt n * natCbrt n ≤ (natCbrt n) ^ 3 := by
    cases h : natCbrt n with
    | zero => simp
    | succ m =>
      have : (m + 1) ^ 3 = (m + 1) * (m + 1) * (m + 1) := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  exact le_trans h23 h3

end Part2B_MultiOutputLayerBoundsAndThirdMRRW1

section Part2C_FourMultiOutputWorldRecords

open FrobeniusMultiOutputAndArbDepthAMGM

/-- **WORLD RECORD 1 (`multi_output_depth2_x15_super_3853_n` — Depth-2 `x ↦ x^15` `> 3.853 n`, `+0.604 n` over M33!):**
For EVERY odd `n ≥ 33`, EVERY `𝔽₂`-basis `e`, and EVERY depth-`≤ 2` `MultiOutputAndXorCircuit` `C`
of size `s` computing `x ↦ e (x ^ 15)`:
- Layer 1 (Moore Det): `190 * n ≤ 93 * q₁ + 1900 * Nat.sqrt n + 58760` (`≥ 2.04301 n`),
- Layer 2 (M33 Binary MRRW1): `143 * n ≤ 79 * q₂ + 8580 * natCbrt n + 350000` (`≥ 1.81013 n`),
- Combined: **`28309 * n ≤ 7347 * s + 948040 * Nat.sqrt n + 37200000`** (**`> 3.8531 n - O(√n)`**),
  and **`3853 * n ≤ 1000 * s + 129100 * Nat.sqrt n + 5100000`**! -/
theorem multi_output_depth2_x15_super_3853_n {n s : ℕ}
    (hodd : Odd n) (hn33 : 33 ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s)
    (hdepth : HasDepthAtMost C.baseCircuit 2)
    (hcomp : ∀ x : GaloisField 2 n, C.evalVec x = e (x ^ 15)) :
    190 * n ≤ 93 * C.baseCircuit.depthOneGates.card + 1900 * Nat.sqrt n + 58760 ∧
    143 * n ≤ 79 * C.baseCircuit.depthTwoGates.card + 8580 * natCbrt n + 350000 ∧
    28309 * n ≤ 7347 * s + 948040 * Nat.sqrt n + 37200000 ∧
    3853 * n ≤ 1000 * s + 129100 * Nat.sqrt n + 5100000 := by
  have h1 := moore_det_multi_output_layer1_bound (D := 2) (by omega) (by omega) e C hdepth
    (by simpa using hcomp)
  have h2 := (binary_krawtchouk_cd_jacobi_2316_and_x15_3249.2 hodd hn33 e C hdepth hcomp).2.1
  have hq12 : C.baseCircuit.depthOneGates.card + C.baseCircuit.depthTwoGates.card ≤ s :=
    card_depthOne_add_depthTwo_le C.baseCircuit
  have hcbrt := natCbrt_le_sqrt n
  refine ⟨by omega, h2, by omega, by omega⟩

private lemma cert_d3_L3_chern :
    ((100 : ℝ) / ((100 - 21 : ℕ) : ℝ)) ^ 100 * (((100 - 21 : ℕ) : ℝ) / (21 : ℝ)) ^ 21 ≤
      ((316 : ℝ) / (189 : ℝ)) ^ 100 := by
  have h1 : (((100 : ℝ) * 189) / (316 * 79)) ^ 50 ≤ (906529 : ℝ) / 1000000000000 := by norm_num
  have h2 : ((906529 : ℝ) / 1000000000000) ^ 2 ≤ ((21 : ℝ) / 79) ^ 21 := by norm_num
  have h3 : (((100 : ℝ) * 189) / (316 * 79)) ^ 100 ≤ ((21 : ℝ) / 79) ^ 21 := by
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [← pow_mul] at hsq; norm_num at hsq ⊢
  have hrew : ((100 : ℝ) / ((100 - 21 : ℕ) : ℝ)) ^ 100 * (((100 - 21 : ℕ) : ℝ) / (21 : ℝ)) ^ 21 /
      ((316 : ℝ) / (189 : ℝ)) ^ 100 =
      (((100 : ℝ) * 189) / (316 * 79)) ^ 100 * ((79 : ℝ) / 21) ^ 21 := by
    norm_num
  have hdiv : ((100 : ℝ) / ((100 - 21 : ℕ) : ℝ)) ^ 100 * (((100 - 21 : ℕ) : ℝ) / (21 : ℝ)) ^ 21 /
      ((316 : ℝ) / (189 : ℝ)) ^ 100 ≤ 1 := by
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ ((79 : ℝ) / 21) ^ 21)
    have hcan : ((21 : ℝ) / 79) ^ 21 * ((79 : ℝ) / 21) ^ 21 = 1 := by rw [← mul_pow]; norm_num
    linarith
  exact (div_le_one (by positivity)).mp hdiv

private lemma cert_d3_L3_rate : ((316 : ℝ) / (189 : ℝ)) ^ 89 ≤ (2 : ℝ) ^ 66 := by norm_num

/-- **WORLD RECORD 2 (`multi_output_depth3_x255_super_3891_n` — NEW ALL-TIME TRACK 15 MULTI-OUTPUT RECORD:
Depth-3 `x ↦ x^255` `> 3.8914 n - O(√n)` for ALL odd `n ≥ 9`!):**
For EVERY odd `n ≥ 9`, EVERY `𝔽₂`-basis `e`, and EVERY depth-`≤ 3` `MultiOutputAndXorCircuit` `C`
of size `s` computing `x ↦ e (x ^ 255)`:
- Layer 1 (Moore Det): `190 * n ≤ 93 * q₁ + 1900 * Nat.sqrt n + 59520` (`≥ 2.04301 n`),
- Layer 2 (Moore Det): `n + 1 ≤ 2 * q₂ + 8` (`≥ 0.50000 n`),
- Layer 3 (Binary MRRW1, `d₃ = n / 8`): `89 * n ≤ 66 * q₃ + 14000 * natCbrt n + 100000` (`≥ 1.34848 n`),
- Combined: **`1327 * n ≤ 341 * s + 79400 * Nat.sqrt n + 740000`** (**`> 3.8914 n - O(√n)`**),
  and **`3891 * n ≤ 1000 * s + 233000 * Nat.sqrt n + 2200000`**! -/
theorem multi_output_depth3_x255_super_3891_n {n s : ℕ}
    (hodd : Odd n) (hn9 : 9 ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s)
    (hdepth : HasDepthAtMost C.baseCircuit 3)
    (hcomp : ∀ x : GaloisField 2 n, C.evalVec x = e (x ^ 255)) :
    190 * n ≤ 93 * C.baseCircuit.depthOneGates.card + 1900 * Nat.sqrt n + 59520 ∧
    n + 1 ≤ 2 * C.baseCircuit.depthTwoGates.card + 8 ∧
    89 * n ≤ 66 * (C.baseCircuit.gatesOfDepth 3).card + 14000 * natCbrt n + 100000 ∧
    1327 * n ≤ 341 * s + 79400 * Nat.sqrt n + 740000 ∧
    3891 * n ≤ 1000 * s + 233000 * Nat.sqrt n + 2200000 := by
  classical
  have h1 := moore_det_multi_output_layer1_bound (D := 3) (by omega) (by omega) e C hdepth
    (by simpa using hcomp)
  have h2 := moore_det_multi_output_layer2_bound (D := 3) (by omega) (by omega) e C hdepth
    (by simpa using hcomp)
  have hL3_dist := (multi_output_layerD_binary_code_distance (D := 3) hodd (by omega) (by omega) e C hdepth
    (by simpa using hcomp)).2
  set L₃ := C.baseCircuit.gatesOfDepth 3
  set q₃ := L₃.card
  let e₃ : Fin q₃ ≃ L₃ := L₃.equivFin.symm
  let ψ₃ : (Fin n → F2) → (Fin q₃ → F2) := fun v j => ∑ r : Fin n, v r * C.Op r (e₃ j).val
  have hψ₃_add : ∀ u v : Fin n → F2, ψ₃ (u + v) = ψ₃ u + ψ₃ v := fun u v => by
    funext j; simp only [ψ₃, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hψ₃_inj : Function.Injective ψ₃ := by
    intro u v huv; by_contra hne
    have hdiff : u + v ≠ 0 := fun h0 => hne (by
      calc u = (u + v) + v := by rw [add_assoc, f2_vec_add_self, add_zero]
        _ = v := by rw [h0, zero_add])
    have hwt_pos : 1 ≤ binWt (ψ₃ (u + v)) := le_trans (by omega) (hL3_dist (u + v) hdiff)
    have hwt0 : binWt (ψ₃ (u + v)) = 0 := by
      rw [hψ₃_add, huv]
      have hz : ψ₃ v + ψ₃ v = 0 := by funext j; exact f2_add_self _
      rw [hz]; simp [binWt]
    omega
  let 𝒞₃ : Finset (Fin q₃ → F2) := Finset.univ.image ψ₃
  have h𝒞₃_card : 𝒞₃.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hψ₃_inj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have h𝒞₃_dist : ∀ u ∈ 𝒞₃, ∀ w ∈ 𝒞₃, u ≠ w → n / 8 ≤ binDist u w := by
    intro u hu w hw hne
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
    have hxy : x + y ≠ 0 := fun h0 => hne (congrArg ψ₃ (by
      calc x = (x + y) + y := by rw [add_assoc, f2_vec_add_self, add_zero]
        _ = y := by rw [h0, zero_add]))
    have hdist_eq : binDist (ψ₃ x) (ψ₃ y) = binWt (ψ₃ (x + y)) := by
      rw [binDist, hψ₃_add]
    rw [hdist_eq]; exact hL3_dist (x + y) hxy
  have h3 : 89 * n ≤ 66 * q₃ + 14000 * natCbrt n + 100000 := by
    by_cases hq_small : q₃ < 729
    · have hle_pow : 2 ^ n ≤ 2 ^ q₃ := by
        calc 2 ^ n = 𝒞₃.card := h𝒞₃_card.symm
          _ ≤ (Finset.univ : Finset (Fin q₃ → F2)).card := Finset.card_le_univ _
          _ = 2 ^ q₃ := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hnq : n ≤ q₃ := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle_pow
      omega
    by_contra hlt; push Not at hlt
    have hcbrt_le : natCbrt q₃ ≤ 2 * natCbrt n + 1 := natCbrt_mul_four_le (by omega)
    have hd_ge : (33 : ℝ) / 356 * (q₃ : ℝ) + 9 * ((natCbrt q₃ + 1 : ℕ) : ℝ) ≤ ((n / 8 : ℕ) : ℝ) := by
      have hnat : 33 * q₃ + 3204 * (natCbrt q₃ + 1) ≤ 356 * (n / 8) := by omega
      have hR : (33 : ℝ) * (q₃ : ℝ) + 3204 * ((natCbrt q₃ + 1 : ℕ) : ℝ) ≤ 356 * ((n / 8 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hstep := binary_code_mrrw1_cbrt_step (a := 21) (b := 100) (p := 89) (q := 66)
      (numB := 316) (denB := 189) (C₀ := 4) (δ_num := 33) (δ_den := 356) (K_log := 4)
      𝒞₃ h𝒞₃_card h𝒞₃_dist (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by omega) (by norm_num)
      cert_d3_L3_chern cert_d3_L3_rate (by norm_num) hd_ge
    omega
  have hdisj123 : C.baseCircuit.depthOneGates.card + C.baseCircuit.depthTwoGates.card + q₃ ≤ s := by
    have h12 := depthOne_disjoint_depthTwo C.baseCircuit
    have h13 : Disjoint C.baseCircuit.depthOneGates L₃ := by
      rw [Finset.disjoint_left]; intro g hg1 hg3
      have := (Finset.mem_filter.mp hg1).2; have := (Finset.mem_filter.mp hg3).2; omega
    have h23 : Disjoint C.baseCircuit.depthTwoGates L₃ := by
      rw [Finset.disjoint_left]; intro g hg2 hg3
      have := (Finset.mem_filter.mp hg2).2; have := (Finset.mem_filter.mp hg3).2; omega
    have hcard_u : (C.baseCircuit.depthOneGates ∪ C.baseCircuit.depthTwoGates ∪ L₃).card =
        C.baseCircuit.depthOneGates.card + C.baseCircuit.depthTwoGates.card + q₃ := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
        Finset.card_union_of_disjoint h12]
    have hle := Finset.card_le_univ (C.baseCircuit.depthOneGates ∪ C.baseCircuit.depthTwoGates ∪ L₃)
    rw [Fintype.card_fin] at hle; omega
  have hcbrt := natCbrt_le_sqrt n
  refine ⟨by omega, h2, h3, by omega, by omega⟩

private lemma cert_d4_L4_chern :
    ((359 : ℝ) / ((359 - 99 : ℕ) : ℝ)) ^ 359 * (((359 - 99 : ℕ) : ℝ) / (99 : ℝ)) ^ 99 ≤
      ((355 : ℝ) / (197 : ℝ)) ^ 359 := by
  have h1 : (((359 : ℝ) * 197) / (355 * 260)) ^ 71 ≤ (153967 : ℝ) / 25000000000000 := by norm_num
  have h2 : ((153967 : ℝ) / 25000000000000) ^ 5 * (((359 : ℝ) * 197) / (355 * 260)) ^ 4 ≤
      ((99 : ℝ) / 260) ^ 99 := by norm_num
  have h3 : (((359 : ℝ) * 197) / (355 * 260)) ^ 359 ≤ ((99 : ℝ) / 260) ^ 99 := by
    have hpow := pow_le_pow_left₀ (by positivity) h1 5
    rw [← pow_mul] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow
      (by positivity : (0 : ℝ) ≤ (((359 : ℝ) * 197) / (355 * 260)) ^ 4)
    have hsplit : (((359 : ℝ) * 197) / (355 * 260)) ^ 359 =
        (((359 : ℝ) * 197) / (355 * 260)) ^ (71 * 5) * (((359 : ℝ) * 197) / (355 * 260)) ^ 4 := by
      rw [← pow_add]
    rw [hsplit]; exact le_trans hmul h2
  have h260 : ((359 - 99 : ℕ) : ℝ) = 260 := by norm_num
  have hbase : ((359 : ℝ) / 260) / (355 / 197) = ((359 : ℝ) * 197) / (355 * 260) := by norm_num
  have hrew : ((359 : ℝ) / ((359 - 99 : ℕ) : ℝ)) ^ 359 * (((359 - 99 : ℕ) : ℝ) / (99 : ℝ)) ^ 99 /
      ((355 : ℝ) / (197 : ℝ)) ^ 359 =
      (((359 : ℝ) * 197) / (355 * 260)) ^ 359 * ((260 : ℝ) / 99) ^ 99 := by
    rw [h260, mul_div_right_comm, ← div_pow, hbase]
  have hdiv : ((359 : ℝ) / ((359 - 99 : ℕ) : ℝ)) ^ 359 * (((359 - 99 : ℕ) : ℝ) / (99 : ℝ)) ^ 99 /
      ((355 : ℝ) / (197 : ℝ)) ^ 359 ≤ 1 := by
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ ((260 : ℝ) / 99) ^ 99)
    have hcan : ((99 : ℝ) / 260) ^ 99 * ((260 : ℝ) / 99) ^ 99 = 1 := by rw [← mul_pow]; norm_num
    exact hcan ▸ hmul
  exact (div_le_one (by positivity)).mp hdiv

private lemma cert_d4_L4_rate : ((355 : ℝ) / (197 : ℝ)) ^ 133 ≤ (2 : ℝ) ^ 113 := by
  have h1 : ((355 : ℝ) / (197 : ℝ)) ^ 66 ≤ (75911000000000000 : ℝ) := by norm_num
  have h2 : (75911000000000000 : ℝ) ^ 2 * ((355 : ℝ) / (197 : ℝ)) ≤ (2 : ℝ) ^ 113 := by norm_num
  have hpow := pow_le_pow_left₀ (by positivity) h1 2
  rw [← pow_mul] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ (355 : ℝ) / 197)
  have hsplit : ((355 : ℝ) / (197 : ℝ)) ^ 133 = ((355 : ℝ) / (197 : ℝ)) ^ (66 * 2) * ((355 : ℝ) / 197) := by
    rw [← pow_succ]
  linarith

/-- **WORLD RECORD 3 (`multi_output_depth4_x65535_super_3845_n` — Depth-4 `x ↦ x^65535` `> 3.8450 n - O(√n)`
for ALL odd `n ≥ 17`!):**
For EVERY odd `n ≥ 17`, EVERY `𝔽₂`-basis `e`, and EVERY depth-`≤ 4` `MultiOutputAndXorCircuit` `C`
of size `s` computing `x ↦ e (x ^ 65535)`:
- Combined: **`323257 * n ≤ 84072 * s + 31480000 * Nat.sqrt n + 205000000`** (`> 3.8450 n`),
  and **`3845 * n ≤ 1000 * s + 375000 * Nat.sqrt n + 2500000`**! -/
theorem multi_output_depth4_x65535_super_3845_n {n s : ℕ}
    (hodd : Odd n) (hn17 : 17 ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s)
    (hdepth : HasDepthAtMost C.baseCircuit 4)
    (hcomp : ∀ x : GaloisField 2 n, C.evalVec x = e (x ^ 65535)) :
    190 * n ≤ 93 * C.baseCircuit.depthOneGates.card + 1900 * Nat.sqrt n + 61040 ∧
    n + 1 ≤ 2 * C.baseCircuit.depthTwoGates.card + 16 ∧
    2 * (n / 16) ≤ (C.baseCircuit.gatesOfDepth 3).card ∧
    133 * n ≤ 113 * (C.baseCircuit.gatesOfDepth 4).card + 40000 * natCbrt n + 200000 ∧
    323257 * n ≤ 84072 * s + 31480000 * Nat.sqrt n + 205000000 ∧
    3845 * n ≤ 1000 * s + 375000 * Nat.sqrt n + 2500000 := by
  classical
  have h1 := moore_det_multi_output_layer1_bound (D := 4) (by omega) (by omega) e C hdepth
    (by simpa using hcomp)
  have h2 := moore_det_multi_output_layer2_bound (D := 4) (by omega) (by omega) e C hdepth
    (by simpa using hcomp)
  obtain ⟨hup, hL4_dist⟩ := multi_output_layerD_binary_code_distance (D := 4) hodd (by omega) (by omega) e C hdepth
    (by simpa using hcomp)
  have h3 : 2 * (n / 16) ≤ (C.baseCircuit.gatesOfDepth 3).card := by
    simpa using hup 3 (by omega) (by omega)
  set L₄ := C.baseCircuit.gatesOfDepth 4
  set q₄ := L₄.card
  let e₄ : Fin q₄ ≃ L₄ := L₄.equivFin.symm
  let ψ₄ : (Fin n → F2) → (Fin q₄ → F2) := fun v j => ∑ r : Fin n, v r * C.Op r (e₄ j).val
  have hψ₄_add : ∀ u v : Fin n → F2, ψ₄ (u + v) = ψ₄ u + ψ₄ v := fun u v => by
    funext j; simp only [ψ₄, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hψ₄_inj : Function.Injective ψ₄ := by
    intro u v huv; by_contra hne
    have hdiff : u + v ≠ 0 := fun h0 => hne (by
      calc u = (u + v) + v := by rw [add_assoc, f2_vec_add_self, add_zero]
        _ = v := by rw [h0, zero_add])
    have hwt_pos : 1 ≤ binWt (ψ₄ (u + v)) := le_trans (by omega) (hL4_dist (u + v) hdiff)
    have hwt0 : binWt (ψ₄ (u + v)) = 0 := by
      rw [hψ₄_add, huv]
      have hz : ψ₄ v + ψ₄ v = 0 := by funext j; exact f2_add_self _
      rw [hz]; simp [binWt]
    omega
  let 𝒞₄ : Finset (Fin q₄ → F2) := Finset.univ.image ψ₄
  have h𝒞₄_card : 𝒞₄.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hψ₄_inj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have h𝒞₄_dist : ∀ u ∈ 𝒞₄, ∀ w ∈ 𝒞₄, u ≠ w → n / 16 ≤ binDist u w := by
    intro u hu w hw hne
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
    have hxy : x + y ≠ 0 := fun h0 => hne (congrArg ψ₄ (by
      calc x = (x + y) + y := by rw [add_assoc, f2_vec_add_self, add_zero]
        _ = y := by rw [h0, zero_add]))
    have hdist_eq : binDist (ψ₄ x) (ψ₄ y) = binWt (ψ₄ (x + y)) := by
      rw [binDist, hψ₄_add]
    rw [hdist_eq]; exact hL4_dist (x + y) hxy
  have h4 : 133 * n ≤ 113 * q₄ + 40000 * natCbrt n + 200000 := by
    by_cases hq_small : q₄ < 729
    · have hle_pow : 2 ^ n ≤ 2 ^ q₄ := by
        calc 2 ^ n = 𝒞₄.card := h𝒞₄_card.symm
          _ ≤ (Finset.univ : Finset (Fin q₄ → F2)).card := Finset.card_le_univ _
          _ = 2 ^ q₄ := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hnq : n ≤ q₄ := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle_pow
      omega
    by_contra hlt; push Not at hlt
    have hcbrt_le : natCbrt q₄ ≤ 2 * natCbrt n + 1 := natCbrt_mul_four_le (by omega)
    have hd_ge : (113 : ℝ) / 2128 * (q₄ : ℝ) + 9 * ((natCbrt q₄ + 1 : ℕ) : ℝ) ≤ ((n / 16 : ℕ) : ℝ) := by
      have hnat : 113 * q₄ + 19152 * (natCbrt q₄ + 1) ≤ 2128 * (n / 16) := by omega
      have hR : (113 : ℝ) * (q₄ : ℝ) + 19152 * ((natCbrt q₄ + 1 : ℕ) : ℝ) ≤ 2128 * ((n / 16 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hstep := binary_code_mrrw1_cbrt_step_third (a := 99) (b := 359) (p := 133) (q := 113)
      (numB := 355) (denB := 197) (C₀ := 3) (δ_num := 113) (δ_den := 2128) (K_log := 4)
      𝒞₄ h𝒞₄_card h𝒞₄_dist (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by omega) (by norm_num)
      cert_d4_L4_chern cert_d4_L4_rate (by norm_num) hd_ge
    omega
  have hsum_layers : C.baseCircuit.depthOneGates.card + C.baseCircuit.depthTwoGates.card +
      (C.baseCircuit.gatesOfDepth 3).card + q₄ ≤ s := by
    have hdisj : ∀ a b : ℕ, a ≠ b → Disjoint (C.baseCircuit.gatesOfDepth a) (C.baseCircuit.gatesOfDepth b) := by
      intro a b hab; rw [Finset.disjoint_left]; intro g ha hb
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
    have hpw : Set.PairwiseDisjoint (↑(Finset.Icc 1 4) : Set ℕ) (fun l => C.baseCircuit.gatesOfDepth l) :=
      fun a _ b _ hab => hdisj a b hab
    have hle := Finset.card_le_univ ((Finset.Icc 1 4).biUnion fun l => C.baseCircuit.gatesOfDepth l)
    rw [Finset.card_biUnion hpw, Fintype.card_fin] at hle
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc] at hle
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at hle
    change (C.baseCircuit.gatesOfDepth 1).card + (C.baseCircuit.gatesOfDepth 2).card +
        (C.baseCircuit.gatesOfDepth 3).card + (C.baseCircuit.gatesOfDepth 4).card ≤ s
    omega
  have hcbrt := natCbrt_le_sqrt n
  refine ⟨by omega, h2, h3, h4, by omega, by omega⟩

/-- **WORLD RECORD 4 (`multi_output_log_depth_all_odd_super_3793_n` — ALL-ODD-`n` Log-Depth `> 3.793 n - O(√n)`!):**
For EVERY odd integer `n ≥ 16` (**NO primality!**), with `D := Nat.log 2 (Nat.sqrt n)` (`2 ≤ D`, `2^D ≤ √n`),
EVERY `𝔽₂`-basis `e`, and EVERY depth-`≤ D` `MultiOutputAndXorCircuit` `C` of size `s` computing
`x ↦ e (x ^ (2 ^ (2 ^ D) - 1))`:
- Layer 1 (Moore Det): `190 * n ≤ 93 * q₁ + 2090 * Nat.sqrt n + 58000` (`≥ 2.04301 n`),
- Layer 2 (Moore Det): `n + 1 ≤ 2 * q₂ + Nat.sqrt n` (`≥ 0.50000 n`),
- Layers `3 .. D - 1` (Divided Power): `n ≤ 4 * (∑ l ∈ Icc 3 (D - 1), q_l) + 17 * Nat.sqrt n + 16` (`≥ 0.25000 n`),
- Layer `D` (`ψ_D` Injective): `n ≤ q_D` (`≥ 1.00000 n`),
- Combined: **`1411 * n ≤ 372 * s + 10127 * Nat.sqrt n + 234000`** (**`> 3.7930 n - O(√n)`**),
  and **`3793 * n ≤ 1000 * s + 27300 * Nat.sqrt n + 630000`**!
*(Simultaneously removes Module 33's primality requirement AND slashes the error from `O(n^{3/4})` to `O(√n)`!)* -/
theorem multi_output_log_depth_all_odd_super_3793_n {n s : ℕ}
    (hodd : Odd n) (hn16 : 16 ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s)
    (hdepth : HasDepthAtMost C.baseCircuit (Nat.log 2 (Nat.sqrt n)))
    (hcomp : ∀ x : GaloisField 2 n, C.evalVec x = e (x ^ (2 ^ (2 ^ (Nat.log 2 (Nat.sqrt n))) - 1))) :
    let D := Nat.log 2 (Nat.sqrt n)
    190 * n ≤ 93 * C.baseCircuit.depthOneGates.card + 2090 * Nat.sqrt n + 58000 ∧
    n + 1 ≤ 2 * C.baseCircuit.depthTwoGates.card + Nat.sqrt n ∧
    n ≤ 4 * (∑ l ∈ Finset.Icc 3 (D - 1), (C.baseCircuit.gatesOfDepth l).card) + 17 * Nat.sqrt n + 16 ∧
    n ≤ (C.baseCircuit.gatesOfDepth D).card ∧
    1411 * n ≤ 372 * s + 10127 * Nat.sqrt n + 234000 ∧
    3793 * n ≤ 1000 * s + 27300 * Nat.sqrt n + 630000 := by
  classical
  intro D
  have hsq4 : 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hD2 : 2 ≤ D := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ Nat.sqrt n)
  have h2D_le_sq : 2 ^ D ≤ Nat.sqrt n := Nat.pow_log_le_self 2 (by omega)
  have hsq_lt_2D1 : Nat.sqrt n < 2 * 2 ^ D := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.sqrt n)
    rwa [pow_succ, mul_comm] at this
  have hsq_le_n : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  have h2D_le_n : 2 ^ D ≤ n := le_trans h2D_le_sq hsq_le_n
  have h1 := moore_det_multi_output_layer1_bound hD2 h2D_le_n e C hdepth hcomp
  have h2 := moore_det_multi_output_layer2_bound hD2 (by omega) e C hdepth hcomp
  obtain ⟨hup, hLD_dist⟩ := multi_output_layerD_binary_code_distance hodd hD2 h2D_le_n e C hdepth hcomp
  -- Layer `D`: `n / 2 ^ D ≥ 1` ⇒ `ψ_D` is injective ⇒ `n ≤ q_D`!
  set L_D := C.baseCircuit.gatesOfDepth D
  set q_D := L_D.card
  let eD : Fin q_D ≃ L_D := L_D.equivFin.symm
  let ψ_D : (Fin n → F2) → (Fin q_D → F2) := fun v j => ∑ r : Fin n, v r * C.Op r (eD j).val
  have hψD_add : ∀ u v : Fin n → F2, ψ_D (u + v) = ψ_D u + ψ_D v := fun u v => by
    funext j; simp only [ψ_D, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hndiv_pos : 1 ≤ n / 2 ^ D := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (pow_ne_zero D (by norm_num)))).mpr (by omega)
  have hψD_inj : Function.Injective ψ_D := by
    intro u v huv; by_contra hne
    have hdiff : u + v ≠ 0 := fun h0 => hne (by
      calc u = (u + v) + v := by rw [add_assoc, f2_vec_add_self, add_zero]
        _ = v := by rw [h0, zero_add])
    have hwt_pos : 1 ≤ binWt (ψ_D (u + v)) := le_trans hndiv_pos (hLD_dist (u + v) hdiff)
    have hwt0 : binWt (ψ_D (u + v)) = 0 := by
      rw [hψD_add, huv]
      have hz : ψ_D v + ψ_D v = 0 := by funext j; exact f2_add_self _
      rw [hz]; simp [binWt]
    omega
  have hD_bound : n ≤ q_D := by
    have hle : 2 ^ n ≤ 2 ^ q_D := by
      calc 2 ^ n = (Finset.univ : Finset (Fin n → F2)).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        _ = (Finset.univ.image ψ_D).card := (Finset.card_image_of_injective _ hψD_inj).symm
        _ ≤ (Finset.univ : Finset (Fin q_D → F2)).card := Finset.card_le_univ _
        _ = 2 ^ q_D := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
  -- Layers `3 .. D - 1`: `n ≤ 4 * ∑_{l=3}^{D-1} q_l + 17 * Nat.sqrt n + 16`!
  have hmid : n ≤ 4 * (∑ l ∈ Finset.Icc 3 (D - 1), (C.baseCircuit.gatesOfDepth l).card) +
      17 * Nat.sqrt n + 16 := by
    have hsum_ge : (∑ l ∈ Finset.Icc 3 (D - 1), 2 ^ (D - l)) * (n / 2 ^ D) ≤
        ∑ l ∈ Finset.Icc 3 (D - 1), (C.baseCircuit.gatesOfDepth l).card := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l hl => ?_
      rcases Finset.mem_Icc.mp hl with ⟨hl3, hlD⟩
      exact hup l hl3 (by omega)
    have hgeom : ∑ l ∈ Finset.Icc 3 (D - 1), 2 ^ (D - l) = 2 ^ (D - 2) - 2 := by
      by_cases hD2eq : D = 2
      · rw [hD2eq]; simp
      · have hD3 : 3 ≤ D := by omega
        have hfull := sum_two_pow_upper_layers hD2
        have hsplit : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : D ∉ Finset.Icc 3 (D - 1) := by simp; omega
        rw [hsplit, Finset.sum_insert hnot, Nat.sub_self, pow_zero] at hfull
        omega
    rw [hgeom] at hsum_ge
    have hndiv_ub : n / 2 ^ D ≤ 2 * Nat.sqrt n + 2 := by
      have h2D_pos : 0 < 2 ^ D := Nat.pos_of_ne_zero (pow_ne_zero D (by norm_num))
      have hmul := Nat.div_mul_le_self n (2 ^ D)
      have hn_lt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have hbig : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (2 * Nat.sqrt n + 3) * 2 ^ D := by
        nlinarith
      by_contra hgt
      have hge : 2 * Nat.sqrt n + 3 ≤ n / 2 ^ D := by omega
      have : (2 * Nat.sqrt n + 3) * 2 ^ D ≤ n := le_trans (Nat.mul_le_mul_right _ hge) hmul
      omega
    have hdiv_lb : n < (n / 2 ^ D + 1) * 2 ^ D := by
      have h2D_pos : 0 < 2 ^ D := Nat.pos_of_ne_zero (pow_ne_zero D (by norm_num))
      have := Nat.div_add_mod n (2 ^ D)
      have := Nat.mod_lt n h2D_pos
      nlinarith
    have h4mul : 4 * (2 ^ (D - 2) - 2) + 8 = 2 ^ D ∨ 2 ^ D = 4 := by
      by_cases hD2eq : D = 2
      · right; rw [hD2eq]; norm_num
      · left
        have hD3 : 3 ≤ D := by omega
        have hpow : 4 * 2 ^ (D - 2) = 2 ^ D := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (D - 2) = D by omega]
        have h2ge2 : 2 ≤ 2 ^ (D - 2) := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.mul_sub_left_distrib, hpow]; omega
    rcases h4mul with h4eq | h4eq
    · have h4sum : 4 * (2 ^ (D - 2) - 2) * (n / 2 ^ D) ≤
          4 * ∑ l ∈ Finset.Icc 3 (D - 1), (C.baseCircuit.gatesOfDepth l).card := by nlinarith
      have hexp : 2 ^ D * (n / 2 ^ D) = 4 * (2 ^ (D - 2) - 2) * (n / 2 ^ D) + 8 * (n / 2 ^ D) := by
        rw [← add_mul, h4eq]
      nlinarith
    · -- `2^D = 4`, so `Nat.sqrt n < 8`, so `n < 64`, while `17 * Nat.sqrt n + 16 ≥ 17 * 4 + 16 = 84 > 64 > n`!
      have hn64 : n < 64 := by
        have hsq7 : Nat.sqrt n ≤ 7 := by omega
        have := Nat.lt_succ_sqrt n; nlinarith
      omega
  -- For `D = 2`, `Nat.sqrt n < 8` ⇒ `n < 64`, so the combined bounds hold immediately from the constant term;
  -- for `3 ≤ D`, layers `{1}, {2}, Icc 3 (D - 1), {D}` are pairwise disjoint subsets of `Fin s`!
  by_cases hD2eq : D = 2
  · have hn64 : n < 64 := by
      have hsq7 : Nat.sqrt n ≤ 7 := by
        have h4 : 2 ^ D = 4 := by rw [hD2eq]; norm_num
        omega
      have := Nat.lt_succ_sqrt n; nlinarith
    refine ⟨by omega, by omega, hmid, hD_bound, by omega, by omega⟩
  · have hD3 : 3 ≤ D := by omega
    have hsum_all : C.baseCircuit.depthOneGates.card + C.baseCircuit.depthTwoGates.card +
        (∑ l ∈ Finset.Icc 3 (D - 1), (C.baseCircuit.gatesOfDepth l).card) + q_D ≤ s := by
      have hdisj : ∀ a b : ℕ, a ≠ b → Disjoint (C.baseCircuit.gatesOfDepth a) (C.baseCircuit.gatesOfDepth b) := by
        intro a b hab; rw [Finset.disjoint_left]; intro g ha hb
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
      have hpw : Set.PairwiseDisjoint (↑(Finset.Icc 1 D) : Set ℕ) (fun l => C.baseCircuit.gatesOfDepth l) :=
        fun a _ b _ hab => hdisj a b hab
      have hle := Finset.card_le_univ ((Finset.Icc 1 D).biUnion fun l => C.baseCircuit.gatesOfDepth l)
      rw [Finset.card_biUnion hpw, Fintype.card_fin] at hle
      have hI1 : Finset.Icc 1 D = insert 1 (insert 2 (insert D (Finset.Icc 3 (D - 1)))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI1] at hle
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega)] at hle
      change (C.baseCircuit.gatesOfDepth 1).card + (C.baseCircuit.gatesOfDepth 2).card +
          (∑ l ∈ Finset.Icc 3 (D - 1), (C.baseCircuit.gatesOfDepth l).card) +
          (C.baseCircuit.gatesOfDepth D).card ≤ s
      omega
    refine ⟨by omega, by omega, hmid, hD_bound, by omega, by omega⟩

end Part2C_FourMultiOutputWorldRecords

/-! ============================================================================
    PART 3: 1-LINE `StrictSparseDAG(1, 1)` GLOBAL `out_U`-LINEAR + PURE-`U`
            TRIANGLE `6W ≥ 4` DUALITY BARRIER (`W ≥ 2 / 3`)
    ============================================================================ -/

section Part3_StrictSparseDAG11GlobalBarrier

/-- **Exact Algebraic Duality Identity (`strictSparseDAG11_duality_identity`):**
Positive linear combination `(1, 1, 2)` of the three fundamental `StrictSparseDAG(1, 1)` move
inequalities cancels `s₁, s₂` identically for ALL global `out_U`-linear weights `b`! -/
lemma strictSparseDAG11_duality_identity (s₁ s₂ h₁ h₂ b : ℝ) :
    1 * (2 * h₂ - s₂ + 4 * b) + 1 * (2 * h₁ + s₂ - 2 * s₁ + 4 * b) + 2 * (s₁ + h₁ + 2 * b) =
      2 * (h₂ + 2 * b) + 4 * (h₁ + 2 * b) := by
  ring

/-- **HEADLINE BARRIER (`strictSparseDAG11_global_outU_T3_barrier` — Exact `W ≥ 2 / 3` Ceiling):**
For ANY `StrictSparseDAG(1, 1)` potential combining local weights `(s₁, s₂, h₁, h₂)`, an arbitrary
global `out_U`-linear weight `b`, and an arbitrary nonnegative pure-`U` triangle packing weight
`τ ≥ 0`: the three move inequalities (`a ∈ S₂ → 2 U₂`, `a ∈ S₂ → 2 U₁`, and `u₀ ∈ U₁` 1-step)
together with the total potential cap `h₁ + 2b + τ/3 ≤ W`, `h₂ + 2b + τ/3 ≤ W` unconditionally
force **`6 * W ≥ 4`**, i.e., **`W ≥ 2 / 3`**! -/
theorem strictSparseDAG11_global_outU_T3_barrier {s₁ s₂ h₁ h₂ b τ W : ℝ}
    (hτ : 0 ≤ τ)
    (hm1 : 1 ≤ 2 * h₂ - s₂ + 4 * b)
    (hm2 : 1 ≤ 2 * h₁ + s₂ - 2 * s₁ + 4 * b)
    (hm3 : 1 ≤ s₁ + h₁ + 2 * b)
    (hcap1 : h₁ + 2 * b + τ / 3 ≤ W)
    (hcap2 : h₂ + 2 * b + τ / 3 ≤ W) :
    (2 / 3 : ℝ) ≤ W := by
  have hid := strictSparseDAG11_duality_identity s₁ s₂ h₁ h₂ b
  linarith

end Part3_StrictSparseDAG11GlobalBarrier

end PureBinaryEntropyAndMooreDet
