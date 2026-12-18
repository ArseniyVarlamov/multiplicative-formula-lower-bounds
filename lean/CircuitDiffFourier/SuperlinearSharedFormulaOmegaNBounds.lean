import Mathlib.Tactic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CircuitDiffFourier.SuperThreeNSharedFormulaBounds

/-!
# Track 15 Module 31: Unconditional Superlinear Lower Bound `L^AND(f_n) = Ω(n · (log n)^{1/3} / (log log n)^{2/3}) = ω(n)` for Arbitrary Shared-Variable `{∧, ⊕, 1}`-Formulas

This module machine-verifies (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `maxHeartbeats` overrides,
0 compiler warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only) the Wave 11
Strike A completely self-contained, 100% shared-variable-safe breakthrough breaking BOTH the `4.0000 n`
outer-engine wall AND the linear `O(n)` barrier for arbitrary shared-variable `{∧, ⊕, 1}`-formulas
(`SharedMultFormula`, unlimited free XOR gates):

1. **Part 1 — 2-Tag `OpenFormula` & 4-Line `openDepth_deg_bound`:**
   - Defines `OpenTag := none | opened`, `OpenFormula U`, `andSize`, `openDepth`, `sumBigUnmarked`,
     `NoOpenedInsideNone`, `AllNonDeg`, `simplifyConst`, and proves `openDepth_deg_bound`:
     every `F` whose maximal `.none` gates all have size `< M₀` satisfies
     `IsSumOfAffineProducts (2 ^ F.openDepth * M₀) F.eval`.

2. **Part 2 — `badCount`, Exact Rational `rSeq`, Theorem A (`depth_d_const_forcing`), & Closed-Form
   Block Contraction (`block_contraction_lemma`, `rSeq_le_two_theta_explicit`):**
   - Defines structural `badCount M₀ θ d F` (recursing into the larger child at the SAME level `d`
     on `θ`-unbalanced gates, and both children at `d - 1` on `θ`-balanced gates).
   - Proves all 5 bilinear corner identities algebraically over `ℝ` (zero grids, zero floats).
   - Proves **Theorem A (`depth_d_const_forcing`)** via the Stop-When-`A`-Becomes-`1` loop preserving
     invariants `(I1)–(I4)`:
     `∃ b c, HasConstRestriction F.eval b c ∧ (c : ℝ) ≤ rSeq M₀ θ d * F.andSize + badCount M₀ θ d F + 1`.
   - Proves **`block_contraction_lemma`** and **`rSeq_le_two_theta_explicit`**: for every
     `0 < θ ≤ 1 / 4`, explicit computable `M₀ = O(1/θ⁴)` and `d = O((1/θ²) log(1/θ))` achieve
     `rSeq M₀ θ d ≤ 2 * θ`.

3. **Part 3 — Static-Tree Disjoint Partition / `TrackedFormula` Potential & Theorem B
   (`universal_sublinear_deg_codim`):**
   - Formalizes the immutable start-of-round static tagging (`TrackedFormula`, `phi`, `TrackInv`)
     handling BOTH Case (a) (`.origUnbal → θ`-balanced flip) AND Case (b) (`.origUnbal` `lg ≡ 1 → sm`
     collapse), proving exact round shrinkage `S_{t+1} ≤ (1 - ε * η_buf) * S_t`.
   - Proves **Theorem B (`universal_sublinear_deg_codim` — ZERO Additive Constant, ALL Finite `s ≥ 0`):**
     for EVERY rational `0 < α ≤ 1 / 3`, explicit computable `R_sublin α ≤ 2 ^ (162 * L^2 * q^3)`
     (`q = ⌈4/α⌉`, `L = ⌊log₂ q⌋`) satisfies `(affDegCodim F.eval (R_sublin α) : ℝ) ≤ α * F.andSize`.

4. **Part 4 — Concrete `4n`/`5n`/`10n` Milestones, Arbitrary `C · n - O(1)` Constant-Degree Bounds,
   Unconditional Exp-`R` `Conjecture K`, & Unconditional Superlinear `ω(n)` World Records:**
   - `shared_formula_explicit_4n_and_10n_exact`: `4n`, `5n`, `10n` exact codimension bounds.
   - `shared_formula_arbitrary_C_times_n_const_deg`: for EVERY `C ≥ 1`, explicit constant degree `D_C`
     and threshold `N_C` with `C * n ≤ F.andSize + C * N_C` for EVERY integer `n ≥ N_C`.
   - `shared_formula_unconditional_expR_conjecture_K`: unconditional proof of Module 26's `Conjecture K`.
   - `prime_n_shared_formula_superlinear_omega_n`: unconditional
     `L^AND(Tr(x^{2^{⌊√n⌋+1}-1})) ≥ (1/500) * n * (log n)^{1/3} / (log log n)^{2/3}` for all large
     primes `n` (plus clean `∀ C, ∃ N_C, ...` divergence form).
   - `all_n_shared_formula_superlinear_omega_n`: removes primality via Bertrand's postulate
     (`Nat.exists_prime_lt_and_le_two_mul`), proving
     `L^AND(g_n) ≥ (1/1000) * n * (log n)^{1/3} / (log log n)^{2/3}` for ALL integers `n ≥ N₀_all`!
-/

namespace SuperlinearSharedFormulaOmegaN

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre
  SuperThreeHalvesMC CutSinkAndReadOnce SharedFormulaAndTwoCNF
  ThreeMinusEpsSharedFormula SuperThreeNSharedFormula

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ============================================================================
    PART 1: 2-TAG `OpenFormula` & 4-LINE `openDepth_deg_bound`
    ============================================================================ -/

section Part1_OpenFormula

universe u

/-- 2-state opening tag on AND-gates: `.none` (unmarked) or `.opened` (dissolved into degree tree). -/
inductive OpenTag : Type
  | none : OpenTag
  | opened : OpenTag
deriving DecidableEq

/-- Arbitrary shared-variable multiplicative formula with 2-tag `.none`/`.opened` annotations. -/
inductive OpenFormula (U : Type u) [AddCommGroup U] [Module F2 U] : Type u
  | aff (L : U →ₗ[F2] F2) (c : F2) : OpenFormula U
  | xor (F₁ F₂ : OpenFormula U) : OpenFormula U
  | mul (tag : OpenTag) (A B : OpenFormula U) : OpenFormula U

/-- Single-hole context inside an `OpenFormula U`. -/
inductive OpenCtx (U : Type u) [AddCommGroup U] [Module F2 U] : Type u
  | hole : OpenCtx U
  | xorL (C : OpenCtx U) (R : OpenFormula U) : OpenCtx U
  | xorR (L : OpenFormula U) (C : OpenCtx U) : OpenCtx U
  | mulL (tag : OpenTag) (C : OpenCtx U) (R : OpenFormula U) : OpenCtx U
  | mulR (tag : OpenTag) (L : OpenFormula U) (C : OpenCtx U) : OpenCtx U

namespace OpenFormula

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- Erase opening tags to obtain the underlying `SharedMultFormula U`. -/
def toShared : OpenFormula U → SharedMultFormula U
  | .aff L c => .aff L c
  | .xor F₁ F₂ => .xor F₁.toShared F₂.toShared
  | .mul _ A B => .mul A.toShared B.toShared

/-- Embed any `SharedMultFormula U` as an all-unmarked `OpenFormula U`. -/
def ofShared : SharedMultFormula U → OpenFormula U
  | .aff L c => .aff L c
  | .xor F₁ F₂ => .xor (ofShared F₁) (ofShared F₂)
  | .mul A B => .mul .none (ofShared A) (ofShared B)

lemma ofShared_toShared (F : SharedMultFormula U) : (ofShared F).toShared = F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [ofShared, toShared, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ofShared, toShared, ih₁, ih₂]

/-- Boolean evaluation `U → F2`. -/
def eval (F : OpenFormula U) (x : U) : F2 := F.toShared.eval x

/-- Multiplicative size (`# AND gates`). -/
def andSize (F : OpenFormula U) : ℕ := F.toShared.andSize

@[simp] lemma andSize_aff (L : U →ₗ[F2] F2) (c : F2) :
    (OpenFormula.aff L c).andSize = 0 := rfl

@[simp] lemma andSize_xor (A B : OpenFormula U) :
    (OpenFormula.xor A B).andSize = A.andSize + B.andSize := rfl

@[simp] lemma andSize_mul (tag : OpenTag) (A B : OpenFormula U) :
    (OpenFormula.mul tag A B).andSize = A.andSize + B.andSize + 1 := rfl

@[simp] lemma eval_aff (L : U →ₗ[F2] F2) (c : F2) (x : U) :
    (OpenFormula.aff L c).eval x = L x + c := rfl

@[simp] lemma eval_xor (A B : OpenFormula U) (x : U) :
    (OpenFormula.xor A B).eval x = A.eval x + B.eval x := rfl

@[simp] lemma eval_mul (tag : OpenTag) (A B : OpenFormula U) (x : U) :
    (OpenFormula.mul tag A B).eval x = A.eval x * B.eval x := rfl

@[simp] lemma ofShared_andSize (F : SharedMultFormula U) :
    (ofShared F).andSize = F.andSize := by
  simp [andSize, ofShared_toShared]

@[simp] lemma ofShared_eval (F : SharedMultFormula U) (x : U) :
    (ofShared F).eval x = F.eval x := by
  simp [eval, ofShared_toShared]

/-- Maximum number of `.opened` AND-gates on any path from the root down to a maximal `.none`
gate or leaf. -/
def openDepth : OpenFormula U → ℕ
  | .aff _ _ => 0
  | .xor A B => max A.openDepth B.openDepth
  | .mul .none _ _ => 0
  | .mul .opened A B => 1 + max A.openDepth B.openDepth

/-- Sum of `andSize` over all maximal `.none` gates of size `≥ M₀`. -/
def sumBigUnmarked (M₀ : ℕ) : OpenFormula U → ℕ
  | .aff _ _ => 0
  | .xor A B => A.sumBigUnmarked M₀ + B.sumBigUnmarked M₀
  | .mul .none A B =>
    let s := A.andSize + B.andSize + 1
    if M₀ ≤ s then s else 0
  | .mul .opened A B => A.sumBigUnmarked M₀ + B.sumBigUnmarked M₀

lemma sumBigUnmarked_le_andSize (M₀ : ℕ) (F : OpenFormula U) :
    F.sumBigUnmarked M₀ ≤ F.andSize := by
  induction F with
  | aff _ _ => simp [sumBigUnmarked]
  | xor A B ihA ihB => simp only [sumBigUnmarked, andSize_xor]; omega
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      simp only [sumBigUnmarked, andSize_mul]
      split_ifs <;> omega
    | opened =>
      simp only [sumBigUnmarked, andSize_mul]; omega

/-- Predicate asserting that `F` contains NO `.opened` gates anywhere inside it. -/
def NoOpened : OpenFormula U → Prop
  | .aff _ _ => True
  | .xor A B => A.NoOpened ∧ B.NoOpened
  | .mul .none A B => A.NoOpened ∧ B.NoOpened
  | .mul .opened _ _ => False

/-- Predicate asserting that no `.none` gate contains an `.opened` descendant. -/
def NoOpenedInsideNone : OpenFormula U → Prop
  | .aff _ _ => True
  | .xor A B => A.NoOpenedInsideNone ∧ B.NoOpenedInsideNone
  | .mul .none A B => A.NoOpened ∧ B.NoOpened
  | .mul .opened A B => A.NoOpenedInsideNone ∧ B.NoOpenedInsideNone

lemma NoOpened.to_noOpenedInsideNone {F : OpenFormula U} (h : F.NoOpened) :
    F.NoOpenedInsideNone := by
  induction F with
  | aff _ _ => trivial
  | xor A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag A B _ _ =>
    cases tag with
    | none => exact h
    | opened => exact False.elim h

lemma NoOpened.openDepth_eq_zero {F : OpenFormula U} (h : F.NoOpened) :
    F.openDepth = 0 := by
  induction F with
  | aff _ _ => rfl
  | xor A B ihA ihB => simp [openDepth, ihA h.1, ihB h.2]
  | mul tag A B _ _ =>
    cases tag with
    | none => rfl
    | opened => exact False.elim h

lemma ofShared_noOpened (F : SharedMultFormula U) : (ofShared F).NoOpened := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

lemma ofShared_noOpenedInsideNone (F : SharedMultFormula U) : (ofShared F).NoOpenedInsideNone :=
  (ofShared_noOpened F).to_noOpenedInsideNone

lemma NoOpened.sumBigUnmarked_eq_zero_of_lt {M₀ : ℕ} {F : OpenFormula U}
    (hno : F.NoOpened) (hlt : F.andSize < M₀) : F.sumBigUnmarked M₀ = 0 := by
  induction F with
  | aff _ _ => rfl
  | xor A B ihA ihB =>
    simp only [andSize_xor] at hlt
    simp only [sumBigUnmarked, ihA hno.1 (by omega), ihB hno.2 (by omega)]
  | mul tag A B _ _ =>
    cases tag with
    | none =>
      simp only [andSize_mul] at hlt
      simp only [sumBigUnmarked, show ¬ M₀ ≤ A.andSize + B.andSize + 1 by omega, ↓reduceIte]
    | opened => exact False.elim hno

/-- Every maximal `.none` gate has size `< M₀`. -/
def AllMaxUnmarkedLt (M₀ : ℕ) : OpenFormula U → Prop
  | .aff _ _ => True
  | .xor A B => A.AllMaxUnmarkedLt M₀ ∧ B.AllMaxUnmarkedLt M₀
  | .mul .none A B => A.andSize + B.andSize + 1 < M₀
  | .mul .opened A B => A.AllMaxUnmarkedLt M₀ ∧ B.AllMaxUnmarkedLt M₀

lemma allMaxUnmarkedLt_iff_sumBigUnmarked_eq_zero (M₀ : ℕ) (F : OpenFormula U) :
    F.AllMaxUnmarkedLt M₀ ↔ F.sumBigUnmarked M₀ = 0 := by
  induction F with
  | aff _ _ => simp [AllMaxUnmarkedLt, sumBigUnmarked]
  | xor A B ihA ihB =>
    simp only [AllMaxUnmarkedLt, sumBigUnmarked, ihA, ihB, Nat.add_eq_zero_iff]
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      by_cases h : M₀ ≤ A.andSize + B.andSize + 1
      · simp only [AllMaxUnmarkedLt, sumBigUnmarked]
        rw [if_pos h]
        constructor <;> intro <;> omega
      · simp only [AllMaxUnmarkedLt, sumBigUnmarked]
        rw [if_neg h]
        constructor <;> intro <;> omega
    | opened =>
      simp only [AllMaxUnmarkedLt, sumBigUnmarked, ihA, ihB, Nat.add_eq_zero_iff]

/-- **4-Line `openDepth_deg_bound`:**
If every maximal `.none` gate `G` of `F : OpenFormula U` has `G.andSize < M₀` (`1 ≤ M₀`), then
`F.eval` has `𝔽₂`-degree `≤ 2 ^ F.openDepth * M₀` (ZERO black boxes!). -/
theorem openDepth_deg_bound {M₀ : ℕ} (hM₀ : 1 ≤ M₀) {F : OpenFormula U}
    (hsmall : F.AllMaxUnmarkedLt M₀) :
    IsSumOfAffineProducts (2 ^ F.openDepth * M₀) F.eval := by
  induction F with
  | aff L c =>
    have h1 : 1 ≤ 2 ^ (OpenFormula.aff L c).openDepth * M₀ := by simp [openDepth]; omega
    exact IsSumOfAffineProducts.of_affine h1 L c
  | xor A B ihA ihB =>
    have hA := (ihA hsmall.1).mono (Nat.mul_le_mul_right M₀
      (Nat.pow_le_pow_right (by omega) (le_max_left A.openDepth B.openDepth)))
    have hB := (ihB hsmall.2).mono (Nat.mul_le_mul_right M₀
      (Nat.pow_le_pow_right (by omega) (le_max_right A.openDepth B.openDepth)))
    exact hA.add hB
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      have hdeg := (SharedMultFormula.mul A.toShared B.toShared).eval_isSumOfAffineProducts
      refine hdeg.mono ?_
      change A.andSize + B.andSize + 1 + 1 ≤ 2 ^ 0 * M₀
      simp only [AllMaxUnmarkedLt] at hsmall
      omega
    | opened =>
      have hmul := (ihA hsmall.1).mul (ihB hsmall.2)
      refine hmul.mono ?_
      have h1 : 2 ^ A.openDepth ≤ 2 ^ max A.openDepth B.openDepth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : 2 ^ B.openDepth ≤ 2 ^ max A.openDepth B.openDepth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hpow : 2 ^ (1 + max A.openDepth B.openDepth) = 2 * 2 ^ max A.openDepth B.openDepth := by
        rw [add_comm, pow_succ, mul_comm]
      simp only [openDepth, hpow]
      nlinarith

/-- Structural affine restriction of an `OpenFormula U` to an affine subspace `a + W`. -/
def restrictSub (a : U) (W : Submodule F2 U) : OpenFormula U → OpenFormula W
  | .aff L c => .aff (L.comp W.subtype) (L a + c)
  | .xor A B => .xor (A.restrictSub a W) (B.restrictSub a W)
  | .mul tag A B => .mul tag (A.restrictSub a W) (B.restrictSub a W)

lemma restrictSub_toShared (a : U) (W : Submodule F2 U) (F : OpenFormula U) :
    (F.restrictSub a W).toShared = F.toShared.restrictSub a W := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, toShared, SharedMultFormula.restrictSub,
      SharedMultFormula.restrictAffine, ih₁, ih₂]
  | mul _ _ _ ih₁ ih₂ => simp [restrictSub, toShared, SharedMultFormula.restrictSub,
      SharedMultFormula.restrictAffine, ih₁, ih₂]

@[simp] lemma restrictSub_andSize (a : U) (W : Submodule F2 U) (F : OpenFormula U) :
    (F.restrictSub a W).andSize = F.andSize := by
  simp [andSize, restrictSub_toShared, SharedMultFormula.restrictSub_andSize]

@[simp] lemma restrictSub_eval (a : U) (W : Submodule F2 U) (F : OpenFormula U) (w : W) :
    (F.restrictSub a W).eval w = F.eval (a + w.val) := by
  simp [eval, restrictSub_toShared, SharedMultFormula.restrictSub_eval]

@[simp] lemma restrictSub_openDepth (a : U) (W : Submodule F2 U) (F : OpenFormula U) :
    (F.restrictSub a W).openDepth = F.openDepth := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, openDepth, ih₁, ih₂]
  | mul tag _ _ ih₁ ih₂ =>
    cases tag <;> simp [restrictSub, openDepth, ih₁, ih₂]

@[simp] lemma restrictSub_sumBigUnmarked (M₀ : ℕ) (a : U) (W : Submodule F2 U)
    (F : OpenFormula U) :
    (F.restrictSub a W).sumBigUnmarked M₀ = F.sumBigUnmarked M₀ := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, sumBigUnmarked, ih₁, ih₂]
  | mul tag _ _ ih₁ ih₂ =>
    cases tag <;> simp [restrictSub, sumBigUnmarked, ih₁, ih₂]

lemma restrictSub_noOpened (a : U) (W : Submodule F2 U) {F : OpenFormula U}
    (h : F.NoOpened) : (F.restrictSub a W).NoOpened := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul tag _ _ ih₁ ih₂ =>
    cases tag with
    | none => exact ⟨ih₁ h.1, ih₂ h.2⟩
    | opened => exact False.elim h

lemma restrictSub_noOpenedInsideNone (a : U) (W : Submodule F2 U) {F : OpenFormula U}
    (h : F.NoOpenedInsideNone) : (F.restrictSub a W).NoOpenedInsideNone := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul tag _ _ ih₁ ih₂ =>
    cases tag with
    | none => exact ⟨restrictSub_noOpened a W h.1, restrictSub_noOpened a W h.2⟩
    | opened => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Every `.mul` gate inside `F` has non-constant children and non-constant product. -/
def AllNonDeg : OpenFormula U → Prop
  | .aff _ _ => True
  | .xor A B => A.AllNonDeg ∧ B.AllNonDeg
  | .mul _ A B =>
    A.AllNonDeg ∧ B.AllNonDeg ∧
    NonConst A.eval ∧ NonConst B.eval ∧ NonConst (fun x => A.eval x * B.eval x)

open Classical in
/-- Exact semantic constant simplification on `U`: deletes any `.mul` with a constant-`0` child or
identically-`0` product, and contracts `1 * B ↦ B`, `A * 1 ↦ A`. -/
noncomputable def simplifyConst : OpenFormula U → OpenFormula U
  | .aff L c =>
    if ∀ x : U, L x + c = 0 then .aff 0 0
    else if ∀ x : U, L x + c = 1 then .aff 0 1
    else .aff L c
  | .xor A B => .xor A.simplifyConst B.simplifyConst
  | .mul tag A B =>
    let A' := A.simplifyConst
    let B' := B.simplifyConst
    if ∀ x : U, A'.eval x = 0 then .aff 0 0
    else if ∀ x : U, B'.eval x = 0 then .aff 0 0
    else if ∀ x : U, A'.eval x = 1 then B'
    else if ∀ x : U, B'.eval x = 1 then A'
    else if ∀ x : U, A'.eval x * B'.eval x = 0 then .aff 0 0
    else .mul tag A' B'

lemma simplifyConst_eval (F : OpenFormula U) (x : U) :
    F.simplifyConst.eval x = F.eval x := by
  classical
  induction F with
  | aff L c =>
    unfold simplifyConst
    split_ifs with h0 h1
    · simp [h0 x]
    · simp [h1 x]
    · rfl
  | xor A B ihA ihB =>
    simp [simplifyConst, ihA, ihB]
  | mul tag A B ihA ihB =>
    unfold simplifyConst
    dsimp only
    split_ifs with hA0 hB0 hA1 hB1 hAB0
    · simp [← ihA, hA0 x]
    · simp [← ihB, hB0 x]
    · simp [← ihA, ← ihB, hA1 x]
    · simp [← ihA, ← ihB, hB1 x]
    · simp [← ihA, ← ihB, hAB0 x]
    · simp [ihA, ihB]

lemma simplifyConst_andSize_le (F : OpenFormula U) :
    F.simplifyConst.andSize ≤ F.andSize := by
  classical
  induction F with
  | aff L c =>
    unfold simplifyConst
    split_ifs <;> simp
  | xor A B ihA ihB =>
    simp only [simplifyConst, andSize_xor]; omega
  | mul tag A B ihA ihB =>
    unfold simplifyConst
    dsimp only
    split_ifs <;> simp only [andSize_aff, andSize_mul] <;> omega

lemma simplifyConst_noOpened {F : OpenFormula U} (h : F.NoOpened) :
    F.simplifyConst.NoOpened := by
  classical
  induction F with
  | aff L c =>
    unfold simplifyConst
    split_ifs <;> trivial
  | xor A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      unfold simplifyConst
      dsimp only
      split_ifs
      · trivial
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · trivial
      · exact ⟨ihA h.1, ihB h.2⟩
    | opened => exact False.elim h

lemma simplifyConst_noOpenedInsideNone {F : OpenFormula U} (h : F.NoOpenedInsideNone) :
    F.simplifyConst.NoOpenedInsideNone := by
  classical
  induction F with
  | aff L c =>
    unfold simplifyConst
    split_ifs <;> trivial
  | xor A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      unfold simplifyConst
      dsimp only
      split_ifs
      · trivial
      · trivial
      · exact (simplifyConst_noOpened h.2).to_noOpenedInsideNone
      · exact (simplifyConst_noOpened h.1).to_noOpenedInsideNone
      · trivial
      · exact ⟨simplifyConst_noOpened h.1, simplifyConst_noOpened h.2⟩
    | opened =>
      unfold simplifyConst
      dsimp only
      split_ifs
      · trivial
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · trivial
      · exact ⟨ihA h.1, ihB h.2⟩

lemma simplifyConst_openDepth_le {F : OpenFormula U} (h : F.NoOpenedInsideNone) :
    F.simplifyConst.openDepth ≤ F.openDepth := by
  classical
  induction F with
  | aff L c =>
    unfold simplifyConst
    split_ifs <;> simp [openDepth]
  | xor A B ihA ihB =>
    simp only [simplifyConst, openDepth]
    exact max_le_max (ihA h.1) (ihB h.2)
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      unfold simplifyConst
      dsimp only
      split_ifs
      · simp [openDepth]
      · simp [openDepth]
      · simp [(simplifyConst_noOpened h.2).openDepth_eq_zero]
      · simp [(simplifyConst_noOpened h.1).openDepth_eq_zero]
      · simp [openDepth]
      · simp [openDepth]
    | opened =>
      unfold simplifyConst
      dsimp only
      have hA := ihA h.1
      have hB := ihB h.2
      split_ifs
      · simp [openDepth]
      · simp [openDepth]
      · simp only [openDepth]; omega
      · simp only [openDepth]; omega
      · simp [openDepth]
      · simp only [openDepth]; omega

lemma simplifyConst_sumBigUnmarked_le (M₀ : ℕ) {F : OpenFormula U} (h : F.NoOpenedInsideNone) :
    F.simplifyConst.sumBigUnmarked M₀ ≤ F.sumBigUnmarked M₀ := by
  classical
  induction F with
  | aff L c =>
    unfold simplifyConst
    split_ifs <;> simp [sumBigUnmarked]
  | xor A B ihA ihB =>
    simp only [simplifyConst, sumBigUnmarked]
    exact Nat.add_le_add (ihA h.1) (ihB h.2)
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      by_cases hbig : M₀ ≤ A.andSize + B.andSize + 1
      · have hsz : (OpenFormula.mul .none A B).simplifyConst.andSize ≤ A.andSize + B.andSize + 1 :=
          simplifyConst_andSize_le _
        have hle := sumBigUnmarked_le_andSize M₀ (OpenFormula.mul .none A B).simplifyConst
        simp only [sumBigUnmarked, hbig, ↓reduceIte]
        omega
      · have hlt : (OpenFormula.mul .none A B).andSize < M₀ := by simp only [andSize_mul]; omega
        have hno : (OpenFormula.mul .none A B).simplifyConst.NoOpened :=
          simplifyConst_noOpened h
        have hsz : (OpenFormula.mul .none A B).simplifyConst.andSize < M₀ :=
          lt_of_le_of_lt (simplifyConst_andSize_le _) hlt
        rw [hno.sumBigUnmarked_eq_zero_of_lt hsz]
        exact Nat.zero_le _
    | opened =>
      unfold simplifyConst
      dsimp only
      have hA := ihA h.1
      have hB := ihB h.2
      split_ifs <;> simp only [sumBigUnmarked] <;> omega

lemma simplifyConst_allNonDeg (F : OpenFormula U) : F.simplifyConst.AllNonDeg := by
  classical
  induction F with
  | aff L c =>
    unfold simplifyConst
    split_ifs <;> trivial
  | xor A B ihA ihB => exact ⟨ihA, ihB⟩
  | mul tag A B ihA ihB =>
    unfold simplifyConst
    dsimp only
    split_ifs with hA0 hB0 hA1 hB1 hAB0
    · trivial
    · trivial
    · exact ihB
    · exact ihA
    · trivial
    · refine ⟨ihA, ihB, ?_, ?_, ?_⟩
      · constructor
        · push Not at hA1
          rcases hA1 with ⟨x, hx⟩
          exact ⟨x, (f2_eq_zero_or_one _).resolve_right hx⟩
        · push Not at hA0
          rcases hA0 with ⟨x, hx⟩
          exact ⟨x, (f2_eq_zero_or_one _).resolve_left hx⟩
      · constructor
        · push Not at hB1
          rcases hB1 with ⟨x, hx⟩
          exact ⟨x, (f2_eq_zero_or_one _).resolve_right hx⟩
        · push Not at hB0
          rcases hB0 with ⟨x, hx⟩
          exact ⟨x, (f2_eq_zero_or_one _).resolve_left hx⟩
      · constructor
        · push Not at hA1
          rcases hA1 with ⟨x, hx⟩
          refine ⟨x, ?_⟩
          dsimp only
          rw [(f2_eq_zero_or_one _).resolve_right hx, zero_mul]
        · push Not at hAB0
          rcases hAB0 with ⟨x, hx⟩
          exact ⟨x, (f2_eq_zero_or_one _).resolve_left hx⟩

end OpenFormula

namespace OpenCtx

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- Plug a subformula `H` into a single-hole context `C`. -/
def plug : OpenCtx U → OpenFormula U → OpenFormula U
  | .hole, H => H
  | .xorL C R, H => .xor (C.plug H) R
  | .xorR L C, H => .xor L (C.plug H)
  | .mulL tag C R, H => .mul tag (C.plug H) R
  | .mulR tag L C, H => .mul tag L (C.plug H)

/-- Open-depth of the hole inside `C`. -/
def holeOpenDepth : OpenCtx U → ℕ
  | .hole => 0
  | .xorL C _ => C.holeOpenDepth
  | .xorR _ C => C.holeOpenDepth
  | .mulL .opened C _ => 1 + C.holeOpenDepth
  | .mulL .none C _ => C.holeOpenDepth
  | .mulR .opened _ C => 1 + C.holeOpenDepth
  | .mulR .none _ C => C.holeOpenDepth

/-- The hole sits strictly outside every `.none` gate (only under `.xor` and `.mul .opened`). -/
def OnlyOpenedAbove : OpenCtx U → Prop
  | .hole => True
  | .xorL C _ => C.OnlyOpenedAbove
  | .xorR _ C => C.OnlyOpenedAbove
  | .mulL .opened C _ => C.OnlyOpenedAbove
  | .mulL .none _ _ => False
  | .mulR .opened _ C => C.OnlyOpenedAbove
  | .mulR .none _ _ => False

lemma plug_eval_congr (C : OpenCtx U) {H₁ H₂ : OpenFormula U} {x : U}
    (h : H₁.eval x = H₂.eval x) :
    (C.plug H₁).eval x = (C.plug H₂).eval x := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => simp [plug, ih]
  | xorR _ _ ih => simp [plug, ih]
  | mulL _ _ _ ih => simp [plug, ih]
  | mulR _ _ _ ih => simp [plug, ih]

lemma plug_andSize_sub (C : OpenCtx U) (H₁ H₂ : OpenFormula U) :
    (C.plug H₁).andSize + H₂.andSize = (C.plug H₂).andSize + H₁.andSize := by
  induction C with
  | hole => simp [plug]; omega
  | xorL _ _ ih => simp only [plug, OpenFormula.andSize_xor]; omega
  | xorR _ _ ih => simp only [plug, OpenFormula.andSize_xor]; omega
  | mulL _ _ _ ih => simp only [plug, OpenFormula.andSize_mul]; omega
  | mulR _ _ _ ih => simp only [plug, OpenFormula.andSize_mul]; omega

lemma plug_openDepth_replace_aff {C : OpenCtx U} (hC : C.OnlyOpenedAbove)
    (H : OpenFormula U) (b : F2) :
    (C.plug (.aff 0 b)).openDepth ≤ (C.plug H).openDepth := by
  induction C with
  | hole => simp [plug, OpenFormula.openDepth]
  | xorL _ _ ih =>
    simp only [plug, OpenFormula.openDepth]
    exact max_le_max (ih hC) le_rfl
  | xorR _ _ ih =>
    simp only [plug, OpenFormula.openDepth]
    exact max_le_max le_rfl (ih hC)
  | mulL tag _ _ ih =>
    cases tag with
    | none => exact False.elim hC
    | opened =>
      simp only [plug, OpenFormula.openDepth]
      have := ih hC; omega
  | mulR tag _ _ ih =>
    cases tag with
    | none => exact False.elim hC
    | opened =>
      simp only [plug, OpenFormula.openDepth]
      have := ih hC; omega

lemma plug_noOpenedInsideNone_replace_aff {C : OpenCtx U} (hC : C.OnlyOpenedAbove)
    {H : OpenFormula U} (hplug : (C.plug H).NoOpenedInsideNone) (b : F2) :
    (C.plug (.aff 0 b)).NoOpenedInsideNone := by
  induction C with
  | hole => trivial
  | xorL _ _ ih => exact ⟨ih hC hplug.1, hplug.2⟩
  | xorR _ _ ih => exact ⟨hplug.1, ih hC hplug.2⟩
  | mulL tag _ _ ih =>
    cases tag with
    | none => exact False.elim hC
    | opened => exact ⟨ih hC hplug.1, hplug.2⟩
  | mulR tag _ _ ih =>
    cases tag with
    | none => exact False.elim hC
    | opened => exact ⟨hplug.1, ih hC hplug.2⟩

lemma plug_sumBigUnmarked_replace_aff {M₀ : ℕ} {C : OpenCtx U} (hC : C.OnlyOpenedAbove)
    (H : OpenFormula U) (b : F2) :
    (C.plug (.aff 0 b)).sumBigUnmarked M₀ + H.sumBigUnmarked M₀ =
      (C.plug H).sumBigUnmarked M₀ := by
  induction C with
  | hole => simp [plug, OpenFormula.sumBigUnmarked]
  | xorL _ _ ih =>
    simp only [plug, OpenFormula.sumBigUnmarked]; have := ih hC; omega
  | xorR _ _ ih =>
    simp only [plug, OpenFormula.sumBigUnmarked]; have := ih hC; omega
  | mulL tag _ _ ih =>
    cases tag with
    | none => exact False.elim hC
    | opened =>
      simp only [plug, OpenFormula.sumBigUnmarked]; have := ih hC; omega
  | mulR tag _ _ ih =>
    cases tag with
    | none => exact False.elim hC
    | opened =>
      simp only [plug, OpenFormula.sumBigUnmarked]; have := ih hC; omega

lemma plug_allNonDeg_hole {C : OpenCtx U} (hC : C.OnlyOpenedAbove)
    {H : OpenFormula U} (hplug : (C.plug H).AllNonDeg) : H.AllNonDeg := by
  induction C with
  | hole => exact hplug
  | xorL _ _ ih => exact ih hC hplug.1
  | xorR _ _ ih => exact ih hC hplug.2
  | mulL tag _ _ ih =>
    cases tag with
    | none => exact False.elim hC
    | opened => exact ih hC hplug.1
  | mulR tag _ _ ih =>
    cases tag with
    | none => exact False.elim hC
    | opened => exact ih hC hplug.2.1

end OpenCtx

end Part1_OpenFormula

/-! ============================================================================
    PART 2A: `badCount` STRUCTURAL POTENTIAL, EXACT RATIONAL `rSeq`,
             AND ALL 5 BILINEAR CORNER LEMMAS OVER `ℝ`
    ============================================================================ -/

section Part2A_BadCountAndBilinearCorners

universe u

/-- Structural bad-gate potential `bad_d(F)`: counts ONLY small (`< M₀`) gates reached within `d`
levels of `θ`-balanced splits, while recursing into the larger child at the **SAME** level `d` on
`θ`-unbalanced gates (eliminating the shared-wrapper adversary completely!). -/
def badCount {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (d : ℕ) : SharedMultFormula U → ℕ
  | .aff _ _ => 0
  | .xor F₁ F₂ => if d = 0 then 0 else badCount M₀ θ d F₁ + badCount M₀ θ d F₂
  | .mul A B =>
    match d with
    | 0 => 0
    | d' + 1 =>
      let sA := A.andSize
      let sB := B.andSize
      let sG := sA + sB + 1
      if sG < M₀ then sG
      else if ((min sA sB + 1 : ℕ) : ℚ) ≤ θ * (sG : ℚ) then
        if sA ≤ sB then badCount M₀ θ (d' + 1) B else badCount M₀ θ (d' + 1) A
      else
        badCount M₀ θ d' A + badCount M₀ θ d' B

@[simp] lemma badCount_zero {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (F : SharedMultFormula U) :
    badCount M₀ θ 0 F = 0 := by
  cases F <;> rfl

@[simp] lemma badCount_aff {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (d : ℕ) (L : U →ₗ[F2] F2) (c : F2) :
    badCount M₀ θ d (.aff L c) = 0 := rfl

lemma badCount_xor_succ {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (d : ℕ) (F₁ F₂ : SharedMultFormula U) :
    badCount M₀ θ (d + 1) (.xor F₁ F₂) =
      badCount M₀ θ (d + 1) F₁ + badCount M₀ θ (d + 1) F₂ := rfl

lemma badCount_restrictAffine {U V : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (a : U) (φ : V →ₗ[F2] U) (d : ℕ) (F : SharedMultFormula U) :
    badCount M₀ θ d (F.restrictAffine a φ) = badCount M₀ θ d F := by
  induction F generalizing d with
  | aff _ _ => rfl
  | xor F₁ F₂ ih₁ ih₂ =>
    cases d with
    | zero => rfl
    | succ d' => simp only [SharedMultFormula.restrictAffine, badCount_xor_succ, ih₁, ih₂]
  | mul A B ihA ihB =>
    cases d with
    | zero => rfl
    | succ d' =>
      simp only [SharedMultFormula.restrictAffine, badCount,
        SharedMultFormula.restrictAffine_andSize]
      split_ifs <;> simp [ihA, ihB]

lemma badCount_restrictSub {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (a : U) (W : Submodule F2 U) (d : ℕ) (F : SharedMultFormula U) :
    badCount M₀ θ d (F.restrictSub a W) = badCount M₀ θ d F :=
  badCount_restrictAffine M₀ θ a W.subtype d F

lemma badCount_le_andSize {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (d : ℕ) (F : SharedMultFormula U) :
    badCount M₀ θ d F ≤ F.andSize := by
  induction F generalizing d with
  | aff _ _ => simp
  | xor F₁ F₂ ih₁ ih₂ =>
    cases d with
    | zero => simp
    | succ d' =>
      simp only [badCount_xor_succ, SharedMultFormula.andSize]
      have h1 := ih₁ (d' + 1)
      have h2 := ih₂ (d' + 1)
      omega
  | mul A B ihA ihB =>
    cases d with
    | zero => simp
    | succ d' =>
      simp only [badCount, SharedMultFormula.andSize]
      have hA1 := ihA (d' + 1)
      have hB1 := ihB (d' + 1)
      have hA0 := ihA d'
      have hB0 := ihB d'
      split_ifs <;> omega

lemma badCount_mono_d {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (F : SharedMultFormula U) :
    badCount M₀ θ d₁ F ≤ badCount M₀ θ d₂ F := by
  induction F generalizing d₁ d₂ with
  | aff _ _ => simp
  | xor F₁ F₂ ih₁ ih₂ =>
    cases d₁ with
    | zero => simp
    | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' =>
        simp only [badCount_xor_succ]
        exact Nat.add_le_add (ih₁ hd) (ih₂ hd)
  | mul A B ihA ihB =>
    cases d₁ with
    | zero => simp
    | succ d₁' =>
      cases d₂ with
      | zero => omega
      | succ d₂' =>
        simp only [badCount]
        split_ifs
        · exact le_rfl
        · exact ihB hd
        · exact ihA hd
        · exact Nat.add_le_add (ihA (by omega)) (ihB (by omega))

lemma badCount_mul_comm {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (d : ℕ) (A B : SharedMultFormula U)
    (hbal : ¬ ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ)) :
    badCount M₀ θ d (.mul A B) = badCount M₀ θ d (.mul B A) := by
  cases d with
  | zero => rfl
  | succ d' =>
    have hbal' : ¬ ((min B.andSize A.andSize + 1 : ℕ) : ℚ) ≤
        θ * ((B.andSize + A.andSize + 1 : ℕ) : ℚ) := by
      rwa [min_comm, add_comm B.andSize A.andSize]
    simp only [badCount, hbal, hbal', ↓reduceIte]
    by_cases hlt : A.andSize + B.andSize + 1 < M₀
    · have hlt' : B.andSize + A.andSize + 1 < M₀ := by omega
      simp [hlt, hlt']; omega
    · have hlt' : ¬ B.andSize + A.andSize + 1 < M₀ := by omega
      rw [if_neg hlt, if_neg hlt', add_comm]

lemma badCount_flattenXor {U : Type u} [AddCommGroup U] [Module F2 U]
    (M₀ : ℕ) (θ : ℚ) (d : ℕ) (F : SharedMultFormula U) :
    ((SharedMultFormula.flattenXor F).2.2.map
      (fun p => badCount M₀ θ d (.mul p.1 p.2))).sum = badCount M₀ θ d F := by
  cases d with
  | zero =>
    simp [badCount_zero]
  | succ d' =>
    induction F with
    | aff _ _ => simp [SharedMultFormula.flattenXor]
    | mul A B => simp [SharedMultFormula.flattenXor]
    | xor F₁ F₂ ih₁ ih₂ =>
      simp only [SharedMultFormula.flattenXor, List.map_append, List.sum_append,
        badCount_xor_succ, ih₁, ih₂]

/-- Exact rational bilinear corner maximum `μ(R', r_prev, θ, jumpK)` over ALL `(x, u) ∈ [0, 1/2] × [0, 1]`
(zero grids, zero floats!). -/
def exactStepMu (R' rPrev θ jumpK : ℚ) : ℚ :=
  let vC : ℚ := R' / 2
  let vA0 : ℚ := ((2 - 2 * R') / (2 - R')) * rPrev
  let vAh : ℚ := R' / 2 + ((1 - R') / (2 - R')) * rPrev
  let vU0 : ℚ := ((1 - R') / (1 - θ)) * rPrev
  let vUh : ℚ := R' / 2 + ((1 - R') / (1 - θ)) * rPrev / 2
  let vB10 : ℚ := (1 - R') * rPrev
  let vB1h : ℚ := (R' * (1 + (1 - R') * jumpK) + (1 - R') * rPrev) / 2
  let vB2 : ℚ := (R' + (1 - R') * jumpK) / 2
  max vC (max (max vA0 vAh) (max (max vU0 vUh) (max (max vB10 vB1h) vB2)))

/-- One step of the `rSeq` recurrence at level `d + 2` given values `prev` at levels `≤ d + 1`. -/
def rSeqStep (M₀ : ℕ) (θ : ℚ) (d : ℕ) (prev : ℕ → ℚ) : ℚ :=
  let rPrev := prev (d + 1)
  let ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  let cands : Finset ℚ := insert (1 / 2) (Finset.univ.image fun i : Fin d =>
    let K := i.val + 1
    let R' := prev (d - K) + ηM
    if R' < 1 then exactStepMu R' rPrev θ ((1 - θ) ^ K) else 1 / 2)
  let μd := cands.min' (Finset.insert_nonempty _ _)
  min rPrev (max θ (max (μd + ηM) ((1 - θ) * rPrev + ηM)))

/-- Structurally recursive prefix table for `rSeq` (zero `WellFounded` overhead!). -/
def rSeqFn (M₀ : ℕ) (θ : ℚ) : ℕ → (ℕ → ℚ)
  | 0 => fun _ => 1
  | 1 => fun k => if k = 0 then 1 else min 1 (max θ (1 - θ + 1 / (M₀ : ℚ)))
  | d + 2 =>
    let prev := rSeqFn M₀ θ (d + 1)
    let val := rSeqStep M₀ θ d prev
    fun k => if k ≤ d + 1 then prev k else val

/-- Exact non-increasing rational sequence `r_d(M₀, θ)` for Theorem A (`depth_d_const_forcing`). -/
def rSeq (M₀ : ℕ) (θ : ℚ) (d : ℕ) : ℚ := rSeqFn M₀ θ d d

lemma rSeq_zero (M₀ : ℕ) (θ : ℚ) : rSeq M₀ θ 0 = 1 := rfl

lemma rSeq_one (M₀ : ℕ) (θ : ℚ) :
    rSeq M₀ θ 1 = min 1 (max θ (1 - θ + 1 / (M₀ : ℚ))) := rfl

lemma rSeqFn_eq_rSeq (M₀ : ℕ) (θ : ℚ) :
    ∀ {m k : ℕ}, k ≤ m → rSeqFn M₀ θ m k = rSeq M₀ θ k := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m' ih =>
    intro k hk
    cases m' with
    | zero =>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> rfl
    | succ d =>
      by_cases hle : k ≤ d + 1
      · change (if k ≤ d + 1 then rSeqFn M₀ θ (d + 1) k else _) = rSeq M₀ θ k
        rw [if_pos hle]
        exact ih hle
      · have hkeq : k = d + 2 := by omega
        subst hkeq; rfl

lemma rSeqStep_congr (M₀ : ℕ) (θ : ℚ) (d : ℕ) {f g : ℕ → ℚ}
    (h : ∀ k ≤ d + 1, f k = g k) :
    rSeqStep M₀ θ d f = rSeqStep M₀ θ d g := by
  unfold rSeqStep
  have h1 : f (d + 1) = g (d + 1) := h (d + 1) le_rfl
  have h2 : (Finset.univ.image fun i : Fin d =>
      let K := i.val + 1
      let R' := f (d - K) + 2 / (θ * (M₀ : ℚ))
      if R' < 1 then exactStepMu R' (f (d + 1)) θ ((1 - θ) ^ K) else 1 / 2) =
    (Finset.univ.image fun i : Fin d =>
      let K := i.val + 1
      let R' := g (d - K) + 2 / (θ * (M₀ : ℚ))
      if R' < 1 then exactStepMu R' (g (d + 1)) θ ((1 - θ) ^ K) else 1 / 2) := by
    refine Finset.image_congr fun i _ => ?_
    dsimp only
    have hi : d - (i.val + 1) ≤ d + 1 := by omega
    rw [h _ hi, h1]
  have h3 : (insert (1 / 2) (Finset.univ.image fun i : Fin d =>
      let K := i.val + 1
      let R' := f (d - K) + 2 / (θ * (M₀ : ℚ))
      if R' < 1 then exactStepMu R' (f (d + 1)) θ ((1 - θ) ^ K) else 1 / 2)).min'
        (Finset.insert_nonempty _ _) =
    (insert (1 / 2) (Finset.univ.image fun i : Fin d =>
      let K := i.val + 1
      let R' := g (d - K) + 2 / (θ * (M₀ : ℚ))
      if R' < 1 then exactStepMu R' (g (d + 1)) θ ((1 - θ) ^ K) else 1 / 2)).min'
        (Finset.insert_nonempty _ _) := by
    congr 1
    exact congrArg (insert (1 / 2)) h2
  dsimp only
  rw [h3, h1]

lemma rSeq_add_two (M₀ : ℕ) (θ : ℚ) (d : ℕ) :
    rSeq M₀ θ (d + 2) = rSeqStep M₀ θ d (rSeq M₀ θ) := by
  change (if d + 2 ≤ d + 1 then _ else rSeqStep M₀ θ d (rSeqFn M₀ θ (d + 1))) = _
  rw [if_neg (by omega)]
  exact rSeqStep_congr M₀ θ d (fun k hk => rSeqFn_eq_rSeq M₀ θ hk)

lemma rSeq_add_two_le_half (M₀ : ℕ) (θ : ℚ) (d : ℕ) :
    rSeq M₀ θ (d + 2) ≤
      max θ (max (1 / 2 + 2 / (θ * (M₀ : ℚ)))
        ((1 - θ) * rSeq M₀ θ (d + 1) + 2 / (θ * (M₀ : ℚ)))) := by
  rw [rSeq_add_two]; unfold rSeqStep
  refine le_trans (min_le_right _ _)
    (max_le (le_max_left _ _) (max_le ?_ (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hle : (insert (1 / 2) (Finset.univ.image fun i : Fin d =>
      let K := i.val + 1
      let R' := rSeq M₀ θ (d - K) + 2 / (θ * (M₀ : ℚ))
      if R' < 1 then exactStepMu R' (rSeq M₀ θ (d + 1)) θ ((1 - θ) ^ K) else 1 / 2)).min'
        (Finset.insert_nonempty _ _) ≤ 1 / 2 :=
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma rSeq_add_two_le_of_cand (M₀ : ℕ) (θ : ℚ) {d K : ℕ}
    (hK1 : 1 ≤ K) (hKd : K ≤ d)
    (hR' : rSeq M₀ θ (d - K) + 2 / (θ * (M₀ : ℚ)) < 1) :
    rSeq M₀ θ (d + 2) ≤
      max θ (max (exactStepMu (rSeq M₀ θ (d - K) + 2 / (θ * (M₀ : ℚ)))
          (rSeq M₀ θ (d + 1)) θ ((1 - θ) ^ K) + 2 / (θ * (M₀ : ℚ)))
        ((1 - θ) * rSeq M₀ θ (d + 1) + 2 / (θ * (M₀ : ℚ)))) := by
  rw [rSeq_add_two]; unfold rSeqStep
  refine le_trans (min_le_right _ _)
    (max_le (le_max_left _ _) (max_le ?_ (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hmem : exactStepMu (rSeq M₀ θ (d - K) + 2 / (θ * (M₀ : ℚ)))
      (rSeq M₀ θ (d + 1)) θ ((1 - θ) ^ K) ∈
    insert (1 / 2) (Finset.univ.image fun i : Fin d =>
      let K' := i.val + 1
      let R' := rSeq M₀ θ (d - K') + 2 / (θ * (M₀ : ℚ))
      if R' < 1 then exactStepMu R' (rSeq M₀ θ (d + 1)) θ ((1 - θ) ^ K') else 1 / 2) := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨K - 1, by omega⟩, Finset.mem_univ _, ?_⟩)
    dsimp only
    have hKeq : K - 1 + 1 = K := by omega
    rw [hKeq, if_pos hR']
  have hle := Finset.min'_le _ _ hmem
  exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma rSeq_succ_le (M₀ : ℕ) (θ : ℚ) (d : ℕ) :
    rSeq M₀ θ (d + 1) ≤ rSeq M₀ θ d := by
  cases d with
  | zero => rw [rSeq_zero, rSeq_one]; exact min_le_left _ _
  | succ d' => rw [rSeq_add_two]; unfold rSeqStep; exact min_le_left _ _

lemma rSeq_antitone (M₀ : ℕ) (θ : ℚ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    rSeq M₀ θ d₂ ≤ rSeq M₀ θ d₁ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (rSeq_succ_le M₀ θ _) ih

lemma rSeq_le_one (M₀ : ℕ) (θ : ℚ) (d : ℕ) : rSeq M₀ θ d ≤ 1 := by
  simpa [rSeq_zero] using rSeq_antitone M₀ θ (Nat.zero_le d)

lemma theta_le_rSeq {M₀ : ℕ} {θ : ℚ} (hθ_le : θ ≤ 1) (d : ℕ) :
    θ ≤ rSeq M₀ θ d := by
  induction d with
  | zero => simpa [rSeq_zero] using hθ_le
  | succ d' ih =>
    cases d' with
    | zero =>
      rw [rSeq_one]
      exact le_min hθ_le (le_max_left _ _)
    | succ d'' =>
      rw [rSeq_add_two]; unfold rSeqStep
      exact le_min ih (le_max_left _ _)

/-! ### Exact 5 Bilinear Corner Lemmas over `ℝ` -/

lemma bilinear_corner_C {R' rPrev θ jumpK : ℚ} {sA sG : ℝ}
    (hR'_nn : (0 : ℝ) ≤ (R' : ℝ)) (hsA_nn : 0 ≤ sA) (hsA : 2 * sA ≤ sG) :
    (R' : ℝ) * sA ≤ (exactStepMu R' rPrev θ jumpK : ℝ) * sG := by
  have hC : (R' : ℝ) / 2 ≤ (exactStepMu R' rPrev θ jumpK : ℝ) := by
    have : R' / 2 ≤ exactStepMu R' rPrev θ jumpK := le_max_left _ _
    exact_mod_cast this
  have hsG : 0 ≤ sG := by linarith
  nlinarith

lemma bilinear_corner_A {R' rPrev θ jumpK : ℚ} {sA sB sG S_prev : ℝ}
    (hR'_pos : (0 : ℝ) < (R' : ℝ)) (hR'_lt : (R' : ℝ) < 1)
    (hrPrev_nn : (0 : ℝ) ≤ (rPrev : ℝ))
    (hsA_nn : 0 ≤ sA) (hsA_half : 2 * sA ≤ sG) (hsB_le : sB ≤ sG - sA) :
    let lamA : ℝ := (R' : ℝ) / (2 - (R' : ℝ))
    0 ≤ lamA ∧ lamA ≤ 1 ∧
    lamA * ((R' : ℝ) * (sA - S_prev) + S_prev) +
      (1 - lamA) * ((R' : ℝ) * (sA - S_prev) + ((R' : ℝ) / 2) * S_prev + (rPrev : ℝ) * sB)
      ≤ (exactStepMu R' rPrev θ jumpK : ℝ) * sG := by
  intro lamA
  have hden : (0 : ℝ) < 2 - (R' : ℝ) := by linarith
  have hlam_nn : 0 ≤ lamA := div_nonneg (le_of_lt hR'_pos) (le_of_lt hden)
  have hlam_le : lamA ≤ 1 := (div_le_one hden).mpr (by linarith)
  refine ⟨hlam_nn, hlam_le, ?_⟩
  have hid : lamA * ((R' : ℝ) * (sA - S_prev) + S_prev) +
      (1 - lamA) * ((R' : ℝ) * (sA - S_prev) + ((R' : ℝ) / 2) * S_prev + (rPrev : ℝ) * sB) =
      (R' : ℝ) * sA + ((2 - 2 * (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ) * sB := by
    dsimp only [lamA]
    field_simp
    ring
  rw [hid]
  have hcoef_nn : (0 : ℝ) ≤ ((2 - 2 * (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ) :=
    mul_nonneg (div_nonneg (by linarith) (le_of_lt hden)) hrPrev_nn
  have hstep1 : (R' : ℝ) * sA + ((2 - 2 * (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ) * sB ≤
      (R' : ℝ) * sA + ((2 - 2 * (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ) * (sG - sA) := by
    nlinarith
  have hA0 : ((2 - 2 * (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ) ≤
      (exactStepMu R' rPrev θ jumpK : ℝ) := by
    have : ((2 - 2 * R') / (2 - R')) * rPrev ≤ exactStepMu R' rPrev θ jumpK :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    exact_mod_cast this
  have hAh : (R' : ℝ) / 2 + ((1 - (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ) ≤
      (exactStepMu R' rPrev θ jumpK : ℝ) := by
    have : R' / 2 + ((1 - R') / (2 - R')) * rPrev ≤ exactStepMu R' rPrev θ jumpK :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    exact_mod_cast this
  have hlin : (R' : ℝ) * sA + ((2 - 2 * (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ) * (sG - sA) =
      (sG - 2 * sA) * (((2 - 2 * (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ)) +
      (2 * sA) * ((R' : ℝ) / 2 + ((1 - (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ)) := by
    field_simp
    ring
  have hfin : (sG - 2 * sA) * (((2 - 2 * (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ)) +
      (2 * sA) * ((R' : ℝ) / 2 + ((1 - (R' : ℝ)) / (2 - (R' : ℝ))) * (rPrev : ℝ)) ≤
      (sG - 2 * sA) * (exactStepMu R' rPrev θ jumpK : ℝ) +
      (2 * sA) * (exactStepMu R' rPrev θ jumpK : ℝ) := by
    nlinarith
  linarith

lemma bilinear_corner_U {R' rPrev θ jumpK : ℚ} {sA sB sG S_prev : ℝ}
    (hθ_lt : (θ : ℝ) < 1) (hθ_le_R' : (θ : ℝ) ≤ (R' : ℝ)) (hR'_lt : (R' : ℝ) < 1)
    (hrPrev_nn : (0 : ℝ) ≤ (rPrev : ℝ))
    (hsA_nn : 0 ≤ sA) (hsA_half : 2 * sA ≤ sG) (hsB_le : sB ≤ sG - sA) :
    let lamU : ℝ := ((R' : ℝ) - (θ : ℝ)) / (1 - (θ : ℝ))
    0 ≤ lamU ∧ lamU ≤ 1 ∧
    lamU * ((R' : ℝ) * (sA - S_prev) + S_prev) +
      (1 - lamU) * ((R' : ℝ) * (sA - S_prev) + (θ : ℝ) * S_prev + (rPrev : ℝ) * sB)
      ≤ (exactStepMu R' rPrev θ jumpK : ℝ) * sG := by
  intro lamU
  have hden : (0 : ℝ) < 1 - (θ : ℝ) := by linarith
  have hlam_nn : 0 ≤ lamU := div_nonneg (by linarith) (le_of_lt hden)
  have hlam_le : lamU ≤ 1 := (div_le_one hden).mpr (by linarith)
  refine ⟨hlam_nn, hlam_le, ?_⟩
  have hid : lamU * ((R' : ℝ) * (sA - S_prev) + S_prev) +
      (1 - lamU) * ((R' : ℝ) * (sA - S_prev) + (θ : ℝ) * S_prev + (rPrev : ℝ) * sB) =
      (R' : ℝ) * sA + ((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ) * sB := by
    dsimp only [lamU]
    field_simp
    ring
  rw [hid]
  have hcoef_nn : (0 : ℝ) ≤ ((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ) :=
    mul_nonneg (div_nonneg (by linarith) (le_of_lt hden)) hrPrev_nn
  have hstep1 : (R' : ℝ) * sA + ((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ) * sB ≤
      (R' : ℝ) * sA + ((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ) * (sG - sA) := by
    nlinarith
  have hU0 : ((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ) ≤
      (exactStepMu R' rPrev θ jumpK : ℝ) := by
    have : ((1 - R') / (1 - θ)) * rPrev ≤ exactStepMu R' rPrev θ jumpK :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact_mod_cast this
  have hUh : (R' : ℝ) / 2 + ((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ) / 2 ≤
      (exactStepMu R' rPrev θ jumpK : ℝ) := by
    have : R' / 2 + ((1 - R') / (1 - θ)) * rPrev / 2 ≤ exactStepMu R' rPrev θ jumpK :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact_mod_cast this
  have hlin : (R' : ℝ) * sA + ((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ) * (sG - sA) =
      (sG - 2 * sA) * (((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ)) +
      (2 * sA) * ((R' : ℝ) / 2 + ((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ) / 2) := by
    field_simp
    ring
  have hfin : (sG - 2 * sA) * (((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ)) +
      (2 * sA) * ((R' : ℝ) / 2 + ((1 - (R' : ℝ)) / (1 - (θ : ℝ))) * (rPrev : ℝ) / 2) ≤
      (sG - 2 * sA) * (exactStepMu R' rPrev θ jumpK : ℝ) +
      (2 * sA) * (exactStepMu R' rPrev θ jumpK : ℝ) := by
    nlinarith
  linarith

lemma bilinear_corner_B1 {R' rPrev θ jumpK : ℚ} {sA sB sG S_prev : ℝ}
    (hR'_nn : (0 : ℝ) ≤ (R' : ℝ)) (hR'_lt : (R' : ℝ) < 1)
    (hrPrev_nn : (0 : ℝ) ≤ (rPrev : ℝ))
    (hsA_nn : 0 ≤ sA) (hsA_half : 2 * sA ≤ sG) (hsB_le : sB ≤ sG - sA) :
    let lamB : ℝ := (R' : ℝ)
    0 ≤ lamB ∧ lamB ≤ 1 ∧
    lamB * ((R' : ℝ) * (sA - S_prev) + S_prev) +
      (1 - lamB) * ((R' : ℝ) * (sA - S_prev) + (R' : ℝ) * (jumpK : ℝ) * sA + (rPrev : ℝ) * sB)
      ≤ (exactStepMu R' rPrev θ jumpK : ℝ) * sG := by
  intro lamB
  refine ⟨hR'_nn, le_of_lt hR'_lt, ?_⟩
  have hid : lamB * ((R' : ℝ) * (sA - S_prev) + S_prev) +
      (1 - lamB) * ((R' : ℝ) * (sA - S_prev) + (R' : ℝ) * (jumpK : ℝ) * sA + (rPrev : ℝ) * sB) =
      (R' : ℝ) * (1 + (1 - (R' : ℝ)) * (jumpK : ℝ)) * sA + (1 - (R' : ℝ)) * (rPrev : ℝ) * sB := by
    dsimp only [lamB]; ring
  rw [hid]
  have hcoef_nn : (0 : ℝ) ≤ (1 - (R' : ℝ)) * (rPrev : ℝ) := mul_nonneg (by linarith) hrPrev_nn
  have hstep1 : (R' : ℝ) * (1 + (1 - (R' : ℝ)) * (jumpK : ℝ)) * sA +
        (1 - (R' : ℝ)) * (rPrev : ℝ) * sB ≤
      (R' : ℝ) * (1 + (1 - (R' : ℝ)) * (jumpK : ℝ)) * sA +
        (1 - (R' : ℝ)) * (rPrev : ℝ) * (sG - sA) := by
    nlinarith
  have hB10 : (1 - (R' : ℝ)) * (rPrev : ℝ) ≤ (exactStepMu R' rPrev θ jumpK : ℝ) := by
    have : (1 - R') * rPrev ≤ exactStepMu R' rPrev θ jumpK :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact_mod_cast this
  have hB1h : ((R' : ℝ) * (1 + (1 - (R' : ℝ)) * (jumpK : ℝ)) + (1 - (R' : ℝ)) * (rPrev : ℝ)) / 2 ≤
      (exactStepMu R' rPrev θ jumpK : ℝ) := by
    have : (R' * (1 + (1 - R') * jumpK) + (1 - R') * rPrev) / 2 ≤ exactStepMu R' rPrev θ jumpK :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact_mod_cast this
  have hlin : (R' : ℝ) * (1 + (1 - (R' : ℝ)) * (jumpK : ℝ)) * sA +
        (1 - (R' : ℝ)) * (rPrev : ℝ) * (sG - sA) =
      (sG - 2 * sA) * ((1 - (R' : ℝ)) * (rPrev : ℝ)) +
      (2 * sA) * (((R' : ℝ) * (1 + (1 - (R' : ℝ)) * (jumpK : ℝ)) +
        (1 - (R' : ℝ)) * (rPrev : ℝ)) / 2) := by ring
  have hfin : (sG - 2 * sA) * ((1 - (R' : ℝ)) * (rPrev : ℝ)) +
      (2 * sA) * (((R' : ℝ) * (1 + (1 - (R' : ℝ)) * (jumpK : ℝ)) +
        (1 - (R' : ℝ)) * (rPrev : ℝ)) / 2) ≤
      (sG - 2 * sA) * (exactStepMu R' rPrev θ jumpK : ℝ) +
      (2 * sA) * (exactStepMu R' rPrev θ jumpK : ℝ) := by
    nlinarith
  linarith

lemma bilinear_corner_B2 {R' rPrev θ jumpK : ℚ} {sA sG S_prev : ℝ}
    (hR'_nn : (0 : ℝ) ≤ (R' : ℝ)) (hR'_lt : (R' : ℝ) < 1)
    (hjump_nn : (0 : ℝ) ≤ (jumpK : ℝ))
    (hsA_nn : 0 ≤ sA) (hS_le : S_prev ≤ (jumpK : ℝ) * sA) (hsA_half : 2 * sA ≤ sG) :
    (R' : ℝ) * (sA - S_prev) + S_prev ≤ (exactStepMu R' rPrev θ jumpK : ℝ) * sG := by
  have hB2 : ((R' : ℝ) + (1 - (R' : ℝ)) * (jumpK : ℝ)) / 2 ≤
      (exactStepMu R' rPrev θ jumpK : ℝ) := by
    have : (R' + (1 - R') * jumpK) / 2 ≤ exactStepMu R' rPrev θ jumpK :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact_mod_cast this
  have h1 : (R' : ℝ) * (sA - S_prev) + S_prev = (R' : ℝ) * sA + (1 - (R' : ℝ)) * S_prev := by ring
  have h2 : (R' : ℝ) * sA + (1 - (R' : ℝ)) * S_prev ≤
      ((R' : ℝ) + (1 - (R' : ℝ)) * (jumpK : ℝ)) * sA := by nlinarith
  have hcoef_nn : (0 : ℝ) ≤ (R' : ℝ) + (1 - (R' : ℝ)) * (jumpK : ℝ) := by nlinarith
  have hsG_nn : 0 ≤ sG := by linarith
  nlinarith

end Part2A_BadCountAndBilinearCorners

/-! ============================================================================
    PART 2B: THEOREM A (`depth_d_const_forcing`) & CLOSED-FORM BLOCK CONTRACTION
    ============================================================================ -/

section Part2B_TheoremAAndBlockContraction

universe u

private lemma hasConstRestriction_congr {V : Type u} [AddCommGroup V] [Module F2 V]
    {f g : V → F2} {b : F2} {c : ℕ} (hfg : ∀ x, f x = g x)
    (h : HasConstRestriction f b c) : HasConstRestriction g b c := by
  rcases h with ⟨a, W, hdim, hconst⟩
  exact ⟨a, W, hdim, fun w => (hfg (a + w.val)).symm.trans (hconst w)⟩

private lemma force_small_mul_zero {V : Type u} [AddCommGroup V] [Module F2 V]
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
      by_contra hno
      push Not at hno
      refine hnc ⟨1, fun x => ?_⟩
      rw [hA1 x, (f2_eq_zero_or_one _).resolve_left (hno x), one_mul]
    refine ⟨B.andSize + 1, by omega, ?_⟩
    rcases shared_formula_hasConstRestriction B hB0 with ⟨a, W, hdim, hconst⟩
    exact ⟨a, W, hdim, fun w => by simp [SharedMultFormula.eval, hconst w]⟩

private lemma force_const_min_convex {V : Type u} [AddCommGroup V] [Module F2 V]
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

/-! ### Active-Queue Helpers for the Stop-When-`A`-Becomes-`1` Loop -/

private def evalActive {V : Type u} [AddCommGroup V] [Module F2 V]
    (L : V →ₗ[F2] F2) (c : F2)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) (x : V) : F2 :=
  (L x + c) + (act.map fun t => t.1.eval x * t.2.1.eval x).sum

private def sumActiveSize {V : Type u} [AddCommGroup V] [Module F2 V]
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) : ℕ :=
  (act.map fun t => t.1.andSize + t.2.1.andSize + 1).sum

private def sumActiveBad {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (d₁ : ℕ)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) : ℕ :=
  (act.map fun t => badCount M₀ θ (d₁ - t.2.2) (.mul t.1 t.2.1)).sum

private def restrictSubActive {V : Type u} [AddCommGroup V] [Module F2 V]
    (a : V) (W : Submodule F2 V)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    List (SharedMultFormula W × SharedMultFormula W × ℕ) :=
  act.map fun t => (t.1.restrictSub a W, t.2.1.restrictSub a W, t.2.2)

private lemma sumActiveSize_append {V : Type u} [AddCommGroup V] [Module F2 V]
    (a₁ a₂ : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    sumActiveSize (a₁ ++ a₂) = sumActiveSize a₁ + sumActiveSize a₂ := by
  simp [sumActiveSize, List.map_append, List.sum_append]

private lemma sumActiveBad_cons {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (d₁ : ℕ)
    (t : SharedMultFormula V × SharedMultFormula V × ℕ)
    (rest : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    sumActiveBad M₀ θ d₁ (t :: rest) =
      badCount M₀ θ (d₁ - t.2.2) (.mul t.1 t.2.1) + sumActiveBad M₀ θ d₁ rest := rfl

private lemma sumPairSize_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (a : V) (W : Submodule F2 V) (l : List (SharedMultFormula V × SharedMultFormula V)) :
    SharedMultFormula.sumPairSize (l.map fun p => (p.1.restrictSub a W, p.2.restrictSub a W)) =
      SharedMultFormula.sumPairSize l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, SharedMultFormula.sumPairSize, SharedMultFormula.pairSize,
      List.sum_cons, SharedMultFormula.restrictSub_andSize] at ih ⊢
    omega

private lemma badQueue_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (d : ℕ) (a : V) (W : Submodule F2 V)
    (l : List (SharedMultFormula V × SharedMultFormula V)) :
    ((l.map fun p => (p.1.restrictSub a W, p.2.restrictSub a W)).map
      fun p => badCount M₀ θ d (.mul p.1 p.2)).sum =
      (l.map fun p => badCount M₀ θ d (.mul p.1 p.2)).sum := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have h1 : badCount M₀ θ d (.mul (p.1.restrictSub a W) (p.2.restrictSub a W)) =
        badCount M₀ θ d (.mul p.1 p.2) :=
      badCount_restrictSub M₀ θ a W d (.mul p.1 p.2)
    omega

private lemma evalPairList_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (a : V) (W : Submodule F2 V)
    (l : List (SharedMultFormula V × SharedMultFormula V)) (w : W) :
    SharedMultFormula.evalPairList (l.map fun p => (p.1.restrictSub a W, p.2.restrictSub a W)) w =
      SharedMultFormula.evalPairList l (a + w.val) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, SharedMultFormula.evalPairList, List.sum_cons,
      SharedMultFormula.restrictSub_eval] at ih ⊢
    rw [ih]

private lemma sumActiveBad_append {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (d₁ : ℕ)
    (a₁ a₂ : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    sumActiveBad M₀ θ d₁ (a₁ ++ a₂) = sumActiveBad M₀ θ d₁ a₁ + sumActiveBad M₀ θ d₁ a₂ := by
  simp [sumActiveBad, List.map_append, List.sum_append]

private lemma evalActive_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (a : V) (W : Submodule F2 V) (L : V →ₗ[F2] F2) (c : F2)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) (w : W) :
    evalActive (L.comp W.subtype) (L a + c) (restrictSubActive a W act) w =
      evalActive L c act (a + w.val) := by
  unfold evalActive restrictSubActive
  have hmap : (List.map (fun t => t.1.eval w * t.2.1.eval w)
      (List.map (fun t => (t.1.restrictSub a W, t.2.1.restrictSub a W, t.2.2)) act)) =
      List.map (fun t => t.1.eval (a + w.val) * t.2.1.eval (a + w.val)) act := by
    induction act with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.map_cons, SharedMultFormula.restrictSub_eval, ih]
  rw [hmap]
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]
  ring

private lemma sumActiveSize_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (a : V) (W : Submodule F2 V)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    sumActiveSize (restrictSubActive a W act) = sumActiveSize act := by
  induction act with
  | nil => rfl
  | cons t rest ih =>
    simp only [restrictSubActive, List.map_cons, sumActiveSize, List.sum_cons,
      SharedMultFormula.restrictSub_andSize] at ih ⊢
    omega

private lemma sumActiveBad_restrictSub {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (d₁ : ℕ) (a : V) (W : Submodule F2 V)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    sumActiveBad M₀ θ d₁ (restrictSubActive a W act) = sumActiveBad M₀ θ d₁ act := by
  induction act with
  | nil => rfl
  | cons t rest ih =>
    simp only [restrictSubActive, List.map_cons, sumActiveBad, List.sum_cons] at ih ⊢
    have h1 : badCount M₀ θ (d₁ - t.2.2) (.mul (t.1.restrictSub a W) (t.2.1.restrictSub a W)) =
        badCount M₀ θ (d₁ - t.2.2) (.mul t.1 t.2.1) :=
      badCount_restrictSub M₀ θ a W (d₁ - t.2.2) (.mul t.1 t.2.1)
    omega

private def activeToFormula {V : Type u} [AddCommGroup V] [Module F2 V]
    (L : V →ₗ[F2] F2) (c : F2)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) : SharedMultFormula V :=
  SharedMultFormula.ofXorList L c (act.map fun t => (t.1, t.2.1))

private lemma activeToFormula_andSize {V : Type u} [AddCommGroup V] [Module F2 V]
    (L : V →ₗ[F2] F2) (c : F2)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) :
    (activeToFormula L c act).andSize = sumActiveSize act := by
  unfold activeToFormula
  rw [SharedMultFormula.ofXorList_andSize]
  induction act with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, SharedMultFormula.sumPairSize, SharedMultFormula.pairSize,
      List.sum_cons, sumActiveSize] at ih ⊢
    omega

private lemma activeToFormula_eval {V : Type u} [AddCommGroup V] [Module F2 V]
    (L : V →ₗ[F2] F2) (c : F2)
    (act : List (SharedMultFormula V × SharedMultFormula V × ℕ)) (x : V) :
    (activeToFormula L c act).eval x = evalActive L c act x := by
  unfold activeToFormula evalActive
  rw [SharedMultFormula.ofXorList_eval]
  congr 1
  induction act with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, SharedMultFormula.evalPairList, List.sum_cons] at ih ⊢
    rw [ih]

private lemma sumActiveSize_map_dep {V : Type u} [AddCommGroup V] [Module F2 V]
    (ts : List (SharedMultFormula V × SharedMultFormula V)) (dep : ℕ) :
    sumActiveSize (ts.map fun p => (p.1, p.2, dep)) = SharedMultFormula.sumPairSize ts := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, sumActiveSize, SharedMultFormula.sumPairSize,
      SharedMultFormula.pairSize, List.sum_cons] at ih ⊢
    omega

private lemma sumActiveBad_map_dep {V : Type u} [AddCommGroup V] [Module F2 V]
    (M₀ : ℕ) (θ : ℚ) (d₁ dep : ℕ)
    (ts : List (SharedMultFormula V × SharedMultFormula V)) :
    sumActiveBad M₀ θ d₁ (ts.map fun p => (p.1, p.2, dep)) =
      (ts.map fun p => badCount M₀ θ (d₁ - dep) (.mul p.1 p.2)).sum := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, sumActiveBad, List.sum_cons] at ih ⊢
    omega

private lemma evalActive_map_dep_append {V : Type u} [AddCommGroup V] [Module F2 V]
    (L L₂ : V →ₗ[F2] F2) (c c₂ : F2)
    (ts : List (SharedMultFormula V × SharedMultFormula V)) (dep : ℕ)
    (rest : List (SharedMultFormula V × SharedMultFormula V × ℕ)) (x : V) :
    evalActive (L + L₂) (c + c₂) ((ts.map fun p => (p.1, p.2, dep)) ++ rest) x =
      ((L₂ x + c₂) + SharedMultFormula.evalPairList ts x) + evalActive L c rest x := by
  unfold evalActive
  have hmap : ((ts.map fun p => (p.1, p.2, dep)).map fun t => t.1.eval x * t.2.1.eval x).sum =
      SharedMultFormula.evalPairList ts x := by
    induction ts with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, SharedMultFormula.evalPairList] at ih ⊢
      rw [ih]
  simp only [List.map_append, List.sum_append, hmap, LinearMap.add_apply]
  ring

private lemma evalActive_restrictSub_unfold {V : Type u} [AddCommGroup V] [Module F2 V]
    (a₁ : V) (W₁ : Submodule F2 V)
    (L_cur : V →ₗ[F2] F2) (c_cur : F2)
    (U_f V_f sm lg : SharedMultFormula V) (dep : ℕ)
    (rest : List (SharedMultFormula V × SharedMultFormula V × ℕ))
    (hQ : ∀ x : V, U_f.eval x * V_f.eval x = sm.eval x * lg.eval x)
    (hsm : ∀ w : W₁, sm.eval (a₁ + w.val) = 1) (w : W₁) :
    let fl := SharedMultFormula.flattenXor (lg.restrictSub a₁ W₁)
    evalActive (L_cur.comp W₁.subtype + fl.1) ((L_cur a₁ + c_cur) + fl.2.1)
      ((fl.2.2.map fun p => (p.1, p.2, dep + 1)) ++ restrictSubActive a₁ W₁ rest) w =
      evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w.val) := by
  intro fl
  rw [evalActive_map_dep_append, SharedMultFormula.flattenXor_eval, evalActive_restrictSub]
  simp only [SharedMultFormula.restrictSub_eval, evalActive, List.map_cons,
    List.sum_cons, hQ (a₁ + w.val), hsm w, one_mul]
  ring

private lemma loop_branch3_balanced
    {M₀ d₀ K sA sB sG badA badB : ℕ} {θ : ℚ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2) (hM₀ : 4 ≤ θ * (M₀ : ℚ))
    (hK_le : K ≤ d₀)
    (hR'_lt : rSeq M₀ θ (d₀ - K) + 2 / (θ * (M₀ : ℚ)) < 1)
    (hsG : sA + sB + 1 = sG) (hsAB : sA ≤ sB) (hsG_big : M₀ ≤ sG)
    (hIH : ∀ d_sub < d₀ + 2,
      ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
        (H : SharedMultFormula W),
        ∃ (b : F2) (c : ℕ), HasConstRestriction H.eval b c ∧
          (c : ℝ) ≤ (rSeq M₀ θ d_sub : ℝ) * (H.andSize : ℝ) + (badCount M₀ θ d_sub H : ℝ) + 1)
    {S_bound : ℕ}
    (ih : ∀ m < S_bound,
      ∀ {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
        (L_cur : V →ₗ[F2] F2) (c_cur : F2)
        (act : List (SharedMultFormula V × SharedMultFormula V × ℕ))
        (B_cur : SharedMultFormula V) (c_paid bad_spent : ℕ),
        sumActiveSize act ≤ m →
        sumActiveSize act ≤ sA →
        B_cur.andSize = sB →
        badCount M₀ θ (d₀ + 1) B_cur ≤ badB →
        (∃ p₀ : V, evalActive L_cur c_cur act p₀ = 0) →
        (∀ t ∈ act, t.2.2 ≤ K ∧
          ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ)) →
        bad_spent + sumActiveBad M₀ θ (d₀ + 1) act ≤ badA →
        (c_paid : ℝ) ≤ ((rSeq M₀ θ (d₀ - K) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) *
          ((sA - sumActiveSize act : ℕ) : ℝ) + (bad_spent : ℝ) →
        ∃ (b : F2) (c_rem : ℕ),
          HasConstRestriction (fun x : V => evalActive L_cur c_cur act x * B_cur.eval x) b c_rem ∧
          ((c_paid + c_rem : ℕ) : ℝ) ≤
            ((exactStepMu (rSeq M₀ θ (d₀ - K) + 2 / (θ * (M₀ : ℚ))) (rSeq M₀ θ (d₀ + 1)) θ
                ((1 - θ) ^ K) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) * (sG : ℝ) +
            (badA : ℝ) + (badB : ℝ))
    {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (L_cur : V →ₗ[F2] F2) (c_cur : F2)
    (U_f V_f : SharedMultFormula V) (dep : ℕ)
    (rest : List (SharedMultFormula V × SharedMultFormula V × ℕ))
    (B_cur : SharedMultFormula V) (c_paid bad_spent : ℕ)
    (hS_bd : sumActiveSize ((U_f, V_f, dep) :: rest) ≤ S_bound)
    (hS_le : sumActiveSize ((U_f, V_f, dep) :: rest) ≤ sA)
    (hB_sz : B_cur.andSize = sB)
    (hB_bad : badCount M₀ θ (d₀ + 1) B_cur ≤ badB)
    (hI1 : ∃ p₀ : V, evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) p₀ = 0)
    (hI2 : ∀ t ∈ ((U_f, V_f, dep) :: rest), t.2.2 ≤ K ∧
      ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ))
    (hI3 : bad_spent + sumActiveBad M₀ θ (d₀ + 1) ((U_f, V_f, dep) :: rest) ≤ badA)
    (hI4 : (c_paid : ℝ) ≤ ((rSeq M₀ θ (d₀ - K) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) *
      ((sA - sumActiveSize ((U_f, V_f, dep) :: rest) : ℕ) : ℝ) + (bad_spent : ℝ))
    (hRoute1 : HasConstRestriction
      (fun x : V => evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) x * B_cur.eval x)
      0 (sumActiveSize ((U_f, V_f, dep) :: rest) + 1))
    (mkRoute2 : ∀ (a₁ : V) (W₁ : Submodule F2 V) (Δc : ℕ),
      Module.finrank F2 V ≤ Module.finrank F2 W₁ + Δc →
      (∀ w : W₁, evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w.val) = 1) →
      ∃ (b₂ : F2) (k_B : ℕ),
        HasConstRestriction (fun x : V => evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) x * B_cur.eval x)
          b₂ (Δc + k_B) ∧
        (k_B : ℝ) ≤ (rSeq M₀ θ (d₀ + 1) : ℝ) * (sB : ℝ) + (badB : ℝ) + 1)
    (hsQ_big : M₀ ≤ U_f.andSize + V_f.andSize + 1)
    (hQ_unbal : ¬ ((min U_f.andSize V_f.andSize + 1 : ℕ) : ℚ) ≤
      θ * ((U_f.andSize + V_f.andSize + 1 : ℕ) : ℚ))
    (hdep_lt : dep < K) :
    ∃ (b : F2) (c_rem : ℕ),
      HasConstRestriction (fun x : V => evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) x * B_cur.eval x) b c_rem ∧
      ((c_paid + c_rem : ℕ) : ℝ) ≤
        ((exactStepMu (rSeq M₀ θ (d₀ - K) + 2 / (θ * (M₀ : ℚ))) (rSeq M₀ θ (d₀ + 1)) θ
            ((1 - θ) ^ K) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) * (sG : ℝ) +
        (badA : ℝ) + (badB : ℝ) := by
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  set R : ℚ := rSeq M₀ θ (d₀ - K)
  set R' : ℚ := R + ηM
  set rPrev : ℚ := rSeq M₀ θ (d₀ + 1)
  set jumpK : ℚ := (1 - θ) ^ K
  set μK : ℚ := exactStepMu R' rPrev θ jumpK
  set Q : SharedMultFormula V := .mul U_f V_f
  set sQ : ℕ := U_f.andSize + V_f.andSize + 1
  set S_prev : ℕ := sumActiveSize ((U_f, V_f, dep) :: rest)
  set S_rest : ℕ := sumActiveSize rest
  have hθ_posR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ_pos
  have hθ_ltR : (θ : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hθ_lt; simpa using h
  have hM₀_pos : 0 < M₀ := by
    by_contra h0; have hM0 : M₀ = 0 := by omega
    subst hM0; simp at hM₀; linarith
  have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have hηM_pos : 0 < ηM := div_pos (by norm_num) (mul_pos hθ_pos (by exact_mod_cast hM₀_pos))
  have hηM_posR : (0 : ℝ) < (ηM : ℝ) := by exact_mod_cast hηM_pos
  have hθ_le_R : θ ≤ R := theta_le_rSeq (by linarith) (d₀ - K)
  have hθ_le_R' : θ ≤ R' := le_trans hθ_le_R (by dsimp only [R']; linarith)
  have hR'_posR : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast (lt_of_lt_of_le hθ_pos hθ_le_R')
  have hR'_ltR : (R' : ℝ) < 1 := by exact_mod_cast hR'_lt
  have hR_le_R'R : (R : ℝ) ≤ (R' : ℝ) := by exact_mod_cast (show R ≤ R' by dsimp only [R']; linarith)
  have hrPrev_nnR : (0 : ℝ) ≤ (rPrev : ℝ) := by
    exact_mod_cast (le_of_lt (lt_of_lt_of_le hθ_pos (theta_le_rSeq (by linarith) (d₀ + 1))))
  have hsA_nn : (0 : ℝ) ≤ (sA : ℝ) := Nat.cast_nonneg sA
  have hsA_half : 2 * (sA : ℝ) ≤ (sG : ℝ) := by exact_mod_cast (show 2 * sA ≤ sG by omega)
  have hsB_le : (sB : ℝ) ≤ (sG : ℝ) - (sA : ℝ) := by
    have : sA + sB ≤ sG := by omega
    have : (sA : ℝ) + (sB : ℝ) ≤ (sG : ℝ) := by exact_mod_cast this
    linarith
  have h2_le_ηM_sG : (2 : ℝ) ≤ (ηM : ℝ) * (sG : ℝ) := by
    have hη_eq : (ηM : ℝ) = 2 / ((θ : ℝ) * (M₀ : ℝ)) := by dsimp only [ηM]; push_cast; rfl
    have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
    rw [hη_eq, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hθ_posR hM₀_posR)]
    nlinarith only [hθ_ltR, hsG_ge, hM₀_posR]
  have hS_prev_eq : S_prev = sQ + S_rest := rfl
  have hS_rest_lt : S_rest < S_bound := by omega
  have hS_rest_le_sA : S_rest ≤ sA := by omega
  have hhead_I2 := hI2 (U_f, V_f, dep) (List.mem_cons_self ..)
  have hsQ_le_pow : (sQ : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ dep * (sA : ℝ) := hhead_I2.2
  have hrest_I2 : ∀ t ∈ rest, t.2.2 ≤ K ∧
      ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ) :=
    fun t ht => hI2 t (List.mem_cons_of_mem _ ht)
  have hI4_prev : (c_paid : ℝ) ≤ (R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (bad_spent : ℝ) := by
    rw [Nat.cast_sub hS_le] at hI4; exact hI4
  have hQ_bal : θ * (sQ : ℚ) < ((min U_f.andSize V_f.andSize + 1 : ℕ) : ℚ) := lt_of_not_ge hQ_unbal
  have hbadQ_split : badCount M₀ θ (d₀ + 1 - dep) Q =
      badCount M₀ θ (d₀ - dep) U_f + badCount M₀ θ (d₀ - dep) V_f := by
    have hd_eq : d₀ + 1 - dep = (d₀ - dep) + 1 := by omega
    rw [hd_eq]
    have hnot : ¬ U_f.andSize + V_f.andSize + 1 < M₀ := by omega
    have hnb : ¬ ((min U_f.andSize V_f.andSize + 1 : ℕ) : ℚ) ≤
        θ * ((U_f.andSize + V_f.andSize + 1 : ℕ) : ℚ) := hQ_unbal
    simp only [Q, badCount, hnot, hnb, ↓reduceIte]
  have hU_lt_factor : (U_f.andSize : ℝ) ≤ ((1 - θ : ℚ) : ℝ) * (sQ : ℝ) := by
    have h1 : θ * (sQ : ℚ) < ((V_f.andSize + 1 : ℕ) : ℚ) :=
      lt_of_lt_of_le hQ_bal (by exact_mod_cast Nat.add_le_add_right (min_le_right _ _) 1)
    have h2 : (U_f.andSize : ℚ) + ((V_f.andSize + 1 : ℕ) : ℚ) = (sQ : ℚ) := by
      push_cast; simp only [sQ]; push_cast; ring
    have h3 : (U_f.andSize : ℚ) ≤ (1 - θ) * (sQ : ℚ) := by linarith
    exact_mod_cast h3
  have hV_lt_factor : (V_f.andSize : ℝ) ≤ ((1 - θ : ℚ) : ℝ) * (sQ : ℝ) := by
    have h1 : θ * (sQ : ℚ) < ((U_f.andSize + 1 : ℕ) : ℚ) :=
      lt_of_lt_of_le hQ_bal (by exact_mod_cast Nat.add_le_add_right (min_le_left _ _) 1)
    have h2 : ((U_f.andSize + 1 : ℕ) : ℚ) + (V_f.andSize : ℚ) = (sQ : ℚ) := by
      push_cast; simp only [sQ]; push_cast; ring
    have h3 : (V_f.andSize : ℚ) ≤ (1 - θ) * (sQ : ℚ) := by linarith
    exact_mod_cast h3
  let sm : SharedMultFormula V := if U_f.andSize ≤ V_f.andSize then U_f else V_f
  let lg : SharedMultFormula V := if U_f.andSize ≤ V_f.andSize then V_f else U_f
  have hQ_eval_sm_lg : ∀ x : V, U_f.eval x * V_f.eval x = sm.eval x * lg.eval x := by
    intro x; dsimp only [sm, lg]; split_ifs
    · rfl
    · exact mul_comm _ _
  have hsm_le_lg : sm.andSize ≤ lg.andSize := by dsimp only [sm, lg]; split_ifs <;> omega
  have hsm_lg_sum : sm.andSize + lg.andSize + 1 = sQ := by
    dsimp only [sm, lg, sQ]; split_ifs <;> omega
  have hsm_half_sQ : 2 * (sm.andSize : ℝ) ≤ (sQ : ℝ) := by
    exact_mod_cast (show 2 * sm.andSize ≤ sQ by omega)
  have hsm_gt_θsQ : (θ : ℝ) * (sQ : ℝ) < ((sm.andSize + 1 : ℕ) : ℝ) := by
    have h1 : sm.andSize = min U_f.andSize V_f.andSize := by
      dsimp only [sm]; split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (le_of_not_ge h)).symm
    rw [h1]; exact_mod_cast hQ_bal
  have hbadQ_sm_lg : badCount M₀ θ (d₀ + 1 - dep) Q =
      badCount M₀ θ (d₀ - dep) sm + badCount M₀ θ (d₀ - dep) lg := by
    rw [hbadQ_split]; dsimp only [sm, lg]; split_ifs <;> omega
  -- Helper when one child `Ch` replaces `Q` on the same space `V`:
  have unfold_child_same_space :
      ∀ (Ch : SharedMultFormula V),
        (∀ x : V, U_f.eval x * V_f.eval x = Ch.eval x) →
        Ch.andSize < sQ →
        (Ch.andSize : ℝ) ≤ ((1 - θ : ℚ) : ℝ) * (sQ : ℝ) →
        badCount M₀ θ (d₀ - dep) Ch ≤ badCount M₀ θ (d₀ + 1 - dep) Q →
        ∃ (b : F2) (c_rem : ℕ),
          HasConstRestriction (fun x : V => evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) x * B_cur.eval x) b c_rem ∧
          ((c_paid + c_rem : ℕ) : ℝ) ≤ ((μK + ηM : ℚ) : ℝ) * (sG : ℝ) + (badA : ℝ) + (badB : ℝ) := by
    intro Ch hCh_eq hCh_lt hCh_factor hCh_bad
    let fl := SharedMultFormula.flattenXor Ch
    let act' := (fl.2.2.map fun p => (p.1, p.2, dep + 1)) ++ rest
    have hS'_eq : sumActiveSize act' = Ch.andSize + S_rest := by
      dsimp only [act']; rw [sumActiveSize_append, sumActiveSize_map_dep,
        SharedMultFormula.flattenXor_andSize]
    have hS'_lt : sumActiveSize act' < S_bound := by omega
    have hS'_le_sA : sumActiveSize act' ≤ sA := by omega
    have hev_eq : ∀ x : V, evalActive (L_cur + fl.1) (c_cur + fl.2.1) act' x =
        evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) x := by
      intro x; dsimp only [act']
      rw [evalActive_map_dep_append, SharedMultFormula.flattenXor_eval]
      simp only [evalActive, List.map_cons, List.sum_cons, hCh_eq x]; ring
    have hI2' : ∀ t ∈ act', t.2.2 ≤ K ∧
        ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ) := by
      intro t ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · rcases List.mem_map.mp ht1 with ⟨p, hp, rfl⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        have hp_le : p.1.andSize + p.2.andSize + 1 ≤ Ch.andSize := by
          rcases List.append_of_mem hp with ⟨pref, suff, hsp⟩
          have hfl := SharedMultFormula.flattenXor_andSize Ch
          rw [hsp, SharedMultFormula.sumPairSize_append] at hfl
          change SharedMultFormula.sumPairSize pref +
            (p.1.andSize + p.2.andSize + 1 + SharedMultFormula.sumPairSize suff) = Ch.andSize at hfl
          omega
        have hleR : ((p.1.andSize + p.2.andSize + 1 : ℕ) : ℝ) ≤ (Ch.andSize : ℝ) := by
          exact_mod_cast hp_le
        have h1m_nn : (0 : ℝ) ≤ ((1 - θ : ℚ) : ℝ) := by push_cast; linarith only [hθ_ltR]
        rw [pow_succ']
        nlinarith only [hleR, hCh_factor, hsQ_le_pow, h1m_nn]
      · exact hrest_I2 t ht2
    have hI3' : bad_spent + sumActiveBad M₀ θ (d₀ + 1) act' ≤ badA := by
      dsimp only [act']
      rw [sumActiveBad_append, sumActiveBad_map_dep,
        show d₀ + 1 - (dep + 1) = d₀ - dep by omega, badCount_flattenXor]
      rw [sumActiveBad_cons] at hI3
      change bad_spent + (badCount M₀ θ (d₀ + 1 - dep) Q + sumActiveBad M₀ θ (d₀ + 1) rest) ≤ badA at hI3
      omega
    have hI4' : (c_paid : ℝ) ≤ (R' : ℝ) * ((sA - sumActiveSize act' : ℕ) : ℝ) + (bad_spent : ℝ) := by
      have hle : (sA - S_prev : ℕ) ≤ sA - sumActiveSize act' := by omega
      have hleR : ((sA - S_prev : ℕ) : ℝ) ≤ ((sA - sumActiveSize act' : ℕ) : ℝ) := by
        exact_mod_cast hle
      nlinarith only [hI4, hleR, hR'_posR]
    obtain ⟨b, c_rem, hres, hbd⟩ := ih (sumActiveSize act') hS'_lt
      (L_cur + fl.1) (c_cur + fl.2.1) act' B_cur c_paid bad_spent
      le_rfl hS'_le_sA hB_sz hB_bad
      (by rcases hI1 with ⟨p₀, hp₀⟩; exact ⟨p₀, (hev_eq p₀).trans hp₀⟩)
      hI2' hI3' hI4'
    exact ⟨b, c_rem, hasConstRestriction_congr (fun x => by rw [hev_eq x]) hres, hbd⟩
  by_cases hU_one : ∀ x : V, U_f.eval x = 1
  · exact unfold_child_same_space V_f (fun x => by rw [hU_one x, one_mul])
      (by omega) hV_lt_factor (by rw [hbadQ_split]; omega)
  by_cases hV_one : ∀ x : V, V_f.eval x = 1
  · exact unfold_child_same_space U_f (fun x => by rw [hV_one x, mul_one])
      (by omega) hU_lt_factor (by rw [hbadQ_split]; omega)
  -- Both `U_f, V_f` non-constant -> run `IH(d₀ - dep)` on `sm`!
  obtain ⟨b_sm, Δc, ⟨a₁, W₁, hdim₁, hsm_const⟩, hΔc_bd⟩ := hIH (d₀ - dep) (by omega) sm
  have hr_le_R : (rSeq M₀ θ (d₀ - dep) : ℝ) ≤ (R : ℝ) := by
    have : rSeq M₀ θ (d₀ - dep) ≤ rSeq M₀ θ (d₀ - K) := rSeq_antitone M₀ θ (by omega)
    exact_mod_cast this
  have hΔc_R : (Δc : ℝ) ≤ (R : ℝ) * (sm.andSize : ℝ) + (badCount M₀ θ (d₀ - dep) sm : ℝ) + 1 := by
    have hsm_nn : (0 : ℝ) ≤ (sm.andSize : ℝ) := Nat.cast_nonneg _
    nlinarith only [hΔc_bd, hr_le_R, hsm_nn]
  set bad_spent' : ℕ := bad_spent + badCount M₀ θ (d₀ - dep) sm
  have hbad'_le : bad_spent' + badCount M₀ θ (d₀ - dep) lg + sumActiveBad M₀ θ (d₀ + 1) rest ≤ badA := by
    rw [sumActiveBad_cons] at hI3
    change bad_spent + (badCount M₀ θ (d₀ + 1 - dep) Q + sumActiveBad M₀ θ (d₀ + 1) rest) ≤ badA at hI3
    rw [hbadQ_sm_lg] at hI3; dsimp only [bad_spent']; omega
  by_cases hA_one : ∀ w : W₁, evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w.val) = 1
  · -- **Case A (Stop-When-`A`-Becomes-`1`):**
    obtain ⟨b₂, k_B, hRoute2, hkB_bd⟩ := mkRoute2 a₁ W₁ Δc hdim₁ hA_one
    have hA_cor := bilinear_corner_A (jumpK := jumpK) (θ := θ) (S_prev := (S_prev : ℝ))
      hR'_posR hR'_ltR hrPrev_nnR hsA_nn hsA_half hsB_le
    have hsm_half_S : (sm.andSize : ℝ) ≤ (S_prev : ℝ) / 2 := by
      have hqs : (sQ : ℝ) ≤ (S_prev : ℝ) := by exact_mod_cast (show sQ ≤ S_prev by omega)
      linarith only [hsm_half_sQ, hqs]
    have hbad_le : (bad_spent : ℝ) ≤ (badA : ℝ) := by
      have : bad_spent ≤ badA := by omega
      exact_mod_cast this
    have hbad'_leR : (bad_spent' : ℝ) ≤ (badA : ℝ) := by
      have : bad_spent' ≤ badA := by omega
      exact_mod_cast this
    have hbadB_nn : (0 : ℝ) ≤ (badB : ℝ) := Nat.cast_nonneg badB
    have hRsm : (R : ℝ) * (sm.andSize : ℝ) ≤ ((R' : ℝ) / 2) * (S_prev : ℝ) := by
      have hsm_nn : (0 : ℝ) ≤ (sm.andSize : ℝ) := Nat.cast_nonneg _
      nlinarith only [hR_le_R'R, hR'_posR, hsm_half_S, hsm_nn]
    obtain ⟨b, c_rem, hres, hbd⟩ := force_const_min_convex hRoute1 hRoute2
      (B₁ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (S_prev : ℝ)) + (badA : ℝ) + (badB : ℝ) + 2 - (c_paid : ℝ))
      (B₂ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + ((R' : ℝ) / 2) * (S_prev : ℝ) + (rPrev : ℝ) * (sB : ℝ)) +
        (badA : ℝ) + (badB : ℝ) + 2 - (c_paid : ℝ))
      (by push_cast; linarith only [hI4_prev, hbad_le, hbadB_nn])
      (by
        have hb' : (bad_spent : ℝ) + (badCount M₀ θ (d₀ - dep) sm : ℝ) = (bad_spent' : ℝ) := by
          dsimp only [bad_spent']; push_cast; rfl
        push_cast; linarith only [hI4_prev, hΔc_R, hRsm, hkB_bd, hb', hbad'_leR])
      hA_cor.1 hA_cor.2.1
    refine ⟨b, c_rem, hres, ?_⟩
    have hpush : ((μK + ηM : ℚ) : ℝ) = (μK : ℝ) + (ηM : ℝ) := by push_cast; rfl
    rw [hpush]; push_cast
    nlinarith only [hbd, hA_cor.2.2, h2_le_ηM_sG]
  · -- `A_cur` still attains `0` on `a₁ + W₁`!
    push Not at hA_one
    rcases hA_one with ⟨w₀, hw₀⟩
    have hw₀_0 : evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w₀.val) = 0 :=
      (f2_eq_zero_or_one _).resolve_right hw₀
    have hzero_leak : (R : ℝ) * (sm.andSize : ℝ) + 1 ≤ (R' : ℝ) * ((sm.andSize + 1 : ℕ) : ℝ) := by
      have h1 : (θ : ℝ) * (M₀ : ℝ) < ((sm.andSize + 1 : ℕ) : ℝ) := by
        have hsQ_ge : (M₀ : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hsQ_big
        nlinarith only [hsm_gt_θsQ, hθ_posR, hsQ_ge]
      have h2 : (2 : ℝ) < (ηM : ℝ) * ((sm.andSize + 1 : ℕ) : ℝ) := by
        have hη_eq : (ηM : ℝ) = 2 / ((θ : ℝ) * (M₀ : ℝ)) := by dsimp only [ηM]; push_cast; rfl
        rw [hη_eq, div_mul_eq_mul_div, lt_div_iff₀ (mul_pos hθ_posR hM₀_posR)]
        nlinarith only [h1]
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := le_trans (le_of_lt hθ_posR) (by exact_mod_cast hθ_le_R)
      have hR'_eq : (R' : ℝ) = (R : ℝ) + (ηM : ℝ) := by dsimp only [R']; push_cast; rfl
      have hsm1 : ((sm.andSize + 1 : ℕ) : ℝ) = (sm.andSize : ℝ) + 1 := by push_cast; rfl
      rw [hR'_eq]
      nlinarith only [h2, hR_nn, hsm1]
    rcases f2_eq_zero_or_one b_sm with rfl | rfl
    · -- `b_sm = 0`: `Q ≡ 0` on `a₁ + W₁`, drop `Q`!
      have hQ0 : ∀ w : W₁, U_f.eval (a₁ + w.val) * V_f.eval (a₁ + w.val) = 0 := fun w => by
        rw [hQ_eval_sm_lg, hsm_const w, zero_mul]
      have hI1' : evalActive (L_cur.comp W₁.subtype) (L_cur a₁ + c_cur)
          (restrictSubActive a₁ W₁ rest) w₀ = 0 := by
        have h1 := evalActive_restrictSub a₁ W₁ L_cur c_cur ((U_f, V_f, dep) :: rest) w₀
        rw [← h1] at hw₀_0
        simp only [restrictSubActive, List.map_cons, evalActive, List.sum_cons,
          SharedMultFormula.restrictSub_eval] at hw₀_0 ⊢
        rw [hQ0 w₀, zero_add] at hw₀_0; exact hw₀_0
      have hI2' : ∀ t ∈ restrictSubActive a₁ W₁ rest, t.2.2 ≤ K ∧
          ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ) := by
        intro t ht; rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
        simpa only [SharedMultFormula.restrictSub_andSize] using hrest_I2 t₀ ht₀
      have hI4' : ((c_paid + Δc : ℕ) : ℝ) ≤
          (R' : ℝ) * ((sA - sumActiveSize (restrictSubActive a₁ W₁ rest) : ℕ) : ℝ) + (bad_spent' : ℝ) := by
        rw [sumActiveSize_restrictSub, Nat.cast_sub hS_rest_le_sA]
        have hle : ((sm.andSize + 1 : ℕ) : ℝ) ≤ (sQ : ℝ) := by
          exact_mod_cast (show sm.andSize + 1 ≤ sQ by omega)
        have hb' : (bad_spent : ℝ) + (badCount M₀ θ (d₀ - dep) sm : ℝ) = (bad_spent' : ℝ) := by
          dsimp only [bad_spent']; push_cast; rfl
        have hSp : (S_prev : ℝ) = (sQ : ℝ) + (sumActiveSize rest : ℝ) := by exact_mod_cast hS_prev_eq
        rw [Nat.cast_add]
        nlinarith only [hI4_prev, hΔc_R, hzero_leak, hR'_posR, hle, hb', hSp]
      obtain ⟨b, c_rem, hres, hbd⟩ := ih S_rest hS_rest_lt
        (L_cur.comp W₁.subtype) (L_cur a₁ + c_cur) (restrictSubActive a₁ W₁ rest)
        (B_cur.restrictSub a₁ W₁) (c_paid + Δc) bad_spent'
        (by rw [sumActiveSize_restrictSub])
        (by rw [sumActiveSize_restrictSub]; exact hS_rest_le_sA)
        (by rw [B_cur.restrictSub_andSize]; exact hB_sz)
        (by rw [badCount_restrictSub]; exact hB_bad)
        ⟨w₀, hI1'⟩ hI2'
        (by rw [sumActiveBad_restrictSub]; omega)
        hI4'
      refine ⟨b, Δc + c_rem, ?_, ?_⟩
      · refine hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_
        refine hasConstRestriction_congr (fun w : W₁ => ?_) hres
        rw [B_cur.restrictSub_eval]; congr 1
        have h1 := evalActive_restrictSub a₁ W₁ L_cur c_cur ((U_f, V_f, dep) :: rest) w
        rw [← h1]
        simp only [restrictSubActive, List.map_cons, evalActive, List.sum_cons,
          SharedMultFormula.restrictSub_eval]
        rw [hQ0 w, zero_add]
      · simpa [Nat.add_assoc] using hbd
    · -- `b_sm = 1`: `Q = lg` on `a₁ + W₁`, unfold `lg.restrictSub a₁ W₁` at `dep + 1`!
      let lg₁ := lg.restrictSub a₁ W₁
      let fl := SharedMultFormula.flattenXor lg₁
      let act' := (fl.2.2.map fun p => (p.1, p.2, dep + 1)) ++ restrictSubActive a₁ W₁ rest
      have hlg₁_sz : lg₁.andSize = lg.andSize := lg.restrictSub_andSize a₁ W₁
      have hS'_eq : sumActiveSize act' = lg.andSize + S_rest := by
        dsimp only [act']
        rw [sumActiveSize_append, sumActiveSize_map_dep, SharedMultFormula.flattenXor_andSize,
          hlg₁_sz, sumActiveSize_restrictSub]
      have hS'_lt : sumActiveSize act' < S_bound := by omega
      have hS'_le_sA : sumActiveSize act' ≤ sA := by omega
      have hev_eq : ∀ w : W₁,
          evalActive (L_cur.comp W₁.subtype + fl.1) ((L_cur a₁ + c_cur) + fl.2.1) act' w =
            evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w.val) :=
        fun w => evalActive_restrictSub_unfold a₁ W₁ L_cur c_cur U_f V_f sm lg dep rest
          hQ_eval_sm_lg hsm_const w
      have hlg_le_factor : (lg.andSize : ℝ) ≤ ((1 - θ : ℚ) : ℝ) * (sQ : ℝ) := by
        dsimp only [lg]; split_ifs
        · exact hV_lt_factor
        · exact hU_lt_factor
      have hI2' : ∀ t ∈ act', t.2.2 ≤ K ∧
          ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ) := by
        intro t ht
        rcases List.mem_append.mp ht with ht1 | ht2
        · rcases List.mem_map.mp ht1 with ⟨p, hp, rfl⟩
          dsimp only
          refine ⟨by omega, ?_⟩
          have hp_le : p.1.andSize + p.2.andSize + 1 ≤ lg.andSize := by
            rcases List.append_of_mem hp with ⟨pref, suff, hsp⟩
            have hfl := SharedMultFormula.flattenXor_andSize lg₁
            rw [hlg₁_sz, hsp, SharedMultFormula.sumPairSize_append] at hfl
            change SharedMultFormula.sumPairSize pref +
              (p.1.andSize + p.2.andSize + 1 + SharedMultFormula.sumPairSize suff) = lg.andSize at hfl
            omega
          have hleR : ((p.1.andSize + p.2.andSize + 1 : ℕ) : ℝ) ≤ (lg.andSize : ℝ) := by
            exact_mod_cast hp_le
          have h1m_nn : (0 : ℝ) ≤ ((1 - θ : ℚ) : ℝ) := by push_cast; linarith only [hθ_ltR]
          rw [pow_succ']
          nlinarith only [hleR, hlg_le_factor, hsQ_le_pow, h1m_nn]
        · rcases List.mem_map.mp ht2 with ⟨t₀, ht₀, rfl⟩
          simpa only [SharedMultFormula.restrictSub_andSize] using hrest_I2 t₀ ht₀
      have hI3' : bad_spent' + sumActiveBad M₀ θ (d₀ + 1) act' ≤ badA := by
        dsimp only [act']
        rw [sumActiveBad_append, sumActiveBad_map_dep,
          show d₀ + 1 - (dep + 1) = d₀ - dep by omega, badCount_flattenXor,
          badCount_restrictSub, sumActiveBad_restrictSub]
        omega
      have hI4' : ((c_paid + Δc : ℕ) : ℝ) ≤
          (R' : ℝ) * ((sA - sumActiveSize act' : ℕ) : ℝ) + (bad_spent' : ℝ) := by
        rw [Nat.cast_sub hS'_le_sA]
        have hdrop : (S_prev : ℝ) - (sumActiveSize act' : ℝ) = ((sm.andSize + 1 : ℕ) : ℝ) := by
          have : S_prev = (sm.andSize + 1) + sumActiveSize act' := by omega
          have hR : (S_prev : ℝ) = ((sm.andSize + 1 : ℕ) : ℝ) + (sumActiveSize act' : ℝ) := by
            exact_mod_cast this
          linarith only [hR]
        have hb' : (bad_spent : ℝ) + (badCount M₀ θ (d₀ - dep) sm : ℝ) = (bad_spent' : ℝ) := by
          dsimp only [bad_spent']; push_cast; rfl
        have hdiff : (sA : ℝ) - (sumActiveSize act' : ℝ) =
            ((sA : ℝ) - (S_prev : ℝ)) + ((sm.andSize + 1 : ℕ) : ℝ) := by linarith only [hdrop]
        rw [Nat.cast_add, hdiff, mul_add]
        linarith only [hI4_prev, hΔc_R, hzero_leak, hb']
      obtain ⟨b, c_rem, hres, hbd⟩ := ih (sumActiveSize act') hS'_lt
        (L_cur.comp W₁.subtype + fl.1) ((L_cur a₁ + c_cur) + fl.2.1) act'
        (B_cur.restrictSub a₁ W₁) (c_paid + Δc) bad_spent'
        le_rfl hS'_le_sA
        (by rw [B_cur.restrictSub_andSize]; exact hB_sz)
        (by rw [badCount_restrictSub]; exact hB_bad)
        ⟨w₀, (hev_eq w₀).trans hw₀_0⟩ hI2' hI3' hI4'
      refine ⟨b, Δc + c_rem, ?_, ?_⟩
      · refine hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_
        refine hasConstRestriction_congr (fun w : W₁ => ?_) hres
        rw [hev_eq w, B_cur.restrictSub_eval]
      · simpa [Nat.add_assoc] using hbd

/-- **Stop-When-`A`-Becomes-`1` Loop (Core Engine of Theorem A):**
Preserves loop invariants `(I1)–(I4)` on `active` and stops immediately upon any step that forces
`A|_{a₁ + W₁} ≡ 1`, returning `min(Route 1, Route 2)` bounded by the exact 5 bilinear corners. -/
private lemma stop_when_A_becomes_one_loop
    {M₀ d₀ K sA sB sG badA badB : ℕ} {θ : ℚ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2) (hM₀ : 4 ≤ θ * (M₀ : ℚ))
    (hK_pos : 1 ≤ K) (hK_le : K ≤ d₀)
    (hR'_lt : rSeq M₀ θ (d₀ - K) + 2 / (θ * (M₀ : ℚ)) < 1)
    (hsG : sA + sB + 1 = sG) (hsAB : sA ≤ sB) (hsG_big : M₀ ≤ sG)
    (hIH : ∀ d_sub < d₀ + 2,
      ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
        (H : SharedMultFormula W),
        ∃ (b : F2) (c : ℕ), HasConstRestriction H.eval b c ∧
          (c : ℝ) ≤ (rSeq M₀ θ d_sub : ℝ) * (H.andSize : ℝ) + (badCount M₀ θ d_sub H : ℝ) + 1) :
    ∀ (S_bound : ℕ)
      {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (L_cur : V →ₗ[F2] F2) (c_cur : F2)
      (act : List (SharedMultFormula V × SharedMultFormula V × ℕ))
      (B_cur : SharedMultFormula V) (c_paid bad_spent : ℕ),
      sumActiveSize act ≤ S_bound →
      sumActiveSize act ≤ sA →
      B_cur.andSize = sB →
      badCount M₀ θ (d₀ + 1) B_cur ≤ badB →
      (∃ p₀ : V, evalActive L_cur c_cur act p₀ = 0) →
      (∀ t ∈ act, t.2.2 ≤ K ∧
        ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ)) →
      bad_spent + sumActiveBad M₀ θ (d₀ + 1) act ≤ badA →
      (c_paid : ℝ) ≤ ((rSeq M₀ θ (d₀ - K) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) *
        ((sA - sumActiveSize act : ℕ) : ℝ) + (bad_spent : ℝ) →
      ∃ (b : F2) (c_rem : ℕ),
        HasConstRestriction (fun x : V => evalActive L_cur c_cur act x * B_cur.eval x) b c_rem ∧
        ((c_paid + c_rem : ℕ) : ℝ) ≤
          ((exactStepMu (rSeq M₀ θ (d₀ - K) + 2 / (θ * (M₀ : ℚ))) (rSeq M₀ θ (d₀ + 1)) θ
              ((1 - θ) ^ K) + 2 / (θ * (M₀ : ℚ)) : ℚ) : ℝ) * (sG : ℝ) +
          (badA : ℝ) + (badB : ℝ) := by
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  set R : ℚ := rSeq M₀ θ (d₀ - K)
  set R' : ℚ := R + ηM
  set rPrev : ℚ := rSeq M₀ θ (d₀ + 1)
  set jumpK : ℚ := (1 - θ) ^ K
  set μK : ℚ := exactStepMu R' rPrev θ jumpK
  have hθ_posR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ_pos
  have hθ_ltR : (θ : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hθ_lt; simpa using h
  have hM₀_pos : 0 < M₀ := by
    by_contra h0
    have hM0 : M₀ = 0 := by omega
    subst hM0; simp at hM₀; linarith
  have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have hθM₀_pos : (0 : ℚ) < θ * (M₀ : ℚ) := mul_pos hθ_pos (by exact_mod_cast hM₀_pos)
  have hηM_pos : (0 : ℚ) < ηM := div_pos (by norm_num) hθM₀_pos
  have hηM_posR : (0 : ℝ) < (ηM : ℝ) := by exact_mod_cast hηM_pos
  have hθ_le_R : θ ≤ R := theta_le_rSeq (by linarith) (d₀ - K)
  have hθ_le_R' : θ ≤ R' := le_trans hθ_le_R (by dsimp only [R']; linarith)
  have hθ_le_R'R : (θ : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hθ_le_R'
  have hR'_posR : (0 : ℝ) < (R' : ℝ) := lt_of_lt_of_le hθ_posR hθ_le_R'R
  have hR'_ltR : (R' : ℝ) < 1 := by exact_mod_cast hR'_lt
  have hR_le_R'R : (R : ℝ) ≤ (R' : ℝ) := by
    have : R ≤ R' := by dsimp only [R']; linarith
    exact_mod_cast this
  have hrPrev_nnR : (0 : ℝ) ≤ (rPrev : ℝ) := by
    have : (0 : ℚ) ≤ rPrev := le_trans (le_of_lt hθ_pos) (theta_le_rSeq (by linarith) (d₀ + 1))
    exact_mod_cast this
  have h2_le_ηM_sG : (2 : ℝ) ≤ (ηM : ℝ) * (sG : ℝ) := by
    have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
    have hη_eq : (ηM : ℝ) = 2 / ((θ : ℝ) * (M₀ : ℝ)) := by dsimp only [ηM]; push_cast; rfl
    have h1 : (2 : ℝ) / (M₀ : ℝ) ≤ (ηM : ℝ) := by
      rw [hη_eq, div_le_div_iff₀ hM₀_posR (mul_pos hθ_posR hM₀_posR)]
      nlinarith
    have h2 : (2 : ℝ) = (2 / (M₀ : ℝ)) * (M₀ : ℝ) := by field_simp
    nlinarith
  have hsA_nn : (0 : ℝ) ≤ (sA : ℝ) := Nat.cast_nonneg sA
  have hsA_half : 2 * (sA : ℝ) ≤ (sG : ℝ) := by exact_mod_cast (show 2 * sA ≤ sG by omega)
  have hsB_le : (sB : ℝ) ≤ (sG : ℝ) - (sA : ℝ) := by
    have : (sA : ℝ) + (sB : ℝ) + 1 = (sG : ℝ) := by exact_mod_cast hsG
    linarith
  intro S_bound
  induction S_bound using Nat.strongRecOn with
  | ind S_bound ih =>
    intro V _ _ _ L_cur c_cur act B_cur c_paid bad_spent hS_bd hS_le hB_sz hB_bad hI1 hI2 hI3 hI4
    cases act with
    | nil =>
      -- **Case C (Normal exit: `active = []`):**
      rcases hI1 with ⟨p₀, hp₀⟩
      let W : Submodule F2 V := LinearMap.ker L_cur
      have hdimW : Module.finrank F2 V ≤ Module.finrank F2 W + 1 :=
        AndXorCircuit.finrank_ker_add_one_ge L_cur
      refine ⟨0, 1, ⟨p₀, W, hdimW, fun w => ?_⟩, ?_⟩
      · have hev : evalActive L_cur c_cur [] (p₀ + w.val) = 0 := by
          simp only [evalActive, List.map_nil, List.sum_nil, add_zero] at hp₀ ⊢
          rw [map_add, w.2, add_zero]; exact hp₀
        dsimp only; rw [hev, zero_mul]
      · have hS0 : sumActiveSize ([] : List (SharedMultFormula V × SharedMultFormula V × ℕ)) = 0 := rfl
        rw [hS0, Nat.sub_zero] at hI4
        have hbad : (bad_spent : ℝ) ≤ (badA : ℝ) := by
          have : bad_spent ≤ badA := by omega
          exact_mod_cast this
        have hC := bilinear_corner_C (rPrev := rPrev) (θ := θ) (jumpK := jumpK)
          (le_of_lt hR'_posR) hsA_nn hsA_half
        have hbadB_nn : (0 : ℝ) ≤ (badB : ℝ) := Nat.cast_nonneg badB
        push_cast
        linarith
    | cons head rest =>
      rcases head with ⟨U_f, V_f, dep⟩
      set Q : SharedMultFormula V := .mul U_f V_f
      set sQ : ℕ := U_f.andSize + V_f.andSize + 1
      set S_prev : ℕ := sumActiveSize ((U_f, V_f, dep) :: rest)
      set S_rest : ℕ := sumActiveSize rest
      have hS_prev_eq : S_prev = sQ + S_rest := rfl
      have hS_rest_lt : S_rest < S_bound := by omega
      have hS_rest_le_sA : S_rest ≤ sA := by omega
      have hhead_I2 := hI2 (U_f, V_f, dep) (List.mem_cons_self ..)
      have hdep_le_K : dep ≤ K := hhead_I2.1
      have hsQ_le_pow : (sQ : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ dep * (sA : ℝ) := hhead_I2.2
      have hrest_I2 : ∀ t ∈ rest, t.2.2 ≤ K ∧
          ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ) :=
        fun t ht => hI2 t (List.mem_cons_of_mem _ ht)
      have hI4_prev : (c_paid : ℝ) ≤ (R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (bad_spent : ℝ) := by
        rw [Nat.cast_sub hS_le] at hI4; exact hI4
      -- Route 1 on current space `V` (available before ANY restricting step):
      have hRoute1 : HasConstRestriction (fun x : V => evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) x * B_cur.eval x)
          0 (S_prev + 1) := by
        rcases hI1 with ⟨p₀, hp₀⟩
        let A_prev := activeToFormula L_cur c_cur ((U_f, V_f, dep) :: rest)
        have hA0 : A_prev.eval p₀ = 0 := by rw [activeToFormula_eval]; exact hp₀
        rcases shared_formula_hasConstRestriction A_prev ⟨p₀, hA0⟩ with ⟨a, W, hdim, hconst⟩
        refine ⟨a, W, by rw [activeToFormula_andSize] at hdim; exact hdim, fun w => ?_⟩
        have h1 : evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a + w.val) = 0 := by
          rw [← activeToFormula_eval]; exact hconst w
        dsimp only; rw [h1, zero_mul]
      -- Helper: given a restricting step `(a₁, W₁, Δc)` on which `A_cur ≡ 1`, produce Route 2:
      have mkRoute2 : ∀ (a₁ : V) (W₁ : Submodule F2 V) (Δc : ℕ),
          Module.finrank F2 V ≤ Module.finrank F2 W₁ + Δc →
          (∀ w : W₁, evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w.val) = 1) →
          ∃ (b₂ : F2) (k_B : ℕ),
            HasConstRestriction (fun x : V => evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) x * B_cur.eval x)
              b₂ (Δc + k_B) ∧
            (k_B : ℝ) ≤ (rPrev : ℝ) * (sB : ℝ) + (badB : ℝ) + 1 := by
        intro a₁ W₁ Δc hdim₁ hA_one
        obtain ⟨b₂, k_B, hB_const, hkB_bd⟩ := hIH (d₀ + 1) (by omega) (B_cur.restrictSub a₁ W₁)
        rw [B_cur.restrictSub_andSize] at hkB_bd
        rw [badCount_restrictSub] at hkB_bd
        have hkB_bd' : (k_B : ℝ) ≤ (rPrev : ℝ) * (sB : ℝ) + (badB : ℝ) + 1 := by
          have hb : (badCount M₀ θ (d₀ + 1) B_cur : ℝ) ≤ (badB : ℝ) := by exact_mod_cast hB_bad
          rw [hB_sz] at hkB_bd
          linarith
        refine ⟨b₂, k_B, ?_, hkB_bd'⟩
        refine hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_
        refine hasConstRestriction_congr (fun w : W₁ => ?_) hB_const
        rw [B_cur.restrictSub_eval, hA_one w, one_mul]
      -- **Branch 0: `Q` is already constant `bQ` on `V` (zero cost, identical function).**
      by_cases hQ_const : ∃ bQ : F2, ∀ x : V, Q.eval x = bQ
      · rcases hQ_const with ⟨bQ, hbQ⟩
        have hev_eq : ∀ x : V, evalActive L_cur (c_cur + bQ) rest x =
            evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) x := by
          intro x
          simp only [evalActive, List.map_cons, List.sum_cons]
          have hqx : U_f.eval x * V_f.eval x = bQ := hbQ x
          rw [hqx]; ring
        have hI1' : ∃ p₀ : V, evalActive L_cur (c_cur + bQ) rest p₀ = 0 := by
          rcases hI1 with ⟨p₀, hp₀⟩; exact ⟨p₀, (hev_eq p₀).trans hp₀⟩
        have hI3' : bad_spent + sumActiveBad M₀ θ (d₀ + 1) rest ≤ badA := by
          rw [sumActiveBad_cons] at hI3; omega
        have hI4' : (c_paid : ℝ) ≤ (R' : ℝ) * ((sA - S_rest : ℕ) : ℝ) + (bad_spent : ℝ) := by
          have hle : (sA - S_prev : ℕ) ≤ sA - S_rest := by omega
          have hleR : ((sA - S_prev : ℕ) : ℝ) ≤ ((sA - S_rest : ℕ) : ℝ) := by exact_mod_cast hle
          nlinarith only [hI4, hleR, hR'_posR]
        obtain ⟨b, c_rem, hres, hbd⟩ := ih S_rest hS_rest_lt L_cur (c_cur + bQ) rest B_cur
          c_paid bad_spent le_rfl hS_rest_le_sA hB_sz hB_bad hI1' hrest_I2 hI3' hI4'
        exact ⟨b, c_rem, hasConstRestriction_congr (fun x => by rw [hev_eq x]) hres, hbd⟩
      -- **Branch 1: `sQ < M₀` (small gate: `bad_{d₀+1-dep}(Q) = sQ`).**
      by_cases hsQ_sm : sQ < M₀
      · have hbadQ : badCount M₀ θ (d₀ + 1 - dep) Q = sQ := by
          have hpos : ∃ d', d₀ + 1 - dep = d' + 1 := ⟨d₀ - dep, by omega⟩
          rcases hpos with ⟨d', hd'⟩
          rw [hd']
          simp only [Q, badCount, show U_f.andSize + V_f.andSize + 1 < M₀ from hsQ_sm, ↓reduceIte]
          rfl
        obtain ⟨Δc, hΔc_le, a₁, W₁, hdim₁, hQ0⟩ := force_small_mul_zero U_f V_f hQ_const
        have hbad_spent'_le : bad_spent + sQ + sumActiveBad M₀ θ (d₀ + 1) rest ≤ badA := by
          rw [sumActiveBad_cons] at hI3
          change bad_spent + (badCount M₀ θ (d₀ + 1 - dep) Q + sumActiveBad M₀ θ (d₀ + 1) rest) ≤ badA at hI3
          rw [hbadQ] at hI3; omega
        have hbad_le_badA : (bad_spent : ℝ) + (sQ : ℝ) ≤ (badA : ℝ) := by
          have : bad_spent + sQ ≤ badA := by omega
          exact_mod_cast this
        by_cases hA_one : ∀ w : W₁, evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w.val) = 1
        · obtain ⟨b₂, k_B, hRoute2, hkB_bd⟩ := mkRoute2 a₁ W₁ Δc hdim₁ hA_one
          have hB1 := bilinear_corner_B1 (jumpK := jumpK) (θ := θ) (S_prev := (S_prev : ℝ))
            (le_of_lt hR'_posR) hR'_ltR hrPrev_nnR hsA_nn hsA_half hsB_le
          set lamB : ℝ := (R' : ℝ)
          have hC1_bd : ((c_paid + (S_prev + 1) : ℕ) : ℝ) ≤
              ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (S_prev : ℝ)) + (badA : ℝ) + (badB : ℝ) + 1 := by
            have h1 : (bad_spent : ℝ) ≤ (badA : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) sQ]
            have h2 : (0 : ℝ) ≤ (badB : ℝ) := Nat.cast_nonneg badB
            push_cast; linarith
          have hC2_bd : ((c_paid + (Δc + k_B) : ℕ) : ℝ) ≤
              ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (R' : ℝ) * (jumpK : ℝ) * (sA : ℝ) +
                (rPrev : ℝ) * (sB : ℝ)) + (badA : ℝ) + (badB : ℝ) + 1 := by
            have hΔR : (Δc : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hΔc_le
            have hj_nn : (0 : ℝ) ≤ (jumpK : ℝ) := by
              have : (0 : ℚ) ≤ jumpK := pow_nonneg (by linarith) K
              exact_mod_cast this
            have hRj : 0 ≤ (R' : ℝ) * (jumpK : ℝ) * (sA : ℝ) := by positivity
            push_cast; linarith
          obtain ⟨b, c_rem, hres, hbd⟩ := force_const_min_convex hRoute1 hRoute2
            (B₁ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (S_prev : ℝ)) + (badA : ℝ) + (badB : ℝ) + 1 - (c_paid : ℝ))
            (B₂ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (R' : ℝ) * (jumpK : ℝ) * (sA : ℝ) +
              (rPrev : ℝ) * (sB : ℝ)) + (badA : ℝ) + (badB : ℝ) + 1 - (c_paid : ℝ))
            (by push_cast at hC1_bd ⊢; linarith only [hC1_bd])
            (by push_cast at hC2_bd ⊢; linarith only [hC2_bd]) hB1.1 hB1.2.1
          refine ⟨b, c_rem, hres, ?_⟩
          have hpush : ((μK + ηM : ℚ) : ℝ) = (μK : ℝ) + (ηM : ℝ) := by push_cast; rfl
          rw [hpush]; push_cast
          nlinarith only [hbd, hB1.2.2, h2_le_ηM_sG]
        · -- `A_cur` still attains `0` on `a₁ + W₁`!
          push Not at hA_one
          rcases hA_one with ⟨w₀, hw₀⟩
          have hw₀_0 : evalActive (L_cur.comp W₁.subtype) (L_cur a₁ + c_cur)
              (restrictSubActive a₁ W₁ rest) w₀ = 0 := by
            have h1 := evalActive_restrictSub a₁ W₁ L_cur c_cur ((U_f, V_f, dep) :: rest) w₀
            have h2 : evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w₀.val) = 0 :=
              (f2_eq_zero_or_one _).resolve_right hw₀
            have hq0 : U_f.eval (a₁ + w₀.val) * V_f.eval (a₁ + w₀.val) = 0 := hQ0 w₀
            rw [← h1] at h2
            simp only [restrictSubActive, List.map_cons, evalActive, List.sum_cons,
              SharedMultFormula.restrictSub_eval] at h2 ⊢
            rw [hq0, zero_add] at h2
            exact h2
          have hI2' : ∀ t ∈ restrictSubActive a₁ W₁ rest, t.2.2 ≤ K ∧
              ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ) := by
            intro t ht
            rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
            simpa only [SharedMultFormula.restrictSub_andSize] using hrest_I2 t₀ ht₀
          have hI4' : ((c_paid + Δc : ℕ) : ℝ) ≤ (R' : ℝ) * ((sA - sumActiveSize (restrictSubActive a₁ W₁ rest) : ℕ) : ℝ) +
              ((bad_spent + sQ : ℕ) : ℝ) := by
            rw [sumActiveSize_restrictSub, Nat.cast_sub hS_rest_le_sA]
            have hΔR : (Δc : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hΔc_le
            have hsQ_nn : (0 : ℝ) ≤ (sQ : ℝ) := Nat.cast_nonneg sQ
            push_cast
            nlinarith [hI4_prev, hR'_posR, show (S_prev : ℝ) = (sQ : ℝ) + (S_rest : ℝ) by exact_mod_cast hS_prev_eq]
          obtain ⟨b, c_rem, hres, hbd⟩ := ih S_rest hS_rest_lt
            (L_cur.comp W₁.subtype) (L_cur a₁ + c_cur) (restrictSubActive a₁ W₁ rest)
            (B_cur.restrictSub a₁ W₁) (c_paid + Δc) (bad_spent + sQ)
            (by rw [sumActiveSize_restrictSub])
            (by rw [sumActiveSize_restrictSub]; exact hS_rest_le_sA)
            (by rw [B_cur.restrictSub_andSize]; exact hB_sz)
            (by rw [badCount_restrictSub]; exact hB_bad)
            ⟨w₀, hw₀_0⟩ hI2'
            (by rw [sumActiveBad_restrictSub]; exact hbad_spent'_le)
            hI4'
          refine ⟨b, Δc + c_rem, ?_, ?_⟩
          · refine hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_
            refine hasConstRestriction_congr (fun w : W₁ => ?_) hres
            rw [B_cur.restrictSub_eval]
            congr 1
            have h1 := evalActive_restrictSub a₁ W₁ L_cur c_cur ((U_f, V_f, dep) :: rest) w
            rw [← h1]
            simp only [restrictSubActive, List.map_cons, evalActive, List.sum_cons,
              SharedMultFormula.restrictSub_eval]
            have hq0 : U_f.eval (a₁ + w.val) * V_f.eval (a₁ + w.val) = 0 := hQ0 w
            rw [hq0, zero_add]
          · simpa [Nat.add_assoc] using hbd
      -- Now `M₀ ≤ sQ`!
      have hsQ_big : M₀ ≤ sQ := by omega
      -- **Branch 2: `Q` is `θ`-unbalanced (`min sU sV + 1 ≤ θ * sQ`).**
      by_cases hQ_unbal : ((min U_f.andSize V_f.andSize + 1 : ℕ) : ℚ) ≤ θ * (sQ : ℚ)
      · let sm : SharedMultFormula V := if U_f.andSize ≤ V_f.andSize then U_f else V_f
        let lg : SharedMultFormula V := if U_f.andSize ≤ V_f.andSize then V_f else U_f
        have hsm_sz : sm.andSize = min U_f.andSize V_f.andSize := by
          dsimp only [sm]; split_ifs with h
          · exact (min_eq_left h).symm
          · exact (min_eq_right (le_of_not_ge h)).symm
        have hlg_lt : lg.andSize < sQ := by
          dsimp only [lg, sQ]; split_ifs <;> omega
        have hQ_eval_sm_lg : ∀ x : V, U_f.eval x * V_f.eval x = sm.eval x * lg.eval x := by
          intro x; dsimp only [sm, lg]; split_ifs
          · rfl
          · exact mul_comm _ _
        have hbadQ_eq_lg : badCount M₀ θ (d₀ + 1 - dep) Q = badCount M₀ θ (d₀ + 1 - dep) lg := by
          have hpos : ∃ d', d₀ + 1 - dep = d' + 1 := ⟨d₀ - dep, by omega⟩
          rcases hpos with ⟨d', hd'⟩
          rw [hd']
          have hnot : ¬ U_f.andSize + V_f.andSize + 1 < M₀ := by omega
          have hunb : ((min U_f.andSize V_f.andSize + 1 : ℕ) : ℚ) ≤
              θ * ((U_f.andSize + V_f.andSize + 1 : ℕ) : ℚ) := hQ_unbal
          simp only [Q, badCount, hnot, hunb, ↓reduceIte, lg]
          split_ifs <;> rfl
        by_cases hsm_one : ∀ x : V, sm.eval x = 1
        · -- **Sub-branch 2a: `sm ≡ 1` -> unfold `lg` at SAME `dep` (cost `0`, strict size drop)!**
          let fl := SharedMultFormula.flattenXor lg
          let act' := (fl.2.2.map fun p => (p.1, p.2, dep)) ++ rest
          have hS'_eq : sumActiveSize act' = lg.andSize + S_rest := by
            dsimp only [act']; rw [sumActiveSize_append, sumActiveSize_map_dep,
              SharedMultFormula.flattenXor_andSize]
          have hS'_lt : sumActiveSize act' < S_bound := by omega
          have hS'_le_sA : sumActiveSize act' ≤ sA := by omega
          have hev_eq : ∀ x : V, evalActive (L_cur + fl.1) (c_cur + fl.2.1) act' x =
              evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) x := by
            intro x
            dsimp only [act']
            rw [evalActive_map_dep_append, SharedMultFormula.flattenXor_eval]
            simp only [evalActive, List.map_cons, List.sum_cons, hQ_eval_sm_lg x, hsm_one x, one_mul]
            ring
          have hI2' : ∀ t ∈ act', t.2.2 ≤ K ∧
              ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ) := by
            intro t ht
            rcases List.mem_append.mp ht with ht1 | ht2
            · rcases List.mem_map.mp ht1 with ⟨p, hp, rfl⟩
              refine ⟨hdep_le_K, ?_⟩
              have hp_le : p.1.andSize + p.2.andSize + 1 ≤ lg.andSize := by
                rcases List.append_of_mem hp with ⟨pref, suff, hsp⟩
                have hfl := SharedMultFormula.flattenXor_andSize lg
                rw [hsp, SharedMultFormula.sumPairSize_append] at hfl
                change SharedMultFormula.sumPairSize pref +
                  (p.1.andSize + p.2.andSize + 1 + SharedMultFormula.sumPairSize suff) = lg.andSize at hfl
                omega
              have hleR : ((p.1.andSize + p.2.andSize + 1 : ℕ) : ℝ) ≤ (sQ : ℝ) := by
                exact_mod_cast (le_of_lt (lt_of_le_of_lt hp_le hlg_lt))
              linarith
            · exact hrest_I2 t ht2
          have hI3' : bad_spent + sumActiveBad M₀ θ (d₀ + 1) act' ≤ badA := by
            dsimp only [act']
            rw [sumActiveBad_append, sumActiveBad_map_dep, badCount_flattenXor, ← hbadQ_eq_lg]
            rw [sumActiveBad_cons] at hI3
            exact hI3
          have hI4' : (c_paid : ℝ) ≤ (R' : ℝ) * ((sA - sumActiveSize act' : ℕ) : ℝ) + (bad_spent : ℝ) := by
            have hle : (sA - S_prev : ℕ) ≤ sA - sumActiveSize act' := by omega
            have hleR : ((sA - S_prev : ℕ) : ℝ) ≤ ((sA - sumActiveSize act' : ℕ) : ℝ) := by
              exact_mod_cast hle
            nlinarith only [hI4, hleR, hR'_posR]
          obtain ⟨b, c_rem, hres, hbd⟩ := ih (sumActiveSize act') hS'_lt
            (L_cur + fl.1) (c_cur + fl.2.1) act' B_cur c_paid bad_spent
            le_rfl hS'_le_sA hB_sz hB_bad
            (by rcases hI1 with ⟨p₀, hp₀⟩; exact ⟨p₀, (hev_eq p₀).trans hp₀⟩)
            hI2' hI3' hI4'
          exact ⟨b, c_rem, hasConstRestriction_congr (fun x => by rw [hev_eq x]) hres, hbd⟩
        · -- **Sub-branch 2b: `sm` takes value `0` -> force `sm ≡ 0` at cost `≤ θ * sQ`!**
          push Not at hsm_one
          rcases hsm_one with ⟨p₀, hp₀⟩
          have hsm0 : sm.eval p₀ = 0 := (f2_eq_zero_or_one _).resolve_right hp₀
          rcases shared_formula_hasConstRestriction sm ⟨p₀, hsm0⟩ with ⟨a₁, W₁, hdim₁, hsm_zero⟩
          set Δc : ℕ := sm.andSize + 1
          have hΔc_le_θ : (Δc : ℝ) ≤ (θ : ℝ) * (sQ : ℝ) := by
            have : (Δc : ℚ) ≤ θ * (sQ : ℚ) := by
              change ((sm.andSize + 1 : ℕ) : ℚ) ≤ θ * (sQ : ℚ)
              rw [hsm_sz]; exact hQ_unbal
            exact_mod_cast this
          have hQ0 : ∀ w : W₁, U_f.eval (a₁ + w.val) * V_f.eval (a₁ + w.val) = 0 := fun w => by
            rw [hQ_eval_sm_lg, hsm_zero w, zero_mul]
          by_cases hA_one : ∀ w : W₁, evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w.val) = 1
          · -- **Case U (Stop-When-`A`-Becomes-`1`):**
            obtain ⟨b₂, k_B, hRoute2, hkB_bd⟩ := mkRoute2 a₁ W₁ Δc hdim₁ hA_one
            have hU := bilinear_corner_U (jumpK := jumpK) (S_prev := (S_prev : ℝ))
              (by linarith only [hθ_ltR]) hθ_le_R'R hR'_ltR hrPrev_nnR hsA_nn hsA_half hsB_le
            have hΔc_le_S : (Δc : ℝ) ≤ (θ : ℝ) * (S_prev : ℝ) := by
              have hqs : (sQ : ℝ) ≤ (S_prev : ℝ) := by exact_mod_cast (show sQ ≤ S_prev by omega)
              nlinarith only [hΔc_le_θ, hθ_posR, hqs]
            have hbad_le : (bad_spent : ℝ) ≤ (badA : ℝ) := by
              have : bad_spent ≤ badA := by omega
              exact_mod_cast this
            have hbadB_nn : (0 : ℝ) ≤ (badB : ℝ) := Nat.cast_nonneg badB
            obtain ⟨b, c_rem, hres, hbd⟩ := force_const_min_convex hRoute1 hRoute2
              (B₁ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (S_prev : ℝ)) + (badA : ℝ) + (badB : ℝ) + 1 - (c_paid : ℝ))
              (B₂ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (θ : ℝ) * (S_prev : ℝ) + (rPrev : ℝ) * (sB : ℝ)) +
                (badA : ℝ) + (badB : ℝ) + 1 - (c_paid : ℝ))
              (by push_cast; linarith only [hI4_prev, hbad_le, hbadB_nn])
              (by push_cast; linarith only [hI4_prev, hΔc_le_S, hkB_bd, hbad_le])
              hU.1 hU.2.1
            refine ⟨b, c_rem, hres, ?_⟩
            have hpush : ((μK + ηM : ℚ) : ℝ) = (μK : ℝ) + (ηM : ℝ) := by push_cast; rfl
            rw [hpush]; push_cast
            nlinarith only [hbd, hU.2.2, h2_le_ηM_sG]
          · -- Continue on `rest.restrictSub a₁ W₁`!
            push Not at hA_one
            rcases hA_one with ⟨w₀, hw₀⟩
            have hw₀_0 : evalActive (L_cur.comp W₁.subtype) (L_cur a₁ + c_cur)
                (restrictSubActive a₁ W₁ rest) w₀ = 0 := by
              have h1 := evalActive_restrictSub a₁ W₁ L_cur c_cur ((U_f, V_f, dep) :: rest) w₀
              have h2 : evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w₀.val) = 0 :=
                (f2_eq_zero_or_one _).resolve_right hw₀
              rw [← h1] at h2
              simp only [restrictSubActive, List.map_cons, evalActive, List.sum_cons,
                SharedMultFormula.restrictSub_eval] at h2 ⊢
              rw [hQ0 w₀, zero_add] at h2
              exact h2
            have hI2' : ∀ t ∈ restrictSubActive a₁ W₁ rest, t.2.2 ≤ K ∧
                ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ) := by
              intro t ht
              rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
              simpa only [SharedMultFormula.restrictSub_andSize] using hrest_I2 t₀ ht₀
            have hI3' : bad_spent + sumActiveBad M₀ θ (d₀ + 1) (restrictSubActive a₁ W₁ rest) ≤ badA := by
              rw [sumActiveBad_restrictSub]
              rw [sumActiveBad_cons] at hI3; omega
            have hI4' : ((c_paid + Δc : ℕ) : ℝ) ≤
                (R' : ℝ) * ((sA - sumActiveSize (restrictSubActive a₁ W₁ rest) : ℕ) : ℝ) + (bad_spent : ℝ) := by
              rw [sumActiveSize_restrictSub, Nat.cast_sub hS_rest_le_sA]
              have hsQ_nn : (0 : ℝ) ≤ (sQ : ℝ) := Nat.cast_nonneg sQ
              have hΔ_le_R' : (Δc : ℝ) ≤ (R' : ℝ) * (sQ : ℝ) := by nlinarith only [hΔc_le_θ, hθ_le_R'R, hsQ_nn]
              have hSp : (S_prev : ℝ) = (sQ : ℝ) + (sumActiveSize rest : ℝ) := by exact_mod_cast hS_prev_eq
              have hdiff : (sA : ℝ) - (sumActiveSize rest : ℝ) = ((sA : ℝ) - (S_prev : ℝ)) + (sQ : ℝ) := by
                linarith only [hSp]
              rw [Nat.cast_add, hdiff, mul_add]
              linarith only [hI4_prev, hΔ_le_R']
            obtain ⟨b, c_rem, hres, hbd⟩ := ih S_rest hS_rest_lt
              (L_cur.comp W₁.subtype) (L_cur a₁ + c_cur) (restrictSubActive a₁ W₁ rest)
              (B_cur.restrictSub a₁ W₁) (c_paid + Δc) bad_spent
              (by rw [sumActiveSize_restrictSub])
              (by rw [sumActiveSize_restrictSub]; exact hS_rest_le_sA)
              (by rw [B_cur.restrictSub_andSize]; exact hB_sz)
              (by rw [badCount_restrictSub]; exact hB_bad)
              ⟨w₀, hw₀_0⟩ hI2' hI3' hI4'
            refine ⟨b, Δc + c_rem, ?_, ?_⟩
            · refine hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_
              refine hasConstRestriction_congr (fun w : W₁ => ?_) hres
              rw [B_cur.restrictSub_eval]
              congr 1
              have h1 := evalActive_restrictSub a₁ W₁ L_cur c_cur ((U_f, V_f, dep) :: rest) w
              rw [← h1]
              simp only [restrictSubActive, List.map_cons, evalActive, List.sum_cons,
                SharedMultFormula.restrictSub_eval]
              rw [hQ0 w, zero_add]
            · simpa [Nat.add_assoc] using hbd
      -- **Branch 3: `dep < K`!**
      by_cases hdep_lt : dep < K
      · exact loop_branch3_balanced hθ_pos hθ_lt hM₀ hK_le hR'_lt hsG hsAB hsG_big hIH ih
          L_cur c_cur U_f V_f dep rest B_cur c_paid bad_spent
          hS_bd hS_le hB_sz hB_bad hI1 hI2 hI3 hI4 hRoute1 mkRoute2 hsQ_big hQ_unbal hdep_lt
      -- **Branch 4: `dep = K` (`sQ ≤ jump_K * sA`) -> run `IH(d₀ + 1 - K)` directly on `Q`!**
      have hdep_eq : dep = K := by omega
      have hsQ_le_jump : (sQ : ℝ) ≤ (jumpK : ℝ) * (sA : ℝ) := by
        simpa [hdep_eq, jumpK] using hsQ_le_pow
      obtain ⟨b_Q, Δc, ⟨a₁, W₁, hdim₁, hQ_const'⟩, hΔc_bd⟩ := hIH (d₀ + 1 - K) (by omega) Q
      have hr_le_R : (rSeq M₀ θ (d₀ + 1 - K) : ℝ) ≤ (R : ℝ) := by
        have : rSeq M₀ θ (d₀ + 1 - K) ≤ rSeq M₀ θ (d₀ - K) := rSeq_antitone M₀ θ (by omega)
        exact_mod_cast this
      have hΔc_R : (Δc : ℝ) ≤ (R : ℝ) * (sQ : ℝ) + (badCount M₀ θ (d₀ + 1 - K) Q : ℝ) + 1 := by
        have hsQ_nn : (0 : ℝ) ≤ (sQ : ℝ) := Nat.cast_nonneg sQ
        have hQsz : Q.andSize = sQ := rfl
        rw [hQsz] at hΔc_bd
        nlinarith only [hΔc_bd, hr_le_R, hsQ_nn]
      set bad_spent' : ℕ := bad_spent + badCount M₀ θ (d₀ + 1 - K) Q
      have hbad'_le : bad_spent' + sumActiveBad M₀ θ (d₀ + 1) rest ≤ badA := by
        rw [sumActiveBad_cons, hdep_eq] at hI3
        change bad_spent + (badCount M₀ θ (d₀ + 1 - K) Q + sumActiveBad M₀ θ (d₀ + 1) rest) ≤ badA at hI3
        dsimp only [bad_spent']; omega
      by_cases hA_one : ∀ w : W₁, evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w.val) = 1
      · -- **Case B1 (Stop-When-`A`-Becomes-`1`):**
        obtain ⟨b₂, k_B, hRoute2, hkB_bd⟩ := mkRoute2 a₁ W₁ Δc hdim₁ hA_one
        have hB1 := bilinear_corner_B1 (jumpK := jumpK) (θ := θ) (S_prev := (S_prev : ℝ))
          (le_of_lt hR'_posR) hR'_ltR hrPrev_nnR hsA_nn hsA_half hsB_le
        have hRsQ : (R : ℝ) * (sQ : ℝ) ≤ (R' : ℝ) * (jumpK : ℝ) * (sA : ℝ) := by
          have hsQ_nn : (0 : ℝ) ≤ (sQ : ℝ) := Nat.cast_nonneg sQ
          nlinarith only [hR_le_R'R, hR'_posR, hsQ_le_jump, hsQ_nn]
        have hbad_le : (bad_spent : ℝ) ≤ (badA : ℝ) := by
          have : bad_spent ≤ badA := by omega
          exact_mod_cast this
        have hbad'_leR : (bad_spent' : ℝ) ≤ (badA : ℝ) := by
          have : bad_spent' ≤ badA := by omega
          exact_mod_cast this
        have hbadB_nn : (0 : ℝ) ≤ (badB : ℝ) := Nat.cast_nonneg badB
        obtain ⟨b, c_rem, hres, hbd⟩ := force_const_min_convex hRoute1 hRoute2
          (B₁ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (S_prev : ℝ)) + (badA : ℝ) + (badB : ℝ) + 2 - (c_paid : ℝ))
          (B₂ := ((R' : ℝ) * ((sA : ℝ) - (S_prev : ℝ)) + (R' : ℝ) * (jumpK : ℝ) * (sA : ℝ) +
            (rPrev : ℝ) * (sB : ℝ)) + (badA : ℝ) + (badB : ℝ) + 2 - (c_paid : ℝ))
          (by push_cast; linarith only [hI4_prev, hbad_le, hbadB_nn])
          (by
            have hb' : (bad_spent : ℝ) + (badCount M₀ θ (d₀ + 1 - K) Q : ℝ) = (bad_spent' : ℝ) := by
              dsimp only [bad_spent']; push_cast; rfl
            push_cast; linarith only [hI4_prev, hΔc_R, hRsQ, hkB_bd, hb', hbad'_leR])
          hB1.1 hB1.2.1
        refine ⟨b, c_rem, hres, ?_⟩
        have hpush : ((μK + ηM : ℚ) : ℝ) = (μK : ℝ) + (ηM : ℝ) := by push_cast; rfl
        rw [hpush]; push_cast
        nlinarith only [hbd, hB1.2.2, h2_le_ηM_sG]
      · -- `A_cur` still attains `0` on `a₁ + W₁` -> absorb `b_Q` into `c_cur` and drop `Q`!
        push Not at hA_one
        rcases hA_one with ⟨w₀, hw₀⟩
        have hw₀_0 : evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w₀.val) = 0 :=
          (f2_eq_zero_or_one _).resolve_right hw₀
        have hev_eq : ∀ w : W₁,
            evalActive (L_cur.comp W₁.subtype) (L_cur a₁ + (c_cur + b_Q))
              (restrictSubActive a₁ W₁ rest) w =
              evalActive L_cur c_cur ((U_f, V_f, dep) :: rest) (a₁ + w.val) := by
          intro w
          have h1 := evalActive_restrictSub a₁ W₁ L_cur (c_cur + b_Q) rest w
          rw [h1]
          simp only [evalActive, List.map_cons, List.sum_cons]
          have hqw : U_f.eval (a₁ + w.val) * V_f.eval (a₁ + w.val) = b_Q := hQ_const' w
          rw [hqw]; ring
        have hI2' : ∀ t ∈ restrictSubActive a₁ W₁ rest, t.2.2 ≤ K ∧
            ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (sA : ℝ) := by
          intro t ht; rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
          simpa only [SharedMultFormula.restrictSub_andSize] using hrest_I2 t₀ ht₀
        have hI4' : ((c_paid + Δc : ℕ) : ℝ) ≤
            (R' : ℝ) * ((sA - sumActiveSize (restrictSubActive a₁ W₁ rest) : ℕ) : ℝ) + (bad_spent' : ℝ) := by
          rw [sumActiveSize_restrictSub, Nat.cast_sub hS_rest_le_sA]
          have h1_le_ηsQ : (1 : ℝ) ≤ (ηM : ℝ) * (sQ : ℝ) := by
            have hsQ_ge : (M₀ : ℝ) ≤ (sQ : ℝ) := by exact_mod_cast hsQ_big
            have hη_eq : (ηM : ℝ) = 2 / ((θ : ℝ) * (M₀ : ℝ)) := by
              dsimp only [ηM]; push_cast; rfl
            rw [hη_eq, div_mul_eq_mul_div, one_le_div (mul_pos hθ_posR hM₀_posR)]
            nlinarith only [hθ_ltR, hsQ_ge, hM₀_posR]
          have hR'_eq : (R' : ℝ) = (R : ℝ) + (ηM : ℝ) := by dsimp only [R']; push_cast; rfl
          have hb' : (bad_spent : ℝ) + (badCount M₀ θ (d₀ + 1 - K) Q : ℝ) = (bad_spent' : ℝ) := by
            dsimp only [bad_spent']; push_cast; rfl
          have hSp : (S_prev : ℝ) = (sQ : ℝ) + (sumActiveSize rest : ℝ) := by exact_mod_cast hS_prev_eq
          have hdiff : (sA : ℝ) - (sumActiveSize rest : ℝ) = ((sA : ℝ) - (S_prev : ℝ)) + (sQ : ℝ) := by
            linarith only [hSp]
          rw [Nat.cast_add, hdiff, mul_add]
          nlinarith only [hI4_prev, hΔc_R, h1_le_ηsQ, hR'_eq, hb']
        obtain ⟨b, c_rem, hres, hbd⟩ := ih S_rest hS_rest_lt
          (L_cur.comp W₁.subtype) (L_cur a₁ + (c_cur + b_Q)) (restrictSubActive a₁ W₁ rest)
          (B_cur.restrictSub a₁ W₁) (c_paid + Δc) bad_spent'
          (by rw [sumActiveSize_restrictSub])
          (by rw [sumActiveSize_restrictSub]; exact hS_rest_le_sA)
          (by rw [B_cur.restrictSub_andSize]; exact hB_sz)
          (by rw [badCount_restrictSub]; exact hB_bad)
          ⟨w₀, (hev_eq w₀).trans hw₀_0⟩ hI2'
          (by rw [sumActiveBad_restrictSub]; exact hbad'_le)
          hI4'
        refine ⟨b, Δc + c_rem, ?_, ?_⟩
        · refine hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_
          refine hasConstRestriction_congr (fun w : W₁ => ?_) hres
          rw [hev_eq w, B_cur.restrictSub_eval]
        · simpa [Nat.add_assoc] using hbd

/-- Top-level XOR queue helper for Theorem A (`d = d' + 1`), parameterized by a single-gate
solver `hsingle` for intact `θ`-balanced gates. -/
private lemma top_xor_queue_const_forcing
    {M₀ d' : ℕ} {θ : ℚ}
    (hθ_pos : 0 < θ) (hM₀ : 4 ≤ θ * (M₀ : ℚ))
    (hθ_le_rd : θ ≤ rSeq M₀ θ (d' + 1))
    (hdyn : (1 - θ) * rSeq M₀ θ d' + 1 / (M₀ : ℚ) ≤ rSeq M₀ θ (d' + 1))
    (hIHprev : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (H : SharedMultFormula W),
      ∃ (b : F2) (c : ℕ), HasConstRestriction H.eval b c ∧
        (c : ℝ) ≤ (rSeq M₀ θ d' : ℝ) * (H.andSize : ℝ) + (badCount M₀ θ d' H : ℝ) + 1)
    (hsingle : ∀ {W : Type u} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
      (A B : SharedMultFormula W),
      M₀ ≤ A.andSize + B.andSize + 1 →
      θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) < ((min A.andSize B.andSize + 1 : ℕ) : ℚ) →
      (∃ x : W, A.eval x = 0) → (∃ x : W, A.eval x = 1) →
      (∃ x : W, B.eval x = 0) → (∃ x : W, B.eval x = 1) →
      ∃ (b : F2) (c : ℕ), HasConstRestriction (SharedMultFormula.mul A B).eval b c ∧
        (c : ℝ) ≤ (rSeq M₀ θ (d' + 1) : ℝ) * ((A.andSize + B.andSize + 1 : ℕ) : ℝ) +
          (badCount M₀ θ (d' + 1) (.mul A B) : ℝ)) :
    ∀ (S_bound : ℕ)
      {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (L : V →ₗ[F2] F2) (c₀ : F2)
      (queue : List (SharedMultFormula V × SharedMultFormula V)),
      SharedMultFormula.sumPairSize queue ≤ S_bound →
      ∃ (b : F2) (c : ℕ),
        HasConstRestriction (fun x : V => (L x + c₀) + SharedMultFormula.evalPairList queue x) b c ∧
        (c : ℝ) ≤ (rSeq M₀ θ (d' + 1) : ℝ) * (SharedMultFormula.sumPairSize queue : ℝ) +
          ((queue.map fun p => badCount M₀ θ (d' + 1) (.mul p.1 p.2)).sum : ℝ) + 1 := by
  have hM₀_pos : 0 < M₀ := by
    by_contra h0; have hM0 : M₀ = 0 := by omega
    subst hM0; simp at hM₀; linarith
  have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have hrd_nn : (0 : ℝ) ≤ (rSeq M₀ θ (d' + 1) : ℝ) := by
    have : (0 : ℚ) ≤ rSeq M₀ θ (d' + 1) := le_trans (le_of_lt hθ_pos) hθ_le_rd
    exact_mod_cast this
  intro S_bound
  induction S_bound using Nat.strongRecOn with
  | ind S_bound ih =>
    intro V _ _ _ L c₀ queue hS_bd
    cases queue with
    | nil =>
      let W : Submodule F2 V := LinearMap.ker L
      have hdimW : Module.finrank F2 V ≤ Module.finrank F2 W + 1 :=
        AndXorCircuit.finrank_ker_add_one_ge L
      refine ⟨c₀, 1, ⟨0, W, hdimW, fun w => ?_⟩, ?_⟩
      · simp [SharedMultFormula.evalPairList]
      · simp [SharedMultFormula.sumPairSize]
    | cons head rest =>
      rcases head with ⟨A, B⟩
      set G : SharedMultFormula V := .mul A B
      set sG : ℕ := A.andSize + B.andSize + 1
      have hS_eq : SharedMultFormula.sumPairSize ((A, B) :: rest) =
          sG + SharedMultFormula.sumPairSize rest := rfl
      have hS_rest_lt : SharedMultFormula.sumPairSize rest < S_bound := by omega
      -- Helper to recurse on `rest` after forcing `G ≡ bG` on `a₁ + W₁` at cost `c₁`:
      have recurse_after : ∀ (bG : F2) (c₁ : ℕ),
          HasConstRestriction G.eval bG c₁ →
          (c₁ : ℝ) ≤ (rSeq M₀ θ (d' + 1) : ℝ) * (sG : ℝ) + (badCount M₀ θ (d' + 1) G : ℝ) →
          ∃ (b : F2) (c : ℕ),
            HasConstRestriction (fun x : V => (L x + c₀) + SharedMultFormula.evalPairList ((A, B) :: rest) x) b c ∧
            (c : ℝ) ≤ (rSeq M₀ θ (d' + 1) : ℝ) * (SharedMultFormula.sumPairSize ((A, B) :: rest) : ℝ) +
              ((((A, B) :: rest).map fun p => badCount M₀ θ (d' + 1) (.mul p.1 p.2)).sum : ℝ) + 1 := by
        intro bG c₁ ⟨a₁, W₁, hdim₁, hGconst⟩ hc₁_bd
        let rest₁ := rest.map fun p => (p.1.restrictSub a₁ W₁, p.2.restrictSub a₁ W₁)
        have hrest₁_sz : SharedMultFormula.sumPairSize rest₁ = SharedMultFormula.sumPairSize rest :=
          sumPairSize_restrictSub a₁ W₁ rest
        have hrest₁_bad : (rest₁.map fun p => badCount M₀ θ (d' + 1) (.mul p.1 p.2)).sum =
            (rest.map fun p => badCount M₀ θ (d' + 1) (.mul p.1 p.2)).sum :=
          badQueue_restrictSub M₀ θ (d' + 1) a₁ W₁ rest
        obtain ⟨b, c₂, hres₂, hc₂_bd⟩ := ih (SharedMultFormula.sumPairSize rest) hS_rest_lt
          (L.comp W₁.subtype) (L a₁ + (c₀ + bG)) rest₁ (by rw [hrest₁_sz])
        rw [hrest₁_sz, hrest₁_bad] at hc₂_bd
        refine ⟨b, c₁ + c₂, ?_, ?_⟩
        · refine hasConstRestriction_trans_subspace a₁ W₁ hdim₁ ?_
          refine hasConstRestriction_congr (fun w : W₁ => ?_) hres₂
          rw [evalPairList_restrictSub]
          simp only [SharedMultFormula.evalPairList, List.map_cons, List.sum_cons,
            LinearMap.comp_apply, Submodule.coe_subtype, map_add]
          have hgw : A.eval (a₁ + w.val) * B.eval (a₁ + w.val) = bG := hGconst w
          rw [hgw]; ring
        · have hS_R : (SharedMultFormula.sumPairSize ((A, B) :: rest) : ℝ) =
              (sG : ℝ) + (SharedMultFormula.sumPairSize rest : ℝ) := by exact_mod_cast hS_eq
          have hB_R : ((((A, B) :: rest).map fun p => badCount M₀ θ (d' + 1) (.mul p.1 p.2)).sum : ℝ) =
              (badCount M₀ θ (d' + 1) G : ℝ) +
                ((rest.map fun p => badCount M₀ θ (d' + 1) (.mul p.1 p.2)).sum : ℝ) := by
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]; rfl
          rw [hS_R, hB_R, Nat.cast_add]
          nlinarith only [hc₁_bd, hc₂_bd]
      -- **Subcase 1: `G` is already constant on `V`.**
      by_cases hG_const : ∃ bG : F2, ∀ x : V, A.eval x * B.eval x = bG
      · rcases hG_const with ⟨bG, hbG⟩
        refine recurse_after bG 0 ⟨0, ⊤, by simp, fun w => hbG _⟩ ?_
        have hbad_nn : (0 : ℝ) ≤ (badCount M₀ θ (d' + 1) G : ℝ) := Nat.cast_nonneg _
        have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith
      -- **Subcase 2: `sG < M₀` (small gate: `bad = sG`, cost `≤ sG`, zero `+1` leak!).**
      by_cases hsG_sm : sG < M₀
      · obtain ⟨c₁, hc₁_le, hG0⟩ := force_small_mul_zero A B hG_const
        have hbadG : badCount M₀ θ (d' + 1) G = sG := by
          simp only [G, badCount, show A.andSize + B.andSize + 1 < M₀ from hsG_sm, ↓reduceIte]
          rfl
        refine recurse_after 0 c₁ hG0 ?_
        rw [hbadG]
        have hc₁R : (c₁ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hc₁_le
        have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hsG_big : M₀ ≤ sG := by omega
      -- **Subcase 3: `θ`-unbalanced (`min sA sB + 1 ≤ θ * sG`).**
      by_cases hG_unbal : ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * (sG : ℚ)
      · let sm : SharedMultFormula V := if A.andSize ≤ B.andSize then A else B
        let lg : SharedMultFormula V := if A.andSize ≤ B.andSize then B else A
        have hsm_sz : sm.andSize = min A.andSize B.andSize := by
          dsimp only [sm]; split_ifs with h
          · exact (min_eq_left h).symm
          · exact (min_eq_right (le_of_not_ge h)).symm
        have hlg_lt : lg.andSize < sG := by dsimp only [lg, sG]; split_ifs <;> omega
        have hG_eval_sm_lg : ∀ x : V, A.eval x * B.eval x = sm.eval x * lg.eval x := by
          intro x; dsimp only [sm, lg]; split_ifs <;> ring
        have hbadG_eq_lg : badCount M₀ θ (d' + 1) G = badCount M₀ θ (d' + 1) lg := by
          have hnot : ¬ A.andSize + B.andSize + 1 < M₀ := by omega
          have hunb : ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤
              θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) := hG_unbal
          simp only [G, badCount, hnot, hunb, ↓reduceIte, lg]
          split_ifs <;> rfl
        by_cases hsm_one : ∀ x : V, sm.eval x = 1
        · -- Unfold `lg` into `queue` at cost `0` (strict size decrease)!
          let fl := SharedMultFormula.flattenXor lg
          let q' := fl.2.2 ++ rest
          have hq'_sz : SharedMultFormula.sumPairSize q' = lg.andSize + SharedMultFormula.sumPairSize rest := by
            dsimp only [q']; rw [SharedMultFormula.sumPairSize_append, SharedMultFormula.flattenXor_andSize]
          have hq'_lt : SharedMultFormula.sumPairSize q' < S_bound := by omega
          have hq'_bad : (q'.map fun p => badCount M₀ θ (d' + 1) (.mul p.1 p.2)).sum =
              badCount M₀ θ (d' + 1) G + (rest.map fun p => badCount M₀ θ (d' + 1) (.mul p.1 p.2)).sum := by
            dsimp only [q']
            rw [List.map_append, List.sum_append, badCount_flattenXor, hbadG_eq_lg]
          obtain ⟨b, c, hres, hbd⟩ := ih (SharedMultFormula.sumPairSize q') hq'_lt
            (L + fl.1) (c₀ + fl.2.1) q' le_rfl
          refine ⟨b, c, ?_, ?_⟩
          · refine hasConstRestriction_congr (fun x => ?_) hres
            dsimp only [q']
            rw [SharedMultFormula.evalPairList_append]
            have hfl := SharedMultFormula.flattenXor_eval lg x
            change (fl.1 x + fl.2.1) + SharedMultFormula.evalPairList fl.2.2 x = lg.eval x at hfl
            have h1 : (L + fl.1) x = L x + fl.1 x := LinearMap.add_apply L fl.1 x
            have h2 : SharedMultFormula.evalPairList ((A, B) :: rest) x =
                A.eval x * B.eval x + SharedMultFormula.evalPairList rest x := rfl
            rw [h1, h2, hG_eval_sm_lg x, hsm_one x, one_mul, ← hfl]
            ring
          · rw [hq'_bad] at hbd
            have hleR : (SharedMultFormula.sumPairSize q' : ℝ) ≤
                (SharedMultFormula.sumPairSize ((A, B) :: rest) : ℝ) := by
              exact_mod_cast (show SharedMultFormula.sumPairSize q' ≤
                SharedMultFormula.sumPairSize ((A, B) :: rest) by omega)
            simp only [List.map_cons, List.sum_cons]
            push_cast at hbd ⊢
            nlinarith
        · -- Force `sm ≡ 0` at cost `≤ θ * sG ≤ r_d * sG`!
          push Not at hsm_one
          rcases hsm_one with ⟨p₀, hp₀⟩
          have hsm0 : sm.eval p₀ = 0 := (f2_eq_zero_or_one _).resolve_right hp₀
          rcases shared_formula_hasConstRestriction sm ⟨p₀, hsm0⟩ with ⟨a₁, W₁, hdim₁, hsm_zero⟩
          refine recurse_after 0 (sm.andSize + 1) ⟨a₁, W₁, hdim₁, fun w => by
            simp only [G, SharedMultFormula.eval, hG_eval_sm_lg, hsm_zero w, zero_mul]⟩ ?_
          have h1 : ((sm.andSize + 1 : ℕ) : ℝ) ≤ (θ : ℝ) * (sG : ℝ) := by
            rw [hsm_sz]; exact_mod_cast hG_unbal
          have h2 : (θ : ℝ) ≤ (rSeq M₀ θ (d' + 1) : ℝ) := by exact_mod_cast hθ_le_rd
          have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
          have hbad_nn : (0 : ℝ) ≤ (badCount M₀ θ (d' + 1) G : ℝ) := Nat.cast_nonneg _
          nlinarith
      -- Now `G` is `θ`-balanced (`θ * sG < min sA sB + 1`)!
      have hG_bal : θ * (sG : ℚ) < ((min A.andSize B.andSize + 1 : ℕ) : ℚ) :=
        lt_of_not_ge hG_unbal
      have hbadG_split : badCount M₀ θ (d' + 1) G = badCount M₀ θ d' A + badCount M₀ θ d' B := by
        have hnot : ¬ A.andSize + B.andSize + 1 < M₀ := by omega
        have hnb : ¬ ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤
            θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) := hG_unbal
        simp only [G, badCount, hnot, hnb, ↓reduceIte]
      -- **Subcase 4: Dynamic split (`A ≡ 1` or `B ≡ 1`)!**
      by_cases hA_one : ∀ x : V, A.eval x = 1
      · obtain ⟨bB, cB, hB_const, hcB_bd⟩ := hIHprev B
        have hB_lt : (B.andSize : ℝ) ≤ ((1 - θ : ℚ) : ℝ) * (sG : ℝ) := by
          have h1 : θ * (sG : ℚ) < ((A.andSize + 1 : ℕ) : ℚ) :=
            lt_of_lt_of_le hG_bal (by exact_mod_cast Nat.add_le_add_right (min_le_left _ _) 1)
          have h2 : ((A.andSize + 1 : ℕ) : ℚ) + (B.andSize : ℚ) = (sG : ℚ) := by
            push_cast; simp only [sG]; push_cast; ring
          have h3 : (B.andSize : ℚ) ≤ (1 - θ) * (sG : ℚ) := by linarith
          exact_mod_cast h3
        refine recurse_after bB cB (hasConstRestriction_congr (fun x => by
          simp [G, SharedMultFormula.eval, hA_one x]) hB_const) ?_
        have hr'_nn : (0 : ℝ) ≤ (rSeq M₀ θ d' : ℝ) := by
          have : (0 : ℚ) ≤ rSeq M₀ θ d' := le_trans (le_of_lt hθ_pos)
            (theta_le_rSeq (by
              have h1 := rSeq_le_one M₀ θ (d' + 1)
              linarith) d')
          exact_mod_cast this
        have h1_le : (1 : ℝ) ≤ (1 / (M₀ : ℝ)) * (sG : ℝ) := by
          have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
          rw [one_div_mul_eq_div, one_le_div hM₀_posR]; exact hsG_ge
        have hdynR : ((1 - θ : ℚ) : ℝ) * (rSeq M₀ θ d' : ℝ) + 1 / (M₀ : ℝ) ≤
            (rSeq M₀ θ (d' + 1) : ℝ) := by
          have h := (Rat.cast_le (K := ℝ)).mpr hdyn
          simpa using h
        have hbadB_le : (badCount M₀ θ d' B : ℝ) ≤ (badCount M₀ θ (d' + 1) G : ℝ) := by
          rw [hbadG_split]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (badCount M₀ θ d' A)]
        have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
        nlinarith
      by_cases hB_one : ∀ x : V, B.eval x = 1
      · obtain ⟨bA, cA, hA_const, hcA_bd⟩ := hIHprev A
        have hA_lt : (A.andSize : ℝ) ≤ ((1 - θ : ℚ) : ℝ) * (sG : ℝ) := by
          have h1 : θ * (sG : ℚ) < ((B.andSize + 1 : ℕ) : ℚ) :=
            lt_of_lt_of_le hG_bal (by exact_mod_cast Nat.add_le_add_right (min_le_right _ _) 1)
          have h2 : (A.andSize : ℚ) + ((B.andSize + 1 : ℕ) : ℚ) = (sG : ℚ) := by
            push_cast; simp only [sG]; push_cast; ring
          have h3 : (A.andSize : ℚ) ≤ (1 - θ) * (sG : ℚ) := by linarith
          exact_mod_cast h3
        refine recurse_after bA cA (hasConstRestriction_congr (fun x => by
          simp [G, SharedMultFormula.eval, hB_one x]) hA_const) ?_
        have hr'_nn : (0 : ℝ) ≤ (rSeq M₀ θ d' : ℝ) := by
          have : (0 : ℚ) ≤ rSeq M₀ θ d' := le_trans (le_of_lt hθ_pos)
            (theta_le_rSeq (by have h1 := rSeq_le_one M₀ θ (d' + 1); linarith) d')
          exact_mod_cast this
        have h1_le : (1 : ℝ) ≤ (1 / (M₀ : ℝ)) * (sG : ℝ) := by
          have hsG_ge : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
          rw [one_div_mul_eq_div, one_le_div hM₀_posR]; exact hsG_ge
        have hdynR : ((1 - θ : ℚ) : ℝ) * (rSeq M₀ θ d' : ℝ) + 1 / (M₀ : ℝ) ≤
            (rSeq M₀ θ (d' + 1) : ℝ) := by
          have h := (Rat.cast_le (K := ℝ)).mpr hdyn
          simpa using h
        have hbadA_le : (badCount M₀ θ d' A : ℝ) ≤ (badCount M₀ θ (d' + 1) G : ℝ) := by
          rw [hbadG_split]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (badCount M₀ θ d' B)]
        have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
        nlinarith
      -- **Subcase 5: Intact `θ`-balanced gate -> apply `hsingle`!**
      have hA0 : ∃ x : V, A.eval x = 0 := by
        push Not at hA_one; rcases hA_one with ⟨x, hx⟩
        exact ⟨x, (f2_eq_zero_or_one _).resolve_right hx⟩
      have hB0 : ∃ x : V, B.eval x = 0 := by
        push Not at hB_one; rcases hB_one with ⟨x, hx⟩
        exact ⟨x, (f2_eq_zero_or_one _).resolve_right hx⟩
      have hA1 : ∃ x : V, A.eval x = 1 := by
        by_contra hno; push Not at hno
        refine hG_const ⟨0, fun x => ?_⟩
        rw [(f2_eq_zero_or_one _).resolve_right (hno x), zero_mul]
      have hB1 : ∃ x : V, B.eval x = 1 := by
        by_contra hno; push Not at hno
        refine hG_const ⟨0, fun x => ?_⟩
        rw [(f2_eq_zero_or_one _).resolve_right (hno x), mul_zero]
      obtain ⟨bG, cG, hG_const', hcG_bd⟩ := hsingle A B hsG_big hG_bal hA0 hA1 hB0 hB1
      exact recurse_after bG cG hG_const' hcG_bd

/-- **Theorem A (`depth_d_const_forcing` — Recursive Stop-When-`A`-Becomes-`1`):**
For every `θ ∈ (0, 1/2)`, `M₀ : ℕ` with `4 ≤ θ * M₀`, every recursion depth `d : ℕ`, every
finite-dimensional `F2`-vector space `U`, and EVERY shared-variable formula
`F : SharedMultFormula U`:

  `∃ b c, HasConstRestriction F.eval b c ∧ (c : ℝ) ≤ rSeq M₀ θ d * F.andSize + badCount M₀ θ d F + 1`. -/
theorem depth_d_const_forcing {M₀ : ℕ} {θ : ℚ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2) (hM₀ : 4 ≤ θ * (M₀ : ℚ))
    (d : ℕ) :
    ∀ {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : SharedMultFormula U),
      ∃ (b : F2) (c : ℕ), HasConstRestriction F.eval b c ∧
        (c : ℝ) ≤ (rSeq M₀ θ d : ℝ) * (F.andSize : ℝ) + (badCount M₀ θ d F : ℝ) + 1 := by
  have hM₀_pos : 0 < M₀ := by
    by_contra h0; have hM0 : M₀ = 0 := by omega
    subst hM0; simp at hM₀; linarith
  have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have hθ_posR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ_pos
  have hθ_ltR : (θ : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hθ_lt; simpa using h
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro U _ _ _ F
    match d with
    | 0 =>
      obtain ⟨W, hdim, hconst⟩ := shared_formula_point_const F 0
      refine ⟨F.eval 0, F.andSize + 1, ⟨0, W, hdim, hconst⟩, ?_⟩
      simp [rSeq_zero, badCount_zero]
    | 1 =>
      by_cases hdel : rSeq M₀ θ 1 = rSeq M₀ θ 0
      · obtain ⟨b, c, hconst, hbd⟩ := ih 0 (by omega) F
        refine ⟨b, c, hconst, ?_⟩
        rw [hdel]
        have hbm : (badCount M₀ θ 0 F : ℝ) ≤ (badCount M₀ θ 1 F : ℝ) := by
          exact_mod_cast badCount_mono_d M₀ θ (by omega) F
        linarith
      · have hr1_eq : rSeq M₀ θ 1 = max θ (1 - θ + 1 / (M₀ : ℚ)) := by
          rw [rSeq_one] at hdel ⊢
          rw [rSeq_zero] at hdel
          rcases min_cases (1 : ℚ) (max θ (1 - θ + 1 / (M₀ : ℚ))) with ⟨heq, _⟩ | ⟨heq, _⟩
          · exact absurd heq hdel
          · exact heq
        have hθ_le_r1 : θ ≤ rSeq M₀ θ 1 := theta_le_rSeq (by linarith) 1
        have hdyn1 : (1 - θ) * rSeq M₀ θ 0 + 1 / (M₀ : ℚ) ≤ rSeq M₀ θ 1 := by
          rw [rSeq_zero, mul_one, hr1_eq]; exact le_max_right _ _
        let fl := SharedMultFormula.flattenXor F
        obtain ⟨b, c, hconst, hbd⟩ := top_xor_queue_const_forcing hθ_pos hM₀ hθ_le_r1 hdyn1
          (fun H => ih 0 (by omega) H)
          (fun A B hsG_big _ hA0 _ hB0 _ => by
            obtain ⟨a, W, hdim, hconst0⟩ := andRooted_zero_forcing A B hA0 hB0
            refine ⟨0, (A.andSize + B.andSize + 1 + 1) / 2, ⟨a, W, hdim, hconst0⟩, ?_⟩
            set sG : ℕ := A.andSize + B.andSize + 1
            have hq : 2 * ((sG + 1) / 2) ≤ sG + 1 := Nat.mul_div_le (sG + 1) 2
            have hqR : (2 : ℝ) * (((sG + 1) / 2 : ℕ) : ℝ) ≤ (sG : ℝ) + 1 := by exact_mod_cast hq
            have h1_le : (1 : ℝ) ≤ (1 / (M₀ : ℝ)) * (sG : ℝ) := by
              have : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
              rw [one_div_mul_eq_div, one_le_div hM₀_posR]; exact this
            have hr1_ge : 1 - (θ : ℝ) + 1 / (M₀ : ℝ) ≤ (rSeq M₀ θ 1 : ℝ) := by
              have hq1 : 1 - θ + 1 / (M₀ : ℚ) ≤ rSeq M₀ θ 1 := by rw [hr1_eq]; exact le_max_right _ _
              have h := (Rat.cast_le (K := ℝ)).mpr hq1; simpa using h
            have hbad_nn : (0 : ℝ) ≤ (badCount M₀ θ 1 (.mul A B) : ℝ) := Nat.cast_nonneg _
            have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
            nlinarith)
          F.andSize fl.1 fl.2.1 fl.2.2 (by rw [SharedMultFormula.flattenXor_andSize])
        rw [SharedMultFormula.flattenXor_andSize, badCount_flattenXor] at hbd
        exact ⟨b, c, hasConstRestriction_congr (SharedMultFormula.flattenXor_eval F) hconst, hbd⟩
    | d₀ + 2 =>
      by_cases hdel : rSeq M₀ θ (d₀ + 2) = rSeq M₀ θ (d₀ + 1)
      · obtain ⟨b, c, hconst, hbd⟩ := ih (d₀ + 1) (by omega) F
        refine ⟨b, c, hconst, ?_⟩
        rw [hdel]
        have hbm : (badCount M₀ θ (d₀ + 1) F : ℝ) ≤ (badCount M₀ θ (d₀ + 2) F : ℝ) := by
          exact_mod_cast badCount_mono_d M₀ θ (by omega) F
        linarith
      · set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
        set rPrev : ℚ := rSeq M₀ θ (d₀ + 1)
        set cands : Finset ℚ := insert (1 / 2) (Finset.univ.image fun i : Fin d₀ =>
          let K := i.val + 1
          let R' := rSeq M₀ θ (d₀ - K) + ηM
          if R' < 1 then exactStepMu R' rPrev θ ((1 - θ) ^ K) else 1 / 2)
        set μd : ℚ := cands.min' (Finset.insert_nonempty _ _)
        have hrd_eq : rSeq M₀ θ (d₀ + 2) = max θ (max (μd + ηM) ((1 - θ) * rPrev + ηM)) := by
          have hstep := rSeq_add_two M₀ θ d₀
          unfold rSeqStep at hstep
          change rSeq M₀ θ (d₀ + 2) = min rPrev (max θ (max (μd + ηM) ((1 - θ) * rPrev + ηM))) at hstep
          rw [hstep] at hdel ⊢
          rcases min_cases rPrev (max θ (max (μd + ηM) ((1 - θ) * rPrev + ηM))) with ⟨heq, _⟩ | ⟨heq, _⟩
          · exact absurd heq hdel
          · exact heq
        have hθ_le_rd : θ ≤ rSeq M₀ θ (d₀ + 2) := theta_le_rSeq (by linarith) (d₀ + 2)
        have h1M_le_ηM : 1 / (M₀ : ℚ) ≤ ηM := by
          dsimp only [ηM]
          have hM₀_q : (0 : ℚ) < (M₀ : ℚ) := by exact_mod_cast hM₀_pos
          rw [div_le_div_iff₀ hM₀_q (mul_pos hθ_pos hM₀_q)]
          nlinarith
        have hdyn : (1 - θ) * rPrev + 1 / (M₀ : ℚ) ≤ rSeq M₀ θ (d₀ + 2) := by
          rw [hrd_eq]
          exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hμ_le_rd : μd + ηM ≤ rSeq M₀ θ (d₀ + 2) := by
          rw [hrd_eq]
          exact le_trans (le_max_left _ _) (le_max_right _ _)
        let fl := SharedMultFormula.flattenXor F
        obtain ⟨b, c, hconst, hbd⟩ := top_xor_queue_const_forcing hθ_pos hM₀ hθ_le_rd hdyn
          (fun H => ih (d₀ + 1) (by omega) H)
          (fun A₀ B₀ hsG_big hG_bal hA₀0 hA₀1 hB₀0 hB₀1 => by
            have hmem : μd ∈ cands := Finset.min'_mem cands (Finset.insert_nonempty _ _)
            -- Either `μd = 1 / 2` (force `sm ≡ 0` directly), or `∃ K` witnessing `exactStepMu`:
            have hcases : μd = 1 / 2 ∨ ∃ K : ℕ, 1 ≤ K ∧ K ≤ d₀ ∧
                rSeq M₀ θ (d₀ - K) + ηM < 1 ∧
                μd = exactStepMu (rSeq M₀ θ (d₀ - K) + ηM) rPrev θ ((1 - θ) ^ K) := by
              rcases Finset.mem_insert.mp hmem with hhalf | himg
              · exact Or.inl hhalf
              · rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩
                dsimp only at hi
                split_ifs at hi with hlt
                · exact Or.inr ⟨i.val + 1, by omega, by omega, hlt, hi.symm⟩
                · exact Or.inl hi.symm
            rcases hcases with hhalf | ⟨K, hK_pos, hK_le, hR'_lt, hμ_eq⟩
            · -- Direct `sm ≡ 0` at cost `≤ (sG + 1) / 2 ≤ (1 / 2 + ηM) * sG ≤ r_d * sG`!
              obtain ⟨a, W, hdim, hconst0⟩ := andRooted_zero_forcing A₀ B₀ hA₀0 hB₀0
              refine ⟨0, (A₀.andSize + B₀.andSize + 1 + 1) / 2, ⟨a, W, hdim, hconst0⟩, ?_⟩
              set sG : ℕ := A₀.andSize + B₀.andSize + 1
              have hq : 2 * ((sG + 1) / 2) ≤ sG + 1 := Nat.mul_div_le (sG + 1) 2
              have hqR : (2 : ℝ) * (((sG + 1) / 2 : ℕ) : ℝ) ≤ (sG : ℝ) + 1 := by exact_mod_cast hq
              have h1_le : (1 : ℝ) ≤ (1 / (M₀ : ℝ)) * (sG : ℝ) := by
                have : (M₀ : ℝ) ≤ (sG : ℝ) := by exact_mod_cast hsG_big
                rw [one_div_mul_eq_div, one_le_div hM₀_posR]; exact this
              have hhalf_le : (1 / 2 : ℝ) + 1 / (M₀ : ℝ) ≤ (rSeq M₀ θ (d₀ + 2) : ℝ) := by
                have hq1 : 1 / 2 + 1 / (M₀ : ℚ) ≤ rSeq M₀ θ (d₀ + 2) := by
                  rw [← hhalf]; linarith [h1M_le_ηM, hμ_le_rd]
                have h := (Rat.cast_le (K := ℝ)).mpr hq1; simpa using h
              have hbad_nn : (0 : ℝ) ≤ (badCount M₀ θ (d₀ + 2) (.mul A₀ B₀) : ℝ) := Nat.cast_nonneg _
              have hsG_nn : (0 : ℝ) ≤ (sG : ℝ) := Nat.cast_nonneg _
              nlinarith
            · -- Stop-When-`A`-Becomes-`1` Loop on `(A, B)` ordered with `A.andSize ≤ B.andSize`!
              let A := if A₀.andSize ≤ B₀.andSize then A₀ else B₀
              let B := if A₀.andSize ≤ B₀.andSize then B₀ else A₀
              have hAB_le : A.andSize ≤ B.andSize := by dsimp only [A, B]; split_ifs <;> omega
              have hAB_sum : A.andSize + B.andSize + 1 = A₀.andSize + B₀.andSize + 1 := by
                dsimp only [A, B]; split_ifs <;> omega
              have hAB_eval : ∀ x, A.eval x * B.eval x = A₀.eval x * B₀.eval x := fun x => by
                dsimp only [A, B]; split_ifs <;> ring
              have hA0 : ∃ x, A.eval x = 0 := by dsimp only [A]; split_ifs <;> assumption
              have hbad_eq : badCount M₀ θ (d₀ + 1) A + badCount M₀ θ (d₀ + 1) B =
                  badCount M₀ θ (d₀ + 2) (.mul A₀ B₀) := by
                have hnb : ¬ ((min A₀.andSize B₀.andSize + 1 : ℕ) : ℚ) ≤
                    θ * ((A₀.andSize + B₀.andSize + 1 : ℕ) : ℚ) := not_le_of_gt hG_bal
                simp only [badCount, show ¬ A₀.andSize + B₀.andSize + 1 < M₀ by omega, hnb, ↓reduceIte]
                dsimp only [A, B]; split_ifs <;> omega
              let flA := SharedMultFormula.flattenXor A
              let act₀ := flA.2.2.map fun p => (p.1, p.2, 0)
              have hact₀_sz : sumActiveSize act₀ = A.andSize := by
                dsimp only [act₀]; rw [sumActiveSize_map_dep, SharedMultFormula.flattenXor_andSize]
              have hact₀_bad : sumActiveBad M₀ θ (d₀ + 1) act₀ = badCount M₀ θ (d₀ + 1) A := by
                dsimp only [act₀]; rw [sumActiveBad_map_dep, Nat.sub_zero, badCount_flattenXor]
              have hact₀_eval : ∀ x, evalActive flA.1 flA.2.1 act₀ x = A.eval x := by
                intro x
                have h1 := evalActive_map_dep_append flA.1 (0 : _ →ₗ[F2] F2) flA.2.1 0 flA.2.2 0 [] x
                dsimp only [act₀]
                have hmap : ((flA.2.2.map fun p => (p.1, p.2, 0)).map fun t => t.1.eval x * t.2.1.eval x).sum =
                    SharedMultFormula.evalPairList flA.2.2 x := by
                  induction flA.2.2 with
                  | nil => rfl
                  | cons p ps ihp => simp only [List.map_cons, List.sum_cons, SharedMultFormula.evalPairList] at ihp ⊢; rw [ihp]
                simp only [evalActive, hmap]
                exact SharedMultFormula.flattenXor_eval A x
              have hI2_0 : ∀ t ∈ act₀, t.2.2 ≤ K ∧
                  ((t.1.andSize + t.2.1.andSize + 1 : ℕ) : ℝ) ≤ ((1 - θ : ℚ) : ℝ) ^ t.2.2 * (A.andSize : ℝ) := by
                intro t ht
                rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
                refine ⟨Nat.zero_le K, ?_⟩
                simp only [pow_zero, one_mul]
                have hp_le : p.1.andSize + p.2.andSize + 1 ≤ A.andSize := by
                  rcases List.append_of_mem hp with ⟨pref, suff, hsp⟩
                  have hfl := SharedMultFormula.flattenXor_andSize A
                  rw [hsp, SharedMultFormula.sumPairSize_append] at hfl
                  change SharedMultFormula.sumPairSize pref +
                    (p.1.andSize + p.2.andSize + 1 + SharedMultFormula.sumPairSize suff) = A.andSize at hfl
                  omega
                exact_mod_cast hp_le
              obtain ⟨b, c_rem, hres, hbd⟩ := stop_when_A_becomes_one_loop
                hθ_pos hθ_lt hM₀ hK_pos hK_le hR'_lt hAB_sum hAB_le hsG_big
                (fun d_sub hd_sub {_} _ _ _ H => ih d_sub hd_sub H)
                A.andSize flA.1 flA.2.1 act₀ B 0 0
                (by rw [hact₀_sz]) (by rw [hact₀_sz]) rfl le_rfl
                (by rcases hA0 with ⟨x, hx⟩; exact ⟨x, (hact₀_eval x).trans hx⟩)
                hI2_0 (by rw [zero_add, hact₀_bad])
                (by rw [hact₀_sz, Nat.sub_self]; simp)
              refine ⟨b, c_rem, hasConstRestriction_congr (fun x => by
                rw [hact₀_eval x, hAB_eval x]; rfl) hres, ?_⟩
              rw [zero_add, ← hμ_eq] at hbd
              have hle_rd : ((μd + ηM : ℚ) : ℝ) ≤ (rSeq M₀ θ (d₀ + 2) : ℝ) := by
                exact_mod_cast hμ_le_rd
              have hsG_nn : (0 : ℝ) ≤ ((A₀.andSize + B₀.andSize + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
              have hbadR : (badCount M₀ θ (d₀ + 1) A : ℝ) + (badCount M₀ θ (d₀ + 1) B : ℝ) =
                  (badCount M₀ θ (d₀ + 2) (.mul A₀ B₀) : ℝ) := by exact_mod_cast hbad_eq
              nlinarith)
          F.andSize fl.1 fl.2.1 fl.2.2 (by rw [SharedMultFormula.flattenXor_andSize])
        rw [SharedMultFormula.flattenXor_andSize, badCount_flattenXor] at hbd
        exact ⟨b, c, hasConstRestriction_congr (SharedMultFormula.flattenXor_eval F) hconst, hbd⟩

/-! ### Closed-Form Block Contraction (`block_contraction_lemma` & `rSeq_le_two_theta_explicit`) -/

private lemma one_sub_pow_mul_one_add_le_one {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ < 1) (m : ℕ) :
    (1 - θ) ^ m * (1 + (m : ℚ) * θ) ≤ 1 := by
  have h1m : 0 ≤ 1 - θ := by linarith
  have h1p : 0 ≤ 1 + θ := by linarith
  have hbern : 1 + (m : ℚ) * θ ≤ (1 + θ) ^ m := by
    induction m with
    | zero => simp
    | succ m' ihm =>
      rw [pow_succ]
      push_cast
      have hm_nn : (0 : ℚ) ≤ (m' : ℚ) := Nat.cast_nonneg m'
      have hmul : (1 + (m' : ℚ) * θ) * (1 + θ) ≤ (1 + θ) ^ m' * (1 + θ) :=
        mul_le_mul_of_nonneg_right ihm h1p
      have hsq : 0 ≤ (m' : ℚ) * θ * θ := mul_nonneg (mul_nonneg hm_nn h0) h0
      have hring : (1 + (m' : ℚ) * θ) * (1 + θ) =
          1 + ((m' : ℚ) + 1) * θ + (m' : ℚ) * θ * θ := by ring
      linarith only [hmul, hring, hsq]
  have hprod : (1 - θ) ^ m * (1 + θ) ^ m ≤ 1 := by
    rw [← mul_pow]
    have hsq : (1 - θ) * (1 + θ) ≤ 1 := by nlinarith
    have hsq_nn : 0 ≤ (1 - θ) * (1 + θ) := mul_nonneg h1m h1p
    exact pow_le_one₀ hsq_nn hsq
  exact le_trans (mul_le_mul_of_nonneg_left hbern (pow_nonneg h1m m)) hprod

private lemma one_sub_pow_le_half {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ < 1) {m : ℕ}
    (hm : 1 ≤ (m : ℚ) * θ) : (1 - θ) ^ m ≤ 1 / 2 := by
  have h := one_sub_pow_mul_one_add_le_one h0 h1 m
  have hnn : 0 ≤ (1 - θ) ^ m := pow_nonneg (by linarith) m
  nlinarith

private lemma one_sub_pow_mul_le_half_pow {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ < 1) {m : ℕ}
    (hm : 1 ≤ (m : ℚ) * θ) (k : ℕ) : (1 - θ) ^ (k * m) ≤ (1 / 2 : ℚ) ^ k := by
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (by linarith) m) (one_sub_pow_le_half h0 h1 hm) k

private lemma one_sub_pow_le_lin_contraction {θ R : ℚ} (h0 : 0 ≤ θ) (h1 : θ < 1)
    (hR0 : 0 ≤ R) (hR_hi : R ≤ 11 / 20) {t : ℕ} (ht : R / 4 ≤ (t : ℚ) * θ) :
    (1 - θ) ^ t ≤ 1 - (21 / 100 : ℚ) * R := by
  have h := one_sub_pow_mul_one_add_le_one h0 h1 t
  have hnn : 0 ≤ (1 - θ) ^ t := pow_nonneg (by linarith) t
  have hprod : (1 - θ) ^ t * (1 + R / 4) ≤ 1 := by nlinarith only [h, hnn, ht]
  have hlow : 1 ≤ (1 - (21 / 100 : ℚ) * R) * (1 + R / 4) := by nlinarith only [hR0, hR_hi]
  have hpos : 0 < 1 + R / 4 := by linarith only [hR0]
  nlinarith only [hprod, hlow, hpos]

/-- Exact rational corner contraction: for ALL `0 < θ ≤ 1/4`, `2 * θ ≤ R ≤ 11/20`,
`0 ≤ η ≤ R^2 / 100`, `0 ≤ j ≤ R / 4`, `0 ≤ rPrev ≤ R`:
`exactStepMu (R + η) rPrev θ j + η ≤ R * (1 - R / 5)`. -/
private lemma exactStepMu_contraction_rat {θ R η j rPrev : ℚ}
    (hθ_pos : 0 < θ) (h2θ_le : 2 * θ ≤ R) (hR_hi : R ≤ 11 / 20)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ R ^ 2 / 100)
    (hj_nn : 0 ≤ j) (hj_le : j ≤ R / 4)
    (hr_nn : 0 ≤ rPrev) (hr_le : rPrev ≤ R) :
    exactStepMu (R + η) rPrev θ j + η ≤ R * (1 - R / 5) := by
  set R' : ℚ := R + η
  have hR_pos : 0 < R := by linarith
  have hR'_lt1 : R' < 1 := by dsimp only [R']; nlinarith
  have h2mR'_pos : 0 < 2 - R' := by linarith
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have h1mR2_pos : 0 < 1 - R / 2 := by linarith
  rw [← le_sub_iff_add_le]
  unfold exactStepMu
  simp only [max_le_iff]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- vC
    dsimp only [R']; nlinarith
  · -- vA0
    have h1 : (2 - 2 * R') / (2 - R') * rPrev ≤ (2 - 2 * R') / (2 - R') * R :=
      mul_le_mul_of_nonneg_left hr_le (div_nonneg (by linarith) (le_of_lt h2mR'_pos))
    have h2 : (2 - 2 * R') / (2 - R') * R + η ≤ R * (1 - R / 5) := by
      have hmul : ((2 - 2 * R') / (2 - R') * R + η) * (2 - R') =
          (2 - 2 * R') * R + η * (2 - R') := by
        have hne : 2 - R' ≠ 0 := ne_of_gt h2mR'_pos
        field_simp [hne]
      have hineq : (2 - 2 * R') * R + η * (2 - R') ≤ R * (1 - R / 5) * (2 - R') := by
        dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le]
      nlinarith only [hmul, hineq, h2mR'_pos]
    linarith only [h1, h2]
  · -- vAh
    have h1 : (1 - R') / (2 - R') * rPrev ≤ (1 - R') / (2 - R') * R :=
      mul_le_mul_of_nonneg_left hr_le (div_nonneg (by linarith) (le_of_lt h2mR'_pos))
    have h2 : R' / 2 + (1 - R') / (2 - R') * R + η ≤ R * (1 - R / 5) := by
      have hden : 0 < 2 * (2 - R') := by linarith
      have hmul : (R' / 2 + (1 - R') / (2 - R') * R + η) * (2 * (2 - R')) =
          (R' + 2 * η) * (2 - R') + 2 * (1 - R') * R := by
        have hne : 2 - R' ≠ 0 := ne_of_gt h2mR'_pos
        field_simp [hne]; ring
      have hineq : (R' + 2 * η) * (2 - R') + 2 * (1 - R') * R ≤
          R * (1 - R / 5) * (2 * (2 - R')) := by
        dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le]
      nlinarith only [hmul, hineq, hden]
    linarith only [h1, h2]
  · -- vU0
    have h1 : (1 - R') / (1 - θ) * rPrev ≤ (1 - R') / (1 - R / 2) * R := by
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
  · -- vUh
    have h1 : (1 - R') / (1 - θ) * rPrev / 2 ≤ (1 - R') / (1 - R / 2) * R / 2 := by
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
  · -- vB10
    dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le, hr_nn, hr_le]
  · -- vB1h
    have hR'_pos : 0 < R' := by dsimp only [R']; linarith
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
  · -- vB2
    dsimp only [R']; nlinarith only [hR_pos, hR_hi, hη_nn, hη_le, hj_nn, hj_le]

/-- **Lemma 1.4 (`block_contraction_lemma`):**
For `0 < θ ≤ 1/4`, `50 ≤ θ^4 * M₀` (so `ηM / θ ≤ (2θ)^2 / 100`), `R ∈ [2θ, 11/20]`,
`rSeq M₀ θ d₀ ≤ R`, `1 ≤ K` with `(1 - θ)^K ≤ R / 5`, and `t` with `R / 4 ≤ t * θ`,
after `Δd = K + t + 2` levels we get:

  `rSeq M₀ θ (d₀ + K + t + 2) ≤ max (2 * θ) (R * (1 - R / 5))`. -/
theorem block_contraction_lemma {M₀ d₀ K t : ℕ} {θ R : ℚ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 4)
    (hM₀ : 50 ≤ θ ^ 4 * (M₀ : ℚ))
    (h2θ_le : 2 * θ ≤ R) (hR_hi : R ≤ 11 / 20)
    (hr₀ : rSeq M₀ θ d₀ ≤ R)
    (hK_pos : 1 ≤ K) (hjump : (1 - θ) ^ K ≤ R / 5)
    (ht : R / 4 ≤ (t : ℚ) * θ) :
    rSeq M₀ θ (d₀ + K + t + 2) ≤ max (2 * θ) (R * (1 - R / 5)) := by
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  set target : ℚ := max (2 * θ) (R * (1 - R / 5))
  have hM₀_pos : (0 : ℚ) < (M₀ : ℚ) := by
    by_contra h; push Not at h
    have h4 : (0 : ℚ) < θ ^ 4 := pow_pos hθ_pos 4
    nlinarith
  have hη_pos : 0 < ηM := div_pos (by norm_num) (mul_pos hθ_pos hM₀_pos)
  have hη_div_θ : ηM / θ ≤ (2 * θ) ^ 2 / 100 := by
    dsimp only [ηM]
    rw [div_div, div_le_div_iff₀ (mul_pos (mul_pos hθ_pos hM₀_pos) hθ_pos) (by norm_num)]
    have : θ * (M₀ : ℚ) * θ * (2 * θ) ^ 2 = 4 * (θ ^ 4 * (M₀ : ℚ)) := by ring
    nlinarith
  have hη_le_div : ηM ≤ ηM / θ := by
    rw [le_div_iff₀ hθ_pos]; nlinarith
  have hmain : ∀ j : ℕ,
      rSeq M₀ θ (d₀ + K + 2 + j) ≤ max target ((1 - θ) ^ (j + 1) * R + ηM / θ) := by
    intro j
    induction j with
    | zero =>
      set R₀ := rSeq M₀ θ d₀
      by_cases hdone : R₀ ≤ target
      · exact le_trans (rSeq_antitone M₀ θ (by omega)) (le_trans hdone (le_max_left _ _))
      · push Not at hdone
        have h2θ_R₀ : 2 * θ ≤ R₀ := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hdone)
        have hR₀_gt : R * (1 - R / 5) < R₀ := lt_of_le_of_lt (le_max_right _ _) hdone
        have hR₀_hi : R₀ ≤ 11 / 20 := le_trans hr₀ hR_hi
        have hη_R₀ : ηM ≤ R₀ ^ 2 / 100 := by nlinarith [hη_le_div, hη_div_θ, h2θ_R₀, hθ_pos]
        have hj_R₀ : (1 - θ) ^ K ≤ R₀ / 4 := by nlinarith [hjump, hR₀_gt, hR_hi, h2θ_le, hθ_pos]
        have hrPrev_le : rSeq M₀ θ (d₀ + K + 1) ≤ R₀ := rSeq_antitone M₀ θ (by omega)
        have hrPrev_nn : 0 ≤ rSeq M₀ θ (d₀ + K + 1) :=
          le_trans (le_of_lt hθ_pos) (theta_le_rSeq (by linarith) _)
        have hR₀'_lt1 : R₀ + ηM < 1 := by nlinarith [hR₀_hi, hη_R₀]
        have hidx : d₀ + K + 2 + 0 = (d₀ + K) + 2 := by omega
        rw [hidx]
        have hcand := rSeq_add_two_le_of_cand M₀ θ (d := d₀ + K) (K := K) hK_pos (by omega)
          (by simpa [Nat.add_sub_cancel, R₀, ηM] using hR₀'_lt1)
        refine le_trans hcand (max_le (le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _)))
          (max_le ?_ ?_))
        · rw [Nat.add_sub_cancel]
          have hcon := exactStepMu_contraction_rat hθ_pos h2θ_R₀ hR₀_hi (le_of_lt hη_pos) hη_R₀
            (pow_nonneg (by linarith) K) hj_R₀ hrPrev_nn hrPrev_le
          have hmono : R₀ * (1 - R₀ / 5) ≤ R * (1 - R / 5) := by nlinarith [hr₀, hR_hi, h2θ_R₀]
          exact le_trans (by linarith [hcon, hmono]) (le_trans (le_max_right _ _) (le_max_left _ _))
        · have hd1 : (1 - θ) * rSeq M₀ θ (d₀ + K + 1) + ηM ≤ (1 - θ) ^ 1 * R + ηM / θ := by
            rw [pow_one]
            nlinarith [hrPrev_le, hr₀, hη_le_div, hθ_le]
          exact le_trans hd1 (le_max_right _ _)
    | succ j' ihj =>
      set Rj := rSeq M₀ θ (d₀ + (j' + 1))
      by_cases hdone : Rj ≤ target
      · exact le_trans (rSeq_antitone M₀ θ (by omega)) (le_trans hdone (le_max_left _ _))
      · push Not at hdone
        have hRj_le_R : Rj ≤ R := le_trans (rSeq_antitone M₀ θ (by omega)) hr₀
        have h2θ_Rj : 2 * θ ≤ Rj := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hdone)
        have hRj_gt : R * (1 - R / 5) < Rj := lt_of_le_of_lt (le_max_right _ _) hdone
        have hRj_hi : Rj ≤ 11 / 20 := le_trans hRj_le_R hR_hi
        have hη_Rj : ηM ≤ Rj ^ 2 / 100 := by nlinarith [hη_le_div, hη_div_θ, h2θ_Rj, hθ_pos]
        have hj_Rj : (1 - θ) ^ K ≤ Rj / 4 := by nlinarith [hjump, hRj_gt, hR_hi, h2θ_le, hθ_pos]
        have hrPrev_le : rSeq M₀ θ (d₀ + K + 2 + j') ≤ Rj := rSeq_antitone M₀ θ (by omega)
        have hrPrev_nn : 0 ≤ rSeq M₀ θ (d₀ + K + 2 + j') :=
          le_trans (le_of_lt hθ_pos) (theta_le_rSeq (by linarith) _)
        have hRj'_lt1 : Rj + ηM < 1 := by nlinarith [hRj_hi, hη_Rj]
        have hidx : d₀ + K + 2 + (j' + 1) = (d₀ + K + j' + 1) + 2 := by omega
        have hsub : d₀ + K + j' + 1 - K = d₀ + (j' + 1) := by omega
        have hidx1 : (d₀ + K + j' + 1) + 1 = d₀ + K + 2 + j' := by omega
        rw [hidx]
        have hcand := rSeq_add_two_le_of_cand M₀ θ (d := d₀ + K + j' + 1) (K := K) hK_pos (by omega)
          (by rw [hsub]; exact hRj'_lt1)
        rw [hsub, hidx1] at hcand
        refine le_trans hcand (max_le (le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _)))
          (max_le ?_ ?_))
        · have hcon := exactStepMu_contraction_rat hθ_pos h2θ_Rj hRj_hi (le_of_lt hη_pos) hη_Rj
            (pow_nonneg (by linarith) K) hj_Rj hrPrev_nn hrPrev_le
          have hmono : Rj * (1 - Rj / 5) ≤ R * (1 - R / 5) := by nlinarith [hRj_le_R, hR_hi, h2θ_Rj]
          exact le_trans (by linarith [hcon, hmono]) (le_trans (le_max_right _ _) (le_max_left _ _))
        · rcases le_max_iff.mp ihj with hle_t | hle_u
          · have hη_t : ηM ≤ θ * target := by
              have ht_ge : 2 * θ ≤ target := le_max_left _ _
              have h1 : ηM ≤ θ * ((2 * θ) ^ 2 / 100) := by
                have := mul_le_mul_of_nonneg_left hη_div_θ (le_of_lt hθ_pos)
                rwa [mul_div_cancel₀ _ (ne_of_gt hθ_pos)] at this
              nlinarith only [h1, ht_ge, hθ_pos, hθ_le]
            exact le_trans (by nlinarith only [hle_t, hη_t, hθ_le]) (le_max_left _ _)
          · have heq : (1 - θ) * ((1 - θ) ^ (j' + 1) * R + ηM / θ) + ηM =
                (1 - θ) ^ (j' + 2) * R + ηM / θ := by
              have hθne : θ ≠ 0 := ne_of_gt hθ_pos
              rw [pow_succ']
              field_simp [hθne]
              ring
            exact le_trans (by nlinarith only [hle_u, heq, hθ_le]) (le_max_right _ _)
  have hfin := hmain t
  have hidx_fin : d₀ + K + t + 2 = d₀ + K + 2 + t := by omega
  rw [hidx_fin]
  refine le_trans hfin (max_le le_rfl ?_)
  have hpow : (1 - θ) ^ (t + 1) ≤ (1 - θ) ^ t := by
    rw [pow_succ]
    have hnn : 0 ≤ (1 - θ) ^ t := pow_nonneg (by linarith) t
    nlinarith
  have hlin := one_sub_pow_le_lin_contraction (le_of_lt hθ_pos) (by linarith)
    (by linarith) hR_hi ht
  have hηR : ηM / θ ≤ R ^ 2 / 100 := by nlinarith [hη_div_θ, h2θ_le, hθ_pos]
  have hR_nn : 0 ≤ R := by linarith
  have hbound : (1 - θ) ^ (t + 1) * R + ηM / θ ≤ R * (1 - R / 5) := by
    nlinarith [hpow, hlin, hηR]
  exact le_trans hbound (le_max_right _ _)

/-- Explicit computable level count `stageD q j` for `j` halving stages starting from `1`. -/
def stageD (q : ℕ) : ℕ → ℕ
  | 0 => 7 * q + 3
  | j + 1 => stageD q j + (5 * 2 ^ (j + 2)) * ((j + 6) * q + 2)

lemma stageD_le (q j : ℕ) :
    stageD q j ≤ 7 * q + 3 + 20 * (2 ^ j - 1) * ((j + 5) * q + 2) := by
  induction j with
  | zero => simp [stageD]
  | succ j' ih =>
    simp only [stageD]
    have h2 : 5 * 2 ^ (j' + 2) = 20 * 2 ^ j' := by ring
    have hstep1 : 20 * (2 ^ j' - 1) * ((j' + 5) * q + 2) ≤
        20 * (2 ^ j' - 1) * ((j' + 6) * q + 2) := by
      gcongr; omega
    have hpow : 1 ≤ 2 ^ j' := Nat.one_le_two_pow
    have h2' : 2 ^ j' - 1 + 2 ^ j' = 2 ^ (j' + 1) - 1 := by
      rw [pow_succ]; omega
    rw [h2]
    calc stageD q j' + 20 * 2 ^ j' * ((j' + 6) * q + 2)
        ≤ 7 * q + 3 + 20 * (2 ^ j' - 1) * ((j' + 6) * q + 2) +
          20 * 2 ^ j' * ((j' + 6) * q + 2) := by omega
      _ = 7 * q + 3 + 20 * (2 ^ j' - 1 + 2 ^ j') * ((j' + 6) * q + 2) := by ring
      _ = 7 * q + 3 + 20 * (2 ^ (j' + 1) - 1) * ((j' + 6) * q + 2) := by rw [h2']

/-- Explicit computable `d_bound(θ) = O((1/θ²) log(1/θ))` certifying `rSeq (M₀ θ) θ (d_bound θ) ≤ 2 * θ`. -/
def dBoundOfQ (q : ℕ) : ℕ := stageD q (Nat.log 2 q)

lemma dBoundOfQ_le {q : ℕ} (hq : 4 ≤ q) :
    dBoundOfQ q ≤ 20 * (Nat.log 2 q + 6) * q ^ 2 := by
  unfold dBoundOfQ
  have h1 := stageD_le q (Nat.log 2 q)
  have h2 : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
  have h2sub : 2 ^ Nat.log 2 q - 1 ≤ q := by omega
  have hmul : 20 * (2 ^ Nat.log 2 q - 1) * ((Nat.log 2 q + 5) * q + 2) ≤
      20 * q * ((Nat.log 2 q + 5) * q + 2) := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 h2sub)
  have hq2 : 7 * q + 3 + 40 * q ≤ 20 * q ^ 2 := by nlinarith
  have hexp : 20 * q * ((Nat.log 2 q + 5) * q + 2) =
      20 * (Nat.log 2 q + 5) * q ^ 2 + 40 * q := by ring
  have hexp2 : 20 * (Nat.log 2 q + 6) * q ^ 2 =
      20 * (Nat.log 2 q + 5) * q ^ 2 + 20 * q ^ 2 := by ring
  linarith

/-- **Explicit Asymptotic Contraction (`rSeq_le_two_theta_explicit`):**
For EVERY rational `0 < θ ≤ 1 / 4`, letting `q := Nat.ceil (1 / θ)` (`4 ≤ q`), for EVERY
`M₀ : ℕ` with `50 * q ^ 4 ≤ M₀`, we have:

  `rSeq M₀ θ (dBoundOfQ q) ≤ 2 * θ`

with `dBoundOfQ q ≤ 20 * (Nat.log 2 q + 6) * q ^ 2 = O((1/θ²) log(1/θ))`! -/
theorem rSeq_le_two_theta_explicit {M₀ : ℕ} {θ : ℚ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 4)
    (hM₀ : 50 * (Nat.ceil (1 / θ)) ^ 4 ≤ M₀) :
    rSeq M₀ θ (dBoundOfQ (Nat.ceil (1 / θ))) ≤ 2 * θ := by
  set q : ℕ := Nat.ceil (1 / θ)
  have hq_ge_inv : 1 / θ ≤ (q : ℚ) := Nat.le_ceil (1 / θ)
  have hqθ : 1 ≤ (q : ℚ) * θ := by
    rwa [div_le_iff₀ hθ_pos] at hq_ge_inv
  have hq_ge4 : 4 ≤ q := by
    have h4 : (4 : ℚ) ≤ (q : ℚ) := by
      have : (4 : ℚ) ≤ 1 / θ := by rw [le_div_iff₀ hθ_pos]; linarith
      linarith
    exact_mod_cast h4
  have hM₀_θ : 50 ≤ θ ^ 4 * (M₀ : ℚ) := by
    have hq4 : 1 ≤ (q : ℚ) ^ 4 * θ ^ 4 := by
      rw [← mul_pow]; exact one_le_pow₀ hqθ
    have hM₀_q : (50 : ℚ) * (q : ℚ) ^ 4 ≤ (M₀ : ℚ) := by exact_mod_cast hM₀
    have h4_pos : (0 : ℚ) < θ ^ 4 := pow_pos hθ_pos 4
    nlinarith
  set ηM : ℚ := 2 / (θ * (M₀ : ℚ))
  have hM₀_pos : (0 : ℚ) < (M₀ : ℚ) := by
    have h50 : 0 < 50 * q ^ 4 := by positivity
    have hMpos : 0 < M₀ := by omega
    exact_mod_cast hMpos
  have hη_nn : 0 ≤ ηM := div_nonneg (by norm_num) (mul_pos hθ_pos hM₀_pos).le
  have hη_div_θ : ηM / θ ≤ (2 * θ) ^ 2 / 100 := by
    dsimp only [ηM]
    rw [div_div, div_le_div_iff₀ (mul_pos (mul_pos hθ_pos hM₀_pos) hθ_pos) (by norm_num)]
    have : θ * (M₀ : ℚ) * θ * (2 * θ) ^ 2 = 4 * (θ ^ 4 * (M₀ : ℚ)) := by ring
    nlinarith
  have hη_le_div : ηM ≤ ηM / θ := by rw [le_div_iff₀ hθ_pos]; nlinarith
  have hη_tiny : ηM / θ ≤ 1 / 400 := by nlinarith [hη_div_θ, hθ_le, hθ_pos]
  -- Warm-up Stage 0: `rSeq M₀ θ (1 + q) ≤ 11 / 20`!
  have hwarm0 : ∀ j : ℕ, rSeq M₀ θ (1 + j) ≤ max (11 / 20) ((1 - θ) ^ j + ηM / θ) := by
    intro j
    induction j with
    | zero =>
      simp only [add_zero, pow_zero]
      have h1 : rSeq M₀ θ 1 ≤ 1 := rSeq_le_one M₀ θ 1
      have hη_nn' : 0 ≤ ηM / θ := div_nonneg hη_nn hθ_pos.le
      exact le_trans (by linarith) (le_max_right _ _)
    | succ j' ihj =>
      have hidx : 1 + (j' + 1) = j' + 2 := by omega
      have hrprev : rSeq M₀ θ (j' + 1) = rSeq M₀ θ (1 + j') := by congr 1; omega
      rw [hidx]
      have hhalf := rSeq_add_two_le_half M₀ θ j'
      refine le_trans hhalf (max_le (le_trans (by linarith) (le_max_left _ _)) (max_le ?_ ?_))
      · exact le_trans (by linarith [hη_le_div, hη_tiny]) (le_max_left _ _)
      · rw [hrprev]
        rcases le_max_iff.mp ihj with hle11 | hleu
        · have hη_11 : ηM ≤ θ * (11 / 20) := by
            have := mul_le_mul_of_nonneg_left hη_tiny (le_of_lt hθ_pos)
            rw [mul_div_cancel₀ _ (ne_of_gt hθ_pos)] at this
            nlinarith
          exact le_trans (by nlinarith [hle11, hη_11, hθ_le]) (le_max_left _ _)
        · have heq : (1 - θ) * ((1 - θ) ^ j' + ηM / θ) + ηM = (1 - θ) ^ (j' + 1) + ηM / θ := by
            have hθne : θ ≠ 0 := ne_of_gt hθ_pos
            rw [pow_succ']; field_simp; ring
          exact le_trans (by nlinarith [hleu, heq, hθ_le]) (le_max_right _ _)
  have hr_warm0 : rSeq M₀ θ (1 + q) ≤ 11 / 20 := by
    have h1 := hwarm0 q
    have h2 : (1 - θ) ^ q ≤ 1 / 2 := one_sub_pow_le_half (le_of_lt hθ_pos) (by linarith) hqθ
    exact le_trans h1 (max_le le_rfl (by linarith))
  -- Warm-up Stage 1 (`j = 0`): `rSeq M₀ θ (stageD q 0) ≤ max (2 * θ) (1 / 2)`!
  have hstage0 : rSeq M₀ θ (stageD q 0) ≤ max (2 * θ) (1 / 2) := by
    have hidx : stageD q 0 = (1 + q) + 5 * q + q + 2 := by simp [stageD]; omega
    rw [hidx]
    have hcon := block_contraction_lemma (d₀ := 1 + q) (K := 5 * q) (t := q) (R := 11 / 20)
      hθ_pos hθ_le hM₀_θ (by linarith) le_rfl hr_warm0 (by omega)
      (le_trans (one_sub_pow_mul_le_half_pow (le_of_lt hθ_pos) (by linarith) hqθ 5) (by norm_num))
      (by linarith)
    exact le_trans hcon (max_le (le_max_left _ _) (le_trans (by norm_num) (le_max_right _ _)))
  -- Halving induction: for all `j : ℕ`, `rSeq M₀ θ (stageD q j) ≤ max (2 * θ) (1 / 2^(j+1))`!
  have hstage : ∀ j : ℕ, rSeq M₀ θ (stageD q j) ≤ max (2 * θ) (1 / (2 : ℚ) ^ (j + 1)) := by
    intro j
    induction j with
    | zero => simpa using hstage0
    | succ j' ihj =>
      set tgt : ℚ := max (2 * θ) (1 / (2 : ℚ) ^ (j' + 2))
      set stepLen : ℕ := (j' + 6) * q + 2
      have hinner : ∀ k : ℕ,
          rSeq M₀ θ (stageD q j' + k * stepLen) ≤
            max tgt (1 / (2 : ℚ) ^ (j' + 1) - (k : ℚ) / (5 * (2 : ℚ) ^ (2 * j' + 4))) := by
        intro k
        induction k with
        | zero =>
          simp only [zero_mul, add_zero, Nat.cast_zero, zero_div, sub_zero]
          exact le_trans ihj (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
        | succ k' ihk =>
          set rk := rSeq M₀ θ (stageD q j' + k' * stepLen)
          by_cases hdone : rk ≤ tgt
          · have hle_idx : stageD q j' + k' * stepLen ≤ stageD q j' + (k' + 1) * stepLen :=
              Nat.add_le_add_left (Nat.mul_le_mul_right stepLen (Nat.le_succ k')) _
            exact le_trans (rSeq_antitone M₀ θ hle_idx) (le_trans hdone (le_max_left _ _))
          · push Not at hdone
            have hrk_gt_2θ : 2 * θ ≤ rk := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hdone)
            have hrk_gt_half : 1 / (2 : ℚ) ^ (j' + 2) ≤ rk :=
              le_of_lt (lt_of_le_of_lt (le_max_right _ _) hdone)
            have hrk_le_lin : rk ≤ 1 / (2 : ℚ) ^ (j' + 1) - (k' : ℚ) / (5 * (2 : ℚ) ^ (2 * j' + 4)) :=
              (le_max_iff.mp ihk).resolve_left (not_le_of_gt hdone)
            have hrk_hi : rk ≤ 11 / 20 := by
              have hpow : (2 : ℚ) ≤ (2 : ℚ) ^ (j' + 1) := by
                have : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ (j' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
                simpa using this
              have h1 : 1 / (2 : ℚ) ^ (j' + 1) ≤ 1 / 2 :=
                one_div_le_one_div_of_le (by norm_num) hpow
              have hk_nn : 0 ≤ (k' : ℚ) / (5 * (2 : ℚ) ^ (2 * j' + 4)) := by positivity
              linarith
            have hjump_j : (1 - θ) ^ ((j' + 5) * q) ≤ rk / 5 := by
              have h1 := one_sub_pow_mul_le_half_pow (le_of_lt hθ_pos) (by linarith) hqθ (j' + 5)
              have h2 : (1 / 2 : ℚ) ^ (j' + 5) = (1 / (2 : ℚ) ^ (j' + 2)) / 8 := by
                rw [one_div_pow]
                have hp : (2 : ℚ) ^ (j' + 5) = (2 : ℚ) ^ (j' + 2) * 8 := by ring
                rw [hp, div_div]
              have h3 : (1 / (2 : ℚ) ^ (j' + 2)) / 8 ≤ rk / 5 := by
                have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (j' + 2) := by positivity
                linarith
              linarith
            have hidx_k : stageD q j' + (k' + 1) * stepLen =
                (stageD q j' + k' * stepLen) + (j' + 5) * q + q + 2 := by
              dsimp only [stepLen]; ring
            rw [hidx_k]
            have hcon := block_contraction_lemma (d₀ := stageD q j' + k' * stepLen)
              (K := (j' + 5) * q) (t := q) (R := rk)
              hθ_pos hθ_le hM₀_θ hrk_gt_2θ hrk_hi le_rfl (by nlinarith) hjump_j (by linarith)
            refine le_trans hcon (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
            have hsq : (1 / (2 : ℚ) ^ (j' + 2)) ^ 2 / 5 ≤ rk ^ 2 / 5 := by
              have hpos : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (j' + 2) := by positivity
              nlinarith
            have hsq_eq : (1 / (2 : ℚ) ^ (j' + 2)) ^ 2 / 5 = 1 / (5 * (2 : ℚ) ^ (2 * j' + 4)) := by
              rw [one_div_pow, div_div]
              congr 1; ring
            have hstep_sub : rk * (1 - rk / 5) ≤
                1 / (2 : ℚ) ^ (j' + 1) - ((k' + 1 : ℕ) : ℚ) / (5 * (2 : ℚ) ^ (2 * j' + 4)) := by
              have hlin : rk * (1 - rk / 5) = rk - rk ^ 2 / 5 := by ring
              have hadd : ((k' + 1 : ℕ) : ℚ) / (5 * (2 : ℚ) ^ (2 * j' + 4)) =
                  (k' : ℚ) / (5 * (2 : ℚ) ^ (2 * j' + 4)) + 1 / (5 * (2 : ℚ) ^ (2 * j' + 4)) := by
                push_cast; ring
              linarith
            exact le_trans hstep_sub (le_max_right _ _)
      have hfin := hinner (5 * 2 ^ (j' + 2))
      have heq_sub : 1 / (2 : ℚ) ^ (j' + 1) -
          ((5 * 2 ^ (j' + 2) : ℕ) : ℚ) / (5 * (2 : ℚ) ^ (2 * j' + 4)) =
          1 / (2 : ℚ) ^ (j' + 2) := by
        have hpos : (2 : ℚ) ^ (j' + 2) ≠ 0 := by positivity
        have hp1 : (2 : ℚ) ^ (j' + 2) = 2 * (2 : ℚ) ^ (j' + 1) := by ring
        have hp2 : (2 : ℚ) ^ (2 * j' + 4) = ((2 : ℚ) ^ (j' + 2)) ^ 2 := by ring
        push_cast
        rw [hp2]
        field_simp
        rw [hp1]; ring
      change rSeq M₀ θ (stageD q j' + (5 * 2 ^ (j' + 2)) * stepLen) ≤ tgt
      rw [heq_sub] at hfin
      exact le_trans hfin (max_le le_rfl (le_max_right _ _))
  -- Plug in `j = Nat.log 2 q`: since `q < 2^(Nat.log 2 q + 1)`, `1 / 2^(j+1) < 1 / q ≤ θ < 2 * θ`!
  have hfin := hstage (Nat.log 2 q)
  have hlt_pow : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by omega) q
  have hlt_powQ : (q : ℚ) < (2 : ℚ) ^ (Nat.log 2 q + 1) := by exact_mod_cast hlt_pow
  have h1_le_2θ : 1 / (2 : ℚ) ^ (Nat.log 2 q + 1) ≤ 2 * θ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hqθ, hlt_powQ, hθ_pos]
  exact le_trans hfin (max_le le_rfl h1_le_2θ)

end Part2B_TheoremAAndBlockContraction

/-! ============================================================================
    PART 3: STATIC-TREE TRACKING (`TrackedFormula` + `phi`), PHASE `t.1` / `t.2`,
            AND THEOREM B (`universal_sublinear_deg_codim`)
    ============================================================================ -/

section Part3A_PhaseT1AndCleanup

universe u

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- Pull an `OpenFormula X` back along a linear map `φ : Y →ₗ[F2] X`. -/
def OpenFormula.mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) : OpenFormula X → OpenFormula Y
  | .aff L c => .aff (L.comp φ) c
  | .xor A B => .xor (A.mapLin φ) (B.mapLin φ)
  | .mul tag A B => .mul tag (A.mapLin φ) (B.mapLin φ)

private lemma OpenFormula.mapLin_toShared {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin φ).toShared = F.toShared.restrictAffine 0 φ := by
  induction F with
  | aff L c =>
    simp [OpenFormula.mapLin, OpenFormula.toShared, SharedMultFormula.restrictAffine]
  | xor _ _ ih₁ ih₂ =>
    simp [OpenFormula.mapLin, OpenFormula.toShared, SharedMultFormula.restrictAffine, ih₁, ih₂]
  | mul _ _ _ ih₁ ih₂ =>
    simp [OpenFormula.mapLin, OpenFormula.toShared, SharedMultFormula.restrictAffine, ih₁, ih₂]

@[simp] private lemma OpenFormula.mapLin_eval {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (F : OpenFormula X) (y : Y) :
    (F.mapLin φ).eval y = F.eval (φ y) := by
  simp [OpenFormula.eval, OpenFormula.mapLin_toShared, SharedMultFormula.restrictAffine_eval]

@[simp] private lemma OpenFormula.mapLin_andSize {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin φ).andSize = F.andSize := by
  simp [OpenFormula.andSize, OpenFormula.mapLin_toShared, SharedMultFormula.restrictAffine_andSize]

@[simp] private lemma OpenFormula.mapLin_openDepth {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin φ).openDepth = F.openDepth := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [OpenFormula.mapLin, OpenFormula.openDepth, ih₁, ih₂]
  | mul tag _ _ ih₁ ih₂ =>
    cases tag <;> simp [OpenFormula.mapLin, OpenFormula.openDepth, ih₁, ih₂]

@[simp] private lemma OpenFormula.mapLin_sumBigUnmarked {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (M₀ : ℕ) (φ : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin φ).sumBigUnmarked M₀ = F.sumBigUnmarked M₀ := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [OpenFormula.mapLin, OpenFormula.sumBigUnmarked, ih₁, ih₂]
  | mul tag _ _ ih₁ ih₂ =>
    cases tag <;> simp [OpenFormula.mapLin, OpenFormula.sumBigUnmarked, ih₁, ih₂]

private lemma OpenFormula.mapLin_noOpened {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin φ).NoOpened ↔ F.NoOpened := by
  induction F with
  | aff _ _ => simp [OpenFormula.mapLin, OpenFormula.NoOpened]
  | xor _ _ ih₁ ih₂ => simp [OpenFormula.mapLin, OpenFormula.NoOpened, ih₁, ih₂]
  | mul tag _ _ ih₁ ih₂ =>
    cases tag <;> simp [OpenFormula.mapLin, OpenFormula.NoOpened, ih₁, ih₂]

private lemma OpenFormula.mapLin_noOpenedInsideNone {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (F : OpenFormula X) :
    (F.mapLin φ).NoOpenedInsideNone ↔ F.NoOpenedInsideNone := by
  induction F with
  | aff _ _ => simp [OpenFormula.mapLin, OpenFormula.NoOpenedInsideNone]
  | xor _ _ ih₁ ih₂ => simp [OpenFormula.mapLin, OpenFormula.NoOpenedInsideNone, ih₁, ih₂]
  | mul tag _ _ ih₁ ih₂ =>
    cases tag <;> simp [OpenFormula.mapLin, OpenFormula.NoOpenedInsideNone,
      OpenFormula.mapLin_noOpened, ih₁, ih₂]

private lemma OpenFormula.mapLin_allNonDeg_of_surj {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] {φ : Y →ₗ[F2] X} (hsurj : Function.Surjective φ)
    {F : OpenFormula X} (hF : F.AllNonDeg) : (F.mapLin φ).AllNonDeg := by
  induction F with
  | aff _ _ => trivial
  | xor A B ihA ihB => exact ⟨ihA hF.1, ihB hF.2⟩
  | mul tag A B ihA ihB =>
    refine ⟨ihA hF.1, ihB hF.2.1, ?_, ?_, ?_⟩
    · rcases hF.2.2.1 with ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
      rcases hsurj x₀ with ⟨y₀, rfl⟩
      rcases hsurj x₁ with ⟨y₁, rfl⟩
      exact ⟨⟨y₀, by rw [OpenFormula.mapLin_eval]; exact hx₀⟩,
        ⟨y₁, by rw [OpenFormula.mapLin_eval]; exact hx₁⟩⟩
    · rcases hF.2.2.2.1 with ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
      rcases hsurj x₀ with ⟨y₀, rfl⟩
      rcases hsurj x₁ with ⟨y₁, rfl⟩
      exact ⟨⟨y₀, by rw [OpenFormula.mapLin_eval]; exact hx₀⟩,
        ⟨y₁, by rw [OpenFormula.mapLin_eval]; exact hx₁⟩⟩
    · rcases hF.2.2.2.2 with ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
      rcases hsurj x₀ with ⟨y₀, rfl⟩
      rcases hsurj x₁ with ⟨y₁, rfl⟩
      exact ⟨⟨y₀, by dsimp only; rw [OpenFormula.mapLin_eval, OpenFormula.mapLin_eval]; exact hx₀⟩,
        ⟨y₁, by dsimp only; rw [OpenFormula.mapLin_eval, OpenFormula.mapLin_eval]; exact hx₁⟩⟩

/-- Predicate holding on every maximal `.none` gate `(.mul .none A B)` of an `OpenFormula U`. -/
def OpenFormula.AllMaxNone (Pred : OpenFormula U → OpenFormula U → Prop) : OpenFormula U → Prop
  | .aff _ _ => True
  | .xor A B => A.AllMaxNone Pred ∧ B.AllMaxNone Pred
  | .mul .opened A B => A.AllMaxNone Pred ∧ B.AllMaxNone Pred
  | .mul .none A B => Pred A B

private lemma exists_ctx_maxNone_of_not_all
    {Pred : OpenFormula U → OpenFormula U → Prop} {F : OpenFormula U}
    (hnot : ¬ F.AllMaxNone Pred) :
    ∃ (C : OpenCtx U) (A B : OpenFormula U),
      C.OnlyOpenedAbove ∧ F = C.plug (.mul .none A B) ∧ ¬ Pred A B := by
  induction F with
  | aff _ _ => exact False.elim (hnot trivial)
  | xor A B ihA ihB =>
    by_cases hA : A.AllMaxNone Pred
    · have hB : ¬ B.AllMaxNone Pred := fun hB => hnot ⟨hA, hB⟩
      rcases ihB hB with ⟨C, X, Y, hC, rfl, hP⟩
      exact ⟨.xorR A C, X, Y, hC, rfl, hP⟩
    · rcases ihA hA with ⟨C, X, Y, hC, rfl, hP⟩
      exact ⟨.xorL C B, X, Y, hC, rfl, hP⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      exact ⟨.hole, A, B, trivial, rfl, hnot⟩
    | opened =>
      by_cases hA : A.AllMaxNone Pred
      · have hB : ¬ B.AllMaxNone Pred := fun hB => hnot ⟨hA, hB⟩
        rcases ihB hB with ⟨C, X, Y, hC, rfl, hP⟩
        exact ⟨.mulR .opened A C, X, Y, hC, rfl, hP⟩
      · rcases ihA hA with ⟨C, X, Y, hC, rfl, hP⟩
        exact ⟨.mulL .opened C B, X, Y, hC, rfl, hP⟩

/-- Quiescence predicate at the end of Phase `t.1`: every maximal big `.none` gate is BOTH
`θ`-balanced AND non-hardcore (`bad_d > ε * s`). -/
def PhaseT1Quiescent (M₀ d : ℕ) (θ θ_open ε : ℚ) (F : OpenFormula U) : Prop :=
  F.AllMaxNone (fun A B =>
    let s := A.andSize + B.andSize + 1
    M₀ ≤ s →
      θ * (s : ℚ) < ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ∧
      ε * (s : ℚ) < (badCount M₀ θ_open d (.mul A.toShared B.toShared) : ℚ))

private lemma phaseT1Quiescent_mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] {M₀ d : ℕ} {θ θ_open ε : ℚ}
    (φ : Y →ₗ[F2] X) {F : OpenFormula X} (hF : PhaseT1Quiescent M₀ d θ θ_open ε F) :
    PhaseT1Quiescent M₀ d θ θ_open ε (F.mapLin φ) := by
  induction F with
  | aff _ _ => trivial
  | xor A B ihA ihB => exact ⟨ihA hF.1, ihB hF.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA hF.1, ihB hF.2⟩
    | none =>
      intro hbig
      simp only [OpenFormula.mapLin_andSize] at hbig ⊢
      rw [OpenFormula.mapLin_toShared, OpenFormula.mapLin_toShared]
      have hbc : badCount M₀ θ_open d (SharedMultFormula.mul (A.toShared.restrictAffine 0 φ)
          (B.toShared.restrictAffine 0 φ)) =
          badCount M₀ θ_open d (.mul A.toShared B.toShared) := by
        change badCount M₀ θ_open d ((SharedMultFormula.mul A.toShared B.toShared).restrictAffine 0 φ) = _
        exact badCount_restrictAffine M₀ θ_open 0 φ d (.mul A.toShared B.toShared)
      rw [hbc]
      exact hF hbig

/-- **Phase `t.1` Quiescence Engine:**
Simplifies constants and iteratively kills any maximal big `.none` gate that is either
`θ`-unbalanced (at cost `≤ θ * s`) or hardcore `bad_d ≤ ε * s` (via Theorem A at cost
`≤ (r_d + ε + 1/M₀) * s`), paying total codimension `≤ α_main * (F.andSize - F'.andSize)`. -/
private lemma phase_t1_quiescence
    {M₀ d : ℕ} {θ θ_open ε α_main : ℚ}
    (hθo_pos : 0 < θ_open) (hθo_lt : θ_open < 1 / 2) (hM₀ : 4 ≤ θ_open * (M₀ : ℚ))
    (hθ_le : θ ≤ α_main)
    (hα_budget : rSeq M₀ θ_open d + ε + 1 / (M₀ : ℚ) ≤ α_main)
    (hα_nn : 0 ≤ α_main) :
    ∀ (S_bound : ℕ)
      {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (F : OpenFormula V),
      F.andSize ≤ S_bound →
      F.NoOpenedInsideNone →
      ∃ (a : V) (W : Submodule F2 V) (c : ℕ) (F' : OpenFormula W),
        Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
        (∀ w : W, F'.eval w = F.eval (a + w.val)) ∧
        F'.NoOpenedInsideNone ∧
        F'.AllNonDeg ∧
        F'.openDepth ≤ F.openDepth ∧
        F'.andSize ≤ F.andSize ∧
        F'.sumBigUnmarked M₀ ≤ F.sumBigUnmarked M₀ ∧
        (c : ℝ) ≤ (α_main : ℝ) * ((F.andSize - F'.andSize : ℕ) : ℝ) ∧
        PhaseT1Quiescent M₀ d θ θ_open ε F' := by
  have hM₀_pos : 0 < M₀ := by
    by_contra h0; have hM0 : M₀ = 0 := by omega
    subst hM0; simp at hM₀; linarith
  have hM₀_posR : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have hα_nnR : (0 : ℝ) ≤ (α_main : ℝ) := by exact_mod_cast hα_nn
  intro S_bound
  induction S_bound using Nat.strongRecOn with
  | ind S_bound ih =>
    intro V _ _ _ F hS_bd hno
    let F₀ : OpenFormula V := F.simplifyConst
    have hF₀_eval : ∀ x : V, F₀.eval x = F.eval x := F.simplifyConst_eval
    have hF₀_sz : F₀.andSize ≤ F.andSize := F.simplifyConst_andSize_le
    have hF₀_no : F₀.NoOpenedInsideNone := F.simplifyConst_noOpenedInsideNone hno
    have hF₀_dep : F₀.openDepth ≤ F.openDepth := F.simplifyConst_openDepth_le hno
    have hF₀_sbu : F₀.sumBigUnmarked M₀ ≤ F.sumBigUnmarked M₀ := F.simplifyConst_sumBigUnmarked_le M₀ hno
    have hF₀_nd : F₀.AllNonDeg := F.simplifyConst_allNonDeg
    by_cases hq : PhaseT1Quiescent M₀ d θ θ_open ε F₀
    · let φ : (⊤ : Submodule F2 V) →ₗ[F2] V := (⊤ : Submodule F2 V).subtype
      have hφ_surj : Function.Surjective φ := fun x => ⟨⟨x, trivial⟩, rfl⟩
      refine ⟨0, ⊤, 0, F₀.mapLin φ, by rw [finrank_top, add_zero], fun w => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [OpenFormula.mapLin_eval, zero_add]; exact hF₀_eval w.val
      · rw [OpenFormula.mapLin_noOpenedInsideNone]; exact hF₀_no
      · exact OpenFormula.mapLin_allNonDeg_of_surj hφ_surj hF₀_nd
      · rw [OpenFormula.mapLin_openDepth]; exact hF₀_dep
      · rw [OpenFormula.mapLin_andSize]; exact hF₀_sz
      · rw [OpenFormula.mapLin_sumBigUnmarked]; exact hF₀_sbu
      · simp; positivity
      · exact phaseT1Quiescent_mapLin φ hq
    · rcases exists_ctx_maxNone_of_not_all hq with ⟨C, A, B, hC_open, hF₀_eq, hnotP⟩
      set P : OpenFormula V := .mul .none A B
      set sP : ℕ := A.andSize + B.andSize + 1
      have hPsz : P.andSize = sP := rfl
      have hP_big : M₀ ≤ sP := by
        by_contra hlt; exact hnotP (fun h => absurd h hlt)
      have hP_nd : P.AllNonDeg := by
        rw [hF₀_eq] at hF₀_nd
        exact OpenCtx.plug_allNonDeg_hole hC_open hF₀_nd
      have hkill : ∃ (b : F2) (Δc : ℕ), HasConstRestriction P.eval b Δc ∧
          (Δc : ℝ) ≤ (α_main : ℝ) * (sP : ℝ) := by
        by_cases hunb : ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * (sP : ℚ)
        · let sm : OpenFormula V := if A.andSize ≤ B.andSize then A else B
          have hsm_sz : sm.andSize = min A.andSize B.andSize := by
            dsimp only [sm]; split_ifs with h
            · exact (min_eq_left h).symm
            · exact (min_eq_right (le_of_not_ge h)).symm
          have hsm_att0 : ∃ x : V, sm.eval x = 0 := by
            dsimp only [sm]; split_ifs
            · exact hP_nd.2.2.1.1
            · exact hP_nd.2.2.2.1.1
          rcases shared_formula_hasConstRestriction sm.toShared hsm_att0 with ⟨a₁, W₁, hdim₁, hsm0⟩
          refine ⟨0, sm.andSize + 1, ⟨a₁, W₁, hdim₁, fun w => ?_⟩, ?_⟩
          · change A.eval (a₁ + w.val) * B.eval (a₁ + w.val) = 0
            have h0 : sm.eval (a₁ + w.val) = 0 := hsm0 w
            dsimp only [sm] at h0; split_ifs at h0
            · rw [h0, zero_mul]
            · rw [h0, mul_zero]
          · have h1 : ((sm.andSize + 1 : ℕ) : ℚ) ≤ θ * (sP : ℚ) := by rw [hsm_sz]; exact hunb
            have h2 : ((sm.andSize + 1 : ℕ) : ℚ) ≤ α_main * (sP : ℚ) :=
              le_trans h1 (mul_le_mul_of_nonneg_right hθ_le (Nat.cast_nonneg sP))
            exact_mod_cast h2
        · have hhard : (badCount M₀ θ_open d P.toShared : ℚ) ≤ ε * (sP : ℚ) := by
            by_contra hgt
            exact hnotP (fun _ => ⟨lt_of_not_ge hunb, lt_of_not_ge hgt⟩)
          obtain ⟨b, Δc, hres, hΔc_bd⟩ := depth_d_const_forcing hθo_pos hθo_lt hM₀ d P.toShared
          refine ⟨b, Δc, hres, ?_⟩
          have hP_toS_sz : P.toShared.andSize = sP := rfl
          rw [hP_toS_sz] at hΔc_bd
          have hhardR : (badCount M₀ θ_open d P.toShared : ℝ) ≤ (ε : ℝ) * (sP : ℝ) := by
            exact_mod_cast hhard
          have h1_le : (1 : ℝ) ≤ (1 / (M₀ : ℝ)) * (sP : ℝ) := by
            have hsP_ge : (M₀ : ℝ) ≤ (sP : ℝ) := by exact_mod_cast hP_big
            rw [one_div_mul_eq_div, one_le_div hM₀_posR]; exact hsP_ge
          have hbudR : (rSeq M₀ θ_open d : ℝ) + (ε : ℝ) + 1 / (M₀ : ℝ) ≤ (α_main : ℝ) := by
            have h := (Rat.cast_le (K := ℝ)).mpr hα_budget; simpa using h
          have hsP_nn : (0 : ℝ) ≤ (sP : ℝ) := Nat.cast_nonneg sP
          nlinarith only [hΔc_bd, hhardR, h1_le, hbudR, hsP_nn]
      rcases hkill with ⟨b, Δc, ⟨a₁, W₁, hdim₁, hP_const⟩, hΔc_le⟩
      let F₁ : OpenFormula W₁ := (C.plug (.aff 0 b)).restrictSub a₁ W₁
      have hF₁_sz_eq : F₁.andSize + sP = F₀.andSize := by
        dsimp only [F₁]
        rw [OpenFormula.restrictSub_andSize]
        have hsub := OpenCtx.plug_andSize_sub C (.aff 0 b) P
        rw [← hF₀_eq] at hsub
        simpa [OpenFormula.andSize_aff, hPsz] using hsub
      have hF₁_lt : F₁.andSize < S_bound := by omega
      have hF₁_eval : ∀ w : W₁, F₁.eval w = F.eval (a₁ + w.val) := by
        intro w
        dsimp only [F₁]
        rw [OpenFormula.restrictSub_eval, ← hF₀_eval, hF₀_eq]
        exact OpenCtx.plug_eval_congr C (by
          change (0 : V →ₗ[F2] F2) (a₁ + w.val) + b = P.eval (a₁ + w.val)
          rw [LinearMap.zero_apply, zero_add, hP_const w])
      have hF₁_no : F₁.NoOpenedInsideNone := by
        dsimp only [F₁]
        rw [hF₀_eq] at hF₀_no
        exact OpenFormula.restrictSub_noOpenedInsideNone a₁ W₁
          (OpenCtx.plug_noOpenedInsideNone_replace_aff hC_open hF₀_no b)
      have hF₁_dep : F₁.openDepth ≤ F.openDepth := by
        dsimp only [F₁]
        rw [OpenFormula.restrictSub_openDepth]
        have h1 := OpenCtx.plug_openDepth_replace_aff hC_open P b
        rw [← hF₀_eq] at h1
        exact le_trans h1 hF₀_dep
      have hF₁_sbu : F₁.sumBigUnmarked M₀ ≤ F.sumBigUnmarked M₀ := by
        dsimp only [F₁]
        rw [OpenFormula.restrictSub_sumBigUnmarked]
        have h1 := OpenCtx.plug_sumBigUnmarked_replace_aff (M₀ := M₀) hC_open P b
        rw [← hF₀_eq] at h1
        omega
      obtain ⟨a₂, W₂, c₂, F', hdim₂, hF'_eval, hF'_no, hF'_nd, hF'_dep, hF'_sz, hF'_sbu, hc₂_le, hF'_q⟩ :=
        ih F₁.andSize hF₁_lt F₁ le_rfl hF₁_no
      let e : W₂ ≃ₗ[F2] (W₂.map W₁.subtype : Submodule F2 V) :=
        Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      let W : Submodule F2 V := W₂.map W₁.subtype
      have hdimW : Module.finrank F2 V ≤ Module.finrank F2 W + (Δc + c₂) := by
        have h1 : Module.finrank F2 W = Module.finrank F2 W₂ :=
          Submodule.finrank_map_subtype_eq W₁ W₂
        change Module.finrank F2 V ≤ Module.finrank F2 W₁ + Δc at hdim₁
        omega
      let F_out : OpenFormula W := F'.mapLin e.symm.toLinearMap
      refine ⟨a₁ + a₂.val, W, Δc + c₂, F_out, hdimW, fun w => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [F_out]
        rw [OpenFormula.mapLin_eval, hF'_eval, hF₁_eval]
        have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
        have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
        have hpt : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
          rw [← hew, hval, Submodule.coe_add, add_assoc]
        change F.eval (a₁ + (a₂ + (e.symm w).val).val) = F.eval (a₁ + a₂.val + w.val)
        rw [hpt]
      · dsimp only [F_out]; rw [OpenFormula.mapLin_noOpenedInsideNone]; exact hF'_no
      · exact OpenFormula.mapLin_allNonDeg_of_surj e.symm.surjective hF'_nd
      · dsimp only [F_out]; rw [OpenFormula.mapLin_openDepth]; exact le_trans hF'_dep hF₁_dep
      · dsimp only [F_out]; rw [OpenFormula.mapLin_andSize]; omega
      · dsimp only [F_out]; rw [OpenFormula.mapLin_sumBigUnmarked]; exact le_trans hF'_sbu hF₁_sbu
      · dsimp only [F_out]; rw [OpenFormula.mapLin_andSize]
        have hdrop : sP + (F₁.andSize - F'.andSize) ≤ F.andSize - F'.andSize := by omega
        have hdropR : (sP : ℝ) + ((F₁.andSize - F'.andSize : ℕ) : ℝ) ≤
            ((F.andSize - F'.andSize : ℕ) : ℝ) := by exact_mod_cast hdrop
        rw [Nat.cast_add]
        nlinarith only [hΔc_le, hc₂_le, hdropR, hα_nnR]
      · exact phaseT1Quiescent_mapLin e.symm.toLinearMap hF'_q

/-- **Final Cleanup Engine:**
Given an `OpenFormula V` with `F.NoOpenedInsideNone` and `2 ≤ M₀`, kills EVERY remaining maximal
big `.none` gate `P` (size `≥ M₀`) by forcing `P` to a constant at cost `≤ P.andSize` (via
`shared_formula_hasConstRestriction` on the smaller child, paying `≤ min sA sB + 1 ≤ sP`!),
achieving `AllMaxUnmarkedLt M₀` at total codimension `≤ F.sumBigUnmarked M₀` without increasing
`openDepth`! -/
private lemma final_cleanup_big_unmarked {M₀ : ℕ} (hM₀ : 2 ≤ M₀) :
    ∀ (S_bound : ℕ)
      {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (F : OpenFormula V),
      F.andSize ≤ S_bound →
      F.NoOpenedInsideNone →
      ∃ (a : V) (W : Submodule F2 V) (c : ℕ) (F' : OpenFormula W),
        Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
        (∀ w : W, F'.eval w = F.eval (a + w.val)) ∧
        F'.openDepth ≤ F.openDepth ∧
        F'.AllMaxUnmarkedLt M₀ ∧
        c ≤ F.sumBigUnmarked M₀ := by
  intro S_bound
  induction S_bound using Nat.strongRecOn with
  | ind S_bound ih =>
    intro V _ _ _ F hS_bd hno
    let F₀ : OpenFormula V := F.simplifyConst
    have hF₀_eval : ∀ x : V, F₀.eval x = F.eval x := F.simplifyConst_eval
    have hF₀_sz : F₀.andSize ≤ F.andSize := F.simplifyConst_andSize_le
    have hF₀_no : F₀.NoOpenedInsideNone := F.simplifyConst_noOpenedInsideNone hno
    have hF₀_dep : F₀.openDepth ≤ F.openDepth := F.simplifyConst_openDepth_le hno
    have hF₀_sbu : F₀.sumBigUnmarked M₀ ≤ F.sumBigUnmarked M₀ := F.simplifyConst_sumBigUnmarked_le M₀ hno
    have hF₀_nd : F₀.AllNonDeg := F.simplifyConst_allNonDeg
    by_cases hall : F₀.AllMaxNone (fun A B => A.andSize + B.andSize + 1 < M₀)
    · have hsm : F₀.AllMaxUnmarkedLt M₀ := by
        have hgen : ∀ (G : OpenFormula V),
            G.AllMaxNone (fun A B => A.andSize + B.andSize + 1 < M₀) → G.AllMaxUnmarkedLt M₀ := by
          intro G hG
          induction G with
          | aff _ _ => trivial
          | xor _ _ ihA ihB => exact ⟨ihA hG.1, ihB hG.2⟩
          | mul tag _ _ ihA ihB =>
            cases tag with
            | none => exact hG
            | opened => exact ⟨ihA hG.1, ihB hG.2⟩
        exact hgen F₀ hall
      let φ : (⊤ : Submodule F2 V) →ₗ[F2] V := (⊤ : Submodule F2 V).subtype
      refine ⟨0, ⊤, 0, F₀.mapLin φ, by rw [finrank_top, add_zero], fun w => ?_, ?_, ?_, Nat.zero_le _⟩
      · rw [OpenFormula.mapLin_eval, zero_add]; exact hF₀_eval w.val
      · rw [OpenFormula.mapLin_openDepth]; exact hF₀_dep
      · rw [OpenFormula.allMaxUnmarkedLt_iff_sumBigUnmarked_eq_zero,
          OpenFormula.mapLin_sumBigUnmarked, ← OpenFormula.allMaxUnmarkedLt_iff_sumBigUnmarked_eq_zero]
        exact hsm
    · rcases exists_ctx_maxNone_of_not_all hall with ⟨C, A, B, hC_open, hF₀_eq, hnotlt⟩
      set P : OpenFormula V := .mul .none A B
      set sP : ℕ := A.andSize + B.andSize + 1
      have hP_big : M₀ ≤ sP := by omega
      have hP_nd : P.AllNonDeg := by
        rw [hF₀_eq] at hF₀_nd; exact OpenCtx.plug_allNonDeg_hole hC_open hF₀_nd
      -- Kill `P` by forcing `A ≡ 0` at cost `A.andSize + 1 ≤ sP`!
      rcases shared_formula_hasConstRestriction A.toShared hP_nd.2.2.1.1 with ⟨a₁, W₁, hdim₁, hA0⟩
      let F₁ : OpenFormula W₁ := (C.plug (.aff 0 0)).restrictSub a₁ W₁
      have hF₁_sz_eq : F₁.andSize + sP = F₀.andSize := by
        dsimp only [F₁]; rw [OpenFormula.restrictSub_andSize]
        have hsub := OpenCtx.plug_andSize_sub C (.aff 0 0) P
        rw [← hF₀_eq] at hsub
        simpa [OpenFormula.andSize_aff, P, sP] using hsub
      have hF₁_sbu_eq : F₁.sumBigUnmarked M₀ + sP = F₀.sumBigUnmarked M₀ := by
        dsimp only [F₁]; rw [OpenFormula.restrictSub_sumBigUnmarked]
        have h1 := OpenCtx.plug_sumBigUnmarked_replace_aff (M₀ := M₀) hC_open P 0
        rw [← hF₀_eq] at h1
        have hPsbu : P.sumBigUnmarked M₀ = sP := by
          simp only [P, OpenFormula.sumBigUnmarked, sP, hP_big, ↓reduceIte]
        rw [hPsbu] at h1; exact h1
      have hF₁_eval : ∀ w : W₁, F₁.eval w = F.eval (a₁ + w.val) := by
        intro w; dsimp only [F₁]
        rw [OpenFormula.restrictSub_eval, ← hF₀_eval, hF₀_eq]
        exact OpenCtx.plug_eval_congr C (by
          change (0 : V →ₗ[F2] F2) (a₁ + w.val) + 0 = A.eval (a₁ + w.val) * B.eval (a₁ + w.val)
          have ha : A.eval (a₁ + w.val) = 0 := hA0 w
          rw [LinearMap.zero_apply, add_zero, ha, zero_mul])
      have hF₁_no : F₁.NoOpenedInsideNone := by
        dsimp only [F₁]
        rw [hF₀_eq] at hF₀_no
        exact OpenFormula.restrictSub_noOpenedInsideNone a₁ W₁
          (OpenCtx.plug_noOpenedInsideNone_replace_aff hC_open hF₀_no 0)
      have hF₁_dep : F₁.openDepth ≤ F.openDepth := by
        dsimp only [F₁]; rw [OpenFormula.restrictSub_openDepth]
        have h1 := OpenCtx.plug_openDepth_replace_aff hC_open P 0
        rw [← hF₀_eq] at h1; exact le_trans h1 hF₀_dep
      obtain ⟨a₂, W₂, c₂, F', hdim₂, hF'_eval, hF'_dep, hF'_sm, hc₂_le⟩ :=
        ih F₁.andSize (by omega) F₁ le_rfl hF₁_no
      let e : W₂ ≃ₗ[F2] (W₂.map W₁.subtype : Submodule F2 V) :=
        Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      let W : Submodule F2 V := W₂.map W₁.subtype
      have hdimW : Module.finrank F2 V ≤ Module.finrank F2 W + (A.andSize + 1 + c₂) := by
        have h1 : Module.finrank F2 W = Module.finrank F2 W₂ :=
          Submodule.finrank_map_subtype_eq W₁ W₂
        change Module.finrank F2 V ≤ Module.finrank F2 W₁ + (A.andSize + 1) at hdim₁
        omega
      refine ⟨a₁ + a₂.val, W, A.andSize + 1 + c₂, F'.mapLin e.symm.toLinearMap, hdimW,
        fun w => ?_, ?_, ?_, by omega⟩
      · rw [OpenFormula.mapLin_eval, hF'_eval, hF₁_eval]
        have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
        have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
        have hpt : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
          rw [← hew, hval, Submodule.coe_add, add_assoc]
        change F.eval (a₁ + (a₂ + (e.symm w).val).val) = F.eval (a₁ + a₂.val + w.val)
        rw [hpt]
      · rw [OpenFormula.mapLin_openDepth]; exact le_trans hF'_dep hF₁_dep
      · rw [OpenFormula.allMaxUnmarkedLt_iff_sumBigUnmarked_eq_zero,
          OpenFormula.mapLin_sumBigUnmarked, ← OpenFormula.allMaxUnmarkedLt_iff_sumBigUnmarked_eq_zero]
        exact hF'_sm

end Part3A_PhaseT1AndCleanup

/-! ### Part 3B: `TrackedFormula`, `phi`, `TrackInv`, and Initial Snapshot `tagStart` -/

section Part3B_TrackedFormulaAndPhi

universe u

/-- Static start-of-round classification tags for Phase `t.2` (handling both Case (a) balance flips
and Case (b) `lg ≡ 1 → sm` collapses via `.capped` without mutable graphs). -/
inductive TrackTag : Type
  | opened
  | plain
  | origSmall (s₀ : ℕ)
  | origUnbal (s₀ sMin₀ sLg₀ : ℕ) (lgIsRight : Bool) (stepTag : ℕ)
  | origBal (stepTag : ℕ)
  deriving DecidableEq

/-- Formula tree equipped with static start-of-round tags and `.capped` subtrees representing
either `step = d` subtrees or collapsed/flipped `.origUnbal` subtrees. -/
inductive TrackedFormula (U : Type u) [AddCommGroup U] [Module F2 U] : Type u
  | aff (L : U →ₗ[F2] F2) (c : F2)
  | xor (A B : TrackedFormula U)
  | mul (tag : TrackTag) (A B : TrackedFormula U)
  | capped (cap : ℚ) (body : TrackedFormula U)

namespace TrackedFormula

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- Forget static tracking annotations to obtain the underlying 2-tag `OpenFormula U`. -/
def toOpen : TrackedFormula U → OpenFormula U
  | .aff L c => .aff L c
  | .xor A B => .xor A.toOpen B.toOpen
  | .mul .opened A B => .mul .opened A.toOpen B.toOpen
  | .mul _ A B => .mul .none A.toOpen B.toOpen
  | .capped _ body => body.toOpen

/-- Semantic evaluation (identical to `toOpen.eval`). -/
def eval (T : TrackedFormula U) (x : U) : F2 := T.toOpen.eval x

/-- AND-gate count (identical to `toOpen.andSize`). -/
def andSize (T : TrackedFormula U) : ℕ := T.toOpen.andSize

@[simp] lemma eval_aff (L : U →ₗ[F2] F2) (c : F2) (x : U) :
    (TrackedFormula.aff L c).eval x = L x + c := rfl
@[simp] lemma eval_xor (A B : TrackedFormula U) (x : U) :
    (TrackedFormula.xor A B).eval x = A.eval x + B.eval x := rfl
@[simp] lemma eval_capped (cap : ℚ) (body : TrackedFormula U) (x : U) :
    (TrackedFormula.capped cap body).eval x = body.eval x := rfl
@[simp] lemma eval_mul (tag : TrackTag) (A B : TrackedFormula U) (x : U) :
    (TrackedFormula.mul tag A B).eval x = A.eval x * B.eval x := by
  cases tag <;> rfl

@[simp] lemma andSize_aff (L : U →ₗ[F2] F2) (c : F2) :
    (TrackedFormula.aff L c).andSize = 0 := rfl
@[simp] lemma andSize_xor (A B : TrackedFormula U) :
    (TrackedFormula.xor A B).andSize = A.andSize + B.andSize := rfl
@[simp] lemma andSize_capped (cap : ℚ) (body : TrackedFormula U) :
    (TrackedFormula.capped cap body).andSize = body.andSize := rfl
@[simp] lemma andSize_mul (tag : TrackTag) (A B : TrackedFormula U) :
    (TrackedFormula.mul tag A B).andSize = A.andSize + B.andSize + 1 := by
  cases tag <;> rfl

/-- Only `.aff`, `.xor`, and `.mul .plain` nodes appear. -/
def AllPlain : TrackedFormula U → Prop
  | .aff _ _ => True
  | .xor A B => A.AllPlain ∧ B.AllPlain
  | .mul .plain A B => A.AllPlain ∧ B.AllPlain
  | .mul _ _ _ => False
  | .capped _ _ => False

/-- Only `.aff`, `.xor`, `.mul .plain` (with `AllPlain` children), and `.mul .opened` appear. -/
def AllPlainOrOpened : TrackedFormula U → Prop
  | .aff _ _ => True
  | .xor A B => A.AllPlainOrOpened ∧ B.AllPlainOrOpened
  | .mul .plain A B => A.AllPlain ∧ B.AllPlain
  | .mul .opened A B => A.AllPlainOrOpened ∧ B.AllPlainOrOpened
  | .mul _ _ _ => False
  | .capped _ _ => False

lemma AllPlain.to_allPlainOrOpened {T : TrackedFormula U} (h : T.AllPlain) : T.AllPlainOrOpened := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag _ _ _ _ =>
    cases tag with
    | plain => exact h
    | _ => exact False.elim h
  | capped _ _ _ => exact False.elim h

lemma AllPlain.to_noOpened {T : TrackedFormula U} (h : T.AllPlain) : T.toOpen.NoOpened := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag _ _ ihA ihB =>
    cases tag with
    | plain => exact ⟨ihA h.1, ihB h.2⟩
    | _ => exact False.elim h
  | capped _ _ _ => exact False.elim h

lemma AllPlainOrOpened.to_noOpenedInsideNone {T : TrackedFormula U} (h : T.AllPlainOrOpened) :
    T.toOpen.NoOpenedInsideNone := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | mul tag _ _ ihA ihB =>
    cases tag with
    | plain => exact ⟨h.1.to_noOpened, h.2.to_noOpened⟩
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | _ => exact False.elim h
  | capped _ _ _ => exact False.elim h

/-- Convert any `OpenFormula U` (without `.opened` gates) to an `AllPlain` `TrackedFormula U`. -/
def ofOpenPlain : OpenFormula U → TrackedFormula U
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
    | none => simp [ofOpenPlain, toOpen, ihA h.1, ihB h.2]
    | opened => exact False.elim h

/-- Strip all static tags (for subtrees whose `toOpen` has `NoOpened`), producing an `AllPlain` tree. -/
def toPlain : TrackedFormula U → TrackedFormula U
  | .aff L c => .aff L c
  | .xor A B => .xor A.toPlain B.toPlain
  | .mul _ A B => .mul .plain A.toPlain B.toPlain
  | .capped _ body => body.toPlain

lemma toPlain_allPlain (T : TrackedFormula U) : T.toPlain.AllPlain := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA, ihB⟩
  | mul _ _ _ ihA ihB => exact ⟨ihA, ihB⟩
  | capped _ _ ih => exact ih

lemma toPlain_toOpen_of_noOpened {T : TrackedFormula U} (h : T.toOpen.NoOpened) :
    T.toPlain.toOpen = T.toOpen := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [toPlain, toOpen, ihA h.1, ihB h.2]
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact False.elim h
    | _ => simp [toPlain, toOpen, ihA h.1, ihB h.2]
  | capped _ _ ih => exact ih h

lemma toPlain_andSize_of_noOpened {T : TrackedFormula U} (h : T.toOpen.NoOpened) :
    T.toPlain.andSize = T.andSize := by
  simp [andSize, toPlain_toOpen_of_noOpened h]

lemma toPlain_eval_of_noOpened {T : TrackedFormula U} (h : T.toOpen.NoOpened) (x : U) :
    T.toPlain.eval x = T.eval x := by
  simp [eval, toPlain_toOpen_of_noOpened h]

/-- Structural restriction of a `TrackedFormula U` to an affine subspace `a + W`. -/
def restrictSub (a : U) (W : Submodule F2 U) : TrackedFormula U → TrackedFormula W
  | .aff L c => .aff (L.comp W.subtype) (L a + c)
  | .xor A B => .xor (A.restrictSub a W) (B.restrictSub a W)
  | .mul tag A B => .mul tag (A.restrictSub a W) (B.restrictSub a W)
  | .capped cap body => .capped cap (body.restrictSub a W)

/-- Pull a `TrackedFormula X` back along a linear map `φ : Y →ₗ[F2] X`. -/
def mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) : TrackedFormula X → TrackedFormula Y
  | .aff L c => .aff (L.comp φ) c
  | .xor A B => .xor (A.mapLin φ) (B.mapLin φ)
  | .mul tag A B => .mul tag (A.mapLin φ) (B.mapLin φ)
  | .capped cap body => .capped cap (body.mapLin φ)

lemma restrictSub_toOpen (a : U) (W : Submodule F2 U) (T : TrackedFormula U) :
    (T.restrictSub a W).toOpen = T.toOpen.restrictSub a W := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [restrictSub, toOpen, OpenFormula.restrictSub, ihA, ihB]
  | mul tag _ _ ihA ihB => cases tag <;> simp [restrictSub, toOpen, OpenFormula.restrictSub, ihA, ihB]
  | capped _ _ ih => exact ih

lemma mapLin_toOpen {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (T : TrackedFormula X) :
    (T.mapLin φ).toOpen = T.toOpen.mapLin φ := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [mapLin, toOpen, OpenFormula.mapLin, ihA, ihB]
  | mul tag _ _ ihA ihB => cases tag <;> simp [mapLin, toOpen, OpenFormula.mapLin, ihA, ihB]
  | capped _ _ ih => exact ih

@[simp] lemma restrictSub_eval (a : U) (W : Submodule F2 U) (T : TrackedFormula U) (w : W) :
    (T.restrictSub a W).eval w = T.eval (a + w.val) := by
  simp [eval, restrictSub_toOpen]

@[simp] lemma restrictSub_andSize (a : U) (W : Submodule F2 U) (T : TrackedFormula U) :
    (T.restrictSub a W).andSize = T.andSize := by
  simp [andSize, restrictSub_toOpen]

@[simp] lemma mapLin_eval {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (T : TrackedFormula X) (y : Y) :
    (T.mapLin φ).eval y = T.eval (φ y) := by
  simp [eval, mapLin_toOpen]

@[simp] lemma mapLin_andSize {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (T : TrackedFormula X) :
    (T.mapLin φ).andSize = T.andSize := by
  simp [andSize, mapLin_toOpen]

lemma restrictSub_allPlain (a : U) (W : Submodule F2 U) (T : TrackedFormula U) :
    (T.restrictSub a W).AllPlain ↔ T.AllPlain := by
  induction T with
  | aff _ _ => simp [restrictSub, AllPlain]
  | xor _ _ ihA ihB => simp [restrictSub, AllPlain, ihA, ihB]
  | mul tag _ _ ihA ihB => cases tag <;> simp [restrictSub, AllPlain, ihA, ihB]
  | capped _ _ _ => simp [restrictSub, AllPlain]

lemma restrictSub_allPlainOrOpened (a : U) (W : Submodule F2 U) (T : TrackedFormula U) :
    (T.restrictSub a W).AllPlainOrOpened ↔ T.AllPlainOrOpened := by
  induction T with
  | aff _ _ => simp [restrictSub, AllPlainOrOpened]
  | xor _ _ ihA ihB => simp [restrictSub, AllPlainOrOpened, ihA, ihB]
  | mul tag _ _ ihA ihB =>
    cases tag <;> simp [restrictSub, AllPlainOrOpened, restrictSub_allPlain, ihA, ihB]
  | capped _ _ _ => simp [restrictSub, AllPlainOrOpened]

lemma mapLin_allPlain {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (T : TrackedFormula X) :
    (T.mapLin φ).AllPlain ↔ T.AllPlain := by
  induction T with
  | aff _ _ => simp [mapLin, AllPlain]
  | xor _ _ ihA ihB => simp [mapLin, AllPlain, ihA, ihB]
  | mul tag _ _ ihA ihB => cases tag <;> simp [mapLin, AllPlain, ihA, ihB]
  | capped _ _ _ => simp [mapLin, AllPlain]

lemma mapLin_allPlainOrOpened {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) (T : TrackedFormula X) :
    (T.mapLin φ).AllPlainOrOpened ↔ T.AllPlainOrOpened := by
  induction T with
  | aff _ _ => simp [mapLin, AllPlainOrOpened]
  | xor _ _ ihA ihB => simp [mapLin, AllPlainOrOpened, ihA, ihB]
  | mul tag _ _ ihA ihB =>
    cases tag <;> simp [mapLin, AllPlainOrOpened, mapLin_allPlain, ihA, ihB]
  | capped _ _ _ => simp [mapLin, AllPlainOrOpened]

/-- **8-Line Static-Tree `max`-Potential `phi`:**
Encodes the entire `(U₁, U₂, U₃)` disjoint-tree accounting structurally in 8 lines! -/
def phi (η_buf : ℚ) : TrackedFormula U → ℚ
  | .aff _ _ => 0
  | .xor A B => phi η_buf A + phi η_buf B
  | .capped cap _ => cap
  | .mul .opened A B => phi η_buf A + phi η_buf B
  | .mul .plain _ _ => 0
  | .mul (.origSmall s₀) _ _ => (1 - η_buf) * (s₀ : ℚ)
  | .mul (.origBal _) A B => 1 + phi η_buf A + phi η_buf B
  | .mul (.origUnbal s₀ _ sLg₀ lgIsRight _) A B =>
      max ((1 - η_buf) * (s₀ : ℚ))
        (((s₀ - sLg₀ : ℕ) : ℚ) + if lgIsRight then phi η_buf B else phi η_buf A)

@[simp] lemma phi_restrictSub (η_buf : ℚ) (a : U) (W : Submodule F2 U) (T : TrackedFormula U) :
    phi η_buf (T.restrictSub a W) = phi η_buf T := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [restrictSub, phi, ihA, ihB]
  | capped _ _ _ => rfl
  | mul tag A B ihA ihB =>
    cases tag with
    | origUnbal s₀ sMin₀ sLg₀ lgIsRight k =>
      cases lgIsRight <;> simp [restrictSub, phi, ihA, ihB]
    | _ => simp [restrictSub, phi, ihA, ihB]

@[simp] lemma phi_mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (η_buf : ℚ) (φ : Y →ₗ[F2] X) (T : TrackedFormula X) :
    phi η_buf (T.mapLin φ) = phi η_buf T := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [mapLin, phi, ihA, ihB]
  | capped _ _ _ => rfl
  | mul tag A B ihA ihB =>
    cases tag with
    | origUnbal s₀ sMin₀ sLg₀ lgIsRight k =>
      cases lgIsRight <;> simp [mapLin, phi, ihA, ihB]
    | _ => simp [mapLin, phi, ihA, ihB]

lemma phi_eq_zero_of_allPlain (η_buf : ℚ) {T : TrackedFormula U} (h : T.AllPlain) :
    phi η_buf T = 0 := by
  induction T with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [phi, ihA h.1, ihB h.2]
  | mul tag _ _ _ _ =>
    cases tag with
    | plain => rfl
    | _ => exact False.elim h
  | capped _ _ _ => exact False.elim h

/-- **Master Phase `t.2` Structural Invariant `TrackInv`:**
Separates the global open-depth ceiling `base + curStep` (monotone in `curStep`) from the local
subtree tag lower bound `minTag` (antitone in `minTag`), making every simplification and opening
transition completely elementary! -/
def TrackInv (d M₀ : ℕ) (θ_open : ℚ) (base curStep minTag curDep : ℕ) : TrackedFormula U → Prop
  | .aff _ _ => curDep ≤ base + curStep
  | .xor A B =>
      TrackInv d M₀ θ_open base curStep minTag curDep A ∧
      TrackInv d M₀ θ_open base curStep minTag curDep B
  | .capped cap body =>
      0 ≤ cap ∧ (body.andSize : ℚ) ≤ cap ∧ body.AllPlainOrOpened ∧
      body.toOpen.openDepth + curDep ≤ base + curStep
  | .mul .opened A B =>
      TrackInv d M₀ θ_open base curStep minTag (curDep + 1) A ∧
      TrackInv d M₀ θ_open base curStep minTag (curDep + 1) B
  | .mul .plain A B =>
      curDep ≤ base + curStep ∧ A.andSize + B.andSize + 1 < M₀ ∧ A.AllPlain ∧ B.AllPlain
  | .mul (.origSmall s₀) A B =>
      curDep ≤ base + curStep ∧ A.andSize + B.andSize + 1 ≤ s₀ ∧ s₀ < M₀ ∧ A.AllPlain ∧ B.AllPlain
  | .mul (.origBal k) A B =>
      minTag ≤ k ∧ k < d ∧ curDep ≤ base + k ∧ curDep ≤ base + curStep ∧
      M₀ ≤ A.andSize + B.andSize + 1 ∧
      A.toOpen.NoOpened ∧ B.toOpen.NoOpened ∧
      TrackInv d M₀ θ_open base curStep (k + 1) curDep A ∧
      TrackInv d M₀ θ_open base curStep (k + 1) curDep B
  | .mul (.origUnbal s₀ sMin₀ sLg₀ lgIsRight k) A B =>
      minTag ≤ k ∧ k < d ∧ curDep ≤ base + k ∧ curDep ≤ base + curStep ∧
      M₀ ≤ A.andSize + B.andSize + 1 ∧ A.andSize + B.andSize + 1 ≤ s₀ ∧
      ((sMin₀ + 1 : ℕ) : ℚ) ≤ θ_open * (s₀ : ℚ) ∧
      (if lgIsRight then A.andSize else B.andSize) ≤ sMin₀ ∧
      sLg₀ ≤ s₀ ∧
      (if lgIsRight then A.AllPlain else B.AllPlain) ∧
      A.toOpen.NoOpened ∧ B.toOpen.NoOpened ∧
      (if lgIsRight then TrackInv d M₀ θ_open base curStep k curDep B
       else TrackInv d M₀ θ_open base curStep k curDep A)

lemma TrackInv.mono_minTag {d M₀ base curStep m₁ m₂ curDep : ℕ} {θ_open : ℚ}
    {T : TrackedFormula U} (hm : m₁ ≤ m₂)
    (h : TrackInv d M₀ θ_open base curStep m₂ curDep T) :
    TrackInv d M₀ θ_open base curStep m₁ curDep T := by
  induction T generalizing m₁ m₂ curDep with
  | aff _ _ => exact h
  | xor _ _ ihA ihB => exact ⟨ihA hm h.1, ihB hm h.2⟩
  | capped _ _ _ => exact h
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA hm h.1, ihB hm h.2⟩
    | plain => exact h
    | origSmall _ => exact h
    | origBal k =>
      exact ⟨le_trans hm h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
    | origUnbal _ _ _ _ _ =>
      exact ⟨le_trans hm h.1, h.2⟩

lemma TrackInv.mono_curDep {d M₀ base curStep minTag c₁ c₂ : ℕ} {θ_open : ℚ}
    {T : TrackedFormula U} (hc : c₁ ≤ c₂)
    (h : TrackInv d M₀ θ_open base curStep minTag c₂ T) :
    TrackInv d M₀ θ_open base curStep minTag c₁ T := by
  induction T generalizing minTag c₁ c₂ with
  | aff _ _ => dsimp only [TrackInv] at h ⊢; omega
  | xor _ _ ihA ihB => exact ⟨ihA hc h.1, ihB hc h.2⟩
  | capped _ _ _ => dsimp only [TrackInv] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA (Nat.add_le_add_right hc 1) h.1, ihB (Nat.add_le_add_right hc 1) h.2⟩
    | plain => dsimp only [TrackInv] at h ⊢; exact ⟨by omega, h.2⟩
    | origSmall _ => dsimp only [TrackInv] at h ⊢; exact ⟨by omega, h.2⟩
    | origBal k =>
      dsimp only [TrackInv] at h ⊢
      exact ⟨h.1, h.2.1, by omega, by omega, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        ihA hc h.2.2.2.2.2.2.2.1, ihB hc h.2.2.2.2.2.2.2.2⟩
    | origUnbal s₀ sMin₀ sLg₀ lgIsRight k =>
      dsimp only [TrackInv] at h ⊢
      refine ⟨h.1, h.2.1, by omega, by omega, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
      cases lgIsRight
      · exact ihA hc h.2.2.2.2.2.2.2.2.2.2.2.2
      · exact ihB hc h.2.2.2.2.2.2.2.2.2.2.2.2

lemma TrackInv.mono_curStep {d M₀ base s₁ s₂ minTag curDep : ℕ} {θ_open : ℚ}
    {T : TrackedFormula U} (hs : s₁ ≤ s₂)
    (h : TrackInv d M₀ θ_open base s₁ minTag curDep T) :
    TrackInv d M₀ θ_open base s₂ minTag curDep T := by
  induction T generalizing minTag curDep with
  | aff _ _ => dsimp only [TrackInv] at h ⊢; omega
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => dsimp only [TrackInv] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | plain => dsimp only [TrackInv] at h ⊢; exact ⟨by omega, h.2⟩
    | origSmall _ => dsimp only [TrackInv] at h ⊢; exact ⟨by omega, h.2⟩
    | origBal k =>
      dsimp only [TrackInv] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, by omega, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        ihA h.2.2.2.2.2.2.2.1, ihB h.2.2.2.2.2.2.2.2⟩
    | origUnbal _ _ _ lgIsRight _ =>
      dsimp only [TrackInv] at h ⊢
      refine ⟨h.1, h.2.1, h.2.2.1, by omega, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
      cases lgIsRight
      · exact ihA h.2.2.2.2.2.2.2.2.2.2.2.2
      · exact ihB h.2.2.2.2.2.2.2.2.2.2.2.2

/-- Key lifting lemma for Step 2: when an `.origBal k` gate (`k ≥ curStep`) at `curDep ≤ base + curStep`
is opened into `.mul .opened A B`, each child (which has `NoOpened` and `minTag = k + 1 ≥ curStep + 1`)
automatically lifts to `curStep + 1` and `curDep + 1`! -/
lemma TrackInv.shift_step_and_dep {d M₀ base curStep minTag curDep : ℕ} {θ_open : ℚ}
    {T : TrackedFormula U}
    (hno : T.toOpen.NoOpened)
    (hdep : curDep ≤ base + curStep) (hm : curStep + 1 ≤ minTag)
    (h : TrackInv d M₀ θ_open base curStep minTag curDep T) :
    TrackInv d M₀ θ_open base (curStep + 1) minTag (curDep + 1) T := by
  induction T generalizing minTag with
  | aff _ _ => dsimp only [TrackInv] at h ⊢; omega
  | xor _ _ ihA ihB => exact ⟨ihA hno.1 hm h.1, ihB hno.2 hm h.2⟩
  | capped cap body _ =>
    dsimp only [TrackInv] at h ⊢
    have hbd0 : body.toOpen.openDepth = 0 := hno.openDepth_eq_zero
    exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact False.elim hno
    | plain => dsimp only [TrackInv] at h ⊢; exact ⟨by omega, h.2⟩
    | origSmall _ => dsimp only [TrackInv] at h ⊢; exact ⟨by omega, h.2⟩
    | origBal k =>
      dsimp only [TrackInv] at h ⊢
      have hk : curStep + 1 ≤ k := le_trans hm h.1
      exact ⟨h.1, h.2.1, by omega, by omega, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        ihA hno.1 (by omega) h.2.2.2.2.2.2.2.1, ihB hno.2 (by omega) h.2.2.2.2.2.2.2.2⟩
    | origUnbal _ _ _ lgIsRight k =>
      dsimp only [TrackInv] at h ⊢
      have hk : curStep + 1 ≤ k := le_trans hm h.1
      refine ⟨h.1, h.2.1, by omega, by omega, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
      cases lgIsRight
      · exact ihA hno.1 (by omega) h.2.2.2.2.2.2.2.2.2.2.2.2
      · exact ihB hno.2 (by omega) h.2.2.2.2.2.2.2.2.2.2.2.2

lemma TrackInv.restrictSub {d M₀ base curStep minTag curDep : ℕ} {θ_open : ℚ}
    (a : U) (W : Submodule F2 U) {T : TrackedFormula U}
    (h : TrackInv d M₀ θ_open base curStep minTag curDep T) :
    TrackInv d M₀ θ_open base curStep minTag curDep (T.restrictSub a W) := by
  induction T generalizing minTag curDep with
  | aff _ _ => exact h
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped cap body _ =>
    refine ⟨h.1, by simpa only [restrictSub_andSize] using h.2.1,
      (restrictSub_allPlainOrOpened a W body).mpr h.2.2.1, ?_⟩
    rw [restrictSub_toOpen, OpenFormula.restrictSub_openDepth]; exact h.2.2.2
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | plain =>
      exact ⟨h.1, by simpa only [restrictSub_andSize] using h.2.1,
        (restrictSub_allPlain a W A).mpr h.2.2.1, (restrictSub_allPlain a W B).mpr h.2.2.2⟩
    | origSmall _ =>
      exact ⟨h.1, by simpa only [restrictSub_andSize] using h.2.1, h.2.2.1,
        (restrictSub_allPlain a W A).mpr h.2.2.2.1, (restrictSub_allPlain a W B).mpr h.2.2.2.2⟩
    | origBal k =>
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simpa only [restrictSub_andSize] using h.2.2.2.2.1,
        ?_, ?_, ihA h.2.2.2.2.2.2.2.1, ihB h.2.2.2.2.2.2.2.2⟩
      · rw [restrictSub_toOpen]; exact OpenFormula.restrictSub_noOpened a W h.2.2.2.2.2.1
      · rw [restrictSub_toOpen]; exact OpenFormula.restrictSub_noOpened a W h.2.2.2.2.2.2.1
    | origUnbal _ _ _ lgIsRight _ =>
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        by simpa only [restrictSub_andSize] using h.2.2.2.2.1,
        by simpa only [restrictSub_andSize] using h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, ?_, h.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · cases lgIsRight <;> simpa only [restrictSub_andSize] using h.2.2.2.2.2.2.2.1
      · cases lgIsRight
        · exact (restrictSub_allPlain a W B).mpr h.2.2.2.2.2.2.2.2.2.1
        · exact (restrictSub_allPlain a W A).mpr h.2.2.2.2.2.2.2.2.2.1
      · rw [restrictSub_toOpen]; exact OpenFormula.restrictSub_noOpened a W h.2.2.2.2.2.2.2.2.2.2.1
      · rw [restrictSub_toOpen]; exact OpenFormula.restrictSub_noOpened a W h.2.2.2.2.2.2.2.2.2.2.2.1
      · cases lgIsRight
        · exact ihA h.2.2.2.2.2.2.2.2.2.2.2.2
        · exact ihB h.2.2.2.2.2.2.2.2.2.2.2.2

lemma TrackInv.mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] {d M₀ base curStep minTag curDep : ℕ} {θ_open : ℚ}
    (φ : Y →ₗ[F2] X) {T : TrackedFormula X}
    (h : TrackInv d M₀ θ_open base curStep minTag curDep T) :
    TrackInv d M₀ θ_open base curStep minTag curDep (T.mapLin φ) := by
  induction T generalizing minTag curDep with
  | aff _ _ => exact h
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped cap body _ =>
    refine ⟨h.1, by simpa only [mapLin_andSize] using h.2.1,
      (mapLin_allPlainOrOpened φ body).mpr h.2.2.1, ?_⟩
    rw [mapLin_toOpen, OpenFormula.mapLin_openDepth]; exact h.2.2.2
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | plain =>
      exact ⟨h.1, by simpa only [mapLin_andSize] using h.2.1,
        (mapLin_allPlain φ A).mpr h.2.2.1, (mapLin_allPlain φ B).mpr h.2.2.2⟩
    | origSmall _ =>
      exact ⟨h.1, by simpa only [mapLin_andSize] using h.2.1, h.2.2.1,
        (mapLin_allPlain φ A).mpr h.2.2.2.1, (mapLin_allPlain φ B).mpr h.2.2.2.2⟩
    | origBal k =>
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simpa only [mapLin_andSize] using h.2.2.2.2.1,
        ?_, ?_, ihA h.2.2.2.2.2.2.2.1, ihB h.2.2.2.2.2.2.2.2⟩
      · rw [mapLin_toOpen, OpenFormula.mapLin_noOpened]; exact h.2.2.2.2.2.1
      · rw [mapLin_toOpen, OpenFormula.mapLin_noOpened]; exact h.2.2.2.2.2.2.1
    | origUnbal _ _ _ lgIsRight _ =>
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        by simpa only [mapLin_andSize] using h.2.2.2.2.1,
        by simpa only [mapLin_andSize] using h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, ?_, h.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · cases lgIsRight <;> simpa only [mapLin_andSize] using h.2.2.2.2.2.2.2.1
      · cases lgIsRight
        · exact (mapLin_allPlain φ B).mpr h.2.2.2.2.2.2.2.2.2.1
        · exact (mapLin_allPlain φ A).mpr h.2.2.2.2.2.2.2.2.2.1
      · rw [mapLin_toOpen, OpenFormula.mapLin_noOpened]; exact h.2.2.2.2.2.2.2.2.2.2.1
      · rw [mapLin_toOpen, OpenFormula.mapLin_noOpened]; exact h.2.2.2.2.2.2.2.2.2.2.2.1
      · cases lgIsRight
        · exact ihA h.2.2.2.2.2.2.2.2.2.2.2.2
        · exact ihB h.2.2.2.2.2.2.2.2.2.2.2.2

lemma TrackInv.to_noOpenedInsideNone {d M₀ base curStep minTag curDep : ℕ} {θ_open : ℚ}
    {T : TrackedFormula U} (h : TrackInv d M₀ θ_open base curStep minTag curDep T) :
    T.toOpen.NoOpenedInsideNone := by
  induction T generalizing minTag curDep with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ body _ => exact h.2.2.1.to_noOpenedInsideNone
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | plain => exact ⟨h.2.2.1.to_noOpened, h.2.2.2.to_noOpened⟩
    | origSmall _ => exact ⟨h.2.2.2.1.to_noOpened, h.2.2.2.2.to_noOpened⟩
    | origBal _ => exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
    | origUnbal _ _ _ _ _ => exact ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

lemma TrackInv.openDepth_add_le {d M₀ base curStep minTag curDep : ℕ} {θ_open : ℚ}
    {T : TrackedFormula U} (h : TrackInv d M₀ θ_open base curStep minTag curDep T) :
    T.toOpen.openDepth + curDep ≤ base + curStep := by
  induction T generalizing minTag curDep with
  | aff _ _ => simp [toOpen, OpenFormula.openDepth]; exact h
  | xor _ _ ihA ihB =>
    have hA := ihA h.1; have hB := ihB h.2
    simp only [toOpen, OpenFormula.openDepth]; omega
  | capped _ _ _ => exact h.2.2.2
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened =>
      have hA := ihA h.1; have hB := ihB h.2
      simp only [toOpen, OpenFormula.openDepth]; omega
    | plain => simp [toOpen, OpenFormula.openDepth]; exact h.1
    | origSmall _ => simp [toOpen, OpenFormula.openDepth]; exact h.1
    | origBal _ => simp [toOpen, OpenFormula.openDepth]; exact h.2.2.2.1
    | origUnbal _ _ _ _ _ => simp [toOpen, OpenFormula.openDepth]; exact h.2.2.2.1

lemma TrackInv.phi_nonneg {d M₀ base curStep minTag curDep : ℕ} {θ_open η_buf : ℚ}
    (hη_le : η_buf ≤ 1) {T : TrackedFormula U}
    (h : TrackInv d M₀ θ_open base curStep minTag curDep T) :
    0 ≤ phi η_buf T := by
  induction T generalizing minTag curDep with
  | aff _ _ => exact le_rfl
  | xor _ _ ihA ihB => exact add_nonneg (ihA h.1) (ihB h.2)
  | capped _ _ _ => exact h.1
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact add_nonneg (ihA h.1) (ihB h.2)
    | plain => exact le_rfl
    | origSmall s₀ => exact mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
    | origBal _ =>
      have hA := ihA h.2.2.2.2.2.2.2.1
      have hB := ihB h.2.2.2.2.2.2.2.2
      simp only [phi]; linarith
    | origUnbal s₀ _ _ _ _ =>
      exact le_trans (mul_nonneg (by linarith) (Nat.cast_nonneg s₀)) (le_max_left _ _)

lemma TrackInv.of_allPlain_lt {d M₀ base curStep minTag curDep : ℕ} {θ_open : ℚ}
    {T : TrackedFormula U} (hpl : T.AllPlain) (hlt : T.andSize < M₀)
    (hdep : curDep ≤ base + curStep) :
    TrackInv d M₀ θ_open base curStep minTag curDep T := by
  induction T with
  | aff _ _ => exact hdep
  | xor A B ihA ihB =>
    simp only [andSize_xor] at hlt
    exact ⟨ihA hpl.1 (by omega), ihB hpl.2 (by omega)⟩
  | mul tag A B _ _ =>
    cases tag with
    | plain =>
      simp only [andSize_mul] at hlt
      exact ⟨hdep, hlt, hpl.1, hpl.2⟩
    | _ => exact False.elim hpl
  | capped _ _ _ => exact False.elim hpl

/-- At `curStep = d, minTag = d`, ZERO `.origBal` or `.origUnbal` tags remain, so every surviving
big maximal `.none` gate is covered by `.capped` and `sumBigUnmarked M₀ ≤ phi η_buf T`! -/
lemma TrackInv.sumBigUnmarked_le_phi_at_d {d M₀ base curDep : ℕ} {θ_open η_buf : ℚ}
    (hη_le : η_buf ≤ 1) {T : TrackedFormula U}
    (h : TrackInv d M₀ θ_open base d d curDep T) :
    (T.toOpen.sumBigUnmarked M₀ : ℚ) ≤ phi η_buf T := by
  induction T generalizing curDep with
  | aff _ _ => simp [toOpen, OpenFormula.sumBigUnmarked, phi]
  | xor _ _ ihA ihB =>
    simp only [toOpen, OpenFormula.sumBigUnmarked, phi, Nat.cast_add]
    exact add_le_add (ihA h.1) (ihB h.2)
  | capped cap body _ =>
    have h1 : body.toOpen.sumBigUnmarked M₀ ≤ body.andSize :=
      OpenFormula.sumBigUnmarked_le_andSize M₀ body.toOpen
    have h1Q : (body.toOpen.sumBigUnmarked M₀ : ℚ) ≤ (body.andSize : ℚ) := by exact_mod_cast h1
    exact le_trans h1Q h.2.1
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      simp only [toOpen, OpenFormula.sumBigUnmarked, phi, Nat.cast_add]
      exact add_le_add (ihA h.1) (ihB h.2)
    | plain =>
      dsimp only [TrackInv] at h
      have hnot : ¬ M₀ ≤ A.toOpen.andSize + B.toOpen.andSize + 1 := by
        change ¬ M₀ ≤ A.andSize + B.andSize + 1; omega
      simp [toOpen, OpenFormula.sumBigUnmarked, hnot, phi]
    | origSmall s₀ =>
      dsimp only [TrackInv] at h
      have hnot : ¬ M₀ ≤ A.toOpen.andSize + B.toOpen.andSize + 1 := by
        change ¬ M₀ ≤ A.andSize + B.andSize + 1; omega
      simp only [toOpen, OpenFormula.sumBigUnmarked, hnot, ↓reduceIte, Nat.cast_zero, phi]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
    | origBal k => dsimp only [TrackInv] at h; omega
    | origUnbal _ _ _ _ k => dsimp only [TrackInv] at h; omega

/-- Static start-of-round tagging inside a maximal big `.none` gate `G` (`G.NoOpened`). -/
def tagInside (M₀ d : ℕ) (θ_open : ℚ) : ℕ → OpenFormula U → TrackedFormula U
  | _, .aff L c => .aff L c
  | step, .xor A B => .xor (tagInside M₀ d θ_open step A) (tagInside M₀ d θ_open step B)
  | _, .mul .opened _ _ => .aff 0 0
  | step, .mul .none A B =>
      let s := A.andSize + B.andSize + 1
      if d ≤ step then
        .capped (s : ℚ) (.mul .plain (ofOpenPlain A) (ofOpenPlain B))
      else if s < M₀ then
        .mul (.origSmall s) (ofOpenPlain A) (ofOpenPlain B)
      else if ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ_open * (s : ℚ) then
        if A.andSize ≤ B.andSize then
          .mul (.origUnbal s A.andSize B.andSize true step)
            (ofOpenPlain A) (tagInside M₀ d θ_open step B)
        else
          .mul (.origUnbal s B.andSize A.andSize false step)
            (tagInside M₀ d θ_open step A) (ofOpenPlain B)
      else
        .mul (.origBal step)
          (tagInside M₀ d θ_open (step + 1) A) (tagInside M₀ d θ_open (step + 1) B)

lemma tagInside_toOpen (M₀ d : ℕ) (θ_open : ℚ) (step : ℕ) {G : OpenFormula U} (hno : G.NoOpened) :
    (tagInside M₀ d θ_open step G).toOpen = G := by
  induction G generalizing step with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [tagInside, toOpen, ihA step hno.1, ihB step hno.2]
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact False.elim hno
    | none =>
      unfold tagInside
      dsimp only
      split_ifs
      · simp [toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2]
      · simp [toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2]
      · simp [toOpen, ofOpenPlain_toOpen hno.1, ihB step hno.2]
      · simp [toOpen, ihA step hno.1, ofOpenPlain_toOpen hno.2]
      · simp [toOpen, ihA (step + 1) hno.1, ihB (step + 1) hno.2]

lemma phi_tagInside_eq (M₀ d : ℕ) {θ_open η_buf : ℚ} (hη_nn : 0 ≤ η_buf)
    (step : ℕ) {G : OpenFormula U} (hno : G.NoOpened) :
    phi η_buf (tagInside M₀ d θ_open step G) =
      (G.andSize : ℚ) - η_buf * (badCount M₀ θ_open (d - step) G.toShared : ℚ) := by
  induction G generalizing step with
  | aff _ _ => simp [tagInside, phi, OpenFormula.toShared]
  | xor A B ihA ihB =>
    simp only [tagInside, phi, ihA step hno.1, ihB step hno.2, OpenFormula.andSize_xor,
      OpenFormula.toShared, badCount]
    split_ifs with h0
    · simp [h0]
    · push_cast; ring
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact False.elim hno
    | none =>
      set s : ℕ := A.andSize + B.andSize + 1
      have hGsz : (OpenFormula.mul .none A B).andSize = s := rfl
      rw [hGsz]
      unfold tagInside; dsimp only
      split_ifs with hge hlt hunb hle
      · have h0 : d - step = 0 := by omega
        rw [h0]; simp only [phi, OpenFormula.toShared, badCount, Nat.cast_zero, mul_zero, sub_zero]
        rfl
      · have hpos : d - step = (d - step - 1) + 1 := by omega
        rw [hpos]
        simp only [phi, OpenFormula.toShared, badCount]
        have hlt' : A.toShared.andSize + B.toShared.andSize + 1 < M₀ := hlt
        simp only [hlt', ↓reduceIte]
        change (1 - η_buf) * (s : ℚ) = (s : ℚ) - η_buf * (s : ℚ)
        ring
      · have hpos : d - step = (d - step - 1) + 1 := by omega
        rw [hpos]
        have hnotlt : ¬ A.toShared.andSize + B.toShared.andSize + 1 < M₀ := hlt
        have hunb' : ((min A.toShared.andSize B.toShared.andSize + 1 : ℕ) : ℚ) ≤
            θ_open * ((A.toShared.andSize + B.toShared.andSize + 1 : ℕ) : ℚ) := hunb
        have hle' : A.toShared.andSize ≤ B.toShared.andSize := hle
        simp only [phi, ↓reduceIte, ihB step hno.2, OpenFormula.toShared, badCount, hnotlt, hunb', hle']
        rw [← hpos]
        have hsub : ((s - B.andSize : ℕ) : ℚ) + (B.andSize : ℚ) = (s : ℚ) := by
          have : B.andSize ≤ s := by omega
          rw [Nat.cast_sub this]; ring
        have hbc_le : badCount M₀ θ_open (d - step) B.toShared ≤ s :=
          le_trans (badCount_le_andSize M₀ θ_open (d - step) B.toShared) (by change B.andSize ≤ s; omega)
        have hbc_leQ : (badCount M₀ θ_open (d - step) B.toShared : ℚ) ≤ (s : ℚ) := by
          exact_mod_cast hbc_le
        have hmax_le : (1 - η_buf) * (s : ℚ) ≤
            ((s - B.andSize : ℕ) : ℚ) + ((B.andSize : ℚ) - η_buf * (badCount M₀ θ_open (d - step) B.toShared : ℚ)) := by
          nlinarith [hsub, hbc_leQ, hη_nn]
        rw [max_eq_right hmax_le]
        linarith [hsub]
      · have hpos : d - step = (d - step - 1) + 1 := by omega
        rw [hpos]
        have hnotlt : ¬ A.toShared.andSize + B.toShared.andSize + 1 < M₀ := hlt
        have hunb' : ((min A.toShared.andSize B.toShared.andSize + 1 : ℕ) : ℚ) ≤
            θ_open * ((A.toShared.andSize + B.toShared.andSize + 1 : ℕ) : ℚ) := hunb
        have hle' : ¬ A.toShared.andSize ≤ B.toShared.andSize := hle
        simp only [phi, Bool.false_eq_true, ↓reduceIte, ihA step hno.1, OpenFormula.toShared,
          badCount, hnotlt, hunb', hle']
        rw [← hpos]
        have hsub : ((s - A.andSize : ℕ) : ℚ) + (A.andSize : ℚ) = (s : ℚ) := by
          have : A.andSize ≤ s := by omega
          rw [Nat.cast_sub this]; ring
        have hbc_le : badCount M₀ θ_open (d - step) A.toShared ≤ s :=
          le_trans (badCount_le_andSize M₀ θ_open (d - step) A.toShared) (by change A.andSize ≤ s; omega)
        have hbc_leQ : (badCount M₀ θ_open (d - step) A.toShared : ℚ) ≤ (s : ℚ) := by
          exact_mod_cast hbc_le
        have hmax_le : (1 - η_buf) * (s : ℚ) ≤
            ((s - A.andSize : ℕ) : ℚ) + ((A.andSize : ℚ) - η_buf * (badCount M₀ θ_open (d - step) A.toShared : ℚ)) := by
          nlinarith [hsub, hbc_leQ, hη_nn]
        rw [max_eq_right hmax_le]
        linarith [hsub]
      · have hpos : d - step = (d - (step + 1)) + 1 := by omega
        rw [hpos]
        have hnotlt : ¬ A.toShared.andSize + B.toShared.andSize + 1 < M₀ := hlt
        have hnotunb : ¬ ((min A.toShared.andSize B.toShared.andSize + 1 : ℕ) : ℚ) ≤
            θ_open * ((A.toShared.andSize + B.toShared.andSize + 1 : ℕ) : ℚ) := hunb
        simp only [phi, ihA (step + 1) hno.1, ihB (step + 1) hno.2, OpenFormula.toShared,
          badCount, hnotlt, hnotunb, ↓reduceIte]
        have hs_eq : (s : ℚ) = (A.andSize : ℚ) + (B.andSize : ℚ) + 1 := by
          dsimp only [s]; push_cast; ring
        push_cast; linarith

lemma trackInv_tagInside {M₀ d base curDep : ℕ} {θ_open : ℚ}
    (step : ℕ) {G : OpenFormula U} (hno : G.NoOpened) (hdep : curDep ≤ base) :
    TrackInv d M₀ θ_open base 0 step curDep (tagInside M₀ d θ_open step G) := by
  induction G generalizing step with
  | aff _ _ => exact hdep
  | xor _ _ ihA ihB => exact ⟨ihA step hno.1, ihB step hno.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => exact False.elim hno
    | none =>
      unfold tagInside; dsimp only
      split_ifs with hge hlt hunb hle
      · refine ⟨Nat.cast_nonneg _, ?_, ⟨ofOpenPlain_allPlain A, ofOpenPlain_allPlain B⟩, ?_⟩
        · simp [andSize, toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2]
        · simp [toOpen, OpenFormula.openDepth]; exact hdep
      · refine ⟨hdep, ?_, hlt, ofOpenPlain_allPlain A, ofOpenPlain_allPlain B⟩
        simp [andSize, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2]
      · refine ⟨le_rfl, by omega, by omega, hdep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [andSize, ofOpenPlain_toOpen hno.1, tagInside_toOpen M₀ d θ_open step hno.2]; omega
        · simp [andSize, ofOpenPlain_toOpen hno.1, tagInside_toOpen M₀ d θ_open step hno.2]
        · simpa [min_eq_left hle] using hunb
        · simp [andSize, ofOpenPlain_toOpen hno.1]
        · omega
        · simp [ofOpenPlain_allPlain A]
        · rw [ofOpenPlain_toOpen hno.1]; exact hno.1
        · rw [tagInside_toOpen M₀ d θ_open step hno.2]; exact hno.2
        · simpa using ihB step hno.2
      · refine ⟨le_rfl, by omega, by omega, hdep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [andSize, tagInside_toOpen M₀ d θ_open step hno.1, ofOpenPlain_toOpen hno.2]; omega
        · simp [andSize, tagInside_toOpen M₀ d θ_open step hno.1, ofOpenPlain_toOpen hno.2]
        · simpa [min_eq_right (le_of_not_ge hle)] using hunb
        · simp [andSize, ofOpenPlain_toOpen hno.2]
        · omega
        · simp [ofOpenPlain_allPlain B]
        · rw [tagInside_toOpen M₀ d θ_open step hno.1]; exact hno.1
        · rw [ofOpenPlain_toOpen hno.2]; exact hno.2
        · simpa using ihA step hno.1
      · refine ⟨le_rfl, by omega, by omega, hdep, ?_, ?_, ?_, ihA (step + 1) hno.1, ihB (step + 1) hno.2⟩
        · simp [andSize, tagInside_toOpen M₀ d θ_open (step + 1) hno.1,
            tagInside_toOpen M₀ d θ_open (step + 1) hno.2]; omega
        · rw [tagInside_toOpen M₀ d θ_open (step + 1) hno.1]; exact hno.1
        · rw [tagInside_toOpen M₀ d θ_open (step + 1) hno.2]; exact hno.2

/-- Start-of-round static tagging on the quiescent `OpenFormula U` at the beginning of Phase `t.2`. -/
def tagStart (M₀ d : ℕ) (θ_open : ℚ) : OpenFormula U → TrackedFormula U
  | .aff L c => .aff L c
  | .xor A B => .xor (tagStart M₀ d θ_open A) (tagStart M₀ d θ_open B)
  | .mul .opened A B => .mul .opened (tagStart M₀ d θ_open A) (tagStart M₀ d θ_open B)
  | .mul .none A B =>
      if M₀ ≤ A.andSize + B.andSize + 1 then
        tagInside M₀ d θ_open 0 (.mul .none A B)
      else
        .mul .plain (ofOpenPlain A) (ofOpenPlain B)

lemma tagStart_toOpen (M₀ d : ℕ) (θ_open : ℚ) {F : OpenFormula U} (hno : F.NoOpenedInsideNone) :
    (tagStart M₀ d θ_open F).toOpen = F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [tagStart, toOpen, ihA hno.1, ihB hno.2]
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => simp [tagStart, toOpen, ihA hno.1, ihB hno.2]
    | none =>
      unfold tagStart; split_ifs
      · exact tagInside_toOpen M₀ d θ_open 0 hno
      · simp [toOpen, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2]

lemma trackInv_tagStart {M₀ d base : ℕ} {θ_open : ℚ} :
    ∀ {curDep : ℕ} {F : OpenFormula U},
      F.NoOpenedInsideNone → F.openDepth + curDep ≤ base →
      TrackInv d M₀ θ_open base 0 0 curDep (tagStart M₀ d θ_open F) := by
  intro curDep F
  induction F generalizing curDep with
  | aff _ _ => intro _ hdep; simp [OpenFormula.openDepth] at hdep; exact hdep
  | xor A B ihA ihB =>
    intro hno hdep
    simp only [OpenFormula.openDepth] at hdep
    exact ⟨ihA hno.1 (by omega), ihB hno.2 (by omega)⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      intro hno hdep
      simp only [OpenFormula.openDepth] at hdep
      exact ⟨ihA hno.1 (by omega), ihB hno.2 (by omega)⟩
    | none =>
      intro hno hdep
      simp only [OpenFormula.openDepth, zero_add] at hdep
      unfold tagStart; split_ifs with hbig
      · exact trackInv_tagInside 0 hno hdep
      · refine ⟨hdep, ?_, ofOpenPlain_allPlain A, ofOpenPlain_allPlain B⟩
        simp [andSize, ofOpenPlain_toOpen hno.1, ofOpenPlain_toOpen hno.2]; omega

lemma phi_tagStart_le {M₀ d : ℕ} {θ θ_open ε η_buf : ℚ}
    (hη_nn : 0 ≤ η_buf) {F : OpenFormula U}
    (hno : F.NoOpenedInsideNone) (hq : PhaseT1Quiescent M₀ d θ θ_open ε F) :
    phi η_buf (tagStart M₀ d θ_open F) ≤ (1 - ε * η_buf) * (F.sumBigUnmarked M₀ : ℚ) := by
  induction F with
  | aff _ _ => simp [tagStart, phi, OpenFormula.sumBigUnmarked]
  | xor A B ihA ihB =>
    simp only [tagStart, phi, OpenFormula.sumBigUnmarked, Nat.cast_add, mul_add]
    exact add_le_add (ihA hno.1 hq.1) (ihB hno.2 hq.2)
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      simp only [tagStart, phi, OpenFormula.sumBigUnmarked, Nat.cast_add, mul_add]
      exact add_le_add (ihA hno.1 hq.1) (ihB hno.2 hq.2)
    | none =>
      unfold tagStart; split_ifs with hbig
      · rw [phi_tagInside_eq M₀ d hη_nn 0 (show (OpenFormula.mul .none A B).NoOpened from hno)]
        simp only [Nat.sub_zero, OpenFormula.sumBigUnmarked, hbig, ↓reduceIte]
        have hbad : ε * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) <
            (badCount M₀ θ_open d (.mul A.toShared B.toShared) : ℚ) := (hq hbig).2
        change ((A.andSize + B.andSize + 1 : ℕ) : ℚ) -
            η_buf * (badCount M₀ θ_open d (.mul A.toShared B.toShared) : ℚ) ≤
            (1 - ε * η_buf) * ((A.andSize + B.andSize + 1 : ℕ) : ℚ)
        nlinarith [hbad, hη_nn]
      · simp [phi, OpenFormula.sumBigUnmarked, hbig]

end TrackedFormula

end Part3B_TrackedFormulaAndPhi

/-! ### Part 3C: `TrackedFormula.simplifyConst` (Handles BOTH Case (a) and Case (b)!) -/

section Part3C_TrackedSimplifyConst

universe u

namespace TrackedFormula

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- Exact semantic constant simplification on `TrackedFormula U`:
- collapses constant `0`/`1` children everywhere,
- drops `< M₀` `.origBal`/`.origUnbal` gates to `.mul .plain`,
- handles **Case (b)** (`.origUnbal` with `lg' ≡ 1`) by capping `sm'` at `(1 - η_buf) * s₀`,
- handles **Case (a)** (`.origUnbal` flipping `θ`-balanced) by capping `.mul .plain A' B'` at `(1 - η_buf) * s₀`! -/
noncomputable def simplifyConst (M₀ : ℕ) (θ η_buf : ℚ) : TrackedFormula U → TrackedFormula U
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
    | .origBal k =>
      if (∀ x, A'.eval x = 0) ∨ (∀ x, B'.eval x = 0) ∨ (∀ x, A'.eval x * B'.eval x = 0) then .aff 0 0
      else if ∀ x, A'.eval x = 1 then B'
      else if ∀ x, B'.eval x = 1 then A'
      else if A'.andSize + B'.andSize + 1 < M₀ then .mul .plain A'.toPlain B'.toPlain
      else .mul (.origBal k) A' B'
    | .origUnbal s₀ sMin₀ sLg₀ true k =>
      if (∀ x, A'.eval x = 0) ∨ (∀ x, B'.eval x = 0) ∨ (∀ x, A'.eval x * B'.eval x = 0) then .aff 0 0
      else if ∀ x, A'.eval x = 1 then B'
      else if ∀ x, B'.eval x = 1 then .capped ((1 - η_buf) * (s₀ : ℚ)) A'.toPlain
      else if A'.andSize + B'.andSize + 1 < M₀ then .mul .plain A'.toPlain B'.toPlain
      else if θ * ((A'.andSize + B'.andSize + 1 : ℕ) : ℚ) < ((min A'.andSize B'.andSize + 1 : ℕ) : ℚ) then
        .capped ((1 - η_buf) * (s₀ : ℚ)) (.mul .plain A'.toPlain B'.toPlain)
      else .mul (.origUnbal s₀ sMin₀ sLg₀ true k) A' B'
    | .origUnbal s₀ sMin₀ sLg₀ false k =>
      if (∀ x, A'.eval x = 0) ∨ (∀ x, B'.eval x = 0) ∨ (∀ x, A'.eval x * B'.eval x = 0) then .aff 0 0
      else if ∀ x, B'.eval x = 1 then A'
      else if ∀ x, A'.eval x = 1 then .capped ((1 - η_buf) * (s₀ : ℚ)) B'.toPlain
      else if A'.andSize + B'.andSize + 1 < M₀ then .mul .plain A'.toPlain B'.toPlain
      else if θ * ((A'.andSize + B'.andSize + 1 : ℕ) : ℚ) < ((min A'.andSize B'.andSize + 1 : ℕ) : ℚ) then
        .capped ((1 - η_buf) * (s₀ : ℚ)) (.mul .plain A'.toPlain B'.toPlain)
      else .mul (.origUnbal s₀ sMin₀ sLg₀ false k) A' B'

lemma simplifyConst_noOpened (M₀ : ℕ) (θ η_buf : ℚ) {T : TrackedFormula U}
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
    | origBal _ =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨(toPlain_allPlain _).to_noOpened, (toPlain_allPlain _).to_noOpened⟩
      · exact ⟨ihA h.1, ihB h.2⟩
    | origUnbal _ _ _ lgIsRight _ =>
      cases lgIsRight <;> (unfold simplifyConst; dsimp only; split_ifs)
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

lemma simplifyConst_eval (M₀ : ℕ) (θ η_buf : ℚ) {T : TrackedFormula U}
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
    | origBal _ =>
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
    | origUnbal _ _ _ lgIsRight _ =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      have hAno := simplifyConst_noOpened M₀ θ η_buf hno.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf hno.2
      cases lgIsRight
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

lemma simplifyConst_andSize_le (M₀ : ℕ) (θ η_buf : ℚ) {T : TrackedFormula U}
    (hno : T.toOpen.NoOpenedInsideNone) :
    (T.simplifyConst M₀ θ η_buf).andSize ≤ T.andSize := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> simp
  | xor _ _ ihA ihB =>
    have := ihA hno.1; have := ihB hno.2; simp only [simplifyConst, andSize_xor]; omega
  | capped _ _ ih => exact ih hno
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      have hA := ihA hno.1; have hB := ihB hno.2
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [andSize_aff, andSize_mul] <;> omega
    | plain =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [andSize_aff, andSize_mul] <;> omega
    | origSmall _ =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [andSize_aff, andSize_mul] <;> omega
    | origBal _ =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      have hAno := simplifyConst_noOpened M₀ θ η_buf hno.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf hno.2
      unfold simplifyConst; dsimp only
      split_ifs <;> simp only [andSize_aff, andSize_mul, toPlain_andSize_of_noOpened hAno,
        toPlain_andSize_of_noOpened hBno] <;> omega
    | origUnbal _ _ _ lgIsRight _ =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      have hAno := simplifyConst_noOpened M₀ θ η_buf hno.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf hno.2
      cases lgIsRight
      · unfold simplifyConst; dsimp only; split_ifs
        · simp
        · simp only [andSize_mul]; omega
        · simp only [andSize_capped, andSize_mul, toPlain_andSize_of_noOpened hBno]; omega
        · simp only [andSize_mul, toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno]; omega
        · simp only [andSize_capped, andSize_mul, toPlain_andSize_of_noOpened hAno,
            toPlain_andSize_of_noOpened hBno]; omega
        · simp only [andSize_mul]; omega
      · unfold simplifyConst; dsimp only; split_ifs
        · simp
        · simp only [andSize_mul]; omega
        · simp only [andSize_capped, andSize_mul, toPlain_andSize_of_noOpened hAno]; omega
        · simp only [andSize_mul, toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno]; omega
        · simp only [andSize_capped, andSize_mul, toPlain_andSize_of_noOpened hAno,
            toPlain_andSize_of_noOpened hBno]; omega
        · simp only [andSize_mul]; omega

lemma simplifyConst_allPlain (M₀ : ℕ) (θ η_buf : ℚ) {T : TrackedFormula U}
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

lemma simplifyConst_allPlainOrOpened (M₀ : ℕ) (θ η_buf : ℚ) {T : TrackedFormula U}
    (h : T.AllPlainOrOpened) : (T.simplifyConst M₀ θ η_buf).AllPlainOrOpened := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => exact False.elim h
  | mul tag A B ihA ihB =>
    cases tag with
    | plain =>
      exact (simplifyConst_allPlain M₀ θ η_buf (show (TrackedFormula.mul .plain A B).AllPlain from h)).to_allPlainOrOpened
    | opened =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩
    | _ => exact False.elim h

lemma simplifyConst_openDepth_le_of_allPlainOrOpened (M₀ : ℕ) (θ η_buf : ℚ) {T : TrackedFormula U}
    (h : T.AllPlainOrOpened) :
    (T.simplifyConst M₀ θ η_buf).toOpen.openDepth ≤ T.toOpen.openDepth := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> simp [toOpen, OpenFormula.openDepth]
  | xor _ _ ihA ihB =>
    simp only [simplifyConst, toOpen, OpenFormula.openDepth]
    exact max_le_max (ihA h.1) (ihB h.2)
  | capped _ _ _ => exact False.elim h
  | mul tag A B ihA ihB =>
    cases tag with
    | plain =>
      have hpl := simplifyConst_allPlain M₀ θ η_buf (show (TrackedFormula.mul .plain A B).AllPlain from h)
      rw [hpl.to_noOpened.openDepth_eq_zero]; exact Nat.zero_le _
    | opened =>
      have hA := ihA h.1; have hB := ihB h.2
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [toOpen, OpenFormula.openDepth] <;> omega
    | _ => exact False.elim h

omit [AddCommGroup U] [Module F2 U] in
private lemma nonConst_of_not_zero_not_one {f : U → F2}
    (h0 : ¬ ∀ x : U, f x = 0) (h1 : ¬ ∀ x : U, f x = 1) : NonConst f := by
  constructor
  · push Not at h1; rcases h1 with ⟨x, hx⟩; exact ⟨x, (f2_eq_zero_or_one _).resolve_right hx⟩
  · push Not at h0; rcases h0 with ⟨x, hx⟩; exact ⟨x, (f2_eq_zero_or_one _).resolve_left hx⟩

lemma simplifyConst_allNonDeg (M₀ : ℕ) (θ η_buf : ℚ) {T : TrackedFormula U}
    (hno : T.toOpen.NoOpenedInsideNone) :
    (T.simplifyConst M₀ θ η_buf).toOpen.AllNonDeg := by
  classical
  induction T with
  | aff _ _ => unfold simplifyConst; split_ifs <;> trivial
  | xor _ _ ihA ihB => exact ⟨ihA hno.1, ihB hno.2⟩
  | capped _ _ ih => exact ih hno
  | mul tag A B ihA ihB =>
    have mkMul : ∀ {t : OpenTag} {X Y : OpenFormula U},
        X.AllNonDeg → Y.AllNonDeg →
        ¬ ((∀ x, X.eval x = 0) ∨ (∀ x, Y.eval x = 0) ∨ (∀ x, X.eval x * Y.eval x = 0)) →
        ¬ (∀ x, X.eval x = 1) → ¬ (∀ x, Y.eval x = 1) →
        (OpenFormula.mul t X Y).AllNonDeg := by
      intro t X Y hX hY h0 h1X h1Y
      have h0X : ¬ ∀ x, X.eval x = 0 := fun h => h0 (Or.inl h)
      have h0Y : ¬ ∀ x, Y.eval x = 0 := fun h => h0 (Or.inr (Or.inl h))
      have h0XY : ¬ ∀ x, X.eval x * Y.eval x = 0 := fun h => h0 (Or.inr (Or.inr h))
      refine ⟨hX, hY, nonConst_of_not_zero_not_one h0X h1X, nonConst_of_not_zero_not_one h0Y h1Y, ?_⟩
      constructor
      · rcases (nonConst_of_not_zero_not_one h0X h1X).1 with ⟨x, hx⟩
        exact ⟨x, by dsimp only; rw [hx, zero_mul]⟩
      · push Not at h0XY; rcases h0XY with ⟨x, hx⟩
        exact ⟨x, (f2_eq_zero_or_one _).resolve_left hx⟩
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
    | origBal _ =>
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
    | origUnbal _ _ _ lgIsRight _ =>
      have hA := ihA hno.1.to_noOpenedInsideNone; have hB := ihB hno.2.to_noOpenedInsideNone
      have hAno := simplifyConst_noOpened M₀ θ η_buf hno.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf hno.2
      cases lgIsRight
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

/-- Every surviving `.origUnbal` node is currently `θ`-unbalanced. -/
def AllUnbalThetaUnbal (θ : ℚ) : TrackedFormula U → Prop
  | .aff _ _ => True
  | .xor A B => A.AllUnbalThetaUnbal θ ∧ B.AllUnbalThetaUnbal θ
  | .capped _ _ => True
  | .mul .opened A B => A.AllUnbalThetaUnbal θ ∧ B.AllUnbalThetaUnbal θ
  | .mul .plain _ _ => True
  | .mul (.origSmall _) _ _ => True
  | .mul (.origBal _) A B => A.AllUnbalThetaUnbal θ ∧ B.AllUnbalThetaUnbal θ
  | .mul (.origUnbal _ _ _ _ _) A B =>
      ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) ∧
      A.AllUnbalThetaUnbal θ ∧ B.AllUnbalThetaUnbal θ

lemma simplifyConst_allUnbalThetaUnbal (M₀ : ℕ) (θ η_buf : ℚ) (T : TrackedFormula U) :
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
    | origBal _ =>
      unfold simplifyConst; dsimp only; split_ifs
      · trivial
      · exact ihB
      · exact ihA
      · trivial
      · exact ⟨ihA, ihB⟩
    | origUnbal _ _ _ lgIsRight _ =>
      cases lgIsRight
      · unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt hbal
        · trivial
        · exact ihA
        · trivial
        · trivial
        · trivial
        · exact ⟨le_of_not_gt hbal, ihA, ihB⟩
      · unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt hbal
        · trivial
        · exact ihB
        · trivial
        · trivial
        · trivial
        · exact ⟨le_of_not_gt hbal, ihA, ihB⟩

lemma simplifyConst_phi_le {d M₀ base curStep minTag curDep : ℕ} {θ θ_open η_buf : ℚ}
    (hη_le : η_buf ≤ 1) {T : TrackedFormula U}
    (h : TrackInv d M₀ θ_open base curStep minTag curDep T) :
    phi η_buf (T.simplifyConst M₀ θ η_buf) ≤ phi η_buf T := by
  classical
  induction T generalizing minTag curDep with
  | aff _ _ => unfold simplifyConst; split_ifs <;> simp [phi]
  | xor _ _ ihA ihB => exact add_le_add (ihA h.1) (ihB h.2)
  | capped _ _ _ => exact le_rfl
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      have hA := ihA h.1; have hB := ihB h.2
      have hA0 := h.1.phi_nonneg hη_le; have hB0 := h.2.phi_nonneg hη_le
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [phi] <;> linarith
    | plain =>
      have hpl := simplifyConst_allPlain M₀ θ η_buf (show (TrackedFormula.mul .plain A B).AllPlain from ⟨h.2.2.1, h.2.2.2⟩)
      rw [phi_eq_zero_of_allPlain η_buf hpl]; exact le_rfl
    | origSmall s₀ =>
      have h0 : 0 ≤ (1 - η_buf) * (s₀ : ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
      have hApl := simplifyConst_allPlain M₀ θ η_buf h.2.2.2.1
      have hBpl := simplifyConst_allPlain M₀ θ η_buf h.2.2.2.2
      unfold simplifyConst; dsimp only; split_ifs
      · simpa [phi] using h0
      · rw [phi_eq_zero_of_allPlain η_buf hBpl]; exact h0
      · rw [phi_eq_zero_of_allPlain η_buf hApl]; exact h0
      · exact le_rfl
    | origBal _ =>
      have hA := ihA h.2.2.2.2.2.2.2.1; have hB := ihB h.2.2.2.2.2.2.2.2
      have hA0 := h.2.2.2.2.2.2.2.1.phi_nonneg hη_le
      have hB0 := h.2.2.2.2.2.2.2.2.phi_nonneg hη_le
      unfold simplifyConst; dsimp only; split_ifs <;> simp only [phi] <;> linarith
    | origUnbal s₀ sMin₀ sLg₀ lgIsRight _ =>
      have h0 : 0 ≤ (1 - η_buf) * (s₀ : ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
      have hsub_nn : (0 : ℚ) ≤ ((s₀ - sLg₀ : ℕ) : ℚ) := Nat.cast_nonneg _
      cases lgIsRight
      · have hA := ihA h.2.2.2.2.2.2.2.2.2.2.2.2
        unfold simplifyConst; dsimp only; split_ifs
        · exact le_trans h0 (le_max_left _ _)
        · simp only [phi, Bool.false_eq_true, ↓reduceIte]
          exact le_trans (by linarith) (le_max_right _ _)
        · simp only [phi]; exact le_max_left _ _
        · exact le_trans h0 (le_max_left _ _)
        · simp only [phi]; exact le_max_left _ _
        · simp only [phi, Bool.false_eq_true, ↓reduceIte]
          exact max_le_max le_rfl (by linarith)
      · have hB := ihB h.2.2.2.2.2.2.2.2.2.2.2.2
        unfold simplifyConst; dsimp only; split_ifs
        · exact le_trans h0 (le_max_left _ _)
        · simp only [phi, ↓reduceIte]
          exact le_trans (by linarith) (le_max_right _ _)
        · simp only [phi]; exact le_max_left _ _
        · exact le_trans h0 (le_max_left _ _)
        · simp only [phi]; exact le_max_left _ _
        · simp only [phi, ↓reduceIte]
          exact max_le_max le_rfl (by linarith)

lemma simplifyConst_trackInv {d M₀ base curStep minTag curDep : ℕ} {θ θ_open η_buf : ℚ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hη_le : η_buf ≤ 1) (hθo_eq : θ_open = (1 - η_buf) * θ)
    {T : TrackedFormula U}
    (h : TrackInv d M₀ θ_open base curStep minTag curDep T) :
    TrackInv d M₀ θ_open base curStep minTag curDep (T.simplifyConst M₀ θ η_buf) := by
  classical
  induction T generalizing minTag curDep with
  | aff _ _ => unfold simplifyConst; split_ifs <;> exact h
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped cap body _ =>
    dsimp only [TrackInv] at h ⊢
    have hno := h.2.2.1.to_noOpenedInsideNone
    have hsz : (body.simplifyConst M₀ θ η_buf).andSize ≤ body.andSize :=
      simplifyConst_andSize_le M₀ θ η_buf hno
    have hszQ : ((body.simplifyConst M₀ θ η_buf).andSize : ℚ) ≤ (body.andSize : ℚ) := by
      exact_mod_cast hsz
    have hdep := simplifyConst_openDepth_le_of_allPlainOrOpened M₀ θ η_buf h.2.2.1
    exact ⟨h.1, le_trans hszQ h.2.1, simplifyConst_allPlainOrOpened M₀ θ η_buf h.2.2.1, by omega⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      have hA := ihA h.1; have hB := ihB h.2
      unfold simplifyConst; dsimp only; split_ifs
      · have := hA.openDepth_add_le; dsimp only [TrackInv]; omega
      · exact hB.mono_curDep (Nat.le_succ curDep)
      · exact hA.mono_curDep (Nat.le_succ curDep)
      · exact ⟨hA, hB⟩
    | plain =>
      dsimp only [TrackInv] at h
      have hApl := simplifyConst_allPlain M₀ θ η_buf h.2.2.1
      have hBpl := simplifyConst_allPlain M₀ θ η_buf h.2.2.2
      have hAsz := simplifyConst_andSize_le M₀ θ η_buf h.2.2.1.to_noOpened.to_noOpenedInsideNone
      have hBsz := simplifyConst_andSize_le M₀ θ η_buf h.2.2.2.to_noOpened.to_noOpenedInsideNone
      unfold simplifyConst; dsimp only; split_ifs
      · exact h.1
      · exact TrackInv.of_allPlain_lt hBpl (by omega) h.1
      · exact TrackInv.of_allPlain_lt hApl (by omega) h.1
      · exact ⟨h.1, by omega, hApl, hBpl⟩
    | origSmall s₀ =>
      dsimp only [TrackInv] at h
      have hApl := simplifyConst_allPlain M₀ θ η_buf h.2.2.2.1
      have hBpl := simplifyConst_allPlain M₀ θ η_buf h.2.2.2.2
      have hAsz := simplifyConst_andSize_le M₀ θ η_buf h.2.2.2.1.to_noOpened.to_noOpenedInsideNone
      have hBsz := simplifyConst_andSize_le M₀ θ η_buf h.2.2.2.2.to_noOpened.to_noOpenedInsideNone
      unfold simplifyConst; dsimp only; split_ifs
      · exact h.1
      · exact TrackInv.of_allPlain_lt hBpl (by omega) h.1
      · exact TrackInv.of_allPlain_lt hApl (by omega) h.1
      · exact ⟨h.1, by omega, h.2.2.1, hApl, hBpl⟩
    | origBal k =>
      dsimp only [TrackInv] at h
      have hA := ihA h.2.2.2.2.2.2.2.1; have hB := ihB h.2.2.2.2.2.2.2.2
      have hAno := simplifyConst_noOpened M₀ θ η_buf h.2.2.2.2.2.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf h.2.2.2.2.2.2.1
      unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt
      · exact h.2.2.2.1
      · exact hB.mono_minTag (by omega)
      · exact hA.mono_minTag (by omega)
      · refine ⟨h.2.2.2.1, ?_, toPlain_allPlain _, toPlain_allPlain _⟩
        rw [toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno]; exact hlt
      · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega, hAno, hBno, hA, hB⟩
    | origUnbal s₀ sMin₀ sLg₀ lgIsRight k =>
      dsimp only [TrackInv] at h
      have hAno := simplifyConst_noOpened M₀ θ η_buf h.2.2.2.2.2.2.2.2.2.2.1
      have hBno := simplifyConst_noOpened M₀ θ η_buf h.2.2.2.2.2.2.2.2.2.2.2.1
      have hAsz := simplifyConst_andSize_le M₀ θ η_buf h.2.2.2.2.2.2.2.2.2.2.1.to_noOpenedInsideNone
      have hBsz := simplifyConst_andSize_le M₀ θ η_buf h.2.2.2.2.2.2.2.2.2.2.2.1.to_noOpenedInsideNone
      have hcap_nn : 0 ≤ (1 - η_buf) * (s₀ : ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg s₀)
      have hsMin_θo : ((sMin₀ + 1 : ℕ) : ℚ) ≤ θ_open * (s₀ : ℚ) := h.2.2.2.2.2.2.1
      have hθo_le_cap : θ_open * (s₀ : ℚ) ≤ (1 - η_buf) * (s₀ : ℚ) := by
        rw [hθo_eq]; nlinarith [hcap_nn, hθ_le]
      cases lgIsRight
      · have hBmin : B.andSize ≤ sMin₀ := h.2.2.2.2.2.2.2.1
        unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt hbal
        · exact h.2.2.2.1
        · exact (ihA h.2.2.2.2.2.2.2.2.2.2.2.2).mono_minTag h.1
        · -- Case (b): `A' ≡ 1 → .capped ((1 - η_buf) * s₀) B'.toPlain`!
          have hleQ : ((B.simplifyConst M₀ θ η_buf).toPlain.andSize : ℚ) ≤ ((sMin₀ + 1 : ℕ) : ℚ) := by
            rw [toPlain_andSize_of_noOpened hBno]; exact_mod_cast (show _ ≤ sMin₀ + 1 by omega)
          refine ⟨hcap_nn, by linarith, (toPlain_allPlain _).to_allPlainOrOpened, ?_⟩
          rw [(toPlain_allPlain _).to_noOpened.openDepth_eq_zero, zero_add]; exact h.2.2.2.1
        · refine ⟨h.2.2.2.1, ?_, toPlain_allPlain _, toPlain_allPlain _⟩
          rw [toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno]; exact hlt
        · -- Case (a): `θ`-balanced flip!
          have hmin_le : min (A.simplifyConst M₀ θ η_buf).andSize (B.simplifyConst M₀ θ η_buf).andSize ≤ sMin₀ :=
            le_trans (min_le_right _ _) (le_trans hBsz hBmin)
          have hmin_leQ : ((min (A.simplifyConst M₀ θ η_buf).andSize
              (B.simplifyConst M₀ θ η_buf).andSize + 1 : ℕ) : ℚ) ≤ ((sMin₀ + 1 : ℕ) : ℚ) := by
            exact_mod_cast Nat.add_le_add_right hmin_le 1
          have hsz_cap : (((A.simplifyConst M₀ θ η_buf).andSize +
              (B.simplifyConst M₀ θ η_buf).andSize + 1 : ℕ) : ℚ) ≤ (1 - η_buf) * (s₀ : ℚ) := by
            rw [hθo_eq] at hsMin_θo; nlinarith
          refine ⟨hcap_nn, ?_, ⟨toPlain_allPlain _, toPlain_allPlain _⟩, ?_⟩
          · simpa only [andSize_mul, toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno] using hsz_cap
          · simp [toOpen, OpenFormula.openDepth]; exact h.2.2.2.1
        · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega, by omega, hsMin_θo,
            le_trans hBsz hBmin, h.2.2.2.2.2.2.2.2.1,
            simplifyConst_allPlain M₀ θ η_buf h.2.2.2.2.2.2.2.2.2.1, hAno, hBno,
            ihA h.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · have hAmin : A.andSize ≤ sMin₀ := h.2.2.2.2.2.2.2.1
        unfold simplifyConst; dsimp only; split_ifs with h0 h1 h2 hlt hbal
        · exact h.2.2.2.1
        · exact (ihB h.2.2.2.2.2.2.2.2.2.2.2.2).mono_minTag h.1
        · -- Case (b): `B' ≡ 1 → .capped ((1 - η_buf) * s₀) A'.toPlain`!
          have hleQ : ((A.simplifyConst M₀ θ η_buf).toPlain.andSize : ℚ) ≤ ((sMin₀ + 1 : ℕ) : ℚ) := by
            rw [toPlain_andSize_of_noOpened hAno]; exact_mod_cast (show _ ≤ sMin₀ + 1 by omega)
          refine ⟨hcap_nn, by linarith, (toPlain_allPlain _).to_allPlainOrOpened, ?_⟩
          rw [(toPlain_allPlain _).to_noOpened.openDepth_eq_zero, zero_add]; exact h.2.2.2.1
        · refine ⟨h.2.2.2.1, ?_, toPlain_allPlain _, toPlain_allPlain _⟩
          rw [toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno]; exact hlt
        · -- Case (a): `θ`-balanced flip!
          have hmin_le : min (A.simplifyConst M₀ θ η_buf).andSize (B.simplifyConst M₀ θ η_buf).andSize ≤ sMin₀ :=
            le_trans (min_le_left _ _) (le_trans hAsz hAmin)
          have hmin_leQ : ((min (A.simplifyConst M₀ θ η_buf).andSize
              (B.simplifyConst M₀ θ η_buf).andSize + 1 : ℕ) : ℚ) ≤ ((sMin₀ + 1 : ℕ) : ℚ) := by
            exact_mod_cast Nat.add_le_add_right hmin_le 1
          have hsz_cap : (((A.simplifyConst M₀ θ η_buf).andSize +
              (B.simplifyConst M₀ θ η_buf).andSize + 1 : ℕ) : ℚ) ≤ (1 - η_buf) * (s₀ : ℚ) := by
            rw [hθo_eq] at hsMin_θo; nlinarith
          refine ⟨hcap_nn, ?_, ⟨toPlain_allPlain _, toPlain_allPlain _⟩, ?_⟩
          · simpa only [andSize_mul, toPlain_andSize_of_noOpened hAno, toPlain_andSize_of_noOpened hBno] using hsz_cap
          · simp [toOpen, OpenFormula.openDepth]; exact h.2.2.2.1
        · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega, by omega, hsMin_θo,
            le_trans hAsz hAmin, h.2.2.2.2.2.2.2.2.1,
            simplifyConst_allPlain M₀ θ η_buf h.2.2.2.2.2.2.2.2.2.1, hAno, hBno,
            ihB h.2.2.2.2.2.2.2.2.2.2.2.2⟩

end TrackedFormula

end Part3C_TrackedSimplifyConst

/-! ### Part 3D: `TrackedCtx`, Step 1 Unbalanced Quiescence, Step 2 Opening, and Phase `t.2` -/

section Part3D_PhaseT2AndRoundShrinkage

universe u

/-- Single-hole context descending ONLY through `.xor`, `.mul .opened`, and `.capped` (i.e., to
maximal unmarked gates of a `TrackedFormula U`). -/
inductive TrackedCtx (U : Type u) [AddCommGroup U] [Module F2 U] : Type u
  | hole
  | xorL (C : TrackedCtx U) (R : TrackedFormula U)
  | xorR (L : TrackedFormula U) (C : TrackedCtx U)
  | openL (C : TrackedCtx U) (R : TrackedFormula U)
  | openR (L : TrackedFormula U) (C : TrackedCtx U)
  | cap (c : ℚ) (C : TrackedCtx U)

namespace TrackedCtx

variable {U : Type u} [AddCommGroup U] [Module F2 U]

def plug : TrackedCtx U → TrackedFormula U → TrackedFormula U
  | .hole, H => H
  | .xorL C R, H => .xor (C.plug H) R
  | .xorR L C, H => .xor L (C.plug H)
  | .openL C R, H => .mul .opened (C.plug H) R
  | .openR L C, H => .mul .opened L (C.plug H)
  | .cap c C, H => .capped c (C.plug H)

def holeDepth : TrackedCtx U → ℕ
  | .hole => 0
  | .xorL C _ => C.holeDepth
  | .xorR _ C => C.holeDepth
  | .openL C _ => 1 + C.holeDepth
  | .openR _ C => 1 + C.holeDepth
  | .cap _ C => C.holeDepth

lemma plug_eval_congr (C : TrackedCtx U) {H₁ H₂ : TrackedFormula U} {x : U}
    (h : H₁.eval x = H₂.eval x) : (C.plug H₁).eval x = (C.plug H₂).eval x := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => simp [plug, ih]
  | xorR _ _ ih => simp [plug, ih]
  | openL _ _ ih => simp [plug, ih]
  | openR _ _ ih => simp [plug, ih]
  | cap _ _ ih => exact ih

lemma plug_andSize_sub (C : TrackedCtx U) (H₁ H₂ : TrackedFormula U) :
    (C.plug H₁).andSize + H₂.andSize = (C.plug H₂).andSize + H₁.andSize := by
  induction C with
  | hole => simp [plug]; omega
  | xorL _ _ ih => simp only [plug, TrackedFormula.andSize_xor]; omega
  | xorR _ _ ih => simp only [plug, TrackedFormula.andSize_xor]; omega
  | openL _ _ ih => simp only [plug, TrackedFormula.andSize_mul]; omega
  | openR _ _ ih => simp only [plug, TrackedFormula.andSize_mul]; omega
  | cap _ _ ih => simp only [plug, TrackedFormula.andSize_capped]; exact ih

lemma plug_allNonDeg_hole (C : TrackedCtx U) {H : TrackedFormula U}
    (h : (C.plug H).toOpen.AllNonDeg) : H.toOpen.AllNonDeg := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | openL _ _ ih => exact ih h.1
  | openR _ _ ih => exact ih h.2.1
  | cap _ _ ih => exact ih h

lemma plug_allPlainOrOpened_replace_aff (C : TrackedCtx U) {H : TrackedFormula U}
    (h : (C.plug H).AllPlainOrOpened) : (C.plug (.aff 0 0)).AllPlainOrOpened := by
  induction C with
  | hole => trivial
  | xorL _ _ ih => exact ⟨ih h.1, h.2⟩
  | xorR _ _ ih => exact ⟨h.1, ih h.2⟩
  | openL _ _ ih => exact ⟨ih h.1, h.2⟩
  | openR _ _ ih => exact ⟨h.1, ih h.2⟩
  | cap _ _ _ => exact False.elim h

lemma plug_openDepth_replace_aff (C : TrackedCtx U) (H : TrackedFormula U) :
    (C.plug (.aff 0 0)).toOpen.openDepth ≤ (C.plug H).toOpen.openDepth := by
  induction C with
  | hole => simp [plug, TrackedFormula.toOpen, OpenFormula.openDepth]
  | xorL _ _ ih => simp only [plug, TrackedFormula.toOpen, OpenFormula.openDepth]; omega
  | xorR _ _ ih => simp only [plug, TrackedFormula.toOpen, OpenFormula.openDepth]; omega
  | openL _ _ ih => simp only [plug, TrackedFormula.toOpen, OpenFormula.openDepth]; omega
  | openR _ _ ih => simp only [plug, TrackedFormula.toOpen, OpenFormula.openDepth]; omega
  | cap _ _ ih => exact ih

lemma plug_phi_replace_aff (η_buf : ℚ) (C : TrackedCtx U) {H : TrackedFormula U}
    (hH : 0 ≤ TrackedFormula.phi η_buf H) :
    TrackedFormula.phi η_buf (C.plug (.aff 0 0)) ≤ TrackedFormula.phi η_buf (C.plug H) := by
  induction C with
  | hole => simpa [plug, TrackedFormula.phi] using hH
  | xorL _ _ ih => simp only [plug, TrackedFormula.phi]; linarith
  | xorR _ _ ih => simp only [plug, TrackedFormula.phi]; linarith
  | openL _ _ ih => simp only [plug, TrackedFormula.phi]; linarith
  | openR _ _ ih => simp only [plug, TrackedFormula.phi]; linarith
  | cap _ _ _ => exact le_rfl

lemma plug_trackInv_replace_aff {d M₀ base curStep minTag : ℕ} {θ_open : ℚ}
    (C : TrackedCtx U) {curDep : ℕ} {H : TrackedFormula U}
    (hdep : C.holeDepth + curDep ≤ base + curStep)
    (h : TrackedFormula.TrackInv d M₀ θ_open base curStep minTag curDep (C.plug H)) :
    TrackedFormula.TrackInv d M₀ θ_open base curStep minTag curDep (C.plug (.aff 0 0)) := by
  induction C generalizing curDep with
  | hole => simpa [TrackedCtx.holeDepth, TrackedCtx.plug, TrackedFormula.TrackInv] using hdep
  | xorL _ _ ih => exact ⟨ih hdep h.1, h.2⟩
  | xorR _ _ ih => exact ⟨h.1, ih hdep h.2⟩
  | openL _ _ ih =>
    simp only [holeDepth] at hdep
    exact ⟨ih (by omega) h.1, h.2⟩
  | openR _ _ ih =>
    simp only [holeDepth] at hdep
    exact ⟨h.1, ih (by omega) h.2⟩
  | cap c C' _ =>
    dsimp only [TrackedCtx.plug, TrackedFormula.TrackInv] at h ⊢
    have hsub := plug_andSize_sub C' (.aff 0 0) H
    have hsz : (C'.plug (.aff 0 0)).andSize ≤ (C'.plug H).andSize := by
      simp only [TrackedFormula.andSize_aff] at hsub; omega
    have hszQ : ((C'.plug (.aff 0 0)).andSize : ℚ) ≤ ((C'.plug H).andSize : ℚ) := by
      exact_mod_cast hsz
    have hodep := plug_openDepth_replace_aff C' H
    exact ⟨h.1, le_trans hszQ h.2.1, plug_allPlainOrOpened_replace_aff C' h.2.2.1, by omega⟩

end TrackedCtx

namespace TrackedFormula

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- Predicate asserting that every maximal unmarked gate at depth `≤ maxDep` of size `≥ M₀`
is `θ`-balanced. -/
def AllMaxBigBalAtDepth (M₀ maxDep : ℕ) (θ : ℚ) : ℕ → TrackedFormula U → Prop
  | _, .aff _ _ => True
  | d, .xor A B => A.AllMaxBigBalAtDepth M₀ maxDep θ d ∧ B.AllMaxBigBalAtDepth M₀ maxDep θ d
  | d, .capped _ body => body.AllMaxBigBalAtDepth M₀ maxDep θ d
  | d, .mul .opened A B => A.AllMaxBigBalAtDepth M₀ maxDep θ (d + 1) ∧ B.AllMaxBigBalAtDepth M₀ maxDep θ (d + 1)
  | d, .mul _ A B =>
      let s := A.andSize + B.andSize + 1
      d ≤ maxDep → M₀ ≤ s → θ * (s : ℚ) < ((min A.andSize B.andSize + 1 : ℕ) : ℚ)

private lemma exists_trackedCtx_of_not_allMaxBigBalAtDepth
    {M₀ maxDep : ℕ} {θ : ℚ} :
    ∀ {curDep : ℕ} {T : TrackedFormula U},
      ¬ T.AllMaxBigBalAtDepth M₀ maxDep θ curDep →
      ∃ (C : TrackedCtx U) (tag : TrackTag) (A B : TrackedFormula U),
        tag ≠ .opened ∧
        T = C.plug (.mul tag A B) ∧
        C.holeDepth + curDep ≤ maxDep ∧
        M₀ ≤ A.andSize + B.andSize + 1 ∧
        ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) := by
  intro curDep T
  induction T generalizing curDep with
  | aff _ _ => intro h; exact False.elim (h trivial)
  | xor A B ihA ihB =>
    intro hnot
    by_cases hA : A.AllMaxBigBalAtDepth M₀ maxDep θ curDep
    · have hB : ¬ B.AllMaxBigBalAtDepth M₀ maxDep θ curDep := fun hB => hnot ⟨hA, hB⟩
      rcases ihB hB with ⟨C, tag, X, Y, hne, rfl, hd, hbig, hunb⟩
      exact ⟨.xorR A C, tag, X, Y, hne, rfl, hd, hbig, hunb⟩
    · rcases ihA hA with ⟨C, tag, X, Y, hne, rfl, hd, hbig, hunb⟩
      exact ⟨.xorL C B, tag, X, Y, hne, rfl, hd, hbig, hunb⟩
  | capped cap body ih =>
    intro hnot
    rcases ih hnot with ⟨C, tag, X, Y, hne, rfl, hd, hbig, hunb⟩
    exact ⟨.cap cap C, tag, X, Y, hne, rfl, hd, hbig, hunb⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      intro hnot
      by_cases hA : A.AllMaxBigBalAtDepth M₀ maxDep θ (curDep + 1)
      · have hB : ¬ B.AllMaxBigBalAtDepth M₀ maxDep θ (curDep + 1) := fun hB => hnot ⟨hA, hB⟩
        rcases ihB hB with ⟨C, t, X, Y, hne, rfl, hd, hbig, hunb⟩
        exact ⟨.openR A C, t, X, Y, hne, rfl, by simp [TrackedCtx.holeDepth]; omega, hbig, hunb⟩
      · rcases ihA hA with ⟨C, t, X, Y, hne, rfl, hd, hbig, hunb⟩
        exact ⟨.openL C B, t, X, Y, hne, rfl, by simp [TrackedCtx.holeDepth]; omega, hbig, hunb⟩
    | _ =>
      intro hnot
      have hd : curDep ≤ maxDep := by
        by_contra hlt; exact hnot (fun h => absurd h hlt)
      have hbig : M₀ ≤ A.andSize + B.andSize + 1 := by
        by_contra hlt; exact hnot (fun _ h => absurd h hlt)
      have hunb : ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤
          θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) := by
        by_contra hgt; exact hnot (fun _ _ => lt_of_not_ge hgt)
      exact ⟨.hole, _, A, B, by simp, rfl, by simpa [TrackedCtx.holeDepth] using hd, hbig, hunb⟩

/-- No `.origUnbal` gate appears at top level (outside `.origBal`/`.origUnbal`). -/
def NoTopOrigUnbal : TrackedFormula U → Prop
  | .aff _ _ => True
  | .xor A B => A.NoTopOrigUnbal ∧ B.NoTopOrigUnbal
  | .capped _ _ => True
  | .mul .opened A B => A.NoTopOrigUnbal ∧ B.NoTopOrigUnbal
  | .mul (.origUnbal _ _ _ _ _) _ _ => False
  | .mul _ _ _ => True

lemma noTopOrigUnbal_mapLin {X Y : Type u} [AddCommGroup X] [Module F2 X]
    [AddCommGroup Y] [Module F2 Y] (φ : Y →ₗ[F2] X) {T : TrackedFormula X}
    (h : T.NoTopOrigUnbal) : (T.mapLin φ).NoTopOrigUnbal := by
  induction T with
  | aff _ _ => trivial
  | xor _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | capped _ _ _ => trivial
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => exact ⟨ihA h.1, ihB h.2⟩
    | origUnbal _ _ _ _ _ => exact False.elim h
    | _ => trivial

lemma noTopOrigUnbal_of_quiescent {d M₀ base curStep minTag : ℕ} {θ θ_open : ℚ} :
    ∀ {curDep : ℕ} {T : TrackedFormula U},
      TrackInv d M₀ θ_open base curStep minTag curDep T →
      T.AllUnbalThetaUnbal θ →
      T.AllMaxBigBalAtDepth M₀ (base + curStep) θ curDep →
      T.NoTopOrigUnbal := by
  intro curDep T
  induction T generalizing curDep with
  | aff _ _ => intro _ _ _; trivial
  | xor _ _ ihA ihB => intro hI hU hB; exact ⟨ihA hI.1 hU.1 hB.1, ihB hI.2 hU.2 hB.2⟩
  | capped _ _ _ => intro _ _ _; trivial
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => intro hI hU hB; exact ⟨ihA hI.1 hU.1 hB.1, ihB hI.2 hU.2 hB.2⟩
    | origUnbal _ _ _ _ _ =>
      intro hI hU hB
      have hbal : θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) <
          ((min A.andSize B.andSize + 1 : ℕ) : ℚ) := hB hI.2.2.2.1 hI.2.2.2.2.1
      have hunb : ((min A.andSize B.andSize + 1 : ℕ) : ℚ) ≤
          θ * ((A.andSize + B.andSize + 1 : ℕ) : ℚ) := hU.1
      exact absurd hbal (not_lt_of_ge hunb)
    | _ => intro _ _ _; trivial

/-- **Phase `t.2` Step 1 (`step1_unbal_quiescence`):**
At step `curStep`, iteratively simplifies constants and kills EVERY maximal big unmarked
`θ`-unbalanced gate at depth `≤ base + curStep` at codimension `≤ θ * s ≤ α_main * s`, preserving
`TrackInv`, decreasing `phi`, and terminating with `NoTopOrigUnbal T'`! -/
private lemma step1_unbal_quiescence
    {d M₀ base curStep : ℕ} {θ θ_open η_buf α_main : ℚ}
    (hM₀_pos : 1 ≤ M₀) (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1)
    (hη_le : η_buf ≤ 1) (hθo_eq : θ_open = (1 - η_buf) * θ)
    (hθ_le_α : θ ≤ α_main) :
    ∀ (S_bound : ℕ)
      {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (T : TrackedFormula V),
      T.andSize ≤ S_bound →
      TrackInv d M₀ θ_open base curStep curStep 0 T →
      ∃ (a : V) (W : Submodule F2 V) (c : ℕ) (T' : TrackedFormula W),
        Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
        (∀ w : W, T'.eval w = T.eval (a + w.val)) ∧
        T'.andSize ≤ T.andSize ∧
        phi η_buf T' ≤ phi η_buf T ∧
        TrackInv d M₀ θ_open base curStep curStep 0 T' ∧
        T'.NoTopOrigUnbal ∧
        (c : ℝ) ≤ (α_main : ℝ) * ((T.andSize - T'.andSize : ℕ) : ℝ) := by
  have hα_nnR : (0 : ℝ) ≤ (α_main : ℝ) := by exact_mod_cast le_trans (le_of_lt hθ_pos) hθ_le_α
  intro S_bound
  induction S_bound using Nat.strongRecOn with
  | ind S_bound ih =>
    intro V _ _ _ T hS_bd hI
    let T₀ : TrackedFormula V := T.simplifyConst M₀ θ η_buf
    have hT_no := hI.to_noOpenedInsideNone
    have hT₀_eval : ∀ x : V, T₀.eval x = T.eval x := simplifyConst_eval M₀ θ η_buf hT_no
    have hT₀_sz : T₀.andSize ≤ T.andSize := simplifyConst_andSize_le M₀ θ η_buf hT_no
    have hT₀_phi : phi η_buf T₀ ≤ phi η_buf T := simplifyConst_phi_le hη_le hI
    have hT₀_I : TrackInv d M₀ θ_open base curStep curStep 0 T₀ :=
      simplifyConst_trackInv hθ_pos hθ_le1 hη_le hθo_eq hI
    have hT₀_nd : T₀.toOpen.AllNonDeg := simplifyConst_allNonDeg M₀ θ η_buf hT_no
    have hT₀_unb : T₀.AllUnbalThetaUnbal θ := simplifyConst_allUnbalThetaUnbal M₀ θ η_buf T
    by_cases hbal : T₀.AllMaxBigBalAtDepth M₀ (base + curStep) θ 0
    · let φ : (⊤ : Submodule F2 V) →ₗ[F2] V := (⊤ : Submodule F2 V).subtype
      refine ⟨0, ⊤, 0, T₀.mapLin φ, by rw [finrank_top, add_zero], fun w => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [mapLin_eval, zero_add]; exact hT₀_eval w.val
      · rw [mapLin_andSize]; exact hT₀_sz
      · rw [phi_mapLin]; exact hT₀_phi
      · exact hT₀_I.mapLin φ
      · exact noTopOrigUnbal_mapLin φ (noTopOrigUnbal_of_quiescent hT₀_I hT₀_unb hbal)
      · simp; positivity
    · rcases exists_trackedCtx_of_not_allMaxBigBalAtDepth hbal with
        ⟨C, tag, A, B, hne, hT₀_eq, hC_dep, hQ_big, hQ_unb⟩
      set Q : TrackedFormula V := .mul tag A B
      set sQ : ℕ := A.andSize + B.andSize + 1
      have hQ_sz : Q.andSize = sQ := andSize_mul tag A B
      have hQ_nd : Q.toOpen.AllNonDeg := by
        rw [hT₀_eq] at hT₀_nd; exact C.plug_allNonDeg_hole hT₀_nd
      have hQ_toOpen : Q.toOpen = .mul .none A.toOpen B.toOpen := by
        cases tag with
        | opened => exact absurd rfl hne
        | _ => rfl
      rw [hQ_toOpen] at hQ_nd
      let sm : TrackedFormula V := if A.andSize ≤ B.andSize then A else B
      have hsm_sz : sm.andSize = min A.andSize B.andSize := by
        dsimp only [sm]; split_ifs with h
        · exact (min_eq_left h).symm
        · exact (min_eq_right (le_of_not_ge h)).symm
      have hsm_att0 : ∃ x : V, sm.eval x = 0 := by
        dsimp only [sm]; split_ifs
        · exact hQ_nd.2.2.1.1
        · exact hQ_nd.2.2.2.1.1
      rcases shared_formula_hasConstRestriction sm.toOpen.toShared hsm_att0 with ⟨a₁, W₁, hdim₁, hsm0⟩
      set Δc : ℕ := sm.andSize + 1
      have hΔc_le : (Δc : ℝ) ≤ (α_main : ℝ) * (sQ : ℝ) := by
        have h1 : ((sm.andSize + 1 : ℕ) : ℚ) ≤ θ * (sQ : ℚ) := by rw [hsm_sz]; exact hQ_unb
        have h2 : ((sm.andSize + 1 : ℕ) : ℚ) ≤ α_main * (sQ : ℚ) :=
          le_trans h1 (mul_le_mul_of_nonneg_right hθ_le_α (Nat.cast_nonneg sQ))
        exact_mod_cast h2
      have hQ0 : ∀ w : W₁, Q.eval (a₁ + w.val) = 0 := by
        intro w; rw [eval_mul]
        have h0 : sm.eval (a₁ + w.val) = 0 := hsm0 w
        dsimp only [sm] at h0; split_ifs at h0
        · rw [h0, zero_mul]
        · rw [h0, mul_zero]
      let T₁ : TrackedFormula W₁ := (C.plug (.aff 0 0)).restrictSub a₁ W₁
      have hT₁_sz_eq : T₁.andSize + sQ = T₀.andSize := by
        dsimp only [T₁]; rw [restrictSub_andSize]
        have hsub := C.plug_andSize_sub (.aff 0 0) Q
        rw [← hT₀_eq] at hsub; simpa [andSize_aff, hQ_sz] using hsub
      have hT₁_lt : T₁.andSize < S_bound := by omega
      have hT₁_eval : ∀ w : W₁, T₁.eval w = T.eval (a₁ + w.val) := by
        intro w; dsimp only [T₁]
        rw [restrictSub_eval, ← hT₀_eval, hT₀_eq]
        exact C.plug_eval_congr (by simp [hQ0 w])
      have hT₁_I : TrackInv d M₀ θ_open base curStep curStep 0 T₁ := by
        dsimp only [T₁]
        rw [hT₀_eq] at hT₀_I
        exact (C.plug_trackInv_replace_aff hC_dep hT₀_I).restrictSub a₁ W₁
      have hT₁_phi : phi η_buf T₁ ≤ phi η_buf T := by
        have hplug_le : ∀ (C' : TrackedCtx V) {curDep' : ℕ} {H' : TrackedFormula V},
            TrackInv d M₀ θ_open base curStep curStep curDep' (C'.plug H') →
            phi η_buf (C'.plug (.aff 0 0)) ≤ phi η_buf (C'.plug H') := by
          intro C'
          induction C' with
          | hole => intro _ _ hH; simpa [TrackedCtx.plug, phi] using hH.phi_nonneg hη_le
          | xorL _ _ ihC => intro _ _ hH; simp only [TrackedCtx.plug, phi]; linarith [ihC hH.1]
          | xorR _ _ ihC => intro _ _ hH; simp only [TrackedCtx.plug, phi]; linarith [ihC hH.2]
          | openL _ _ ihC => intro _ _ hH; simp only [TrackedCtx.plug, phi]; linarith [ihC hH.1]
          | openR _ _ ihC => intro _ _ hH; simp only [TrackedCtx.plug, phi]; linarith [ihC hH.2]
          | cap _ _ _ => intro _ _ _; exact le_rfl
        dsimp only [T₁]; rw [phi_restrictSub]
        rw [hT₀_eq] at hT₀_I
        have h1 := hplug_le C hT₀_I
        rw [← hT₀_eq] at h1
        exact le_trans h1 hT₀_phi
      obtain ⟨a₂, W₂, c₂, T', hdim₂, hT'_eval, hT'_sz, hT'_phi, hT'_I, hT'_nu, hc₂_le⟩ :=
        ih T₁.andSize hT₁_lt T₁ le_rfl hT₁_I
      let e : W₂ ≃ₗ[F2] (W₂.map W₁.subtype : Submodule F2 V) :=
        Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      let W : Submodule F2 V := W₂.map W₁.subtype
      have hdimW : Module.finrank F2 V ≤ Module.finrank F2 W + (Δc + c₂) := by
        have h1 : Module.finrank F2 W = Module.finrank F2 W₂ :=
          Submodule.finrank_map_subtype_eq W₁ W₂
        change Module.finrank F2 V ≤ Module.finrank F2 W₁ + Δc at hdim₁
        omega
      let T_out : TrackedFormula W := T'.mapLin e.symm.toLinearMap
      refine ⟨a₁ + a₂.val, W, Δc + c₂, T_out, hdimW, fun w => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [T_out]
        rw [mapLin_eval, hT'_eval, hT₁_eval]
        have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
        have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
        have hpt : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
          rw [← hew, hval, Submodule.coe_add, add_assoc]
        change T.eval (a₁ + (a₂ + (e.symm w).val).val) = T.eval (a₁ + a₂.val + w.val)
        rw [hpt]
      · dsimp only [T_out]; rw [mapLin_andSize]; omega
      · dsimp only [T_out]; rw [phi_mapLin]; exact le_trans hT'_phi hT₁_phi
      · exact hT'_I.mapLin e.symm.toLinearMap
      · exact noTopOrigUnbal_mapLin e.symm.toLinearMap hT'_nu
      · dsimp only [T_out]; rw [mapLin_andSize]
        have hdrop : sQ + (T₁.andSize - T'.andSize) ≤ T.andSize - T'.andSize := by omega
        have hdropR : (sQ : ℝ) + ((T₁.andSize - T'.andSize : ℕ) : ℝ) ≤
            ((T.andSize - T'.andSize : ℕ) : ℝ) := by exact_mod_cast hdrop
        rw [Nat.cast_add]
        nlinarith only [hΔc_le, hc₂_le, hdropR, hα_nnR]

/-- **Phase `t.2` Step 2 (`openAllAtDepth`):**
Simultaneously opens EVERY maximal big unmarked gate at depth `≤ maxDep` (including big `.plain`
gates inside `.capped` subtrees and every top-level `.origBal` gate!), advancing `curStep → curStep + 1`
at ZERO codimension cost! -/
def openAllAtDepth (M₀ maxDep : ℕ) : ℕ → TrackedFormula U → TrackedFormula U
  | _, .aff L c => .aff L c
  | d, .xor A B => .xor (openAllAtDepth M₀ maxDep d A) (openAllAtDepth M₀ maxDep d B)
  | d, .capped cap body => .capped cap (openAllAtDepth M₀ maxDep d body)
  | d, .mul .opened A B =>
      .mul .opened (openAllAtDepth M₀ maxDep (d + 1) A) (openAllAtDepth M₀ maxDep (d + 1) B)
  | d, .mul .plain A B =>
      if M₀ ≤ A.andSize + B.andSize + 1 ∧ d ≤ maxDep then .mul .opened A B else .mul .plain A B
  | _, .mul (.origSmall s₀) A B => .mul (.origSmall s₀) A B
  | _, .mul (.origBal _) A B => .mul .opened A B
  | _, .mul (.origUnbal _ _ _ _ _) A B => .mul .opened A B

lemma openAllAtDepth_eval (M₀ maxDep : ℕ) :
    ∀ (d : ℕ) (T : TrackedFormula U) (x : U), (openAllAtDepth M₀ maxDep d T).eval x = T.eval x := by
  intro d T
  induction T generalizing d with
  | aff _ _ => intro _; rfl
  | xor _ _ ihA ihB => intro x; simp [openAllAtDepth, ihA, ihB]
  | capped _ _ ih => intro x; exact ih d x
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => intro x; simp [openAllAtDepth, ihA, ihB]
    | plain => intro x; unfold openAllAtDepth; split_ifs <;> simp
    | _ => intro x; simp [openAllAtDepth]

lemma openAllAtDepth_andSize (M₀ maxDep : ℕ) :
    ∀ (d : ℕ) (T : TrackedFormula U), (openAllAtDepth M₀ maxDep d T).andSize = T.andSize := by
  intro d T
  induction T generalizing d with
  | aff _ _ => rfl
  | xor _ _ ihA ihB => simp [openAllAtDepth, ihA, ihB]
  | capped _ _ ih => exact ih d
  | mul tag _ _ ihA ihB =>
    cases tag with
    | opened => simp [openAllAtDepth, ihA, ihB]
    | plain => unfold openAllAtDepth; split_ifs <;> simp
    | _ => simp [openAllAtDepth]

lemma openAllAtDepth_plainOrOpened {M₀ maxDep : ℕ} :
    ∀ {curDep : ℕ} {T : TrackedFormula U},
      T.AllPlainOrOpened →
      T.toOpen.openDepth + curDep ≤ maxDep →
      (openAllAtDepth M₀ maxDep curDep T).AllPlainOrOpened ∧
      (openAllAtDepth M₀ maxDep curDep T).toOpen.openDepth + curDep ≤ maxDep + 1 := by
  intro curDep T
  induction T generalizing curDep with
  | aff _ _ => intro _ hd; exact ⟨trivial, by simp [openAllAtDepth, toOpen, OpenFormula.openDepth] at hd ⊢; omega⟩
  | xor A B ihA ihB =>
    intro hpl hd
    simp only [toOpen, OpenFormula.openDepth] at hd
    have hA := ihA (curDep := curDep) hpl.1 (by omega)
    have hB := ihB (curDep := curDep) hpl.2 (by omega)
    exact ⟨⟨hA.1, hB.1⟩, by simp only [openAllAtDepth, toOpen, OpenFormula.openDepth]; omega⟩
  | capped _ _ _ => intro hpl; exact False.elim hpl
  | mul tag A B ihA ihB =>
    cases tag with
    | opened =>
      intro hpl hd
      simp only [toOpen, OpenFormula.openDepth] at hd
      have hA := ihA (curDep := curDep + 1) hpl.1 (by omega)
      have hB := ihB (curDep := curDep + 1) hpl.2 (by omega)
      exact ⟨⟨hA.1, hB.1⟩, by simp only [openAllAtDepth, toOpen, OpenFormula.openDepth]; omega⟩
    | plain =>
      intro hpl hd
      simp only [toOpen, OpenFormula.openDepth, zero_add] at hd
      unfold openAllAtDepth; split_ifs
      · refine ⟨⟨hpl.1.to_allPlainOrOpened, hpl.2.to_allPlainOrOpened⟩, ?_⟩
        simp only [toOpen, OpenFormula.openDepth, hpl.1.to_noOpened.openDepth_eq_zero,
          hpl.2.to_noOpened.openDepth_eq_zero, max_self]; omega
      · exact ⟨hpl, by simp only [toOpen, OpenFormula.openDepth]; omega⟩
    | _ => intro hpl; exact False.elim hpl

lemma openAllAtDepth_phi_le {d M₀ base curStep : ℕ} {θ_open η_buf : ℚ} :
    ∀ {curDep : ℕ} {T : TrackedFormula U},
      TrackInv d M₀ θ_open base curStep curStep curDep T →
      T.NoTopOrigUnbal →
      phi η_buf (openAllAtDepth M₀ (base + curStep) curDep T) ≤ phi η_buf T := by
  intro curDep T
  induction T generalizing curDep with
  | aff _ _ => intro _ _; exact le_rfl
  | xor _ _ ihA ihB => intro hI hU; exact add_le_add (ihA hI.1 hU.1) (ihB hI.2 hU.2)
  | capped _ _ _ => intro _ _; exact le_rfl
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => intro hI hU; exact add_le_add (ihA hI.1 hU.1) (ihB hI.2 hU.2)
    | plain =>
      intro hI _
      have hnot : ¬ (M₀ ≤ A.andSize + B.andSize + 1 ∧ curDep ≤ base + curStep) := by
        intro h; have := hI.2.1; omega
      simp [openAllAtDepth, hnot]
    | origSmall _ => intro _ _; exact le_rfl
    | origBal _ =>
      intro _ _; simp only [openAllAtDepth, phi]; linarith
    | origUnbal _ _ _ _ _ => intro _ hU; exact False.elim hU

lemma openAllAtDepth_trackInv {d M₀ base curStep : ℕ} {θ_open : ℚ} :
    ∀ {curDep : ℕ} {T : TrackedFormula U},
      TrackInv d M₀ θ_open base curStep curStep curDep T →
      T.NoTopOrigUnbal →
      TrackInv d M₀ θ_open base (curStep + 1) (curStep + 1) curDep
        (openAllAtDepth M₀ (base + curStep) curDep T) := by
  intro curDep T
  induction T generalizing curDep with
  | aff _ _ => intro hI _; exact Nat.le_succ_of_le hI
  | xor _ _ ihA ihB => intro hI hU; exact ⟨ihA hI.1 hU.1, ihB hI.2 hU.2⟩
  | capped cap body _ =>
    intro hI _
    have hpo := openAllAtDepth_plainOrOpened (M₀ := M₀) (maxDep := base + curStep) hI.2.2.1 hI.2.2.2
    refine ⟨hI.1, ?_, hpo.1, by omega⟩
    rw [openAllAtDepth_andSize]; exact hI.2.1
  | mul tag A B ihA ihB =>
    cases tag with
    | opened => intro hI hU; exact ⟨ihA hI.1 hU.1, ihB hI.2 hU.2⟩
    | plain =>
      intro hI _
      dsimp only [TrackInv] at hI
      have hnot : ¬ (M₀ ≤ A.andSize + B.andSize + 1 ∧ curDep ≤ base + curStep) := by
        intro h; have := hI.2.1; omega
      simp only [openAllAtDepth, hnot, ↓reduceIte]
      exact ⟨by omega, hI.2⟩
    | origSmall _ =>
      intro hI _; dsimp only [TrackInv] at hI ⊢; exact ⟨by omega, hI.2⟩
    | origBal k =>
      intro hI _
      dsimp only [TrackInv] at hI
      have hA_sh := hI.2.2.2.2.2.2.2.1.shift_step_and_dep hI.2.2.2.2.2.1 hI.2.2.2.1 (by omega)
      have hB_sh := hI.2.2.2.2.2.2.2.2.shift_step_and_dep hI.2.2.2.2.2.2.1 hI.2.2.2.1 (by omega)
      exact ⟨hA_sh.mono_minTag (by omega), hB_sh.mono_minTag (by omega)⟩
    | origUnbal _ _ _ _ _ => intro _ hU; exact False.elim hU

/-- **Phase `t.2` (`phase_t2_d_steps` — Exact Multiplicative Round Shrinkage!):**
Iterates `d` times (`curStep = 0, ..., d - 1`): Step 1 (kill `θ`-unbalanced at depth `≤ base + curStep`)
followed by Step 2 (open all maximal big unmarked gates at depth `≤ base + curStep`).
Ends at `curStep = d` with:
- `(F'.sumBigUnmarked M₀ : ℚ) ≤ (1 - ε * η_buf) * (F.sumBigUnmarked M₀ : ℚ)`
- `F'.openDepth ≤ base + d`
- `(c : ℝ) ≤ (α_main : ℝ) * ((F.andSize - F'.andSize : ℕ) : ℝ)`! -/
private lemma phase_t2_d_steps
    {d M₀ base : ℕ} {θ θ_open ε η_buf α_main : ℚ}
    (hM₀_pos : 1 ≤ M₀) (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1)
    (hη_nn : 0 ≤ η_buf) (hη_le : η_buf ≤ 1) (hθo_eq : θ_open = (1 - η_buf) * θ)
    (hθ_le_α : θ ≤ α_main)
    {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (F : OpenFormula V)
    (hno : F.NoOpenedInsideNone) (hdep : F.openDepth ≤ base)
    (hq : PhaseT1Quiescent M₀ d θ θ_open ε F) :
    ∃ (a : V) (W : Submodule F2 V) (c : ℕ) (F' : OpenFormula W),
      Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
      (∀ w : W, F'.eval w = F.eval (a + w.val)) ∧
      F'.NoOpenedInsideNone ∧
      F'.openDepth ≤ base + d ∧
      F'.andSize ≤ F.andSize ∧
      (F'.sumBigUnmarked M₀ : ℚ) ≤ (1 - ε * η_buf) * (F.sumBigUnmarked M₀ : ℚ) ∧
      (c : ℝ) ≤ (α_main : ℝ) * ((F.andSize - F'.andSize : ℕ) : ℝ) := by
  have hα_nnR : (0 : ℝ) ≤ (α_main : ℝ) := by exact_mod_cast le_trans (le_of_lt hθ_pos) hθ_le_α
  -- Prove by induction on `k ≤ d` that we can reach `curStep = k`!
  have hiter : ∀ k : ℕ, k ≤ d →
      ∃ (a : V) (W : Submodule F2 V) (c : ℕ) (T : TrackedFormula W),
        Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
        (∀ w : W, T.eval w = F.eval (a + w.val)) ∧
        T.andSize ≤ F.andSize ∧
        phi η_buf T ≤ phi η_buf (tagStart M₀ d θ_open F) ∧
        TrackInv d M₀ θ_open base k k 0 T ∧
        (c : ℝ) ≤ (α_main : ℝ) * ((F.andSize - T.andSize : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      let T_init : TrackedFormula V := tagStart M₀ d θ_open F
      have hto : T_init.toOpen = F := tagStart_toOpen M₀ d θ_open hno
      have hI0 : TrackInv d M₀ θ_open base 0 0 0 T_init :=
        trackInv_tagStart hno (by omega)
      let φ : (⊤ : Submodule F2 V) →ₗ[F2] V := (⊤ : Submodule F2 V).subtype
      refine ⟨0, ⊤, 0, T_init.mapLin φ, by rw [finrank_top, add_zero], fun w => ?_, ?_, ?_, ?_, ?_⟩
      · rw [mapLin_eval, zero_add, eval, hto]; rfl
      · rw [mapLin_andSize, andSize, hto]
      · rw [phi_mapLin]
      · exact hI0.mapLin φ
      · simp; positivity
    | succ k' ihk =>
      intro hk_le
      obtain ⟨a₁, W₁, c₁, T₁, hdim₁, hT₁_eval, hT₁_sz, hT₁_phi, hT₁_I, hc₁_le⟩ := ihk (by omega)
      -- Step 1 at `curStep = k'`:
      obtain ⟨a₂, W₂, c₂, T₂, hdim₂, hT₂_eval, hT₂_sz, hT₂_phi, hT₂_I, hT₂_nu, hc₂_le⟩ :=
        step1_unbal_quiescence hM₀_pos hθ_pos hθ_le1 hη_le hθo_eq hθ_le_α
          T₁.andSize T₁ le_rfl hT₁_I
      -- Step 2 at `curStep = k'`:
      let T₃ : TrackedFormula W₂ := openAllAtDepth M₀ (base + k') 0 T₂
      let e : W₂ ≃ₗ[F2] (W₂.map W₁.subtype : Submodule F2 V) :=
        Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      let W : Submodule F2 V := W₂.map W₁.subtype
      have hdimW : Module.finrank F2 V ≤ Module.finrank F2 W + (c₁ + c₂) := by
        have h1 : Module.finrank F2 W = Module.finrank F2 W₂ :=
          Submodule.finrank_map_subtype_eq W₁ W₂
        omega
      let T_out : TrackedFormula W := T₃.mapLin e.symm.toLinearMap
      refine ⟨a₁ + a₂.val, W, c₁ + c₂, T_out, hdimW, fun w => ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [T_out, T₃]
        rw [mapLin_eval, openAllAtDepth_eval, hT₂_eval, hT₁_eval]
        have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
        have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
        have hpt : a₁ + (a₂ + (e.symm w).val).val = a₁ + a₂.val + w.val := by
          rw [← hew, hval, Submodule.coe_add, add_assoc]
        change F.eval (a₁ + (a₂ + (e.symm w).val).val) = F.eval (a₁ + a₂.val + w.val)
        rw [hpt]
      · dsimp only [T_out, T₃]; rw [mapLin_andSize, openAllAtDepth_andSize]; omega
      · dsimp only [T_out, T₃]; rw [phi_mapLin]
        exact le_trans (openAllAtDepth_phi_le hT₂_I hT₂_nu) (le_trans hT₂_phi hT₁_phi)
      · exact (openAllAtDepth_trackInv hT₂_I hT₂_nu).mapLin e.symm.toLinearMap
      · dsimp only [T_out, T₃]; rw [mapLin_andSize, openAllAtDepth_andSize]
        have hdrop : (F.andSize - T₁.andSize) + (T₁.andSize - T₂.andSize) = F.andSize - T₂.andSize := by
          omega
        have hdropR : ((F.andSize - T₁.andSize : ℕ) : ℝ) + ((T₁.andSize - T₂.andSize : ℕ) : ℝ) =
            ((F.andSize - T₂.andSize : ℕ) : ℝ) := by exact_mod_cast hdrop
        rw [Nat.cast_add]
        nlinarith only [hc₁_le, hc₂_le, hdropR, hα_nnR]
  obtain ⟨a, W, c, T_end, hdim, hev, hsz, hphi, hI, hc_le⟩ := hiter d le_rfl
  refine ⟨a, W, c, T_end.toOpen, hdim, hev, hI.to_noOpenedInsideNone, ?_, hsz, ?_, hc_le⟩
  · have := hI.openDepth_add_le; omega
  · exact le_trans (hI.sumBigUnmarked_le_phi_at_d hη_le)
      (le_trans hphi (phi_tagStart_le hη_nn hno hq))

end TrackedFormula

end Part3D_PhaseT2AndRoundShrinkage

/-! ### Part 3E: `D` Rounds, Explicit `R_sublin α`, and Theorem B (`universal_sublinear_deg_codim`) -/

section Part3E_TheoremBUniversalSublinear

universe u

/-- `D` rounds of Phase `t.1` + Phase `t.2`, multiplying `sumBigUnmarked M₀` by
`(1 - ε * η_buf)^D` while paying `≤ α_main * (F.andSize - F'.andSize)` and increasing
`openDepth` by at most `d * D`! -/
private lemma theoremB_D_rounds
    {M₀ d : ℕ} {θ θ_open ε η_buf α_main : ℚ}
    (hθo_pos : 0 < θ_open) (hθo_lt : θ_open < 1 / 2) (hM₀ : 4 ≤ θ_open * (M₀ : ℚ))
    (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1)
    (hη_nn : 0 ≤ η_buf) (hη_le : η_buf ≤ 1) (hθo_eq : θ_open = (1 - η_buf) * θ)
    (hθ_le_α : θ ≤ α_main)
    (hα_budget : rSeq M₀ θ_open d + ε + 1 / (M₀ : ℚ) ≤ α_main)
    (hεη_le : ε * η_buf ≤ 1) :
    ∀ (D : ℕ) {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (F : OpenFormula V),
      F.NoOpenedInsideNone → F.openDepth = 0 →
      ∃ (a : V) (W : Submodule F2 V) (c : ℕ) (F' : OpenFormula W),
        Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
        (∀ w : W, F'.eval w = F.eval (a + w.val)) ∧
        F'.NoOpenedInsideNone ∧
        F'.openDepth ≤ d * D ∧
        F'.andSize ≤ F.andSize ∧
        (F'.sumBigUnmarked M₀ : ℚ) ≤ (1 - ε * η_buf) ^ D * (F.andSize : ℚ) ∧
        (c : ℝ) ≤ (α_main : ℝ) * ((F.andSize - F'.andSize : ℕ) : ℝ) := by
  have hM₀_pos : 1 ≤ M₀ := by
    by_contra h0; have hM0 : M₀ = 0 := by omega
    subst hM0; simp at hM₀; linarith
  have hα_nn : 0 ≤ α_main := le_trans (le_of_lt hθ_pos) hθ_le_α
  have hα_nnR : (0 : ℝ) ≤ (α_main : ℝ) := by exact_mod_cast hα_nn
  intro D
  induction D with
  | zero =>
    intro V _ _ _ F hno hdep
    let φ : (⊤ : Submodule F2 V) →ₗ[F2] V := (⊤ : Submodule F2 V).subtype
    refine ⟨0, ⊤, 0, F.mapLin φ, by rw [finrank_top, add_zero], fun w => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [OpenFormula.mapLin_eval, zero_add]; rfl
    · rw [OpenFormula.mapLin_noOpenedInsideNone]; exact hno
    · rw [OpenFormula.mapLin_openDepth, hdep]; simp
    · rw [OpenFormula.mapLin_andSize]
    · rw [OpenFormula.mapLin_sumBigUnmarked]; simp only [pow_zero, one_mul]
      exact_mod_cast F.sumBigUnmarked_le_andSize M₀
    · simp
  | succ D' ihD =>
    intro V _ _ _ F hno hdep
    obtain ⟨a₁, W₁, c₁, F₁, hdim₁, hF₁_eval, hF₁_no, hF₁_dep, hF₁_sz, hF₁_sbu, hc₁_le⟩ :=
      ihD F hno hdep
    -- Phase `t.1` on `F₁`:
    obtain ⟨a₂, W₂, c₂, F₂, hdim₂, hF₂_eval, hF₂_no, _, hF₂_dep, hF₂_sz, hF₂_sbu, hc₂_le, hF₂_q⟩ :=
      phase_t1_quiescence hθo_pos hθo_lt hM₀ hθ_le_α hα_budget hα_nn F₁.andSize F₁ le_rfl hF₁_no
    -- Phase `t.2` on `F₂`:
    obtain ⟨a₃, W₃, c₃, F₃, hdim₃, hF₃_eval, hF₃_no, hF₃_dep, hF₃_sz, hF₃_sbu, hc₃_le⟩ :=
      TrackedFormula.phase_t2_d_steps (base := d * D') hM₀_pos hθ_pos hθ_le1 hη_nn hη_le hθo_eq hθ_le_α
        F₂ hF₂_no (le_trans hF₂_dep hF₁_dep) hF₂_q
    -- Compose `(a₁, W₁) ∘ (a₂, W₂) ∘ (a₃, W₃)`:
    let e₂₃ : W₃ ≃ₗ[F2] (W₃.map W₂.subtype : Submodule F2 W₁) :=
      Submodule.equivMapOfInjective W₂.subtype W₂.injective_subtype W₃
    let W₂₃ : Submodule F2 W₁ := W₃.map W₂.subtype
    let e : W₂₃ ≃ₗ[F2] (W₂₃.map W₁.subtype : Submodule F2 V) :=
      Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂₃
    let W : Submodule F2 V := W₂₃.map W₁.subtype
    let ψ : W →ₗ[F2] W₃ := e₂₃.symm.toLinearMap.comp e.symm.toLinearMap
    have hdimW : Module.finrank F2 V ≤ Module.finrank F2 W + (c₁ + c₂ + c₃) := by
      have h1 : Module.finrank F2 W = Module.finrank F2 W₂₃ :=
        Submodule.finrank_map_subtype_eq W₁ W₂₃
      have h2 : Module.finrank F2 W₂₃ = Module.finrank F2 W₃ :=
        Submodule.finrank_map_subtype_eq W₂ W₃
      omega
    let F_out : OpenFormula W := F₃.mapLin ψ
    refine ⟨a₁ + (a₂ + a₃.val).val, W, c₁ + c₂ + c₃, F_out, hdimW, fun w => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [F_out, ψ]
      rw [OpenFormula.mapLin_eval, LinearMap.comp_apply, hF₃_eval, hF₂_eval, hF₁_eval]
      have he1 : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
      have he2 : (e₂₃ (e₂₃.symm (e.symm w))).val = (e.symm w).val :=
        congrArg Subtype.val (e₂₃.apply_symm_apply (e.symm w))
      have hpt : a₁ + (a₂ + (a₃ + (e₂₃.symm (e.symm w)).val).val).val =
          a₁ + (a₂ + a₃.val).val + w.val := by
        have hsub1 : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
        have hsub2 : (e₂₃ (e₂₃.symm (e.symm w))).val = ((e₂₃.symm (e.symm w)).val : W₂).val := rfl
        rw [← he1, hsub1, ← he2, hsub2]
        simp only [Submodule.coe_add]
        abel
      change F.eval (a₁ + (a₂ + (a₃ + (e₂₃.symm (e.symm w)).val).val).val) =
        F.eval (a₁ + (a₂ + a₃.val).val + w.val)
      rw [hpt]
    · dsimp only [F_out]; rw [OpenFormula.mapLin_noOpenedInsideNone]; exact hF₃_no
    · dsimp only [F_out]; rw [OpenFormula.mapLin_openDepth]
      have : d * D' + d = d * (D' + 1) := by ring
      omega
    · dsimp only [F_out]; rw [OpenFormula.mapLin_andSize]; omega
    · dsimp only [F_out]; rw [OpenFormula.mapLin_sumBigUnmarked]
      have hF₂_sbuQ : (F₂.sumBigUnmarked M₀ : ℚ) ≤ (F₁.sumBigUnmarked M₀ : ℚ) := by
        exact_mod_cast hF₂_sbu
      have h1m_nn : (0 : ℚ) ≤ 1 - ε * η_buf := by linarith
      rw [pow_succ']
      calc (F₃.sumBigUnmarked M₀ : ℚ)
          ≤ (1 - ε * η_buf) * (F₂.sumBigUnmarked M₀ : ℚ) := hF₃_sbu
        _ ≤ (1 - ε * η_buf) * (F₁.sumBigUnmarked M₀ : ℚ) :=
            mul_le_mul_of_nonneg_left hF₂_sbuQ h1m_nn
        _ ≤ (1 - ε * η_buf) * ((1 - ε * η_buf) ^ D' * (F.andSize : ℚ)) :=
            mul_le_mul_of_nonneg_left hF₁_sbu h1m_nn
        _ = (1 - ε * η_buf) * (1 - ε * η_buf) ^ D' * (F.andSize : ℚ) := by ring
    · dsimp only [F_out]; rw [OpenFormula.mapLin_andSize]
      have hdrop : (F.andSize - F₁.andSize) + (F₁.andSize - F₂.andSize) + (F₂.andSize - F₃.andSize) =
          F.andSize - F₃.andSize := by omega
      have hdropR : ((F.andSize - F₁.andSize : ℕ) : ℝ) + ((F₁.andSize - F₂.andSize : ℕ) : ℝ) +
          ((F₂.andSize - F₃.andSize : ℕ) : ℝ) = ((F.andSize - F₃.andSize : ℕ) : ℝ) := by
        exact_mod_cast hdrop
      rw [Nat.cast_add, Nat.cast_add]
      nlinarith only [hc₁_le, hc₂_le, hc₃_le, hdropR, hα_nnR]

/-- Explicit computable degree threshold `R_sublin α` certifying Theorem B
`(affDegCodim F.eval (R_sublin α) : ℝ) ≤ (α : ℝ) * F.andSize` for EVERY rational `0 < α ≤ 1 / 3`
and EVERY shared-variable formula `F` of EVERY finite size `s ≥ 0` (ZERO additive constant!). -/
def R_sublin (α : ℚ) : ℕ :=
  let q := Nat.ceil (4 / α)
  let d := dBoundOfQ q
  let D := 2 * q * (Nat.log 2 q + 1)
  let M₀ := 50 * q ^ 4
  2 ^ (d * D) * M₀ + 1

lemma R_sublin_ge_two {α : ℚ} (hα_pos : 0 < α) : 2 ≤ R_sublin α := by
  unfold R_sublin
  have hq1 : 1 ≤ Nat.ceil (4 / α) := by
    have hpos : (0 : ℚ) < 4 / α := div_pos (by norm_num) hα_pos
    have hceil : (0 : ℚ) < (Nat.ceil (4 / α) : ℚ) := lt_of_lt_of_le hpos (Nat.le_ceil (4 / α))
    have : 0 < Nat.ceil (4 / α) := by exact_mod_cast hceil
    omega
  have h1 : 1 ≤ 2 ^ (dBoundOfQ (Nat.ceil (4 / α)) * (2 * Nat.ceil (4 / α) * (Nat.log 2 (Nat.ceil (4 / α)) + 1))) :=
    Nat.one_le_two_pow
  have hM : 1 ≤ 50 * (Nat.ceil (4 / α)) ^ 4 := by
    have : 1 ≤ (Nat.ceil (4 / α)) ^ 4 := Nat.one_le_pow 4 _ hq1
    omega
  have : 1 ≤ 2 ^ (dBoundOfQ (Nat.ceil (4 / α)) * (2 * Nat.ceil (4 / α) * (Nat.log 2 (Nat.ceil (4 / α)) + 1))) *
      (50 * (Nat.ceil (4 / α)) ^ 4) := Nat.mul_le_mul h1 hM
  dsimp only; omega

/-- Explicit upper bound on `R_sublin α`: for `0 < α ≤ 1 / 3`, setting `q := Nat.ceil (4 / α)`
(`12 ≤ q`) and `L := Nat.log 2 q` (`3 ≤ L`):
`R_sublin α ≤ 2 ^ (202 * L ^ 2 * q ^ 3)`! -/
lemma R_sublin_upper_bound {α : ℚ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 3) :
    let q := Nat.ceil (4 / α)
    let L := Nat.log 2 q
    R_sublin α ≤ 2 ^ (202 * L ^ 2 * q ^ 3) := by
  intro q L
  have hq_ge12 : 12 ≤ q := by
    have h12 : (12 : ℚ) ≤ (q : ℚ) := by
      have h1 : (12 : ℚ) ≤ 4 / α := by rw [le_div_iff₀ hα_pos]; linarith
      exact le_trans h1 (Nat.le_ceil (4 / α))
    exact_mod_cast h12
  have hL_ge3 : 3 ≤ L := by
    change 3 ≤ Nat.log 2 q
    have : 2 ^ 3 ≤ q := by omega
    exact Nat.le_log_of_pow_le (by omega) this
  have hd_le : dBoundOfQ q ≤ 20 * (L + 6) * q ^ 2 := dBoundOfQ_le (by omega)
  have hq_lt : q < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) q
  have hM₀_lt : 50 * q ^ 4 + 1 ≤ 2 ^ (6 + 4 * (L + 1)) := by
    have hq4 : q ^ 4 ≤ (2 ^ (L + 1)) ^ 4 := Nat.pow_le_pow_left (le_of_lt hq_lt) 4
    have hpow : (2 ^ (L + 1)) ^ 4 = 2 ^ (4 * (L + 1)) := by rw [← pow_mul, mul_comm]
    have h51 : 50 * q ^ 4 + 1 ≤ 64 * 2 ^ (4 * (L + 1)) := by
      have : 1 ≤ 2 ^ (4 * (L + 1)) := Nat.one_le_two_pow
      nlinarith
    calc 50 * q ^ 4 + 1 ≤ 64 * 2 ^ (4 * (L + 1)) := h51
      _ = 2 ^ 6 * 2 ^ (4 * (L + 1)) := by norm_num
      _ = 2 ^ (6 + 4 * (L + 1)) := by rw [← pow_add]
  have hsum_exp : dBoundOfQ q * (2 * q * (L + 1)) + (6 + 4 * (L + 1)) ≤ 202 * L ^ 2 * q ^ 3 := by
    have hLL : (L + 6) * (L + 1) ≤ 4 * L ^ 2 := by nlinarith
    have h1 : dBoundOfQ q * (2 * q * (L + 1)) ≤ 160 * L ^ 2 * q ^ 3 := by
      have ha : dBoundOfQ q * (2 * q * (L + 1)) ≤ 20 * (L + 6) * q ^ 2 * (2 * q * (L + 1)) :=
        Nat.mul_le_mul_right _ hd_le
      have hb : 20 * (L + 6) * q ^ 2 * (2 * q * (L + 1)) = 40 * ((L + 6) * (L + 1)) * q ^ 3 := by ring
      have hc : 40 * ((L + 6) * (L + 1)) * q ^ 3 ≤ 40 * (4 * L ^ 2) * q ^ 3 :=
        Nat.mul_le_mul_right (q ^ 3) (Nat.mul_le_mul_left 40 hLL)
      have hd : 40 * (4 * L ^ 2) * q ^ 3 = 160 * L ^ 2 * q ^ 3 := by ring
      omega
    have h2 : 6 + 4 * (L + 1) ≤ 42 * L ^ 2 * q ^ 3 := by
      have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
      have hL2 : 6 + 4 * (L + 1) ≤ 42 * L ^ 2 := by nlinarith
      exact le_trans hL2 (Nat.le_mul_of_pos_right _ (by omega))
    have htot : 160 * L ^ 2 * q ^ 3 + 42 * L ^ 2 * q ^ 3 = 202 * L ^ 2 * q ^ 3 := by ring
    omega
  unfold R_sublin
  dsimp only
  have h2pow_ge1 : 1 ≤ 2 ^ (dBoundOfQ q * (2 * q * (L + 1))) := Nat.one_le_two_pow
  calc 2 ^ (dBoundOfQ q * (2 * q * (L + 1))) * (50 * q ^ 4) + 1
      ≤ 2 ^ (dBoundOfQ q * (2 * q * (L + 1))) * (50 * q ^ 4 + 1) := by nlinarith
    _ ≤ 2 ^ (dBoundOfQ q * (2 * q * (L + 1))) * 2 ^ (6 + 4 * (L + 1)) :=
        Nat.mul_le_mul_left _ hM₀_lt
    _ = 2 ^ (dBoundOfQ q * (2 * q * (L + 1)) + (6 + 4 * (L + 1))) := by rw [← pow_add]
    _ ≤ 2 ^ (202 * L ^ 2 * q ^ 3) := Nat.pow_le_pow_right (by omega) hsum_exp

/-- **THEOREM B (`universal_sublinear_deg_codim` — ZERO Additive Constant, ALL Finite `s ≥ 0`, EVERY `0 < α ≤ 1 / 3`!):**
For EVERY rational `0 < α ≤ 1 / 3`, EVERY finite-dimensional `𝔽₂`-vector space `U`, and EVERY
arbitrary shared-variable multiplicative formula `F : SharedMultFormula U` over `{∧, ⊕, 1}`
(with unlimited free XOR gates):

  `(affDegCodim F.eval (R_sublin α) : ℝ) ≤ (α : ℝ) * (F.andSize : ℝ)`

with explicit computable degree threshold `R_sublin α ≤ 2 ^ (202 * (Nat.log 2 ⌈4/α⌉)^2 * ⌈4/α⌉^3)`! -/
theorem universal_sublinear_deg_codim
    {α : ℚ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 3)
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : SharedMultFormula U) :
    (affDegCodim F.eval (R_sublin α) : ℝ) ≤ (α : ℝ) * (F.andSize : ℝ) := by
  set q : ℕ := Nat.ceil (4 / α)
  set L : ℕ := Nat.log 2 q
  set θ : ℚ := (3 / 4 : ℚ) * α
  set θ_open : ℚ := (1 / 4 : ℚ) * α
  set η_buf : ℚ := 2 / 3
  set ε : ℚ := (1 / 5 : ℚ) * α
  set α_main : ℚ := (3 / 4 : ℚ) * α
  set M₀ : ℕ := 50 * q ^ 4
  set d : ℕ := dBoundOfQ q
  set D : ℕ := 2 * q * (L + 1)
  have hθo_pos : 0 < θ_open := by dsimp only [θ_open]; linarith
  have hθo_le14 : θ_open ≤ 1 / 4 := by dsimp only [θ_open]; linarith
  have hθo_lt : θ_open < 1 / 2 := by linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_le1 : θ ≤ 1 := by dsimp only [θ]; linarith
  have hinv_eq : 1 / θ_open = 4 / α := by dsimp only [θ_open]; field_simp
  have hq_eq : Nat.ceil (1 / θ_open) = q := by rw [hinv_eq]
  have hq_ge : 4 / α ≤ (q : ℚ) := Nat.le_ceil (4 / α)
  have hqα : 4 ≤ (q : ℚ) * α := by rwa [div_le_iff₀ hα_pos] at hq_ge
  have hq_ge12 : 12 ≤ q := by
    have h12 : (12 : ℚ) ≤ (q : ℚ) := by
      have : (12 : ℚ) ≤ 4 / α := by rw [le_div_iff₀ hα_pos]; linarith
      linarith
    exact_mod_cast h12
  have hM₀_ge2 : 2 ≤ M₀ := by
    have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
    dsimp only [M₀]; omega
  have hM₀_θo : 4 ≤ θ_open * (M₀ : ℚ) := by
    have hq4 : (q : ℚ) ≤ (q : ℚ) ^ 4 := by
      have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 1 ≤ q by omega)
      nlinarith [sq_nonneg ((q : ℚ) - 1), sq_nonneg (q : ℚ)]
    have hM_eq : (M₀ : ℚ) = 50 * (q : ℚ) ^ 4 := by dsimp only [M₀]; push_cast; rfl
    have hqθo : 1 ≤ (q : ℚ) * θ_open := by dsimp only [θ_open]; linarith
    nlinarith
  have hrd_le : rSeq M₀ θ_open d ≤ 2 * θ_open := by
    have h := rSeq_le_two_theta_explicit (M₀ := M₀) (θ := θ_open) hθo_pos hθo_le14
      (by rw [hq_eq])
    simpa only [hq_eq] using h
  have hinvM₀_le : 1 / (M₀ : ℚ) ≤ (1 / 20 : ℚ) * α := by
    have hM_pos : (0 : ℚ) < (M₀ : ℚ) := by exact_mod_cast (show 0 < M₀ by omega)
    rw [div_le_iff₀ hM_pos]
    have hM_ge : 50 * (q : ℚ) ≤ (M₀ : ℚ) := by
      have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 1 ≤ q by omega)
      have hq4 : (q : ℚ) ≤ (q : ℚ) ^ 4 := by nlinarith [sq_nonneg ((q : ℚ) - 1), sq_nonneg (q : ℚ)]
      have hM_eq : (M₀ : ℚ) = 50 * (q : ℚ) ^ 4 := by dsimp only [M₀]; push_cast; rfl
      linarith
    nlinarith
  have hα_budget : rSeq M₀ θ_open d + ε + 1 / (M₀ : ℚ) ≤ α_main := by
    dsimp only [θ_open, ε, α_main] at hrd_le ⊢; linarith
  have hθo_eq : θ_open = (1 - η_buf) * θ := by dsimp only [θ_open, η_buf, θ]; ring
  have hεη_pos : 0 ≤ ε * η_buf := by dsimp only [ε, η_buf]; linarith
  have hεη_lt1 : ε * η_buf < 1 := by dsimp only [ε, η_buf]; linarith
  -- Run `D` rounds of Phase `t.1` + Phase `t.2` on `OpenFormula.ofShared F`:
  obtain ⟨a₁, W₁, c₁, F₁, hdim₁, hF₁_eval, hF₁_no, hF₁_dep, hF₁_sz, hF₁_sbu, hc₁_le⟩ :=
    theoremB_D_rounds (M₀ := M₀) (d := d) (θ := θ) (θ_open := θ_open) (ε := ε)
      (η_buf := η_buf) (α_main := α_main)
      hθo_pos hθo_lt hM₀_θo hθ_pos hθ_le1 (by norm_num) (by norm_num) hθo_eq le_rfl
      hα_budget (le_of_lt hεη_lt1) D (OpenFormula.ofShared F)
      (OpenFormula.ofShared_noOpenedInsideNone F)
      (OpenFormula.ofShared_noOpened F).openDepth_eq_zero
  -- Run Final Cleanup on `F₁` at codimension `c₂ ≤ F₁.sumBigUnmarked M₀`:
  obtain ⟨a₂, W₂, c₂, F₂, hdim₂, hF₂_eval, hF₂_dep, hF₂_sm, hc₂_le⟩ :=
    final_cleanup_big_unmarked hM₀_ge2 F₁.andSize F₁ le_rfl hF₁_no
  -- Apply 4-line `openDepth_deg_bound` to `F₂`:
  have hF₂_deg : IsSumOfAffineProducts (2 ^ (d * D) * M₀) F₂.eval := by
    refine (OpenFormula.openDepth_deg_bound (by omega) hF₂_sm).mono ?_
    exact Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by omega) (le_trans hF₂_dep hF₁_dep))
  -- Compose `(a₁, W₁) ∘ (a₂, W₂)` to obtain `HasDegLtRestriction F.eval (R_sublin α) (c₁ + c₂)`:
  have hhas : HasDegLtRestriction F.eval (R_sublin α) (c₁ + c₂) := by
    refine hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ ?_
    refine ⟨a₂, W₂, hdim₂, ?_⟩
    have hfun : (fun w : W₂ => F.eval (a₁ + (a₂ + w.val).val)) = F₂.eval := by
      funext w
      rw [hF₂_eval w, hF₁_eval (a₂ + w.val), OpenFormula.ofShared_eval]
    rw [hfun]
    have hRsub : R_sublin α - 1 = 2 ^ (d * D) * M₀ := by
      simp [R_sublin, q, L, d, D, M₀]
    rw [hRsub]
    exact hF₂_deg
  have hcod : affDegCodim F.eval (R_sublin α) ≤ c₁ + c₂ := affDegCodim_le_of_has hhas
  -- Bound `(1 - ε * η_buf)^D ≤ α / 4` via `one_sub_pow_mul_le_half_pow`!
  have htail : (1 - ε * η_buf) ^ D ≤ (1 / 4 : ℚ) * α := by
    have hD_eq : D = (L + 1) * (2 * q) := by dsimp only [D]; ring
    rw [hD_eq]
    have hge1 : 1 ≤ ((2 * q : ℕ) : ℚ) * (ε * η_buf) := by
      dsimp only [ε, η_buf]; push_cast; linarith [hqα]
    have hpow := one_sub_pow_mul_le_half_pow hεη_pos hεη_lt1 hge1 (L + 1)
    have hq_lt : (q : ℚ) < (2 : ℚ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega) q
    have hhalf_le : (1 / 2 : ℚ) ^ (L + 1) ≤ (1 / 4 : ℚ) * α := by
      rw [one_div_pow, div_le_iff₀ (by positivity)]
      nlinarith [hqα, hq_lt, hα_pos]
    exact le_trans hpow hhalf_le
  -- Combine `c₁ ≤ (3/4) α * s` and `c₂ ≤ (1/4) α * s`:
  have hF_sz : (OpenFormula.ofShared F).andSize = F.andSize := OpenFormula.ofShared_andSize F
  rw [hF_sz] at hc₁_le hF₁_sbu hF₁_sz
  have hc₁_le_s : (c₁ : ℝ) ≤ (α_main : ℝ) * (F.andSize : ℝ) := by
    have hsub : ((F.andSize - F₁.andSize : ℕ) : ℝ) ≤ (F.andSize : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hαm_nn : (0 : ℝ) ≤ (α_main : ℝ) := by dsimp only [α_main]; exact_mod_cast (by linarith : (0 : ℚ) ≤ (3 / 4) * α)
    nlinarith only [hc₁_le, hsub, hαm_nn]
  have hc₂_le_tail : (c₂ : ℝ) ≤ ((1 / 4 : ℚ) * α : ℝ) * (F.andSize : ℝ) := by
    have h1 : (c₂ : ℚ) ≤ (F₁.sumBigUnmarked M₀ : ℚ) := by exact_mod_cast hc₂_le
    have h2 : (c₂ : ℚ) ≤ ((1 / 4 : ℚ) * α) * (F.andSize : ℚ) :=
      le_trans h1 (le_trans hF₁_sbu (mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg _)))
    have h2R := (Rat.cast_le (K := ℝ)).mpr h2
    simpa using h2R
  have hcodR : (affDegCodim F.eval (R_sublin α) : ℝ) ≤ (c₁ : ℝ) + (c₂ : ℝ) := by exact_mod_cast hcod
  have hα_sum : (α_main : ℝ) + ((1 / 4 : ℚ) * α : ℝ) = (α : ℝ) := by
    dsimp only [α_main]; push_cast; ring
  have hfs_nn : (0 : ℝ) ≤ (F.andSize : ℝ) := Nat.cast_nonneg _
  nlinarith only [hcodR, hc₁_le_s, hc₂_le_tail, hα_sum, hfs_nn]

end Part3E_TheoremBUniversalSublinear

/-! ============================================================================
    PART 4: CONCRETE MILESTONES (`4n`, `5n`, `10n`), ARBITRARY CONSTANT-DEGREE
            `C · n - O(1)`, UNCONDITIONAL `Conjecture K`, AND HEADLINE
            UNCONDITIONAL SUPERLINEAR `ω(n)` LOWER BOUNDS (PRIMES & ALL `n`)
    ============================================================================ -/

section Part4A_MilestonesConstDegAndConjK

universe u

/-- General integer-factor form of Theorem B: for EVERY `M ≥ 3`, EVERY finite-dimensional
`𝔽₂`-space `U`, and EVERY shared-variable formula `F : SharedMultFormula U`:
`M * affDegCodim F.eval (R_sublin (1 / M)) ≤ F.andSize` (zero additive constant, all `s ≥ 0`). -/
theorem shared_formula_inv_M_exact {M : ℕ} (hM : 3 ≤ M)
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : SharedMultFormula U) :
    M * affDegCodim F.eval (R_sublin (1 / (M : ℚ))) ≤ F.andSize := by
  have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hα_pos : (0 : ℚ) < 1 / (M : ℚ) := div_pos one_pos hM_posQ
  have hα_le : (1 : ℚ) / (M : ℚ) ≤ 1 / 3 := by
    have hM3 : (3 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    exact one_div_le_one_div_of_le (by norm_num) hM3
  have hB := universal_sublinear_deg_codim hα_pos hα_le F
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hmul : (M : ℝ) * (affDegCodim F.eval (R_sublin (1 / (M : ℚ))) : ℝ) ≤ (F.andSize : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hB (le_of_lt hM_posR)
    have hcast : ((1 / (M : ℚ) : ℚ) : ℝ) = 1 / (M : ℝ) := by push_cast; rfl
    rw [hcast] at h1
    have hcancel : (M : ℝ) * (1 / (M : ℝ) * (F.andSize : ℝ)) = (F.andSize : ℝ) := by
      field_simp
    linarith
  exact_mod_cast hmul

/-- Explicit computable degree threshold certifying `≥ 4.00 n`. -/
def R_4n : ℕ := R_sublin (1 / 4)

/-- Explicit computable degree threshold certifying `≥ 5.00 n`. -/
def R_5n : ℕ := R_sublin (1 / 5)

/-- Explicit computable degree threshold certifying `≥ 10.00 n`. -/
def R_10n : ℕ := R_sublin (1 / 10)

/-- **Concrete Unconditional Milestones (`4n`, `5n`, `10n`):**
Zero additive constant, ALL finite sizes `s ≥ 0`, EVERY finite-dimensional `𝔽₂`-space `U` and
EVERY shared-variable multiplicative formula `F : SharedMultFormula U`:
- `4 * affDegCodim F.eval R_4n ≤ F.andSize` (`≥ 4.00 n`),
- `5 * affDegCodim F.eval R_5n ≤ F.andSize` (`≥ 5.00 n`),
- `10 * affDegCodim F.eval R_10n ≤ F.andSize` (`≥ 10.00 n`)! -/
theorem shared_formula_explicit_4n_and_10n_exact
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (F : SharedMultFormula U) :
    4 * affDegCodim F.eval R_4n ≤ F.andSize ∧
    5 * affDegCodim F.eval R_5n ≤ F.andSize ∧
    10 * affDegCodim F.eval R_10n ≤ F.andSize := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [R_4n] using shared_formula_inv_M_exact (M := 4) (by omega) F
  · simpa [R_5n] using shared_formula_inv_M_exact (M := 5) (by omega) F
  · simpa [R_10n] using shared_formula_inv_M_exact (M := 10) (by omega) F

/-- Helper extracting `IsDirectionalDegResistant` for the Theorem R3.5 constant-degree family. -/
private lemma constDeg_trace_degResistant_m31
    {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (hnC₀ : constDegC0 M ≤ n) :
    ∃ k_n' : ℕ,
      1 ≤ constDegN' M n ∧
      constDegN' M n ≤ n ∧
      n < constDegN' M n + constDegP M ∧
      M * k_n' ≤ constDegN' M n + M * constDegB M ∧
      IsDirectionalDegResistant
        (fun x : GaloisField 2 (constDegN' M n) =>
          Algebra.trace F2 (GaloisField 2 (constDegN' M n)) (x ^ (2 ^ constDegD M - 1)))
        k_n' (constDegR M - 1) := by
  let T := constDegT M
  let r := constDegR M
  let d := constDegD M
  let B := constDegB M
  let P := constDegP M
  let n' := constDegN' M n
  have hT_def : T = 2 * M + 2 := rfl
  have hr_def : r = T * (T + 1) + 4 := rfl
  have hd_def : d = r + 1 := rfl
  have hB_def : B = T * (r + 3) + r := rfl
  have hP_def : P = Nat.factorial T := rfl
  have hn'_def : n' = ((n - 1) / P) * P + 1 := rfl
  have hn_ge : 10 * B + 2 * P ≤ n := hnC₀
  have hT_ge4 : 4 ≤ T := by omega
  have hP_pos : 1 ≤ P := Nat.factorial_pos T
  have hr_ge24 : 24 ≤ r := by
    have : 4 * 5 ≤ T * (T + 1) := Nat.mul_le_mul hT_ge4 (by omega)
    omega
  have hn'_le_n : n' ≤ n := by
    have h1 : ((n - 1) / P) * P ≤ n - 1 := Nat.div_mul_le_self (n - 1) P
    omega
  have hn_lt_n'P : n < n' + P := by
    have hdiv := Nat.div_add_mod (n - 1) P
    rw [mul_comm] at hdiv
    have hmod := Nat.mod_lt (n - 1) hP_pos
    omega
  have hn'_ge_10B : 10 * B ≤ n' := by omega
  have hn'_pos : 1 ≤ n' := by omega
  have hcop : ∀ m : ℕ, 1 ≤ m → m ≤ T → Nat.Coprime m n' := by
    intro m hm1 hmT
    have hmP : m ∣ P := Nat.dvd_factorial hm1 hmT
    have hm_mul : m ∣ ((n - 1) / P) * P := dvd_mul_of_dvd_right hmP _
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd1 : Nat.gcd m n' ∣ ((n - 1) / P) * P := dvd_trans (Nat.gcd_dvd_left m n') hm_mul
    have hdvd2 : Nat.gcd m n' ∣ ((n - 1) / P) * P + 1 := hn'_def ▸ Nat.gcd_dvd_right m n'
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hdvd1).mp hdvd2)
  let w := n' / (r - 2) + r + 3
  let k' := n' / (T + 1) + T * w + r - 2
  let ℓ := k' - w - 1
  have hTw_div : T * (n' / (r - 2)) ≤ n' / (T + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < T + 1)]
    have h1 : (n' / (r - 2)) * (r - 2) ≤ n' := Nat.div_mul_le_self n' (r - 2)
    have h2 : T * (T + 1) ≤ r - 2 := by omega
    calc T * (n' / (r - 2)) * (T + 1) = (n' / (r - 2)) * (T * (T + 1)) := by ring
      _ ≤ (n' / (r - 2)) * (r - 2) := Nat.mul_le_mul_left _ h2
      _ ≤ n' := h1
  have hk'_ub : k' + 1 ≤ 2 * (n' / (T + 1)) + B := by
    have h1 : T * w = T * (n' / (r - 2)) + T * (r + 3) := by dsimp only [w]; ring
    dsimp only [k']; omega
  have h2k'_le_n' : 2 * k' ≤ n' := by
    have h5 : 5 * (n' / (T + 1)) ≤ n' :=
      calc 5 * (n' / (T + 1)) = (n' / (T + 1)) * 5 := by ring
        _ ≤ (n' / (T + 1)) * (T + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n' := Nat.div_mul_le_self n' (T + 1)
    omega
  have hB_pos : 1 ≤ B := by omega
  have hkn : k' < n' := by omega
  have hw_ge : r - 1 ≤ w := by
    change r - 1 ≤ n' / (r - 2) + r + 3
    exact le_trans (Nat.sub_le r 1) (le_trans (Nat.le_add_left r _) (Nat.le_add_right _ 3))
  have hTw_ge : 4 * w ≤ T * w := Nat.mul_le_mul_right w hT_ge4
  have hk'_ge_4w : 4 * w + r - 2 ≤ k' := by dsimp only [k']; omega
  have hℓw : ℓ + w + 1 = k' := by dsimp only [ℓ]; omega
  have hℓ_lo : r - 2 ≤ ℓ := by dsimp only [ℓ]; omega
  have hk_ge : 2 * r - 5 ≤ k' := by omega
  have hℓ_hi : ℓ ≤ (n' - k') + r - 2 := by dsimp only [ℓ]; omega
  have hOre_ineq : n' / (T + 1) + T * max (r - 3) w + (r - 3) < k' := by
    have hmax : max (r - 3) w = w := max_eq_right (by dsimp only [w]; omega)
    rw [hmax]; dsimp only [k']; omega
  have hbridge : n' + 2 * r - 1 ≤ 2 * k' + (r - 2) * (w + 2 - r) := by
    have hw_sub : w + 2 - r = n' / (r - 2) + 5 := by
      have hq : ∀ a : ℕ, a + r + 3 + 2 - r = a + 5 := fun a => by omega
      exact hq (n' / (r - 2))
    rw [hw_sub]
    have hmul : (r - 2) * (n' / (r - 2) + 5) = (r - 2) * (n' / (r - 2)) + 5 * (r - 2) := by ring
    rw [hmul]
    have hdiv := Nat.div_add_mod n' (r - 2)
    have hmod := Nat.mod_lt n' (by omega : 0 < r - 2)
    have h5r : 5 * (r - 2) = 5 * r - 10 := by omega
    have hr_add : n' + 2 * r - 1 ≤ (r - 2) * (n' / (r - 2)) + 5 * (r - 2) := by omega
    exact le_trans hr_add (Nat.le_add_left _ _)
  have hres : IsDirectionalDegResistant
      (fun x : GaloisField 2 n' => Algebra.trace F2 (GaloisField 2 n') (x ^ (2 ^ d - 1)))
      (k' + 1) (r - 1) :=
    tr_mersenne_isDirectionalDegResistant (by omega) hw_ge hℓ_lo hℓw hk_ge hkn hℓ_hi
      (by omega) hcop hOre_ineq hbridge
  have hMk_ub : M * (k' + 1) ≤ n' + M * B := by
    have h2M_div : 2 * M * (n' / (T + 1)) ≤ n' :=
      calc 2 * M * (n' / (T + 1)) = (n' / (T + 1)) * (2 * M) := by ring
        _ ≤ (n' / (T + 1)) * (T + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n' := Nat.div_mul_le_self n' (T + 1)
    calc M * (k' + 1) ≤ M * (2 * (n' / (T + 1)) + B) := Nat.mul_le_mul_left M hk'_ub
      _ = 2 * M * (n' / (T + 1)) + M * B := by ring
      _ ≤ n' + M * B := Nat.add_le_add_right h2M_div _
  exact ⟨k' + 1, hn'_pos, hn'_le_n, hn_lt_n'P, hMk_ub, hres⟩

/-- Explicit computable Ore parameter for arbitrary constant-degree `C · n - O(1)` lower bounds. -/
def M_ore_C (C : ℕ) : ℕ := max 2 (R_sublin (1 / ((max 3 (2 * C) : ℕ) : ℚ)))

/-- Explicit computable constant algebraic degree `D_constDeg_C C` for `C · n - O(1)` for ALL `n`. -/
def D_constDeg_C (C : ℕ) : ℕ := constDegD (M_ore_C C)

/-- Explicit computable dimension threshold `N_constDeg_C C` for `C · n - O(1)` for ALL `n`. -/
def N_constDeg_C (C : ℕ) : ℕ := constDegC0 (M_ore_C C)

private lemma shared_formula_arbitrary_C_times_n_const_deg_aux
    (C R M D N : ℕ) (hR_le : R ≤ M) (hM_ge : 2 ≤ M)
    (hD : D = constDegD M) (hN : N = constDegC0 M)
    (hcod : ∀ {K : Type} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      (F : SharedMultFormula K), 2 * C * affDegCodim F.eval R ≤ F.andSize)
    (n : ℕ) (hnN : N ≤ n) (hidx : ∀ i : Fin (constDegN' M n), i.val < n) :
    ∃ (e : GaloisField 2 (constDegN' M n) ≃ₗ[F2] (Fin (constDegN' M n) → F2)),
      ∀ (F : SharedMultFormula (Fin n → F2)),
        (∀ x : Fin n → F2, F.eval x =
          Algebra.trace F2 (GaloisField 2 (constDegN' M n))
            ((e.symm (fun i : Fin (constDegN' M n) => x ⟨i.val, hidx i⟩)) ^
              (2 ^ D - 1))) →
        C * n ≤ F.andSize + C * N := by
  subst hD; subst hN
  obtain ⟨k', hn'_pos, _, hn_lt_n'P, hMk_ub, hres⟩ :=
    constDeg_trace_degResistant_m31 (by omega : 1 ≤ M) n hnN
  let n' := constDegN' M n
  let B := constDegB M
  let P := constDegP M
  have hn'0 : n' ≠ 0 := by omega
  have hfinrank_eq : Module.finrank F2 (GaloisField 2 n') = Module.finrank F2 (Fin n' → F2) := by
    rw [GaloisField.finrank 2 hn'0, Module.finrank_fin_fun]
  let e : GaloisField 2 n' ≃ₗ[F2] (Fin n' → F2) := LinearEquiv.ofFinrankEq _ _ hfinrank_eq
  refine ⟨e, fun F hcomp => ?_⟩
  let pad : (Fin n' → F2) →ₗ[F2] (Fin n → F2) :=
    { toFun := fun v i => if hi : i.val < n' then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v => by funext i; by_cases hi : i.val < n' <;> simp [hi]
      map_smul' := fun c v => by funext i; by_cases hi : i.val < n' <;> simp [hi] }
  let ι : GaloisField 2 n' →ₗ[F2] (Fin n → F2) := pad.comp e.toLinearMap
  let F' : SharedMultFormula (GaloisField 2 n') := F.restrictAffine 0 ι
  have hF'_sz : F'.andSize = F.andSize := F.restrictAffine_andSize 0 ι
  have hF'_eval : ∀ x : GaloisField 2 n',
      F'.eval x = Algebra.trace F2 (GaloisField 2 n') (x ^ (2 ^ constDegD M - 1)) := by
    intro x
    rw [F.restrictAffine_eval, zero_add, hcomp (ι x)]
    have hproj : (fun i : Fin n' => ι x ⟨i.val, hidx i⟩) = e x := by
      funext i
      change (if hi : i.val < n' then e x ⟨i.val, hi⟩ else 0) = e x i
      rw [dif_pos i.isLt]
    rw [hproj, e.symm_apply_apply]
  have hr_le : R ≤ constDegR M := by
    have hT : M ≤ constDegT M := by unfold constDegT; omega
    have hmul : M * 1 ≤ constDegT M * (constDegT M + 1) := Nat.mul_le_mul hT (by omega)
    unfold constDegR; omega
  have hfin : Module.finrank F2 (GaloisField 2 n') = n' := GaloisField.finrank 2 hn'0
  have hcod_lb : n' ≤ affDegCodim F'.eval R + k' := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := R) (by omega) hres
    rw [hfin] at h1
    rwa [funext hF'_eval]
  have hcod_ub : 2 * C * affDegCodim F'.eval R ≤ F.andSize := by
    rw [← hF'_sz]; exact hcod F'
  have h2k' : 2 * k' ≤ n' + 2 * B := by
    have hmul : M * (2 * k') ≤ M * (n' + 2 * B) := by
      have h1 : 2 * (M * k') ≤ 2 * (n' + M * B) := Nat.mul_le_mul_left 2 hMk_ub
      have h2 : 2 * n' ≤ M * n' := Nat.mul_le_mul_right n' hM_ge
      linarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hCn' : C * n' ≤ F.andSize + C * (2 * B) := by
    have h1 : 2 * C * n' ≤ 2 * C * affDegCodim F'.eval R + 2 * C * k' := by
      calc 2 * C * n' ≤ 2 * C * (affDegCodim F'.eval R + k') := Nat.mul_le_mul_left _ hcod_lb
        _ = 2 * C * affDegCodim F'.eval R + 2 * C * k' := by ring
    have h2 : 2 * C * k' ≤ C * n' + C * (2 * B) := by
      calc 2 * C * k' = C * (2 * k') := by ring
        _ ≤ C * (n' + 2 * B) := Nat.mul_le_mul_left C h2k'
        _ = C * n' + C * (2 * B) := by ring
    linarith
  have hN_def : constDegC0 M = 10 * B + 2 * P := rfl
  have hCn : C * n ≤ C * n' + C * P := by
    calc C * n ≤ C * (n' + P) := Nat.mul_le_mul_left C (by omega)
      _ = C * n' + C * P := by ring
  have hBP : C * (2 * B) + C * P ≤ C * constDegC0 M := by
    have h1 : 2 * B + P ≤ constDegC0 M := by omega
    calc C * (2 * B) + C * P = C * (2 * B + P) := by ring
      _ ≤ C * constDegC0 M := Nat.mul_le_mul_left C h1
  omega

/-- **Arbitrary Constant-Degree `C · n - O(1)` for EVERY `C ≥ 1` and ALL Integers `n` (`shared_formula_arbitrary_C_times_n_const_deg`):**
For EVERY `C ≥ 1`, with explicit computable constant algebraic degree `D_constDeg_C C` and
explicit threshold `N_constDeg_C C`, for EVERY integer `n ≥ N_constDeg_C C` (prime, composite,
even, or odd!) and EVERY arbitrary shared-variable `{∧, ⊕, 1}`-formula
`F : SharedMultFormula (Fin n → F2)` computing the explicit constant-degree padded trace monomial
`Tr(x^{2^{D_constDeg_C C} - 1})`:

  **`C * n ≤ F.andSize + C * N_constDeg_C C`**! -/
theorem shared_formula_arbitrary_C_times_n_const_deg {C : ℕ} (_hC : 1 ≤ C)
    (n : ℕ) (hn : N_constDeg_C C ≤ n) :
    ∃ (e : GaloisField 2 (constDegN' (M_ore_C C) n) ≃ₗ[F2] (Fin (constDegN' (M_ore_C C) n) → F2)),
      ∀ (F : SharedMultFormula (Fin n → F2)),
        (∀ x : Fin n → F2, F.eval x =
          Algebra.trace F2 (GaloisField 2 (constDegN' (M_ore_C C) n))
            ((e.symm (fun i : Fin (constDegN' (M_ore_C C) n) =>
              x ⟨i.val, SuperThreeNSharedFormula.constDeg_padIdx_of_le (M := M_ore_C C) hn i⟩)) ^
              (2 ^ D_constDeg_C C - 1))) →
        C * n ≤ F.andSize + C * N_constDeg_C C := by
  refine shared_formula_arbitrary_C_times_n_const_deg_aux
    C (R_sublin (1 / ((max 3 (2 * C) : ℕ) : ℚ))) (M_ore_C C) (D_constDeg_C C) (N_constDeg_C C)
    (le_max_right _ _) (le_max_left _ _) rfl rfl (fun F => ?_) n hn
    (fun i => SuperThreeNSharedFormula.constDeg_padIdx_of_le (M := M_ore_C C) hn i)
  have h1 := shared_formula_inv_M_exact (M := max 3 (2 * C)) (le_max_left _ _) F
  have h2 : 2 * C * affDegCodim F.eval (R_sublin (1 / ((max 3 (2 * C) : ℕ) : ℚ))) ≤
      max 3 (2 * C) * affDegCodim F.eval (R_sublin (1 / ((max 3 (2 * C) : ℕ) : ℚ))) :=
    Nat.mul_le_mul_right _ (le_max_right _ _)
  exact le_trans h2 h1

/-- **Unconditional `Exp-R Conjecture K` (`shared_formula_unconditional_expR_conjecture_K`):**
Proves UNCONDITIONALLY that Module 26's `Conjecture K` hypothesis holds for EVERY real `α ∈ (0, 1]`
and EVERY `c > 0` with `c * α ≤ 1 / 2` (at explicit computable `R = R_sublin (1 / max 3 ⌈2/α⌉)`),
and in particular at `R = R_sublin (α / 2)` for every rational `0 < α ≤ 2 / 3`! -/
theorem shared_formula_unconditional_expR_conjecture_K
    {α c : ℝ} (hα_pos : 0 < α) (_hα_le1 : α ≤ 1) (hcα : c * α ≤ 1 / 2) :
    ∃ (R : ℕ), 1 ≤ R ∧
      ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
        (X : SharedMultFormula U), (∃ p : U, X.eval p = 0) →
        (affConstCodim X.eval 0 : ℝ) ≤ (7 / 4 : ℝ) * α * (X.andSize : ℝ) ∨
        (affDegCodim X.eval R : ℝ) ≤ (α - c * α ^ 2) * (X.andSize : ℝ) := by
  let M : ℕ := max 3 (Nat.ceil (2 / α))
  let α_q : ℚ := 1 / (M : ℚ)
  have hM_ge3 : 3 ≤ M := le_max_left _ _
  have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hαq_pos : 0 < α_q := div_pos one_pos hM_posQ
  have hαq_le : α_q ≤ 1 / 3 := by
    have h3 : (3 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_ge3
    exact one_div_le_one_div_of_le (by norm_num) h3
  refine ⟨R_sublin α_q, le_trans (by omega) (R_sublin_ge_two hαq_pos), fun U _ _ _ X _ => Or.inr ?_⟩
  have hB := universal_sublinear_deg_codim hαq_pos hαq_le X
  have hM_ge_2div : 2 / α ≤ (M : ℝ) :=
    le_trans (Nat.le_ceil (2 / α)) (by exact_mod_cast le_max_right 3 (Nat.ceil (2 / α)))
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hαq_le_half : (α_q : ℝ) ≤ α / 2 := by
    have hcast : (α_q : ℝ) = 1 / (M : ℝ) := by dsimp only [α_q]; push_cast; rfl
    rw [hcast, div_le_div_iff₀ hM_posR (by norm_num)]
    have h2 : 2 ≤ (M : ℝ) * α := (div_le_iff₀ hα_pos).mp hM_ge_2div
    linarith
  have hhalf_le : α / 2 ≤ α - c * α ^ 2 := by
    have : c * α ^ 2 = (c * α) * α := by ring
    nlinarith [hα_pos, hcα, this]
  have hsz_nn : (0 : ℝ) ≤ (X.andSize : ℝ) := Nat.cast_nonneg _
  nlinarith only [hB, hαq_le_half, hhalf_le, hsz_nn]

/-- Exact rational specialization of `Conjecture K` literally at `R = R_sublin (α / 2)` for every
rational `0 < α ≤ 2 / 3` and `c * α ≤ 1 / 2`. -/
theorem shared_formula_unconditional_conjecture_K_at_half
    {α : ℚ} (hα_pos : 0 < α) (hα_le : α ≤ 2 / 3) {c : ℝ} (hcα : c * (α : ℝ) ≤ 1 / 2)
    (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (X : SharedMultFormula U) :
    (affConstCodim X.eval 0 : ℝ) ≤ (7 / 4 : ℝ) * (α : ℝ) * (X.andSize : ℝ) ∨
    (affDegCodim X.eval (R_sublin (α / 2)) : ℝ) ≤ ((α : ℝ) - c * (α : ℝ) ^ 2) * (X.andSize : ℝ) := by
  right
  have hB := universal_sublinear_deg_codim (α := α / 2) (by linarith) (by linarith) X
  have hα_posR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
  have hcast : ((α / 2 : ℚ) : ℝ) = (α : ℝ) / 2 := by push_cast; rfl
  rw [hcast] at hB
  have hhalf_le : (α : ℝ) / 2 ≤ (α : ℝ) - c * (α : ℝ) ^ 2 := by
    have : c * (α : ℝ) ^ 2 = (c * (α : ℝ)) * (α : ℝ) := by ring
    nlinarith [hα_posR, hcα, this]
  have hsz_nn : (0 : ℝ) ≤ (X.andSize : ℝ) := Nat.cast_nonneg _
  nlinarith only [hB, hhalf_le, hsz_nn]

end Part4A_MilestonesConstDegAndConjK

/-! ### Part 4B: HEADLINE UNCONDITIONAL SUPERLINEAR `ω(n)` BOUNDS (PRIMES & ALL INTEGERS `n`) -/

section Part4B_SuperlinearOmegaNBounds

/-- Explicit dimension threshold `N₀_superlin := ⌈exp(6 · 10¹⁶)⌉` for the unconditional
`Ω(n · (log n)^{1/3} / (log log n)^{2/3})` lower bound (zero large integer powers). -/
noncomputable def N₀_superlin : ℕ := Nat.ceil (Real.exp (6 * 10 ^ 16 : ℝ))

/-- Elementary 2-line bound: `1 / 2 ≤ Real.log 2`. -/
private lemma half_le_real_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Elementary 1-line bound: `Real.log 2 ≤ 1`. -/
private lemma real_log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma real_exp_le_N₀_superlin : Real.exp (6 * 10 ^ 16 : ℝ) ≤ (N₀_superlin : ℝ) :=
  Nat.le_ceil _

private lemma nat_le_N₀_superlin_of_le_exp {m : ℕ} (hm : (m : ℝ) ≤ Real.exp (6 * 10 ^ 16 : ℝ)) :
    m ≤ N₀_superlin := by
  have h : (m : ℝ) ≤ (N₀_superlin : ℝ) := le_trans hm real_exp_le_N₀_superlin
  exact_mod_cast h

private lemma le_N₀_superlin_65536 : 65536 ≤ N₀_superlin := by
  refine nat_le_N₀_superlin_of_le_exp ?_
  have h1 : ((65536 : ℕ) : ℝ) ≤ (6 * 10 ^ 16 : ℝ) + 1 := by norm_num
  have h2 := Real.add_one_le_exp (6 * 10 ^ 16 : ℝ)
  linarith

/-- Elementary 4-line bound: for every `t > 0`, `Real.log t ≤ 8 * t ^ (1 / 8 : ℝ)`. -/
private lemma real_log_le_eight_rpow_one_eighth {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 8 * t ^ ((1 : ℝ) / 8) := by
  have hu : 0 < t ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos ht _
  have h1 : Real.log (t ^ ((1 : ℝ) / 8)) ≤ t ^ ((1 : ℝ) / 8) - 1 :=
    Real.log_le_sub_one_of_pos hu
  rw [Real.log_rpow ht] at h1
  linarith

/-- Elementary `Nat.sqrt` bound for `k_n` in `prime_n_single_monomial_three_halves_minus_n_three_fourths`:
for EVERY `n ≥ 65536`, `2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ≤ n / 2`! -/
private lemma prime_kn_le_half_n {n : ℕ} (hn : 65536 ≤ n) :
    2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ≤ n / 2 := by
  have hsq_le : Nat.sqrt n ≤ n / 256 := by
    by_contra hgt
    have hge : n / 256 + 1 ≤ Nat.sqrt n := by omega
    have hsq1 : (n / 256 + 1) * (n / 256 + 1) ≤ Nat.sqrt n * Nat.sqrt n :=
      Nat.mul_le_mul hge hge
    have hsq2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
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

/-- Core superlinear prime lower bound with constant `1 / 250` (yielding `c₀ = 1 / 500` on primes
and `c₀ / 2 = 1 / 1000` on ALL integers via Bertrand's postulate!). -/
private lemma prime_n_shared_formula_superlinear_core
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : N₀_superlin ≤ n) :
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1))
    ∀ (F : SharedMultFormula (GaloisField 2 n)),
      (∀ x, F.eval x = f_n x) →
      (1 / 250 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
          (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) ≤ (F.andSize : ℝ) := by
  intro f_n F hcomp
  have hn_65536 : 65536 ≤ n := le_trans le_N₀_superlin_65536 hn
  set x : ℝ := (n : ℝ)
  set y : ℝ := Real.log x
  set z : ℝ := Real.log y
  have hx_ge_exp : Real.exp (6 * 10 ^ 16 : ℝ) ≤ x :=
    le_trans real_exp_le_N₀_superlin ((Nat.cast_le (α := ℝ)).mpr hn)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ge_exp
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_real_log_two
  have hlog2_le : Real.log 2 ≤ 1 := real_log_two_le_one
  have hy_ge : (6 * 10 ^ 16 : ℝ) ≤ y := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx_ge_exp
    rwa [Real.log_exp] at h1
  have hy_pos : 0 < y := by linarith
  have hz_ge : (2 : ℝ) ≤ z := by
    have h16 : ((2 : ℝ) ^ (4 : ℕ)) ≤ y := by norm_num; linarith
    have h1 : Real.log ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.log y :=
      Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at h1
    change _ ≤ z at h1
    norm_num at h1
    linarith
  have hz_pos : 0 < z := by linarith
  -- Elementary upper bound `z^8 ≤ 8^8 * y`, hence `10^9 * z^2 ≤ y`!
  have hz8_le : z ^ 8 ≤ (8 : ℝ) ^ 8 * y := by
    have hz1 : z ≤ 8 * y ^ ((1 : ℝ) / 8) := real_log_le_eight_rpow_one_eighth hy_pos
    have hpow : z ^ 8 ≤ (8 * y ^ ((1 : ℝ) / 8)) ^ 8 :=
      pow_le_pow_left₀ (le_of_lt hz_pos) hz1 8
    have hsimp : (8 * y ^ ((1 : ℝ) / 8)) ^ 8 = (8 : ℝ) ^ 8 * y := by
      rw [mul_pow, ← Real.rpow_natCast (y ^ ((1 : ℝ) / 8)) 8,
        ← Real.rpow_mul (le_of_lt hy_pos)]
      norm_num
    linarith
  have hz2_le_y : (10 ^ 9 : ℝ) * z ^ 2 ≤ y := by
    have h4 : ((10 ^ 9 : ℝ) * z ^ 2) ^ 4 ≤ y ^ 4 := by
      have hrew : ((10 ^ 9 : ℝ) * z ^ 2) ^ 4 = (10 ^ 36 : ℝ) * z ^ 8 := by ring
      rw [hrew]
      have h1 : (10 ^ 36 : ℝ) * z ^ 8 ≤ (10 ^ 36 : ℝ) * ((8 : ℝ) ^ 8 * y) :=
        mul_le_mul_of_nonneg_left hz8_le (by positivity)
      have hy3 : (10 ^ 36 : ℝ) * (8 : ℝ) ^ 8 ≤ y ^ 3 := by
        have hlo : ((6 * 10 ^ 16 : ℝ)) ^ 3 ≤ y ^ 3 :=
          pow_le_pow_left₀ (by positivity) hy_ge 3
        have hnum : (10 ^ 36 : ℝ) * (8 : ℝ) ^ 8 ≤ ((6 * 10 ^ 16 : ℝ)) ^ 3 := by norm_num
        linarith
      have h2 : (10 ^ 36 : ℝ) * ((8 : ℝ) ^ 8 * y) ≤ y ^ 3 * y := by
        have : (10 ^ 36 : ℝ) * ((8 : ℝ) ^ 8 * y) = ((10 ^ 36 : ℝ) * (8 : ℝ) ^ 8) * y := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hy3 (le_of_lt hy_pos)
      have h3 : y ^ 3 * y = y ^ 4 := by ring
      linarith
    by_contra hlt
    push Not at hlt
    have hstrict : y ^ 4 < ((10 ^ 9 : ℝ) * z ^ 2) ^ 4 :=
      pow_lt_pow_left₀ hlt (le_of_lt hy_pos) (by norm_num)
    linarith
  set target : ℝ := (1 / 100 : ℝ) * y ^ ((1 : ℝ) / 3) / z ^ ((2 : ℝ) / 3)
  have htarget_pos : 0 < target := by
    dsimp only [target]
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hy_pos _))
      (Real.rpow_pos_of_pos hz_pos _)
  have htarget_cube : target ^ 3 = (1 / 10 ^ 6 : ℝ) * y / z ^ 2 := by
    dsimp only [target]
    rw [div_pow, mul_pow, ← Real.rpow_natCast (y ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (le_of_lt hy_pos), ← Real.rpow_natCast (z ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul (le_of_lt hz_pos)]
    norm_num
  have htarget_ge10 : (10 : ℝ) ≤ target := by
    by_contra hlt
    push Not at hlt
    have hcube : target ^ 3 < (10 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt (le_of_lt htarget_pos) (by norm_num)
    rw [htarget_cube] at hcube
    have hdiv : (10 : ℝ) ^ 3 ≤ (1 / 10 ^ 6 : ℝ) * y / z ^ 2 := by
      rw [le_div_iff₀ (pow_pos hz_pos 2)]
      linarith
    linarith
  set M : ℕ := Nat.floor target
  have hM_ge10 : 10 ≤ M := by
    have : Nat.floor (10 : ℝ) ≤ M := Nat.floor_mono htarget_ge10
    have h10 : Nat.floor (10 : ℝ) = 10 := by norm_num
    omega
  have hM_le_target : (M : ℝ) ≤ target := Nat.floor_le (le_of_lt htarget_pos)
  have htarget_lt_M1 : target < (M : ℝ) + 1 := Nat.lt_floor_add_one target
  have hM_ge_ratio : (10 / 11 : ℝ) * target ≤ (M : ℝ) := by
    have hM10 : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge10
    linarith
  -- Show `R_sublin (1 / M) ≤ Nat.sqrt n`!
  set α : ℚ := 1 / (M : ℚ)
  have hα_pos : 0 < α := div_pos one_pos (by exact_mod_cast (show 0 < M by omega))
  have hα_le : α ≤ 1 / 3 := by
    have h3 : (3 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show 3 ≤ M by omega)
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hq_eq : Nat.ceil (4 / α) = 4 * M := by
    have h1 : 4 / α = ((4 * M : ℕ) : ℚ) := by
      dsimp only [α]
      have hne : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      push_cast; field_simp
    rw [h1, Nat.ceil_natCast]
  set L : ℕ := Nat.log 2 (4 * M)
  have hR_le_pow : R_sublin α ≤ 2 ^ (202 * L ^ 2 * (4 * M) ^ 3) := by
    have h := R_sublin_upper_bound hα_pos hα_le
    simpa only [hq_eq] using h
  -- Bound `L ≤ 2 * z`:
  have h4M_le_y : (4 * M : ℝ) ≤ y := by
    have h4t : 4 * target ≤ y := by
      have hcube : (4 * target) ^ 3 ≤ y ^ 3 := by
        have hrew : (4 * target) ^ 3 = 64 * target ^ 3 := by ring
        rw [hrew, htarget_cube]
        have h1 : 64 * ((1 / 10 ^ 6 : ℝ) * y / z ^ 2) ≤ y := by
          have hz2_ge1 : (1 : ℝ) ≤ z ^ 2 := by nlinarith
          have hdiv : (1 / 10 ^ 6 : ℝ) * y / z ^ 2 ≤ (1 / 10 ^ 6 : ℝ) * y :=
            div_le_self (by positivity) hz2_ge1
          linarith
        have hy_le_y3 : y ≤ y ^ 3 := by
          have hy1 : (1 : ℝ) ≤ y := by linarith
          have hsq : y ≤ y ^ 2 := by nlinarith
          have hcube : y ^ 2 ≤ y ^ 3 := by
            have : y ^ 3 = y * y ^ 2 := by ring
            nlinarith
          linarith
        linarith
      by_contra hgt
      push Not at hgt
      have hst : y ^ 3 < (4 * target) ^ 3 := pow_lt_pow_left₀ hgt (le_of_lt hy_pos) (by norm_num)
      linarith
    linarith
  have hL_le_2z : (L : ℝ) ≤ 2 * z := by
    have h2L : (2 : ℕ) ^ L ≤ 4 * M := Nat.pow_log_le_self 2 (by omega)
    have h2LR : ((2 : ℝ) ^ L) ≤ (4 * M : ℝ) := by exact_mod_cast h2L
    have hlog := Real.log_le_log (by positivity) (le_trans h2LR h4M_le_y)
    rw [Real.log_pow] at hlog
    change (L : ℝ) * Real.log 2 ≤ z at hlog
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  -- Bound exponent `E := 202 * L^2 * (4 * M)^3`: `2 * E * log 2 ≤ y`!
  set E : ℕ := 202 * L ^ 2 * (4 * M) ^ 3
  have h2E_log2_le_y : ((2 * E : ℕ) : ℝ) * Real.log 2 ≤ y := by
    have hM3_le : (M : ℝ) ^ 3 ≤ (1 / 10 ^ 6 : ℝ) * y / z ^ 2 := by
      have h1 : (M : ℝ) ^ 3 ≤ target ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_target 3
      rwa [htarget_cube] at h1
    have hL2_le : (L : ℝ) ^ 2 ≤ 4 * z ^ 2 := by
      have h1 : (L : ℝ) ^ 2 ≤ (2 * z) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le_2z 2
      linarith
    have hprod : (L : ℝ) ^ 2 * (M : ℝ) ^ 3 ≤ (4 / 10 ^ 6 : ℝ) * y := by
      have h1 : (L : ℝ) ^ 2 * (M : ℝ) ^ 3 ≤ (4 * z ^ 2) * ((1 / 10 ^ 6 : ℝ) * y / z ^ 2) :=
        mul_le_mul hL2_le hM3_le (pow_nonneg (Nat.cast_nonneg M) 3) (by positivity)
      have hz2_ne : z ^ 2 ≠ 0 := ne_of_gt (pow_pos hz_pos 2)
      have hsimp : (4 * z ^ 2) * ((1 / 10 ^ 6 : ℝ) * y / z ^ 2) = (4 / 10 ^ 6 : ℝ) * y := by
        field_simp
      linarith
    have hER : ((2 * E : ℕ) : ℝ) = (25856 : ℝ) * ((L : ℝ) ^ 2 * (M : ℝ) ^ 3) := by
      dsimp only [E]; push_cast; ring
    rw [hER]
    have h2E_le : (25856 : ℝ) * ((L : ℝ) ^ 2 * (M : ℝ) ^ 3) ≤ y := by linarith
    have h2E_nn : (0 : ℝ) ≤ (25856 : ℝ) * ((L : ℝ) ^ 2 * (M : ℝ) ^ 3) := by positivity
    nlinarith
  have h2pow_le_n : (2 : ℕ) ^ (2 * E) ≤ n := by
    have hlog_le : Real.log ((2 : ℝ) ^ (2 * E)) ≤ Real.log x := by
      rw [Real.log_pow]; exact h2E_log2_le_y
    have hR : ((2 : ℝ) ^ (2 * E)) ≤ (n : ℝ) :=
      (Real.log_le_log_iff (by positivity) hx_pos).mp hlog_le
    exact_mod_cast hR
  have hR_le_sqrt : R_sublin α ≤ Nat.sqrt n := by
    have hsq : (2 ^ E) * (2 ^ E) ≤ n := by
      have h1 : (2 ^ E) * (2 ^ E) = 2 ^ (2 * E) := by rw [← pow_add]; congr 1; omega
      rw [h1]; exact h2pow_le_n
    exact le_trans hR_le_pow (Nat.le_sqrt.mpr hsq)
  -- Combine Theorem B with Ore prime-`n` directional degree resistance!
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime (by omega)
  let r := Nat.sqrt n
  let w := 2 * r + 4
  let T := Nat.sqrt (n / w)
  let k_n := n / (T + 1) + T * w + r - 1
  have hk_half : k_n ≤ n / 2 := le_trans hk_bound (prime_kn_le_half_n hn_65536)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hcod_lb : n ≤ affDegCodim f_n (R_sublin α) + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := R_sublin α) (by omega) hres
    rwa [hfin] at h1
  have hcod_eq : affDegCodim F.eval (R_sublin α) = affDegCodim f_n (R_sublin α) := by
    rw [funext hcomp]
  have hcod_ub : M * affDegCodim f_n (R_sublin α) ≤ F.andSize := by
    rw [← hcod_eq]; exact shared_formula_inv_M_exact (by omega) F
  have hcod_ge_half : (x / 2 : ℝ) ≤ (affDegCodim f_n (R_sublin α) : ℝ) := by
    have h2 : n ≤ 2 * affDegCodim f_n (R_sublin α) := by omega
    have h2R : (n : ℝ) ≤ 2 * (affDegCodim f_n (R_sublin α) : ℝ) := by exact_mod_cast h2
    change (n : ℝ) / 2 ≤ _; linarith
  have hM_cod_le : (M : ℝ) * (x / 2) ≤ (F.andSize : ℝ) := by
    have h1 : (M : ℝ) * (affDegCodim f_n (R_sublin α) : ℝ) ≤ (F.andSize : ℝ) := by
      exact_mod_cast hcod_ub
    have h2 : (M : ℝ) * (x / 2) ≤ (M : ℝ) * (affDegCodim f_n (R_sublin α) : ℝ) :=
      mul_le_mul_of_nonneg_left hcod_ge_half (Nat.cast_nonneg M)
    linarith
  have hfinal_eq : (1 / 250 : ℝ) * x * y ^ ((1 : ℝ) / 3) / z ^ ((2 : ℝ) / 3) =
      (2 / 5 : ℝ) * target * x := by
    dsimp only [target]; ring
  have hratio_le : (2 / 5 : ℝ) * target * x ≤ (M : ℝ) * (x / 2) := by
    have h1 : (2 / 5 : ℝ) * target ≤ (M : ℝ) / 2 := by linarith [hM_ge_ratio, htarget_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hx_pos)
    linarith
  rw [hfinal_eq]
  linarith

/-- **HEADLINE UNCONDITIONAL SUPERLINEAR WORLD RECORD ON PRIMES (`prime_n_shared_formula_superlinear_omega_n`):**
With explicit positive constant `c₀ = 1 / 500 > 0` and explicit threshold `N₀_superlin = ⌈exp(6 · 10¹⁶)⌉`,
for **EVERY prime `n ≥ N₀_superlin`** and **EVERY arbitrary shared-variable `{∧, ⊕, 1}`-formula**
`F : SharedMultFormula (GaloisField 2 n)` (unlimited free XOR gates!) computing the single trace
monomial `f_n(x) = Tr_{𝔽_{2^n}/𝔽_2}(x^{2^{⌊√n⌋ + 1} - 1})`:

  **`(F.andSize : ℝ) ≥ (1 / 500) * n * (Real.log n)^(1/3) / (Real.log (Real.log n))^(2/3)`**! -/
theorem prime_n_shared_formula_superlinear_omega_n :
    ∃ (c₀ : ℝ) (N₀ : ℕ), 0 < c₀ ∧
      ∀ {n : ℕ}, Nat.Prime n → N₀ ≤ n →
        ∀ (F : SharedMultFormula (GaloisField 2 n)),
          (∀ x, F.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1))) →
          (F.andSize : ℝ) ≥ c₀ * (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
            (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) := by
  refine ⟨1 / 500, N₀_superlin, by norm_num, fun {n} hprime hn F hcomp => ?_⟩
  have hcore := prime_n_shared_formula_superlinear_core hprime hn F hcomp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := hprime.two_le; exact_mod_cast (show 0 < n by omega)
  have hlog_ge : (6 * 10 ^ 16 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) (le_trans real_exp_le_N₀_superlin ((Nat.cast_le (α := ℝ)).mpr hn))
    rwa [Real.log_exp] at h1
  have h1 : (1 / 500 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
      (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) ≤
      (1 / 250 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
      (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) := by
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
    have hnum_nn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
        (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) :=
      div_nonneg (mul_nonneg (le_of_lt hn_pos) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (le_of_lt hll_pos) _)
    have heq1 : (1 / 500 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
        (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) =
        (1 / 500 : ℝ) * ((n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
        (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3)) := by ring
    have heq2 : (1 / 250 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
        (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) =
        (1 / 250 : ℝ) * ((n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
        (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3)) := by ring
    rw [heq1, heq2]; linarith
  exact le_trans h1 hcore

/-- **Clean `ω(n)` Divergence Form on Primes (`prime_n_shared_formula_omega_n`):**
For EVERY integer `C : ℕ`, there exists an explicit threshold `N_C : ℕ` such that for EVERY
prime `n ≥ N_C` and EVERY shared-variable `{∧, ⊕, 1}`-formula `F` computing `f_n`:
`C * n ≤ F.andSize`! -/
theorem prime_n_shared_formula_omega_n :
    ∀ C : ℕ, ∃ N_C : ℕ, ∀ {n : ℕ}, N_C ≤ n → Nat.Prime n →
      ∀ (F : SharedMultFormula (GaloisField 2 n)),
        (∀ x, F.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1))) →
        C * n ≤ F.andSize := by
  intro C
  let M : ℕ := max 3 (2 * C)
  let R_C : ℕ := R_sublin (1 / (M : ℚ))
  refine ⟨max 65536 (R_C ^ 2), fun {n} hn hprime F hcomp => ?_⟩
  let f_n : GaloisField 2 n → F2 :=
    fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1))
  have hn_65536 : 65536 ≤ n := le_trans (le_max_left _ _) hn
  have hn_sq : R_C ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have hr_ge : R_C ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn_sq)
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hprime (by omega)
  let r := Nat.sqrt n
  let w := 2 * r + 4
  let T := Nat.sqrt (n / w)
  let k_n := n / (T + 1) + T * w + r - 1
  have hk_half : k_n ≤ n / 2 := le_trans hk_bound (prime_kn_le_half_n hn_65536)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hcod_lb : n ≤ affDegCodim f_n R_C + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := R_C) (by omega) hres
    rwa [hfin] at h1
  have hcod_eq : affDegCodim F.eval R_C = affDegCodim f_n R_C := by rw [funext hcomp]
  have hcod_ub : M * affDegCodim f_n R_C ≤ F.andSize := by
    rw [← hcod_eq]; exact shared_formula_inv_M_exact (le_max_left 3 (2 * C)) F
  have h2n : n ≤ 2 * affDegCodim f_n R_C := by omega
  calc C * n ≤ C * (2 * affDegCodim f_n R_C) := Nat.mul_le_mul_left C h2n
    _ = 2 * C * affDegCodim f_n R_C := by ring
    _ ≤ M * affDegCodim f_n R_C := Nat.mul_le_mul_right _ (le_max_right 3 (2 * C))
    _ ≤ F.andSize := hcod_ub

/-- Explicit computable largest prime `p ≤ n` (for `n ≥ 2`, Bertrand's postulate guarantees
`n / 2 < largestPrimeLe n ≤ n`!). -/
def largestPrimeLe : ℕ → ℕ
  | 0 => 0
  | k + 1 => if Nat.Prime (k + 1) then k + 1 else largestPrimeLe k

lemma largestPrimeLe_le (n : ℕ) : largestPrimeLe n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    unfold largestPrimeLe; split_ifs
    · exact le_rfl
    · omega

lemma largestPrimeLe_ge_of_prime {p n : ℕ} (hp : Nat.Prime p) (hle : p ≤ n) :
    p ≤ largestPrimeLe n := by
  induction n with
  | zero => have := hp.two_le; omega
  | succ k ih =>
    unfold largestPrimeLe; split_ifs with hk
    · exact hle
    · have hlt : p ≤ k := by
        by_contra hgt
        have heq : p = k + 1 := by omega
        subst heq; exact hk hp
      exact ih hlt

lemma largestPrimeLe_prime_of_exists {n : ℕ} (hex : ∃ p ≤ n, Nat.Prime p) :
    Nat.Prime (largestPrimeLe n) := by
  induction n with
  | zero => rcases hex with ⟨p, hle, hp⟩; have := hp.two_le; omega
  | succ k ih =>
    unfold largestPrimeLe; split_ifs with hk
    · exact hk
    · rcases hex with ⟨p, hle, hp⟩
      refine ih ⟨p, ?_, hp⟩
      by_contra hgt
      have heq : p = k + 1 := by omega
      subst heq; exact hk hp

/-- **Bertrand's Postulate Corollary:** For EVERY integer `n ≥ 2`, `largestPrimeLe n` is prime
and satisfies `n / 2 < largestPrimeLe n ≤ n`! -/
lemma largestPrimeLe_prime_and_gt_half {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime (largestPrimeLe n) ∧ n / 2 < largestPrimeLe n ∧ largestPrimeLe n ≤ n := by
  obtain ⟨p, hp, hgt, hle2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hple : p ≤ n := by omega
  refine ⟨largestPrimeLe_prime_of_exists ⟨p, hple, hp⟩,
    lt_of_lt_of_le hgt (largestPrimeLe_ge_of_prime hp hple),
    largestPrimeLe_le n⟩

/-- Canonical `𝔽₂`-linear isomorphism `GaloisField 2 p ≃ₗ[F2] (Fin p → F2)` for `1 ≤ p`. -/
noncomputable def galoisEquivFin (p : ℕ) (hp : 1 ≤ p) :
    GaloisField 2 p ≃ₗ[F2] (Fin p → F2) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [GaloisField.finrank 2 (by omega), Module.finrank_fin_fun])

/-- Explicit `P`-computable padded family `paddedPrimeTrace n : (Fin n → F2) → F2` defined for
EVERY integer `n` (prime or composite!) by evaluating the single trace monomial
`Tr_{𝔽_{2^p}/𝔽_2}(x^{2^{⌊√p⌋ + 1} - 1})` on the first `p = largestPrimeLe n` coordinates. -/
noncomputable def paddedPrimeTrace (n : ℕ) (x : Fin n → F2) : F2 :=
  if h : 2 ≤ n then
    let p := largestPrimeLe n
    let e := galoisEquivFin p (largestPrimeLe_prime_and_gt_half h).1.one_le
    Algebra.trace F2 (GaloisField 2 p)
      ((e.symm (fun i : Fin p => x ⟨i.val, lt_of_lt_of_le i.isLt (largestPrimeLe_le n)⟩)) ^
        (2 ^ (Nat.sqrt p + 1) - 1))
  else 0

/-- Pullback lemma: any `SharedMultFormula (Fin n → F2)` computing `paddedPrimeTrace n` (`2 ≤ n`)
restricts (at identical `andSize`) to a `SharedMultFormula (GaloisField 2 p)` computing the
unpadded prime trace monomial `f_p` for `p = largestPrimeLe n`. -/
private lemma restrict_paddedPrimeTrace {n : ℕ} (hn : 2 ≤ n)
    (F : SharedMultFormula (Fin n → F2))
    (hcomp : ∀ x : Fin n → F2, F.eval x = paddedPrimeTrace n x) :
    let p := largestPrimeLe n
    ∃ F' : SharedMultFormula (GaloisField 2 p),
      F'.andSize = F.andSize ∧
      ∀ x : GaloisField 2 p,
        F'.eval x = Algebra.trace F2 (GaloisField 2 p) (x ^ (2 ^ (Nat.sqrt p + 1) - 1)) := by
  intro p
  have hp1 : 1 ≤ p := (largestPrimeLe_prime_and_gt_half hn).1.one_le
  let e := galoisEquivFin p hp1
  let pad : (Fin p → F2) →ₗ[F2] (Fin n → F2) :=
    { toFun := fun v i => if hi : i.val < p then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v => by funext i; by_cases hi : i.val < p <;> simp [hi]
      map_smul' := fun c v => by funext i; by_cases hi : i.val < p <;> simp [hi] }
  let ι : GaloisField 2 p →ₗ[F2] (Fin n → F2) := pad.comp e.toLinearMap
  refine ⟨F.restrictAffine 0 ι, F.restrictAffine_andSize 0 ι, fun x => ?_⟩
  rw [F.restrictAffine_eval, zero_add, hcomp (ι x)]
  unfold paddedPrimeTrace
  rw [dif_pos hn]
  dsimp only
  have hproj : (fun i : Fin p => ι x ⟨i.val, lt_of_lt_of_le i.isLt (largestPrimeLe_le n)⟩) = e x := by
    funext i
    change (if hi : i.val < p then e x ⟨i.val, hi⟩ else 0) = e x i
    rw [dif_pos i.isLt]
  rw [hproj, e.symm_apply_apply]

/-- **HEADLINE UNCONDITIONAL SUPERLINEAR WORLD RECORD FOR ALL INTEGERS `n` VIA BERTRAND'S POSTULATE (`all_n_shared_formula_superlinear_omega_n`):**
For **EVERY integer `n ≥ 2 * N₀_superlin`** (prime OR composite, even OR odd!) and **EVERY
arbitrary shared-variable `{∧, ⊕, 1}`-formula** `F : SharedMultFormula (Fin n → F2)` computing the
explicit `P`-computable padded family `paddedPrimeTrace n`:

  **`(F.andSize : ℝ) ≥ ((1 / 500) / 2) * n * (Real.log n)^(1/3) / (Real.log (Real.log n))^(2/3)`**! -/
theorem all_n_shared_formula_superlinear_omega_n :
    ∃ (c₀ : ℝ) (N₀ : ℕ), 0 < c₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n →
        ∀ (F : SharedMultFormula (Fin n → F2)),
          (∀ x, F.eval x = paddedPrimeTrace n x) →
          (F.andSize : ℝ) ≥ (c₀ / 2) * (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
            (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) := by
  refine ⟨1 / 500, 2 * N₀_superlin, by norm_num, fun {n} hn F hcomp => ?_⟩
  have hn2 : 2 ≤ n := by
    have h1 := le_N₀_superlin_65536
    omega
  obtain ⟨hprime, hgt_half, hp_le⟩ := largestPrimeLe_prime_and_gt_half hn2
  set p : ℕ := largestPrimeLe n
  have hp_ge : N₀_superlin ≤ p := by omega
  obtain ⟨F', hF'_sz, hF'_eval⟩ := restrict_paddedPrimeTrace hn2 F hcomp
  have hcore := prime_n_shared_formula_superlinear_core hprime hp_ge F' hF'_eval
  rw [hF'_sz] at hcore
  have hp_ge_half : (n : ℝ) / 2 ≤ (p : ℝ) := by
    have : n ≤ 2 * p := by omega
    have hR : (n : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast this
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlogp_ge : (6 * 10 ^ 16 : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) (le_trans real_exp_le_N₀_superlin ((Nat.cast_le (α := ℝ)).mpr hp_ge))
    rwa [Real.log_exp] at h1
  have hlogn_ge : (6 * 10 ^ 16 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp_le)
    linarith
  have hlogp_ge_910 : (9 / 10 : ℝ) * Real.log (n : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 : Real.log ((n : ℝ) / 2) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hp_ge_half
    rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at h1
    have h2 : Real.log 2 ≤ 1 := real_log_two_le_one
    linarith
  have hrpow_logp : (4 / 5 : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) ≤
      (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) := by
    have hcube : ((4 / 5 : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 ≤
        ((Real.log (p : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by linarith), ← Real.rpow_natCast ((Real.log (p : ℝ)) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by linarith)]
      norm_num
      linarith
    by_contra hgt
    push Not at hgt
    have hst : ((Real.log (p : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 <
        ((4 / 5 : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 :=
      pow_lt_pow_left₀ hgt (Real.rpow_nonneg (by linarith) _) (by norm_num)
    linarith
  have hll_le : (Real.log (Real.log (p : ℝ))) ^ ((2 : ℝ) / 3) ≤
      (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) := by
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp_le)
    have hllp_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith)
    exact Real.rpow_le_rpow (le_of_lt hllp_pos) (Real.log_le_log (by linarith) hlog_le) (by norm_num)
  have hllp_pos : 0 < (Real.log (Real.log (p : ℝ))) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hlln_pos : 0 < (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hnum_le : ((1 / 500 : ℝ) / 2) * (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) ≤
      (1 / 250 : ℝ) * (p : ℝ) * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) := by
    have hmul := mul_le_mul hp_ge_half hrpow_logp
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (le_of_lt hp_pos)
    have hnl_nn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) :=
      mul_nonneg (le_of_lt hn_pos) (Real.rpow_nonneg (by linarith) _)
    nlinarith
  have hdiv_le : ((1 / 500 : ℝ) / 2) * (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
      (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) ≤
      (1 / 250 : ℝ) * (p : ℝ) * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) /
      (Real.log (Real.log (p : ℝ))) ^ ((2 : ℝ) / 3) := by
    calc ((1 / 500 : ℝ) / 2) * (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
          (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3)
        ≤ (1 / 250 : ℝ) * (p : ℝ) * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) /
          (Real.log (Real.log (n : ℝ))) ^ ((2 : ℝ) / 3) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hlln_pos)
      _ ≤ (1 / 250 : ℝ) * (p : ℝ) * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) /
          (Real.log (Real.log (p : ℝ))) ^ ((2 : ℝ) / 3) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hp_pos))
              (Real.rpow_nonneg (by linarith) _)) hllp_pos hll_le
  exact le_trans hdiv_le hcore

/-- **Clean `ω(n)` Divergence Form for ALL Integers `n` (`all_n_shared_formula_omega_n`):**
For EVERY integer `C : ℕ`, there exists `N_C : ℕ` such that for EVERY integer `n ≥ N_C` (prime OR
composite!) and EVERY shared-variable `{∧, ⊕, 1}`-formula `F : SharedMultFormula (Fin n → F2)`
computing `paddedPrimeTrace n`: `C * n ≤ F.andSize`! -/
theorem all_n_shared_formula_omega_n :
    ∀ C : ℕ, ∃ N_C : ℕ, ∀ {n : ℕ}, N_C ≤ n →
      ∀ (F : SharedMultFormula (Fin n → F2)),
        (∀ x, F.eval x = paddedPrimeTrace n x) → C * n ≤ F.andSize := by
  intro C
  obtain ⟨N_p, hNp⟩ := prime_n_shared_formula_omega_n (2 * C)
  refine ⟨max 2 (2 * N_p), fun {n} hn F hcomp => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hprime, hgt_half, _⟩ := largestPrimeLe_prime_and_gt_half hn2
  set p : ℕ := largestPrimeLe n
  have hp_ge : N_p ≤ p := by have : 2 * N_p ≤ n := le_trans (le_max_right _ _) hn; omega
  obtain ⟨F', hF'_sz, hF'_eval⟩ := restrict_paddedPrimeTrace hn2 F hcomp
  have h2Cp : (2 * C) * p ≤ F'.andSize := hNp hp_ge hprime F' hF'_eval
  have hn_le_2p : n ≤ 2 * p := by omega
  calc C * n ≤ C * (2 * p) := Nat.mul_le_mul_left C hn_le_2p
    _ = (2 * C) * p := by ring
    _ ≤ F'.andSize := h2Cp
    _ = F.andSize := hF'_sz

end Part4B_SuperlinearOmegaNBounds

end SuperlinearSharedFormulaOmegaN
