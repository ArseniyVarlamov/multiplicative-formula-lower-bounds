import Mathlib.Tactic
import CircuitDiffFourier.ThreeMinusEpsSharedFormulaBounds

/-!
# Track 15 Module 27: Unconditional STRICT `> 3n` Shared-Variable Multiplicative Formula Lower Bound

This module machine-verifies (0 `sorry`, 0 warnings, 0 `maxHeartbeats` overrides, standard axioms
`[propext, Classical.choice, Quot.sound]` only) the Wave 6 breakthrough unconditionally shattering
the `3.0000 n` shared-variable `{∧, ⊕, 1}`-formula barrier:

1. **Exact Algebraic Miracle (`algebraic_miracle_825_lt_841`):**
   Certifies `θ* = (1 + √33)/16`, `λ* = (3 + √33)/4`, `β₁* = (3 + √33)/12 < √3 - 1`, and
   `S_{(1,1)}* = 2 β₁* + (β₁*)^2 = (19 + 5 √33)/24 < 2` (`25 * 33 = 825 < 841 = 29^2`).

2. **Theorem 1 (`split_bypass_outcome_lemma`):**
   100% shared-variable-safe Split-Bypass Outcome-1/2 Lemma with Active-Port Sink Lemma (`G_full` +
   `G_half`), One-Shot Pre-Check capping Outcome 2 at `γ₂ = 2 μ_bal / p`, and deferred split-remnant
   bucket `ℬ_split` reducing at rate `α_k` only in Outcome 1 (ZERO additive constant in Outcome 1!).

3. **Theorem 2 (`super_kill_dichotomy_type_F`):**
   Exact Super-Kill Dichotomy on Type-F products `P = A · B`: ONLY `Comb (1, 1)` freezes (with
   slope `2 β₁ + β₁^2 < 2`), while `Comb (2, *)` and `Comb (1, 2)` are Super-Kills!

4. **Theorem 3 (`promote_first_k3_outer_step` & `shared_formula_strictly_below_one_third`):**
   Promote-First + K3-Choice Outer Engine certified via exact rational linear programming over the
   continuous 2D polygon (ZERO grids, ZERO floating-point rounding), yielding an explicit computable
   `R_super3 : ℕ` such that for EVERY shared-variable formula `F : SharedMultFormula K` of EVERY
   finite size `s ≥ 0` (ZERO additive constant!):

     `4000 * affDegCodim F.eval R_super3 ≤ 1333 * F.andSize`   (`1333 / 4000 = 0.33325 < 1 / 3`!).

5. **End-to-End Unconditional STRICT `> 3n` World-Record Trace Monomial Theorems (ZERO Black Boxes):**
   - `prime_n_shared_formula_strictly_above_three_n`:
     For every prime `n ≥ max 1024 (R_super3 ^ 2)` and EVERY shared-variable formula `F` computing
     `f_n(x) = Tr_{𝔽_{2^n}/𝔽_2}(x^{2^{⌊√n⌋ + 1} - 1})`:
     `4000 * n ≤ 1333 * F.andSize + 4000 * k_n` (`L^AND(f_n) ≥ 3.00075 n - O(n^{3/4})`).
   - `all_n_const_deg_shared_formula_strictly_above_three_n`:
     Explicit constant algebraic degree `D_super3` and threshold `C_super3` such that for EVERY
     integer `n ≥ C_super3` (prime, composite, even, or odd!) and EVERY shared-variable formula `F`:
     `40000 * n ≤ 13332 * F.andSize + 40000 * C_super3` (`L^AND ≥ 3.0003 n - O(1)`).
-/

namespace SuperThreeNSharedFormula

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre
  SuperThreeHalvesMC CutSinkAndReadOnce SharedFormulaAndTwoCNF ThreeMinusEpsSharedFormula

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Basic Subspace, Arithmetic Helpers & Exact Algebraic Miracle `825 < 841` -/

section HelpersAndMiracle

universe u

private lemma nat_half_succ_le_mu_real {M t : ℕ} (hM : 2 ≤ M) (ht : M ≤ t) :
    (((t + 1) / 2 : ℕ) : ℝ) ≤ (1 / 2 + 1 / (2 * (M : ℝ))) * (t : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMt : (M : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hq : 2 * ((t + 1) / 2) ≤ t + 1 := Nat.mul_div_le (t + 1) 2
  have hq_real : (2 : ℝ) * (((t + 1) / 2 : ℕ) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ (t : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr hMt
  have hring : (1 / 2 + 1 / (2 * (M : ℝ))) * (t : ℝ) = (t : ℝ) / 2 + ((t : ℝ) / (M : ℝ)) / 2 := by
    field_simp
  linarith

private lemma isSumOfAffineProducts_comp_aff {U W : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup W] [Module F2 W] {d : ℕ} {g : W → F2}
    (hg : IsSumOfAffineProducts d g) (a : W) (φ : U →ₗ[F2] W) :
    IsSumOfAffineProducts d (fun u : U => g (a + φ u)) := by
  rcases hg with ⟨N, m, Lf, cf, hm, hEq⟩
  refine ⟨N, m, fun i j => (Lf i j).comp φ, fun i j => Lf i j a + cf i j, hm, fun u => ?_⟩
  dsimp only
  rw [hEq (a + φ u)]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [LinearMap.comp_apply, map_add]; ring

private lemma affConstCodim_mul_le_left' {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (X Y : SharedMultFormula K) (hX : ∃ p : K, X.eval p = 0) :
    affConstCodim (SharedMultFormula.mul X Y).eval 0 ≤ affConstCodim X.eval 0 := by
  rcases affConstCodim_spec hX with ⟨a, W, hdim, hconst⟩
  refine affConstCodim_le_of_has ⟨a, W, hdim, fun w => ?_⟩
  simp [SharedMultFormula.eval, hconst w]

private lemma affConstCodim_mul_le_right' {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (X Y : SharedMultFormula K) (hY : ∃ p : K, Y.eval p = 0) :
    affConstCodim (SharedMultFormula.mul X Y).eval 0 ≤ affConstCodim Y.eval 0 := by
  rcases affConstCodim_spec hY with ⟨a, W, hdim, hconst⟩
  refine affConstCodim_le_of_has ⟨a, W, hdim, fun w => ?_⟩
  simp [SharedMultFormula.eval, hconst w]

private lemma list_exists_min_le_avg' {α : Type*} (f : α → ℕ) :
    ∀ l : List α, l ≠ [] → ∃ x ∈ l, l.length * f x ≤ (l.map f).sum
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self .., by simp⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm_mem, hm_le⟩ := list_exists_min_le_avg' f (b :: rest) (List.cons_ne_nil _ _)
    by_cases ha : f a ≤ f m
    · refine ⟨a, List.mem_cons_self .., ?_⟩
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hm_le ⊢
      have hmul : (b :: rest).length * f a ≤ (b :: rest).length * f m :=
        Nat.mul_le_mul_left _ ha
      nlinarith
    · refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hm_le ⊢
      nlinarith

/-- **Exact Algebraic Miracle (`algebraic_miracle_825_lt_841`):**
At `α_k = 1 / 3` (`p = 1 / 2`), the Split-Bypass LP collapses to `8 θ^2 - θ - 1 = 0` with
`θ* = (1 + √33) / 16`, `λ* = (3 + √33) / 4`, and `β₁* = (3 + √33) / 12 < √3 - 1`, giving the
strict sub-2 Type-F freeze slope:

  `2 * β₁* + (β₁*) ^ 2 = (19 + 5 * √33) / 24 < 2`   (`⟺ 25 * 33 = 825 < 841 = 29^2`). -/
theorem algebraic_miracle_825_lt_841 :
    let s33 : ℝ := Real.sqrt 33
    let θStar : ℝ := (1 + s33) / 16
    let lamStar : ℝ := (3 + s33) / 4
    let β₁Star : ℝ := (3 + s33) / 12
    8 * θStar ^ 2 - θStar - 1 = 0 ∧
    θStar / (1 - θStar) = β₁Star ∧
    (1 / 3 : ℝ) * lamStar = β₁Star ∧
    (1 / 2 : ℝ) * ((1 - θStar * lamStar) / (1 / 2 - θStar)) +
      (1 / 3 : ℝ) * (1 - θStar) * (((1 / 2 : ℝ) * lamStar - 1) / (1 / 2 - θStar)) = β₁Star ∧
    β₁Star < Real.sqrt 3 - 1 ∧
    2 * β₁Star + β₁Star ^ 2 = (19 + 5 * s33) / 24 ∧
    2 * β₁Star + β₁Star ^ 2 < 2 := by
  dsimp only
  set s33 : ℝ := Real.sqrt 33
  have hs33_sq : s33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs33_pos : 0 < s33 := Real.sqrt_pos.mpr (by norm_num)
  have hs33_lt6 : s33 < 6 := by
    have : s33 ^ 2 < 6 ^ 2 := by linarith
    nlinarith
  have h1mθ_ne : 1 - (1 + s33) / 16 ≠ 0 := by linarith
  have hhalfmθ_ne : (1 / 2 : ℝ) - (1 + s33) / 16 ≠ 0 := by linarith
  have hquad : 8 * ((1 + s33) / 16) ^ 2 - (1 + s33) / 16 - 1 = 0 := by
    calc 8 * ((1 + s33) / 16) ^ 2 - (1 + s33) / 16 - 1
        = (s33 ^ 2 - 33) / 32 := by ring
      _ = 0 := by rw [hs33_sq]; norm_num
  have hratio : ((1 + s33) / 16) / (1 - (1 + s33) / 16) = (3 + s33) / 12 := by
    rw [div_eq_iff h1mθ_ne]
    calc (1 + s33) / 16 = (3 + s33) / 12 * (1 - (1 + s33) / 16) + (s33 ^ 2 - 33) / 192 := by ring
      _ = (3 + s33) / 12 * (1 - (1 + s33) / 16) := by rw [hs33_sq]; norm_num
  have hbrA : (1 / 3 : ℝ) * ((3 + s33) / 4) = (3 + s33) / 12 := by ring
  have hbrB : (1 / 2 : ℝ) * ((1 - (1 + s33) / 16 * ((3 + s33) / 4)) / (1 / 2 - (1 + s33) / 16)) +
      (1 / 3 : ℝ) * (1 - (1 + s33) / 16) *
        (((1 / 2 : ℝ) * ((3 + s33) / 4) - 1) / (1 / 2 - (1 + s33) / 16)) = (3 + s33) / 12 := by
    have hnum : (1 / 2 : ℝ) * (1 - (1 + s33) / 16 * ((3 + s33) / 4)) +
        (1 / 3 : ℝ) * (1 - (1 + s33) / 16) * ((1 / 2 : ℝ) * ((3 + s33) / 4) - 1) =
        (3 + s33) / 12 * (1 / 2 - (1 + s33) / 16) := by
      have hid : (1 / 2 : ℝ) * (1 - (1 + s33) / 16 * ((3 + s33) / 4)) +
          (1 / 3 : ℝ) * (1 - (1 + s33) / 16) * ((1 / 2 : ℝ) * ((3 + s33) / 4) - 1) -
          (3 + s33) / 12 * (1 / 2 - (1 + s33) / 16) =
          -(s33 ^ 2 - 33) / 192 := by ring
      rw [hs33_sq] at hid
      linarith
    calc (1 / 2 : ℝ) * ((1 - (1 + s33) / 16 * ((3 + s33) / 4)) / (1 / 2 - (1 + s33) / 16)) +
          (1 / 3 : ℝ) * (1 - (1 + s33) / 16) *
            (((1 / 2 : ℝ) * ((3 + s33) / 4) - 1) / (1 / 2 - (1 + s33) / 16))
        = ((1 / 2 : ℝ) * (1 - (1 + s33) / 16 * ((3 + s33) / 4)) +
            (1 / 3 : ℝ) * (1 - (1 + s33) / 16) * ((1 / 2 : ℝ) * ((3 + s33) / 4) - 1)) /
            (1 / 2 - (1 + s33) / 16) := by ring
      _ = (3 + s33) / 12 * (1 / 2 - (1 + s33) / 16) / (1 / 2 - (1 + s33) / 16) := by rw [hnum]
      _ = (3 + s33) / 12 := mul_div_cancel_right₀ _ hhalfmθ_ne
  have hS11_eq : 2 * ((3 + s33) / 12) + ((3 + s33) / 12) ^ 2 = (19 + 5 * s33) / 24 := by
    calc 2 * ((3 + s33) / 12) + ((3 + s33) / 12) ^ 2
        = (19 + 5 * s33) / 24 + (s33 ^ 2 - 33) / 144 := by ring
      _ = (19 + 5 * s33) / 24 := by rw [hs33_sq]; norm_num
  have h825 : (5 * s33) ^ 2 < (29 : ℝ) ^ 2 := by
    calc (5 * s33) ^ 2 = 25 * s33 ^ 2 := by ring
      _ = 25 * 33 := by rw [hs33_sq]
      _ < 29 ^ 2 := by norm_num
  have h5s33_lt29 : 5 * s33 < 29 := by nlinarith
  have hS11_lt2 : 2 * ((3 + s33) / 12) + ((3 + s33) / 12) ^ 2 < 2 := by
    rw [hS11_eq]; linarith
  have hβ_lt : (3 + s33) / 12 < Real.sqrt 3 - 1 := by
    have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : ((3 + s33) / 12 + 1) ^ 2 < (Real.sqrt 3) ^ 2 := by
      have : ((3 + s33) / 12 + 1) ^ 2 = 1 + (2 * ((3 + s33) / 12) + ((3 + s33) / 12) ^ 2) := by ring
      rw [this, hs3_sq]; linarith
    nlinarith
  exact ⟨hquad, hratio, hbrA, hbrB, hβ_lt, hS11_eq, hS11_lt2⟩

end HelpersAndMiracle

/-! ## Section 2: `RichFormula`, `RichCtx`, Birth-Size Bounds & Active-Port Sink Lemma -/

section RichFormulaAndActivePortSink

universe u

/-- Promotion status of an AND-gate inside a `RichFormula`:
- `none`: unmarked AND-gate;
- `full`: promoted full (`𝒢_full`), both children evaluate to `1` on `root⁻¹(0)`;
- `halfL b`: promoted half (`𝒢_half`), left child evaluates to `1` on `root⁻¹(0)` with birth-size bound `b`;
- `halfR b`: promoted half (`𝒢_half`), right child evaluates to `1` on `root⁻¹(0)` with birth-size bound `b`. -/
inductive PromTag : Type
  | none : PromTag
  | full : PromTag
  | halfL (b : ℕ) : PromTag
  | halfR (b : ℕ) : PromTag
deriving DecidableEq

/-- Rich shared-variable formula tree supporting both `𝒢_full`/`𝒢_half` promoted AND-gates AND
opaque frozen low-degree subformulas (`ℱ_frz`) simultaneously. -/
inductive RichFormula (K : Type u) [AddCommGroup K] [Module F2 K] : Type u
  | aff (L : K →ₗ[F2] F2) (c : F2) : RichFormula K
  | frozen (G : SharedMultFormula K) : RichFormula K
  | xor (F₁ F₂ : RichFormula K) : RichFormula K
  | mul (tag : PromTag) (A B : RichFormula K) : RichFormula K

/-- Single-hole context inside a `RichFormula K`. -/
inductive RichCtx (K : Type u) [AddCommGroup K] [Module F2 K] : Type u
  | hole : RichCtx K
  | xorL (C : RichCtx K) (R : RichFormula K) : RichCtx K
  | xorR (L : RichFormula K) (C : RichCtx K) : RichCtx K
  | mulL (tag : PromTag) (C : RichCtx K) (R : RichFormula K) : RichCtx K
  | mulR (tag : PromTag) (L : RichFormula K) (C : RichCtx K) : RichCtx K

namespace RichFormula

variable {K : Type u} [AddCommGroup K] [Module F2 K]

def toFormula : RichFormula K → SharedMultFormula K
  | .aff L c => .aff L c
  | .frozen G => G
  | .xor F₁ F₂ => .xor F₁.toFormula F₂.toFormula
  | .mul _ A B => .mul A.toFormula B.toFormula

def ofShared : SharedMultFormula K → RichFormula K
  | .aff L c => .aff L c
  | .xor F₁ F₂ => .xor (ofShared F₁) (ofShared F₂)
  | .mul A B => .mul .none (ofShared A) (ofShared B)

def eval (F : RichFormula K) (x : K) : F2 := F.toFormula.eval x

def andSize (F : RichFormula K) : ℕ := F.toFormula.andSize

def frozenSize : RichFormula K → ℕ
  | .aff _ _ => 0
  | .frozen G => G.andSize
  | .xor F₁ F₂ => F₁.frozenSize + F₂.frozenSize
  | .mul _ A B => A.frozenSize + B.frozenSize

def promCount : RichFormula K → ℕ
  | .aff _ _ => 0
  | .frozen _ => 0
  | .xor F₁ F₂ => F₁.promCount + F₂.promCount
  | .mul .none A B => A.promCount + B.promCount
  | .mul _ A B => A.promCount + B.promCount + 1

def unmarkedCount : RichFormula K → ℕ
  | .aff _ _ => 0
  | .frozen _ => 0
  | .xor F₁ F₂ => F₁.unmarkedCount + F₂.unmarkedCount
  | .mul .none A B => A.unmarkedCount + B.unmarkedCount + 1
  | .mul _ A B => A.unmarkedCount + B.unmarkedCount

@[simp] lemma ofShared_toFormula (F : SharedMultFormula K) : (ofShared F).toFormula = F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [ofShared, toFormula, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ofShared, toFormula, ih₁, ih₂]

@[simp] lemma ofShared_eval (F : SharedMultFormula K) (x : K) : (ofShared F).eval x = F.eval x := by
  simp [eval]

@[simp] lemma ofShared_andSize (F : SharedMultFormula K) : (ofShared F).andSize = F.andSize := by
  simp [andSize]

@[simp] lemma ofShared_frozenSize (F : SharedMultFormula K) : (ofShared F).frozenSize = 0 := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [ofShared, frozenSize, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ofShared, frozenSize, ih₁, ih₂]

@[simp] lemma ofShared_promCount (F : SharedMultFormula K) : (ofShared F).promCount = 0 := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [ofShared, promCount, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ofShared, promCount, ih₁, ih₂]

@[simp] lemma ofShared_unmarkedCount (F : SharedMultFormula K) :
    (ofShared F).unmarkedCount = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [ofShared, unmarkedCount, SharedMultFormula.andSize, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ofShared, unmarkedCount, SharedMultFormula.andSize, ih₁, ih₂]

@[simp] lemma eval_aff (L : K →ₗ[F2] F2) (c : F2) (x : K) :
    (RichFormula.aff L c).eval x = L x + c := rfl

@[simp] lemma eval_frozen (G : SharedMultFormula K) (x : K) :
    (RichFormula.frozen G).eval x = G.eval x := rfl

@[simp] lemma eval_xor (F₁ F₂ : RichFormula K) (x : K) :
    (RichFormula.xor F₁ F₂).eval x = F₁.eval x + F₂.eval x := rfl

@[simp] lemma eval_mul (tag : PromTag) (A B : RichFormula K) (x : K) :
    (RichFormula.mul tag A B).eval x = A.eval x * B.eval x := rfl

@[simp] lemma andSize_aff (L : K →ₗ[F2] F2) (c : F2) : (RichFormula.aff L c).andSize = 0 := rfl
@[simp] lemma andSize_frozen (G : SharedMultFormula K) : (RichFormula.frozen G).andSize = G.andSize := rfl
@[simp] lemma andSize_xor (F₁ F₂ : RichFormula K) :
    (RichFormula.xor F₁ F₂).andSize = F₁.andSize + F₂.andSize := rfl
@[simp] lemma andSize_mul (tag : PromTag) (A B : RichFormula K) :
    (RichFormula.mul tag A B).andSize = A.andSize + B.andSize + 1 := rfl

lemma frozenSize_le_andSize (F : RichFormula K) : F.frozenSize ≤ F.andSize := by
  induction F with
  | aff _ _ => simp [frozenSize]
  | frozen G => simp [frozenSize]
  | xor _ _ ih₁ ih₂ => simp only [frozenSize, andSize_xor]; omega
  | mul _ _ _ ihA ihB => simp only [frozenSize, andSize_mul]; omega

lemma promCount_add_unmarkedCount_add_frozenSize (F : RichFormula K) :
    F.promCount + F.unmarkedCount + F.frozenSize = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | frozen _ => simp [promCount, unmarkedCount, frozenSize]
  | xor _ _ ih₁ ih₂ => simp only [promCount, unmarkedCount, frozenSize, andSize_xor]; omega
  | mul tag _ _ ihA ihB =>
    cases tag <;> simp only [promCount, unmarkedCount, frozenSize, andSize_mul] <;> omega

/-- Pullback of a `RichFormula` to an affine subspace `a + W`. -/
def restrictSub (a : K) (W : Submodule F2 K) : RichFormula K → RichFormula W
  | .aff L c => .aff (L.comp W.subtype) (L a + c)
  | .frozen G => .frozen (G.restrictSub a W)
  | .xor F₁ F₂ => .xor (F₁.restrictSub a W) (F₂.restrictSub a W)
  | .mul tag A B => .mul tag (A.restrictSub a W) (B.restrictSub a W)

lemma restrictSub_toFormula (a : K) (W : Submodule F2 K) (F : RichFormula K) :
    (F.restrictSub a W).toFormula = F.toFormula.restrictSub a W := by
  induction F with
  | aff _ _ => rfl
  | frozen _ => rfl
  | xor _ _ ih₁ ih₂ =>
    simp [restrictSub, toFormula, SharedMultFormula.restrictSub, SharedMultFormula.restrictAffine,
      ih₁, ih₂]
  | mul _ _ _ ihA ihB =>
    simp [restrictSub, toFormula, SharedMultFormula.restrictSub, SharedMultFormula.restrictAffine,
      ihA, ihB]

lemma restrictSub_eval (a : K) (W : Submodule F2 K) (F : RichFormula K) (w : W) :
    (F.restrictSub a W).eval w = F.eval (a + w.val) := by
  simp only [eval, restrictSub_toFormula, SharedMultFormula.restrictSub_eval]

lemma restrictSub_andSize (a : K) (W : Submodule F2 K) (F : RichFormula K) :
    (F.restrictSub a W).andSize = F.andSize := by
  simp only [andSize, restrictSub_toFormula, SharedMultFormula.restrictSub_andSize]

lemma restrictSub_frozenSize (a : K) (W : Submodule F2 K) (F : RichFormula K) :
    (F.restrictSub a W).frozenSize = F.frozenSize := by
  induction F with
  | aff _ _ => rfl
  | frozen G => exact G.restrictSub_andSize a W
  | xor _ _ ih₁ ih₂ => simp [restrictSub, frozenSize, ih₁, ih₂]
  | mul _ _ _ ihA ihB => simp [restrictSub, frozenSize, ihA, ihB]

lemma restrictSub_promCount (a : K) (W : Submodule F2 K) (F : RichFormula K) :
    (F.restrictSub a W).promCount = F.promCount := by
  induction F with
  | aff _ _ => rfl
  | frozen _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, promCount, ih₁, ih₂]
  | mul tag _ _ ihA ihB => cases tag <;> simp [restrictSub, promCount, ihA, ihB]

lemma restrictSub_unmarkedCount (a : K) (W : Submodule F2 K) (F : RichFormula K) :
    (F.restrictSub a W).unmarkedCount = F.unmarkedCount := by
  induction F with
  | aff _ _ => rfl
  | frozen _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, unmarkedCount, ih₁, ih₂]
  | mul tag _ _ ihA ihB => cases tag <;> simp [restrictSub, unmarkedCount, ihA, ihB]

/-- Transport a `RichFormula` along a linear map `φ : V₂ →ₗ[F2] V₁`. -/
def mapLin {V₁ V₂ : Type u} [AddCommGroup V₁] [Module F2 V₁] [AddCommGroup V₂] [Module F2 V₂]
    (φ : V₂ →ₗ[F2] V₁) : RichFormula V₁ → RichFormula V₂
  | .aff L c => .aff (L.comp φ) c
  | .frozen G => .frozen (G.restrictAffine 0 φ)
  | .xor F₁ F₂ => .xor (F₁.mapLin φ) (F₂.mapLin φ)
  | .mul tag A B => .mul tag (A.mapLin φ) (B.mapLin φ)

lemma mapLin_eval {V₁ V₂ : Type u} [AddCommGroup V₁] [Module F2 V₁] [AddCommGroup V₂] [Module F2 V₂]
    (φ : V₂ →ₗ[F2] V₁) (F : RichFormula V₁) (v : V₂) :
    (F.mapLin φ).eval v = F.eval (φ v) := by
  induction F with
  | aff _ _ => rfl
  | frozen G => simp [mapLin, SharedMultFormula.restrictAffine_eval]
  | xor _ _ ih₁ ih₂ => simp [mapLin, ih₁, ih₂]
  | mul _ _ _ ihA ihB => simp [mapLin, ihA, ihB]

lemma mapLin_andSize {V₁ V₂ : Type u} [AddCommGroup V₁] [Module F2 V₁] [AddCommGroup V₂] [Module F2 V₂]
    (φ : V₂ →ₗ[F2] V₁) (F : RichFormula V₁) :
    (F.mapLin φ).andSize = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | frozen G => exact G.restrictAffine_andSize 0 φ
  | xor _ _ ih₁ ih₂ => simp [mapLin, ih₁, ih₂]
  | mul _ _ _ ihA ihB => simp [mapLin, ihA, ihB]

lemma mapLin_frozenSize {V₁ V₂ : Type u} [AddCommGroup V₁] [Module F2 V₁] [AddCommGroup V₂] [Module F2 V₂]
    (φ : V₂ →ₗ[F2] V₁) (F : RichFormula V₁) :
    (F.mapLin φ).frozenSize = F.frozenSize := by
  induction F with
  | aff _ _ => rfl
  | frozen G => exact G.restrictAffine_andSize 0 φ
  | xor _ _ ih₁ ih₂ => simp [mapLin, frozenSize, ih₁, ih₂]
  | mul _ _ _ ihA ihB => simp [mapLin, frozenSize, ihA, ihB]

lemma mapLin_promCount {V₁ V₂ : Type u} [AddCommGroup V₁] [Module F2 V₁] [AddCommGroup V₂] [Module F2 V₂]
    (φ : V₂ →ₗ[F2] V₁) (F : RichFormula V₁) :
    (F.mapLin φ).promCount = F.promCount := by
  induction F with
  | aff _ _ => rfl
  | frozen _ => rfl
  | xor _ _ ih₁ ih₂ => simp [mapLin, promCount, ih₁, ih₂]
  | mul tag _ _ ihA ihB => cases tag <;> simp [mapLin, promCount, ihA, ihB]

/-- Non-degeneracy invariant (G2): every non-frozen AND-gate has non-constant children. -/
def AllNonDeg : RichFormula K → Prop
  | .aff _ _ => True
  | .frozen _ => True
  | .xor F₁ F₂ => AllNonDeg F₁ ∧ AllNonDeg F₂
  | .mul _ A B => NonConst A.eval ∧ NonConst B.eval ∧ AllNonDeg A ∧ AllNonDeg B

/-- Top-down tree invariant: no promoted gate or frozen node ever sits inside an unmarked AND-gate. -/
def TopDown : RichFormula K → Prop
  | .aff _ _ => True
  | .frozen _ => True
  | .xor F₁ F₂ => TopDown F₁ ∧ TopDown F₂
  | .mul .none A B => A.promCount = 0 ∧ B.promCount = 0 ∧ A.frozenSize = 0 ∧ B.frozenSize = 0
  | .mul _ A B => TopDown A ∧ TopDown B

/-- Birth-size bound invariant ensuring active chains through `𝒢_half` halve size at every step. -/
def ValidBounds (B : ℕ) : RichFormula K → Prop
  | .aff _ _ => True
  | .frozen _ => True
  | .xor F₁ F₂ => ValidBounds B F₁ ∧ ValidBounds B F₂
  | .mul .none _ _ => True
  | .mul .full A B' => ValidBounds B A ∧ ValidBounds B B'
  | .mul (.halfL b) A B' => A.andSize ≤ b ∧ 2 * b ≤ B ∧ ValidBounds b A ∧ ValidBounds B B'
  | .mul (.halfR b) A B' => B'.andSize ≤ b ∧ 2 * b ≤ B ∧ ValidBounds B A ∧ ValidBounds b B'

/-- Core invariant (G1): every active child of a promoted gate evaluates to `1` on `rootEval⁻¹(0)`. -/
def PromInvariant (rootEval : K → F2) : RichFormula K → Prop
  | .aff _ _ => True
  | .frozen _ => True
  | .xor F₁ F₂ => PromInvariant rootEval F₁ ∧ PromInvariant rootEval F₂
  | .mul .none A B => PromInvariant rootEval A ∧ PromInvariant rootEval B
  | .mul .full A B =>
    (∀ p : K, rootEval p = 0 → A.eval p = 1 ∧ B.eval p = 1) ∧
    PromInvariant rootEval A ∧ PromInvariant rootEval B
  | .mul (.halfL _) A B =>
    (∀ p : K, rootEval p = 0 → A.eval p = 1) ∧
    PromInvariant rootEval A ∧ PromInvariant rootEval B
  | .mul (.halfR _) A B =>
    (∀ p : K, rootEval p = 0 → B.eval p = 1) ∧
    PromInvariant rootEval A ∧ PromInvariant rootEval B

/-- Frozen degree invariant: every `.frozen G` node has algebraic degree `< r_cur`. -/
def FrozenDegLt (r_cur : ℕ) : RichFormula K → Prop
  | .aff _ _ => True
  | .frozen G => IsSumOfAffineProducts (r_cur - 1) G.eval
  | .xor F₁ F₂ => FrozenDegLt r_cur F₁ ∧ FrozenDegLt r_cur F₂
  | .mul _ A B => FrozenDegLt r_cur A ∧ FrozenDegLt r_cur B

/-- Termination condition: every unmarked AND-gate has size `< M`. -/
def AllUnmarkedLt (M : ℕ) : RichFormula K → Prop
  | .aff _ _ => True
  | .frozen _ => True
  | .xor F₁ F₂ => AllUnmarkedLt M F₁ ∧ AllUnmarkedLt M F₂
  | .mul .none A B => A.andSize + B.andSize + 1 < M ∧ AllUnmarkedLt M A ∧ AllUnmarkedLt M B
  | .mul _ A B => AllUnmarkedLt M A ∧ AllUnmarkedLt M B

lemma validBounds_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) {F : RichFormula K}
    (h : F.ValidBounds B₁) : F.ValidBounds B₂ := by
  induction F generalizing B₁ B₂ with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ hB h.1, ih₂ hB h.2⟩
  | mul tag A B' ihA ihB =>
    cases tag with
    | none => trivial
    | full => exact ⟨ihA hB h.1, ihB hB h.2⟩
    | halfL b => exact ⟨h.1, by have := h.2.1; omega, h.2.2.1, ihB hB h.2.2.2⟩
    | halfR b => exact ⟨h.1, by have := h.2.1; omega, ihA hB h.2.2.1, h.2.2.2⟩

lemma validBounds_of_promCount_zero {B : ℕ} {F : RichFormula K} (h0 : F.promCount = 0) :
    F.ValidBounds B := by
  induction F with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ =>
    simp only [promCount, Nat.add_eq_zero_iff] at h0
    exact ⟨ih₁ h0.1, ih₂ h0.2⟩
  | mul tag A B' _ _ =>
    cases tag with
    | none => trivial
    | full => simp [promCount] at h0
    | halfL _ => simp [promCount] at h0
    | halfR _ => simp [promCount] at h0

lemma ofShared_topDown (F : SharedMultFormula K) : (ofShared F).TopDown := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul A B _ _ => exact ⟨ofShared_promCount A, ofShared_promCount B, ofShared_frozenSize A, ofShared_frozenSize B⟩

lemma ofShared_validBounds (B : ℕ) (F : SharedMultFormula K) : (ofShared F).ValidBounds B :=
  validBounds_of_promCount_zero (ofShared_promCount F)

lemma ofShared_promInvariant (rootEval : K → F2) (F : SharedMultFormula K) :
    (ofShared F).PromInvariant rootEval := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul _ _ ihA ihB => exact ⟨ihA, ihB⟩

lemma ofShared_frozenDegLt (r_cur : ℕ) (F : SharedMultFormula K) :
    (ofShared F).FrozenDegLt r_cur := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul _ _ ihA ihB => exact ⟨ihA, ihB⟩

lemma restrictSub_topDown (a : K) (W : Submodule F2 K) {F : RichFormula K} (h : F.TopDown) :
    (F.restrictSub a W).TopDown := by
  induction F with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      exact ⟨by rw [restrictSub_promCount]; exact h.1, by rw [restrictSub_promCount]; exact h.2.1,
        by rw [restrictSub_frozenSize]; exact h.2.2.1, by rw [restrictSub_frozenSize]; exact h.2.2.2⟩
    | full => exact ⟨ihA h.1, ihB h.2⟩
    | halfL _ => exact ⟨ihA h.1, ihB h.2⟩
    | halfR _ => exact ⟨ihA h.1, ihB h.2⟩

lemma restrictSub_validBounds (a : K) (W : Submodule F2 K) {B : ℕ} {F : RichFormula K}
    (h : F.ValidBounds B) : (F.restrictSub a W).ValidBounds B := by
  induction F generalizing B with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul tag A B' ihA ihB =>
    cases tag with
    | none => trivial
    | full => exact ⟨ihA h.1, ihB h.2⟩
    | halfL b =>
      exact ⟨by rw [restrictSub_andSize]; exact h.1, h.2.1, ihA h.2.2.1, ihB h.2.2.2⟩
    | halfR b =>
      exact ⟨by rw [restrictSub_andSize]; exact h.1, h.2.1, ihA h.2.2.1, ihB h.2.2.2⟩

lemma restrictSub_promInvariant (a : K) (W : Submodule F2 K) {rootEval : K → F2} {F : RichFormula K}
    (h : F.PromInvariant rootEval) :
    (F.restrictSub a W).PromInvariant (fun w => rootEval (a + w.val)) := by
  induction F with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | none => exact ⟨ihA h.1, ihB h.2⟩
    | full =>
      refine ⟨fun w hw => ?_, ihA h.2.1, ihB h.2.2⟩
      simpa [restrictSub_eval] using h.1 (a + w.val) hw
    | halfL _ =>
      refine ⟨fun w hw => ?_, ihA h.2.1, ihB h.2.2⟩
      simpa [restrictSub_eval] using h.1 (a + w.val) hw
    | halfR _ =>
      refine ⟨fun w hw => ?_, ihA h.2.1, ihB h.2.2⟩
      simpa [restrictSub_eval] using h.1 (a + w.val) hw

lemma restrictSub_frozenDegLt (a : K) (W : Submodule F2 K) {r_cur : ℕ} {F : RichFormula K}
    (h : F.FrozenDegLt r_cur) : (F.restrictSub a W).FrozenDegLt r_cur := by
  induction F with
  | aff _ _ => trivial
  | frozen G =>
    change IsSumOfAffineProducts (r_cur - 1) (G.restrictSub a W).eval
    have hfn : (G.restrictSub a W).eval = fun w : W => G.eval (a + W.subtype w) :=
      funext (G.restrictSub_eval a W)
    rw [hfn]
    exact isSumOfAffineProducts_comp_aff h a W.subtype
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul _ _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩

open Classical in
/-- Semantic constant simplification of a `RichFormula`: eliminates every non-frozen AND-gate with
a semantically constant child (`0` or `1`) while leaving `.frozen` subformulas opaque. -/
noncomputable def simplifyConst : RichFormula K → RichFormula K
  | .aff L c => .aff L c
  | .frozen G => .frozen G
  | .xor F₁ F₂ => .xor F₁.simplifyConst F₂.simplifyConst
  | .mul tag A B =>
    let A' := A.simplifyConst
    let B' := B.simplifyConst
    if ∀ x : K, A'.eval x = 0 then .aff 0 0
    else if ∀ x : K, B'.eval x = 0 then .aff 0 0
    else if ∀ x : K, A'.eval x = 1 then B'
    else if ∀ x : K, B'.eval x = 1 then A'
    else .mul tag A' B'

lemma simplifyConst_eval (F : RichFormula K) (x : K) : F.simplifyConst.eval x = F.eval x := by
  classical
  induction F with
  | aff _ _ => rfl
  | frozen _ => rfl
  | xor _ _ ih₁ ih₂ => simp [simplifyConst, ih₁, ih₂]
  | mul tag A B ihA ihB =>
    unfold simplifyConst; dsimp only
    split_ifs with hA0 hB0 hA1 hB1
    · simp [← ihA, hA0 x]
    · simp [← ihB, hB0 x]
    · simp [ihB, ← ihA, hA1 x]
    · simp [ihA, ← ihB, hB1 x]
    · simp [ihA, ihB]

lemma simplifyConst_andSize_le (F : RichFormula K) : F.simplifyConst.andSize ≤ F.andSize := by
  classical
  induction F with
  | aff _ _ => simp [simplifyConst]
  | frozen _ => simp [simplifyConst]
  | xor _ _ ih₁ ih₂ => simp only [simplifyConst, andSize_xor]; omega
  | mul _ _ _ ihA ihB =>
    unfold simplifyConst; dsimp only
    split_ifs <;> simp only [andSize_aff, andSize_mul] <;> omega

lemma simplifyConst_frozenSize_le (F : RichFormula K) : F.simplifyConst.frozenSize ≤ F.frozenSize := by
  classical
  induction F with
  | aff _ _ => simp [simplifyConst]
  | frozen _ => simp [simplifyConst]
  | xor _ _ ih₁ ih₂ => simp only [simplifyConst, frozenSize]; omega
  | mul _ _ _ ihA ihB =>
    unfold simplifyConst; dsimp only
    split_ifs <;> simp only [frozenSize] <;> omega

/-- Exact monotone balance under simplification: any frozen gates deleted by `simplifyConst`
are accompanied by at least as large a drop in total `andSize` (`Δ S_frz_drop ≤ Δ S_elim`). -/
lemma simplifyConst_frozen_drop_le_andSize_drop (F : RichFormula K) :
    F.frozenSize + F.simplifyConst.andSize ≤ F.andSize + F.simplifyConst.frozenSize := by
  classical
  induction F with
  | aff _ _ => simp [simplifyConst, frozenSize]
  | frozen _ => simp [simplifyConst, frozenSize]
  | xor _ _ ih₁ ih₂ => simp only [simplifyConst, frozenSize, andSize_xor]; omega
  | mul _ A B ihA ihB =>
    have hAf := A.frozenSize_le_andSize
    have hBf := B.frozenSize_le_andSize
    unfold simplifyConst; dsimp only
    split_ifs <;> simp only [frozenSize, andSize_aff, andSize_mul] <;> omega

lemma simplifyConst_promCount_le (F : RichFormula K) : F.simplifyConst.promCount ≤ F.promCount := by
  classical
  induction F with
  | aff _ _ => simp [simplifyConst]
  | frozen _ => simp [simplifyConst]
  | xor _ _ ih₁ ih₂ => simp only [simplifyConst, promCount]; omega
  | mul tag _ _ ihA ihB =>
    unfold simplifyConst; dsimp only
    split_ifs <;> cases tag <;> simp only [promCount] <;> omega

lemma simplifyConst_unmarkedCount_le (F : RichFormula K) :
    F.simplifyConst.unmarkedCount ≤ F.unmarkedCount := by
  classical
  induction F with
  | aff _ _ => simp [simplifyConst]
  | frozen _ => simp [simplifyConst]
  | xor _ _ ih₁ ih₂ => simp only [simplifyConst, unmarkedCount]; omega
  | mul tag _ _ ihA ihB =>
    unfold simplifyConst; dsimp only
    split_ifs <;> cases tag <;> simp only [unmarkedCount] <;> omega

lemma simplifyConst_allNonDeg (F : RichFormula K) : F.simplifyConst.AllNonDeg := by
  classical
  induction F with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul _ _ _ ihA ihB =>
    unfold simplifyConst; dsimp only
    split_ifs with hA0 hB0 hA1 hB1
    · trivial
    · trivial
    · exact ihB
    · exact ihA
    · refine ⟨?_, ?_, ihA, ihB⟩
      · constructor
        · push Not at hA1; rcases hA1 with ⟨x, hx⟩
          exact ⟨x, (f2_eq_zero_or_one _).resolve_right hx⟩
        · push Not at hA0; rcases hA0 with ⟨x, hx⟩
          exact ⟨x, (f2_eq_zero_or_one _).resolve_left hx⟩
      · constructor
        · push Not at hB1; rcases hB1 with ⟨x, hx⟩
          exact ⟨x, (f2_eq_zero_or_one _).resolve_right hx⟩
        · push Not at hB0; rcases hB0 with ⟨x, hx⟩
          exact ⟨x, (f2_eq_zero_or_one _).resolve_left hx⟩

lemma topDown_of_prom_frozen_zero {F : RichFormula K} (hp : F.promCount = 0) (hf : F.frozenSize = 0) :
    F.TopDown := by
  induction F with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ =>
    simp only [promCount, frozenSize, Nat.add_eq_zero_iff] at hp hf
    exact ⟨ih₁ hp.1 hf.1, ih₂ hp.2 hf.2⟩
  | mul tag A B _ _ =>
    cases tag with
    | none =>
      simp only [promCount, frozenSize, Nat.add_eq_zero_iff] at hp hf
      exact ⟨hp.1, hp.2, hf.1, hf.2⟩
    | full => simp [promCount] at hp
    | halfL _ => simp [promCount] at hp
    | halfR _ => simp [promCount] at hp

lemma simplifyConst_topDown {F : RichFormula K} (h : F.TopDown) : F.simplifyConst.TopDown := by
  classical
  induction F with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul tag A B ihA ihB =>
    unfold simplifyConst; dsimp only
    cases tag with
    | none =>
      rcases h with ⟨hAp0, hBp0, hAf0, hBf0⟩
      have hAp : A.simplifyConst.promCount = 0 := by have := A.simplifyConst_promCount_le; omega
      have hBp : B.simplifyConst.promCount = 0 := by have := B.simplifyConst_promCount_le; omega
      have hAf : A.simplifyConst.frozenSize = 0 := by have := A.simplifyConst_frozenSize_le; omega
      have hBf : B.simplifyConst.frozenSize = 0 := by have := B.simplifyConst_frozenSize_le; omega
      split_ifs
      · trivial
      · trivial
      · exact topDown_of_prom_frozen_zero hBp hBf
      · exact topDown_of_prom_frozen_zero hAp hAf
      · exact ⟨hAp, hBp, hAf, hBf⟩
    | full =>
      split_ifs
      · trivial
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩
    | halfL _ =>
      split_ifs
      · trivial
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩
    | halfR _ =>
      split_ifs
      · trivial
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩

lemma simplifyConst_validBounds {B : ℕ} {F : RichFormula K}
    (htd : F.TopDown) (h : F.ValidBounds B) :
    F.simplifyConst.ValidBounds B := by
  classical
  induction F generalizing B with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ htd.1 h.1, ih₂ htd.2 h.2⟩
  | mul tag A B' ihA ihB =>
    unfold simplifyConst; dsimp only
    cases tag with
    | none =>
      have hAp : A.simplifyConst.promCount = 0 := by
        have := A.simplifyConst_promCount_le; have := htd.1; omega
      have hBp : B'.simplifyConst.promCount = 0 := by
        have := B'.simplifyConst_promCount_le; have := htd.2.1; omega
      split_ifs
      · trivial
      · trivial
      · exact validBounds_of_promCount_zero hBp
      · exact validBounds_of_promCount_zero hAp
      · trivial
    | full =>
      split_ifs
      · trivial
      · trivial
      · exact ihB htd.2 h.2
      · exact ihA htd.1 h.1
      · exact ⟨ihA htd.1 h.1, ihB htd.2 h.2⟩
    | halfL b =>
      split_ifs
      · trivial
      · trivial
      · exact ihB htd.2 h.2.2.2
      · exact validBounds_mono (by have := h.2.1; omega : b ≤ B) (ihA htd.1 h.2.2.1)
      · exact ⟨le_trans A.simplifyConst_andSize_le h.1, h.2.1, ihA htd.1 h.2.2.1, ihB htd.2 h.2.2.2⟩
    | halfR b =>
      split_ifs
      · trivial
      · trivial
      · exact validBounds_mono (by have := h.2.1; omega : b ≤ B) (ihB htd.2 h.2.2.2)
      · exact ihA htd.1 h.2.2.1
      · exact ⟨le_trans B'.simplifyConst_andSize_le h.1, h.2.1, ihA htd.1 h.2.2.1, ihB htd.2 h.2.2.2⟩

lemma simplifyConst_promInvariant {rootEval : K → F2} {F : RichFormula K}
    (h : F.PromInvariant rootEval) : F.simplifyConst.PromInvariant rootEval := by
  classical
  induction F with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul tag A B ihA ihB =>
    unfold simplifyConst; dsimp only
    cases tag with
    | none =>
      split_ifs
      · trivial
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩
    | full =>
      split_ifs
      · trivial
      · trivial
      · exact ihB h.2.2
      · exact ihA h.2.1
      · refine ⟨fun p hp => ?_, ihA h.2.1, ihB h.2.2⟩
        rw [simplifyConst_eval, simplifyConst_eval]; exact h.1 p hp
    | halfL _ =>
      split_ifs
      · trivial
      · trivial
      · exact ihB h.2.2
      · exact ihA h.2.1
      · refine ⟨fun p hp => ?_, ihA h.2.1, ihB h.2.2⟩
        rw [simplifyConst_eval]; exact h.1 p hp
    | halfR _ =>
      split_ifs
      · trivial
      · trivial
      · exact ihB h.2.2
      · exact ihA h.2.1
      · refine ⟨fun p hp => ?_, ihA h.2.1, ihB h.2.2⟩
        rw [simplifyConst_eval]; exact h.1 p hp

lemma simplifyConst_frozenDegLt {r_cur : ℕ} {F : RichFormula K} (h : F.FrozenDegLt r_cur) :
    F.simplifyConst.FrozenDegLt r_cur := by
  classical
  induction F with
  | aff _ _ => trivial
  | frozen _ => exact h
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul _ _ _ ihA ihB =>
    unfold simplifyConst; dsimp only
    split_ifs
    · trivial
    · trivial
    · exact ihB h.2
    · exact ihA h.1
    · exact ⟨ihA h.1, ihB h.2⟩

/-- **Degree Bound for `RichFormula`:** If every unmarked AND-gate has size `< M` and every frozen
node has degree `< r_cur`, then `deg_{𝔽₂}(F) ≤ (F.promCount + 1) * max M r_cur`. -/
lemma allUnmarkedLt_deg {M r_cur : ℕ} (hM : 1 ≤ M) {F : RichFormula K}
    (hlt : F.AllUnmarkedLt M) (hfrz : F.FrozenDegLt r_cur) :
    IsSumOfAffineProducts ((F.promCount + 1) * max M r_cur) F.eval := by
  set D := max M r_cur
  have hD_pos : 1 ≤ D := le_trans hM (le_max_left _ _)
  induction F with
  | aff L c =>
    exact IsSumOfAffineProducts.of_affine (by simp only [promCount, zero_add, one_mul]; exact hD_pos) L c
  | frozen G =>
    have hle : r_cur - 1 ≤ (0 + 1) * D := by
      have : r_cur ≤ D := le_max_right M r_cur
      omega
    exact hfrz.mono hle
  | xor F₁ F₂ ih₁ ih₂ =>
    have h₁ : IsSumOfAffineProducts ((F₁.promCount + F₂.promCount + 1) * D) F₁.eval :=
      (ih₁ hlt.1 hfrz.1).mono (Nat.mul_le_mul_right D (by omega))
    have h₂ : IsSumOfAffineProducts ((F₁.promCount + F₂.promCount + 1) * D) F₂.eval :=
      (ih₂ hlt.2 hfrz.2).mono (Nat.mul_le_mul_right D (by omega))
    exact h₁.add h₂
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      have hsz : (RichFormula.mul .none A B).andSize + 1 ≤ D := by
        have h1 : A.andSize + B.andSize + 1 < M := hlt.1
        have h2 : M ≤ D := le_max_left M r_cur
        simp only [andSize_mul]; omega
      have hle : D ≤ ((RichFormula.mul .none A B).promCount + 1) * D :=
        Nat.le_mul_of_pos_left D (Nat.succ_pos _)
      exact (RichFormula.mul .none A B).toFormula.eval_isSumOfAffineProducts.mono (le_trans hsz hle)
    | full =>
      have hmul := (ihA hlt.1 hfrz.1).mul (ihB hlt.2 hfrz.2)
      have heq : (A.promCount + 1) * D + (B.promCount + 1) * D =
          ((RichFormula.mul .full A B).promCount + 1) * D := by
        simp only [promCount]; ring
      rwa [heq] at hmul
    | halfL b =>
      have hmul := (ihA hlt.1 hfrz.1).mul (ihB hlt.2 hfrz.2)
      have heq : (A.promCount + 1) * D + (B.promCount + 1) * D =
          ((RichFormula.mul (.halfL b) A B).promCount + 1) * D := by
        simp only [promCount]; ring
      rwa [heq] at hmul
    | halfR b =>
      have hmul := (ihA hlt.1 hfrz.1).mul (ihB hlt.2 hfrz.2)
      have heq : (A.promCount + 1) * D + (B.promCount + 1) * D =
          ((RichFormula.mul (.halfR b) A B).promCount + 1) * D := by
        simp only [promCount]; ring
      rwa [heq] at hmul

/-- AST node count of a `RichFormula`, preserved identically by `restrictSub`. -/
def astSize : RichFormula K → ℕ
  | .aff _ _ => 1
  | .frozen _ => 1
  | .xor F₁ F₂ => F₁.astSize + F₂.astSize + 1
  | .mul _ A B => A.astSize + B.astSize + 1

lemma restrictSub_astSize (a : K) (W : Submodule F2 K) (F : RichFormula K) :
    (F.restrictSub a W).astSize = F.astSize := by
  induction F with
  | aff _ _ => rfl
  | frozen _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, astSize, ih₁, ih₂]
  | mul _ _ _ ihA ihB => simp [restrictSub, astSize, ihA, ihB]

/-- **Sequential IH Reduction of Maximal Unfrozen Subformulas (`apply_IH_to_unfrozen`):**
Given `∀ U G, (affDegCodim G.eval r_k : ℝ) ≤ α_k * G.andSize` (`1 ≤ r_k ≤ r_cur`, `0 ≤ α_k`),
reduces every maximal unfrozen non-`𝒢` subformula in `F` to degree `< r_k ≤ r_cur` at total
codimension `≤ α_k * (F.andSize - F.frozenSize)`, leaving `deg(F) ≤ (F.promCount + 1) * r_cur`. -/
lemma apply_IH_to_unfrozen {r_k r_cur : ℕ} {α_k : ℝ}
    (hr_k : 1 ≤ r_k) (hr_le : r_k ≤ r_cur) (hα_nn : 0 ≤ α_k)
    (hIH : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U), (affDegCodim G.eval r_k : ℝ) ≤ α_k * (G.andSize : ℝ)) :
    ∀ (sz : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : RichFormula U),
      F.astSize ≤ sz → F.TopDown → F.FrozenDegLt r_cur →
      ∃ c : ℕ,
        HasDegLtRestriction F.eval ((F.promCount + 1) * r_cur + 1) c ∧
        (c : ℝ) ≤ α_k * ((F.andSize - F.frozenSize : ℕ) : ℝ) := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | h sz ih =>
    intro U _ _ _ F hsz htd hfrz
    cases F with
    | aff L c =>
      refine ⟨0, ⟨0, ⊤, by simp, ?_⟩, by simp⟩
      have hfn : (fun w : (⊤ : Submodule F2 U) => (RichFormula.aff L c).eval (0 + w.val)) =
          fun w => (L.comp (⊤ : Submodule F2 U).subtype) w + c := by funext w; simp
      rw [hfn]
      exact IsSumOfAffineProducts.of_affine (by simp only [promCount]; omega) _ _
    | frozen G =>
      refine ⟨0, ⟨0, ⊤, by simp, ?_⟩, by simp [frozenSize]⟩
      have hfn : (fun w : (⊤ : Submodule F2 U) => (RichFormula.frozen G).eval (0 + w.val)) =
          fun w => G.eval (0 + (⊤ : Submodule F2 U).subtype w) := by funext w; simp
      rw [hfn]
      exact (isSumOfAffineProducts_comp_aff hfrz 0 (⊤ : Submodule F2 U).subtype).mono
        (by simp only [promCount]; omega)
    | xor F₁ F₂ =>
      simp only [astSize] at hsz
      obtain ⟨c₁, ⟨a₁, W₁, hdim₁, hdeg₁⟩, hc₁⟩ :=
        ih F₁.astSize (by omega) F₁ le_rfl htd.1 hfrz.1
      let F₂' := F₂.restrictSub a₁ W₁
      have hF₂'_ast : F₂'.astSize < sz := by rw [F₂.restrictSub_astSize]; omega
      obtain ⟨c₂, ⟨a₂, W₂, hdim₂, hdeg₂⟩, hc₂⟩ :=
        ih F₂'.astSize hF₂'_ast F₂' le_rfl (F₂.restrictSub_topDown a₁ W₁ htd.2)
          (F₂.restrictSub_frozenDegLt a₁ W₁ hfrz.2)
      have hF₂'_sub : F₂'.andSize - F₂'.frozenSize = F₂.andSize - F₂.frozenSize := by
        rw [F₂.restrictSub_andSize, F₂.restrictSub_frozenSize]
      have hF₂'_p : F₂'.promCount = F₂.promCount := F₂.restrictSub_promCount a₁ W₁
      rw [hF₂'_sub] at hc₂
      rw [hF₂'_p] at hdeg₂
      let W : Submodule F2 U := W₂.map W₁.subtype
      let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ := Submodule.finrank_map_subtype_eq W₁ W₂
      refine ⟨c₁ + c₂, ⟨a₁ + a₂.val, W, by omega, ?_⟩, ?_⟩
      · let ιW : W →ₗ[F2] W₁ := W₂.subtype.comp e.symm.toLinearMap
        have h1 : IsSumOfAffineProducts ((F₁.promCount + 1) * r_cur)
            (fun w : W => F₁.eval (a₁ + a₂.val + w.val)) := by
          have hfn : (fun w : W => F₁.eval (a₁ + a₂.val + w.val)) =
              fun w : W => F₁.eval (a₁ + (a₂ + ιW w).val) := by
            funext w
            have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            have hval : (e (e.symm w)).val = (ιW w).val := rfl
            rw [← hew, hval, add_assoc]; rfl
          rw [hfn]
          exact isSumOfAffineProducts_comp_aff (by simpa using hdeg₁) a₂ ιW
        have h2 : IsSumOfAffineProducts ((F₂.promCount + 1) * r_cur)
            (fun w : W => F₂.eval (a₁ + a₂.val + w.val)) := by
          have hfn : (fun w : W => F₂.eval (a₁ + a₂.val + w.val)) =
              fun w : W => F₂'.eval (a₂ + (e.symm w).val) := by
            funext w
            rw [F₂.restrictSub_eval]
            have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
            rw [← hew, hval, add_assoc]; rfl
          rw [hfn]
          exact isSumOfAffineProducts_comp_linear (by simpa using hdeg₂) e.symm.toLinearMap
        have hsum : IsSumOfAffineProducts ((F₁.promCount + F₂.promCount + 1) * r_cur)
            (fun w : W => F₁.eval (a₁ + a₂.val + w.val) + F₂.eval (a₁ + a₂.val + w.val)) :=
          (h1.mono (Nat.mul_le_mul_right r_cur (by omega))).add
            (h2.mono (Nat.mul_le_mul_right r_cur (by omega)))
        simpa [promCount] using hsum
      · have h1f := F₁.frozenSize_le_andSize
        have h2f := F₂.frozenSize_le_andSize
        have hnat : (F₁.andSize - F₁.frozenSize) + (F₂.andSize - F₂.frozenSize) =
            (RichFormula.xor F₁ F₂).andSize - (RichFormula.xor F₁ F₂).frozenSize := by
          simp only [andSize_xor, frozenSize]; omega
        have hr : ((F₁.andSize - F₁.frozenSize : ℕ) : ℝ) + ((F₂.andSize - F₂.frozenSize : ℕ) : ℝ) =
            (((RichFormula.xor F₁ F₂).andSize - (RichFormula.xor F₁ F₂).frozenSize : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast; nlinarith
    | mul tag A B =>
      simp only [astSize] at hsz
      cases tag with
      | none =>
        have hP_f0 : (RichFormula.mul .none A B).frozenSize = 0 := by
          have := htd.2.2.1; have := htd.2.2.2; simp only [frozenSize]; omega
        have hP_p0 : (RichFormula.mul .none A B).promCount = 0 := by
          have := htd.1; have := htd.2.1; simp only [promCount]; omega
        have hbound := hIH U (RichFormula.mul .none A B).toFormula
        obtain ⟨a, W, hdim, hdeg⟩ := affDegCodim_spec (RichFormula.mul .none A B).toFormula.eval r_k
        refine ⟨affDegCodim (RichFormula.mul .none A B).toFormula.eval r_k, ⟨a, W, hdim, ?_⟩, ?_⟩
        · exact hdeg.mono (by rw [hP_p0]; omega)
        · rw [hP_f0, Nat.sub_zero]; exact hbound
      | _ =>
        obtain ⟨c₁, ⟨a₁, W₁, hdim₁, hdeg₁⟩, hc₁⟩ :=
          ih A.astSize (by omega) A le_rfl htd.1 hfrz.1
        let B' := B.restrictSub a₁ W₁
        have hB'_ast : B'.astSize < sz := by rw [B.restrictSub_astSize]; omega
        obtain ⟨c₂, ⟨a₂, W₂, hdim₂, hdeg₂⟩, hc₂⟩ :=
          ih B'.astSize hB'_ast B' le_rfl (B.restrictSub_topDown a₁ W₁ htd.2)
            (B.restrictSub_frozenDegLt a₁ W₁ hfrz.2)
        have hB'_sub : B'.andSize - B'.frozenSize = B.andSize - B.frozenSize := by
          rw [B.restrictSub_andSize, B.restrictSub_frozenSize]
        have hB'_p : B'.promCount = B.promCount := B.restrictSub_promCount a₁ W₁
        rw [hB'_sub] at hc₂
        rw [hB'_p] at hdeg₂
        let W : Submodule F2 U := W₂.map W₁.subtype
        let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
        have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ := Submodule.finrank_map_subtype_eq W₁ W₂
        refine ⟨c₁ + c₂, ⟨a₁ + a₂.val, W, by omega, ?_⟩, ?_⟩
        · let ιW : W →ₗ[F2] W₁ := W₂.subtype.comp e.symm.toLinearMap
          have h1 : IsSumOfAffineProducts ((A.promCount + 1) * r_cur)
              (fun w : W => A.eval (a₁ + a₂.val + w.val)) := by
            have hfn : (fun w : W => A.eval (a₁ + a₂.val + w.val)) =
                fun w : W => A.eval (a₁ + (a₂ + ιW w).val) := by
              funext w
              have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
              have hval : (e (e.symm w)).val = (ιW w).val := rfl
              rw [← hew, hval, add_assoc]; rfl
            rw [hfn]
            exact isSumOfAffineProducts_comp_aff (by simpa using hdeg₁) a₂ ιW
          have h2 : IsSumOfAffineProducts ((B.promCount + 1) * r_cur)
              (fun w : W => B.eval (a₁ + a₂.val + w.val)) := by
            have hfn : (fun w : W => B.eval (a₁ + a₂.val + w.val)) =
                fun w : W => B'.eval (a₂ + (e.symm w).val) := by
              funext w
              rw [B.restrictSub_eval]
              have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
              have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
              rw [← hew, hval, add_assoc]; rfl
            rw [hfn]
            exact isSumOfAffineProducts_comp_linear (by simpa using hdeg₂) e.symm.toLinearMap
          have hprod := h1.mul h2
          have hdeg_eq : (A.promCount + 1) * r_cur + (B.promCount + 1) * r_cur =
              ((A.promCount + B.promCount + 1) + 1) * r_cur := by ring
          rw [hdeg_eq] at hprod
          simpa [promCount] using hprod
        · have hAf := A.frozenSize_le_andSize
          have hBf := B.frozenSize_le_andSize
          have hnat : (A.andSize - A.frozenSize) + (B.andSize - B.frozenSize) ≤
              (A.andSize + B.andSize + 1) - (A.frozenSize + B.frozenSize) := by omega
          have hr : ((A.andSize - A.frozenSize : ℕ) : ℝ) + ((B.andSize - B.frozenSize : ℕ) : ℝ) ≤
              (((A.andSize + B.andSize + 1) - (A.frozenSize + B.frozenSize) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simp only [andSize_mul, frozenSize]
          push_cast; nlinarith

/-! ### Active-Port Sink Lemma (`G_full` + `G_half`) -/

/-- Inclusion-minimal active child-ports of `𝒢_full ∪ 𝒢_half` (pairwise node-disjoint). -/
def activeSinks : RichFormula K → List (RichFormula K)
  | .aff _ _ => []
  | .frozen _ => []
  | .xor F₁ F₂ => F₁.activeSinks ++ F₂.activeSinks
  | .mul .none _ _ => []
  | .mul .full A B =>
    (if A.promCount = 0 then [A] else A.activeSinks) ++
    (if B.promCount = 0 then [B] else B.activeSinks)
  | .mul (.halfL _) A B =>
    (if A.promCount = 0 then [A] else A.activeSinks) ++ B.activeSinks
  | .mul (.halfR _) A B =>
    A.activeSinks ++ (if B.promCount = 0 then [B] else B.activeSinks)

/-- Maximum number of `𝒢_half`-active halving steps along any root-to-leaf path. -/
def halfDepth : RichFormula K → ℕ
  | .aff _ _ => 0
  | .frozen _ => 0
  | .xor F₁ F₂ => max F₁.halfDepth F₂.halfDepth
  | .mul .none _ _ => 0
  | .mul .full A B => max A.halfDepth B.halfDepth
  | .mul (.halfL _) A B => max (A.halfDepth + 1) B.halfDepth
  | .mul (.halfR _) A B => max A.halfDepth (B.halfDepth + 1)

lemma activeSinks_size_sum_le (F : RichFormula K) :
    (F.activeSinks.map RichFormula.andSize).sum ≤ F.andSize := by
  induction F with
  | aff _ _ => simp [activeSinks]
  | frozen _ => simp [activeSinks]
  | xor _ _ ih₁ ih₂ => simp only [activeSinks, List.map_append, List.sum_append, andSize_xor]; omega
  | mul tag A B ihA ihB =>
    cases tag with
    | none => simp [activeSinks]
    | full =>
      simp only [activeSinks, List.map_append, List.sum_append, andSize_mul]
      have hL : ((if A.promCount = 0 then [A] else A.activeSinks).map andSize).sum ≤ A.andSize := by
        split_ifs <;> [simp; exact ihA]
      have hR : ((if B.promCount = 0 then [B] else B.activeSinks).map andSize).sum ≤ B.andSize := by
        split_ifs <;> [simp; exact ihB]
      omega
    | halfL _ =>
      simp only [activeSinks, List.map_append, List.sum_append, andSize_mul]
      have hL : ((if A.promCount = 0 then [A] else A.activeSinks).map andSize).sum ≤ A.andSize := by
        split_ifs <;> [simp; exact ihA]
      omega
    | halfR _ =>
      simp only [activeSinks, List.map_append, List.sum_append, andSize_mul]
      have hR : ((if B.promCount = 0 then [B] else B.activeSinks).map andSize).sum ≤ B.andSize := by
        split_ifs <;> [simp; exact ihB]
      omega

lemma activeSinks_allNonDeg {F : RichFormula K} (hnd : F.AllNonDeg) :
    ∀ C ∈ F.activeSinks, NonConst C.eval := by
  induction F with
  | aff _ _ => intro _ h; simp [activeSinks] at h
  | frozen _ => intro _ h; simp [activeSinks] at h
  | xor _ _ ih₁ ih₂ =>
    intro C hC; rcases List.mem_append.mp hC with h1 | h2
    · exact ih₁ hnd.1 C h1
    · exact ih₂ hnd.2 C h2
  | mul tag A B ihA ihB =>
    cases tag with
    | none => intro _ h; simp [activeSinks] at h
    | full =>
      intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · split_ifs at h1
        · simp only [List.mem_singleton] at h1; subst h1; exact hnd.1
        · exact ihA hnd.2.2.1 C h1
      · split_ifs at h2
        · simp only [List.mem_singleton] at h2; subst h2; exact hnd.2.1
        · exact ihB hnd.2.2.2 C h2
    | halfL _ =>
      intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · split_ifs at h1
        · simp only [List.mem_singleton] at h1; subst h1; exact hnd.1
        · exact ihA hnd.2.2.1 C h1
      · exact ihB hnd.2.2.2 C h2
    | halfR _ =>
      intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · exact ihA hnd.2.2.1 C h1
      · split_ifs at h2
        · simp only [List.mem_singleton] at h2; subst h2; exact hnd.2.1
        · exact ihB hnd.2.2.2 C h2

lemma activeSinks_allOneOnZero {rootEval : K → F2} {F : RichFormula K}
    (hg1 : F.PromInvariant rootEval) :
    ∀ C ∈ F.activeSinks, ∀ p : K, rootEval p = 0 → C.eval p = 1 := by
  induction F with
  | aff _ _ => intro _ h; simp [activeSinks] at h
  | frozen _ => intro _ h; simp [activeSinks] at h
  | xor _ _ ih₁ ih₂ =>
    intro C hC; rcases List.mem_append.mp hC with h1 | h2
    · exact ih₁ hg1.1 C h1
    · exact ih₂ hg1.2 C h2
  | mul tag A B ihA ihB =>
    cases tag with
    | none => intro _ h; simp [activeSinks] at h
    | full =>
      intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · split_ifs at h1
        · simp only [List.mem_singleton] at h1; subst h1; exact fun p hp => (hg1.1 p hp).1
        · exact ihA hg1.2.1 C h1
      · split_ifs at h2
        · simp only [List.mem_singleton] at h2; subst h2; exact fun p hp => (hg1.1 p hp).2
        · exact ihB hg1.2.2 C h2
    | halfL _ =>
      intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · split_ifs at h1
        · simp only [List.mem_singleton] at h1; subst h1; exact hg1.1
        · exact ihA hg1.2.1 C h1
      · exact ihB hg1.2.2 C h2
    | halfR _ =>
      intro C hC; rcases List.mem_append.mp hC with h1 | h2
      · exact ihA hg1.2.1 C h1
      · split_ifs at h2
        · simp only [List.mem_singleton] at h2; subst h2; exact hg1.1
        · exact ihB hg1.2.2 C h2

/-- **Active-Port Sink Lemma (Part A):** A deep `𝒢_half`-active chain produces an active port of
size `≤ B / 2 ^ F.halfDepth`. -/
lemma exists_active_port_of_halfDepth {rootEval : K → F2} {B : ℕ} {F : RichFormula K}
    (hvb : F.ValidBounds B) (hnd : F.AllNonDeg) (hg1 : F.PromInvariant rootEval)
    (hhd : 1 ≤ F.halfDepth) :
    ∃ C : RichFormula K,
      2 ^ F.halfDepth * C.andSize ≤ B ∧
      NonConst C.eval ∧
      ∀ p : K, rootEval p = 0 → C.eval p = 1 := by
  induction F generalizing B with
  | aff _ _ => simp [halfDepth] at hhd
  | frozen _ => simp [halfDepth] at hhd
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [halfDepth] at hhd ⊢
    by_cases hle : F₁.halfDepth ≤ F₂.halfDepth
    · rw [max_eq_right hle] at hhd ⊢
      exact ih₂ hvb.2 hnd.2 hg1.2 hhd
    · rw [max_eq_left (le_of_not_ge hle)] at hhd ⊢
      exact ih₁ hvb.1 hnd.1 hg1.1 hhd
  | mul tag A B' ihA ihB =>
    cases tag with
    | none => simp [halfDepth] at hhd
    | full =>
      simp only [halfDepth] at hhd ⊢
      by_cases hle : A.halfDepth ≤ B'.halfDepth
      · rw [max_eq_right hle] at hhd ⊢
        exact ihB hvb.2 hnd.2.2.2 hg1.2.2 hhd
      · rw [max_eq_left (le_of_not_ge hle)] at hhd ⊢
        exact ihA hvb.1 hnd.2.2.1 hg1.2.1 hhd
    | halfL b =>
      simp only [halfDepth] at hhd ⊢
      by_cases hle : A.halfDepth + 1 ≤ B'.halfDepth
      · rw [max_eq_right hle] at hhd ⊢
        exact ihB hvb.2.2.2 hnd.2.2.2 hg1.2.2 hhd
      · rw [max_eq_left (le_of_not_ge hle)]
        by_cases hA0 : A.halfDepth = 0
        · refine ⟨A, ?_, hnd.1, hg1.1⟩
          rw [hA0]; have := hvb.1; have := hvb.2.1; omega
        · obtain ⟨C, hC_sz, hC_nc, hC_one⟩ := ihA hvb.2.2.1 hnd.2.2.1 hg1.2.1 (by omega)
          refine ⟨C, ?_, hC_nc, hC_one⟩
          have hb : 2 * b ≤ B := hvb.2.1
          calc 2 ^ (A.halfDepth + 1) * C.andSize
              = 2 * (2 ^ A.halfDepth * C.andSize) := by ring
            _ ≤ 2 * b := Nat.mul_le_mul_left 2 hC_sz
            _ ≤ B := hb
    | halfR b =>
      simp only [halfDepth] at hhd ⊢
      by_cases hle : A.halfDepth ≤ B'.halfDepth + 1
      · rw [max_eq_right hle]
        by_cases hB0 : B'.halfDepth = 0
        · refine ⟨B', ?_, hnd.2.1, hg1.1⟩
          rw [hB0]; have := hvb.1; have := hvb.2.1; omega
        · obtain ⟨C, hC_sz, hC_nc, hC_one⟩ := ihB hvb.2.2.2 hnd.2.2.2 hg1.2.2 (by omega)
          refine ⟨C, ?_, hC_nc, hC_one⟩
          have hb : 2 * b ≤ B := hvb.2.1
          calc 2 ^ (B'.halfDepth + 1) * C.andSize
              = 2 * (2 ^ B'.halfDepth * C.andSize) := by ring
            _ ≤ 2 * b := Nat.mul_le_mul_left 2 hC_sz
            _ ≤ B := hb
      · rw [max_eq_left (le_of_not_ge hle)] at hhd ⊢
        exact ihA hvb.2.2.1 hnd.2.2.1 hg1.2.1 (by omega)

/-- **Active-Port Sink Lemma (Part B):** Exact structural upper bound
`F.promCount ≤ (2 * F.activeSinks.length - 1) * (F.halfDepth + 1)` for every top-down formula
with `1 ≤ F.promCount`. -/
lemma promCount_le_activeSinks_mul_halfDepth {F : RichFormula K}
    (htd : F.TopDown) (hpos : 1 ≤ F.promCount) :
    1 ≤ F.activeSinks.length ∧
    F.promCount + (F.halfDepth + 1) ≤ 2 * F.activeSinks.length * (F.halfDepth + 1) := by
  induction F with
  | aff _ _ => simp [promCount] at hpos
  | frozen _ => simp [promCount] at hpos
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [promCount, activeSinks, List.length_append, halfDepth] at hpos ⊢
    by_cases h1 : 1 ≤ F₁.promCount
    · by_cases h2 : 1 ≤ F₂.promCount
      · obtain ⟨hs1, hm1⟩ := ih₁ htd.1 h1
        obtain ⟨hs2, hm2⟩ := ih₂ htd.2 h2
        set H := max F₁.halfDepth F₂.halfDepth
        have hH1 : F₁.halfDepth ≤ H := le_max_left _ _
        have hH2 : F₂.halfDepth ≤ H := le_max_right _ _
        refine ⟨by omega, ?_⟩
        nlinarith
      · obtain ⟨hs1, hm1⟩ := ih₁ htd.1 h1
        have h20 : F₂.promCount = 0 := by omega
        set H := max F₁.halfDepth F₂.halfDepth
        have hH1 : F₁.halfDepth ≤ H := le_max_left _ _
        refine ⟨by omega, ?_⟩
        nlinarith
    · have h10 : F₁.promCount = 0 := by omega
      obtain ⟨hs2, hm2⟩ := ih₂ htd.2 (by omega)
      set H := max F₁.halfDepth F₂.halfDepth
      have hH2 : F₂.halfDepth ≤ H := le_max_right _ _
      refine ⟨by omega, ?_⟩
      nlinarith
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      simp only [promCount] at hpos
      have := htd.1; have := htd.2.1; omega
    | full =>
      simp only [promCount, activeSinks, List.length_append, halfDepth]
      by_cases hA : A.promCount = 0
      · by_cases hB : B.promCount = 0
        · simp only [hA, hB, ↓reduceIte, List.length_singleton]; omega
        · obtain ⟨hsB, hmB⟩ := ihB htd.2 (by omega)
          simp only [hA, hB, ↓reduceIte, List.length_singleton]
          set H := max A.halfDepth B.halfDepth
          have hHB : B.halfDepth ≤ H := le_max_right _ _
          refine ⟨by omega, ?_⟩
          nlinarith
      · by_cases hB : B.promCount = 0
        · obtain ⟨hsA, hmA⟩ := ihA htd.1 (by omega)
          simp only [hA, hB, ↓reduceIte, List.length_singleton]
          set H := max A.halfDepth B.halfDepth
          have hHA : A.halfDepth ≤ H := le_max_left _ _
          refine ⟨by omega, ?_⟩
          nlinarith
        · obtain ⟨hsA, hmA⟩ := ihA htd.1 (by omega)
          obtain ⟨hsB, hmB⟩ := ihB htd.2 (by omega)
          simp only [hA, hB, ↓reduceIte]
          set H := max A.halfDepth B.halfDepth
          have hHA : A.halfDepth ≤ H := le_max_left _ _
          have hHB : B.halfDepth ≤ H := le_max_right _ _
          refine ⟨by omega, ?_⟩
          nlinarith
    | halfL _ =>
      simp only [promCount, activeSinks, List.length_append, halfDepth]
      by_cases hA : A.promCount = 0
      · by_cases hB : B.promCount = 0
        · simp only [hA, hB, ↓reduceIte, List.length_singleton, zero_add]
          set H := max (A.halfDepth + 1) B.halfDepth
          have hH1 : 1 ≤ H := le_trans (by omega) (le_max_left _ _)
          refine ⟨by omega, ?_⟩
          nlinarith
        · obtain ⟨hsB, hmB⟩ := ihB htd.2 (by omega)
          simp only [hA, ↓reduceIte, List.length_singleton]
          set H := max (A.halfDepth + 1) B.halfDepth
          have hHB : B.halfDepth ≤ H := le_max_right _ _
          refine ⟨by omega, ?_⟩
          nlinarith
      · by_cases hB : B.promCount = 0
        · obtain ⟨hsA, hmA⟩ := ihA htd.1 (by omega)
          simp only [hA, ↓reduceIte]
          set H := max (A.halfDepth + 1) B.halfDepth
          have hHA : A.halfDepth + 1 ≤ H := le_max_left _ _
          refine ⟨by omega, ?_⟩
          nlinarith
        · obtain ⟨hsA, hmA⟩ := ihA htd.1 (by omega)
          obtain ⟨hsB, hmB⟩ := ihB htd.2 (by omega)
          simp only [hA, ↓reduceIte]
          set H := max (A.halfDepth + 1) B.halfDepth
          have hHA : A.halfDepth + 1 ≤ H := le_max_left _ _
          have hHB : B.halfDepth ≤ H := le_max_right _ _
          refine ⟨by omega, ?_⟩
          nlinarith
    | halfR _ =>
      simp only [promCount, activeSinks, List.length_append, halfDepth]
      by_cases hB : B.promCount = 0
      · by_cases hA : A.promCount = 0
        · simp only [hA, hB, ↓reduceIte, List.length_singleton, zero_add]
          set H := max A.halfDepth (B.halfDepth + 1)
          have hH1 : 1 ≤ H := le_trans (by omega) (le_max_right _ _)
          refine ⟨by omega, ?_⟩
          nlinarith
        · obtain ⟨hsA, hmA⟩ := ihA htd.1 (by omega)
          simp only [hB, ↓reduceIte, List.length_singleton]
          set H := max A.halfDepth (B.halfDepth + 1)
          have hHA : A.halfDepth ≤ H := le_max_left _ _
          refine ⟨by omega, ?_⟩
          nlinarith
      · by_cases hA : A.promCount = 0
        · obtain ⟨hsB, hmB⟩ := ihB htd.2 (by omega)
          simp only [hB, ↓reduceIte]
          set H := max A.halfDepth (B.halfDepth + 1)
          have hHB : B.halfDepth + 1 ≤ H := le_max_right _ _
          refine ⟨by omega, ?_⟩
          nlinarith
        · obtain ⟨hsA, hmA⟩ := ihA htd.1 (by omega)
          obtain ⟨hsB, hmB⟩ := ihB htd.2 (by omega)
          simp only [hB, ↓reduceIte]
          set H := max A.halfDepth (B.halfDepth + 1)
          have hHA : A.halfDepth ≤ H := le_max_left _ _
          have hHB : B.halfDepth + 1 ≤ H := le_max_right _ _
          refine ⟨by omega, ?_⟩
          nlinarith

/-- Computable promoted-core threshold `M_sink q := 2 * q * (Nat.log 2 q + 1)` guaranteeing an
active child-port of size `≤ B / q`. -/
def M_sink (q : ℕ) : ℕ := 2 * q * (Nat.log 2 q + 1)

lemma M_sink_pos {q : ℕ} (hq : 1 ≤ q) : 2 ≤ M_sink q := by
  unfold M_sink
  have : 1 ≤ Nat.log 2 q + 1 := by omega
  nlinarith

/-- **Active-Port Sink Lemma (`exists_small_active_port`):**
Whenever `M_sink q ≤ F.promCount` (`1 ≤ q`), there exists an active child-port `C` with
`q * C.andSize ≤ B`, `NonConst C.eval`, and `∀ p, rootEval p = 0 → C.eval p = 1`. -/
theorem exists_small_active_port {rootEval : K → F2} {q B : ℕ} (hq : 1 ≤ q)
    {F : RichFormula K} (hprom : M_sink q ≤ F.promCount)
    (hsz : F.andSize ≤ B) (htd : F.TopDown) (hvb : F.ValidBounds B)
    (hnd : F.AllNonDeg) (hg1 : F.PromInvariant rootEval) :
    ∃ C : RichFormula K,
      q * C.andSize ≤ B ∧
      NonConst C.eval ∧
      ∀ p : K, rootEval p = 0 → C.eval p = 1 := by
  set d := Nat.log 2 q + 1
  have hd_pos : 1 ≤ d := by omega
  have hq_lt_pow : q < 2 ^ d := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
  by_cases hdeep : d ≤ F.halfDepth
  · obtain ⟨C, hC_sz, hC_nc, hC_one⟩ :=
      exists_active_port_of_halfDepth hvb hnd hg1 (le_trans hd_pos hdeep)
    refine ⟨C, ?_, hC_nc, hC_one⟩
    have hpow_le : q ≤ 2 ^ F.halfDepth :=
      le_trans (le_of_lt hq_lt_pow) (Nat.pow_le_pow_right (by norm_num) hdeep)
    exact le_trans (Nat.mul_le_mul_right C.andSize hpow_le) hC_sz
  · have hhd_lt : F.halfDepth + 1 ≤ d := by omega
    have hpos : 1 ≤ F.promCount := by have := M_sink_pos hq; omega
    obtain ⟨hs_pos, hpm⟩ := promCount_le_activeSinks_mul_halfDepth htd hpos
    have hq_le_s : q ≤ F.activeSinks.length := by
      have h1 : 2 * q * d ≤ 2 * F.activeSinks.length * d := by
        have h2 : 2 * F.activeSinks.length * (F.halfDepth + 1) ≤ 2 * F.activeSinks.length * d :=
          Nat.mul_le_mul_left _ hhd_lt
        change 2 * q * d ≤ F.promCount at hprom
        omega
      nlinarith
    have hne : F.activeSinks ≠ [] := by
      intro hnil; rw [hnil] at hs_pos; simp at hs_pos
    obtain ⟨C, hC_mem, hC_avg⟩ := list_exists_min_le_avg' RichFormula.andSize F.activeSinks hne
    have hsum := F.activeSinks_size_sum_le
    have hmul : q * C.andSize ≤ F.activeSinks.length * C.andSize :=
      Nat.mul_le_mul_right C.andSize hq_le_s
    exact ⟨C, by omega, F.activeSinks_allNonDeg hnd C hC_mem, F.activeSinks_allOneOnZero hg1 C hC_mem⟩

end RichFormula

namespace RichCtx

variable {K : Type u} [AddCommGroup K] [Module F2 K]

def plug : RichCtx K → RichFormula K → RichFormula K
  | .hole, H => H
  | .xorL C R, H => .xor (C.plug H) R
  | .xorR L C, H => .xor L (C.plug H)
  | .mulL tag C R, H => .mul tag (C.plug H) R
  | .mulR tag L C, H => .mul tag L (C.plug H)

def ctxSize : RichCtx K → ℕ
  | .hole => 0
  | .xorL C R => C.ctxSize + R.andSize
  | .xorR L C => L.andSize + C.ctxSize
  | .mulL _ C R => C.ctxSize + R.andSize + 1
  | .mulR _ L C => L.andSize + C.ctxSize + 1

def ctxFrozenSize : RichCtx K → ℕ
  | .hole => 0
  | .xorL C R => C.ctxFrozenSize + R.frozenSize
  | .xorR L C => L.frozenSize + C.ctxFrozenSize
  | .mulL _ C R => C.ctxFrozenSize + R.frozenSize
  | .mulR _ L C => L.frozenSize + C.ctxFrozenSize

def ctxUnmarked : RichCtx K → ℕ
  | .hole => 0
  | .xorL C R => C.ctxUnmarked + R.unmarkedCount
  | .xorR L C => L.unmarkedCount + C.ctxUnmarked
  | .mulL .none C R => C.ctxUnmarked + R.unmarkedCount + 1
  | .mulL _ C R => C.ctxUnmarked + R.unmarkedCount
  | .mulR .none L C => L.unmarkedCount + C.ctxUnmarked + 1
  | .mulR _ L C => L.unmarkedCount + C.ctxUnmarked

def ctxProm : RichCtx K → ℕ
  | .hole => 0
  | .xorL C R => C.ctxProm + R.promCount
  | .xorR L C => L.promCount + C.ctxProm
  | .mulL .none C R => C.ctxProm + R.promCount
  | .mulL _ C R => C.ctxProm + R.promCount + 1
  | .mulR .none L C => L.promCount + C.ctxProm
  | .mulR _ L C => L.promCount + C.ctxProm + 1

/-- Every ancestor AND-gate along context `C` is promoted (`tag ≠ .none`). -/
def PromOnly : RichCtx K → Prop
  | .hole => True
  | .xorL C _ => C.PromOnly
  | .xorR _ C => C.PromOnly
  | .mulL tag C _ => tag ≠ .none ∧ C.PromOnly
  | .mulR tag _ C => tag ≠ .none ∧ C.PromOnly

/-- Local birth-size upper bound at the hole of a `PromOnly` context. -/
def holeBound (B : ℕ) : RichCtx K → ℕ
  | .hole => B
  | .xorL C _ => C.holeBound B
  | .xorR _ C => C.holeBound B
  | .mulL (.halfL b) C _ => C.holeBound b
  | .mulL _ C _ => C.holeBound B
  | .mulR (.halfR b) _ C => C.holeBound b
  | .mulR _ _ C => C.holeBound B

def restrictSub (a : K) (W : Submodule F2 K) : RichCtx K → RichCtx W
  | .hole => .hole
  | .xorL C R => .xorL (C.restrictSub a W) (R.restrictSub a W)
  | .xorR L C => .xorR (L.restrictSub a W) (C.restrictSub a W)
  | .mulL tag C R => .mulL tag (C.restrictSub a W) (R.restrictSub a W)
  | .mulR tag L C => .mulR tag (L.restrictSub a W) (C.restrictSub a W)

lemma plug_andSize (C : RichCtx K) (H : RichFormula K) :
    (C.plug H).andSize = C.ctxSize + H.andSize := by
  induction C with
  | hole => simp [plug, ctxSize]
  | xorL _ _ ih => simp [plug, ctxSize, ih]; omega
  | xorR _ _ ih => simp [plug, ctxSize, ih]; omega
  | mulL _ _ _ ih => simp [plug, ctxSize, ih]; omega
  | mulR _ _ _ ih => simp [plug, ctxSize, ih]; omega

lemma plug_frozenSize (C : RichCtx K) (H : RichFormula K) :
    (C.plug H).frozenSize = C.ctxFrozenSize + H.frozenSize := by
  induction C with
  | hole => simp [plug, ctxFrozenSize]
  | xorL _ _ ih => simp [plug, ctxFrozenSize, RichFormula.frozenSize, ih]; omega
  | xorR _ _ ih => simp [plug, ctxFrozenSize, RichFormula.frozenSize, ih]; omega
  | mulL _ _ _ ih => simp [plug, ctxFrozenSize, RichFormula.frozenSize, ih]; omega
  | mulR _ _ _ ih => simp [plug, ctxFrozenSize, RichFormula.frozenSize, ih]; omega

lemma ctxFrozenSize_le_ctxSize (C : RichCtx K) : C.ctxFrozenSize ≤ C.ctxSize := by
  induction C with
  | hole => simp [ctxFrozenSize, ctxSize]
  | xorL _ R ih => have := R.frozenSize_le_andSize; simp only [ctxFrozenSize, ctxSize]; omega
  | xorR L _ ih => have := L.frozenSize_le_andSize; simp only [ctxFrozenSize, ctxSize]; omega
  | mulL _ _ R ih => have := R.frozenSize_le_andSize; simp only [ctxFrozenSize, ctxSize]; omega
  | mulR _ L _ ih => have := L.frozenSize_le_andSize; simp only [ctxFrozenSize, ctxSize]; omega

lemma plug_unmarkedCount (C : RichCtx K) (H : RichFormula K) :
    (C.plug H).unmarkedCount = C.ctxUnmarked + H.unmarkedCount := by
  induction C with
  | hole => simp [plug, ctxUnmarked]
  | xorL _ _ ih => simp [plug, ctxUnmarked, RichFormula.unmarkedCount, ih]; omega
  | xorR _ _ ih => simp [plug, ctxUnmarked, RichFormula.unmarkedCount, ih]; omega
  | mulL tag _ _ ih => cases tag <;> simp [plug, ctxUnmarked, RichFormula.unmarkedCount, ih] <;> omega
  | mulR tag _ _ ih => cases tag <;> simp [plug, ctxUnmarked, RichFormula.unmarkedCount, ih] <;> omega

lemma plug_promCount (C : RichCtx K) (H : RichFormula K) :
    (C.plug H).promCount = C.ctxProm + H.promCount := by
  induction C with
  | hole => simp [plug, ctxProm]
  | xorL _ _ ih => simp [plug, ctxProm, RichFormula.promCount, ih]; omega
  | xorR _ _ ih => simp [plug, ctxProm, RichFormula.promCount, ih]; omega
  | mulL tag _ _ ih => cases tag <;> simp [plug, ctxProm, RichFormula.promCount, ih] <;> omega
  | mulR tag _ _ ih => cases tag <;> simp [plug, ctxProm, RichFormula.promCount, ih] <;> omega

lemma restrictSub_promOnly (a : K) (W : Submodule F2 K) {C : RichCtx K} (h : C.PromOnly) :
    (C.restrictSub a W).PromOnly := by
  induction C with
  | hole => trivial
  | xorL _ _ ih => exact ih h
  | xorR _ _ ih => exact ih h
  | mulL _ _ _ ih => exact ⟨h.1, ih h.2⟩
  | mulR _ _ _ ih => exact ⟨h.1, ih h.2⟩

lemma restrictSub_holeBound (a : K) (W : Submodule F2 K) (B : ℕ) (C : RichCtx K) :
    (C.restrictSub a W).holeBound B = C.holeBound B := by
  induction C generalizing B with
  | hole => rfl
  | xorL _ _ ih => exact ih B
  | xorR _ _ ih => exact ih B
  | mulL tag _ _ ih => cases tag <;> exact ih _
  | mulR tag _ _ ih => cases tag <;> exact ih _

lemma restrictSub_plug (a : K) (W : Submodule F2 K) (C : RichCtx K) (H : RichFormula K) :
    (C.restrictSub a W).plug (H.restrictSub a W) = (C.plug H).restrictSub a W := by
  induction C with
  | hole => rfl
  | xorL _ _ ih => simp [restrictSub, plug, RichFormula.restrictSub, ih]
  | xorR _ _ ih => simp [restrictSub, plug, RichFormula.restrictSub, ih]
  | mulL _ _ _ ih => simp [restrictSub, plug, RichFormula.restrictSub, ih]
  | mulR _ _ _ ih => simp [restrictSub, plug, RichFormula.restrictSub, ih]

lemma plug_eval_congr (C : RichCtx K) {H₁ H₂ : RichFormula K} {x : K}
    (heq : H₁.eval x = H₂.eval x) :
    (C.plug H₁).eval x = (C.plug H₂).eval x := by
  induction C with
  | hole => exact heq
  | xorL _ _ ih => simp [plug, ih]
  | xorR _ _ ih => simp [plug, ih]
  | mulL _ _ _ ih => simp [plug, ih]
  | mulR _ _ _ ih => simp [plug, ih]

lemma plug_allNonDeg_hole (C : RichCtx K) {H : RichFormula K}
    (h : (C.plug H).AllNonDeg) : H.AllNonDeg := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | mulL _ _ _ ih => exact ih h.2.2.1
  | mulR _ _ _ ih => exact ih h.2.2.2

lemma plug_allNonDeg_retag (C : RichCtx K) {t₁ t₂ : PromTag} {A B : RichFormula K}
    (h : (C.plug (.mul t₁ A B)).AllNonDeg) :
    (C.plug (.mul t₂ A B)).AllNonDeg := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ⟨ih h.1, h.2⟩
  | xorR _ _ ih => exact ⟨h.1, ih h.2⟩
  | mulL _ C _ ih =>
    have heq : (C.plug (.mul t₂ A B)).eval = (C.plug (.mul t₁ A B)).eval :=
      funext fun x => C.plug_eval_congr rfl
    exact ⟨heq ▸ h.1, h.2.1, ih h.2.2.1, h.2.2.2⟩
  | mulR _ _ C ih =>
    have heq : (C.plug (.mul t₂ A B)).eval = (C.plug (.mul t₁ A B)).eval :=
      funext fun x => C.plug_eval_congr rfl
    exact ⟨h.1, heq ▸ h.2.1, h.2.2.1, ih h.2.2.2⟩

lemma plug_topDown_hole {C : RichCtx K} (hpo : C.PromOnly) {H : RichFormula K}
    (h : (C.plug H).TopDown) : H.TopDown := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih hpo h.1
  | xorR _ _ ih => exact ih hpo h.2
  | mulL tag _ _ ih =>
    cases tag with
    | none => exact absurd rfl hpo.1
    | full => exact ih hpo.2 h.1
    | halfL _ => exact ih hpo.2 h.1
    | halfR _ => exact ih hpo.2 h.1
  | mulR tag _ _ ih =>
    cases tag with
    | none => exact absurd rfl hpo.1
    | full => exact ih hpo.2 h.2
    | halfL _ => exact ih hpo.2 h.2
    | halfR _ => exact ih hpo.2 h.2

lemma plug_topDown_replace {C : RichCtx K} (hpo : C.PromOnly) {H₁ H₂ : RichFormula K}
    (h₁ : (C.plug H₁).TopDown) (h₂ : H₂.TopDown) : (C.plug H₂).TopDown := by
  induction C with
  | hole => exact h₂
  | xorL _ _ ih => exact ⟨ih hpo h₁.1, h₁.2⟩
  | xorR _ _ ih => exact ⟨h₁.1, ih hpo h₁.2⟩
  | mulL tag _ _ ih =>
    cases tag with
    | none => exact absurd rfl hpo.1
    | full => exact ⟨ih hpo.2 h₁.1, h₁.2⟩
    | halfL _ => exact ⟨ih hpo.2 h₁.1, h₁.2⟩
    | halfR _ => exact ⟨ih hpo.2 h₁.1, h₁.2⟩
  | mulR tag _ _ ih =>
    cases tag with
    | none => exact absurd rfl hpo.1
    | full => exact ⟨h₁.1, ih hpo.2 h₁.2⟩
    | halfL _ => exact ⟨h₁.1, ih hpo.2 h₁.2⟩
    | halfR _ => exact ⟨h₁.1, ih hpo.2 h₁.2⟩

lemma plug_andSize_le_holeBound {C : RichCtx K} (hpo : C.PromOnly) {B : ℕ} {H : RichFormula K}
    (hvb : (C.plug H).ValidBounds B) (hsz : (C.plug H).andSize ≤ B) :
    H.andSize ≤ C.holeBound B := by
  induction C generalizing B with
  | hole => exact hsz
  | xorL C R ih =>
    exact ih hpo hvb.1 (by simp only [plug, RichFormula.andSize_xor] at hsz; omega)
  | xorR L C ih =>
    exact ih hpo hvb.2 (by simp only [plug, RichFormula.andSize_xor] at hsz; omega)
  | mulL tag C R ih =>
    cases tag with
    | none => exact absurd rfl hpo.1
    | full => exact ih hpo.2 hvb.1 (by simp only [plug, RichFormula.andSize_mul] at hsz; omega)
    | halfL b => exact ih hpo.2 hvb.2.2.1 hvb.1
    | halfR b => exact ih hpo.2 hvb.2.2.1 (by simp only [plug, RichFormula.andSize_mul] at hsz; omega)
  | mulR tag L C ih =>
    cases tag with
    | none => exact absurd rfl hpo.1
    | full => exact ih hpo.2 hvb.2 (by simp only [plug, RichFormula.andSize_mul] at hsz; omega)
    | halfL b => exact ih hpo.2 hvb.2.2.2 (by simp only [plug, RichFormula.andSize_mul] at hsz; omega)
    | halfR b => exact ih hpo.2 hvb.2.2.2 hvb.1

lemma plug_validBounds_replace {C : RichCtx K} (hpo : C.PromOnly) {B : ℕ} {H₁ H₂ : RichFormula K}
    (hvb₁ : (C.plug H₁).ValidBounds B) (hle : H₂.andSize ≤ H₁.andSize)
    (hvb₂ : H₂.ValidBounds (C.holeBound B)) :
    (C.plug H₂).ValidBounds B := by
  induction C generalizing B with
  | hole => exact hvb₂
  | xorL C R ih => exact ⟨ih hpo hvb₁.1 hvb₂, hvb₁.2⟩
  | xorR L C ih => exact ⟨hvb₁.1, ih hpo hvb₁.2 hvb₂⟩
  | mulL tag C R ih =>
    cases tag with
    | none => exact absurd rfl hpo.1
    | full => exact ⟨ih hpo.2 hvb₁.1 hvb₂, hvb₁.2⟩
    | halfL b =>
      have hsz : (C.plug H₂).andSize ≤ b := by
        have h1 : (C.plug H₁).andSize ≤ b := hvb₁.1
        rw [C.plug_andSize] at h1 ⊢; omega
      exact ⟨hsz, hvb₁.2.1, ih hpo.2 hvb₁.2.2.1 hvb₂, hvb₁.2.2.2⟩
    | halfR b =>
      exact ⟨hvb₁.1, hvb₁.2.1, ih hpo.2 hvb₁.2.2.1 hvb₂, hvb₁.2.2.2⟩
  | mulR tag L C ih =>
    cases tag with
    | none => exact absurd rfl hpo.1
    | full => exact ⟨hvb₁.1, ih hpo.2 hvb₁.2 hvb₂⟩
    | halfL b =>
      exact ⟨hvb₁.1, hvb₁.2.1, hvb₁.2.2.1, ih hpo.2 hvb₁.2.2.2 hvb₂⟩
    | halfR b =>
      have hsz : (C.plug H₂).andSize ≤ b := by
        have h1 : (C.plug H₁).andSize ≤ b := hvb₁.1
        rw [C.plug_andSize] at h1 ⊢; omega
      exact ⟨hsz, hvb₁.2.1, hvb₁.2.2.1, ih hpo.2 hvb₁.2.2.2 hvb₂⟩

lemma plug_promInvariant_hole {rootEval : K → F2} (C : RichCtx K) {H : RichFormula K}
    (h : (C.plug H).PromInvariant rootEval) : H.PromInvariant rootEval := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | mulL tag _ _ ih => cases tag <;> [exact ih h.1; exact ih h.2.1; exact ih h.2.1; exact ih h.2.1]
  | mulR tag _ _ ih => cases tag <;> [exact ih h.2; exact ih h.2.2; exact ih h.2.2; exact ih h.2.2]

lemma plug_promInvariant_replace {rootEval : K → F2} (C : RichCtx K) {H₁ H₂ : RichFormula K}
    (h₁ : (C.plug H₁).PromInvariant rootEval) (h₂ : H₂.PromInvariant rootEval)
    (heq : ∀ x : K, rootEval x = 0 → H₁.eval x = H₂.eval x) :
    (C.plug H₂).PromInvariant rootEval := by
  induction C with
  | hole => exact h₂
  | xorL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | xorR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩
  | mulL tag C R ih =>
    cases tag with
    | none => exact ⟨ih h₁.1, h₁.2⟩
    | full =>
      refine ⟨fun p hp => ?_, ih h₁.2.1, h₁.2.2⟩
      rw [← C.plug_eval_congr (heq p hp)]; exact h₁.1 p hp
    | halfL _ =>
      refine ⟨fun p hp => ?_, ih h₁.2.1, h₁.2.2⟩
      rw [← C.plug_eval_congr (heq p hp)]; exact h₁.1 p hp
    | halfR _ =>
      exact ⟨h₁.1, ih h₁.2.1, h₁.2.2⟩
  | mulR tag L C ih =>
    cases tag with
    | none => exact ⟨h₁.1, ih h₁.2⟩
    | full =>
      refine ⟨fun p hp => ?_, h₁.2.1, ih h₁.2.2⟩
      rw [← C.plug_eval_congr (heq p hp)]; exact h₁.1 p hp
    | halfL _ =>
      exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩
    | halfR _ =>
      refine ⟨fun p hp => ?_, h₁.2.1, ih h₁.2.2⟩
      rw [← C.plug_eval_congr (heq p hp)]; exact h₁.1 p hp

lemma plug_frozenDegLt_replace {r_cur : ℕ} (C : RichCtx K) {H₁ H₂ : RichFormula K}
    (h₁ : (C.plug H₁).FrozenDegLt r_cur) (h₂ : H₂.FrozenDegLt r_cur) :
    (C.plug H₂).FrozenDegLt r_cur := by
  induction C with
  | hole => exact h₂
  | xorL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | xorR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩
  | mulL _ _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | mulR _ _ _ ih => exact ⟨h₁.1, ih h₁.2⟩

/-- Single-subtree saving propagation along a `RichCtx`. -/
lemma activePruneSize_propagate (C : RichCtx K) (H : RichFormula K) (p : K) (S : ℕ)
    (hsave : activePruneSize H.toFormula p + S ≤ H.andSize) :
    activePruneSize (C.plug H).toFormula p + S ≤ (C.plug H).andSize := by
  induction C with
  | hole => exact hsave
  | xorL C R ih =>
    have hR : activePruneSize R.toFormula p ≤ R.andSize := activePruneSize_le_andSize R.toFormula p
    simp only [plug, RichFormula.toFormula, activePruneSize, RichFormula.andSize_xor] at ih ⊢
    omega
  | xorR L C ih =>
    have hL : activePruneSize L.toFormula p ≤ L.andSize := activePruneSize_le_andSize L.toFormula p
    simp only [plug, RichFormula.toFormula, activePruneSize, RichFormula.andSize_xor] at ih ⊢
    omega
  | mulL _ C R ih =>
    have hR : activePruneSize R.toFormula p ≤ R.andSize := activePruneSize_le_andSize R.toFormula p
    have hSP : S ≤ (C.plug H).andSize := by rw [C.plug_andSize]; omega
    simp only [plug, RichFormula.toFormula, activePruneSize, RichFormula.andSize_mul]
    split_ifs <;> omega
  | mulR _ L C ih =>
    have hL : activePruneSize L.toFormula p ≤ L.andSize := activePruneSize_le_andSize L.toFormula p
    have hSP : S ≤ (C.plug H).andSize := by rw [C.plug_andSize]; omega
    simp only [plug, RichFormula.toFormula, activePruneSize, RichFormula.andSize_mul]
    split_ifs <;> omega

/-- Single-subtree pruning saving inside a `RichFormula`: if `A(p) = 0`, pruning saves `B.andSize`;
if `B(p) = 0`, pruning saves `A.andSize`. -/
lemma single_subtree_pruning_saving_rich (C : RichCtx K) (tag : PromTag) (A B : RichFormula K) (p : K) :
    (A.eval p = 0 → activePruneSize (C.plug (.mul tag A B)).toFormula p + B.andSize ≤
        (C.plug (.mul tag A B)).andSize) ∧
    (B.eval p = 0 → activePruneSize (C.plug (.mul tag A B)).toFormula p + A.andSize ≤
        (C.plug (.mul tag A B)).andSize) := by
  have hA_le : activePruneSize A.toFormula p ≤ A.andSize := activePruneSize_le_andSize A.toFormula p
  have hB_le : activePruneSize B.toFormula p ≤ B.andSize := activePruneSize_le_andSize B.toFormula p
  constructor
  · intro hA0
    have hA_ne1 : A.toFormula.eval p ≠ 1 := by change A.eval p ≠ 1; rw [hA0]; decide
    refine C.activePruneSize_propagate (.mul tag A B) p B.andSize ?_
    simp only [RichFormula.toFormula, activePruneSize, hA_ne1, ↓reduceIte, RichFormula.andSize_mul]
    split_ifs <;> omega
  · intro hB0
    have hB_ne1 : B.toFormula.eval p ≠ 1 := by change B.eval p ≠ 1; rw [hB0]; decide
    refine C.activePruneSize_propagate (.mul tag A B) p A.andSize ?_
    simp only [RichFormula.toFormula, activePruneSize, hB_ne1, ↓reduceIte, RichFormula.andSize_mul]
    split_ifs <;> omega

lemma allUnmarkedLt_of_andSize_lt {M : ℕ} {F : RichFormula K} (hsz : F.andSize < M) :
    F.AllUnmarkedLt M := by
  induction F with
  | aff _ _ => trivial
  | frozen _ => trivial
  | xor _ _ ih₁ ih₂ =>
    simp only [RichFormula.andSize_xor] at hsz
    exact ⟨ih₁ (by omega), ih₂ (by omega)⟩
  | mul tag A B ihA ihB =>
    simp only [RichFormula.andSize_mul] at hsz
    cases tag with
    | none => exact ⟨hsz, ihA (by omega), ihB (by omega)⟩
    | full => exact ⟨ihA (by omega), ihB (by omega)⟩
    | halfL _ => exact ⟨ihA (by omega), ihB (by omega)⟩
    | halfR _ => exact ⟨ihA (by omega), ihB (by omega)⟩

/-- **Top-Down Extraction Lemma:** Either every unmarked AND-gate in `F` has size `< M`, or there
exists a **highest** (`PromOnly` context) unmarked AND-gate of size `≥ M`. -/
lemma exists_highest_big_unmarked_or_all_small (M : ℕ) (F : RichFormula K) :
    F.AllUnmarkedLt M ∨
    ∃ (C : RichCtx K) (A B : RichFormula K),
      C.PromOnly ∧ F = C.plug (.mul .none A B) ∧ M ≤ (RichFormula.mul .none A B).andSize := by
  induction F with
  | aff _ _ => exact Or.inl trivial
  | frozen _ => exact Or.inl trivial
  | xor F₁ F₂ ih₁ ih₂ =>
    rcases ih₁ with h1 | ⟨C, A, B, hpo, rfl, hsz⟩
    · rcases ih₂ with h2 | ⟨C, A, B, hpo, rfl, hsz⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨.xorR F₁ C, A, B, hpo, rfl, hsz⟩
    · exact Or.inr ⟨.xorL C F₂, A, B, hpo, rfl, hsz⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      by_cases hbig : M ≤ (RichFormula.mul .none A B).andSize
      · exact Or.inr ⟨.hole, A, B, trivial, rfl, hbig⟩
      · exact Or.inl (allUnmarkedLt_of_andSize_lt (by omega))
    | full =>
      rcases ihA with hA | ⟨C, A', B', hpo, rfl, hsz⟩
      · rcases ihB with hB | ⟨C, A', B', hpo, rfl, hsz⟩
        · exact Or.inl ⟨hA, hB⟩
        · exact Or.inr ⟨.mulR .full A C, A', B', ⟨by decide, hpo⟩, rfl, hsz⟩
      · exact Or.inr ⟨.mulL .full C B, A', B', ⟨by decide, hpo⟩, rfl, hsz⟩
    | halfL b =>
      rcases ihA with hA | ⟨C, A', B', hpo, rfl, hsz⟩
      · rcases ihB with hB | ⟨C, A', B', hpo, rfl, hsz⟩
        · exact Or.inl ⟨hA, hB⟩
        · exact Or.inr ⟨.mulR (.halfL b) A C, A', B', ⟨(fun h => by cases h), hpo⟩, rfl, hsz⟩
      · exact Or.inr ⟨.mulL (.halfL b) C B, A', B', ⟨(fun h => by cases h), hpo⟩, rfl, hsz⟩
    | halfR b =>
      rcases ihA with hA | ⟨C, A', B', hpo, rfl, hsz⟩
      · rcases ihB with hB | ⟨C, A', B', hpo, rfl, hsz⟩
        · exact Or.inl ⟨hA, hB⟩
        · exact Or.inr ⟨.mulR (.halfR b) A C, A', B', ⟨(fun h => by cases h), hpo⟩, rfl, hsz⟩
      · exact Or.inr ⟨.mulL (.halfR b) C B, A', B', ⟨(fun h => by cases h), hpo⟩, rfl, hsz⟩

end RichCtx

end RichFormulaAndActivePortSink

/-! ## Section 3: Theorem 1 — Split-Bypass Outcome-1/2 Lemma (`split_bypass_outcome_lemma`) -/

section Theorem1_SplitBypass

universe u

/-- Branch-A / Branch-B working tree at Checkpoint 1 of Theorem 1:
- `done G`: small (`< M₀`), killed (`0`), or already IH-reduced leaf;
- `pending s₀ A B`: inclusion-maximal `θ`-balanced gate `A · B` of initial size `s₀ ≥ M₀`;
- `deferred s₀ R`: dynamically split remnant `R` (`s(R) < (1 - θ) s₀`) in passive bucket `ℬ_split`;
- `xor`, `prom`: top skeleton of XORs and Phase-1 promoted gates (`promCount < M_sink q₁`). -/
inductive PendingTree (U : Type u) [AddCommGroup U] [Module F2 U] : Type u
  | done (G : SharedMultFormula U) : PendingTree U
  | pending (s₀ : ℕ) (A B : SharedMultFormula U) : PendingTree U
  | deferred (s₀ : ℕ) (R : SharedMultFormula U) : PendingTree U
  | xor (T₁ T₂ : PendingTree U) : PendingTree U
  | prom (T₁ T₂ : PendingTree U) : PendingTree U

/-- Single-hole context inside a `PendingTree U`. -/
inductive PendingCtx (U : Type u) [AddCommGroup U] [Module F2 U] : Type u
  | hole : PendingCtx U
  | xorL (C : PendingCtx U) (R : PendingTree U) : PendingCtx U
  | xorR (L : PendingTree U) (C : PendingCtx U) : PendingCtx U
  | promL (C : PendingCtx U) (R : PendingTree U) : PendingCtx U
  | promR (L : PendingTree U) (C : PendingCtx U) : PendingCtx U

namespace PendingTree

variable {U : Type u} [AddCommGroup U] [Module F2 U]

def toFormula : PendingTree U → SharedMultFormula U
  | .done G => G
  | .pending _ A B => .mul A B
  | .deferred _ R => R
  | .xor T₁ T₂ => .xor T₁.toFormula T₂.toFormula
  | .prom T₁ T₂ => .mul T₁.toFormula T₂.toFormula

def eval (T : PendingTree U) (x : U) : F2 := T.toFormula.eval x
def andSize (T : PendingTree U) : ℕ := T.toFormula.andSize

def astSize : PendingTree U → ℕ
  | .done _ => 1
  | .pending _ _ _ => 1
  | .deferred _ _ => 1
  | .xor T₁ T₂ => T₁.astSize + T₂.astSize + 1
  | .prom T₁ T₂ => T₁.astSize + T₂.astSize + 1

def promCount : PendingTree U → ℕ
  | .done _ => 0
  | .pending _ _ _ => 0
  | .deferred _ _ => 0
  | .xor T₁ T₂ => T₁.promCount + T₂.promCount
  | .prom T₁ T₂ => T₁.promCount + T₂.promCount + 1

def pendingCount : PendingTree U → ℕ
  | .done _ => 0
  | .pending _ _ _ => 1
  | .deferred _ _ => 0
  | .xor T₁ T₂ => T₁.pendingCount + T₂.pendingCount
  | .prom T₁ T₂ => T₁.pendingCount + T₂.pendingCount

def pendingSum : PendingTree U → ℕ
  | .done _ => 0
  | .pending s₀ _ _ => s₀
  | .deferred _ _ => 0
  | .xor T₁ T₂ => T₁.pendingSum + T₂.pendingSum
  | .prom T₁ T₂ => T₁.pendingSum + T₂.pendingSum

def deferredSizeSum : PendingTree U → ℕ
  | .done _ => 0
  | .pending _ _ _ => 0
  | .deferred _ R => R.andSize
  | .xor T₁ T₂ => T₁.deferredSizeSum + T₂.deferredSizeSum
  | .prom T₁ T₂ => T₁.deferredSizeSum + T₂.deferredSizeSum

def deferredS0Sum : PendingTree U → ℕ
  | .done _ => 0
  | .pending _ _ _ => 0
  | .deferred s₀ _ => s₀
  | .xor T₁ T₂ => T₁.deferredS0Sum + T₂.deferredS0Sum
  | .prom T₁ T₂ => T₁.deferredS0Sum + T₂.deferredS0Sum

def restrictSub (a : U) (W : Submodule F2 U) : PendingTree U → PendingTree W
  | .done G => .done (G.restrictSub a W)
  | .pending s₀ A B => .pending s₀ (A.restrictSub a W) (B.restrictSub a W)
  | .deferred s₀ R => .deferred s₀ (R.restrictSub a W)
  | .xor T₁ T₂ => .xor (T₁.restrictSub a W) (T₂.restrictSub a W)
  | .prom T₁ T₂ => .prom (T₁.restrictSub a W) (T₂.restrictSub a W)

lemma restrictSub_toFormula (a : U) (W : Submodule F2 U) (T : PendingTree U) :
    (T.restrictSub a W).toFormula = T.toFormula.restrictSub a W := by
  induction T with
  | done _ => rfl
  | pending _ _ _ => rfl
  | deferred _ _ => rfl
  | xor _ _ ih₁ ih₂ =>
    simp [restrictSub, toFormula, SharedMultFormula.restrictSub, SharedMultFormula.restrictAffine,
      ih₁, ih₂]
  | prom _ _ ih₁ ih₂ =>
    simp [restrictSub, toFormula, SharedMultFormula.restrictSub, SharedMultFormula.restrictAffine,
      ih₁, ih₂]

lemma restrictSub_eval (a : U) (W : Submodule F2 U) (T : PendingTree U) (w : W) :
    (T.restrictSub a W).eval w = T.eval (a + w.val) := by
  simp only [eval, restrictSub_toFormula, SharedMultFormula.restrictSub_eval]

lemma restrictSub_andSize (a : U) (W : Submodule F2 U) (T : PendingTree U) :
    (T.restrictSub a W).andSize = T.andSize := by
  simp only [andSize, restrictSub_toFormula, SharedMultFormula.restrictSub_andSize]

lemma restrictSub_astSize (a : U) (W : Submodule F2 U) (T : PendingTree U) :
    (T.restrictSub a W).astSize = T.astSize := by
  induction T with
  | done _ => rfl | pending _ _ _ => rfl | deferred _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, astSize, ih₁, ih₂]
  | prom _ _ ih₁ ih₂ => simp [restrictSub, astSize, ih₁, ih₂]

lemma restrictSub_promCount (a : U) (W : Submodule F2 U) (T : PendingTree U) :
    (T.restrictSub a W).promCount = T.promCount := by
  induction T with
  | done _ => rfl | pending _ _ _ => rfl | deferred _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, promCount, ih₁, ih₂]
  | prom _ _ ih₁ ih₂ => simp [restrictSub, promCount, ih₁, ih₂]

lemma restrictSub_pendingCount (a : U) (W : Submodule F2 U) (T : PendingTree U) :
    (T.restrictSub a W).pendingCount = T.pendingCount := by
  induction T with
  | done _ => rfl | pending _ _ _ => rfl | deferred _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, pendingCount, ih₁, ih₂]
  | prom _ _ ih₁ ih₂ => simp [restrictSub, pendingCount, ih₁, ih₂]

lemma restrictSub_pendingSum (a : U) (W : Submodule F2 U) (T : PendingTree U) :
    (T.restrictSub a W).pendingSum = T.pendingSum := by
  induction T with
  | done _ => rfl | pending _ _ _ => rfl | deferred _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, pendingSum, ih₁, ih₂]
  | prom _ _ ih₁ ih₂ => simp [restrictSub, pendingSum, ih₁, ih₂]

lemma restrictSub_deferredSizeSum (a : U) (W : Submodule F2 U) (T : PendingTree U) :
    (T.restrictSub a W).deferredSizeSum = T.deferredSizeSum := by
  induction T with
  | done _ => rfl | pending _ _ _ => rfl
  | deferred _ R => exact R.restrictSub_andSize a W
  | xor _ _ ih₁ ih₂ => simp [restrictSub, deferredSizeSum, ih₁, ih₂]
  | prom _ _ ih₁ ih₂ => simp [restrictSub, deferredSizeSum, ih₁, ih₂]

lemma restrictSub_deferredS0Sum (a : U) (W : Submodule F2 U) (T : PendingTree U) :
    (T.restrictSub a W).deferredS0Sum = T.deferredS0Sum := by
  induction T with
  | done _ => rfl | pending _ _ _ => rfl | deferred _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, deferredS0Sum, ih₁, ih₂]
  | prom _ _ ih₁ ih₂ => simp [restrictSub, deferredS0Sum, ih₁, ih₂]

def DoneDegLe (D : ℕ) : PendingTree U → Prop
  | .done G => IsSumOfAffineProducts D G.eval
  | .pending _ _ _ => True
  | .deferred _ _ => True
  | .xor T₁ T₂ => DoneDegLe D T₁ ∧ DoneDegLe D T₂
  | .prom T₁ T₂ => DoneDegLe D T₁ ∧ DoneDegLe D T₂

def PendingGood (M₀ : ℕ) (θ Δ₁ : ℝ) : PendingTree U → Prop
  | .done _ => True
  | .pending s₀ A B =>
    M₀ ≤ s₀ ∧ A.andSize + B.andSize + 1 = s₀ ∧
    (A.andSize : ℝ) ≤ Δ₁ ∧ (B.andSize : ℝ) ≤ Δ₁ ∧
    (A.andSize : ℝ) < (1 - θ) * (s₀ : ℝ) ∧ (B.andSize : ℝ) < (1 - θ) * (s₀ : ℝ)
  | .deferred _ _ => True
  | .xor T₁ T₂ => PendingGood M₀ θ Δ₁ T₁ ∧ PendingGood M₀ θ Δ₁ T₂
  | .prom T₁ T₂ => PendingGood M₀ θ Δ₁ T₁ ∧ PendingGood M₀ θ Δ₁ T₂

def PendingNonDeg : PendingTree U → Prop
  | .done _ => True
  | .pending _ A B => NonConst A.eval ∧ NonConst B.eval
  | .deferred _ _ => True
  | .xor T₁ T₂ => PendingNonDeg T₁ ∧ PendingNonDeg T₂
  | .prom T₁ T₂ => PendingNonDeg T₁ ∧ PendingNonDeg T₂

def DeferredGood (θ : ℝ) : PendingTree U → Prop
  | .done _ => True
  | .pending _ _ _ => True
  | .deferred s₀ R => (R.andSize : ℝ) ≤ (1 - θ) * (s₀ : ℝ)
  | .xor T₁ T₂ => DeferredGood θ T₁ ∧ DeferredGood θ T₂
  | .prom T₁ T₂ => DeferredGood θ T₁ ∧ DeferredGood θ T₂

def AllPendingSmall (p Δ₁ : ℝ) : PendingTree U → Prop
  | .done _ => True
  | .pending s₀ _ _ => p * (s₀ : ℝ) ≤ Δ₁
  | .deferred _ _ => True
  | .xor T₁ T₂ => AllPendingSmall p Δ₁ T₁ ∧ AllPendingSmall p Δ₁ T₂
  | .prom T₁ T₂ => AllPendingSmall p Δ₁ T₁ ∧ AllPendingSmall p Δ₁ T₂

lemma restrictSub_doneDegLe (a : U) (W : Submodule F2 U) {D : ℕ} {T : PendingTree U}
    (h : T.DoneDegLe D) : (T.restrictSub a W).DoneDegLe D := by
  induction T with
  | done G =>
    change IsSumOfAffineProducts D (G.restrictSub a W).eval
    have hfn : (G.restrictSub a W).eval = fun w : W => G.eval (a + W.subtype w) :=
      funext (G.restrictSub_eval a W)
    rw [hfn]; exact isSumOfAffineProducts_comp_aff h a W.subtype
  | pending _ _ _ => trivial
  | deferred _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | prom _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

lemma restrictSub_pendingGood (a : U) (W : Submodule F2 U) {M₀ : ℕ} {θ Δ₁ : ℝ}
    {T : PendingTree U} (h : T.PendingGood M₀ θ Δ₁) : (T.restrictSub a W).PendingGood M₀ θ Δ₁ := by
  induction T with
  | done _ => trivial
  | pending _ A B =>
    simpa [restrictSub, PendingGood, A.restrictSub_andSize, B.restrictSub_andSize] using h
  | deferred _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | prom _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

lemma restrictSub_deferredGood (a : U) (W : Submodule F2 U) {θ : ℝ} {T : PendingTree U}
    (h : T.DeferredGood θ) : (T.restrictSub a W).DeferredGood θ := by
  induction T with
  | done _ => trivial | pending _ _ _ => trivial
  | deferred _ R => simpa [restrictSub, DeferredGood, R.restrictSub_andSize] using h
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | prom _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

lemma restrictSub_allPendingSmall (a : U) (W : Submodule F2 U) {p Δ₁ : ℝ} {T : PendingTree U}
    (h : T.AllPendingSmall p Δ₁) : (T.restrictSub a W).AllPendingSmall p Δ₁ := by
  induction T with
  | done _ => trivial | pending _ _ _ => exact h | deferred _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | prom _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

lemma deferredSizeSum_le_mul {θ : ℝ} {T : PendingTree U} (h : T.DeferredGood θ) :
    (T.deferredSizeSum : ℝ) ≤ (1 - θ) * (T.deferredS0Sum : ℝ) := by
  induction T with
  | done _ => simp [deferredSizeSum, deferredS0Sum]
  | pending _ _ _ => simp [deferredSizeSum, deferredS0Sum]
  | deferred _ _ => exact h
  | xor _ _ ih₁ ih₂ =>
    simp only [deferredSizeSum, deferredS0Sum]; push_cast; linarith [ih₁ h.1, ih₂ h.2]
  | prom _ _ ih₁ ih₂ =>
    simp only [deferredSizeSum, deferredS0Sum]; push_cast; linarith [ih₁ h.1, ih₂ h.2]

/-- **Unified IH Reduction for Both Branch A and Exit B-1 (`PendingTree.reduce_all`):**
Applies `hIH` sequentially to every `.pending` and `.deferred` leaf of `T`, yielding
`deg(T) ≤ (T.promCount + 1) * D` at total codimension `≤ α_k * (T.pendingSum + T.deferredSizeSum)`. -/
lemma reduce_all {r_k D M₀ : ℕ} {α_k θ Δ₁ : ℝ}
    (hr_k : 1 ≤ r_k) (hD_rk : r_k ≤ D) (_hα_nn : 0 ≤ α_k)
    (hIH : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (G : SharedMultFormula V), (affDegCodim G.eval r_k : ℝ) ≤ α_k * (G.andSize : ℝ)) :
    ∀ (sz : ℕ) {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (T : PendingTree V),
      T.astSize ≤ sz → T.DoneDegLe D → T.PendingGood M₀ θ Δ₁ →
      ∃ c : ℕ,
        HasDegLtRestriction T.eval ((T.promCount + 1) * D + 1) c ∧
        (c : ℝ) ≤ α_k * ((T.pendingSum + T.deferredSizeSum : ℕ) : ℝ) := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | h sz ih =>
    intro V _ _ _ T hsz hdone hpg
    cases T with
    | done G =>
      refine ⟨0, ⟨0, ⊤, by simp, ?_⟩, by simp [pendingSum, deferredSizeSum]⟩
      have hfn : (fun w : (⊤ : Submodule F2 V) => (PendingTree.done G).eval (0 + w.val)) =
          fun w => G.eval (0 + (⊤ : Submodule F2 V).subtype w) := by funext w; simp [eval, toFormula]
      rw [hfn]
      exact (isSumOfAffineProducts_comp_aff hdone 0 (⊤ : Submodule F2 V).subtype).mono
        (by simp [promCount])
    | pending s₀ A B =>
      have hbound := hIH V (.mul A B)
      obtain ⟨a, W, hdim, hdeg⟩ := affDegCodim_spec (SharedMultFormula.mul A B).eval r_k
      refine ⟨affDegCodim (SharedMultFormula.mul A B).eval r_k, ⟨a, W, hdim, ?_⟩, ?_⟩
      · exact hdeg.mono (by simp only [promCount]; omega)
      · have hs : (SharedMultFormula.mul A B).andSize = s₀ := hpg.2.1
        simp only [pendingSum, deferredSizeSum, add_zero]
        rwa [hs] at hbound
    | deferred s₀ R =>
      have hbound := hIH V R
      obtain ⟨a, W, hdim, hdeg⟩ := affDegCodim_spec R.eval r_k
      refine ⟨affDegCodim R.eval r_k, ⟨a, W, hdim, ?_⟩, ?_⟩
      · exact hdeg.mono (by simp only [promCount]; omega)
      · simp only [pendingSum, deferredSizeSum, zero_add]; exact hbound
    | xor T₁ T₂ =>
      simp only [astSize] at hsz
      obtain ⟨c₁, ⟨a₁, W₁, hdim₁, hdeg₁⟩, hc₁⟩ := ih T₁.astSize (by omega) T₁ le_rfl hdone.1 hpg.1
      let T₂' := T₂.restrictSub a₁ W₁
      have hT₂'_ast : T₂'.astSize < sz := by rw [T₂.restrictSub_astSize]; omega
      obtain ⟨c₂, ⟨a₂, W₂, hdim₂, hdeg₂⟩, hc₂⟩ :=
        ih T₂'.astSize hT₂'_ast T₂' le_rfl (T₂.restrictSub_doneDegLe a₁ W₁ hdone.2)
          (T₂.restrictSub_pendingGood a₁ W₁ hpg.2)
      rw [T₂.restrictSub_pendingSum, T₂.restrictSub_deferredSizeSum] at hc₂
      rw [T₂.restrictSub_promCount] at hdeg₂
      let W : Submodule F2 V := W₂.map W₁.subtype
      let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ := Submodule.finrank_map_subtype_eq W₁ W₂
      refine ⟨c₁ + c₂, ⟨a₁ + a₂.val, W, by omega, ?_⟩, ?_⟩
      · let ιW : W →ₗ[F2] W₁ := W₂.subtype.comp e.symm.toLinearMap
        have h1 : IsSumOfAffineProducts ((T₁.promCount + 1) * D)
            (fun w : W => T₁.eval (a₁ + a₂.val + w.val)) := by
          have hfn : (fun w : W => T₁.eval (a₁ + a₂.val + w.val)) =
              fun w : W => T₁.eval (a₁ + (a₂ + ιW w).val) := by
            funext w
            have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            have hval : (e (e.symm w)).val = (ιW w).val := rfl
            rw [← hew, hval, add_assoc]; rfl
          rw [hfn]; exact isSumOfAffineProducts_comp_aff (by simpa using hdeg₁) a₂ ιW
        have h2 : IsSumOfAffineProducts ((T₂.promCount + 1) * D)
            (fun w : W => T₂.eval (a₁ + a₂.val + w.val)) := by
          have hfn : (fun w : W => T₂.eval (a₁ + a₂.val + w.val)) =
              fun w : W => T₂'.eval (a₂ + (e.symm w).val) := by
            funext w
            rw [T₂.restrictSub_eval]
            have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
            rw [← hew, hval, add_assoc]; rfl
          rw [hfn]; exact isSumOfAffineProducts_comp_linear (by simpa using hdeg₂) e.symm.toLinearMap
        have hsum : IsSumOfAffineProducts ((T₁.promCount + T₂.promCount + 1) * D)
            (fun w : W => T₁.eval (a₁ + a₂.val + w.val) + T₂.eval (a₁ + a₂.val + w.val)) :=
          (h1.mono (Nat.mul_le_mul_right D (by omega))).add
            (h2.mono (Nat.mul_le_mul_right D (by omega)))
        simpa [promCount, eval, toFormula, SharedMultFormula.eval] using hsum
      · simp only [pendingSum, deferredSizeSum]; push_cast at hc₁ hc₂ ⊢; linarith
    | prom T₁ T₂ =>
      simp only [astSize] at hsz
      obtain ⟨c₁, ⟨a₁, W₁, hdim₁, hdeg₁⟩, hc₁⟩ := ih T₁.astSize (by omega) T₁ le_rfl hdone.1 hpg.1
      let T₂' := T₂.restrictSub a₁ W₁
      have hT₂'_ast : T₂'.astSize < sz := by rw [T₂.restrictSub_astSize]; omega
      obtain ⟨c₂, ⟨a₂, W₂, hdim₂, hdeg₂⟩, hc₂⟩ :=
        ih T₂'.astSize hT₂'_ast T₂' le_rfl (T₂.restrictSub_doneDegLe a₁ W₁ hdone.2)
          (T₂.restrictSub_pendingGood a₁ W₁ hpg.2)
      rw [T₂.restrictSub_pendingSum, T₂.restrictSub_deferredSizeSum] at hc₂
      rw [T₂.restrictSub_promCount] at hdeg₂
      let W : Submodule F2 V := W₂.map W₁.subtype
      let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ := Submodule.finrank_map_subtype_eq W₁ W₂
      refine ⟨c₁ + c₂, ⟨a₁ + a₂.val, W, by omega, ?_⟩, ?_⟩
      · let ιW : W →ₗ[F2] W₁ := W₂.subtype.comp e.symm.toLinearMap
        have h1 : IsSumOfAffineProducts ((T₁.promCount + 1) * D)
            (fun w : W => T₁.eval (a₁ + a₂.val + w.val)) := by
          have hfn : (fun w : W => T₁.eval (a₁ + a₂.val + w.val)) =
              fun w : W => T₁.eval (a₁ + (a₂ + ιW w).val) := by
            funext w
            have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            have hval : (e (e.symm w)).val = (ιW w).val := rfl
            rw [← hew, hval, add_assoc]; rfl
          rw [hfn]; exact isSumOfAffineProducts_comp_aff (by simpa using hdeg₁) a₂ ιW
        have h2 : IsSumOfAffineProducts ((T₂.promCount + 1) * D)
            (fun w : W => T₂.eval (a₁ + a₂.val + w.val)) := by
          have hfn : (fun w : W => T₂.eval (a₁ + a₂.val + w.val)) =
              fun w : W => T₂'.eval (a₂ + (e.symm w).val) := by
            funext w
            rw [T₂.restrictSub_eval]
            have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
            rw [← hew, hval, add_assoc]; rfl
          rw [hfn]; exact isSumOfAffineProducts_comp_linear (by simpa using hdeg₂) e.symm.toLinearMap
        have hprod := h1.mul h2
        have hdeg_eq : (T₁.promCount + 1) * D + (T₂.promCount + 1) * D =
            ((T₁.promCount + T₂.promCount + 1) + 1) * D := by ring
        rw [hdeg_eq] at hprod
        simpa [promCount, eval, toFormula, SharedMultFormula.eval] using hprod
      · simp only [pendingSum, deferredSizeSum]; push_cast at hc₁ hc₂ ⊢; linarith

end PendingTree

namespace PendingCtx

variable {U : Type u} [AddCommGroup U] [Module F2 U]

def plug : PendingCtx U → PendingTree U → PendingTree U
  | .hole, H => H
  | .xorL C R, H => .xor (C.plug H) R
  | .xorR L C, H => .xor L (C.plug H)
  | .promL C R, H => .prom (C.plug H) R
  | .promR L C, H => .prom L (C.plug H)

def ctxSize : PendingCtx U → ℕ
  | .hole => 0
  | .xorL C R => C.ctxSize + R.andSize
  | .xorR L C => L.andSize + C.ctxSize
  | .promL C R => C.ctxSize + R.andSize + 1
  | .promR L C => L.andSize + C.ctxSize + 1

def ctxProm : PendingCtx U → ℕ
  | .hole => 0
  | .xorL C R => C.ctxProm + R.promCount
  | .xorR L C => L.promCount + C.ctxProm
  | .promL C R => C.ctxProm + R.promCount + 1
  | .promR L C => L.promCount + C.ctxProm + 1

def ctxPendingCount : PendingCtx U → ℕ
  | .hole => 0
  | .xorL C R => C.ctxPendingCount + R.pendingCount
  | .xorR L C => L.pendingCount + C.ctxPendingCount
  | .promL C R => C.ctxPendingCount + R.pendingCount
  | .promR L C => L.pendingCount + C.ctxPendingCount

def ctxPendingSum : PendingCtx U → ℕ
  | .hole => 0
  | .xorL C R => C.ctxPendingSum + R.pendingSum
  | .xorR L C => L.pendingSum + C.ctxPendingSum
  | .promL C R => C.ctxPendingSum + R.pendingSum
  | .promR L C => L.pendingSum + C.ctxPendingSum

def ctxDeferredS0Sum : PendingCtx U → ℕ
  | .hole => 0
  | .xorL C R => C.ctxDeferredS0Sum + R.deferredS0Sum
  | .xorR L C => L.deferredS0Sum + C.ctxDeferredS0Sum
  | .promL C R => C.ctxDeferredS0Sum + R.deferredS0Sum
  | .promR L C => L.deferredS0Sum + C.ctxDeferredS0Sum

def restrictSub (a : U) (W : Submodule F2 U) : PendingCtx U → PendingCtx W
  | .hole => .hole
  | .xorL C R => .xorL (C.restrictSub a W) (R.restrictSub a W)
  | .xorR L C => .xorR (L.restrictSub a W) (C.restrictSub a W)
  | .promL C R => .promL (C.restrictSub a W) (R.restrictSub a W)
  | .promR L C => .promR (L.restrictSub a W) (C.restrictSub a W)

lemma restrictSub_plug (a : U) (W : Submodule F2 U) (C : PendingCtx U) (H : PendingTree U) :
    (C.restrictSub a W).plug (H.restrictSub a W) = (C.plug H).restrictSub a W := by
  induction C with
  | hole => rfl
  | xorL _ _ ih => simp [restrictSub, plug, PendingTree.restrictSub, ih]
  | xorR _ _ ih => simp [restrictSub, plug, PendingTree.restrictSub, ih]
  | promL _ _ ih => simp [restrictSub, plug, PendingTree.restrictSub, ih]
  | promR _ _ ih => simp [restrictSub, plug, PendingTree.restrictSub, ih]

lemma plug_eval_congr (C : PendingCtx U) {H₁ H₂ : PendingTree U} {x : U}
    (heq : H₁.eval x = H₂.eval x) :
    (C.plug H₁).eval x = (C.plug H₂).eval x := by
  induction C with
  | hole => exact heq
  | xorL C _ ih =>
    change (C.plug H₁).eval x + _ = (C.plug H₂).eval x + _; rw [ih]
  | xorR _ C ih =>
    change _ + (C.plug H₁).eval x = _ + (C.plug H₂).eval x; rw [ih]
  | promL C _ ih =>
    change (C.plug H₁).eval x * _ = (C.plug H₂).eval x * _; rw [ih]
  | promR _ C ih =>
    change _ * (C.plug H₁).eval x = _ * (C.plug H₂).eval x; rw [ih]

lemma plug_andSize (C : PendingCtx U) (H : PendingTree U) :
    (C.plug H).andSize = C.ctxSize + H.andSize := by
  induction C with
  | hole => simp [plug, ctxSize]
  | xorL _ _ ih => simp [plug, ctxSize, PendingTree.andSize, PendingTree.toFormula, SharedMultFormula.andSize] at ih ⊢; omega
  | xorR _ _ ih => simp [plug, ctxSize, PendingTree.andSize, PendingTree.toFormula, SharedMultFormula.andSize] at ih ⊢; omega
  | promL _ _ ih => simp [plug, ctxSize, PendingTree.andSize, PendingTree.toFormula, SharedMultFormula.andSize] at ih ⊢; omega
  | promR _ _ ih => simp [plug, ctxSize, PendingTree.andSize, PendingTree.toFormula, SharedMultFormula.andSize] at ih ⊢; omega

lemma plug_promCount (C : PendingCtx U) (H : PendingTree U) :
    (C.plug H).promCount = C.ctxProm + H.promCount := by
  induction C with
  | hole => simp [plug, ctxProm]
  | xorL _ _ ih => simp [plug, ctxProm, PendingTree.promCount, ih]; omega
  | xorR _ _ ih => simp [plug, ctxProm, PendingTree.promCount, ih]; omega
  | promL _ _ ih => simp [plug, ctxProm, PendingTree.promCount, ih]; omega
  | promR _ _ ih => simp [plug, ctxProm, PendingTree.promCount, ih]; omega

lemma plug_pendingCount (C : PendingCtx U) (H : PendingTree U) :
    (C.plug H).pendingCount = C.ctxPendingCount + H.pendingCount := by
  induction C with
  | hole => simp [plug, ctxPendingCount]
  | xorL _ _ ih => simp [plug, ctxPendingCount, PendingTree.pendingCount, ih]; omega
  | xorR _ _ ih => simp [plug, ctxPendingCount, PendingTree.pendingCount, ih]; omega
  | promL _ _ ih => simp [plug, ctxPendingCount, PendingTree.pendingCount, ih]; omega
  | promR _ _ ih => simp [plug, ctxPendingCount, PendingTree.pendingCount, ih]; omega

lemma plug_pendingSum (C : PendingCtx U) (H : PendingTree U) :
    (C.plug H).pendingSum = C.ctxPendingSum + H.pendingSum := by
  induction C with
  | hole => simp [plug, ctxPendingSum]
  | xorL _ _ ih => simp [plug, ctxPendingSum, PendingTree.pendingSum, ih]; omega
  | xorR _ _ ih => simp [plug, ctxPendingSum, PendingTree.pendingSum, ih]; omega
  | promL _ _ ih => simp [plug, ctxPendingSum, PendingTree.pendingSum, ih]; omega
  | promR _ _ ih => simp [plug, ctxPendingSum, PendingTree.pendingSum, ih]; omega

lemma plug_deferredS0Sum (C : PendingCtx U) (H : PendingTree U) :
    (C.plug H).deferredS0Sum = C.ctxDeferredS0Sum + H.deferredS0Sum := by
  induction C with
  | hole => simp [plug, ctxDeferredS0Sum]
  | xorL _ _ ih => simp [plug, ctxDeferredS0Sum, PendingTree.deferredS0Sum, ih]; omega
  | xorR _ _ ih => simp [plug, ctxDeferredS0Sum, PendingTree.deferredS0Sum, ih]; omega
  | promL _ _ ih => simp [plug, ctxDeferredS0Sum, PendingTree.deferredS0Sum, ih]; omega
  | promR _ _ ih => simp [plug, ctxDeferredS0Sum, PendingTree.deferredS0Sum, ih]; omega

lemma plug_doneDegLe_replace {D : ℕ} (C : PendingCtx U) {H₁ H₂ : PendingTree U}
    (h₁ : (C.plug H₁).DoneDegLe D) (h₂ : H₂.DoneDegLe D) : (C.plug H₂).DoneDegLe D := by
  induction C with
  | hole => exact h₂
  | xorL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | xorR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩
  | promL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | promR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩

lemma plug_pendingGood_hole {M₀ : ℕ} {θ Δ₁ : ℝ} (C : PendingCtx U) {H : PendingTree U}
    (h : (C.plug H).PendingGood M₀ θ Δ₁) : H.PendingGood M₀ θ Δ₁ := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | promL _ _ ih => exact ih h.1
  | promR _ _ ih => exact ih h.2

lemma plug_pendingGood_replace {M₀ : ℕ} {θ Δ₁ : ℝ} (C : PendingCtx U) {H₁ H₂ : PendingTree U}
    (h₁ : (C.plug H₁).PendingGood M₀ θ Δ₁) (h₂ : H₂.PendingGood M₀ θ Δ₁) :
    (C.plug H₂).PendingGood M₀ θ Δ₁ := by
  induction C with
  | hole => exact h₂
  | xorL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | xorR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩
  | promL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | promR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩

lemma plug_pendingNonDeg_hole (C : PendingCtx U) {H : PendingTree U}
    (h : (C.plug H).PendingNonDeg) : H.PendingNonDeg := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | promL _ _ ih => exact ih h.1
  | promR _ _ ih => exact ih h.2

lemma plug_deferredGood_replace {θ : ℝ} (C : PendingCtx U) {H₁ H₂ : PendingTree U}
    (h₁ : (C.plug H₁).DeferredGood θ) (h₂ : H₂.DeferredGood θ) : (C.plug H₂).DeferredGood θ := by
  induction C with
  | hole => exact h₂
  | xorL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | xorR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩
  | promL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | promR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩

lemma plug_allPendingSmall_hole {p Δ₁ : ℝ} (C : PendingCtx U) {H : PendingTree U}
    (h : (C.plug H).AllPendingSmall p Δ₁) : H.AllPendingSmall p Δ₁ := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | promL _ _ ih => exact ih h.1
  | promR _ _ ih => exact ih h.2

lemma plug_allPendingSmall_replace {p Δ₁ : ℝ} (C : PendingCtx U) {H₁ H₂ : PendingTree U}
    (h₁ : (C.plug H₁).AllPendingSmall p Δ₁) (h₂ : H₂.AllPendingSmall p Δ₁) :
    (C.plug H₂).AllPendingSmall p Δ₁ := by
  induction C with
  | hole => exact h₂
  | xorL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | xorR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩
  | promL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | promR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩

lemma exists_pending_or_zero (T : PendingTree U) :
    (T.pendingCount = 0 ∧ T.pendingSum = 0) ∨
    ∃ (C : PendingCtx U) (s₀ : ℕ) (A B : SharedMultFormula U),
      T = C.plug (.pending s₀ A B) := by
  induction T with
  | done _ => exact Or.inl ⟨rfl, rfl⟩
  | pending s₀ A B => exact Or.inr ⟨.hole, s₀, A, B, rfl⟩
  | deferred _ _ => exact Or.inl ⟨rfl, rfl⟩
  | xor T₁ T₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨h1c, h1s⟩ | ⟨C, s₀, A, B, rfl⟩
    · rcases ih₂ with ⟨h2c, h2s⟩ | ⟨C, s₀, A, B, rfl⟩
      · exact Or.inl ⟨by simp [PendingTree.pendingCount, h1c, h2c], by simp [PendingTree.pendingSum, h1s, h2s]⟩
      · exact Or.inr ⟨.xorR T₁ C, s₀, A, B, rfl⟩
    · exact Or.inr ⟨.xorL C T₂, s₀, A, B, rfl⟩
  | prom T₁ T₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨h1c, h1s⟩ | ⟨C, s₀, A, B, rfl⟩
    · rcases ih₂ with ⟨h2c, h2s⟩ | ⟨C, s₀, A, B, rfl⟩
      · exact Or.inl ⟨by simp [PendingTree.pendingCount, h1c, h2c], by simp [PendingTree.pendingSum, h1s, h2s]⟩
      · exact Or.inr ⟨.promR T₁ C, s₀, A, B, rfl⟩
    · exact Or.inr ⟨.promL C T₂, s₀, A, B, rfl⟩

lemma exists_large_pending_or_all_small (p Δ₁ : ℝ) (T : PendingTree U) :
    T.AllPendingSmall p Δ₁ ∨
    ∃ (C : PendingCtx U) (s₀ : ℕ) (A B : SharedMultFormula U),
      T = C.plug (.pending s₀ A B) ∧ Δ₁ < p * (s₀ : ℝ) := by
  induction T with
  | done _ => exact Or.inl trivial
  | pending s₀ A B =>
    by_cases h : p * (s₀ : ℝ) ≤ Δ₁
    · exact Or.inl h
    · exact Or.inr ⟨.hole, s₀, A, B, rfl, lt_of_not_ge h⟩
  | deferred _ _ => exact Or.inl trivial
  | xor T₁ T₂ ih₁ ih₂ =>
    rcases ih₁ with h1 | ⟨C, s₀, A, B, rfl, hgt⟩
    · rcases ih₂ with h2 | ⟨C, s₀, A, B, rfl, hgt⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨.xorR T₁ C, s₀, A, B, rfl, hgt⟩
    · exact Or.inr ⟨.xorL C T₂, s₀, A, B, rfl, hgt⟩
  | prom T₁ T₂ ih₁ ih₂ =>
    rcases ih₁ with h1 | ⟨C, s₀, A, B, rfl, hgt⟩
    · rcases ih₂ with h2 | ⟨C, s₀, A, B, rfl, hgt⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨.promR T₁ C, s₀, A, B, rfl, hgt⟩
    · exact Or.inr ⟨.promL C T₂, s₀, A, B, rfl, hgt⟩

end PendingCtx

/-! ### Converting Checkpoint-1 `RichFormula` to `PendingTree` -/

namespace RichFormula

variable {K : Type u} [AddCommGroup K] [Module F2 K]

def NoFrozen : RichFormula K → Prop
  | .aff _ _ => True
  | .frozen _ => False
  | .xor F₁ F₂ => NoFrozen F₁ ∧ NoFrozen F₂
  | .mul _ A B => NoFrozen A ∧ NoFrozen B

lemma ofShared_noFrozen (F : SharedMultFormula K) : (ofShared F).NoFrozen := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul _ _ ihA ihB => exact ⟨ihA, ihB⟩

lemma restrictSub_noFrozen (a : K) (W : Submodule F2 K) {F : RichFormula K} (h : F.NoFrozen) :
    (F.restrictSub a W).NoFrozen := by
  induction F with
  | aff _ _ => trivial
  | frozen _ => exact False.elim h
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul _ _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩

lemma simplifyConst_noFrozen {F : RichFormula K} (h : F.NoFrozen) : F.simplifyConst.NoFrozen := by
  classical
  induction F with
  | aff _ _ => trivial
  | frozen _ => exact False.elim h
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul _ _ _ ihA ihB =>
    unfold simplifyConst; dsimp only
    split_ifs
    · trivial
    · trivial
    · exact ihB h.2
    · exact ihA h.1
    · exact ⟨ihA h.1, ihB h.2⟩

/-- Checkpoint-1 condition: every inclusion-maximal unmarked AND-gate of size `≥ M₀` has both
children `≤ Δ_rem` and smaller child `+ 1 > θ * s(P)`. -/
def AllMaxBigBalanced (M₀ : ℕ) (θ Δ_rem : ℝ) : RichFormula K → Prop
  | .aff _ _ => True
  | .frozen _ => True
  | .xor F₁ F₂ => AllMaxBigBalanced M₀ θ Δ_rem F₁ ∧ AllMaxBigBalanced M₀ θ Δ_rem F₂
  | .mul .none A B =>
    M₀ ≤ A.andSize + B.andSize + 1 →
    (A.andSize : ℝ) ≤ Δ_rem ∧ (B.andSize : ℝ) ≤ Δ_rem ∧
    θ * ((A.andSize + B.andSize + 1 : ℕ) : ℝ) < ((min A.andSize B.andSize + 1 : ℕ) : ℝ)
  | .mul _ A B => AllMaxBigBalanced M₀ θ Δ_rem A ∧ AllMaxBigBalanced M₀ θ Δ_rem B

lemma exists_highest_phase1_work_or_balanced (M₀ : ℕ) (θ Δ_rem : ℝ) (F : RichFormula K) :
    F.AllMaxBigBalanced M₀ θ Δ_rem ∨
    ∃ (C : RichCtx K) (A B : RichFormula K),
      C.PromOnly ∧ F = C.plug (.mul .none A B) ∧ M₀ ≤ A.andSize + B.andSize + 1 ∧
      (Δ_rem < (A.andSize : ℝ) ∨ Δ_rem < (B.andSize : ℝ) ∨
        ((min A.andSize B.andSize + 1 : ℕ) : ℝ) ≤ θ * ((A.andSize + B.andSize + 1 : ℕ) : ℝ)) := by
  induction F with
  | aff _ _ => exact Or.inl trivial
  | frozen _ => exact Or.inl trivial
  | xor F₁ F₂ ih₁ ih₂ =>
    rcases ih₁ with h1 | ⟨C, A, B, hpo, rfl, hsz, hw⟩
    · rcases ih₂ with h2 | ⟨C, A, B, hpo, rfl, hsz, hw⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨.xorR F₁ C, A, B, hpo, rfl, hsz, hw⟩
    · exact Or.inr ⟨.xorL C F₂, A, B, hpo, rfl, hsz, hw⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      by_cases hbig : M₀ ≤ A.andSize + B.andSize + 1
      · by_cases hA : (A.andSize : ℝ) ≤ Δ_rem
        · by_cases hB : (B.andSize : ℝ) ≤ Δ_rem
          · by_cases hth : θ * ((A.andSize + B.andSize + 1 : ℕ) : ℝ) <
                ((min A.andSize B.andSize + 1 : ℕ) : ℝ)
            · exact Or.inl (fun _ => ⟨hA, hB, hth⟩)
            · exact Or.inr ⟨.hole, A, B, trivial, rfl, hbig, Or.inr (Or.inr (le_of_not_gt hth))⟩
          · exact Or.inr ⟨.hole, A, B, trivial, rfl, hbig, Or.inr (Or.inl (lt_of_not_ge hB))⟩
        · exact Or.inr ⟨.hole, A, B, trivial, rfl, hbig, Or.inl (lt_of_not_ge hA)⟩
      · exact Or.inl (fun h => absurd h hbig)
    | full =>
      rcases ihA with hA | ⟨C, A', B', hpo, rfl, hsz, hw⟩
      · rcases ihB with hB | ⟨C, A', B', hpo, rfl, hsz, hw⟩
        · exact Or.inl ⟨hA, hB⟩
        · exact Or.inr ⟨.mulR .full A C, A', B', ⟨by decide, hpo⟩, rfl, hsz, hw⟩
      · exact Or.inr ⟨.mulL .full C B, A', B', ⟨by decide, hpo⟩, rfl, hsz, hw⟩
    | halfL b =>
      rcases ihA with hA | ⟨C, A', B', hpo, rfl, hsz, hw⟩
      · rcases ihB with hB | ⟨C, A', B', hpo, rfl, hsz, hw⟩
        · exact Or.inl ⟨hA, hB⟩
        · exact Or.inr ⟨.mulR (.halfL b) A C, A', B', ⟨(fun h => by cases h), hpo⟩, rfl, hsz, hw⟩
      · exact Or.inr ⟨.mulL (.halfL b) C B, A', B', ⟨(fun h => by cases h), hpo⟩, rfl, hsz, hw⟩
    | halfR b =>
      rcases ihA with hA | ⟨C, A', B', hpo, rfl, hsz, hw⟩
      · rcases ihB with hB | ⟨C, A', B', hpo, rfl, hsz, hw⟩
        · exact Or.inl ⟨hA, hB⟩
        · exact Or.inr ⟨.mulR (.halfR b) A C, A', B', ⟨(fun h => by cases h), hpo⟩, rfl, hsz, hw⟩
      · exact Or.inr ⟨.mulL (.halfR b) C B, A', B', ⟨(fun h => by cases h), hpo⟩, rfl, hsz, hw⟩

/-- Convert a Checkpoint-1 `RichFormula` into a `PendingTree` isolating all maximal unmarked gates
of size `≥ M₀`. -/
def toPendingTree (M₀ : ℕ) : RichFormula K → PendingTree K
  | .aff L c => .done (.aff L c)
  | .frozen G => .done G
  | .xor F₁ F₂ => .xor (F₁.toPendingTree M₀) (F₂.toPendingTree M₀)
  | .mul .none A B =>
    if M₀ ≤ A.andSize + B.andSize + 1 then
      .pending (A.andSize + B.andSize + 1) A.toFormula B.toFormula
    else .done (.mul A.toFormula B.toFormula)
  | .mul _ A B => .prom (A.toPendingTree M₀) (B.toPendingTree M₀)

lemma toPendingTree_toFormula (M₀ : ℕ) (F : RichFormula K) :
    (F.toPendingTree M₀).toFormula = F.toFormula := by
  induction F with
  | aff _ _ => rfl | frozen _ => rfl
  | xor _ _ ih₁ ih₂ => simp [toPendingTree, PendingTree.toFormula, toFormula, ih₁, ih₂]
  | mul tag _ _ ihA ihB =>
    cases tag with
    | none => unfold toPendingTree; split_ifs <;> rfl
    | _ => simp [toPendingTree, PendingTree.toFormula, toFormula, ihA, ihB]

lemma toPendingTree_eval (M₀ : ℕ) (F : RichFormula K) (x : K) :
    (F.toPendingTree M₀).eval x = F.eval x := by
  simp only [PendingTree.eval, eval, toPendingTree_toFormula]

lemma toPendingTree_andSize (M₀ : ℕ) (F : RichFormula K) :
    (F.toPendingTree M₀).andSize = F.andSize := by
  simp only [PendingTree.andSize, andSize, toPendingTree_toFormula]

lemma toPendingTree_promCount (M₀ : ℕ) {F : RichFormula K} (htd : F.TopDown) :
    (F.toPendingTree M₀).promCount = F.promCount := by
  induction F with
  | aff _ _ => rfl | frozen _ => rfl
  | xor _ _ ih₁ ih₂ => simp [toPendingTree, PendingTree.promCount, promCount, ih₁ htd.1, ih₂ htd.2]
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      have hA : A.promCount = 0 := htd.1
      have hB : B.promCount = 0 := htd.2.1
      unfold toPendingTree; split_ifs <;> simp [PendingTree.promCount, promCount, hA, hB]
    | _ => simp [toPendingTree, PendingTree.promCount, promCount, ihA htd.1, ihB htd.2]

lemma toPendingTree_deferredSizeSum (M₀ : ℕ) (F : RichFormula K) :
    (F.toPendingTree M₀).deferredSizeSum = 0 := by
  induction F with
  | aff _ _ => rfl | frozen _ => rfl
  | xor _ _ ih₁ ih₂ => simp [toPendingTree, PendingTree.deferredSizeSum, ih₁, ih₂]
  | mul tag _ _ ihA ihB =>
    cases tag with
    | none => unfold toPendingTree; split_ifs <;> rfl
    | _ => simp [toPendingTree, PendingTree.deferredSizeSum, ihA, ihB]

lemma toPendingTree_deferredS0Sum (M₀ : ℕ) (F : RichFormula K) :
    (F.toPendingTree M₀).deferredS0Sum = 0 := by
  induction F with
  | aff _ _ => rfl | frozen _ => rfl
  | xor _ _ ih₁ ih₂ => simp [toPendingTree, PendingTree.deferredS0Sum, ih₁, ih₂]
  | mul tag _ _ ihA ihB =>
    cases tag with
    | none => unfold toPendingTree; split_ifs <;> rfl
    | _ => simp [toPendingTree, PendingTree.deferredS0Sum, ihA, ihB]

lemma toPendingTree_deferredGood (M₀ : ℕ) (θ : ℝ) (F : RichFormula K) :
    (F.toPendingTree M₀).DeferredGood θ := by
  induction F with
  | aff _ _ => trivial | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul tag _ _ ihA ihB =>
    cases tag with
    | none => unfold toPendingTree; split_ifs <;> trivial
    | _ => exact ⟨ihA, ihB⟩

lemma toPendingTree_doneDegLe {M₀ D : ℕ} (hM₀ : 1 ≤ M₀) (hMD : M₀ ≤ D) {F : RichFormula K}
    (hnf : F.NoFrozen) : (F.toPendingTree M₀).DoneDegLe D := by
  induction F with
  | aff L c => exact IsSumOfAffineProducts.of_affine (by omega) L c
  | frozen _ => exact False.elim hnf
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ hnf.1, ih₂ hnf.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      unfold toPendingTree; split_ifs with hbig
      · trivial
      · exact (SharedMultFormula.mul A.toFormula B.toFormula).eval_isSumOfAffineProducts.mono (by
          change A.andSize + B.andSize + 1 + 1 ≤ D; omega)
    | _ => exact ⟨ihA hnf.1, ihB hnf.2⟩

lemma toPendingTree_pendingNonDeg (M₀ : ℕ) {F : RichFormula K} (hnd : F.AllNonDeg) :
    (F.toPendingTree M₀).PendingNonDeg := by
  induction F with
  | aff _ _ => trivial | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ hnd.1, ih₂ hnd.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      unfold toPendingTree; split_ifs
      · exact ⟨hnd.1, hnd.2.1⟩
      · trivial
    | _ => exact ⟨ihA hnd.2.2.1, ihB hnd.2.2.2⟩

lemma toPendingTree_pendingGood {M₀ : ℕ} {θ Δ₁ : ℝ} {F : RichFormula K}
    (hbal : F.AllMaxBigBalanced M₀ θ Δ₁) : (F.toPendingTree M₀).PendingGood M₀ θ Δ₁ := by
  induction F with
  | aff _ _ => trivial | frozen _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ hbal.1, ih₂ hbal.2⟩
  | mul tag A B ihA ihB =>
    cases tag with
    | none =>
      unfold toPendingTree; split_ifs with hbig
      · obtain ⟨hA, hB, hth⟩ := hbal hbig
        refine ⟨hbig, rfl, hA, hB, ?_, ?_⟩
        · have hmin : (min A.andSize B.andSize : ℝ) ≤ (B.andSize : ℝ) := by
            exact_mod_cast min_le_right A.andSize B.andSize
          change (A.andSize : ℝ) < (1 - θ) * ((A.andSize + B.andSize + 1 : ℕ) : ℝ)
          push_cast at hth ⊢; nlinarith
        · have hmin : (min A.andSize B.andSize : ℝ) ≤ (A.andSize : ℝ) := by
            exact_mod_cast min_le_left A.andSize B.andSize
          change (B.andSize : ℝ) < (1 - θ) * ((A.andSize + B.andSize + 1 : ℕ) : ℝ)
          push_cast at hth ⊢; nlinarith
      · trivial
    | _ => exact ⟨ihA hbal.1, ihB hbal.2⟩

end RichFormula

lemma RichCtx.plug_noFrozen_replace {K : Type u} [AddCommGroup K] [Module F2 K]
    (C : RichCtx K) {H₁ H₂ : RichFormula K}
    (h₁ : (C.plug H₁).NoFrozen) (h₂ : H₂.NoFrozen) : (C.plug H₂).NoFrozen := by
  induction C with
  | hole => exact h₂
  | xorL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | xorR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩
  | mulL _ _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | mulR _ _ _ ih => exact ⟨h₁.1, ih h₁.2⟩

/-- **Branch B Split-Bypass Loop (`split_bypass_branchB_loop`):**
Processes every `θ`-balanced gate `P_i` (`p * s(P_i) ≤ Δ₁`), deferring dynamically split remnants
into passive bucket `ℬ_split` at cost `0` while banking `> θ * s(P_i)` dead gates. -/
private lemma split_bypass_branchB_loop
    {r_k M₀ M_max₁ K_sz c₀ c₁ F_sz S_bal : ℕ} {α_k θ lam : ℝ}
    (hr_k : 1 ≤ r_k) (hM₀ : 2 ≤ M₀) (hc₀ : c₀ ≤ K_sz + 1) (hF_sz : F_sz ≤ K_sz)
    (hα_pos : 0 < α_k) (hθ_pos : 0 < θ)
    (hθ_lt_p : θ < 1 / 2 - 1 / (2 * (M₀ : ℝ)))
    (_hp_lam : 1 < (1 / 2 - 1 / (2 * (M₀ : ℝ))) * lam)
    (_hθ_lam : θ * lam < 1)
    (hcoeff : α_k * (1 - θ) * (1 / 2 - 1 / (2 * (M₀ : ℝ))) / θ < 1 / 2 + 1 / (2 * (M₀ : ℝ)))
    (hIH : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (G : SharedMultFormula V), (affDegCodim G.eval r_k : ℝ) ≤ α_k * (G.andSize : ℝ)) :
    let Δ : ℕ := K_sz + 1 - c₀
    let S_save₁ : ℝ := ((K_sz - F_sz : ℕ) : ℝ) - (c₁ : ℝ)
    let Δ₁ : ℝ := (Δ : ℝ) - S_save₁
    let μ_bal : ℝ := 1 / 2 + 1 / (2 * (M₀ : ℝ))
    let p : ℝ := 1 - μ_bal
    let β₁ : ℝ := max (max (θ / (1 - θ)) (α_k * lam))
      (max (α_k * (1 - θ) / θ)
        (μ_bal * ((1 - θ * lam) / (p - θ)) + α_k * (1 - θ) * ((p * lam - 1) / (p - θ))))
    let γ₂ : ℝ := 2 * μ_bal / p
    let r_sb : ℕ := (M_max₁ + 1) * max M₀ r_k
    lam * Δ₁ < (S_bal : ℝ) →
    ∀ (n : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (T : PendingTree U) (c_B S_int S_spl S_d0 : ℕ),
      T.pendingCount ≤ n →
      T.andSize ≤ F_sz →
      T.promCount < M_max₁ →
      T.DoneDegLe (max M₀ r_k) →
      T.PendingGood M₀ θ Δ₁ →
      T.DeferredGood θ →
      T.AllPendingSmall p Δ₁ →
      S_int + S_spl + S_d0 + T.pendingSum = S_bal →
      T.deferredS0Sum = S_spl →
      (c_B : ℝ) ≤ μ_bal * (S_int : ℝ) →
      (S_int : ℝ) + θ * (S_spl : ℝ) + (S_d0 : ℝ) ≤ ((F_sz - T.andSize : ℕ) : ℝ) →
      p * (S_int : ℝ) + θ * (S_spl : ℝ) + (S_d0 : ℝ) ≤ Δ₁ →
      (∀ c_zero : ℕ, HasConstRestriction T.eval 0 c_zero → c₀ ≤ (c₁ + c_B) + c_zero) →
      (∃ c_add : ℕ, HasDegLtRestriction T.eval r_sb c_add ∧ ((c_B + c_add : ℕ) : ℝ) ≤ β₁ * Δ₁) ∨
      (∃ c_add : ℕ, HasConstRestriction T.eval 1 c_add ∧ ((c_B + c_add : ℕ) : ℝ) ≤ γ₂ * Δ₁) := by
  intro Δ S_save₁ Δ₁ μ_bal p β₁ γ₂ r_sb hSbal_gt n
  have hp_eq : p = 1 / 2 - 1 / (2 * (M₀ : ℝ)) := by dsimp only [p, μ_bal]; ring
  have hp_pos : 0 < p := by linarith only [hθ_pos, hθ_lt_p, hp_eq]
  have hp_sub_θ : 0 < p - θ := by linarith only [hθ_lt_p, hp_eq]
  have hθ_lt1 : θ < 1 := by
    have : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (show 0 < M₀ by omega)
    have : 1 / (2 * (M₀ : ℝ)) > 0 := by positivity
    linarith only [hθ_lt_p, this]
  have hμ_pos : 0 < μ_bal := by dsimp only [μ_bal]; positivity
  have hΔ_real : (Δ : ℝ) = (K_sz : ℝ) + 1 - (c₀ : ℝ) := by
    have : Δ + c₀ = K_sz + 1 := Nat.sub_add_cancel hc₀
    have hq : (Δ : ℝ) + (c₀ : ℝ) = (K_sz : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hKF_cast : ((K_sz - F_sz : ℕ) : ℝ) = (K_sz : ℝ) - (F_sz : ℝ) := Nat.cast_sub hF_sz
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ _ T c_B S_int S_spl S_d0 hpc hT_sz hT_prom hdone hpg hdg haps
      hbal_eq hdef_eq hcB_le hdrop_le hsave_le hc₀_le
    rcases PendingCtx.exists_pending_or_zero T with ⟨hpc0, hps0⟩ | ⟨C, s₀, A, B, hT_eq⟩
    · -- Exit B-1: all pending gates processed with `p * S_int + θ * S_spl + S_d0 ≤ Δ₁`!
      left
      obtain ⟨c_def, hdeg_def, hc_def⟩ :=
        PendingTree.reduce_all hr_k (le_max_right M₀ r_k) (le_of_lt hα_pos) hIH T.astSize T
          le_rfl hdone hpg
      have hdeg_rsb : HasDegLtRestriction T.eval r_sb c_def := by
        rcases hdeg_def with ⟨a, W, hdim, hdeg⟩
        refine ⟨a, W, hdim, hdeg.mono ?_⟩
        have hD_pos : 1 ≤ max M₀ r_k := le_trans hr_k (le_max_right _ _)
        have hmul : (T.promCount + 1) * max M₀ r_k ≤ M_max₁ * max M₀ r_k :=
          Nat.mul_le_mul_right _ hT_prom
        have hr_eq : (M_max₁ + 1) * max M₀ r_k = M_max₁ * max M₀ r_k + max M₀ r_k := by ring
        dsimp only [r_sb]; omega
      refine ⟨c_def, hdeg_rsb, ?_⟩
      -- Exact 2-line algebraic identity!
      have hdef_sz : (T.deferredSizeSum : ℝ) ≤ (1 - θ) * (S_spl : ℝ) := by
        rw [← hdef_eq]; exact T.deferredSizeSum_le_mul hdg
      have hc_def' : (c_def : ℝ) ≤ α_k * (1 - θ) * (S_spl : ℝ) := by
        rw [hps0, zero_add] at hc_def
        nlinarith only [hc_def, hdef_sz, hα_pos]
      have hsum_gt : lam * Δ₁ < (S_int : ℝ) + (S_spl : ℝ) + (S_d0 : ℝ) := by
        have h1 : S_int + S_spl + S_d0 = S_bal := by omega
        have h1r : (S_int : ℝ) + (S_spl : ℝ) + (S_d0 : ℝ) = (S_bal : ℝ) := by exact_mod_cast h1
        linarith only [hSbal_gt, h1r]
      have hSint_ub : (p - θ) * (S_int : ℝ) ≤ (1 - θ * lam) * Δ₁ := by
        have hd0_nn : (0 : ℝ) ≤ (S_d0 : ℝ) := Nat.cast_nonneg _
        nlinarith only [hsave_le, hsum_gt, hθ_pos, hθ_lt1, hd0_nn]
      have hSint_le : (S_int : ℝ) ≤ ((1 - θ * lam) / (p - θ)) * Δ₁ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp_sub_θ]
        linarith only [hSint_ub]
      have hcoeff_pos : 0 < μ_bal - α_k * (1 - θ) * p / θ := by
        rw [hp_eq]; dsimp only [μ_bal]; linarith only [hcoeff]
      have h2line : μ_bal * (S_int : ℝ) + α_k * (1 - θ) * (S_spl : ℝ) =
          (α_k * (1 - θ) / θ) * (p * (S_int : ℝ) + θ * (S_spl : ℝ)) +
          (μ_bal - α_k * (1 - θ) * p / θ) * (S_int : ℝ) := by
        field_simp; ring
      have hps_le : p * (S_int : ℝ) + θ * (S_spl : ℝ) ≤ Δ₁ := by
        have hd0_nn : (0 : ℝ) ≤ (S_d0 : ℝ) := Nat.cast_nonneg _
        linarith only [hsave_le, hd0_nn]
      have hcoef1_nn : 0 ≤ α_k * (1 - θ) / θ := by
        have : 0 ≤ 1 - θ := by linarith only [hθ_lt1]
        positivity
      have hcomb_eq : (α_k * (1 - θ) / θ) * Δ₁ +
          (μ_bal - α_k * (1 - θ) * p / θ) * (((1 - θ * lam) / (p - θ)) * Δ₁) =
          (μ_bal * ((1 - θ * lam) / (p - θ)) + α_k * (1 - θ) * ((p * lam - 1) / (p - θ))) * Δ₁ := by
        have hpθ_ne : p - θ ≠ 0 := ne_of_gt hp_sub_θ
        have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
        field_simp; ring
      have hβ_ge : μ_bal * ((1 - θ * lam) / (p - θ)) + α_k * (1 - θ) * ((p * lam - 1) / (p - θ)) ≤ β₁ :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hΔ₁_nn : 0 ≤ Δ₁ := by
        have h1 : (0 : ℝ) ≤ (S_int : ℝ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ (S_spl : ℝ) := Nat.cast_nonneg _
        have h3 : (0 : ℝ) ≤ (S_d0 : ℝ) := Nat.cast_nonneg _
        nlinarith only [hsave_le, hp_pos, hθ_pos, h1, h2, h3]
      push_cast
      nlinarith only [hcB_le, hc_def', h2line, hps_le, hcoef1_nn, hSint_le, hcoeff_pos, hcomb_eq, hβ_ge, hΔ₁_nn]
    · -- Process one pending gate `P = .pending s₀ A B` in `T = C.plug P`!
      have hP_good := C.plug_pendingGood_hole (hT_eq ▸ hpg)
      have hP_small : p * (s₀ : ℝ) ≤ Δ₁ := by
        have h := C.plug_allPendingSmall_hole (hT_eq ▸ haps)
        exact h
      have hM₀_le : M₀ ≤ s₀ := hP_good.1
      have hs₀_eq : A.andSize + B.andSize + 1 = s₀ := hP_good.2.1
      have hA_lt : (A.andSize : ℝ) < (1 - θ) * (s₀ : ℝ) := hP_good.2.2.2.2.1
      have hB_lt : (B.andSize : ℝ) < (1 - θ) * (s₀ : ℝ) := hP_good.2.2.2.2.2
      -- Helper: finish step on subspace `a_s + W_s` (codim `c_step ≤ μ_bal * s₀`) with `T_next`
      have finish_step : ∀ (a_s : U) (W_s : Submodule F2 U) (c_step : ℕ) (T_next : PendingTree W_s)
          (S_int' S_spl' S_d0' : ℕ),
          Module.finrank F2 U ≤ Module.finrank F2 W_s + c_step →
          (∀ w : W_s, T_next.eval w = T.eval (a_s + w.val)) →
          T_next.pendingCount + 1 = T.pendingCount →
          T_next.andSize ≤ T.andSize →
          T_next.promCount = T.promCount →
          T_next.DoneDegLe (max M₀ r_k) →
          T_next.PendingGood M₀ θ Δ₁ →
          T_next.DeferredGood θ →
          T_next.AllPendingSmall p Δ₁ →
          S_int' + S_spl' + S_d0' + T_next.pendingSum = S_bal →
          T_next.deferredS0Sum = S_spl' →
          (c_step : ℝ) ≤ μ_bal * (s₀ : ℝ) →
          ((c_B + c_step : ℕ) : ℝ) ≤ μ_bal * (S_int' : ℝ) →
          (S_int' : ℝ) + θ * (S_spl' : ℝ) + (S_d0' : ℝ) ≤ ((F_sz - T_next.andSize : ℕ) : ℝ) →
          (∃ c_add : ℕ, HasDegLtRestriction T.eval r_sb c_add ∧ ((c_B + c_add : ℕ) : ℝ) ≤ β₁ * Δ₁) ∨
          (∃ c_add : ℕ, HasConstRestriction T.eval 1 c_add ∧ ((c_B + c_add : ℕ) : ℝ) ≤ γ₂ * Δ₁) := by
        intro a_s W_s c_step T_next S_int' S_spl' S_d0' hdim_s hev_s hpc_s hsz_s hpr_s
          hdn_s hpg_s hdg_s haps_s hbal_s hdef_s hcstep_le hcB'_le hdrop'_le
        have hc₀_next : ∀ cz : ℕ, HasConstRestriction T_next.eval 0 cz →
            c₀ ≤ (c₁ + (c_B + c_step)) + cz := by
          intro cz hcz
          have hcz' : HasConstRestriction (fun w : W_s => T.eval (a_s + w.val)) 0 cz := by
            rwa [funext hev_s] at hcz
          have htr := hasConstRestriction_trans_subspace a_s W_s hdim_s hcz'
          have := hc₀_le (c_step + cz) htr; omega
        by_cases hOver : Δ₁ < p * (S_int' : ℝ) + θ * (S_spl' : ℝ) + (S_d0' : ℝ)
        · -- Exit B-2: `S_save_new > Δ` forces `T_next.eval ≡ 1` at cost `≤ γ₂ * Δ₁`!
          right
          have hall1 : ∀ w : W_s, T.eval (a_s + w.val) = 1 := by
            intro w
            by_contra hne1
            have h0 : T_next.eval w = 0 := by
              rw [hev_s w]; exact (f2_eq_zero_or_one _).resolve_right hne1
            have hcz := hc₀_next (T_next.andSize + 1)
              (shared_formula_hasConstRestriction T_next.toFormula ⟨w, h0⟩)
            have hcz_r : (c₀ : ℝ) ≤ (c₁ : ℝ) + (c_B : ℝ) + (c_step : ℝ) + (T_next.andSize : ℝ) + 1 := by
              have : (c₀ : ℝ) ≤ (((c₁ + (c_B + c_step)) + (T_next.andSize + 1) : ℕ) : ℝ) := by
                exact_mod_cast hcz
              push_cast at this; linarith
            have hFT : ((F_sz - T_next.andSize : ℕ) : ℝ) = (F_sz : ℝ) - (T_next.andSize : ℝ) :=
              Nat.cast_sub (le_trans hsz_s hT_sz)
            have hp_def : p * (S_int' : ℝ) = (S_int' : ℝ) - μ_bal * (S_int' : ℝ) := by
              dsimp only [p]; ring
            push_cast at hcB'_le
            linarith only [hOver, hdrop'_le, hFT, hcB'_le, hp_def, hcz_r, hΔ_real, hKF_cast]
          refine ⟨c_step, ⟨a_s, W_s, hdim_s, hall1⟩, ?_⟩
          have hSint_prev : p * (S_int : ℝ) ≤ Δ₁ := by
            have h1 : (0 : ℝ) ≤ (S_spl : ℝ) := Nat.cast_nonneg _
            have h2 : (0 : ℝ) ≤ (S_d0 : ℝ) := Nat.cast_nonneg _
            nlinarith only [hsave_le, hθ_pos, h1, h2]
          have hcB_ub : (c_B : ℝ) ≤ (μ_bal / p) * Δ₁ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos]
            nlinarith only [hcB_le, hSint_prev, hμ_pos, hp_pos]
          have hcstep_ub : (c_step : ℝ) ≤ (μ_bal / p) * Δ₁ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos]
            nlinarith only [hcstep_le, hP_small, hμ_pos, hp_pos]
          have hγ₂_eq : γ₂ * Δ₁ = (μ_bal / p) * Δ₁ + (μ_bal / p) * Δ₁ := by
            dsimp only [γ₂]; ring
          push_cast; linarith only [hcB_ub, hcstep_ub, hγ₂_eq]
        · -- Continue loop on `T_next` (measure `pendingCount` dropped by `1`)!
          have hsave'_le : p * (S_int' : ℝ) + θ * (S_spl' : ℝ) + (S_d0' : ℝ) ≤ Δ₁ := le_of_not_gt hOver
          rcases ih T_next.pendingCount (by omega) T_next (c_B + c_step) S_int' S_spl' S_d0'
              le_rfl (le_trans hsz_s hT_sz) (by omega) hdn_s hpg_s hdg_s haps_s hbal_s hdef_s
              hcB'_le hdrop'_le hsave'_le hc₀_next with ⟨c_add, hdeg, hc⟩ | ⟨c_add, hconst, hc⟩
          · left
            have hdeg' : HasDegLtRestriction (fun w : W_s => T.eval (a_s + w.val)) r_sb c_add := by
              rwa [funext hev_s] at hdeg
            refine ⟨c_step + c_add, hasDegLtRestriction_trans_subspace a_s W_s hdim_s hdeg', ?_⟩
            have heq : c_B + (c_step + c_add) = c_B + c_step + c_add := by omega
            rwa [heq]
          · right
            have hconst' : HasConstRestriction (fun w : W_s => T.eval (a_s + w.val)) 1 c_add := by
              rwa [funext hev_s] at hconst
            refine ⟨c_step + c_add, hasConstRestriction_trans_subspace a_s W_s hdim_s hconst', ?_⟩
            have heq : c_B + (c_step + c_add) = c_B + c_step + c_add := by omega
            rwa [heq]
      -- Case-split on semantic status of `A` and `B` on current subspace `U`!
      by_cases hA0 : ∀ u : U, A.eval u = 0
      · -- Dead-0 (A ≡ 0): replace by `.done (.aff 0 0)` at cost `0`!
        let T_next : PendingTree U := C.plug (.done (.aff 0 0))
        have hsz_drop : T_next.andSize + s₀ = T.andSize := by
          rw [hT_eq, C.plug_andSize, C.plug_andSize]
          change C.ctxSize + 0 + s₀ = C.ctxSize + (A.andSize + B.andSize + 1); omega
        refine finish_step 0 ⊤ 0 (T_next.restrictSub 0 ⊤) S_int S_spl (S_d0 + s₀) (by simp)
          (fun w => by
            rw [T_next.restrictSub_eval, zero_add, hT_eq]
            refine C.plug_eval_congr ?_
            simp [PendingTree.eval, PendingTree.toFormula, SharedMultFormula.eval, hA0 w.val])
          (by rw [T_next.restrictSub_pendingCount, hT_eq, C.plug_pendingCount, C.plug_pendingCount]
              simp [PendingTree.pendingCount])
          (by rw [T_next.restrictSub_andSize]; omega)
          (by rw [T_next.restrictSub_promCount, hT_eq, C.plug_promCount, C.plug_promCount]
              simp [PendingTree.promCount])
          (T_next.restrictSub_doneDegLe 0 ⊤ (C.plug_doneDegLe_replace (hT_eq ▸ hdone)
            (IsSumOfAffineProducts.of_const _ 0)))
          (T_next.restrictSub_pendingGood 0 ⊤ (C.plug_pendingGood_replace (hT_eq ▸ hpg) trivial))
          (T_next.restrictSub_deferredGood 0 ⊤ (C.plug_deferredGood_replace (hT_eq ▸ hdg) trivial))
          (T_next.restrictSub_allPendingSmall 0 ⊤ (C.plug_allPendingSmall_replace (hT_eq ▸ haps) trivial))
          (by rw [T_next.restrictSub_pendingSum]
              have hps1 : T_next.pendingSum + s₀ = T.pendingSum := by
                rw [hT_eq, C.plug_pendingSum, C.plug_pendingSum]; simp [PendingTree.pendingSum]
              omega)
          (by rw [T_next.restrictSub_deferredS0Sum]
              have hd1 : T_next.deferredS0Sum = T.deferredS0Sum := by
                rw [hT_eq, C.plug_deferredS0Sum, C.plug_deferredS0Sum]; simp [PendingTree.deferredS0Sum]
              omega)
          (by simp only [Nat.cast_zero]; exact mul_nonneg (le_of_lt hμ_pos) (Nat.cast_nonneg _))
          (by simpa using hcB_le)
          (by rw [T_next.restrictSub_andSize]
              have hnat : (F_sz - T.andSize) + s₀ = F_sz - T_next.andSize := by omega
              have hr : ((F_sz - T.andSize : ℕ) : ℝ) + (s₀ : ℝ) = ((F_sz - T_next.andSize : ℕ) : ℝ) := by
                exact_mod_cast hnat
              push_cast; linarith only [hdrop_le, hr])
      · by_cases hB0 : ∀ u : U, B.eval u = 0
        · -- Dead-0 (B ≡ 0): replace by `.done (.aff 0 0)` at cost `0`!
          let T_next : PendingTree U := C.plug (.done (.aff 0 0))
          have hsz_drop : T_next.andSize + s₀ = T.andSize := by
            rw [hT_eq, C.plug_andSize, C.plug_andSize]
            change C.ctxSize + 0 + s₀ = C.ctxSize + (A.andSize + B.andSize + 1); omega
          refine finish_step 0 ⊤ 0 (T_next.restrictSub 0 ⊤) S_int S_spl (S_d0 + s₀) (by simp)
            (fun w => by
              rw [T_next.restrictSub_eval, zero_add, hT_eq]
              refine C.plug_eval_congr ?_
              simp [PendingTree.eval, PendingTree.toFormula, SharedMultFormula.eval, hB0 w.val])
            (by rw [T_next.restrictSub_pendingCount, hT_eq, C.plug_pendingCount, C.plug_pendingCount]
                simp [PendingTree.pendingCount])
            (by rw [T_next.restrictSub_andSize]; omega)
            (by rw [T_next.restrictSub_promCount, hT_eq, C.plug_promCount, C.plug_promCount]
                simp [PendingTree.promCount])
            (T_next.restrictSub_doneDegLe 0 ⊤ (C.plug_doneDegLe_replace (hT_eq ▸ hdone)
              (IsSumOfAffineProducts.of_const _ 0)))
            (T_next.restrictSub_pendingGood 0 ⊤ (C.plug_pendingGood_replace (hT_eq ▸ hpg) trivial))
            (T_next.restrictSub_deferredGood 0 ⊤ (C.plug_deferredGood_replace (hT_eq ▸ hdg) trivial))
            (T_next.restrictSub_allPendingSmall 0 ⊤ (C.plug_allPendingSmall_replace (hT_eq ▸ haps) trivial))
            (by rw [T_next.restrictSub_pendingSum]
                have hps1 : T_next.pendingSum + s₀ = T.pendingSum := by
                  rw [hT_eq, C.plug_pendingSum, C.plug_pendingSum]; simp [PendingTree.pendingSum]
                omega)
            (by rw [T_next.restrictSub_deferredS0Sum]
                have hd1 : T_next.deferredS0Sum = T.deferredS0Sum := by
                  rw [hT_eq, C.plug_deferredS0Sum, C.plug_deferredS0Sum]; simp [PendingTree.deferredS0Sum]
                omega)
            (by simp only [Nat.cast_zero]; exact mul_nonneg (le_of_lt hμ_pos) (Nat.cast_nonneg _))
            (by simpa using hcB_le)
            (by rw [T_next.restrictSub_andSize]
                have hnat : (F_sz - T.andSize) + s₀ = F_sz - T_next.andSize := by omega
                have hr : ((F_sz - T.andSize : ℕ) : ℝ) + (s₀ : ℝ) = ((F_sz - T_next.andSize : ℕ) : ℝ) := by
                  exact_mod_cast hnat
                push_cast; linarith only [hdrop_le, hr])
        · by_cases hA1 : ∀ u : U, A.eval u = 1
          · -- Dynamic Split (A ≡ 1): defer remnant `B` into `ℬ_split` at cost `0`!
            let T_next : PendingTree U := C.plug (.deferred s₀ B)
            have hsz_drop : T_next.andSize + (A.andSize + 1) = T.andSize := by
              rw [hT_eq, C.plug_andSize, C.plug_andSize]
              change C.ctxSize + B.andSize + (A.andSize + 1) = C.ctxSize + (A.andSize + B.andSize + 1)
              omega
            refine finish_step 0 ⊤ 0 (T_next.restrictSub 0 ⊤) S_int (S_spl + s₀) S_d0 (by simp)
              (fun w => by
                rw [T_next.restrictSub_eval, zero_add, hT_eq]
                refine C.plug_eval_congr ?_
                simp [PendingTree.eval, PendingTree.toFormula, SharedMultFormula.eval, hA1 w.val])
              (by rw [T_next.restrictSub_pendingCount, hT_eq, C.plug_pendingCount, C.plug_pendingCount]
                  simp [PendingTree.pendingCount])
              (by rw [T_next.restrictSub_andSize]; omega)
              (by rw [T_next.restrictSub_promCount, hT_eq, C.plug_promCount, C.plug_promCount]
                  simp [PendingTree.promCount])
              (T_next.restrictSub_doneDegLe 0 ⊤ (C.plug_doneDegLe_replace (hT_eq ▸ hdone) trivial))
              (T_next.restrictSub_pendingGood 0 ⊤ (C.plug_pendingGood_replace (hT_eq ▸ hpg) trivial))
              (T_next.restrictSub_deferredGood 0 ⊤ (C.plug_deferredGood_replace (hT_eq ▸ hdg) (le_of_lt hB_lt)))
              (T_next.restrictSub_allPendingSmall 0 ⊤ (C.plug_allPendingSmall_replace (hT_eq ▸ haps) trivial))
              (by rw [T_next.restrictSub_pendingSum]
                  have hps1 : T_next.pendingSum + s₀ = T.pendingSum := by
                    rw [hT_eq, C.plug_pendingSum, C.plug_pendingSum]; simp [PendingTree.pendingSum]
                  omega)
              (by rw [T_next.restrictSub_deferredS0Sum]
                  have hd1 : T_next.deferredS0Sum = T.deferredS0Sum + s₀ := by
                    rw [hT_eq, C.plug_deferredS0Sum, C.plug_deferredS0Sum]; simp [PendingTree.deferredS0Sum]
                  omega)
              (by simp only [Nat.cast_zero]; exact mul_nonneg (le_of_lt hμ_pos) (Nat.cast_nonneg _))
              (by simpa using hcB_le)
              (by rw [T_next.restrictSub_andSize]
                  have hnat : (F_sz - T.andSize) + (A.andSize + 1) = F_sz - T_next.andSize := by omega
                  have hr : ((F_sz - T.andSize : ℕ) : ℝ) + ((A.andSize + 1 : ℕ) : ℝ) =
                      ((F_sz - T_next.andSize : ℕ) : ℝ) := by exact_mod_cast hnat
                  have hθs : θ * (s₀ : ℝ) ≤ ((A.andSize + 1 : ℕ) : ℝ) := by
                    have hsum : (A.andSize : ℝ) + (B.andSize : ℝ) + 1 = (s₀ : ℝ) := by exact_mod_cast hs₀_eq
                    push_cast; linarith only [hB_lt, hsum]
                  push_cast; nlinarith only [hdrop_le, hr, hθs])
          · by_cases hB1 : ∀ u : U, B.eval u = 1
            · -- Dynamic Split (B ≡ 1): defer remnant `A` into `ℬ_split` at cost `0`!
              let T_next : PendingTree U := C.plug (.deferred s₀ A)
              have hsz_drop : T_next.andSize + (B.andSize + 1) = T.andSize := by
                rw [hT_eq, C.plug_andSize, C.plug_andSize]
                change C.ctxSize + A.andSize + (B.andSize + 1) = C.ctxSize + (A.andSize + B.andSize + 1)
                omega
              refine finish_step 0 ⊤ 0 (T_next.restrictSub 0 ⊤) S_int (S_spl + s₀) S_d0 (by simp)
                (fun w => by
                  rw [T_next.restrictSub_eval, zero_add, hT_eq]
                  refine C.plug_eval_congr ?_
                  simp [PendingTree.eval, PendingTree.toFormula, SharedMultFormula.eval, hB1 w.val])
                (by rw [T_next.restrictSub_pendingCount, hT_eq, C.plug_pendingCount, C.plug_pendingCount]
                    simp [PendingTree.pendingCount])
                (by rw [T_next.restrictSub_andSize]; omega)
                (by rw [T_next.restrictSub_promCount, hT_eq, C.plug_promCount, C.plug_promCount]
                    simp [PendingTree.promCount])
                (T_next.restrictSub_doneDegLe 0 ⊤ (C.plug_doneDegLe_replace (hT_eq ▸ hdone) trivial))
                (T_next.restrictSub_pendingGood 0 ⊤ (C.plug_pendingGood_replace (hT_eq ▸ hpg) trivial))
                (T_next.restrictSub_deferredGood 0 ⊤ (C.plug_deferredGood_replace (hT_eq ▸ hdg) (le_of_lt hA_lt)))
                (T_next.restrictSub_allPendingSmall 0 ⊤ (C.plug_allPendingSmall_replace (hT_eq ▸ haps) trivial))
                (by rw [T_next.restrictSub_pendingSum]
                    have hps1 : T_next.pendingSum + s₀ = T.pendingSum := by
                      rw [hT_eq, C.plug_pendingSum, C.plug_pendingSum]; simp [PendingTree.pendingSum]
                    omega)
                (by rw [T_next.restrictSub_deferredS0Sum]
                    have hd1 : T_next.deferredS0Sum = T.deferredS0Sum + s₀ := by
                      rw [hT_eq, C.plug_deferredS0Sum, C.plug_deferredS0Sum]; simp [PendingTree.deferredS0Sum]
                    omega)
                (by simp only [Nat.cast_zero]; exact mul_nonneg (le_of_lt hμ_pos) (Nat.cast_nonneg _))
                (by simpa using hcB_le)
                (by rw [T_next.restrictSub_andSize]
                    have hnat : (F_sz - T.andSize) + (B.andSize + 1) = F_sz - T_next.andSize := by omega
                    have hr : ((F_sz - T.andSize : ℕ) : ℝ) + ((B.andSize + 1 : ℕ) : ℝ) =
                        ((F_sz - T_next.andSize : ℕ) : ℝ) := by exact_mod_cast hnat
                    have hθs : θ * (s₀ : ℝ) ≤ ((B.andSize + 1 : ℕ) : ℝ) := by
                      have hsum : (A.andSize : ℝ) + (B.andSize : ℝ) + 1 = (s₀ : ℝ) := by exact_mod_cast hs₀_eq
                      push_cast; linarith only [hA_lt, hsum]
                    push_cast; nlinarith only [hdrop_le, hr, hθs])
            · -- Intact: neither `A` nor `B` is constant `0` or `1`! Kill `A * B ≡ 0` via Lemma 1.1!
              push Not at hA1 hB1
              have hA_has0 : ∃ u : U, A.eval u = 0 :=
                let ⟨u, hu⟩ := hA1; ⟨u, (f2_eq_zero_or_one _).resolve_right hu⟩
              have hB_has0 : ∃ u : U, B.eval u = 0 :=
                let ⟨u, hu⟩ := hB1; ⟨u, (f2_eq_zero_or_one _).resolve_right hu⟩
              obtain ⟨a_s, W_s, hdim_s, hAB0⟩ := andRooted_zero_forcing A B hA_has0 hB_has0
              set c_step : ℕ := (A.andSize + B.andSize + 1 + 1) / 2
              have hcstep_eq : c_step = (s₀ + 1) / 2 := by dsimp only [c_step]; rw [hs₀_eq]
              have hcstep_le : (c_step : ℝ) ≤ μ_bal * (s₀ : ℝ) := by
                rw [hcstep_eq]; exact nat_half_succ_le_mu_real hM₀ hM₀_le
              let T_zero : PendingTree U := C.plug (.done (.aff 0 0))
              let T_next : PendingTree W_s := T_zero.restrictSub a_s W_s
              have hsz_drop : T_next.andSize + s₀ = T.andSize := by
                rw [T_zero.restrictSub_andSize, hT_eq, C.plug_andSize, C.plug_andSize]
                change C.ctxSize + 0 + s₀ = C.ctxSize + (A.andSize + B.andSize + 1); omega
              refine finish_step a_s W_s c_step T_next (S_int + s₀) S_spl S_d0 hdim_s
                (fun w => by
                  rw [T_zero.restrictSub_eval, hT_eq]
                  refine C.plug_eval_congr ?_
                  simp only [PendingTree.eval, PendingTree.toFormula, SharedMultFormula.eval,
                    LinearMap.zero_apply, add_zero]
                  exact (hAB0 w).symm)
                (by rw [T_zero.restrictSub_pendingCount, hT_eq, C.plug_pendingCount, C.plug_pendingCount]
                    simp [PendingTree.pendingCount])
                (by omega)
                (by rw [T_zero.restrictSub_promCount, hT_eq, C.plug_promCount, C.plug_promCount]
                    simp [PendingTree.promCount])
                (T_zero.restrictSub_doneDegLe a_s W_s (C.plug_doneDegLe_replace (hT_eq ▸ hdone)
                  (IsSumOfAffineProducts.of_const _ 0)))
                (T_zero.restrictSub_pendingGood a_s W_s (C.plug_pendingGood_replace (hT_eq ▸ hpg) trivial))
                (T_zero.restrictSub_deferredGood a_s W_s (C.plug_deferredGood_replace (hT_eq ▸ hdg) trivial))
                (T_zero.restrictSub_allPendingSmall a_s W_s (C.plug_allPendingSmall_replace (hT_eq ▸ haps) trivial))
                (by rw [T_zero.restrictSub_pendingSum]
                    have hps1 : T_zero.pendingSum + s₀ = T.pendingSum := by
                      rw [hT_eq, C.plug_pendingSum, C.plug_pendingSum]; simp [PendingTree.pendingSum]
                    omega)
                (by rw [T_zero.restrictSub_deferredS0Sum]
                    have hd1 : T_zero.deferredS0Sum = T.deferredS0Sum := by
                      rw [hT_eq, C.plug_deferredS0Sum, C.plug_deferredS0Sum]; simp [PendingTree.deferredS0Sum]
                    omega)
                hcstep_le
                (by push_cast; linarith only [hcB_le, hcstep_le])
                (by have hnat : (F_sz - T.andSize) + s₀ = F_sz - T_next.andSize := by omega
                    have hr : ((F_sz - T.andSize : ℕ) : ℝ) + (s₀ : ℝ) = ((F_sz - T_next.andSize : ℕ) : ℝ) := by
                      exact_mod_cast hnat
                    push_cast; linarith only [hdrop_le, hr])

/-- **Phase 1 Loop + Checkpoint 1 Dispatch for Theorem 1 (`split_bypass_phase1_loop`):**
Executes Rule 0a/0b top-down promotion, Rule 1a unbalanced pruning, Active-Port Sink exit, and
dispatches Checkpoint 1 into Branch A / One-Shot Pre-Check / Branch B Split-Bypass Loop. -/
private lemma split_bypass_phase1_loop
    {r_k M₀ q₁ K_sz c₀ : ℕ} {α_k θ lam : ℝ}
    (hr_k : 1 ≤ r_k) (hM₀ : 2 ≤ M₀) (hq₁ : 1 ≤ q₁) (hc₀ : c₀ ≤ K_sz + 1)
    (hα_pos : 0 < α_k) (hθ_pos : 0 < θ)
    (hθ_lt_p : θ < 1 / 2 - 1 / (2 * (M₀ : ℝ)))
    (_hp_lam : 1 < (1 / 2 - 1 / (2 * (M₀ : ℝ))) * lam)
    (_hθ_lam : θ * lam < 1)
    (hcoeff : α_k * (1 - θ) * (1 / 2 - 1 / (2 * (M₀ : ℝ))) / θ < 1 / 2 + 1 / (2 * (M₀ : ℝ)))
    (hIH : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (G : SharedMultFormula V), (affDegCodim G.eval r_k : ℝ) ≤ α_k * (G.andSize : ℝ)) :
    let Δ : ℕ := K_sz + 1 - c₀
    let μ_bal : ℝ := 1 / 2 + 1 / (2 * (M₀ : ℝ))
    let p : ℝ := 1 - μ_bal
    let β₁ : ℝ := max (max (θ / (1 - θ)) (α_k * lam))
      (max (α_k * (1 - θ) / θ)
        (μ_bal * ((1 - θ * lam) / (p - θ)) + α_k * (1 - θ) * ((p * lam - 1) / (p - θ))))
    let γ₂ : ℝ := 2 * μ_bal / p
    let r_sb : ℕ := (RichFormula.M_sink q₁ + 1) * max M₀ r_k
    ∀ (m : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : RichFormula U) (c_U : ℕ),
      F.andSize + F.unmarkedCount ≤ m →
      F.andSize ≤ K_sz →
      F.NoFrozen →
      F.AllNonDeg →
      F.TopDown →
      F.ValidBounds K_sz →
      F.PromInvariant F.eval →
      (c_U : ℝ) ≤ θ * ((K_sz - F.andSize : ℕ) : ℝ) →
      ((K_sz - F.andSize : ℕ) : ℝ) - (c_U : ℝ) ≤ (Δ : ℝ) →
      (∀ c_zero : ℕ, HasConstRestriction F.eval 0 c_zero → c₀ ≤ c_U + c_zero) →
      (∃ c_add : ℕ, HasDegLtRestriction F.eval r_sb c_add ∧ ((c_U + c_add : ℕ) : ℝ) ≤ β₁ * (Δ : ℝ)) ∨
      (∃ (b : F2) (c_add : ℕ), HasConstRestriction F.eval b c_add ∧
        ((c_U + c_add : ℕ) : ℝ) ≤ γ₂ * (Δ : ℝ) + (1 / (q₁ : ℝ)) * (K_sz : ℝ) + 1) := by
  intro Δ μ_bal p β₁ γ₂ r_sb m
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (show 0 < M₀ by omega)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (show 0 < q₁ by omega)
  have hp_eq : p = 1 / 2 - 1 / (2 * (M₀ : ℝ)) := by dsimp only [p, μ_bal]; ring
  have hp_pos : 0 < p := by linarith only [hθ_pos, hθ_lt_p, hp_eq]
  have hp_lt_half : p < 1 / 2 := by
    have : 0 < 1 / (2 * (M₀ : ℝ)) := by positivity
    linarith only [hp_eq, this]
  have hθ_lt_half : θ < 1 / 2 := by linarith only [hθ_lt_p, hp_eq, hp_lt_half]
  have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ_lt_half]
  have hμ_gt_half : 1 / 2 < μ_bal := by
    have : 0 < 1 / (2 * (M₀ : ℝ)) := by positivity
    dsimp only [μ_bal]; linarith
  have hγ₁_lt1 : θ / (1 - θ) < 1 := (div_lt_one h1mθ_pos).mpr (by linarith only [hθ_lt_half])
  have hγ₁_le_β₁ : θ / (1 - θ) ≤ β₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hγ₂_gt2 : 2 < γ₂ := by
    dsimp only [γ₂]
    have h1 : 2 * p < 2 * μ_bal := by linarith only [hp_lt_half, hμ_gt_half]
    exact (lt_div_iff₀ hp_pos).mpr h1
  have hγ₁_le_γ₂ : θ / (1 - θ) ≤ γ₂ := by linarith only [hγ₁_lt1, hγ₂_gt2]
  have hΔ_real : (Δ : ℝ) = (K_sz : ℝ) + 1 - (c₀ : ℝ) := by
    have : Δ + c₀ = K_sz + 1 := Nat.sub_add_cancel hc₀
    have hq : (Δ : ℝ) + (c₀ : ℝ) = (K_sz : ℝ) + 1 := by exact_mod_cast this
    linarith
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U _ _ _ F c_U hm hF_sz hF_nf hF_nd hF_td hF_vb hF_g1 hcU_θ hSsave_le hc₀_le
    set S_save : ℝ := ((K_sz - F.andSize : ℕ) : ℝ) - (c_U : ℝ)
    set Δ_rem : ℝ := (Δ : ℝ) - S_save
    have hΔ_rem_nn : 0 ≤ Δ_rem := by dsimp only [Δ_rem]; linarith only [hSsave_le]
    have hcU_γ₁ : (c_U : ℝ) ≤ (θ / (1 - θ)) * S_save := by
      have h1 : (1 - θ) * (c_U : ℝ) ≤ θ * S_save := by
        dsimp only [S_save]; linarith only [hcU_θ]
      rw [div_mul_eq_mul_div, le_div_iff₀ h1mθ_pos]
      linarith only [h1]
    have hSsave_nn : 0 ≤ S_save := by
      have hcU_nn : (0 : ℝ) ≤ (c_U : ℝ) := Nat.cast_nonneg _
      have h1 : (1 - θ) * (c_U : ℝ) ≤ θ * S_save := by dsimp only [S_save]; linarith only [hcU_θ]
      nlinarith only [h1, h1mθ_pos, hcU_nn, hθ_pos]
    -- Check Active-Port Sink threshold `M_sink q₁ ≤ F.promCount`!
    by_cases hSink : RichFormula.M_sink q₁ ≤ F.promCount
    · right
      obtain ⟨C_star, hC_sz, hC_nc, hC_one⟩ :=
        F.exists_small_active_port hq₁ hSink hF_sz hF_td hF_vb hF_nd hF_g1
      obtain ⟨a₂, W₂, hdim₂, hC0⟩ := shared_formula_hasConstRestriction C_star.toFormula hC_nc.1
      have hF1 : ∀ w : W₂, F.eval (a₂ + w.val) = 1 := by
        intro w; by_contra hne1
        have h0 : F.eval (a₂ + w.val) = 0 := (f2_eq_zero_or_one _).resolve_right hne1
        have h1 : C_star.eval (a₂ + w.val) = 1 := hC_one (a₂ + w.val) h0
        have h0' : C_star.eval (a₂ + w.val) = 0 := hC0 w
        rw [h0'] at h1; exact absurd h1 (by decide)
      refine ⟨1, C_star.andSize + 1, ⟨a₂, W₂, hdim₂, hF1⟩, ?_⟩
      have hC_r : (C_star.andSize : ℝ) ≤ (1 / (q₁ : ℝ)) * (K_sz : ℝ) := by
        have h1 : (q₁ : ℝ) * (C_star.andSize : ℝ) ≤ (K_sz : ℝ) := by exact_mod_cast hC_sz
        rw [one_div_mul_eq_div, le_div_iff₀ hq₁_pos]; linarith only [h1]
      have hcU_le_γ₂ : (c_U : ℝ) ≤ γ₂ * (Δ : ℝ) := by
        have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
        nlinarith only [hcU_γ₁, hSsave_le, hSsave_nn, hγ₁_le_γ₂, hγ₂_gt2, hΔ_nn]
      push_cast; linarith only [hcU_le_γ₂, hC_r]
    · push Not at hSink
      rcases F.exists_highest_phase1_work_or_balanced M₀ θ Δ_rem with
        hBal | ⟨C, A, B, hpo, hF_eq, hP_big, hWork⟩
      · -- **Checkpoint 1 reached!** Convert `F` to `PendingTree` and split Branch A vs Branch B!
        let T₀ : PendingTree U := F.toPendingTree M₀
        have hT₀_eval : T₀.eval = F.eval := funext (F.toPendingTree_eval M₀)
        have hT₀_sz : T₀.andSize = F.andSize := F.toPendingTree_andSize M₀
        have hT₀_prom : T₀.promCount = F.promCount := F.toPendingTree_promCount M₀ hF_td
        have hT₀_done : T₀.DoneDegLe (max M₀ r_k) :=
          F.toPendingTree_doneDegLe (by omega) (le_max_left M₀ r_k) hF_nf
        have hT₀_pg : T₀.PendingGood M₀ θ Δ_rem := F.toPendingTree_pendingGood hBal
        have hT₀_dg : T₀.DeferredGood θ := F.toPendingTree_deferredGood M₀ θ
        have hT₀_nd : T₀.PendingNonDeg := F.toPendingTree_pendingNonDeg M₀ hF_nd
        by_cases hBrA : (T₀.pendingSum : ℝ) ≤ lam * Δ_rem
        · -- **Branch A (`S_bal ≤ lam * Δ₁`):** Apply `hIH` to all pending gates → Outcome 1!
          left
          obtain ⟨c_A, hdeg_A, hc_A⟩ :=
            PendingTree.reduce_all hr_k (le_max_right M₀ r_k) (le_of_lt hα_pos) hIH T₀.astSize T₀
              le_rfl hT₀_done hT₀_pg
          rw [F.toPendingTree_deferredSizeSum, add_zero] at hc_A
          rw [hT₀_eval] at hdeg_A
          have hdeg_rsb : HasDegLtRestriction F.eval r_sb c_A := by
            rcases hdeg_A with ⟨a, W, hdim, hdeg⟩
            refine ⟨a, W, hdim, hdeg.mono ?_⟩
            have hD_pos : 1 ≤ max M₀ r_k := le_trans hr_k (le_max_right _ _)
            have hmul : (T₀.promCount + 1) * max M₀ r_k ≤ RichFormula.M_sink q₁ * max M₀ r_k :=
              Nat.mul_le_mul_right _ (by omega)
            have hr_eq : (RichFormula.M_sink q₁ + 1) * max M₀ r_k =
                RichFormula.M_sink q₁ * max M₀ r_k + max M₀ r_k := by ring
            dsimp only [r_sb]; omega
          refine ⟨c_A, hdeg_rsb, ?_⟩
          have hαlam_le_β₁ : α_k * lam ≤ β₁ := le_trans (le_max_right _ _) (le_max_left _ _)
          have hΔ_eq : S_save + Δ_rem = (Δ : ℝ) := by dsimp only [Δ_rem]; ring
          push_cast
          nlinarith only [hcU_γ₁, hc_A, hBrA, hα_pos, hγ₁_le_β₁, hαlam_le_β₁, hSsave_nn, hΔ_rem_nn, hΔ_eq]
        · -- **Branch B (`S_bal > lam * Δ₁`):**
          push Not at hBrA
          rcases PendingCtx.exists_large_pending_or_all_small p Δ_rem T₀ with
            hAllSmall | ⟨Cp, s₀, Ap, Bp, hT₀_p, hLarge⟩
          · -- All pending gates satisfy `p * s₀ ≤ Δ₁` → run Split-Bypass Loop!
            have hc₀_T₀ : ∀ cz : ℕ, HasConstRestriction T₀.eval 0 cz → c₀ ≤ (c_U + 0) + cz := by
              intro cz hcz; rw [hT₀_eval] at hcz; simpa using hc₀_le cz hcz
            rcases split_bypass_branchB_loop (M_max₁ := RichFormula.M_sink q₁) hr_k hM₀ hc₀ hF_sz
                hα_pos hθ_pos hθ_lt_p _hp_lam _hθ_lam
                hcoeff hIH hBrA T₀.pendingCount T₀ 0 0 0 0 le_rfl (le_of_eq hT₀_sz)
                (by omega) hT₀_done hT₀_pg hT₀_dg hAllSmall (by simp)
                (F.toPendingTree_deferredS0Sum M₀) (by simp) (by simp)
                (by simp only [Nat.cast_zero, mul_zero, add_zero]; linarith only [hSsave_le])
                hc₀_T₀ with ⟨c_add, hdeg, hc⟩ | ⟨c_add, hconst, hc⟩
            · left
              rw [hT₀_eval] at hdeg
              simp only [Nat.zero_add] at hc
              refine ⟨c_add, hdeg, ?_⟩
              have hΔ_eq : S_save + Δ_rem = (Δ : ℝ) := by dsimp only [Δ_rem]; ring
              push_cast
              nlinarith only [hcU_γ₁, hc, hγ₁_le_β₁, hSsave_nn, hΔ_rem_nn, hΔ_eq]
            · right
              rw [hT₀_eval] at hconst
              simp only [Nat.zero_add] at hc
              refine ⟨1, c_add, hconst, ?_⟩
              have hΔ_eq : S_save + Δ_rem = (Δ : ℝ) := by dsimp only [Δ_rem]; ring
              have hterm : 0 ≤ (1 / (q₁ : ℝ)) * (K_sz : ℝ) + 1 := by positivity
              push_cast
              nlinarith only [hcU_γ₁, hc, hγ₁_le_γ₂, hSsave_nn, hΔ_rem_nn, hΔ_eq, hterm]
          · -- **One-Shot Pre-Check:** `p * s₀ > Δ₁` forces `F ≡ 1` in ONE kill at cost `≤ Δ₁ + 1`!
            right
            have hPg := Cp.plug_pendingGood_hole (hT₀_p ▸ hT₀_pg)
            have hPnd := Cp.plug_pendingNonDeg_hole (hT₀_p ▸ hT₀_nd)
            obtain ⟨a₁, W₁, hdim₁, hAB0⟩ := andRooted_zero_forcing Ap Bp hPnd.1.1 hPnd.2.1
            set c_one : ℕ := (Ap.andSize + Bp.andSize + 1 + 1) / 2
            have hcone_eq : c_one = (s₀ + 1) / 2 := by dsimp only [c_one]; rw [hPg.2.1]
            have hcone_μ : (c_one : ℝ) ≤ μ_bal * (s₀ : ℝ) := by
              rw [hcone_eq]; exact nat_half_succ_le_mu_real hM₀ hPg.1
            have hcone_Δ : (c_one : ℝ) ≤ Δ_rem + 1 := by
              have h2 : 2 * c_one ≤ s₀ + 1 := by rw [hcone_eq]; exact Nat.mul_div_le (s₀ + 1) 2
              have h2r : (2 : ℝ) * (c_one : ℝ) ≤ (s₀ : ℝ) + 1 := by exact_mod_cast h2
              have hs_eq : (Ap.andSize : ℝ) + (Bp.andSize : ℝ) + 1 = (s₀ : ℝ) := by exact_mod_cast hPg.2.1
              linarith only [h2r, hs_eq, hPg.2.2.1, hPg.2.2.2.1]
            have hall1 : ∀ w : W₁, F.eval (a₁ + w.val) = 1 := by
              intro w; by_contra hne1
              have h0 : F.eval (a₁ + w.val) = 0 := (f2_eq_zero_or_one _).resolve_right hne1
              let T_zero : PendingTree W₁ := (Cp.plug (.done (.aff 0 0))).restrictSub a₁ W₁
              have hTz_eval : ∀ u : W₁, T_zero.eval u = F.eval (a₁ + u.val) := fun u => by
                rw [PendingTree.restrictSub_eval, ← hT₀_eval, hT₀_p]
                refine Cp.plug_eval_congr ?_
                simp only [PendingTree.eval, PendingTree.toFormula, SharedMultFormula.eval,
                  LinearMap.zero_apply, add_zero]
                exact (hAB0 u).symm
              have hTz_sz : T_zero.andSize + s₀ = F.andSize := by
                rw [PendingTree.restrictSub_andSize, ← hT₀_sz, hT₀_p, Cp.plug_andSize, Cp.plug_andSize]
                change Cp.ctxSize + 0 + s₀ = Cp.ctxSize + (Ap.andSize + Bp.andSize + 1)
                have := hPg.2.1; omega
              have hcz_sub : HasConstRestriction (fun u : W₁ => F.eval (a₁ + u.val)) 0 (T_zero.andSize + 1) := by
                have h : HasConstRestriction T_zero.eval 0 (T_zero.andSize + 1) :=
                  shared_formula_hasConstRestriction T_zero.toFormula ⟨w, (hTz_eval w).trans h0⟩
                rwa [funext hTz_eval] at h
              have hc₀_bd := hc₀_le (c_one + (T_zero.andSize + 1))
                (hasConstRestriction_trans_subspace a₁ W₁ hdim₁ hcz_sub)
              have hc₀_r : (c₀ : ℝ) ≤ (c_U : ℝ) + (c_one : ℝ) + (T_zero.andSize : ℝ) + 1 := by
                have : (c₀ : ℝ) ≤ ((c_U + (c_one + (T_zero.andSize + 1)) : ℕ) : ℝ) := by exact_mod_cast hc₀_bd
                push_cast at this; linarith
              have hKF : ((K_sz - F.andSize : ℕ) : ℝ) = (K_sz : ℝ) - (F.andSize : ℝ) := Nat.cast_sub hF_sz
              have hTsz_r : (T_zero.andSize : ℝ) + (s₀ : ℝ) = (F.andSize : ℝ) := by exact_mod_cast hTz_sz
              have hp_def : p * (s₀ : ℝ) = (s₀ : ℝ) - μ_bal * (s₀ : ℝ) := by dsimp only [p]; ring
              linarith only [hLarge, hcone_μ, hp_def, hc₀_r, hΔ_real, hKF, hTsz_r]
            refine ⟨1, c_one, ⟨a₁, W₁, hdim₁, hall1⟩, ?_⟩
            have hΔ_eq : S_save + Δ_rem = (Δ : ℝ) := by dsimp only [Δ_rem]; ring
            have hterm : 0 ≤ (1 / (q₁ : ℝ)) * (K_sz : ℝ) := by positivity
            push_cast
            nlinarith only [hcU_γ₁, hcone_Δ, hγ₁_lt1, hγ₂_gt2, hSsave_nn, hΔ_rem_nn, hΔ_eq, hterm]
      · -- **Phase 1 Work** on highest unmarked gate `P = .mul .none A B` (`M₀ ≤ P.andSize`)!
        set P : RichFormula U := .mul .none A B
        have hP_nd : P.AllNonDeg := C.plug_allNonDeg_hole (hF_eq ▸ hF_nd)
        have hP_td : P.TopDown := C.plug_topDown_hole hpo (hF_eq ▸ hF_td)
        -- Key pruning deduction: `s(other) > Δ_rem → child(u) = 1` on `F⁻¹(0)`!
        have hA_one_of_B_gt : Δ_rem < (B.andSize : ℝ) → ∀ u : U, F.eval u = 0 → A.eval u = 1 := by
          intro hBgt u hu0
          by_contra hAne1
          have hA0 : A.eval u = 0 := (f2_eq_zero_or_one _).resolve_right hAne1
          obtain ⟨W_u, hdim_u, hconst_u⟩ := shared_formula_activePrune_const F.toFormula u
          have hc₀_u := hc₀_le (activePruneSize F.toFormula u + 1)
            ⟨u, W_u, hdim_u, fun w => (hconst_u w).trans hu0⟩
          have hc₀_ur : (c₀ : ℝ) ≤ (c_U : ℝ) + (activePruneSize F.toFormula u : ℝ) + 1 := by
            have : (c₀ : ℝ) ≤ ((c_U + (activePruneSize F.toFormula u + 1) : ℕ) : ℝ) := by exact_mod_cast hc₀_u
            push_cast at this; linarith
          have hKF : ((K_sz - F.andSize : ℕ) : ℝ) = (K_sz : ℝ) - (F.andSize : ℝ) := Nat.cast_sub hF_sz
          have hpr := (C.single_subtree_pruning_saving_rich .none A B u).1 hA0
          rw [← hF_eq] at hpr
          have hpr_r : (activePruneSize F.toFormula u : ℝ) + (B.andSize : ℝ) ≤ (F.andSize : ℝ) := by
            exact_mod_cast hpr
          linarith only [hBgt, hpr_r, hc₀_ur, hΔ_real, hKF]
        have hB_one_of_A_gt : Δ_rem < (A.andSize : ℝ) → ∀ u : U, F.eval u = 0 → B.eval u = 1 := by
          intro hAgt u hu0
          by_contra hBne1
          have hB0 : B.eval u = 0 := (f2_eq_zero_or_one _).resolve_right hBne1
          obtain ⟨W_u, hdim_u, hconst_u⟩ := shared_formula_activePrune_const F.toFormula u
          have hc₀_u := hc₀_le (activePruneSize F.toFormula u + 1)
            ⟨u, W_u, hdim_u, fun w => (hconst_u w).trans hu0⟩
          have hc₀_ur : (c₀ : ℝ) ≤ (c_U : ℝ) + (activePruneSize F.toFormula u : ℝ) + 1 := by
            have : (c₀ : ℝ) ≤ ((c_U + (activePruneSize F.toFormula u + 1) : ℕ) : ℝ) := by exact_mod_cast hc₀_u
            push_cast at this; linarith
          have hKF : ((K_sz - F.andSize : ℕ) : ℝ) = (K_sz : ℝ) - (F.andSize : ℝ) := Nat.cast_sub hF_sz
          have hpr := (C.single_subtree_pruning_saving_rich .none A B u).2 hB0
          rw [← hF_eq] at hpr
          have hpr_r : (activePruneSize F.toFormula u : ℝ) + (A.andSize : ℝ) ≤ (F.andSize : ℝ) := by
            exact_mod_cast hpr
          linarith only [hAgt, hpr_r, hc₀_ur, hΔ_real, hKF]
        -- Helper to execute promotion of `P` to `tag` (`tag ≠ .none`)!
        have promote_P : ∀ (tag : PromTag), tag ≠ .none →
            (RichFormula.mul tag A B).ValidBounds (C.holeBound K_sz) →
            (RichFormula.mul tag A B).PromInvariant F.eval →
            (∃ c_add : ℕ, HasDegLtRestriction F.eval r_sb c_add ∧ ((c_U + c_add : ℕ) : ℝ) ≤ β₁ * (Δ : ℝ)) ∨
            (∃ (b : F2) (c_add : ℕ), HasConstRestriction F.eval b c_add ∧
              ((c_U + c_add : ℕ) : ℝ) ≤ γ₂ * (Δ : ℝ) + (1 / (q₁ : ℝ)) * (K_sz : ℝ) + 1) := by
          intro tag htag_ne hvb_tag hg1_tag
          let F_next : RichFormula U := C.plug (.mul tag A B)
          have hFn_eval : F_next.eval = F.eval :=
            funext fun x => by rw [hF_eq]; exact C.plug_eval_congr rfl
          have hFn_sz : F_next.andSize = F.andSize := by
            rw [hF_eq, C.plug_andSize, C.plug_andSize]; rfl
          have hFn_unm : F_next.unmarkedCount + 1 = F.unmarkedCount := by
            rw [hF_eq, C.plug_unmarkedCount, C.plug_unmarkedCount]
            cases tag with
            | none => exact absurd rfl htag_ne
            | _ => simp only [P, RichFormula.unmarkedCount]; omega
          have hFn_nf : F_next.NoFrozen :=
            C.plug_noFrozen_replace (hF_eq ▸ hF_nf) (by
              have h1 : P.NoFrozen := by
                have aux : ∀ (Ctx : RichCtx U) (H : RichFormula U), (Ctx.plug H).NoFrozen → H.NoFrozen := by
                  intro Ctx H; induction Ctx with
                  | hole => exact id
                  | xorL _ _ ih => exact fun h => ih h.1
                  | xorR _ _ ih => exact fun h => ih h.2
                  | mulL _ _ _ ih => exact fun h => ih h.1
                  | mulR _ _ _ ih => exact fun h => ih h.2
                exact aux C P (hF_eq ▸ hF_nf)
              exact h1)
          have hFn_td : F_next.TopDown := by
            refine C.plug_topDown_replace hpo (hF_eq ▸ hF_td) ?_
            have hAtd : A.TopDown := RichFormula.topDown_of_prom_frozen_zero hP_td.1 hP_td.2.2.1
            have hBtd : B.TopDown := RichFormula.topDown_of_prom_frozen_zero hP_td.2.1 hP_td.2.2.2
            cases tag with
            | none => exact absurd rfl htag_ne
            | _ => exact ⟨hAtd, hBtd⟩
          have hFn_vb : F_next.ValidBounds K_sz := by
            have hvb' : (C.plug P).ValidBounds K_sz := hF_eq ▸ hF_vb
            exact C.plug_validBounds_replace hpo hvb' le_rfl hvb_tag
          have hFn_g1 : F_next.PromInvariant F_next.eval := by
            rw [hFn_eval]
            have hg1' : (C.plug P).PromInvariant F.eval := by rwa [← hF_eq]
            exact C.plug_promInvariant_replace hg1' hg1_tag (fun _ _ => rfl)
          have hres := ih (F_next.andSize + F_next.unmarkedCount) (by omega) F_next c_U le_rfl
            (by omega) hFn_nf (C.plug_allNonDeg_retag (hF_eq ▸ hF_nd)) hFn_td hFn_vb hFn_g1
            (by rw [hFn_sz]; exact hcU_θ) (by rw [hFn_sz]; exact hSsave_le)
            (fun cz hcz => hc₀_le cz (hFn_eval ▸ hcz))
          rwa [hFn_eval] at hres
        have hP_hb : P.andSize ≤ C.holeBound K_sz :=
          C.plug_andSize_le_holeBound hpo (hF_eq ▸ hF_vb) (hF_eq ▸ hF_sz)
        have hP_g1 : P.PromInvariant F.eval := C.plug_promInvariant_hole (hF_eq ▸ hF_g1)
        by_cases hRule0a : Δ_rem < (min A.andSize B.andSize : ℝ)
        · -- **Rule 0a:** Both `A.andSize > Δ_rem` and `B.andSize > Δ_rem` → promote to `.full`!
          have hA_gt : Δ_rem < (A.andSize : ℝ) :=
            lt_of_lt_of_le hRule0a (by exact_mod_cast min_le_left A.andSize B.andSize)
          have hB_gt : Δ_rem < (B.andSize : ℝ) :=
            lt_of_lt_of_le hRule0a (by exact_mod_cast min_le_right A.andSize B.andSize)
          refine promote_P .full (by decide)
            ⟨RichFormula.validBounds_of_promCount_zero hP_td.1,
             RichFormula.validBounds_of_promCount_zero hP_td.2.1⟩
            ⟨fun u hu => ⟨hA_one_of_B_gt hB_gt u hu, hB_one_of_A_gt hA_gt u hu⟩, hP_g1.1, hP_g1.2⟩
        · by_cases hRule0b : Δ_rem < (max A.andSize B.andSize : ℝ)
          · -- **Rule 0b:** Larger child `> Δ_rem` → promote to `.halfL` or `.halfR`!
            by_cases hAB : A.andSize ≤ B.andSize
            · have hB_gt : Δ_rem < (B.andSize : ℝ) := by
                have hm : max (A.andSize : ℝ) (B.andSize : ℝ) = (B.andSize : ℝ) :=
                  max_eq_right (Nat.cast_le.mpr hAB)
                rwa [hm] at hRule0b
              refine promote_P (.halfL A.andSize) (fun h => by cases h)
                ⟨le_rfl, by simp only [P, RichFormula.andSize_mul] at hP_hb; omega,
                 RichFormula.validBounds_of_promCount_zero hP_td.1,
                 RichFormula.validBounds_of_promCount_zero hP_td.2.1⟩
                ⟨hA_one_of_B_gt hB_gt, hP_g1.1, hP_g1.2⟩
            · have hBA : B.andSize ≤ A.andSize := le_of_not_ge hAB
              have hA_gt : Δ_rem < (A.andSize : ℝ) := by
                have hm : max (A.andSize : ℝ) (B.andSize : ℝ) = (A.andSize : ℝ) :=
                  max_eq_left (Nat.cast_le.mpr hBA)
                rwa [hm] at hRule0b
              refine promote_P (.halfR B.andSize) (fun h => by cases h)
                ⟨le_rfl, by simp only [P, RichFormula.andSize_mul] at hP_hb; omega,
                 RichFormula.validBounds_of_promCount_zero hP_td.1,
                 RichFormula.validBounds_of_promCount_zero hP_td.2.1⟩
                ⟨hB_one_of_A_gt hA_gt, hP_g1.1, hP_g1.2⟩
          · -- **Rule 1a:** Both children `≤ Δ_rem` AND `min + 1 ≤ θ * s(P)`!
            have hA_le : (A.andSize : ℝ) ≤ Δ_rem := by
              have h := le_of_not_gt hRule0b
              exact le_trans (by exact_mod_cast le_max_left A.andSize B.andSize) h
            have hB_le : (B.andSize : ℝ) ≤ Δ_rem := by
              have h := le_of_not_gt hRule0b
              exact le_trans (by exact_mod_cast le_max_right A.andSize B.andSize) h
            have hRule1 : ((min A.andSize B.andSize + 1 : ℕ) : ℝ) ≤ θ * (P.andSize : ℝ) := by
              rcases hWork with h1 | h2 | h3
              · exact absurd h1 (not_lt.mpr hA_le)
              · exact absurd h2 (not_lt.mpr hB_le)
              · exact h3
            set c₁ : ℕ := min A.andSize B.andSize + 1
            have hc₁_le_γ₁Δ : (c₁ : ℝ) ≤ (θ / (1 - θ)) * Δ_rem := by
              have hmax_le : (max A.andSize B.andSize : ℝ) ≤ Δ_rem := le_of_not_gt hRule0b
              have hsum : (min A.andSize B.andSize : ℝ) + (max A.andSize B.andSize : ℝ) + 1 = (P.andSize : ℝ) := by
                have hnat : min A.andSize B.andSize + max A.andSize B.andSize + 1 = P.andSize := by
                  simp only [P, RichFormula.andSize_mul]; omega
                exact_mod_cast hnat
              have h1 : (1 - θ) * (c₁ : ℝ) ≤ θ * (max A.andSize B.andSize : ℝ) := by
                have hRule1' : (min A.andSize B.andSize : ℝ) + 1 ≤ θ * (P.andSize : ℝ) := by
                  simpa [c₁] using hRule1
                rw [← hsum] at hRule1'
                dsimp only [c₁]; push_cast; linarith only [hRule1']
              rw [div_mul_eq_mul_div, le_div_iff₀ h1mθ_pos]
              nlinarith only [h1, hmax_le, hθ_pos]
            -- Kill the smaller child of `P` at codimension `c₁`!
            have hKillP : HasConstRestriction P.eval 0 c₁ := by
              by_cases hAB : A.andSize ≤ B.andSize
              · obtain ⟨a₁, W₁, hdim₁, hA0⟩ := shared_formula_hasConstRestriction A.toFormula hP_nd.1.1
                refine ⟨a₁, W₁, by dsimp only [c₁]; rw [min_eq_left hAB]; exact hdim₁, fun w => ?_⟩
                change A.toFormula.eval (a₁ + w.val) * B.toFormula.eval (a₁ + w.val) = 0
                rw [hA0 w, zero_mul]
              · obtain ⟨a₁, W₁, hdim₁, hB0⟩ := shared_formula_hasConstRestriction B.toFormula hP_nd.2.1.1
                refine ⟨a₁, W₁, by dsimp only [c₁]; rw [min_eq_right (le_of_not_ge hAB)]; exact hdim₁, fun w => ?_⟩
                change A.toFormula.eval (a₁ + w.val) * B.toFormula.eval (a₁ + w.val) = 0
                rw [hB0 w, mul_zero]
            rcases hKillP with ⟨a₁, W₁, hdim₁, hP0⟩
            let C₁ : RichCtx W₁ := C.restrictSub a₁ W₁
            let F_zero : RichFormula W₁ := C₁.plug (.aff 0 0)
            let F_next : RichFormula W₁ := F_zero.simplifyConst
            have hFsub_eq : F.restrictSub a₁ W₁ = C₁.plug (P.restrictSub a₁ W₁) := by
              rw [hF_eq, C.restrictSub_plug a₁ W₁ P]
            have hFz_eval : ∀ w : W₁, F_zero.eval w = F.eval (a₁ + w.val) := fun w => by
              rw [← F.restrictSub_eval a₁ W₁ w, hFsub_eq]
              refine C₁.plug_eval_congr ?_
              simp only [RichFormula.eval_aff, LinearMap.zero_apply, add_zero, RichFormula.restrictSub_eval]
              exact (hP0 w).symm
            have hFn_eval : ∀ w : W₁, F_next.eval w = F.eval (a₁ + w.val) := fun w =>
              (F_zero.simplifyConst_eval w).trans (hFz_eval w)
            have hFz_sz : F_zero.andSize + P.andSize = F.andSize := by
              have h1 : F_zero.andSize = (C.plug (.aff 0 0)).andSize := by
                have heq : F_zero = (C.plug (.aff 0 0)).restrictSub a₁ W₁ := C.restrictSub_plug a₁ W₁ (.aff 0 0)
                rw [heq, RichFormula.restrictSub_andSize]
              rw [h1, C.plug_andSize, hF_eq, C.plug_andSize, RichFormula.andSize_aff]; omega
            have hFn_sz_le : F_next.andSize + P.andSize ≤ F.andSize :=
              le_trans (Nat.add_le_add_right F_zero.simplifyConst_andSize_le _) (le_of_eq hFz_sz)
            have hFz_unm : F_zero.unmarkedCount ≤ F.unmarkedCount := by
              have h1 : F_zero.unmarkedCount = (C.plug (.aff 0 0)).unmarkedCount := by
                have heq : F_zero = (C.plug (.aff 0 0)).restrictSub a₁ W₁ := C.restrictSub_plug a₁ W₁ (.aff 0 0)
                rw [heq, RichFormula.restrictSub_unmarkedCount]
              rw [h1, C.plug_unmarkedCount, hF_eq, C.plug_unmarkedCount]
              simp only [RichFormula.unmarkedCount]; omega
            have hFn_lt : F_next.andSize + F_next.unmarkedCount < m := by
              have hsc : F_next.unmarkedCount ≤ F_zero.unmarkedCount := F_zero.simplifyConst_unmarkedCount_le
              have hP_pos : 1 ≤ P.andSize := by simp only [P, RichFormula.andSize_mul]; omega
              omega
            have hc₁_θ : ((c_U + c₁ : ℕ) : ℝ) ≤ θ * ((K_sz - F_next.andSize : ℕ) : ℝ) := by
              have hdiff : (K_sz - F.andSize) + P.andSize ≤ K_sz - F_next.andSize := by omega
              have hdiff_r : ((K_sz - F.andSize : ℕ) : ℝ) + (P.andSize : ℝ) ≤
                  ((K_sz - F_next.andSize : ℕ) : ℝ) := by exact_mod_cast hdiff
              push_cast; nlinarith only [hcU_θ, hRule1, hdiff_r, hθ_pos]
            have hc₀_next : ∀ cz : ℕ, HasConstRestriction F_next.eval 0 cz →
                c₀ ≤ (c_U + c₁) + cz := by
              intro cz hcz
              have hcz' : HasConstRestriction (fun w : W₁ => F.eval (a₁ + w.val)) 0 cz := by
                rwa [funext hFn_eval] at hcz
              have := hc₀_le (c₁ + cz) (hasConstRestriction_trans_subspace a₁ W₁ hdim₁ hcz'); omega
            -- Check if `S_save_next > Δ` (if so, `F_next ≡ 1` → Outcome 2 at cost `≤ γ₁ * Δ ≤ γ₂ * Δ`!)
            by_cases hOver : (Δ : ℝ) < ((K_sz - F_next.andSize : ℕ) : ℝ) - ((c_U + c₁ : ℕ) : ℝ)
            · right
              have hall1 : ∀ w : W₁, F.eval (a₁ + w.val) = 1 := by
                intro w; by_contra hne1
                have h0 : F_next.eval w = 0 := by
                  rw [hFn_eval w]; exact (f2_eq_zero_or_one _).resolve_right hne1
                have hc₀_u := hc₀_next (F_next.andSize + 1)
                  (shared_formula_hasConstRestriction F_next.toFormula ⟨w, h0⟩)
                have hc₀_ur : (c₀ : ℝ) ≤ ((c_U + c₁ : ℕ) : ℝ) + (F_next.andSize : ℝ) + 1 := by
                  have : (c₀ : ℝ) ≤ (((c_U + c₁) + (F_next.andSize + 1) : ℕ) : ℝ) := by exact_mod_cast hc₀_u
                  push_cast at this ⊢; linarith
                have hKF' : ((K_sz - F_next.andSize : ℕ) : ℝ) = (K_sz : ℝ) - (F_next.andSize : ℝ) :=
                  Nat.cast_sub (by omega)
                linarith only [hOver, hc₀_ur, hΔ_real, hKF']
              refine ⟨1, c₁, ⟨a₁, W₁, hdim₁, hall1⟩, ?_⟩
              have hΔ_eq : S_save + Δ_rem = (Δ : ℝ) := by dsimp only [Δ_rem]; ring
              have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
              have hterm : 0 ≤ (1 / (q₁ : ℝ)) * (K_sz : ℝ) + 1 := by positivity
              push_cast
              nlinarith only [hcU_γ₁, hc₁_le_γ₁Δ, hΔ_eq, hγ₁_le_γ₂, hΔ_nn, hterm]
            · -- Recurse on `F_next`!
              have hFz_nf : F_zero.NoFrozen :=
                C₁.plug_noFrozen_replace (hFsub_eq ▸ F.restrictSub_noFrozen a₁ W₁ hF_nf) trivial
              have hFz_td : F_zero.TopDown :=
                C₁.plug_topDown_replace (C.restrictSub_promOnly a₁ W₁ hpo)
                  (hFsub_eq ▸ F.restrictSub_topDown a₁ W₁ hF_td) trivial
              have hFz_vb : F_zero.ValidBounds K_sz :=
                C₁.plug_validBounds_replace (C.restrictSub_promOnly a₁ W₁ hpo)
                  (hFsub_eq ▸ F.restrictSub_validBounds a₁ W₁ hF_vb)
                  (by simp) trivial
              have hFz_g1 : F_zero.PromInvariant F_next.eval := by
                have h1 : (F.restrictSub a₁ W₁).PromInvariant F_next.eval := by
                  have hg := F.restrictSub_promInvariant a₁ W₁ hF_g1
                  have hev : (fun w : W₁ => F.eval (a₁ + w.val)) = F_next.eval :=
                    funext fun w => (hFn_eval w).symm
                  rwa [hev] at hg
                rw [hFsub_eq] at h1
                exact C₁.plug_promInvariant_replace h1 trivial fun w _ => by
                  simp only [RichFormula.restrictSub_eval, RichFormula.eval_aff,
                    LinearMap.zero_apply, add_zero]
                  exact hP0 w
              rcases ih (F_next.andSize + F_next.unmarkedCount) hFn_lt F_next (c_U + c₁) le_rfl
                  (by omega) (F_zero.simplifyConst_noFrozen hFz_nf) F_zero.simplifyConst_allNonDeg
                  (F_zero.simplifyConst_topDown hFz_td)
                  (F_zero.simplifyConst_validBounds hFz_td hFz_vb)
                  (F_zero.simplifyConst_promInvariant hFz_g1)
                  hc₁_θ (le_of_not_gt hOver) hc₀_next with ⟨c_add, hdeg, hc⟩ | ⟨b, c_add, hconst, hc⟩
              · left
                have hdeg' : HasDegLtRestriction (fun w : W₁ => F.eval (a₁ + w.val)) r_sb c_add := by
                  rwa [funext hFn_eval] at hdeg
                refine ⟨c₁ + c_add, hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hdeg', ?_⟩
                have heq : c_U + (c₁ + c_add) = c_U + c₁ + c_add := by omega
                rwa [heq]
              · right
                have hconst' : HasConstRestriction (fun w : W₁ => F.eval (a₁ + w.val)) b c_add := by
                  rwa [funext hFn_eval] at hconst
                refine ⟨b, c₁ + c_add, hasConstRestriction_trans_subspace a₁ W₁ hdim₁ hconst', ?_⟩
                have heq : c_U + (c₁ + c_add) = c_U + c₁ + c_add := by omega
                rwa [heq]

/-- **Theorem 1 (`split_bypass_outcome_lemma` — 100% Shared-Variable-Safe Split-Bypass Dichotomy):**
Given `∀ U G, (affDegCodim G.eval r_k : ℝ) ≤ α_k * G.andSize` and parameters `(M₀, q₁, θ, lam)`
satisfying `p > θ`, `p * lam > 1 > θ * lam`, `μ_bal > α_k * (1 - θ) * p / θ`, EVERY formula
`X : SharedMultFormula K` with `∃ p₀, X.eval p₀ = 0` (`X ≢ 1`, `Δ := X.andSize + 1 - c₀(X)`)
realizes one of two outcomes:
- **Outcome 1 (ZERO additive constant, ZERO `ε₁ K` error!):**
  `∃ c, HasDegLtRestriction X.eval r_sb c ∧ (c : ℝ) ≤ β₁ * Δ`, OR
- **Outcome 2 (Constant Collapse):**
  `∃ b c, HasConstRestriction X.eval b c ∧ (c : ℝ) ≤ γ₂ * Δ + (1 / q₁) * X.andSize + 1`. -/
theorem split_bypass_outcome_lemma
    {r_k M₀ q₁ : ℕ} {α_k θ lam : ℝ}
    (hr_k : 1 ≤ r_k) (hM₀ : 2 ≤ M₀) (hq₁ : 1 ≤ q₁)
    (hα_pos : 0 < α_k) (hθ_pos : 0 < θ)
    (hθ_lt_p : θ < 1 / 2 - 1 / (2 * (M₀ : ℝ)))
    (_hp_lam : 1 < (1 / 2 - 1 / (2 * (M₀ : ℝ))) * lam)
    (_hθ_lam : θ * lam < 1)
    (hcoeff : α_k * (1 - θ) * (1 / 2 - 1 / (2 * (M₀ : ℝ))) / θ < 1 / 2 + 1 / (2 * (M₀ : ℝ)))
    (hIH : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (G : SharedMultFormula V), (affDegCodim G.eval r_k : ℝ) ≤ α_k * (G.andSize : ℝ))
    {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (X : SharedMultFormula K) (hX0 : ∃ x₀ : K, X.eval x₀ = 0) :
    let Δ : ℕ := X.andSize + 1 - affConstCodim X.eval 0
    let μ_bal : ℝ := 1 / 2 + 1 / (2 * (M₀ : ℝ))
    let p : ℝ := 1 - μ_bal
    let β₁ : ℝ := max (max (θ / (1 - θ)) (α_k * lam))
      (max (α_k * (1 - θ) / θ)
        (μ_bal * ((1 - θ * lam) / (p - θ)) + α_k * (1 - θ) * ((p * lam - 1) / (p - θ))))
    let γ₂ : ℝ := 2 * μ_bal / p
    let r_sb : ℕ := (RichFormula.M_sink q₁ + 1) * max M₀ r_k
    (∃ c : ℕ, HasDegLtRestriction X.eval r_sb c ∧ (c : ℝ) ≤ β₁ * (Δ : ℝ)) ∨
    (∃ (b : F2) (c : ℕ), HasConstRestriction X.eval b c ∧
      (c : ℝ) ≤ γ₂ * (Δ : ℝ) + (1 / (q₁ : ℝ)) * (X.andSize : ℝ) + 1) := by
  set K_sz := X.andSize
  set c₀ := affConstCodim X.eval 0
  have hc₀_le : c₀ ≤ K_sz + 1 := affConstCodim_le_of_has (shared_formula_hasConstRestriction X hX0)
  let F₀ : RichFormula K := (RichFormula.ofShared X).simplifyConst
  have hF₀_eval : F₀.eval = X.eval := funext fun x => by
    rw [RichFormula.simplifyConst_eval]; simp
  have hF₀_sz : F₀.andSize ≤ K_sz :=
    le_trans (RichFormula.simplifyConst_andSize_le _) (by simp [K_sz])
  have hSsave_init : ((K_sz - F₀.andSize : ℕ) : ℝ) - (0 : ℕ) ≤ ((K_sz + 1 - c₀ : ℕ) : ℝ) := by
    rcases hX0 with ⟨x₀, hx₀⟩
    have hx₀' : F₀.toFormula.eval x₀ = 0 := by change F₀.eval x₀ = 0; rw [hF₀_eval]; exact hx₀
    have h1 : c₀ ≤ F₀.andSize + 1 :=
      affConstCodim_le_of_has (hF₀_eval ▸ shared_formula_hasConstRestriction F₀.toFormula ⟨x₀, hx₀'⟩)
    have hnat : K_sz - F₀.andSize ≤ K_sz + 1 - c₀ := by omega
    simp only [Nat.cast_zero, sub_zero]; exact_mod_cast hnat
  have hres := split_bypass_phase1_loop hr_k hM₀ hq₁ hc₀_le hα_pos hθ_pos hθ_lt_p _hp_lam _hθ_lam
    hcoeff hIH (F₀.andSize + F₀.unmarkedCount) F₀ 0 le_rfl hF₀_sz
    (RichFormula.simplifyConst_noFrozen (RichFormula.ofShared_noFrozen X))
    (RichFormula.simplifyConst_allNonDeg _)
    (RichFormula.simplifyConst_topDown (RichFormula.ofShared_topDown X))
    (RichFormula.simplifyConst_validBounds (RichFormula.ofShared_topDown X)
      (RichFormula.ofShared_validBounds K_sz X))
    (RichFormula.simplifyConst_promInvariant (RichFormula.ofShared_promInvariant _ X))
    (by simp only [Nat.cast_zero]; exact mul_nonneg (le_of_lt hθ_pos) (Nat.cast_nonneg _))
    hSsave_init
    (fun cz hcz => by rw [Nat.zero_add]; exact affConstCodim_le_of_has (hF₀_eval ▸ hcz))
  simp only [Nat.zero_add] at hres
  rwa [hF₀_eval] at hres

end Theorem1_SplitBypass

/-! ## Section 4: Theorem 2 — Super-Kill Dichotomy on Type-F Products (`super_kill_dichotomy_type_F`) -/

section Theorem2_SuperKillDichotomy

universe u

/-- Mutually exclusive outcomes of the **Super-Kill Dichotomy (Theorem 2)** on a Type-F product
`P = A · B` (`c₀(P) > μ₀ * t`):
- `freeze11` (`Comb (1, 1)`): pure freeze with `deg(P|_W) < r_cur` at cost `≤ β₀ * t`;
- `kill2a` (`Comb (2, *)`): `A`-elimination Super-Kill leaving `rem` with drop `> μ₀ * t` at cost `≤ c₂a * t`;
- `split12` (`Comb (1, 2)`): `B`-elimination + free `A`-freeze Super-Kill leaving frozen `frz` of
  size `< t / 2` and `deg < r_cur` at cost `≤ c₁₂ * t`. -/
inductive SuperKillOutcome (U : Type u) [AddCommGroup U] [Module F2 U]
    (A B : SharedMultFormula U) (r_cur : ℕ) (μ₀ β₀ c₂a c₁₂ : ℝ) : Prop
  | freeze11 (a : U) (W : Submodule F2 U) (c : ℕ)
      (hdim : Module.finrank F2 U ≤ Module.finrank F2 W + c)
      (hc : (c : ℝ) ≤ β₀ * ((A.andSize + B.andSize + 1 : ℕ) : ℝ))
      (hdeg : IsSumOfAffineProducts (r_cur - 1) (fun w : W => A.eval (a + w.val) * B.eval (a + w.val)))
  | kill2a (a : U) (W : Submodule F2 U) (c : ℕ) (rem : SharedMultFormula W)
      (hdim : Module.finrank F2 U ≤ Module.finrank F2 W + c)
      (hc : (c : ℝ) ≤ c₂a * ((A.andSize + B.andSize + 1 : ℕ) : ℝ))
      (hrem_le : rem.andSize ≤ A.andSize + B.andSize + 1)
      (hdrop : μ₀ * ((A.andSize + B.andSize + 1 : ℕ) : ℝ) <
        ((A.andSize + B.andSize + 1 - rem.andSize : ℕ) : ℝ))
      (heval : ∀ w : W, rem.eval w = A.eval (a + w.val) * B.eval (a + w.val))
  | split12 (a : U) (W : Submodule F2 U) (c : ℕ) (frz : SharedMultFormula W)
      (hdim : Module.finrank F2 U ≤ Module.finrank F2 W + c)
      (hc : (c : ℝ) ≤ c₁₂ * ((A.andSize + B.andSize + 1 : ℕ) : ℝ))
      (hfrz_lt : 2 * frz.andSize < A.andSize + B.andSize + 1)
      (hdeg : IsSumOfAffineProducts (r_cur - 1) frz.eval)
      (heval : ∀ w : W, frz.eval w = A.eval (a + w.val) * B.eval (a + w.val))

/-- **Theorem 2 (`super_kill_dichotomy_type_F`):**
Given any Split-Bypass oracle `hSB` at `(r_sb, q₁, β₁, γ₂)` (`β₁ > 0`, `γ₂ > 0`,
`γ₂ ≤ β₁ * (1 + γ₂)`), for EVERY non-degenerate Type-F product `P = A · B` of size `t ≥ M₁` with
`c₀(P) > μ₀ * t` (`0 < μ₀ < 1 / 2`, `ε_μ := 1 / 2 - μ₀`), applying `hSB` to the smaller factor and
(in Outcome 1) to the restricted larger factor yields `SuperKillOutcome` at `r_cur := 2 * r_sb - 1`
with exact finite-`t` rates `(β₀_fin, c₂a_fin, c₁₂_fin)`. -/
theorem super_kill_dichotomy_type_F
    {r_sb q₁ M₁ : ℕ} {β₁ γ₂ μ₀ : ℝ}
    (hr_sb : 2 ≤ r_sb) (hq₁ : 1 ≤ q₁) (hM₁ : 1 ≤ M₁)
    (hβ₁_pos : 0 < β₁) (hγ₂_pos : 0 < γ₂) (hmono : γ₂ ≤ β₁ * (1 + γ₂))
    (hμ₀_pos : 0 < μ₀) (hμ₀_lt : μ₀ < 1 / 2)
    (hSB : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (X : SharedMultFormula V), (∃ x₀ : V, X.eval x₀ = 0) →
      (∃ c : ℕ, HasDegLtRestriction X.eval r_sb c ∧
        (c : ℝ) ≤ β₁ * ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ)) ∨
      (∃ (b : F2) (c : ℕ), HasConstRestriction X.eval b c ∧
        (c : ℝ) ≤ γ₂ * ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) +
          (1 / (q₁ : ℝ)) * (X.andSize : ℝ) + 1))
    {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
    (A₀ B₀ : SharedMultFormula U)
    (hA₀_nc : NonConst A₀.eval) (hB₀_nc : NonConst B₀.eval)
    (ht_ge : M₁ ≤ A₀.andSize + B₀.andSize + 1)
    (hTypeF : μ₀ * ((A₀.andSize + B₀.andSize + 1 : ℕ) : ℝ) <
      (affConstCodim (SharedMultFormula.mul A₀ B₀).eval 0 : ℝ)) :
    let ε_μ : ℝ := 1 / 2 - μ₀
    let S₁₁ : ℝ := 2 * β₁ + β₁ ^ 2
    let β₀_fin : ℝ := S₁₁ * ε_μ + S₁₁ / (2 * (M₁ : ℝ))
    let c₂a_fin : ℝ := γ₂ * ε_μ + 1 / (2 * (q₁ : ℝ)) + (γ₂ + 2) / (2 * (M₁ : ℝ))
    let c₁₂_fin : ℝ := (β₁ + γ₂ * (1 + β₁)) * ε_μ + 1 / (q₁ : ℝ) +
      (β₁ + γ₂ * (2 + β₁) + 2) / (2 * (M₁ : ℝ))
    SuperKillOutcome U A₀ B₀ (2 * r_sb - 1) μ₀ β₀_fin c₂a_fin c₁₂_fin := by
  intro ε_μ S₁₁ β₀_fin c₂a_fin c₁₂_fin
  -- WLOG `A.andSize ≤ B.andSize`
  let A : SharedMultFormula U := if A₀.andSize ≤ B₀.andSize then A₀ else B₀
  let B : SharedMultFormula U := if A₀.andSize ≤ B₀.andSize then B₀ else A₀
  set t : ℕ := A₀.andSize + B₀.andSize + 1
  have hAB_le : A.andSize ≤ B.andSize := by dsimp only [A, B]; split_ifs <;> omega
  have hAB_sz : A.andSize + B.andSize + 1 = t := by dsimp only [A, B, t]; split_ifs <;> omega
  have hP_eval : ∀ u : U, A₀.eval u * B₀.eval u = A.eval u * B.eval u := fun u => by
    dsimp only [A, B]; split_ifs <;> ring
  have hA_nc : NonConst A.eval := by dsimp only [A]; split_ifs <;> assumption
  have hB_nc : NonConst B.eval := by dsimp only [B]; split_ifs <;> assumption
  have hTypeF' : μ₀ * (t : ℝ) < (affConstCodim (SharedMultFormula.mul A B).eval 0 : ℝ) := by
    have heq : (SharedMultFormula.mul A₀ B₀).eval = (SharedMultFormula.mul A B).eval :=
      funext hP_eval
    rwa [← heq]
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (show 0 < M₁ by omega)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (show 0 < q₁ by omega)
  have h1_le_tM : (1 : ℝ) ≤ (t : ℝ) / (M₁ : ℝ) := (one_le_div hM₁_pos).mpr (by exact_mod_cast ht_ge)
  have h2A_le : (2 : ℝ) * (A.andSize : ℝ) ≤ (t : ℝ) - 1 := by
    have : 2 * A.andSize + 1 ≤ t := by omega
    have h1 : (2 : ℝ) * (A.andSize : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast this
    linarith
  have hAB_sum : (A.andSize : ℝ) + (B.andSize : ℝ) = (t : ℝ) - 1 := by
    have : (A.andSize : ℝ) + (B.andSize : ℝ) + 1 = (t : ℝ) := by exact_mod_cast hAB_sz
    linarith
  have hc₀_A_ge : affConstCodim (SharedMultFormula.mul A B).eval 0 ≤ affConstCodim A.eval 0 :=
    affConstCodim_mul_le_left' A B hA_nc.1
  have hc₀_A_le : affConstCodim A.eval 0 ≤ A.andSize + 1 :=
    affConstCodim_le_of_has (shared_formula_hasConstRestriction A hA_nc.1)
  have hΔA_eq : ((A.andSize + 1 - affConstCodim A.eval 0 : ℕ) : ℝ) =
      (A.andSize : ℝ) + 1 - (affConstCodim A.eval 0 : ℝ) := by
    have h1 : (A.andSize + 1 - affConstCodim A.eval 0) + affConstCodim A.eval 0 = A.andSize + 1 :=
      Nat.sub_add_cancel hc₀_A_le
    have h1r : ((A.andSize + 1 - affConstCodim A.eval 0 : ℕ) : ℝ) + (affConstCodim A.eval 0 : ℝ) =
        (A.andSize : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hΔA_lt : ((A.andSize + 1 - affConstCodim A.eval 0 : ℕ) : ℝ) <
      (A.andSize : ℝ) - μ₀ * (t : ℝ) + 1 := by
    have h1 : μ₀ * (t : ℝ) < (affConstCodim A.eval 0 : ℝ) :=
      lt_of_lt_of_le hTypeF' (by exact_mod_cast hc₀_A_ge)
    linarith only [hΔA_eq, h1]
  -- Apply Split-Bypass `hSB` to `A`!
  rcases hSB U A hA_nc.1 with ⟨c_A, ⟨a₁, W₁, hdim₁, hA_deg⟩, hc_A⟩ | ⟨b_A, c_A, ⟨a₁, W₁, hdim₁, hA_const⟩, hc_A⟩
  · -- `A` ends in Outcome 1: `deg(A|_{a₁ + W₁}) < r_sb`, `c_A ≤ β₁ * Δ_A`!
    let B₁ : SharedMultFormula W₁ := B.restrictSub a₁ W₁
    have hB₁_sz : B₁.andSize = B.andSize := B.restrictSub_andSize a₁ W₁
    have hA_on_W₁ : IsSumOfAffineProducts (2 * r_sb - 1 - 1) (A.restrictSub a₁ W₁).eval := by
      have hfn : (A.restrictSub a₁ W₁).eval = fun w : W₁ => A.eval (a₁ + w.val) :=
        funext (A.restrictSub_eval a₁ W₁)
      rw [hfn]; exact hA_deg.mono (by omega)
    have hcA_ub : (c_A : ℝ) ≤ β₁ * ((A.andSize : ℝ) - μ₀ * (t : ℝ) + 1) := by
      nlinarith only [hc_A, hΔA_lt, hβ₁_pos]
    by_cases hB₁_has0 : ∃ w₀ : W₁, B₁.eval w₀ = 0
    · -- `B₁ ≢ 1`: apply `hSB` to `B₁`!
      have hc₀_B₁_ge : affConstCodim (SharedMultFormula.mul A B).eval 0 ≤ c_A + affConstCodim B₁.eval 0 := by
        obtain ⟨a₂, W₂, hdim₂, hB₂0⟩ := affConstCodim_spec hB₁_has0
        have hP₂0 : HasConstRestriction (fun w : W₁ => (SharedMultFormula.mul A B).eval (a₁ + w.val))
            0 (affConstCodim B₁.eval 0) := by
          refine ⟨a₂, W₂, hdim₂, fun w => ?_⟩
          have h1 : B.eval (a₁ + (a₂ + w.val).val) = 0 := by
            rw [← B.restrictSub_eval a₁ W₁ (a₂ + w.val)]; exact hB₂0 w
          change A.eval _ * B.eval _ = 0
          rw [h1, mul_zero]
        exact affConstCodim_le_of_has (hasConstRestriction_trans_subspace a₁ W₁ hdim₁ hP₂0)
      have hc₀_B₁_le : affConstCodim B₁.eval 0 ≤ B₁.andSize + 1 :=
        affConstCodim_le_of_has (shared_formula_hasConstRestriction B₁ hB₁_has0)
      have hΔB_eq : ((B₁.andSize + 1 - affConstCodim B₁.eval 0 : ℕ) : ℝ) =
          (B.andSize : ℝ) + 1 - (affConstCodim B₁.eval 0 : ℝ) := by
        have h1 : (B₁.andSize + 1 - affConstCodim B₁.eval 0) + affConstCodim B₁.eval 0 = B₁.andSize + 1 :=
          Nat.sub_add_cancel hc₀_B₁_le
        have h1r : ((B₁.andSize + 1 - affConstCodim B₁.eval 0 : ℕ) : ℝ) + (affConstCodim B₁.eval 0 : ℝ) =
            (B₁.andSize : ℝ) + 1 := by exact_mod_cast h1
        have hBr : (B₁.andSize : ℝ) = (B.andSize : ℝ) := by exact_mod_cast hB₁_sz
        linarith only [h1r, hBr]
      have hΔB_lt : ((B₁.andSize + 1 - affConstCodim B₁.eval 0 : ℕ) : ℝ) <
          (B.andSize : ℝ) - μ₀ * (t : ℝ) + (c_A : ℝ) + 1 := by
        have h1 : μ₀ * (t : ℝ) < (c_A : ℝ) + (affConstCodim B₁.eval 0 : ℝ) := by
          have h2 : (affConstCodim (SharedMultFormula.mul A B).eval 0 : ℝ) ≤
              (c_A : ℝ) + (affConstCodim B₁.eval 0 : ℝ) := by exact_mod_cast hc₀_B₁_ge
          linarith only [hTypeF', h2]
        linarith only [hΔB_eq, h1]
      rcases hSB W₁ B₁ hB₁_has0 with ⟨c_B, ⟨a₂, W₂, hdim₂, hB_deg⟩, hc_B⟩ | ⟨b_B, c_B, ⟨a₂, W₂, hdim₂, hB_const⟩, hc_B⟩
      · -- **`Comb (1, 1)` — Pure Freeze!**
        let W : Submodule F2 U := W₂.map W₁.subtype
        let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
        have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ := Submodule.finrank_map_subtype_eq W₁ W₂
        refine SuperKillOutcome.freeze11 (a₁ + a₂.val) W (c_A + c_B) (by omega) ?_ ?_
        · have hcB_ub : (c_B : ℝ) ≤ β₁ * ((B.andSize : ℝ) - μ₀ * (t : ℝ) + (c_A : ℝ) + 1) := by
            nlinarith only [hc_B, hΔB_lt, hβ₁_pos]
          have hS11_pos : 0 < S₁₁ := by dsimp only [S₁₁]; positivity
          have h1 : ((c_A + c_B : ℕ) : ℝ) ≤ S₁₁ * ε_μ * (t : ℝ) + S₁₁ / 2 := by
            push_cast
            have hstep1 : (c_A : ℝ) + (c_B : ℝ) ≤ (1 + β₁) * (c_A : ℝ) + β₁ * ((B.andSize : ℝ) - μ₀ * (t : ℝ) + 1) := by
              linarith only [hcB_ub]
            have hstep2 : (1 + β₁) * (c_A : ℝ) ≤ β₁ * (1 + β₁) * ((A.andSize : ℝ) - μ₀ * (t : ℝ) + 1) := by
              nlinarith only [hcA_ub, hβ₁_pos]
            have hβsq_nn : 0 ≤ β₁ ^ 2 := sq_nonneg β₁
            have hid : β₁ * (1 + β₁) * ((A.andSize : ℝ) - μ₀ * (t : ℝ) + 1) +
                β₁ * ((B.andSize : ℝ) - μ₀ * (t : ℝ) + 1) =
                β₁ * ((A.andSize : ℝ) + (B.andSize : ℝ) - 2 * μ₀ * (t : ℝ) + 2) +
                β₁ ^ 2 * ((A.andSize : ℝ) - μ₀ * (t : ℝ) + 1) := by ring
            have hid2 : β₁ * ((t : ℝ) - 1 - 2 * μ₀ * (t : ℝ) + 2) +
                β₁ ^ 2 * (((t : ℝ) - 1) / 2 - μ₀ * (t : ℝ) + 1) =
                S₁₁ * ε_μ * (t : ℝ) + S₁₁ / 2 := by dsimp only [S₁₁, ε_μ]; ring
            rw [hAB_sum] at hid
            nlinarith only [hstep1, hstep2, hid, hid2, h2A_le, hβsq_nn]
          have h2 : S₁₁ / 2 ≤ (S₁₁ / (2 * (M₁ : ℝ))) * (t : ℝ) := by
            have := mul_le_mul_of_nonneg_left h1_le_tM (by linarith : (0 : ℝ) ≤ S₁₁ / 2)
            have hrhs : S₁₁ / 2 * ((t : ℝ) / (M₁ : ℝ)) = (S₁₁ / (2 * (M₁ : ℝ))) * (t : ℝ) := by field_simp
            linarith only [this, hrhs]
          have hβ₀_eq : β₀_fin * (t : ℝ) = S₁₁ * ε_μ * (t : ℝ) + (S₁₁ / (2 * (M₁ : ℝ))) * (t : ℝ) := by
            dsimp only [β₀_fin]; ring
          linarith only [h1, h2, hβ₀_eq]
        · let ιW : W →ₗ[F2] W₁ := W₂.subtype.comp e.symm.toLinearMap
          have hA_W : IsSumOfAffineProducts (r_sb - 1) (fun w : W => A.eval (a₁ + a₂.val + w.val)) := by
            have hfn : (fun w : W => A.eval (a₁ + a₂.val + w.val)) =
                fun w : W => A.eval (a₁ + (a₂ + ιW w).val) := by
              funext w
              have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
              have hval : (e (e.symm w)).val = (ιW w).val := rfl
              rw [← hew, hval, add_assoc]; rfl
            rw [hfn]; exact isSumOfAffineProducts_comp_aff hA_deg a₂ ιW
          have hB_W : IsSumOfAffineProducts (r_sb - 1) (fun w : W => B.eval (a₁ + a₂.val + w.val)) := by
            have hfn : (fun w : W => B.eval (a₁ + a₂.val + w.val)) =
                fun w : W => B₁.eval (a₂ + (e.symm w).val) := by
              funext w
              rw [B.restrictSub_eval]
              have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
              have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
              rw [← hew, hval, add_assoc]; rfl
            rw [hfn]; exact isSumOfAffineProducts_comp_linear hB_deg e.symm.toLinearMap
          have hfn : (fun w : W => A₀.eval (a₁ + a₂.val + w.val) * B₀.eval (a₁ + a₂.val + w.val)) =
              fun w : W => A.eval (a₁ + a₂.val + w.val) * B.eval (a₁ + a₂.val + w.val) :=
            funext fun w => hP_eval _
          rw [hfn]
          exact (hA_W.mul hB_W).mono (by omega)
      · -- **`Comb (1, 2)` — `B`-Elimination + Free `A`-Freeze Super-Kill!**
        let W : Submodule F2 U := W₂.map W₁.subtype
        let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
        have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ := Submodule.finrank_map_subtype_eq W₁ W₂
        let frz : SharedMultFormula W := if b_B = 0 then .aff 0 0 else A.restrictSub (a₁ + a₂.val) W
        refine SuperKillOutcome.split12 (a₁ + a₂.val) W (c_A + c_B) frz (by omega) ?_ ?_ ?_ ?_
        · have hcB_ub : (c_B : ℝ) ≤ γ₂ * ((B.andSize : ℝ) - μ₀ * (t : ℝ) + (c_A : ℝ) + 1) +
              (1 / (q₁ : ℝ)) * (t : ℝ) + 1 := by
            have hB_le_t : (B₁.andSize : ℝ) ≤ (t : ℝ) := by rw [hB₁_sz]; exact_mod_cast (show B.andSize ≤ t by omega)
            have hq_nn : (0 : ℝ) ≤ 1 / (q₁ : ℝ) := by positivity
            nlinarith only [hc_B, hΔB_lt, hγ₂_pos, hB_le_t, hq_nn]
          have h1 : ((c_A + c_B : ℕ) : ℝ) ≤
              ((β₁ + γ₂ * (1 + β₁)) * ε_μ + 1 / (q₁ : ℝ)) * (t : ℝ) + (β₁ + γ₂ * (2 + β₁) + 2) / 2 := by
            push_cast
            have hstep1 : (c_A : ℝ) + (c_B : ℝ) ≤
                (1 + γ₂) * (c_A : ℝ) + γ₂ * ((B.andSize : ℝ) - μ₀ * (t : ℝ) + 1) + (1 / (q₁ : ℝ)) * (t : ℝ) + 1 := by
              linarith only [hcB_ub]
            have hstep2 : (1 + γ₂) * (c_A : ℝ) ≤ β₁ * (1 + γ₂) * ((A.andSize : ℝ) - μ₀ * (t : ℝ) + 1) := by
              nlinarith only [hcA_ub, hγ₂_pos]
            have hB_eq : (B.andSize : ℝ) = (t : ℝ) - 1 - (A.andSize : ℝ) := by linarith only [hAB_sum]
            have hid : β₁ * (1 + γ₂) * ((A.andSize : ℝ) - μ₀ * (t : ℝ) + 1) +
                γ₂ * ((t : ℝ) - 1 - (A.andSize : ℝ) - μ₀ * (t : ℝ) + 1) =
                (β₁ * (1 + γ₂) - γ₂) * (A.andSize : ℝ) +
                (γ₂ * (1 - μ₀) - β₁ * (1 + γ₂) * μ₀) * (t : ℝ) + β₁ * (1 + γ₂) := by ring
            have hid2 : (β₁ * (1 + γ₂) - γ₂) * (((t : ℝ) - 1) / 2) +
                (γ₂ * (1 - μ₀) - β₁ * (1 + γ₂) * μ₀) * (t : ℝ) + β₁ * (1 + γ₂) +
                (1 / (q₁ : ℝ)) * (t : ℝ) + 1 =
                ((β₁ + γ₂ * (1 + β₁)) * ε_μ + 1 / (q₁ : ℝ)) * (t : ℝ) +
                (β₁ + γ₂ * (2 + β₁) + 2) / 2 - γ₂ / 2 := by
              dsimp only [ε_μ]; ring
            rw [hB_eq] at hstep1
            nlinarith only [hstep1, hstep2, hid, hid2, h2A_le, hmono, hγ₂_pos]
          have hconst_pos : 0 < (β₁ + γ₂ * (2 + β₁) + 2) / 2 := by positivity
          have h2 : (β₁ + γ₂ * (2 + β₁) + 2) / 2 ≤ ((β₁ + γ₂ * (2 + β₁) + 2) / (2 * (M₁ : ℝ))) * (t : ℝ) := by
            have := mul_le_mul_of_nonneg_left h1_le_tM (le_of_lt hconst_pos)
            have hrhs : (β₁ + γ₂ * (2 + β₁) + 2) / 2 * ((t : ℝ) / (M₁ : ℝ)) =
                ((β₁ + γ₂ * (2 + β₁) + 2) / (2 * (M₁ : ℝ))) * (t : ℝ) := by field_simp
            linarith only [this, hrhs]
          have hc₁₂_eq : c₁₂_fin * (t : ℝ) = ((β₁ + γ₂ * (1 + β₁)) * ε_μ + 1 / (q₁ : ℝ)) * (t : ℝ) +
              ((β₁ + γ₂ * (2 + β₁) + 2) / (2 * (M₁ : ℝ))) * (t : ℝ) := by dsimp only [c₁₂_fin]; ring
          linarith only [h1, h2, hc₁₂_eq]
        · dsimp only [frz]; split_ifs
          · simp [SharedMultFormula.andSize]
          · rw [A.restrictSub_andSize]; omega
        · dsimp only [frz]; split_ifs
          · exact IsSumOfAffineProducts.of_const _ 0
          · let ιW : W →ₗ[F2] W₁ := W₂.subtype.comp e.symm.toLinearMap
            have hfn : (A.restrictSub (a₁ + a₂.val) W).eval =
                fun w : W => A.eval (a₁ + (a₂ + ιW w).val) := by
              funext w
              rw [A.restrictSub_eval]
              have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
              have hval : (e (e.symm w)).val = (ιW w).val := rfl
              rw [← hew, hval, add_assoc]; rfl
            rw [hfn]; exact (isSumOfAffineProducts_comp_aff hA_deg a₂ ιW).mono (by omega)
        · intro w
          have hBw : B.eval (a₁ + a₂.val + w.val) = b_B := by
            have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
            have hpt : a₁ + a₂.val + w.val = a₁ + (a₂ + (e.symm w).val).val := by
              rw [← hew, hval, add_assoc]; rfl
            rw [hpt, ← B.restrictSub_eval a₁ W₁]; exact hB_const (e.symm w)
          rw [hP_eval, hBw]
          dsimp only [frz]; split_ifs with hb0
          · rw [hb0]; simp [SharedMultFormula.eval]
          · have hb1 : b_B = 1 := (f2_eq_zero_or_one b_B).resolve_left hb0
            rw [hb1, mul_one, A.restrictSub_eval]
    · -- `B₁` is ALREADY identically `1` on `a₁ + W₁` → immediate **`Comb (1, 2)`** at cost `c_A`!
      push Not at hB₁_has0
      have hB₁_1 : ∀ w : W₁, B₁.eval w = 1 := fun w => (f2_eq_zero_or_one _).resolve_left (hB₁_has0 w)
      refine SuperKillOutcome.split12 a₁ W₁ c_A (A.restrictSub a₁ W₁) hdim₁ ?_ ?_ hA_on_W₁ ?_
      · have h1 : (c_A : ℝ) ≤ β₁ * ε_μ * (t : ℝ) + β₁ / 2 := by
          have hid : β₁ * (((t : ℝ) - 1) / 2 - μ₀ * (t : ℝ) + 1) = β₁ * ε_μ * (t : ℝ) + β₁ / 2 := by
            dsimp only [ε_μ]; ring
          nlinarith only [hcA_ub, h2A_le, hid, hβ₁_pos]
        have h2 : β₁ / 2 ≤ (β₁ / (2 * (M₁ : ℝ))) * (t : ℝ) := by
          have := mul_le_mul_of_nonneg_left h1_le_tM (by linarith : (0 : ℝ) ≤ β₁ / 2)
          have hrhs : β₁ / 2 * ((t : ℝ) / (M₁ : ℝ)) = (β₁ / (2 * (M₁ : ℝ))) * (t : ℝ) := by field_simp
          linarith only [this, hrhs]
        have hε_pos : 0 < ε_μ := by dsimp only [ε_μ]; linarith
        have ht_pos : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        have hdiff : 0 ≤ (γ₂ * (1 + β₁) * ε_μ + 1 / (q₁ : ℝ) + (γ₂ * (2 + β₁) + 2) / (2 * (M₁ : ℝ))) * (t : ℝ) := by
          positivity
        have hc₁₂_split : c₁₂_fin * (t : ℝ) = (β₁ * ε_μ * (t : ℝ) + (β₁ / (2 * (M₁ : ℝ))) * (t : ℝ)) +
            (γ₂ * (1 + β₁) * ε_μ + 1 / (q₁ : ℝ) + (γ₂ * (2 + β₁) + 2) / (2 * (M₁ : ℝ))) * (t : ℝ) := by
          dsimp only [c₁₂_fin]; ring
        linarith only [h1, h2, hdiff, hc₁₂_split]
      · rw [A.restrictSub_andSize]; omega
      · intro w
        rw [hP_eval, A.restrictSub_eval, ← B.restrictSub_eval a₁ W₁ w, hB₁_1 w, mul_one]
  · -- **`Comb (2, *)` — `A`-Elimination Super-Kill!**
    let rem : SharedMultFormula W₁ := if b_A = 0 then .aff 0 0 else B.restrictSub a₁ W₁
    refine SuperKillOutcome.kill2a a₁ W₁ c_A rem hdim₁ ?_ ?_ ?_ ?_
    · have hcA_ub : (c_A : ℝ) ≤ (γ₂ * ε_μ + 1 / (2 * (q₁ : ℝ))) * (t : ℝ) + (γ₂ + 2) / 2 := by
        have h1 : (c_A : ℝ) ≤ (γ₂ + 1 / (q₁ : ℝ)) * (A.andSize : ℝ) - γ₂ * μ₀ * (t : ℝ) + (γ₂ + 1) := by
          nlinarith only [hc_A, hΔA_lt, hγ₂_pos]
        have hcoef_pos : 0 < γ₂ + 1 / (q₁ : ℝ) := by positivity
        have h2 : (γ₂ + 1 / (q₁ : ℝ)) * (A.andSize : ℝ) ≤ (γ₂ + 1 / (q₁ : ℝ)) * (((t : ℝ) - 1) / 2) := by
          nlinarith only [h2A_le, hcoef_pos]
        have hid : (γ₂ + 1 / (q₁ : ℝ)) * (((t : ℝ) - 1) / 2) - γ₂ * μ₀ * (t : ℝ) + (γ₂ + 1) =
            (γ₂ * ε_μ + 1 / (2 * (q₁ : ℝ))) * (t : ℝ) + (γ₂ + 2) / 2 - 1 / (2 * (q₁ : ℝ)) := by
          dsimp only [ε_μ]; ring
        have hq_nn : (0 : ℝ) ≤ 1 / (2 * (q₁ : ℝ)) := by positivity
        linarith only [h1, h2, hid, hq_nn]
      have h2 : (γ₂ + 2) / 2 ≤ ((γ₂ + 2) / (2 * (M₁ : ℝ))) * (t : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1_le_tM (by linarith : (0 : ℝ) ≤ (γ₂ + 2) / 2)
        have hrhs : (γ₂ + 2) / 2 * ((t : ℝ) / (M₁ : ℝ)) = ((γ₂ + 2) / (2 * (M₁ : ℝ))) * (t : ℝ) := by field_simp
        linarith only [this, hrhs]
      have hc₂a_eq : c₂a_fin * (t : ℝ) =
          (γ₂ * ε_μ + 1 / (2 * (q₁ : ℝ))) * (t : ℝ) + ((γ₂ + 2) / (2 * (M₁ : ℝ))) * (t : ℝ) := by
        dsimp only [c₂a_fin]; ring
      linarith only [hcA_ub, h2, hc₂a_eq]
    · dsimp only [rem]; split_ifs
      · simp [SharedMultFormula.andSize]
      · rw [B.restrictSub_andSize]; omega
    · have hA_drop : μ₀ * (t : ℝ) < ((A.andSize + 1 : ℕ) : ℝ) := by
        have h1 : (affConstCodim (SharedMultFormula.mul A B).eval 0 : ℝ) ≤ ((A.andSize + 1 : ℕ) : ℝ) := by
          exact_mod_cast le_trans hc₀_A_ge hc₀_A_le
        linarith only [hTypeF', h1]
      dsimp only [rem]; split_ifs
      · simp only [SharedMultFormula.andSize, Nat.sub_zero]
        have h1 : A.andSize + 1 ≤ t := by omega
        have h1r : ((A.andSize + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
        linarith only [hA_drop, h1r]
      · rw [B.restrictSub_andSize]
        have hsub : t - B.andSize = A.andSize + 1 := by omega
        change μ₀ * (t : ℝ) < ((t - B.andSize : ℕ) : ℝ)
        rw [hsub]; exact hA_drop
    · intro w
      rw [hP_eval, hA_const w]
      dsimp only [rem]; split_ifs with hb0
      · rw [hb0]; simp [SharedMultFormula.eval]
      · have hb1 : b_A = 1 := (f2_eq_zero_or_one b_A).resolve_left hb0
        rw [hb1, one_mul, B.restrictSub_eval]

end Theorem2_SuperKillDichotomy

/-! ## Section 5: Theorem 3 — Promote-First + K3-Choice Outer Engine & Certified `1333 / 4000 < 1 / 3` -/

section Theorem3_PromoteFirstK3

universe u

private lemma richCtx_restrictSub_ctxSize {K : Type u} [AddCommGroup K] [Module F2 K]
    (a : K) (W : Submodule F2 K) (C : RichCtx K) :
    (C.restrictSub a W).ctxSize = C.ctxSize := by
  have h := C.restrictSub_plug a W (.aff 0 0)
  have hsz := RichFormula.restrictSub_andSize a W (C.plug (.aff 0 0))
  rw [← h, (C.restrictSub a W).plug_andSize, C.plug_andSize] at hsz; simp at hsz; exact hsz

private lemma richCtx_restrictSub_ctxFrozenSize {K : Type u} [AddCommGroup K] [Module F2 K]
    (a : K) (W : Submodule F2 K) (C : RichCtx K) :
    (C.restrictSub a W).ctxFrozenSize = C.ctxFrozenSize := by
  have h := C.restrictSub_plug a W (.aff 0 0)
  have hsz := RichFormula.restrictSub_frozenSize a W (C.plug (.aff 0 0))
  rw [← h, (C.restrictSub a W).plug_frozenSize, C.plug_frozenSize] at hsz
  simp [RichFormula.frozenSize] at hsz; exact hsz

private lemma richCtx_restrictSub_ctxProm {K : Type u} [AddCommGroup K] [Module F2 K]
    (a : K) (W : Submodule F2 K) (C : RichCtx K) :
    (C.restrictSub a W).ctxProm = C.ctxProm := by
  have h := C.restrictSub_plug a W (.aff 0 0)
  have hsz := RichFormula.restrictSub_promCount a W (C.plug (.aff 0 0))
  rw [← h, (C.restrictSub a W).plug_promCount, C.plug_promCount] at hsz
  simp [RichFormula.promCount] at hsz; exact hsz

private lemma richCtx_restrictSub_ctxUnmarked {K : Type u} [AddCommGroup K] [Module F2 K]
    (a : K) (W : Submodule F2 K) (C : RichCtx K) :
    (C.restrictSub a W).ctxUnmarked = C.ctxUnmarked := by
  have h := C.restrictSub_plug a W (.aff 0 0)
  have hsz := RichFormula.restrictSub_unmarkedCount a W (C.plug (.aff 0 0))
  rw [← h, (C.restrictSub a W).plug_unmarkedCount, C.plug_unmarkedCount] at hsz
  simp [RichFormula.unmarkedCount] at hsz; exact hsz

/-- **Promote-First + K3-Choice Outer Loop (`promote_first_k3_loop`):**
Executes Top-Down Promote-First `(P1)/(P2)` BEFORE Type-K / Type-F classification, maintaining the
single budget invariant `c_U ≤ β₀ * S_frz + μ₀ * S_elim` and certifying ALL 5 exits (Freeze-Cap
Stop, Comb-(1, 2) Freeze-Cap Stop, Active-Port Sink / Normal Termination, K3-Kill vs K3-IH, and
Super-Kill Overshoot) at total codimension `≤ G_cert * K_sz`. -/
private lemma promote_first_k3_loop
    {r_k M₁ r_cur q₂ M₂ K_sz c₀ : ℕ}
    {α_k μ₀ β₀ c₂a c₁₂ f_cap δ_hi G_cert : ℝ}
    (hr_k : 1 ≤ r_k) (hM₁ : 1 ≤ M₁) (hr_le : r_k ≤ r_cur) (hq₂ : 1 ≤ q₂) (hM₂ : 1 ≤ M₂)
    (hK_ge : M₂ ≤ K_sz) (hc₀ : c₀ ≤ K_sz + 1)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_le_α : β₀ ≤ α_k) (hα_le_μ₀ : α_k ≤ μ₀) (_hμ₀_lt1 : μ₀ < 1)
    (hc₂a_le : c₂a ≤ μ₀ ^ 2) (hc₁₂_avg : c₁₂ ≤ (μ₀ + β₀) / 2)
    (hΔ_le : ((K_sz + 1 - c₀ : ℕ) : ℝ) ≤ δ_hi * (K_sz : ℝ))
    (hIH : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (G : SharedMultFormula V), (affDegCodim G.eval r_k : ℝ) ≤ α_k * (G.andSize : ℝ))
    (hSK : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (A B : SharedMultFormula V),
      NonConst A.eval → NonConst B.eval →
      M₁ ≤ A.andSize + B.andSize + 1 →
      μ₀ * ((A.andSize + B.andSize + 1 : ℕ) : ℝ) <
        (affConstCodim (SharedMultFormula.mul A B).eval 0 : ℝ) →
      SuperKillOutcome V A B r_cur μ₀ β₀ c₂a c₁₂)
    (hE1 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f → f_cap ≤ f + p →
      β₀ * (f + p) + μ₀ * k + α_k * (1 - f - p - k) ≤ G_cert)
    (hE2 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      p ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (M₂ : ℝ) →
      2 * (f_cap - f) ≤ p →
      β₀ * f + μ₀ * k + c₁₂ * p + α_k * (1 - f - k - p) ≤ G_cert)
    (hE3 : ∀ f k : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → f + k ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      β₀ * f + μ₀ * k + 1 / (q₂ : ℝ) + 1 / (M₂ : ℝ) ≤ G_cert)
    (hE4 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      p ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (M₂ : ℝ) →
      min (β₀ * f + μ₀ * k + μ₀ * p) (β₀ * f + μ₀ * k + α_k * (1 - f - k)) ≤ G_cert)
    (hE5 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      p ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (M₂ : ℝ) →
      β₀ * f + μ₀ * k + max c₂a c₁₂ * p ≤ G_cert) :
    let Δ : ℕ := K_sz + 1 - c₀
    let R_out : ℕ := (RichFormula.M_sink q₂ + 1) * max M₁ r_cur
    ∀ (m : ℕ) {U : Type u} [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : RichFormula U) (c_U : ℕ),
      F.andSize + F.unmarkedCount ≤ m →
      F.andSize ≤ K_sz →
      F.AllNonDeg →
      F.TopDown →
      F.ValidBounds K_sz →
      F.PromInvariant F.eval →
      F.FrozenDegLt r_cur →
      (F.frozenSize : ℝ) ≤ f_cap * (K_sz : ℝ) →
      (c_U : ℝ) ≤ β₀ * (F.frozenSize : ℝ) + μ₀ * ((K_sz - F.andSize : ℕ) : ℝ) →
      (1 - μ₀) * ((K_sz - F.andSize : ℕ) : ℝ) ≤ (Δ : ℝ) + β₀ * (F.frozenSize : ℝ) →
      (∀ c_zero : ℕ, HasConstRestriction F.eval 0 c_zero → c₀ ≤ c_U + c_zero) →
      ∃ c_add : ℕ,
        HasDegLtRestriction F.eval R_out c_add ∧
        ((c_U + c_add : ℕ) : ℝ) ≤ G_cert * (K_sz : ℝ) := by
  intro Δ R_out m
  have hK_pos : (0 : ℝ) < (K_sz : ℝ) := by exact_mod_cast (show 0 < K_sz by omega)
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (show 0 < M₂ by omega)
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (show 0 < q₂ by omega)
  have hinvK_le : 1 / (K_sz : ℝ) ≤ 1 / (M₂ : ℝ) :=
    one_div_le_one_div_of_le hM₂_pos (by exact_mod_cast hK_ge)
  have hα_nn : 0 ≤ α_k := le_trans hβ₀_nn hβ₀_le_α
  have hμ₀_nn : 0 ≤ μ₀ := le_trans hα_nn hα_le_μ₀
  have hβ₀_le_μ₀ : β₀ ≤ μ₀ := le_trans hβ₀_le_α hα_le_μ₀
  have hD_pos : 1 ≤ max M₁ r_cur := le_trans hM₁ (le_max_left _ _)
  have hΔ_real : (Δ : ℝ) = (K_sz : ℝ) + 1 - (c₀ : ℝ) := by
    have : Δ + c₀ = K_sz + 1 := Nat.sub_add_cancel hc₀
    have hq : (Δ : ℝ) + (c₀ : ℝ) = (K_sz : ℝ) + 1 := by exact_mod_cast this
    linarith
  -- Helper 1: `simplifyConst` preserves the single budget invariant `c ≤ β₀ * S_frz + μ₀ * S_elim`!
  have budget_simplify : ∀ {V : Type u} [AddCommGroup V] [Module F2 V] (G : RichFormula V) (c : ℕ),
      G.andSize ≤ K_sz →
      (c : ℝ) ≤ β₀ * (G.frozenSize : ℝ) + μ₀ * ((K_sz - G.andSize : ℕ) : ℝ) →
      (c : ℝ) ≤ β₀ * (G.simplifyConst.frozenSize : ℝ) + μ₀ * ((K_sz - G.simplifyConst.andSize : ℕ) : ℝ) := by
    intro V _ _ G c hG_sz hbud
    have hsz_le := G.simplifyConst_andSize_le
    have hfrz_le := G.simplifyConst_frozenSize_le
    have hbal := G.simplifyConst_frozen_drop_le_andSize_drop
    have hbal_r : (G.frozenSize : ℝ) + (G.simplifyConst.andSize : ℝ) ≤
        (G.andSize : ℝ) + (G.simplifyConst.frozenSize : ℝ) := by exact_mod_cast hbal
    have hfrz_r : (G.simplifyConst.frozenSize : ℝ) ≤ (G.frozenSize : ℝ) := by exact_mod_cast hfrz_le
    have hKG : ((K_sz - G.andSize : ℕ) : ℝ) = (K_sz : ℝ) - (G.andSize : ℝ) := Nat.cast_sub hG_sz
    have hKG' : ((K_sz - G.simplifyConst.andSize : ℕ) : ℝ) =
        (K_sz : ℝ) - (G.simplifyConst.andSize : ℝ) := Nat.cast_sub (le_trans hsz_le hG_sz)
    rw [hKG] at hbud; rw [hKG']
    nlinarith only [hbud, hbal_r, hfrz_r, hβ₀_le_μ₀, hμ₀_nn]
  -- Helper 2: If `(1 - μ₀) * S_elim > Δ + β₀ * S_frz` and budget holds, then `G.eval ≡ 1`!
  have const_one_of_neg_deff : ∀ {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (G : RichFormula V) (c_tot : ℕ),
      G.andSize ≤ K_sz →
      (c_tot : ℝ) ≤ β₀ * (G.frozenSize : ℝ) + μ₀ * ((K_sz - G.andSize : ℕ) : ℝ) →
      (Δ : ℝ) + β₀ * (G.frozenSize : ℝ) < (1 - μ₀) * ((K_sz - G.andSize : ℕ) : ℝ) →
      (∀ cz : ℕ, HasConstRestriction G.eval 0 cz → c₀ ≤ c_tot + cz) →
      ∀ v : V, G.eval v = 1 := by
    intro V _ _ _ G c_tot hG_sz hbud hneg hc₀_G v
    by_contra hne1
    have h0 : G.eval v = 0 := (f2_eq_zero_or_one _).resolve_right hne1
    have hcz := hc₀_G (G.andSize + 1) (shared_formula_hasConstRestriction G.toFormula ⟨v, h0⟩)
    have hcz_r : (c₀ : ℝ) ≤ (c_tot : ℝ) + (G.andSize : ℝ) + 1 := by
      have : (c₀ : ℝ) ≤ ((c_tot + (G.andSize + 1) : ℕ) : ℝ) := by exact_mod_cast hcz
      push_cast at this; linarith
    have hKG : ((K_sz - G.andSize : ℕ) : ℝ) = (K_sz : ℝ) - (G.andSize : ℝ) := Nat.cast_sub hG_sz
    linarith only [hbud, hneg, hcz_r, hΔ_real, hKG]
  -- Helper 3: `apply_IH_to_unfrozen` lifted to `R_out`!
  have ih_unfrozen_Rout : ∀ {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (G : RichFormula V),
      G.TopDown → G.FrozenDegLt r_cur → G.promCount < RichFormula.M_sink q₂ →
      ∃ c_ih : ℕ,
        HasDegLtRestriction G.eval R_out c_ih ∧
        (c_ih : ℝ) ≤ α_k * ((G.andSize - G.frozenSize : ℕ) : ℝ) := by
    intro V _ _ _ G htd hfrz hprom
    obtain ⟨c_ih, ⟨a, W, hdim, hdeg⟩, hc_ih⟩ :=
      RichFormula.apply_IH_to_unfrozen hr_k hr_le hα_nn hIH G.astSize G le_rfl htd hfrz
    refine ⟨c_ih, ⟨a, W, hdim, hdeg.mono ?_⟩, hc_ih⟩
    have hmul : (G.promCount + 1) * r_cur ≤ RichFormula.M_sink q₂ * max M₁ r_cur :=
      Nat.mul_le_mul hprom (le_max_right M₁ r_cur)
    have hR_eq : (RichFormula.M_sink q₂ + 1) * max M₁ r_cur =
        RichFormula.M_sink q₂ * max M₁ r_cur + max M₁ r_cur := by ring
    dsimp only [R_out]; omega
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U _ _ _ F c_U hm hF_sz hF_nd hF_td hF_vb hF_g1 hF_frz hSfrz_cap hbud hdeff_nn hc₀_le
    set S_frz := F.frozenSize
    set S_elim := K_sz - F.andSize
    set f : ℝ := (S_frz : ℝ) / (K_sz : ℝ)
    set k : ℝ := (S_elim : ℝ) / (K_sz : ℝ)
    have hf_nn : 0 ≤ f := by dsimp only [f]; positivity
    have hk_nn : 0 ≤ k := by dsimp only [k]; positivity
    have hf_le_cap : f ≤ f_cap := (div_le_iff₀ hK_pos).mpr hSfrz_cap
    have hfk_le1 : f + k ≤ 1 := by
      have h1 : S_frz + S_elim ≤ K_sz := by have := F.frozenSize_le_andSize; omega
      have h1r : (S_frz : ℝ) + (S_elim : ℝ) ≤ (K_sz : ℝ) := by exact_mod_cast h1
      dsimp only [f, k]; rw [← add_div, div_le_one hK_pos]; exact h1r
    have hfk_deff : (1 - μ₀) * k ≤ δ_hi + β₀ * f := by
      have h1 : (1 - μ₀) * (S_elim : ℝ) ≤ δ_hi * (K_sz : ℝ) + β₀ * (S_frz : ℝ) :=
        le_trans hdeff_nn (by linarith only [hΔ_le])
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hK_pos)
      have hlhs : (1 - μ₀) * (S_elim : ℝ) / (K_sz : ℝ) = (1 - μ₀) * k := by dsimp only [k]; ring
      have hrhs : (δ_hi * (K_sz : ℝ) + β₀ * (S_frz : ℝ)) / (K_sz : ℝ) = δ_hi + β₀ * f := by
        dsimp only [f]; field_simp
      linarith only [hdiv, hlhs, hrhs]
    have hbud_f : (c_U : ℝ) ≤ (β₀ * f + μ₀ * k) * (K_sz : ℝ) := by
      have hid : (β₀ * f + μ₀ * k) * (K_sz : ℝ) = β₀ * (S_frz : ℝ) + μ₀ * (S_elim : ℝ) := by
        dsimp only [f, k]; field_simp
      linarith only [hbud, hid]
    -- **Exit 3a: Active-Port Sink Check (`M_sink q₂ ≤ F.promCount`)!**
    by_cases hSink : RichFormula.M_sink q₂ ≤ F.promCount
    · obtain ⟨C_star, hC_sz, hC_nc, hC_one⟩ :=
        F.exists_small_active_port hq₂ hSink hF_sz hF_td hF_vb hF_nd hF_g1
      obtain ⟨a₂, W₂, hdim₂, hC0⟩ := shared_formula_hasConstRestriction C_star.toFormula hC_nc.1
      have hF1 : ∀ w : W₂, F.eval (a₂ + w.val) = 1 := by
        intro w; by_contra hne1
        have h0 : F.eval (a₂ + w.val) = 0 := (f2_eq_zero_or_one _).resolve_right hne1
        have h1 : C_star.eval (a₂ + w.val) = 1 := hC_one (a₂ + w.val) h0
        have h0' : C_star.eval (a₂ + w.val) = 0 := hC0 w
        rw [h0'] at h1; exact absurd h1 (by decide)
      refine ⟨C_star.andSize + 1, ⟨a₂, W₂, hdim₂, ?_⟩, ?_⟩
      · rw [funext hF1]; exact IsSumOfAffineProducts.of_const (R_out - 1) 1
      · have hC_r : (C_star.andSize : ℝ) ≤ (1 / (q₂ : ℝ)) * (K_sz : ℝ) := by
          have h1 : (q₂ : ℝ) * (C_star.andSize : ℝ) ≤ (K_sz : ℝ) := by exact_mod_cast hC_sz
          rw [one_div_mul_eq_div, le_div_iff₀ hq₂_pos]; linarith only [h1]
        have h1_le : (1 : ℝ) ≤ (1 / (M₂ : ℝ)) * (K_sz : ℝ) := by
          rw [one_div_mul_eq_div, one_le_div hM₂_pos]; exact_mod_cast hK_ge
        have h3 := hE3 f k hf_nn hf_le_cap hk_nn hfk_le1 hfk_deff
        have h3K := mul_le_mul_of_nonneg_right h3 (le_of_lt hK_pos)
        push_cast; linarith only [hbud_f, hC_r, h1_le, h3K]
    · push Not at hSink
      rcases RichCtx.exists_highest_big_unmarked_or_all_small M₁ F with
        hAllSmall | ⟨C, A, B, hpo, hF_eq, hP_big⟩
      · -- **Exit 3b: Normal Termination (`F.AllUnmarkedLt M₁`)!**
        refine ⟨0, ⟨0, ⊤, by simp, ?_⟩, ?_⟩
        · have hdeg := F.allUnmarkedLt_deg hM₁ hAllSmall hF_frz
          have hfn : (fun w : (⊤ : Submodule F2 U) => F.eval (0 + w.val)) =
              fun w => F.eval (0 + (⊤ : Submodule F2 U).subtype w) := by funext w; simp
          rw [hfn]
          refine (isSumOfAffineProducts_comp_aff hdeg 0 (⊤ : Submodule F2 U).subtype).mono ?_
          have hmul : (F.promCount + 1) * max M₁ r_cur ≤ RichFormula.M_sink q₂ * max M₁ r_cur :=
            Nat.mul_le_mul_right _ hSink
          have hR_eq : (RichFormula.M_sink q₂ + 1) * max M₁ r_cur =
              RichFormula.M_sink q₂ * max M₁ r_cur + max M₁ r_cur := by ring
          dsimp only [R_out]; omega
        · have h3 := hE3 f k hf_nn hf_le_cap hk_nn hfk_le1 hfk_deff
          have hterm : 0 ≤ 1 / (q₂ : ℝ) + 1 / (M₂ : ℝ) := by positivity
          have h3K : (β₀ * f + μ₀ * k) * (K_sz : ℝ) ≤ G_cert * (K_sz : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [h3, hterm]) (le_of_lt hK_pos)
          simp only [Nat.add_zero]; linarith only [hbud_f, h3K]
      · -- Found highest unmarked AND-gate `P = .mul .none A B` of size `t ≥ M₁`!
        set P : RichFormula U := .mul .none A B
        set t : ℕ := P.andSize
        set p : ℝ := (t : ℝ) / (K_sz : ℝ)
        set Δ_eff : ℝ := (Δ : ℝ) + β₀ * (S_frz : ℝ) - (1 - μ₀) * (S_elim : ℝ)
        have hP_nd : P.AllNonDeg := C.plug_allNonDeg_hole (hF_eq ▸ hF_nd)
        have hP_td : P.TopDown := C.plug_topDown_hole hpo (hF_eq ▸ hF_td)
        have hP_frz0 : P.frozenSize = 0 := by
          have := hP_td.2.2.1; have := hP_td.2.2.2; simp only [P, RichFormula.frozenSize]; omega
        have hP_prom0 : P.promCount = 0 := by
          have := hP_td.1; have := hP_td.2.1; simp only [P, RichFormula.promCount]; omega
        have hP_unm_eq : P.unmarkedCount = t := by
          have := P.promCount_add_unmarkedCount_add_frozenSize; omega
        have hSt_le_F : S_frz + t ≤ F.andSize := by
          have h1 : S_frz = C.ctxFrozenSize := by
            dsimp only [S_frz]; rw [hF_eq, C.plug_frozenSize, hP_frz0, add_zero]
          have h2 : F.andSize = C.ctxSize + t := by rw [hF_eq, C.plug_andSize]
          have h3 := C.ctxFrozenSize_le_ctxSize; omega
        have hp_nn : 0 ≤ p := by dsimp only [p]; positivity
        have hfkp_le1 : f + k + p ≤ 1 := by
          have h1 : S_frz + S_elim + t ≤ K_sz := by omega
          have h1r : (S_frz : ℝ) + (S_elim : ℝ) + (t : ℝ) ≤ (K_sz : ℝ) := by exact_mod_cast h1
          dsimp only [f, k, p]; rw [← add_div, ← add_div, div_le_one hK_pos]; exact h1r
        -- Key pruning deduction using `Δ_eff`!
        have hA_one_of_B_gt : Δ_eff < (B.andSize : ℝ) → ∀ u : U, F.eval u = 0 → A.eval u = 1 := by
          intro hBgt u hu0; by_contra hAne1
          have hA0 : A.eval u = 0 := (f2_eq_zero_or_one _).resolve_right hAne1
          obtain ⟨W_u, hdim_u, hconst_u⟩ := shared_formula_activePrune_const F.toFormula u
          have hc₀_u := hc₀_le (activePruneSize F.toFormula u + 1)
            ⟨u, W_u, hdim_u, fun w => (hconst_u w).trans hu0⟩
          have hc₀_ur : (c₀ : ℝ) ≤ (c_U : ℝ) + (activePruneSize F.toFormula u : ℝ) + 1 := by
            have : (c₀ : ℝ) ≤ ((c_U + (activePruneSize F.toFormula u + 1) : ℕ) : ℝ) := by exact_mod_cast hc₀_u
            push_cast at this; linarith
          have hKF : ((K_sz - F.andSize : ℕ) : ℝ) = (K_sz : ℝ) - (F.andSize : ℝ) := Nat.cast_sub hF_sz
          have hpr := (C.single_subtree_pruning_saving_rich .none A B u).1 hA0
          rw [← hF_eq] at hpr
          have hpr_r : (activePruneSize F.toFormula u : ℝ) + (B.andSize : ℝ) ≤ (F.andSize : ℝ) := by
            exact_mod_cast hpr
          linarith only [hBgt, hpr_r, hc₀_ur, hΔ_real, hKF, hbud]
        have hB_one_of_A_gt : Δ_eff < (A.andSize : ℝ) → ∀ u : U, F.eval u = 0 → B.eval u = 1 := by
          intro hAgt u hu0; by_contra hBne1
          have hB0 : B.eval u = 0 := (f2_eq_zero_or_one _).resolve_right hBne1
          obtain ⟨W_u, hdim_u, hconst_u⟩ := shared_formula_activePrune_const F.toFormula u
          have hc₀_u := hc₀_le (activePruneSize F.toFormula u + 1)
            ⟨u, W_u, hdim_u, fun w => (hconst_u w).trans hu0⟩
          have hc₀_ur : (c₀ : ℝ) ≤ (c_U : ℝ) + (activePruneSize F.toFormula u : ℝ) + 1 := by
            have : (c₀ : ℝ) ≤ ((c_U + (activePruneSize F.toFormula u + 1) : ℕ) : ℝ) := by exact_mod_cast hc₀_u
            push_cast at this; linarith
          have hKF : ((K_sz - F.andSize : ℕ) : ℝ) = (K_sz : ℝ) - (F.andSize : ℝ) := Nat.cast_sub hF_sz
          have hpr := (C.single_subtree_pruning_saving_rich .none A B u).2 hB0
          rw [← hF_eq] at hpr
          have hpr_r : (activePruneSize F.toFormula u : ℝ) + (A.andSize : ℝ) ≤ (F.andSize : ℝ) := by
            exact_mod_cast hpr
          linarith only [hAgt, hpr_r, hc₀_ur, hΔ_real, hKF, hbud]
        -- Helper to execute top-down promotion `(P1)/(P2)`!
        have promote_P : ∀ (tag : PromTag), tag ≠ .none →
            (RichFormula.mul tag A B).ValidBounds (C.holeBound K_sz) →
            (RichFormula.mul tag A B).PromInvariant F.eval →
            ∃ c_add : ℕ, HasDegLtRestriction F.eval R_out c_add ∧ ((c_U + c_add : ℕ) : ℝ) ≤ G_cert * (K_sz : ℝ) := by
          intro tag htag_ne hvb_tag hg1_tag
          let F_next : RichFormula U := C.plug (.mul tag A B)
          have hFn_eval : F_next.eval = F.eval :=
            funext fun x => by rw [hF_eq]; exact C.plug_eval_congr rfl
          have hFn_sz : F_next.andSize = F.andSize := by
            rw [hF_eq, C.plug_andSize, C.plug_andSize]; rfl
          have hFn_frz : F_next.frozenSize = F.frozenSize := by
            rw [hF_eq, C.plug_frozenSize, C.plug_frozenSize]; rfl
          have hFn_unm : F_next.unmarkedCount + 1 = F.unmarkedCount := by
            rw [hF_eq, C.plug_unmarkedCount, C.plug_unmarkedCount]
            cases tag with
            | none => exact absurd rfl htag_ne
            | _ => simp only [P, RichFormula.unmarkedCount]; omega
          have hFn_td : F_next.TopDown := by
            refine C.plug_topDown_replace hpo (hF_eq ▸ hF_td) ?_
            have hAtd := RichFormula.topDown_of_prom_frozen_zero hP_td.1 hP_td.2.2.1
            have hBtd := RichFormula.topDown_of_prom_frozen_zero hP_td.2.1 hP_td.2.2.2
            cases tag with
            | none => exact absurd rfl htag_ne
            | _ => exact ⟨hAtd, hBtd⟩
          have hFn_vb : F_next.ValidBounds K_sz := by
            have hvb' : (C.plug P).ValidBounds K_sz := hF_eq ▸ hF_vb
            exact C.plug_validBounds_replace hpo hvb' le_rfl hvb_tag
          have hFn_g1 : F_next.PromInvariant F_next.eval := by
            rw [hFn_eval]
            have hg1' : (C.plug P).PromInvariant F.eval := by rwa [← hF_eq]
            exact C.plug_promInvariant_replace hg1' hg1_tag (fun _ _ => rfl)
          have hFn_fdeg : F_next.FrozenDegLt r_cur := by
            have h1 : (C.plug P).FrozenDegLt r_cur := hF_eq ▸ hF_frz
            have hP_fdeg : P.FrozenDegLt r_cur := by
              have aux : ∀ (Ctx : RichCtx U) (H : RichFormula U), (Ctx.plug H).FrozenDegLt r_cur → H.FrozenDegLt r_cur := by
                intro Ctx H; induction Ctx with
                | hole => exact id
                | xorL _ _ ih => exact fun h => ih h.1
                | xorR _ _ ih => exact fun h => ih h.2
                | mulL _ _ _ ih => exact fun h => ih h.1
                | mulR _ _ _ ih => exact fun h => ih h.2
              exact aux C P h1
            exact C.plug_frozenDegLt_replace h1 hP_fdeg
          have hres := ih (F_next.andSize + F_next.unmarkedCount) (by omega) F_next c_U le_rfl
            (by omega) (C.plug_allNonDeg_retag (hF_eq ▸ hF_nd)) hFn_td hFn_vb hFn_g1 hFn_fdeg
            (by rw [hFn_frz]; exact hSfrz_cap) (by rw [hFn_frz, hFn_sz]; exact hbud)
            (by rw [hFn_frz, hFn_sz]; exact hdeff_nn)
            (fun cz hcz => hc₀_le cz (hFn_eval ▸ hcz))
          rwa [hFn_eval] at hres
        have hP_hb : P.andSize ≤ C.holeBound K_sz :=
          C.plug_andSize_le_holeBound hpo (hF_eq ▸ hF_vb) (hF_eq ▸ hF_sz)
        have hP_g1 : P.PromInvariant F.eval := C.plug_promInvariant_hole (hF_eq ▸ hF_g1)
        -- **Step 1: Promote-First `(P1)/(P2)` BEFORE Type-K/Type-F classification!**
        by_cases hP1 : Δ_eff < (min A.andSize B.andSize : ℝ)
        · have hA_gt : Δ_eff < (A.andSize : ℝ) :=
            lt_of_lt_of_le hP1 (by exact_mod_cast min_le_left A.andSize B.andSize)
          have hB_gt : Δ_eff < (B.andSize : ℝ) :=
            lt_of_lt_of_le hP1 (by exact_mod_cast min_le_right A.andSize B.andSize)
          exact promote_P .full (by decide)
            ⟨RichFormula.validBounds_of_promCount_zero hP_td.1,
             RichFormula.validBounds_of_promCount_zero hP_td.2.1⟩
            ⟨fun u hu => ⟨hA_one_of_B_gt hB_gt u hu, hB_one_of_A_gt hA_gt u hu⟩, hP_g1.1, hP_g1.2⟩
        · by_cases hP2 : Δ_eff < (max A.andSize B.andSize : ℝ)
          · by_cases hAB : A.andSize ≤ B.andSize
            · have hB_gt : Δ_eff < (B.andSize : ℝ) := by
                have hm : max (A.andSize : ℝ) (B.andSize : ℝ) = (B.andSize : ℝ) :=
                  max_eq_right (Nat.cast_le.mpr hAB)
                rwa [hm] at hP2
              exact promote_P (.halfL A.andSize) (fun h => by cases h)
                ⟨le_rfl, by simp only [P, RichFormula.andSize_mul] at hP_hb; omega,
                 RichFormula.validBounds_of_promCount_zero hP_td.1,
                 RichFormula.validBounds_of_promCount_zero hP_td.2.1⟩
                ⟨hA_one_of_B_gt hB_gt, hP_g1.1, hP_g1.2⟩
            · have hBA : B.andSize ≤ A.andSize := le_of_not_ge hAB
              have hA_gt : Δ_eff < (A.andSize : ℝ) := by
                have hm : max (A.andSize : ℝ) (B.andSize : ℝ) = (A.andSize : ℝ) :=
                  max_eq_left (Nat.cast_le.mpr hBA)
                rwa [hm] at hP2
              exact promote_P (.halfR B.andSize) (fun h => by cases h)
                ⟨le_rfl, by simp only [P, RichFormula.andSize_mul] at hP_hb; omega,
                 RichFormula.validBounds_of_promCount_zero hP_td.1,
                 RichFormula.validBounds_of_promCount_zero hP_td.2.1⟩
                ⟨hB_one_of_A_gt hA_gt, hP_g1.1, hP_g1.2⟩
          · -- **Both children satisfy `≤ Δ_eff` ⇒ `t ≤ 2 * Δ_eff + 1` ⇒ `p ≤ 2 * δ_eff + 1 / M₂`!**
            have hA_le : (A.andSize : ℝ) ≤ Δ_eff :=
              le_trans (by exact_mod_cast le_max_left A.andSize B.andSize) (le_of_not_gt hP2)
            have hB_le : (B.andSize : ℝ) ≤ Δ_eff :=
              le_trans (by exact_mod_cast le_max_right A.andSize B.andSize) (le_of_not_gt hP2)
            have hp_deff : p ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (M₂ : ℝ) := by
              have ht_le : (t : ℝ) ≤ 2 * Δ_eff + 1 := by
                have ht_eq : (t : ℝ) = (A.andSize : ℝ) + (B.andSize : ℝ) + 1 := by
                  change ((A.andSize + B.andSize + 1 : ℕ) : ℝ) = _; push_cast; ring
                linarith only [ht_eq, hA_le, hB_le]
              have hΔ_eff_le : Δ_eff ≤ (δ_hi + β₀ * f - (1 - μ₀) * k) * (K_sz : ℝ) := by
                have hid : (δ_hi + β₀ * f - (1 - μ₀) * k) * (K_sz : ℝ) =
                    δ_hi * (K_sz : ℝ) + β₀ * (S_frz : ℝ) - (1 - μ₀) * (S_elim : ℝ) := by
                  dsimp only [f, k]; field_simp
                dsimp only [Δ_eff]; linarith only [hΔ_le, hid]
              have h1 : (t : ℝ) ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) * (K_sz : ℝ) + 1 := by
                linarith only [ht_le, hΔ_eff_le]
              have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hK_pos)
              have hrhs : (2 * (δ_hi + β₀ * f - (1 - μ₀) * k) * (K_sz : ℝ) + 1) / (K_sz : ℝ) =
                  2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (K_sz : ℝ) := by field_simp
              dsimp only [p]; linarith only [hdiv, hrhs, hinvK_le]
            -- **Step 2: Classify `P` as Type K vs Type F!**
            have hpK : p * (K_sz : ℝ) = (t : ℝ) := by dsimp only [p]; field_simp
            -- Reusable tail: simplify `F_rep := C₁.plug H_rep`, handle overshoot or recurse!
            have finish_rep : ∀ (a₁ : U) (W₁ : Submodule F2 U) (c₁ : ℕ) (H_rep : RichFormula W₁),
                Module.finrank F2 U ≤ Module.finrank F2 W₁ + c₁ →
                (∀ w : W₁, H_rep.eval w = P.eval (a₁ + w.val)) →
                H_rep.andSize ≤ t →
                H_rep.andSize + H_rep.unmarkedCount < t + t →
                H_rep.TopDown →
                H_rep.ValidBounds (C.holeBound K_sz) →
                H_rep.PromInvariant (fun w : W₁ => F.eval (a₁ + w.val)) →
                H_rep.FrozenDegLt r_cur →
                ((S_frz + H_rep.frozenSize : ℕ) : ℝ) ≤ f_cap * (K_sz : ℝ) →
                ((c_U + c₁ : ℕ) : ℝ) ≤
                  β₀ * ((S_frz + H_rep.frozenSize : ℕ) : ℝ) +
                    μ₀ * ((K_sz - (C.ctxSize + H_rep.andSize) : ℕ) : ℝ) →
                ((c_U + c₁ : ℕ) : ℝ) ≤ G_cert * (K_sz : ℝ) →
                ∃ c_add : ℕ, HasDegLtRestriction F.eval R_out c_add ∧
                  ((c_U + c_add : ℕ) : ℝ) ≤ G_cert * (K_sz : ℝ) := by
              intro a₁ W₁ c₁ H_rep hdim₁ hH_ev hH_le hH_lt hH_td hH_vb hH_g1 hH_fdeg
                hH_cap hH_bud hH_over_bd
              let C₁ : RichCtx W₁ := C.restrictSub a₁ W₁
              let F_rep : RichFormula W₁ := C₁.plug H_rep
              let F_next : RichFormula W₁ := F_rep.simplifyConst
              have hFsub_eq : F.restrictSub a₁ W₁ = C₁.plug (P.restrictSub a₁ W₁) := by
                rw [hF_eq, C.restrictSub_plug a₁ W₁ P]
              have hFrep_eval : ∀ w : W₁, F_rep.eval w = F.eval (a₁ + w.val) := fun w => by
                rw [← F.restrictSub_eval a₁ W₁ w, hFsub_eq]
                refine C₁.plug_eval_congr ?_
                rw [RichFormula.restrictSub_eval]; exact hH_ev w
              have hFn_eval : ∀ w : W₁, F_next.eval w = F.eval (a₁ + w.val) := fun w =>
                (F_rep.simplifyConst_eval w).trans (hFrep_eval w)
              have hFrep_sz : F_rep.andSize = C.ctxSize + H_rep.andSize := by
                rw [C₁.plug_andSize, richCtx_restrictSub_ctxSize]
              have hF_sz_eq : F.andSize = C.ctxSize + t := by rw [hF_eq, C.plug_andSize]
              have hFrep_frz : F_rep.frozenSize = S_frz + H_rep.frozenSize := by
                rw [C₁.plug_frozenSize, richCtx_restrictSub_ctxFrozenSize]
                have h3 : S_frz = C.ctxFrozenSize := by
                  dsimp only [S_frz]; rw [hF_eq, C.plug_frozenSize, hP_frz0, add_zero]
                omega
              have hFrep_unm : F_rep.unmarkedCount = C.ctxUnmarked + H_rep.unmarkedCount := by
                rw [C₁.plug_unmarkedCount, richCtx_restrictSub_ctxUnmarked]
              have hF_unm_eq : F.unmarkedCount = C.ctxUnmarked + t := by
                rw [hF_eq, C.plug_unmarkedCount, hP_unm_eq]
              have hbud_rep : ((c_U + c₁ : ℕ) : ℝ) ≤
                  β₀ * (F_rep.frozenSize : ℝ) + μ₀ * ((K_sz - F_rep.andSize : ℕ) : ℝ) := by
                rwa [hFrep_frz, hFrep_sz]
              have hbud_next := budget_simplify F_rep (c_U + c₁) (by omega) hbud_rep
              have hc₀_next : ∀ cz : ℕ, HasConstRestriction F_next.eval 0 cz → c₀ ≤ (c_U + c₁) + cz := by
                intro cz hcz
                have hcz' : HasConstRestriction (fun w : W₁ => F.eval (a₁ + w.val)) 0 cz := by
                  rwa [funext hFn_eval] at hcz
                have := hc₀_le (c₁ + cz) (hasConstRestriction_trans_subspace a₁ W₁ hdim₁ hcz'); omega
              by_cases hOver : (Δ : ℝ) + β₀ * (F_next.frozenSize : ℝ) <
                  (1 - μ₀) * ((K_sz - F_next.andSize : ℕ) : ℝ)
              · have hall1 := const_one_of_neg_deff F_next (c_U + c₁)
                  (le_trans F_rep.simplifyConst_andSize_le (by omega)) hbud_next hOver hc₀_next
                refine ⟨c₁, ⟨a₁, W₁, hdim₁, ?_⟩, hH_over_bd⟩
                have hfn : (fun w : W₁ => F.eval (a₁ + w.val)) = fun _ => 1 :=
                  funext fun w => (hFn_eval w).symm.trans (hall1 w)
                rw [hfn]; exact IsSumOfAffineProducts.of_const (R_out - 1) 1
              · have hFn_lt : F_next.andSize + F_next.unmarkedCount < m := by
                  have hsc1 : F_next.andSize ≤ F_rep.andSize := F_rep.simplifyConst_andSize_le
                  have hsc2 : F_next.unmarkedCount ≤ F_rep.unmarkedCount := F_rep.simplifyConst_unmarkedCount_le
                  omega
                have hFrep_td : F_rep.TopDown :=
                  C₁.plug_topDown_replace (C.restrictSub_promOnly a₁ W₁ hpo)
                    (hFsub_eq ▸ F.restrictSub_topDown a₁ W₁ hF_td) hH_td
                have hFrep_vb : F_rep.ValidBounds K_sz :=
                  C₁.plug_validBounds_replace (C.restrictSub_promOnly a₁ W₁ hpo)
                    (hFsub_eq ▸ F.restrictSub_validBounds a₁ W₁ hF_vb)
                    (by rw [P.restrictSub_andSize]; exact hH_le)
                    (by rwa [C.restrictSub_holeBound])
                have hFrep_g1 : F_rep.PromInvariant F_next.eval := by
                  have hev : (fun w : W₁ => F.eval (a₁ + w.val)) = F_next.eval :=
                    funext fun w => (hFn_eval w).symm
                  have h1 : (C₁.plug (P.restrictSub a₁ W₁)).PromInvariant F_next.eval := by
                    rw [← hFsub_eq, ← hev]; exact F.restrictSub_promInvariant a₁ W₁ hF_g1
                  exact C₁.plug_promInvariant_replace h1 (hev ▸ hH_g1) fun w _ => by
                    rw [RichFormula.restrictSub_eval]; exact (hH_ev w).symm
                have hFrep_fdeg : F_rep.FrozenDegLt r_cur :=
                  C₁.plug_frozenDegLt_replace (hFsub_eq ▸ F.restrictSub_frozenDegLt a₁ W₁ hF_frz) hH_fdeg
                have hFn_cap : (F_next.frozenSize : ℝ) ≤ f_cap * (K_sz : ℝ) := by
                  have hle : (F_next.frozenSize : ℝ) ≤ ((S_frz + H_rep.frozenSize : ℕ) : ℝ) := by
                    rw [← hFrep_frz]; exact_mod_cast F_rep.simplifyConst_frozenSize_le
                  linarith only [hle, hH_cap]
                obtain ⟨c_add, hdeg, hc⟩ := ih (F_next.andSize + F_next.unmarkedCount) hFn_lt F_next
                  (c_U + c₁) le_rfl (le_trans F_rep.simplifyConst_andSize_le (by omega))
                  F_rep.simplifyConst_allNonDeg (F_rep.simplifyConst_topDown hFrep_td)
                  (F_rep.simplifyConst_validBounds hFrep_td hFrep_vb)
                  (F_rep.simplifyConst_promInvariant hFrep_g1)
                  (F_rep.simplifyConst_frozenDegLt hFrep_fdeg)
                  hFn_cap hbud_next (le_of_not_gt hOver) hc₀_next
                have hdeg' : HasDegLtRestriction (fun w : W₁ => F.eval (a₁ + w.val)) R_out c_add := by
                  rwa [funext hFn_eval] at hdeg
                refine ⟨c₁ + c_add, hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hdeg', ?_⟩
                have heq : c_U + (c₁ + c_add) = c_U + c₁ + c_add := by omega
                rwa [heq]
            by_cases hTypeK : (affConstCodim P.toFormula.eval 0 : ℝ) ≤ μ₀ * (t : ℝ)
            · -- **Type K:** `c₀(P) ≤ μ₀ * t`!
              have hP_has0 : ∃ u : U, P.toFormula.eval u = 0 := by
                rcases hP_nd.1.1 with ⟨u, hu⟩
                exact ⟨u, by change A.eval u * B.eval u = 0; rw [hu, zero_mul]⟩
              by_cases hK0 : (1 - μ₀) * (t : ℝ) ≤ Δ_eff
              · -- **Subcase K0 (`(1 - μ₀) * t ≤ Δ_eff`):** Kill `P ≡ 0` and recurse!
                obtain ⟨a₁, W₁, hdim₁, hP0⟩ := affConstCodim_spec hP_has0
                set c₁ : ℕ := affConstCodim P.toFormula.eval 0
                have hF_sz_eq : F.andSize = C.ctxSize + t := by rw [hF_eq, C.plug_andSize]
                have hk'_deff : (1 - μ₀) * (k + p) ≤ δ_hi + β₀ * f := by
                  have h1 : (1 - μ₀) * ((S_elim : ℝ) + (t : ℝ)) ≤ δ_hi * (K_sz : ℝ) + β₀ * (S_frz : ℝ) := by
                    dsimp only [Δ_eff] at hK0; linarith only [hK0, hΔ_le]
                  have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hK_pos)
                  have hlhs : (1 - μ₀) * ((S_elim : ℝ) + (t : ℝ)) / (K_sz : ℝ) = (1 - μ₀) * (k + p) := by
                    dsimp only [k, p]; ring
                  have hrhs : (δ_hi * (K_sz : ℝ) + β₀ * (S_frz : ℝ)) / (K_sz : ℝ) = δ_hi + β₀ * f := by
                    dsimp only [f]; field_simp
                  linarith only [hdiv, hlhs, hrhs]
                have h3 := hE3 f (k + p) hf_nn hf_le_cap (by linarith) (by linarith) hk'_deff
                have hterm : 0 ≤ 1 / (q₂ : ℝ) + 1 / (M₂ : ℝ) := by positivity
                have h3K : (β₀ * f + μ₀ * (k + p)) * (K_sz : ℝ) ≤ G_cert * (K_sz : ℝ) :=
                  mul_le_mul_of_nonneg_right (by linarith only [h3, hterm]) (le_of_lt hK_pos)
                have hc₁_p : (c₁ : ℝ) ≤ μ₀ * (p * (K_sz : ℝ)) := by rwa [hpK]
                refine finish_rep a₁ W₁ c₁ (.aff 0 0) hdim₁
                  (fun w => by simp only [RichFormula.eval_aff, LinearMap.zero_apply, add_zero]; exact (hP0 w).symm)
                  (by simp) (by simp only [RichFormula.andSize_aff, RichFormula.unmarkedCount]; omega)
                  trivial trivial trivial trivial
                  (by simpa [RichFormula.frozenSize] using hSfrz_cap)
                  (by simp only [RichFormula.frozenSize, RichFormula.andSize_aff, add_zero]
                      have hnat : K_sz - C.ctxSize = S_elim + t := by omega
                      rw [hnat]; push_cast; linarith only [hbud, hTypeK])
                  (by push_cast; linarith only [hbud_f, hc₁_p, h3K])
              · -- **Exit 4 (`K3`):** `(1 - μ₀) * t > Δ_eff` ⇒ take `min(K3-Kill, K3-IH)`!
                push Not at hK0
                have h4 := hE4 f k p hf_nn hf_le_cap hk_nn hp_nn hfkp_le1 hfk_deff hp_deff
                by_cases hKillCheaper : β₀ * f + μ₀ * k + μ₀ * p ≤ β₀ * f + μ₀ * k + α_k * (1 - f - k)
                · -- **K3-Kill:** kill `P ≡ 0` at codim `c₁ ≤ μ₀ * t`, forcing `F ≡ 1`!
                  obtain ⟨a₁, W₁, hdim₁, hP0⟩ := affConstCodim_spec hP_has0
                  set c₁ : ℕ := affConstCodim P.toFormula.eval 0
                  let C₁ : RichCtx W₁ := C.restrictSub a₁ W₁
                  let F_zero : RichFormula W₁ := C₁.plug (.aff 0 0)
                  have hFsub_eq : F.restrictSub a₁ W₁ = C₁.plug (P.restrictSub a₁ W₁) := by
                    rw [hF_eq, C.restrictSub_plug a₁ W₁ P]
                  have hFz_eval : ∀ w : W₁, F_zero.eval w = F.eval (a₁ + w.val) := fun w => by
                    rw [← F.restrictSub_eval a₁ W₁ w, hFsub_eq]
                    refine C₁.plug_eval_congr ?_
                    simp only [RichFormula.eval_aff, LinearMap.zero_apply, add_zero, RichFormula.restrictSub_eval]
                    exact (hP0 w).symm
                  have hFz_sz : F_zero.andSize + t = F.andSize := by
                    rw [C₁.plug_andSize, richCtx_restrictSub_ctxSize, hF_eq, C.plug_andSize]; simp [t]
                  have hFz_frz : F_zero.frozenSize = S_frz := by
                    rw [C₁.plug_frozenSize, richCtx_restrictSub_ctxFrozenSize]
                    dsimp only [S_frz]; rw [hF_eq, C.plug_frozenSize, hP_frz0]; simp [RichFormula.frozenSize]
                  have hnat : K_sz - F_zero.andSize = S_elim + t := by omega
                  have hbud_zero : ((c_U + c₁ : ℕ) : ℝ) ≤
                      β₀ * (F_zero.frozenSize : ℝ) + μ₀ * ((K_sz - F_zero.andSize : ℕ) : ℝ) := by
                    rw [hFz_frz, hnat]; push_cast; linarith only [hbud, hTypeK]
                  have hneg : (Δ : ℝ) + β₀ * (F_zero.frozenSize : ℝ) <
                      (1 - μ₀) * ((K_sz - F_zero.andSize : ℕ) : ℝ) := by
                    rw [hFz_frz, hnat]; push_cast; dsimp only [Δ_eff] at hK0; linarith only [hK0]
                  have hc₀_zero : ∀ cz : ℕ, HasConstRestriction F_zero.eval 0 cz → c₀ ≤ (c_U + c₁) + cz := by
                    intro cz hcz
                    have hcz' : HasConstRestriction (fun w : W₁ => F.eval (a₁ + w.val)) 0 cz := by
                      rwa [funext hFz_eval] at hcz
                    have := hc₀_le (c₁ + cz) (hasConstRestriction_trans_subspace a₁ W₁ hdim₁ hcz'); omega
                  have hall1 := const_one_of_neg_deff F_zero (c_U + c₁) (by omega) hbud_zero hneg hc₀_zero
                  refine ⟨c₁, ⟨a₁, W₁, hdim₁, ?_⟩, ?_⟩
                  · have hfn : (fun w : W₁ => F.eval (a₁ + w.val)) = fun _ => 1 :=
                      funext fun w => (hFz_eval w).symm.trans (hall1 w)
                    rw [hfn]; exact IsSumOfAffineProducts.of_const (R_out - 1) 1
                  · rw [min_eq_left hKillCheaper] at h4
                    have h4K := mul_le_mul_of_nonneg_right h4 (le_of_lt hK_pos)
                    have hc₁_p : (c₁ : ℝ) ≤ μ₀ * (p * (K_sz : ℝ)) := by rwa [hpK]
                    push_cast; linarith only [hbud_f, hc₁_p, h4K]
                · -- **K3-IH:** apply `hIH` to all unfrozen non-`𝒢` subformulas!
                  obtain ⟨c_ih, hdeg_ih, hc_ih⟩ := ih_unfrozen_Rout F hF_td hF_frz hSink
                  refine ⟨c_ih, hdeg_ih, ?_⟩
                  rw [min_eq_right (le_of_not_ge hKillCheaper)] at h4
                  have h4K := mul_le_mul_of_nonneg_right h4 (le_of_lt hK_pos)
                  have hrem_eq : ((F.andSize - S_frz : ℕ) : ℝ) = (1 - f - k) * (K_sz : ℝ) := by
                    have h1 : (F.andSize - S_frz) + S_frz + S_elim = K_sz := by
                      have := F.frozenSize_le_andSize; omega
                    have h1r : ((F.andSize - S_frz : ℕ) : ℝ) + (S_frz : ℝ) + (S_elim : ℝ) = (K_sz : ℝ) := by
                      exact_mod_cast h1
                    have h2 : (1 - f - k) * (K_sz : ℝ) = (K_sz : ℝ) - (S_frz : ℝ) - (S_elim : ℝ) := by
                      dsimp only [f, k]; field_simp
                    linarith only [h1r, h2]
                  change (c_ih : ℝ) ≤ α_k * ((F.andSize - S_frz : ℕ) : ℝ) at hc_ih
                  rw [hrem_eq] at hc_ih
                  push_cast; linarith only [hbud_f, hc_ih, h4K]
            · -- **Type F:** `μ₀ * t < c₀(P)` ⇒ invoke Super-Kill Dichotomy (Theorem 2)!
              push Not at hTypeK
              have ht_toF : A.toFormula.andSize + B.toFormula.andSize + 1 = t := rfl
              have hF_sz_eq : F.andSize = C.ctxSize + t := by rw [hF_eq, C.plug_andSize]
              rcases hSK U A.toFormula B.toFormula hP_nd.1 hP_nd.2.1 hP_big hTypeK with
                ⟨a₁, W₁, c₁, hdim₁, hc₁, hdeg₁⟩ |
                ⟨a₁, W₁, c₁, rem, hdim₁, hc₁, hrem_le, hdrop, heval₁⟩ |
                ⟨a₁, W₁, c₁, frz, hdim₁, hc₁, hfrz_lt, hdeg₁, heval₁⟩
              · -- **`Comb (1, 1)` — Pure Freeze!**
                rw [ht_toF] at hc₁
                let C₁ : RichCtx W₁ := C.restrictSub a₁ W₁
                let P_sub : SharedMultFormula W₁ := P.toFormula.restrictSub a₁ W₁
                have hPsub_sz : P_sub.andSize = t := P.toFormula.restrictSub_andSize a₁ W₁
                have hPsub_deg : IsSumOfAffineProducts (r_cur - 1) P_sub.eval := by
                  have hfn : P_sub.eval = fun w : W₁ => A.toFormula.eval (a₁ + w.val) * B.toFormula.eval (a₁ + w.val) :=
                    funext fun w => by rw [SharedMultFormula.restrictSub_eval]; rfl
                  rw [hfn]; exact hdeg₁
                by_cases hCap : f_cap * (K_sz : ℝ) ≤ ((S_frz + t : ℕ) : ℝ)
                · -- **Exit 1: Freeze-Cap Stop!**
                  let F_frz : RichFormula W₁ := C₁.plug (.frozen P_sub)
                  have hFsub_eq : F.restrictSub a₁ W₁ = C₁.plug (P.restrictSub a₁ W₁) := by
                    rw [hF_eq, C.restrictSub_plug a₁ W₁ P]
                  have hFfrz_eval : ∀ w : W₁, F_frz.eval w = F.eval (a₁ + w.val) := fun w => by
                    rw [← F.restrictSub_eval a₁ W₁ w, hFsub_eq]
                    refine C₁.plug_eval_congr ?_
                    rw [RichFormula.eval_frozen, SharedMultFormula.restrictSub_eval, RichFormula.restrictSub_eval]; rfl
                  have hFfrz_sz : F_frz.andSize = F.andSize := by
                    rw [C₁.plug_andSize, richCtx_restrictSub_ctxSize]; change C.ctxSize + P_sub.andSize = _; omega
                  have hFfrz_frz : F_frz.frozenSize = S_frz + t := by
                    rw [C₁.plug_frozenSize, richCtx_restrictSub_ctxFrozenSize]
                    have h3 : S_frz = C.ctxFrozenSize := by
                      dsimp only [S_frz]; rw [hF_eq, C.plug_frozenSize, hP_frz0, add_zero]
                    change C.ctxFrozenSize + P_sub.andSize = _; omega
                  have hFfrz_prom : F_frz.promCount = F.promCount := by
                    rw [C₁.plug_promCount, richCtx_restrictSub_ctxProm]
                    have h3 : F.promCount = C.ctxProm := by
                      rw [hF_eq, C.plug_promCount, hP_prom0, add_zero]
                    simp [RichFormula.promCount, h3]
                  have hFfrz_td : F_frz.TopDown :=
                    C₁.plug_topDown_replace (C.restrictSub_promOnly a₁ W₁ hpo)
                      (hFsub_eq ▸ F.restrictSub_topDown a₁ W₁ hF_td) trivial
                  have hFfrz_fdeg : F_frz.FrozenDegLt r_cur :=
                    C₁.plug_frozenDegLt_replace (hFsub_eq ▸ F.restrictSub_frozenDegLt a₁ W₁ hF_frz) hPsub_deg
                  obtain ⟨c_ih, hdeg_ih, hc_ih⟩ := ih_unfrozen_Rout F_frz hFfrz_td hFfrz_fdeg (by omega)
                  have hdeg' : HasDegLtRestriction (fun w : W₁ => F.eval (a₁ + w.val)) R_out c_ih := by
                    rwa [funext hFfrz_eval] at hdeg_ih
                  refine ⟨c₁ + c_ih, hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hdeg', ?_⟩
                  have hcap_fp : f_cap ≤ f + p := by
                    dsimp only [f, p]; rw [← add_div, le_div_iff₀ hK_pos]; push_cast at hCap; linarith
                  have h1 := hE1 f k p hf_nn hf_le_cap hk_nn hp_nn hfkp_le1 hfk_deff hcap_fp
                  have h1K := mul_le_mul_of_nonneg_right h1 (le_of_lt hK_pos)
                  have hrem_eq : ((F_frz.andSize - F_frz.frozenSize : ℕ) : ℝ) = (1 - f - p - k) * (K_sz : ℝ) := by
                    rw [hFfrz_sz, hFfrz_frz]
                    have hsum : (F.andSize - (S_frz + t)) + S_frz + t + S_elim = K_sz := by omega
                    have hsumr : ((F.andSize - (S_frz + t) : ℕ) : ℝ) + (S_frz : ℝ) + (t : ℝ) + (S_elim : ℝ) =
                        (K_sz : ℝ) := by exact_mod_cast hsum
                    have hid : (1 - f - p - k) * (K_sz : ℝ) = (K_sz : ℝ) - (S_frz : ℝ) - (t : ℝ) - (S_elim : ℝ) := by
                      dsimp only [f, p, k]; field_simp
                    linarith only [hsumr, hid]
                  rw [hrem_eq] at hc_ih
                  have hc₁_p : (c₁ : ℝ) ≤ β₀ * (p * (K_sz : ℝ)) := by rwa [hpK]
                  push_cast; linarith only [hbud_f, hc₁_p, hc_ih, h1K]
                · -- Below freeze cap: use `finish_rep`!
                  push Not at hCap
                  have hfp_cap : f + p ≤ f_cap := by
                    dsimp only [f, p]; rw [← add_div, div_le_iff₀ hK_pos]; push_cast at hCap; linarith
                  have h3 := hE3 (f + p) k (by linarith) hfp_cap hk_nn (by linarith)
                    (by nlinarith only [hfk_deff, hβ₀_nn, hp_nn])
                  have hterm : 0 ≤ 1 / (q₂ : ℝ) + 1 / (M₂ : ℝ) := by positivity
                  have h3K := mul_le_mul_of_nonneg_right
                    (by linarith only [h3, hterm] : β₀ * (f + p) + μ₀ * k ≤ G_cert) (le_of_lt hK_pos)
                  have hc₁_p : (c₁ : ℝ) ≤ β₀ * (p * (K_sz : ℝ)) := by rwa [hpK]
                  refine finish_rep a₁ W₁ c₁ (.frozen P_sub) hdim₁
                    (fun w => by rw [RichFormula.eval_frozen, SharedMultFormula.restrictSub_eval]; rfl)
                    (by change P_sub.andSize ≤ t; omega)
                    (by change P_sub.andSize + 0 < t + t; omega)
                    trivial trivial trivial hPsub_deg
                    (by change ((S_frz + P_sub.andSize : ℕ) : ℝ) ≤ _; rw [hPsub_sz]; exact le_of_lt hCap)
                    (by change ((c_U + c₁ : ℕ) : ℝ) ≤ β₀ * ((S_frz + P_sub.andSize : ℕ) : ℝ) +
                          μ₀ * ((K_sz - (C.ctxSize + P_sub.andSize) : ℕ) : ℝ)
                        rw [hPsub_sz, ← hF_sz_eq]; push_cast; linarith only [hbud, hc₁])
                    (by push_cast; linarith only [hbud_f, hc₁_p, h3K])
              · -- **`Comb (2, *)` — `A`-Elimination Super-Kill!**
                rw [ht_toF] at hc₁ hrem_le hdrop
                have hrem_lt_t : rem.andSize < t := by
                  have hpos : (0 : ℝ) < ((t - rem.andSize : ℕ) : ℝ) := by
                    have h1 : (0 : ℝ) ≤ μ₀ * (t : ℝ) := mul_nonneg hμ₀_nn (Nat.cast_nonneg _)
                    linarith only [hdrop, h1]
                  have hnat : 0 < t - rem.andSize := by exact_mod_cast hpos
                  omega
                have h5 := hE5 f k p hf_nn hf_le_cap hk_nn hp_nn hfkp_le1 hfk_deff hp_deff
                have h5K := mul_le_mul_of_nonneg_right h5 (le_of_lt hK_pos)
                have hc₁_p : (c₁ : ℝ) ≤ max c₂a c₁₂ * (p * (K_sz : ℝ)) := by
                  rw [hpK]; exact le_trans hc₁ (mul_le_mul_of_nonneg_right (le_max_left c₂a c₁₂) (Nat.cast_nonneg _))
                refine finish_rep a₁ W₁ c₁ (RichFormula.ofShared rem) hdim₁
                  (fun w => by rw [RichFormula.ofShared_eval]; exact heval₁ w)
                  (by rw [RichFormula.ofShared_andSize]; exact hrem_le)
                  (by rw [RichFormula.ofShared_andSize, RichFormula.ofShared_unmarkedCount]; omega)
                  (RichFormula.ofShared_topDown rem) (RichFormula.ofShared_validBounds _ rem)
                  (RichFormula.ofShared_promInvariant _ rem) (RichFormula.ofShared_frozenDegLt r_cur rem)
                  (by rw [RichFormula.ofShared_frozenSize, add_zero]; exact hSfrz_cap)
                  (by rw [RichFormula.ofShared_frozenSize, add_zero, RichFormula.ofShared_andSize]
                      have hnat : K_sz - (C.ctxSize + rem.andSize) = S_elim + (t - rem.andSize) := by omega
                      rw [hnat]; push_cast
                      have hc₁_μ : (c₁ : ℝ) ≤ μ₀ * ((t - rem.andSize : ℕ) : ℝ) := by
                        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
                        nlinarith only [hc₁, hc₂a_le, hdrop, hμ₀_nn, ht_nn]
                      linarith only [hbud, hc₁_μ])
                  (by push_cast; linarith only [hbud_f, hc₁_p, h5K])
              · -- **`Comb (1, 2)` — `B`-Elimination + Free `A`-Freeze Super-Kill!**
                rw [ht_toF] at hc₁ hfrz_lt
                set d_f : ℕ := frz.andSize
                set d_k : ℕ := t - d_f
                have hdf_lt_t : d_f < t := by omega
                have h5 := hE5 f k p hf_nn hf_le_cap hk_nn hp_nn hfkp_le1 hfk_deff hp_deff
                have h5K := mul_le_mul_of_nonneg_right h5 (le_of_lt hK_pos)
                have hc₁_maxp : (c₁ : ℝ) ≤ max c₂a c₁₂ * (p * (K_sz : ℝ)) := by
                  rw [hpK]; exact le_trans hc₁ (mul_le_mul_of_nonneg_right (le_max_right c₂a c₁₂) (Nat.cast_nonneg _))
                -- Split-cost accounting: `β₀ * d_f + μ₀ * d_k ≥ c₁`!
                have hsplit_c : (c₁ : ℝ) ≤ β₀ * (d_f : ℝ) + μ₀ * (d_k : ℝ) := by
                  have hsum : (d_f : ℝ) + (d_k : ℝ) = (t : ℝ) := by
                    have : d_f + d_k = t := by omega
                    exact_mod_cast this
                  have h2df : (2 : ℝ) * (d_f : ℝ) ≤ (t : ℝ) := by
                    have : 2 * d_f ≤ t := by omega
                    exact_mod_cast this
                  have hdk_eq : (d_k : ℝ) = (t : ℝ) - (d_f : ℝ) := by linarith only [hsum]
                  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
                  rw [hdk_eq]
                  nlinarith only [hc₁, hc₁₂_avg, h2df, hβ₀_le_μ₀, ht_nn]
                by_cases hCap12 : f_cap * (K_sz : ℝ) ≤ ((S_frz + d_f : ℕ) : ℝ)
                · -- **Exit 2: `Comb (1, 2)` Freeze-Cap Stop (or Exit 5 if already overshot)!**
                  let C₁ : RichCtx W₁ := C.restrictSub a₁ W₁
                  let F_rep : RichFormula W₁ := C₁.plug (.frozen frz)
                  have hFsub_eq : F.restrictSub a₁ W₁ = C₁.plug (P.restrictSub a₁ W₁) := by
                    rw [hF_eq, C.restrictSub_plug a₁ W₁ P]
                  have hFrep_eval : ∀ w : W₁, F_rep.eval w = F.eval (a₁ + w.val) := fun w => by
                    rw [← F.restrictSub_eval a₁ W₁ w, hFsub_eq]
                    refine C₁.plug_eval_congr ?_
                    rw [RichFormula.eval_frozen, RichFormula.restrictSub_eval]; exact heval₁ w
                  have hFrep_sz : F_rep.andSize + d_k = F.andSize := by
                    rw [C₁.plug_andSize, richCtx_restrictSub_ctxSize]; change C.ctxSize + d_f + d_k = _; omega
                  have hFrep_frz : F_rep.frozenSize = S_frz + d_f := by
                    rw [C₁.plug_frozenSize, richCtx_restrictSub_ctxFrozenSize]
                    have h3 : S_frz = C.ctxFrozenSize := by
                      dsimp only [S_frz]; rw [hF_eq, C.plug_frozenSize, hP_frz0, add_zero]
                    change C.ctxFrozenSize + d_f = _; omega
                  have hFrep_prom : F_rep.promCount = F.promCount := by
                    rw [C₁.plug_promCount, richCtx_restrictSub_ctxProm]
                    have h3 : F.promCount = C.ctxProm := by
                      rw [hF_eq, C.plug_promCount, hP_prom0, add_zero]
                    simp [RichFormula.promCount, h3]
                  have hFrep_td : F_rep.TopDown :=
                    C₁.plug_topDown_replace (C.restrictSub_promOnly a₁ W₁ hpo)
                      (hFsub_eq ▸ F.restrictSub_topDown a₁ W₁ hF_td) trivial
                  have hFrep_fdeg : F_rep.FrozenDegLt r_cur :=
                    C₁.plug_frozenDegLt_replace (hFsub_eq ▸ F.restrictSub_frozenDegLt a₁ W₁ hF_frz) hdeg₁
                  obtain ⟨c_ih, hdeg_ih, hc_ih⟩ := ih_unfrozen_Rout F_rep hFrep_td hFrep_fdeg (by omega)
                  have hdeg' : HasDegLtRestriction (fun w : W₁ => F.eval (a₁ + w.val)) R_out c_ih := by
                    rwa [funext hFrep_eval] at hdeg_ih
                  refine ⟨c₁ + c_ih, hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hdeg', ?_⟩
                  have h2fc : 2 * (f_cap - f) ≤ p := by
                    have h2df : (2 : ℝ) * (d_f : ℝ) ≤ (t : ℝ) := by
                      have : 2 * d_f ≤ t := by omega
                      exact_mod_cast this
                    push_cast at hCap12
                    have h1 : 2 * (f_cap * (K_sz : ℝ) - (S_frz : ℝ)) ≤ (t : ℝ) := by linarith only [hCap12, h2df]
                    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hK_pos)
                    have hlhs : 2 * (f_cap * (K_sz : ℝ) - (S_frz : ℝ)) / (K_sz : ℝ) = 2 * (f_cap - f) := by
                      dsimp only [f]; field_simp
                    dsimp only [p]; linarith only [hdiv, hlhs]
                  have h2 := hE2 f k p hf_nn hf_le_cap hk_nn hp_nn hfkp_le1 hfk_deff hp_deff h2fc
                  have h2K := mul_le_mul_of_nonneg_right h2 (le_of_lt hK_pos)
                  have hrem_eq : ((F_rep.andSize - F_rep.frozenSize : ℕ) : ℝ) = (1 - f - k - p) * (K_sz : ℝ) := by
                    have hsub : F_rep.andSize - F_rep.frozenSize = F.andSize - S_frz - t := by omega
                    rw [hsub]
                    have hsum : (F.andSize - S_frz - t) + S_frz + t + S_elim = K_sz := by omega
                    have hsumr : ((F.andSize - S_frz - t : ℕ) : ℝ) + (S_frz : ℝ) + (t : ℝ) + (S_elim : ℝ) =
                        (K_sz : ℝ) := by exact_mod_cast hsum
                    have hid : (1 - f - k - p) * (K_sz : ℝ) = (K_sz : ℝ) - (S_frz : ℝ) - (S_elim : ℝ) - (t : ℝ) := by
                      dsimp only [f, k, p]; field_simp
                    linarith only [hsumr, hid]
                  rw [hrem_eq] at hc_ih
                  have hc₁_p : (c₁ : ℝ) ≤ c₁₂ * (p * (K_sz : ℝ)) := by rwa [hpK]
                  push_cast; linarith only [hbud_f, hc₁_p, hc_ih, h2K]
                · -- Below freeze cap: use `finish_rep`!
                  push Not at hCap12
                  refine finish_rep a₁ W₁ c₁ (.frozen frz) hdim₁
                    (fun w => by rw [RichFormula.eval_frozen]; exact heval₁ w)
                    (by change d_f ≤ t; omega)
                    (by change d_f + 0 < t + t; omega)
                    trivial trivial trivial hdeg₁
                    (by change ((S_frz + d_f : ℕ) : ℝ) ≤ _; exact le_of_lt hCap12)
                    (by change ((c_U + c₁ : ℕ) : ℝ) ≤ β₀ * ((S_frz + d_f : ℕ) : ℝ) +
                          μ₀ * ((K_sz - (C.ctxSize + d_f) : ℕ) : ℝ)
                        have hnat : K_sz - (C.ctxSize + d_f) = S_elim + d_k := by omega
                        rw [hnat]; push_cast; linarith only [hbud, hsplit_c])
                    (by push_cast; linarith only [hbud_f, hc₁_maxp, h5K])

/-- **Theorem 3 (`promote_first_k3_outer_step` — Promote-First + K3-Choice Outer Engine):**
Given `hIH` at `(r_k, α_k)`, Super-Kill oracle `hSK` at `(M₁, r_cur, μ₀, β₀, c₂a, c₁₂)`, and the
5 continuous 2D-polygon exit bounds `hE1..hE5` certifying `G_cert`, EVERY formula `X ≢ 1` of size
`K ≥ M₂` with `Δ := K + 1 - c₀(X) ≤ δ_hi * K` satisfies:

  `(affDegCodim X.eval ((RichFormula.M_sink q₂ + 1) * max M₁ r_cur) : ℝ) ≤ G_cert * X.andSize`. -/
theorem promote_first_k3_outer_step
    {r_k M₁ r_cur q₂ M₂ : ℕ}
    {α_k μ₀ β₀ c₂a c₁₂ f_cap δ_hi G_cert : ℝ}
    (hr_k : 1 ≤ r_k) (hM₁ : 1 ≤ M₁) (hr_le : r_k ≤ r_cur) (hq₂ : 1 ≤ q₂) (hM₂ : 1 ≤ M₂)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_le_α : β₀ ≤ α_k) (hα_le_μ₀ : α_k ≤ μ₀) (hμ₀_lt1 : μ₀ < 1)
    (hc₂a_le : c₂a ≤ μ₀ ^ 2) (hc₁₂_avg : c₁₂ ≤ (μ₀ + β₀) / 2)
    (hf_cap_nn : 0 ≤ f_cap)
    (hIH : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (G : SharedMultFormula V), (affDegCodim G.eval r_k : ℝ) ≤ α_k * (G.andSize : ℝ))
    (hSK : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (A B : SharedMultFormula V),
      NonConst A.eval → NonConst B.eval →
      M₁ ≤ A.andSize + B.andSize + 1 →
      μ₀ * ((A.andSize + B.andSize + 1 : ℕ) : ℝ) <
        (affConstCodim (SharedMultFormula.mul A B).eval 0 : ℝ) →
      SuperKillOutcome V A B r_cur μ₀ β₀ c₂a c₁₂)
    (hE1 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f → f_cap ≤ f + p →
      β₀ * (f + p) + μ₀ * k + α_k * (1 - f - p - k) ≤ G_cert)
    (hE2 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      p ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (M₂ : ℝ) →
      2 * (f_cap - f) ≤ p →
      β₀ * f + μ₀ * k + c₁₂ * p + α_k * (1 - f - k - p) ≤ G_cert)
    (hE3 : ∀ f k : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → f + k ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      β₀ * f + μ₀ * k + 1 / (q₂ : ℝ) + 1 / (M₂ : ℝ) ≤ G_cert)
    (hE4 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      p ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (M₂ : ℝ) →
      min (β₀ * f + μ₀ * k + μ₀ * p) (β₀ * f + μ₀ * k + α_k * (1 - f - k)) ≤ G_cert)
    (hE5 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      p ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (M₂ : ℝ) →
      β₀ * f + μ₀ * k + max c₂a c₁₂ * p ≤ G_cert)
    {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (X : SharedMultFormula K) (hX0 : ∃ x₀ : K, X.eval x₀ = 0)
    (hX_ge : M₂ ≤ X.andSize)
    (hΔ_le : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) ≤ δ_hi * (X.andSize : ℝ)) :
    (affDegCodim X.eval ((RichFormula.M_sink q₂ + 1) * max M₁ r_cur) : ℝ) ≤
      G_cert * (X.andSize : ℝ) := by
  set K_sz := X.andSize
  set c₀ := affConstCodim X.eval 0
  have hc₀_le : c₀ ≤ K_sz + 1 := affConstCodim_le_of_has (shared_formula_hasConstRestriction X hX0)
  let F₀ : RichFormula K := (RichFormula.ofShared X).simplifyConst
  have hF₀_eval : F₀.eval = X.eval := funext fun x => by rw [RichFormula.simplifyConst_eval]; simp
  have hF₀_sz : F₀.andSize ≤ K_sz := le_trans (RichFormula.simplifyConst_andSize_le _) (by simp [K_sz])
  have hF₀_frz : F₀.frozenSize = 0 := by
    have h1 : F₀.frozenSize ≤ (RichFormula.ofShared X).frozenSize :=
      (RichFormula.ofShared X).simplifyConst_frozenSize_le
    rw [RichFormula.ofShared_frozenSize] at h1; omega
  have hμ₀_nn : 0 ≤ μ₀ := le_trans (le_trans hβ₀_nn hβ₀_le_α) hα_le_μ₀
  have hdeff_init : (1 - μ₀) * ((K_sz - F₀.andSize : ℕ) : ℝ) ≤
      ((K_sz + 1 - c₀ : ℕ) : ℝ) + β₀ * (F₀.frozenSize : ℝ) := by
    rcases hX0 with ⟨x₀, hx₀⟩
    have hx₀' : F₀.toFormula.eval x₀ = 0 := by change F₀.eval x₀ = 0; rw [hF₀_eval]; exact hx₀
    have h1 : c₀ ≤ F₀.andSize + 1 :=
      affConstCodim_le_of_has (hF₀_eval ▸ shared_formula_hasConstRestriction F₀.toFormula ⟨x₀, hx₀'⟩)
    have hnat : K_sz - F₀.andSize ≤ K_sz + 1 - c₀ := by omega
    have hr : ((K_sz - F₀.andSize : ℕ) : ℝ) ≤ ((K_sz + 1 - c₀ : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hF₀_frz]; simp only [Nat.cast_zero, mul_zero, add_zero]
    have hnn : (0 : ℝ) ≤ ((K_sz - F₀.andSize : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hr, hμ₀_nn, hnn]
  obtain ⟨c_add, hdeg, hc⟩ := promote_first_k3_loop hr_k hM₁ hr_le hq₂ hM₂ hX_ge hc₀_le
    hβ₀_nn hβ₀_le_α hα_le_μ₀ hμ₀_lt1 hc₂a_le hc₁₂_avg hΔ_le hIH hSK
    hE1 hE2 hE3 hE4 hE5 (F₀.andSize + F₀.unmarkedCount) F₀ 0 le_rfl hF₀_sz
    (RichFormula.simplifyConst_allNonDeg _)
    (RichFormula.simplifyConst_topDown (RichFormula.ofShared_topDown X))
    (RichFormula.simplifyConst_validBounds (RichFormula.ofShared_topDown X)
      (RichFormula.ofShared_validBounds K_sz X))
    (RichFormula.simplifyConst_promInvariant (RichFormula.ofShared_promInvariant _ X))
    (RichFormula.simplifyConst_frozenDegLt (RichFormula.ofShared_frozenDegLt r_cur X))
    (by rw [hF₀_frz]; simp only [Nat.cast_zero]; exact mul_nonneg hf_cap_nn (Nat.cast_nonneg _))
    (by rw [hF₀_frz]; simp only [Nat.cast_zero, mul_zero, zero_add]; exact mul_nonneg hμ₀_nn (Nat.cast_nonneg _))
    hdeff_init
    (fun cz hcz => by rw [Nat.zero_add]; exact affConstCodim_le_of_has (hF₀_eval ▸ hcz))
  rw [hF₀_eval] at hdeg
  simp only [Nat.zero_add] at hc
  exact le_trans (by exact_mod_cast affDegCodim_le_of_has hdeg) hc

/-! ### Explicit Computable Degree Schedule & Exact-Rational Certification of `1333 / 4000 < 1 / 3` -/

/-- Base dyadic stage degree `r_k` at `k₀ = 15` (`α_{15} = 1/3 + 1/(6 * 2^15) < 33334 / 100000`). -/
def r_k_super3 : ℕ := dyadicStageR 15

/-- Split-Bypass degree `r_sb` for Stage `+1` past `3n`. -/
def r_sb_super3 : ℕ := (RichFormula.M_sink 5000000 + 1) * max 5000000 r_k_super3

/-- Type-F freeze degree `r_cur := 2 * r_sb - 1` for Stage `+1` past `3n`. -/
def r_cur_super3 : ℕ := 2 * r_sb_super3 - 1

/-- Outer Promote-First + K3-Choice degree `R_out` for Stage `+1` past `3n`. -/
def R_out_super3 : ℕ := (RichFormula.M_sink 500000 + 1) * max 5000000 r_cur_super3

/-- Explicit computable degree `R_super3` certifying `4000 * c_{R_super3}(F) ≤ 1333 * s(F)` for
EVERY shared-variable formula `F` of EVERY finite size `s ≥ 0`. -/
def R_super3 : ℕ := max (20000000 + 1) (max R_out_super3 (5000000 * 5000000) + r_k_super3 - 1)

private lemma r_k_super3_pos : 1 ≤ r_k_super3 := dyadicStageR_pos 15

private lemma r_sb_super3_ge2 : 2 ≤ r_sb_super3 := by
  unfold r_sb_super3
  have h1 : 2 ≤ RichFormula.M_sink 5000000 := RichFormula.M_sink_pos (by norm_num)
  have h2 : 5000000 ≤ max 5000000 r_k_super3 := le_max_left _ _
  nlinarith

private lemma r_k_le_r_cur_super3 : r_k_super3 ≤ r_cur_super3 := by
  unfold r_cur_super3 r_sb_super3
  have h1 : 2 ≤ RichFormula.M_sink 5000000 := RichFormula.M_sink_pos (by norm_num)
  have h2 : r_k_super3 ≤ max 5000000 r_k_super3 := le_max_right _ _
  have h3 : 1 ≤ r_k_super3 := r_k_super3_pos
  have hmul : 2 * r_k_super3 ≤ 2 * ((RichFormula.M_sink 5000000 + 1) * max 5000000 r_k_super3) := by nlinarith
  omega

private lemma base_ih_super3 (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (G : SharedMultFormula V) :
    (affDegCodim G.eval r_k_super3 : ℝ) ≤ (33334 / 100000 : ℝ) * (G.andSize : ℝ) := by
  have h := shared_formula_dyadic_stage 15 V G
  have hrate : (1 / 3 : ℝ) + 1 / (6 * (2 : ℝ) ^ 15) ≤ 33334 / 100000 := by norm_num
  exact le_trans h (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))

private lemma split_bypass_super3 (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (X : SharedMultFormula V) (hX0 : ∃ x₀ : V, X.eval x₀ = 0) :
    (∃ c : ℕ, HasDegLtRestriction X.eval r_sb_super3 c ∧
      (c : ℝ) ≤ (7289 / 10000 : ℝ) * ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ)) ∨
    (∃ (b : F2) (c : ℕ), HasConstRestriction X.eval b c ∧
      (c : ℝ) ≤ (20001 / 10000 : ℝ) * ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) +
        (1 / (5000000 : ℝ)) * (X.andSize : ℝ) + 1) := by
  have hsb := split_bypass_outcome_lemma (r_k := r_k_super3) (M₀ := 5000000) (q₁ := 5000000)
    (α_k := 33334 / 100000) (θ := 42153 / 100000) (lam := 21861 / 10000)
    r_k_super3_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) base_ih_super3 X hX0
  have hβ₁ : max (max ((42153 / 100000 : ℝ) / (1 - 42153 / 100000)) ((33334 / 100000 : ℝ) * (21861 / 10000)))
      (max ((33334 / 100000 : ℝ) * (1 - 42153 / 100000) / (42153 / 100000))
        ((1 / 2 + 1 / (2 * (5000000 : ℝ))) *
          ((1 - (42153 / 100000) * (21861 / 10000)) / ((1 - (1 / 2 + 1 / (2 * (5000000 : ℝ)))) - 42153 / 100000)) +
          (33334 / 100000) * (1 - 42153 / 100000) *
          (((1 - (1 / 2 + 1 / (2 * (5000000 : ℝ)))) * (21861 / 10000) - 1) /
            ((1 - (1 / 2 + 1 / (2 * (5000000 : ℝ)))) - 42153 / 100000)))) ≤ 7289 / 10000 := by
    norm_num
  have hγ₂ : 2 * (1 / 2 + 1 / (2 * (5000000 : ℝ))) / (1 - (1 / 2 + 1 / (2 * (5000000 : ℝ)))) ≤
      20001 / 10000 := by norm_num
  rcases hsb with ⟨c, hdeg, hc⟩ | ⟨b, c, hconst, hc⟩
  · left; refine ⟨c, hdeg, le_trans hc (mul_le_mul_of_nonneg_right hβ₁ (Nat.cast_nonneg _))⟩
  · right
    refine ⟨b, c, hconst, ?_⟩
    have hΔ_nn : (0 : ℝ) ≤ ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hc, hγ₂, hΔ_nn]

private lemma super_kill_super3 (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (A B : SharedMultFormula V) (hA : NonConst A.eval) (hB : NonConst B.eval)
    (ht : 5000000 ≤ A.andSize + B.andSize + 1)
    (hTypeF : (4335 / 10000 : ℝ) * ((A.andSize + B.andSize + 1 : ℕ) : ℝ) <
      (affConstCodim (SharedMultFormula.mul A B).eval 0 : ℝ)) :
    SuperKillOutcome V A B r_cur_super3 (4335 / 10000) (1323 / 10000) (1331 / 10000) (2785 / 10000) := by
  have hsk := super_kill_dichotomy_type_F (r_sb := r_sb_super3) (q₁ := 5000000) (M₁ := 5000000)
    (β₁ := 7289 / 10000) (γ₂ := 20001 / 10000) (μ₀ := 4335 / 10000)
    r_sb_super3_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) split_bypass_super3 A B hA hB ht hTypeF
  have hb0 : (2 * (7289 / 10000 : ℝ) + (7289 / 10000) ^ 2) * (1 / 2 - 4335 / 10000) +
      (2 * (7289 / 10000) + (7289 / 10000) ^ 2) / (2 * (5000000 : ℝ)) ≤ 1323 / 10000 := by norm_num
  have hc2a : (20001 / 10000 : ℝ) * (1 / 2 - 4335 / 10000) + 1 / (2 * (5000000 : ℝ)) +
      (20001 / 10000 + 2) / (2 * (5000000 : ℝ)) ≤ 1331 / 10000 := by norm_num
  have hc12 : ((7289 / 10000 : ℝ) + (20001 / 10000) * (1 + 7289 / 10000)) * (1 / 2 - 4335 / 10000) +
      1 / (5000000 : ℝ) + (7289 / 10000 + (20001 / 10000) * (2 + 7289 / 10000) + 2) / (2 * (5000000 : ℝ)) ≤
      2785 / 10000 := by norm_num
  have ht_nn : (0 : ℝ) ≤ ((A.andSize + B.andSize + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases hsk with ⟨a, W, c, hdim, hc, hdeg⟩ | ⟨a, W, c, rem, hdim, hc, hle, hdrop, hev⟩ |
      ⟨a, W, c, frz, hdim, hc, hlt, hdeg, hev⟩
  · exact SuperKillOutcome.freeze11 a W c hdim (le_trans hc (mul_le_mul_of_nonneg_right hb0 ht_nn)) hdeg
  · exact SuperKillOutcome.kill2a a W c rem hdim (le_trans hc (mul_le_mul_of_nonneg_right hc2a ht_nn)) hle hdrop hev
  · exact SuperKillOutcome.split12 a W c frz hdim (le_trans hc (mul_le_mul_of_nonneg_right hc12 ht_nn)) hlt hdeg hev

private lemma outer_super3 {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (X : SharedMultFormula K) (hX0 : ∃ x₀ : K, X.eval x₀ = 0)
    (hX_ge : 5000000 ≤ X.andSize)
    (hΔ_le : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) ≤ (33351 / 100000 : ℝ) * (X.andSize : ℝ)) :
    (affDegCodim X.eval R_out_super3 : ℝ) ≤ (3331 / 10000 : ℝ) * (X.andSize : ℝ) := by
  exact promote_first_k3_outer_step (r_k := r_k_super3) (M₁ := 5000000) (r_cur := r_cur_super3)
    (q₂ := 500000) (M₂ := 5000000) (α_k := 33334 / 100000) (μ₀ := 4335 / 10000)
    (β₀ := 1323 / 10000) (c₂a := 1331 / 10000) (c₁₂ := 2785 / 10000) (f_cap := 334 / 1000)
    (δ_hi := 33351 / 100000) (G_cert := 3331 / 10000)
    r_k_super3_pos (by norm_num) r_k_le_r_cur_super3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    base_ih_super3 super_kill_super3
    (fun f k p hf hfc hk hp hfkp hdeff hfp => by linarith)
    (fun f k p hf hfc hk hp hfkp hdeff hpdeff h2fc => by linarith)
    (fun f k hf hfc hk hfk hdeff => by linarith)
    (fun f k p hf hfc hk hp hfkp hdeff hpdeff => by
      by_cases h : (4335 / 10000 : ℝ) * p ≤ (33334 / 100000) * (1 - f - k)
      · rw [min_eq_left (by linarith)]; linarith
      · rw [min_eq_right (by linarith)]; linarith)
    (fun f k p hf hfc hk hp hfkp hdeff hpdeff => by
      have hmax : max (1331 / 10000 : ℝ) (2785 / 10000) = 2785 / 10000 := by norm_num
      rw [hmax]; linarith)
    X hX0 hX_ge hΔ_le

/-- **Headline Stage `+1` Past `3n` (`shared_formula_strictly_below_one_third`):**
For EVERY finite-dimensional `𝔽₂`-vector space `K` and EVERY arbitrary shared-variable
`{∧, ⊕, 1}`-formula `F : SharedMultFormula K` of EVERY finite size `s ≥ 0` (ZERO additive constant!):

  `4000 * affDegCodim F.eval R_super3 ≤ 1333 * F.andSize`

i.e., **`c_{R_super3}(F) ≤ (1333 / 4000) s(F) = 0.33325 s(F) < (1 / 3) s(F)`** unconditionally! -/
theorem shared_formula_strictly_below_one_third {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (F : SharedMultFormula K) :
    4000 * affDegCodim F.eval R_super3 ≤ 1333 * F.andSize := by
  have hreal : (affDegCodim F.eval R_super3 : ℝ) ≤ (1333 / 4000 : ℝ) * (F.andSize : ℝ) := by
    refine kill_or_freeze_of_product_dichotomy (M := 20000000) (by norm_num) (le_max_left _ _)
      (by norm_num) (fun U _ _ _ X₀ Y₀ hX₀_nc hY₀_nc ht_ge => ?_) F
    set H : SharedMultFormula U := .mul X₀ Y₀
    set t : ℕ := H.andSize
    by_cases hKill : (affConstCodim H.eval 0 : ℝ) ≤ (1333 / 4000 : ℝ) * (t : ℝ)
    · exact Or.inl hKill
    · right
      push Not at hKill
      let X : SharedMultFormula U := if X₀.andSize ≤ Y₀.andSize then X₀ else Y₀
      let Y : SharedMultFormula U := if X₀.andSize ≤ Y₀.andSize then Y₀ else X₀
      have hXY_le : X.andSize ≤ Y.andSize := by dsimp only [X, Y]; split_ifs <;> omega
      have hXY_sz : X.andSize + Y.andSize + 1 = t := by
        change X.andSize + Y.andSize + 1 = X₀.andSize + Y₀.andSize + 1
        dsimp only [X, Y]; split_ifs <;> omega
      have hH_eval : ∀ u : U, H.eval u = X.eval u * Y.eval u := fun u => by
        dsimp only [H, X, Y, SharedMultFormula.eval]; split_ifs <;> ring
      have hX_nc : NonConst X.eval := by dsimp only [X]; split_ifs <;> assumption
      rcases hX_nc.1 with ⟨p₀, hp₀⟩
      have hc₀_H_le_X : affConstCodim H.eval 0 ≤ affConstCodim X.eval 0 := by
        have hHeq : H.eval = (SharedMultFormula.mul X Y).eval := funext hH_eval
        rw [hHeq]; exact affConstCodim_mul_le_left' X Y ⟨p₀, hp₀⟩
      have hc₀_X_le : affConstCodim X.eval 0 ≤ X.andSize + 1 :=
        affConstCodim_le_of_has (shared_formula_hasConstRestriction X ⟨p₀, hp₀⟩)
      have hc₀_X_gt : (1333 / 4000 : ℝ) * (t : ℝ) < (affConstCodim X.eval 0 : ℝ) :=
        lt_of_lt_of_le hKill (by exact_mod_cast hc₀_H_le_X)
      have hΔ_eq : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) =
          (X.andSize : ℝ) + 1 - (affConstCodim X.eval 0 : ℝ) := by
        have h1 : (X.andSize + 1 - affConstCodim X.eval 0) + affConstCodim X.eval 0 = X.andSize + 1 :=
          Nat.sub_add_cancel hc₀_X_le
        have h1r : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) + (affConstCodim X.eval 0 : ℝ) =
            (X.andSize : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have hXY_sum : (X.andSize : ℝ) + (Y.andSize : ℝ) = (t : ℝ) - 1 := by
        have : (X.andSize : ℝ) + (Y.andSize : ℝ) + 1 = (t : ℝ) := by exact_mod_cast hXY_sz
        linarith
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
      have ht_r : (20000000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
      -- Helper: combine `deg(X) < r_X` with `hIH` on `Y|_{U_X}`!
      have combine_XY : ∀ (r_X : ℕ), 1 ≤ r_X → r_X + r_k_super3 - 1 ≤ R_super3 →
          (affDegCodim H.eval R_super3 : ℝ) ≤
            (affDegCodim X.eval r_X : ℝ) + (33334 / 100000 : ℝ) * (Y.andSize : ℝ) := by
        intro r_X hr_X_pos hr_X
        obtain ⟨a₁, W₁, hdim₁, hX_deg⟩ := affDegCodim_spec X.eval r_X
        let Y₁ : SharedMultFormula W₁ := Y.restrictSub a₁ W₁
        have hY_ih := base_ih_super3 W₁ Y₁
        rw [Y.restrictSub_andSize] at hY_ih
        obtain ⟨a₂, W₂, hdim₂, hY_deg⟩ := affDegCodim_spec Y₁.eval r_k_super3
        have hH_degW₁ : HasDegLtRestriction (fun u : W₁ => H.eval (a₁ + u.val)) R_super3
            (affDegCodim Y₁.eval r_k_super3) := by
          refine ⟨a₂, W₂, hdim₂, ?_⟩
          have hX_W₂ := isSumOfAffineProducts_comp_aff hX_deg a₂ W₂.subtype
          have hY_W₂ : IsSumOfAffineProducts (r_k_super3 - 1)
              (fun w : W₂ => Y.eval (a₁ + (a₂ + w.val).val)) := by
            have hfn : (fun w : W₂ => Y.eval (a₁ + (a₂ + w.val).val)) = fun w => Y₁.eval (a₂ + w.val) :=
              funext fun w => (Y.restrictSub_eval a₁ W₁ (a₂ + w.val)).symm
            rw [hfn]; exact hY_deg
          have hfn : (fun w : W₂ => H.eval (a₁ + (a₂ + w.val).val)) =
              fun w : W₂ => X.eval (a₁ + (a₂ + w.val).val) * Y.eval (a₁ + (a₂ + w.val).val) :=
            funext fun w => hH_eval _
          rw [hfn]
          exact (hX_W₂.mul hY_W₂).mono (by have := r_k_super3_pos; omega)
        have hcod_nat : affDegCodim H.eval R_super3 ≤ affDegCodim X.eval r_X + affDegCodim Y₁.eval r_k_super3 :=
          affDegCodim_le_of_has (hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hH_degW₁)
        have hcod_r : (affDegCodim H.eval R_super3 : ℝ) ≤
            (affDegCodim X.eval r_X : ℝ) + (affDegCodim Y₁.eval r_k_super3 : ℝ) := by exact_mod_cast hcod_nat
        linarith only [hcod_r, hY_ih]
      change (affDegCodim H.eval R_super3 : ℝ) ≤ (1333 / 4000 : ℝ) * (t : ℝ)
      by_cases hSmallX : (X.andSize : ℝ) ≤ (4997 / 10000 : ℝ) * (t : ℝ)
      · -- Case 1: `x ≤ 0.4997` → Wave 5 Theorem 1 (`theorem_p_sharp`)!
        have hPsharp := theorem_p_sharp X hp₀ (M₀ := 5000000) (r := 5000000 * 5000000)
          (by norm_num) (by norm_num)
        norm_num at hPsharp
        have hcomb := combine_XY (5000000 * 5000000) (by norm_num) (by
          have h1 : 5000000 * 5000000 ≤ max R_out_super3 (5000000 * 5000000) := le_max_right _ _
          have h2 : max R_out_super3 (5000000 * 5000000) + r_k_super3 - 1 ≤ R_super3 := le_max_right _ _
          omega)
        have hΔ_lt : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) + 1 <
            (X.andSize : ℝ) + 2 - (1333 / 4000 : ℝ) * (t : ℝ) := by linarith only [hΔ_eq, hc₀_X_gt]
        have hX_nn : (0 : ℝ) ≤ (X.andSize : ℝ) := Nat.cast_nonneg _
        linarith only [hcomb, hPsharp, hΔ_lt, hXY_sum, hSmallX, ht_r, hX_nn]
      · -- Case 2: `0.4997 < x < 1 / 2` → Theorem 3 (`outer_super3`)!
        push Not at hSmallX
        have hX_ge : 5000000 ≤ X.andSize := by
          have h1 : (5000000 : ℝ) ≤ (X.andSize : ℝ) := by linarith only [hSmallX, ht_r]
          exact_mod_cast h1
        have h2X_lt_t : (2 : ℝ) * (X.andSize : ℝ) < (t : ℝ) := by
          have : 2 * X.andSize + 1 ≤ t := by omega
          have hr : (2 : ℝ) * (X.andSize : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast this
          linarith
        have hΔ_le : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) ≤
            (33351 / 100000 : ℝ) * (X.andSize : ℝ) := by
          have hX_r : (5000000 : ℝ) ≤ (X.andSize : ℝ) := by exact_mod_cast hX_ge
          linarith only [hΔ_eq, hc₀_X_gt, h2X_lt_t, hX_r]
        have hout := outer_super3 X ⟨p₀, hp₀⟩ hX_ge hΔ_le
        have hRout_pos : 1 ≤ R_out_super3 := by
          unfold R_out_super3
          have h1 : 2 ≤ RichFormula.M_sink 500000 := RichFormula.M_sink_pos (by norm_num)
          have h2 : 5000000 ≤ max 5000000 r_cur_super3 := le_max_left _ _
          exact le_trans (by norm_num : 1 ≤ (2 + 1) * 5000000)
            (Nat.mul_le_mul (Nat.add_le_add_right h1 1) h2)
        have hcomb := combine_XY R_out_super3 hRout_pos (by
          have h1 : R_out_super3 ≤ max R_out_super3 (5000000 * 5000000) := le_max_left _ _
          have h2 : max R_out_super3 (5000000 * 5000000) + r_k_super3 - 1 ≤ R_super3 := le_max_right _ _
          omega)
        linarith only [hcomb, hout, hXY_sum, hSmallX, ht_pos]
  have h4000 : (4000 : ℝ) * (affDegCodim F.eval R_super3 : ℝ) ≤ (1333 : ℝ) * (F.andSize : ℝ) := by
    linarith only [hreal]
  exact_mod_cast h4000

end Theorem3_PromoteFirstK3

/-! ## Section 6: End-to-End Unconditional STRICT `> 3n` World-Record Trace Monomial Theorems -/

section EndToEndStrictSuperThreeN

/-- **Unconditional STRICT `> 3n` Prime-`n` World Record (`prime_n_shared_formula_strictly_above_three_n`):**
For EVERY prime `n ≥ max 1024 (R_super3 ^ 2)` and EVERY arbitrary shared-variable `{∧, ⊕, 1}`-formula
`F : SharedMultFormula (GaloisField 2 n)` computing
`f_n(x) = Tr_{𝔽_{2^n}/𝔽_2}(x^{2^{⌊√n⌋ + 1} - 1})`:

  `4000 * n ≤ 1333 * F.andSize + 4000 * k_n`

i.e., **`L^AND(f_n) ≥ (4000 / 1333) n - O(n^{3/4}) ≈ 3.00075 n - O(n^{3/4})`** — STRICTLY ABOVE
`3n` unconditionally, with ZERO black boxes! -/
theorem prime_n_shared_formula_strictly_above_three_n
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : max 1024 (R_super3 ^ 2) ≤ n) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    (∀ (F : SharedMultFormula (GaloisField 2 n)),
      (∀ x, F.eval x = f_n x) →
      4000 * n ≤ 1333 * F.andSize + 4000 * k_n) := by
  intro r w T k_n f_n
  have hn_1024 : 1024 ≤ n := le_trans (le_max_left _ _) hn
  have hn_sq : R_super3 ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn_1024
  refine ⟨hk_bound, fun F hcomp => ?_⟩
  have hr_ge : R_super3 ≤ r := Nat.le_sqrt.mpr (by simpa [sq] using hn_sq)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hcod_lb : n ≤ affDegCodim f_n R_super3 + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := R_super3) (by omega) hres
    rwa [hfin] at h1
  have hcod_eq : affDegCodim F.eval R_super3 = affDegCodim f_n R_super3 := by rw [funext hcomp]
  have hcod_ub := shared_formula_strictly_below_one_third F
  rw [hcod_eq] at hcod_ub
  omega

/-- Helper extracting `IsDirectionalDegResistant` for the Theorem R3.5 constant-degree family. -/
private lemma constDeg_trace_degResistant_m27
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

/-- Explicit constant Ore parameter for `all_n_const_deg_shared_formula_strictly_above_three_n`. -/
def M_ore_super3 : ℕ := max 40000000 R_super3

/-- Explicit constant algebraic degree for ALL-`n` strict `> 3n` shared-variable lower bound. -/
def D_super3 : ℕ := constDegD M_ore_super3

/-- Explicit constant dimension threshold `C_super3` for ALL-`n` strict `> 3n` lower bound. -/
def C_super3 : ℕ := constDegC0 M_ore_super3

/-- Padding index bound polymorphic in `M`, avoiding factorial reduction on closed `M`. -/
lemma constDeg_padIdx_of_le {M n : ℕ} (hnC₀ : constDegC0 M ≤ n) (i : Fin (constDegN' M n)) :
    i.val < n :=
  padIdx_of_le (Nat.factorial_pos (constDegT M)) hnC₀ i

/-- Polymorphic auxiliary version of `all_n_const_deg_shared_formula_strictly_above_three_n`
with free parameters `R, M, D, C : ℕ` so tactics never reduce giant closed factorials or powers. -/
private lemma all_n_const_deg_shared_formula_strictly_above_three_n_aux
    (R M D C : ℕ) (hR_le : R ≤ M) (hM_ge : 40000000 ≤ M)
    (hD : D = constDegD M) (hC : C = constDegC0 M)
    (hcod : ∀ {K : Type} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      (F : SharedMultFormula K), 4000 * affDegCodim F.eval R ≤ 1333 * F.andSize)
    (n : ℕ) (hnC₀ : C ≤ n) (hidx : ∀ i : Fin (constDegN' M n), i.val < n) :
    ∃ (e : GaloisField 2 (constDegN' M n) ≃ₗ[F2] (Fin (constDegN' M n) → F2)),
      ∀ (F : SharedMultFormula (Fin n → F2)),
        (∀ x : Fin n → F2, F.eval x =
          Algebra.trace F2 (GaloisField 2 (constDegN' M n))
            ((e.symm (fun i : Fin (constDegN' M n) =>
              x ⟨i.val, hidx i⟩)) ^
              (2 ^ D - 1))) →
        40000 * n ≤ 13332 * F.andSize + 40000 * C := by
  subst hD; subst hC
  have hM_pos : 1 ≤ M := by omega
  obtain ⟨k', hn'_pos, _, hn_lt_n'P, hMk_ub, hres⟩ :=
    constDeg_trace_degResistant_m27 hM_pos n hnC₀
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
  have hcod_ub : 4000 * affDegCodim F'.eval R ≤ 1333 * F.andSize := by
    rw [← hF'_sz]; exact hcod F'
  have h4n' : 4000 * n' ≤ 1333 * F.andSize + 4000 * k' := by omega
  have hmain_n' : 40000000 * n' ≤ 13332000 * F.andSize + 40004000 * B := by
    have hmul : M * (40004000 * n') ≤
        M * (13331333 * F.andSize) + 40004000 * (M * k') := by
      have h10001 : 40004000 * n' ≤ 13331333 * F.andSize + 40004000 * k' := by omega
      calc M * (40004000 * n')
          ≤ M * (13331333 * F.andSize + 40004000 * k') := Nat.mul_le_mul_left _ h10001
        _ = M * (13331333 * F.andSize) + 40004000 * (M * k') := by ring
    have hMk : 40004000 * (M * k') ≤
        M * (4000 * n') + M * (40004000 * B) := by
      have h1 : 40004000 * (M * k') ≤ 40004000 * (n' + M * B) :=
        Nat.mul_le_mul_left _ hMk_ub
      have h2 : 40004000 * n' ≤ M * (4000 * n') := by
        have hcoef : 40004000 ≤ M * 4000 := by omega
        calc 40004000 * n' ≤ (M * 4000) * n' := Nat.mul_le_mul_right n' hcoef
          _ = M * (4000 * n') := by ring
      calc 40004000 * (M * k') ≤ 40004000 * n' + 40004000 * (M * B) := by
            rw [← Nat.mul_add]; exact h1
        _ ≤ M * (4000 * n') + M * (40004000 * B) := by
            have hcomm : 40004000 * (M * B) = M * (40004000 * B) := by ring
            rw [hcomm]; exact Nat.add_le_add_right h2 _
    have hsplit : M * (40004000 * n') = M * (40000000 * n') + M * (4000 * n') := by ring
    have hcancel : M * (40000000 * n') ≤ M * (13331333 * F.andSize + 40004000 * B) := by
      have hdist : M * (13331333 * F.andSize) + M * (40004000 * B) =
          M * (13331333 * F.andSize + 40004000 * B) := by ring
      linarith
    have h40M := Nat.le_of_mul_le_mul_left hcancel (by omega)
    omega
  have hC0_def : constDegC0 M = 10 * B + 2 * P := rfl
  omega

/-- **Unconditional STRICT `> 3n` ALL-`n` Constant-Degree World Record (`all_n_const_deg_shared_formula_strictly_above_three_n`):**
For **EVERY integer `n ≥ C_super3`** (prime, composite, even, or odd!), there exists an explicit
single constant-degree (`D_super3`) trace monomial `f_n : (Fin n → F2) → F2` such that EVERY
arbitrary shared-variable `{∧, ⊕, 1}`-formula `F : SharedMultFormula (Fin n → F2)` computing `f_n`
satisfies:

  `40000 * n ≤ 13332 * F.andSize + 40000 * C_super3`

i.e., **`L^AND(f_n) ≥ (40000 / 13332) n - O(1) ≈ 3.00030 n - O(1)`** — STRICTLY ABOVE `3n` for ALL
sufficiently large integers `n` at CONSTANT algebraic degree, with ZERO black boxes! -/
theorem all_n_const_deg_shared_formula_strictly_above_three_n
    (n : ℕ) (hnC₀ : C_super3 ≤ n) :
    ∃ (e : GaloisField 2 (constDegN' M_ore_super3 n) ≃ₗ[F2] (Fin (constDegN' M_ore_super3 n) → F2)),
      ∀ (F : SharedMultFormula (Fin n → F2)),
        (∀ x : Fin n → F2, F.eval x =
          Algebra.trace F2 (GaloisField 2 (constDegN' M_ore_super3 n))
            ((e.symm (fun i : Fin (constDegN' M_ore_super3 n) =>
              x ⟨i.val, constDeg_padIdx_of_le (M := M_ore_super3) hnC₀ i⟩)) ^
              (2 ^ D_super3 - 1))) →
        40000 * n ≤ 13332 * F.andSize + 40000 * C_super3 :=
  all_n_const_deg_shared_formula_strictly_above_three_n_aux
    R_super3 M_ore_super3 D_super3 C_super3
    (le_max_right _ _) (le_max_left _ _) rfl rfl
    (fun F => shared_formula_strictly_below_one_third F)
    n hnC₀ (fun i => constDeg_padIdx_of_le (M := M_ore_super3) hnC₀ i)

end EndToEndStrictSuperThreeN

end SuperThreeNSharedFormula
