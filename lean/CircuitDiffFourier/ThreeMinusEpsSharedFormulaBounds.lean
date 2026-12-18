import Mathlib.Tactic
import CircuitDiffFourier.SharedFormulaAndTwoCNFBounds

/-!
# Track 15 Module 26: Unconditional `(3 - ε) n` for Arbitrary Shared-Variable Multiplicative Formulas

This module machine-verifies (0 `sorry`, 0 warnings, 0 `maxHeartbeats` overrides, standard axioms
`[propext, Classical.choice, Quot.sound]` only) the Wave 5 breakthrough pushing arbitrary
**shared-variable multiplicative formulas** over `{∧, ⊕, 1}` (unlimited free XOR gates) all the way
from `2.4537 n` to **`(3 - ε) n` unconditionally** for EVERY `ε > 0`, both for prime `n` and for
ALL integers `n` at CONSTANT algebraic degree, together with the clean 6-line `Conjecture K`
conditional bridge to `ω(n)`:

1. **Lemma 1A (`point_anchored_active_pruning` & `single_subtree_pruning_saving`):**
   Point-anchored active pruning `a(F; p)` (`SharedMultFormula.activePruneSize`), proving
   `pointAffDegCodim F.eval p 2 ≤ a(F; p) ≤ F.andSize`, `pointAffDegCodim F.eval p 1 ≤ a(F; p) + 1`,
   `F.eval p = 0 → affConstCodim F.eval 0 ≤ a(F; p) + 1`, and the single-subtree pruning-saving
   corollary for any AND-gate `g = A · B` inside `F`.

2. **Theorem 1 (`theorem_p_sharp` — `Theorem P-Sharp`):**
   For EVERY shared-variable formula `F` with `F.eval p = 0` (`F ≢ 1`), setting
   `Δ := F.andSize + 1 - affConstCodim F.eval 0`, and EVERY `M₀ ≥ 2`, `r > M₀`, with
   `γ₀ = (M₀ + 1) / (M₀ - 1)`:
   `(affDegCodim F.eval r : ℝ) ≤ γ₀ * (Δ + 1) + (M₀ / r) * F.andSize + 1`.

3. **Theorem 2 (`dyadic_chain_step`, `shared_formula_approaches_one_third`, & Certified Stages):**
   - Exact closed-form Kill-or-Freeze Dyadic Step (`α_{k+1} = (1 + α_k)/4 → 1/3`, zero additive
     constant, all finite `s ≥ 0`).
   - Universal `ε`-limit (`shared_formula_approaches_one_third`):
     `∀ ε > 0, ∃ r ≥ 1, ∀ F, (affDegCodim F.eval r : ℝ) ≤ (1 / 3 + ε) * F.andSize`.
   - Concrete certified stages:
     - Stage 1A (`5/13`, `r = 3003`, `≥ 2.6000 n`),
     - Stage 1B (`19/50`, `r = 10003`, `≥ 2.6316 n`),
     - Stage 1C (`47/125`, `r = 400003`, `≥ 2.6596 n`),
     - Stage 2 (`3445/10000`, `r = 2400000`, `≥ 2.9028 n`),
     - Stage 3 (`3364/10000`, `r = 8400000`, `≥ 2.9727 n`),
     - Stage 6 (`3335/10000`, `r = 603400000`, `≥ 2.9985 n`).

4. **End-to-End Unconditional `(3 - ε) n` World-Record Trace Monomial Theorems (ZERO Black Boxes):**
   - `prime_n_shared_formula_fifty_nineteenths_lower_bound` (Stage 1B `≥ 2.6316 n`),
   - `prime_n_shared_formula_world_record_29985_lower_bound` (Stage 6 `≥ 2.9985 n`),
   - `prime_n_shared_formula_approaches_three_n`:
     `∀ M ≥ 1, ∃ N₀, ∀ prime n ≥ N₀, (3 * M - 1) * n ≤ M * F.andSize + 3 * M * k_n`,
   - `all_n_const_deg_shared_formula_approaches_three_n`:
     `∀ M ≥ 1`, explicit constant degree `d(M)` and constant `C₀(M)` such that for EVERY integer
     `n ≥ C₀(M)` (prime, composite, even, or odd), `(3 * M - 1) * n ≤ M * F.andSize + 3 * M * C₀(M)`.

5. **Theorem 4 (`conjecture_K_step_cubically_shrinks_alpha`):**
   Clean 6-line `δ`-decay-free conditional bridge: `Conjecture K`
   (`c_0(X) ≤ (7/4) α s(X) ∨ c_R(X) ≤ (α - c α^2) s(X)`) implies
   `c_{R + r - 1}(F) ≤ (α - (c / 2) α^3) s(F)` for ALL shared-variable formulas `F`.
-/

namespace ThreeMinusEpsSharedFormula

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre
  SuperThreeHalvesMC CutSinkAndReadOnce SharedFormulaAndTwoCNF

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Shared Subspace & Affine Helpers -/

section Helpers

universe u

private lemma nat_half_succ_le_mu_mul_real {M t : ℕ} (hM : 2 ≤ M) (ht : M ≤ t) :
    (((t + 1) / 2 : ℕ) : ℝ) ≤ (1 / 2 + 1 / (2 * (M : ℝ))) * (t : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMt : (M : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hq : 2 * ((t + 1) / 2) ≤ t + 1 := Nat.mul_div_le (t + 1) 2
  have hq_real : (2 : ℝ) * (((t + 1) / 2 : ℕ) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ (t : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr hMt
  have hring : (1 / 2 + 1 / (2 * (M : ℝ))) * (t : ℝ) = (t : ℝ) / 2 + ((t : ℝ) / (M : ℝ)) / 2 := by
    field_simp
  linarith

private lemma isSumOfAffineProducts_comp_affine {U W : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup W] [Module F2 W] {d : ℕ} {g : W → F2}
    (hg : IsSumOfAffineProducts d g) (a : W) (φ : U →ₗ[F2] W) :
    IsSumOfAffineProducts d (fun u : U => g (a + φ u)) := by
  rcases hg with ⟨N, m, Lf, cf, hm, hEq⟩
  refine ⟨N, m, fun i j => (Lf i j).comp φ, fun i j => Lf i j a + cf i j, hm, fun u => ?_⟩
  dsimp only
  rw [hEq (a + φ u)]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [LinearMap.comp_apply, map_add]; ring

private lemma restrictSub_pairList_size {K : Type u} [AddCommGroup K] [Module F2 K]
    (a : K) (W : Submodule F2 K) (ts : List (SharedMultFormula K × SharedMultFormula K)) :
    SharedMultFormula.sumPairSize (ts.map (fun p => (p.1.restrictSub a W, p.2.restrictSub a W))) =
      SharedMultFormula.sumPairSize ts := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, SharedMultFormula.sumPairSize, List.sum_cons,
      SharedMultFormula.pairSize, SharedMultFormula.restrictSub_andSize] at ih ⊢
    omega

private lemma restrictSub_pairList_eval {K : Type u} [AddCommGroup K] [Module F2 K]
    (a : K) (W : Submodule F2 K) (ts : List (SharedMultFormula K × SharedMultFormula K)) (w : W) :
    SharedMultFormula.evalPairList
        (ts.map (fun p => (p.1.restrictSub a W, p.2.restrictSub a W))) w =
      SharedMultFormula.evalPairList ts (a + w.val) := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, SharedMultFormula.evalPairList, List.sum_cons,
      SharedMultFormula.restrictSub_eval] at ih ⊢
    rw [ih]

private lemma affConstCodim_mul_le_left {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (X Y : SharedMultFormula K) (hX : ∃ p : K, X.eval p = 0) :
    affConstCodim (SharedMultFormula.mul X Y).eval 0 ≤ affConstCodim X.eval 0 := by
  rcases affConstCodim_spec hX with ⟨a, W, hdim, hconst⟩
  refine affConstCodim_le_of_has ⟨a, W, hdim, fun w => ?_⟩
  simp [SharedMultFormula.eval, hconst w]

end Helpers

/-! ## Section 2: Lemma 1A — Point-Anchored Active Pruning (`point_anchored_active_pruning`) -/

section Lemma1A_PointAnchoredActivePruning

universe u

variable {K : Type u} [AddCommGroup K] [Module F2 K]

/-- Point-anchored active pruning size `a(F; p)` for a shared-variable multiplicative formula `F`
at a point `p : K`. Whenever an AND-gate `A · B` has a zero child at `p`, the sibling subtree is
pruned completely without touching its variables. -/
def activePruneSize : SharedMultFormula K → K → ℕ
  | .aff _ _, _ => 0
  | .xor F₁ F₂, p => activePruneSize F₁ p + activePruneSize F₂ p
  | .mul A B, p =>
    if A.eval p = 1 then
      if B.eval p = 1 then activePruneSize A p + activePruneSize B p + 1
      else activePruneSize B p + 1
    else
      if B.eval p = 1 then activePruneSize A p + 1
      else min (activePruneSize A p) (activePruneSize B p) + 1

lemma activePruneSize_le_andSize (F : SharedMultFormula K) (p : K) :
    activePruneSize F p ≤ F.andSize := by
  induction F with
  | aff _ _ => simp [activePruneSize, SharedMultFormula.andSize]
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [activePruneSize, SharedMultFormula.andSize]; omega
  | mul A B ihA ihB =>
    simp only [activePruneSize, SharedMultFormula.andSize]
    split_ifs <;> omega

/-- Structural point-anchored active-pruning linearization: for every `F : SharedMultFormula K`
and `p : K`, there exists `W ≤ K` of codimension `≤ activePruneSize F p` on which `F|_{p + W}`
is strictly affine. -/
theorem shared_formula_activePrune_linearize [FiniteDimensional F2 K]
    (F : SharedMultFormula K) (p : K) :
    ∃ W : Submodule F2 K,
      Module.finrank F2 K ≤ Module.finrank F2 W + activePruneSize F p ∧
      ∃ (L : W →ₗ[F2] F2) (c : F2), ∀ w : W, F.eval (p + w.val) = L w + c := by
  induction F with
  | aff L c =>
    refine ⟨⊤, by simp [activePruneSize], L.comp (⊤ : Submodule F2 K).subtype, L p + c, fun w => ?_⟩
    simp only [SharedMultFormula.eval, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
    ring
  | xor F₁ F₂ ih₁ ih₂ =>
    obtain ⟨W₁, hdim₁, L₁, c₁, haff₁⟩ := ih₁
    obtain ⟨W₂, hdim₂, L₂, c₂, haff₂⟩ := ih₂
    let W : Submodule F2 K := W₁ ⊓ W₂
    let ι₁ : W →ₗ[F2] W₁ := Submodule.inclusion inf_le_left
    let ι₂ : W →ₗ[F2] W₂ := Submodule.inclusion inf_le_right
    refine ⟨W, finrank_inf_add_le W₁ W₂ hdim₁ hdim₂, L₁.comp ι₁ + L₂.comp ι₂, c₁ + c₂, fun w => ?_⟩
    simp only [SharedMultFormula.eval, LinearMap.add_apply, LinearMap.comp_apply]
    have h1 := haff₁ (ι₁ w)
    have h2 := haff₂ (ι₂ w)
    change F₁.eval (p + w.val) = L₁ (ι₁ w) + c₁ at h1
    change F₂.eval (p + w.val) = L₂ (ι₂ w) + c₂ at h2
    rw [h1, h2]; ring
  | mul A B ihA ihB =>
    have killLeft : A.eval p = 0 →
        ∃ W : Submodule F2 K,
          Module.finrank F2 K ≤ Module.finrank F2 W + (activePruneSize A p + 1) ∧
          ∃ (L : W →ₗ[F2] F2) (c : F2),
            ∀ w : W, (SharedMultFormula.mul A B).eval (p + w.val) = L w + c := by
      intro hA0
      obtain ⟨W₁, hdim₁, L₁, c₁, haff₁⟩ := ihA
      have hc₁ : c₁ = 0 := by have := haff₁ 0; simpa [hA0] using this.symm
      let W : Submodule F2 K := (LinearMap.ker L₁).map W₁.subtype
      have hdimW : Module.finrank F2 K ≤ Module.finrank F2 W + (activePruneSize A p + 1) := by
        have hker := AndXorCircuit.finrank_ker_add_one_ge L₁
        have hmap : Module.finrank F2 W = Module.finrank F2 (LinearMap.ker L₁) :=
          Submodule.finrank_map_subtype_eq W₁ (LinearMap.ker L₁)
        omega
      refine ⟨W, hdimW, 0, 0, fun w => ?_⟩
      rcases w.2 with ⟨u, hu, hueq⟩
      change u.val = w.val at hueq
      have hAu : A.eval (p + w.val) = 0 := by rw [← hueq, haff₁ u, hu, hc₁, add_zero]
      simp [SharedMultFormula.eval, hAu]
    have killRight : B.eval p = 0 →
        ∃ W : Submodule F2 K,
          Module.finrank F2 K ≤ Module.finrank F2 W + (activePruneSize B p + 1) ∧
          ∃ (L : W →ₗ[F2] F2) (c : F2),
            ∀ w : W, (SharedMultFormula.mul A B).eval (p + w.val) = L w + c := by
      intro hB0
      obtain ⟨W₂, hdim₂, L₂, c₂, haff₂⟩ := ihB
      have hc₂ : c₂ = 0 := by have := haff₂ 0; simpa [hB0] using this.symm
      let W : Submodule F2 K := (LinearMap.ker L₂).map W₂.subtype
      have hdimW : Module.finrank F2 K ≤ Module.finrank F2 W + (activePruneSize B p + 1) := by
        have hker := AndXorCircuit.finrank_ker_add_one_ge L₂
        have hmap : Module.finrank F2 W = Module.finrank F2 (LinearMap.ker L₂) :=
          Submodule.finrank_map_subtype_eq W₂ (LinearMap.ker L₂)
        omega
      refine ⟨W, hdimW, 0, 0, fun w => ?_⟩
      rcases w.2 with ⟨u, hu, hueq⟩
      change u.val = w.val at hueq
      have hBu : B.eval (p + w.val) = 0 := by rw [← hueq, haff₂ u, hu, hc₂, add_zero]
      simp [SharedMultFormula.eval, hBu]
    unfold activePruneSize
    by_cases hA : A.eval p = 1
    · by_cases hB : B.eval p = 1
      · simp only [hA, hB, ↓reduceIte]
        obtain ⟨W₁, hdim₁, L₁, c₁, haff₁⟩ := ihA
        obtain ⟨W₂, hdim₂, L₂, c₂, haff₂⟩ := ihB
        let W₀ : Submodule F2 K := W₁ ⊓ W₂
        let ι₁ : W₀ →ₗ[F2] W₁ := Submodule.inclusion inf_le_left
        let ι₂ : W₀ →ₗ[F2] W₂ := Submodule.inclusion inf_le_right
        let L₁' : W₀ →ₗ[F2] F2 := L₁.comp ι₁
        let L₂' : W₀ →ₗ[F2] F2 := L₂.comp ι₂
        let W : Submodule F2 K := (LinearMap.ker L₁').map W₀.subtype
        have hdimW₀ : Module.finrank F2 K ≤
            Module.finrank F2 W₀ + (activePruneSize A p + activePruneSize B p) :=
          finrank_inf_add_le W₁ W₂ hdim₁ hdim₂
        have hdimW : Module.finrank F2 K ≤
            Module.finrank F2 W + (activePruneSize A p + activePruneSize B p + 1) := by
          have hker := AndXorCircuit.finrank_ker_add_one_ge L₁'
          have hmap : Module.finrank F2 W = Module.finrank F2 (LinearMap.ker L₁') :=
            Submodule.finrank_map_subtype_eq W₀ (LinearMap.ker L₁')
          omega
        let inc : W →ₗ[F2] W₀ := Submodule.inclusion (by
          intro x hx; rcases hx with ⟨u, _, rfl⟩; exact u.2)
        refine ⟨W, hdimW, c₁ • (L₂'.comp inc), c₁ * c₂, fun w => ?_⟩
        have hker_w : L₁' (inc w) = 0 := by
          rcases w.2 with ⟨u, hu, hueq⟩
          have hiu : inc w = u := Subtype.ext hueq.symm
          rw [hiu]; exact hu
        have h1 : A.eval (p + w.val) = L₁' (inc w) + c₁ := haff₁ (ι₁ (inc w))
        have h2 : B.eval (p + w.val) = L₂' (inc w) + c₂ := haff₂ (ι₂ (inc w))
        simp only [SharedMultFormula.eval, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
        rw [h1, h2, hker_w, zero_add]; ring
      · simp only [hA, hB, ↓reduceIte]
        exact killRight ((f2_eq_zero_or_one _).resolve_right hB)
    · by_cases hB : B.eval p = 1
      · simp only [hA, hB, ↓reduceIte]
        exact killLeft ((f2_eq_zero_or_one _).resolve_right hA)
      · simp only [hA, hB, ↓reduceIte]
        by_cases hle : activePruneSize A p ≤ activePruneSize B p
        · rw [min_eq_left hle]
          exact killLeft ((f2_eq_zero_or_one _).resolve_right hA)
        · rw [min_eq_right (le_of_not_ge hle)]
          exact killRight ((f2_eq_zero_or_one _).resolve_right hB)

/-- Point-anchored constant restriction via active pruning: `F|_{p + W} ≡ F.eval p` at codimension
`≤ activePruneSize F p + 1`. -/
theorem shared_formula_activePrune_const [FiniteDimensional F2 K]
    (F : SharedMultFormula K) (p : K) :
    ∃ W : Submodule F2 K,
      Module.finrank F2 K ≤ Module.finrank F2 W + (activePruneSize F p + 1) ∧
      ∀ w : W, F.eval (p + w.val) = F.eval p := by
  obtain ⟨W₀, hdimW₀, L, c, haff⟩ := shared_formula_activePrune_linearize F p
  have hc : F.eval p = c := by have := haff 0; simpa using this
  let W : Submodule F2 K := (LinearMap.ker L).map W₀.subtype
  have hdimW : Module.finrank F2 K ≤ Module.finrank F2 W + (activePruneSize F p + 1) := by
    have hker := AndXorCircuit.finrank_ker_add_one_ge L
    have hmap : Module.finrank F2 W = Module.finrank F2 (LinearMap.ker L) :=
      Submodule.finrank_map_subtype_eq W₀ (LinearMap.ker L)
    omega
  refine ⟨W, hdimW, fun w => ?_⟩
  rcases w.2 with ⟨u, hu, hueq⟩
  change u.val = w.val at hueq
  rw [← hueq, haff u, hu, zero_add, hc]

/-- **Lemma 1A (`point_anchored_active_pruning`):**
For EVERY shared-variable formula `F : SharedMultFormula K` and EVERY point `p : K`:
1. `pointAffDegCodim F.eval p 2 ≤ activePruneSize F p ≤ F.andSize`,
2. `pointAffDegCodim F.eval p 1 ≤ activePruneSize F p + 1`,
3. If `F.eval p = 0`, then `affConstCodim F.eval 0 ≤ activePruneSize F p + 1`. -/
theorem point_anchored_active_pruning [FiniteDimensional F2 K]
    (F : SharedMultFormula K) (p : K) :
    pointAffDegCodim F.eval p 2 ≤ activePruneSize F p ∧
    activePruneSize F p ≤ F.andSize ∧
    pointAffDegCodim F.eval p 1 ≤ activePruneSize F p + 1 ∧
    (F.eval p = 0 → affConstCodim F.eval 0 ≤ activePruneSize F p + 1) := by
  refine ⟨?_, activePruneSize_le_andSize F p, ?_, ?_⟩
  · obtain ⟨W, hdim, L, c, haff⟩ := shared_formula_activePrune_linearize F p
    refine pointAffDegCodim_le_of_has ⟨W, hdim, ?_⟩
    have hfn : (fun w : W => F.eval (p + w.val)) = fun w => L w + c := funext haff
    rw [hfn]
    exact IsSumOfAffineProducts.of_affine le_rfl L c
  · obtain ⟨W, hdim, hconst⟩ := shared_formula_activePrune_const F p
    refine pointAffDegCodim_le_of_has ⟨W, hdim, ?_⟩
    have hfn : (fun w : W => F.eval (p + w.val)) = fun _ => F.eval p := funext hconst
    rw [hfn]
    exact IsSumOfAffineProducts.of_const 0 (F.eval p)
  · intro hp0
    obtain ⟨W, hdim, hconst⟩ := shared_formula_activePrune_const F p
    exact affConstCodim_le_of_has ⟨p, W, hdim, fun w => (hconst w).trans hp0⟩

end Lemma1A_PointAnchoredActivePruning

/-! ## Section 3: Marked Formulas, Single-Subtree Pruning-Saving & Theorem 1 (`Theorem P-Sharp`) -/

section Theorem1_PSharp

universe u

/-- A shared-variable multiplicative formula whose AND-gates carry a boolean promotion mark
(`marked = true` encodes membership in the promoted core `𝒢` of `Theorem P-Sharp`). -/
inductive MarkedFormula (K : Type u) [AddCommGroup K] [Module F2 K] : Type u
  | aff (L : K →ₗ[F2] F2) (c : F2) : MarkedFormula K
  | xor (F₁ F₂ : MarkedFormula K) : MarkedFormula K
  | mul (marked : Bool) (A B : MarkedFormula K) : MarkedFormula K

/-- Single-hole context inside a `MarkedFormula K`, used both for the Single-Subtree
Pruning-Saving Corollary (Lemma 1A(3)) and for in-place Kill/Promote updates in `Theorem P-Sharp`. -/
inductive MarkedCtx (K : Type u) [AddCommGroup K] [Module F2 K] : Type u
  | hole : MarkedCtx K
  | xorL (C : MarkedCtx K) (R : MarkedFormula K) : MarkedCtx K
  | xorR (L : MarkedFormula K) (C : MarkedCtx K) : MarkedCtx K
  | mulL (m : Bool) (C : MarkedCtx K) (R : MarkedFormula K) : MarkedCtx K
  | mulR (m : Bool) (L : MarkedFormula K) (C : MarkedCtx K) : MarkedCtx K

namespace MarkedFormula

variable {K : Type u} [AddCommGroup K] [Module F2 K]

/-- Erase promotion marks to recover the underlying `SharedMultFormula K`. -/
def toFormula : MarkedFormula K → SharedMultFormula K
  | .aff L c => .aff L c
  | .xor F₁ F₂ => .xor F₁.toFormula F₂.toFormula
  | .mul _ A B => .mul A.toFormula B.toFormula

/-- Lift a `SharedMultFormula K` with all AND-gates initially unmarked (`𝒢 = ∅`). -/
def ofShared : SharedMultFormula K → MarkedFormula K
  | .aff L c => .aff L c
  | .xor F₁ F₂ => .xor (ofShared F₁) (ofShared F₂)
  | .mul A B => .mul false (ofShared A) (ofShared B)

def eval (F : MarkedFormula K) (x : K) : F2 := F.toFormula.eval x

def andSize (F : MarkedFormula K) : ℕ := F.toFormula.andSize

def markCount : MarkedFormula K → ℕ
  | .aff _ _ => 0
  | .xor F₁ F₂ => F₁.markCount + F₂.markCount
  | .mul m A B => A.markCount + B.markCount + if m then 1 else 0

def unmarkedCount : MarkedFormula K → ℕ
  | .aff _ _ => 0
  | .xor F₁ F₂ => F₁.unmarkedCount + F₂.unmarkedCount
  | .mul m A B => A.unmarkedCount + B.unmarkedCount + if m then 0 else 1

@[simp] lemma ofShared_toFormula (F : SharedMultFormula K) :
    (ofShared F).toFormula = F := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [ofShared, toFormula, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ofShared, toFormula, ih₁, ih₂]

@[simp] lemma eval_aff (L : K →ₗ[F2] F2) (c : F2) (x : K) :
    (MarkedFormula.aff L c).eval x = L x + c := rfl

@[simp] lemma eval_xor (F₁ F₂ : MarkedFormula K) (x : K) :
    (MarkedFormula.xor F₁ F₂).eval x = F₁.eval x + F₂.eval x := rfl

@[simp] lemma eval_mul (m : Bool) (A B : MarkedFormula K) (x : K) :
    (MarkedFormula.mul m A B).eval x = A.eval x * B.eval x := rfl

@[simp] lemma andSize_aff (L : K →ₗ[F2] F2) (c : F2) :
    (MarkedFormula.aff L c).andSize = 0 := rfl

@[simp] lemma andSize_xor (F₁ F₂ : MarkedFormula K) :
    (MarkedFormula.xor F₁ F₂).andSize = F₁.andSize + F₂.andSize := rfl

@[simp] lemma andSize_mul (m : Bool) (A B : MarkedFormula K) :
    (MarkedFormula.mul m A B).andSize = A.andSize + B.andSize + 1 := rfl

lemma markCount_add_unmarkedCount (F : MarkedFormula K) :
    F.markCount + F.unmarkedCount = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp only [markCount, unmarkedCount, andSize_xor]; omega
  | mul m _ _ ihA ihB =>
    cases m <;> simp only [markCount, unmarkedCount, andSize_mul, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Pullback of a marked formula to an affine subspace `a + W`. -/
def restrictSub (a : K) (W : Submodule F2 K) : MarkedFormula K → MarkedFormula W
  | .aff L c => .aff (L.comp W.subtype) (L a + c)
  | .xor F₁ F₂ => .xor (F₁.restrictSub a W) (F₂.restrictSub a W)
  | .mul m A B => .mul m (A.restrictSub a W) (B.restrictSub a W)

lemma restrictSub_toFormula (a : K) (W : Submodule F2 K) (F : MarkedFormula K) :
    (F.restrictSub a W).toFormula = F.toFormula.restrictSub a W := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, toFormula, SharedMultFormula.restrictSub,
      SharedMultFormula.restrictAffine, ih₁, ih₂]
  | mul _ _ _ ihA ihB => simp [restrictSub, toFormula, SharedMultFormula.restrictSub,
      SharedMultFormula.restrictAffine, ihA, ihB]

lemma restrictSub_eval (a : K) (W : Submodule F2 K) (F : MarkedFormula K) (w : W) :
    (F.restrictSub a W).eval w = F.eval (a + w.val) := by
  simp only [eval, restrictSub_toFormula, SharedMultFormula.restrictSub_eval]

lemma restrictSub_andSize (a : K) (W : Submodule F2 K) (F : MarkedFormula K) :
    (F.restrictSub a W).andSize = F.andSize := by
  simp only [andSize, restrictSub_toFormula, SharedMultFormula.restrictSub_andSize]

lemma restrictSub_unmarkedCount (a : K) (W : Submodule F2 K) (F : MarkedFormula K) :
    (F.restrictSub a W).unmarkedCount = F.unmarkedCount := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictSub, unmarkedCount, ih₁, ih₂]
  | mul _ _ _ ihA ihB => simp [restrictSub, unmarkedCount, ihA, ihB]

/-- Core invariant (G1): for every marked AND-gate `g = A · B` in `F` and every `p` with
`rootEval p = 0`, both `A.eval p = 1` and `B.eval p = 1`. -/
def MarkedAllOneOnZero (rootEval : K → F2) : MarkedFormula K → Prop
  | .aff _ _ => True
  | .xor F₁ F₂ => MarkedAllOneOnZero rootEval F₁ ∧ MarkedAllOneOnZero rootEval F₂
  | .mul false A B => MarkedAllOneOnZero rootEval A ∧ MarkedAllOneOnZero rootEval B
  | .mul true A B =>
    (∀ p : K, rootEval p = 0 → A.eval p = 1 ∧ B.eval p = 1) ∧
    MarkedAllOneOnZero rootEval A ∧ MarkedAllOneOnZero rootEval B

/-- Non-degeneracy invariant (G2): every AND-gate `A · B` in `F` has non-constant children. -/
def AllNonDeg : MarkedFormula K → Prop
  | .aff _ _ => True
  | .xor F₁ F₂ => AllNonDeg F₁ ∧ AllNonDeg F₂
  | .mul _ A B => NonConst A.eval ∧ NonConst B.eval ∧ AllNonDeg A ∧ AllNonDeg B

/-- Termination condition: every unmarked AND-gate in `F` has size `< M₀`. -/
def AllUnmarkedLt (M₀ : ℕ) : MarkedFormula K → Prop
  | .aff _ _ => True
  | .xor F₁ F₂ => AllUnmarkedLt M₀ F₁ ∧ AllUnmarkedLt M₀ F₂
  | .mul false A B => A.andSize + B.andSize + 1 < M₀ ∧ AllUnmarkedLt M₀ A ∧ AllUnmarkedLt M₀ B
  | .mul true A B => AllUnmarkedLt M₀ A ∧ AllUnmarkedLt M₀ B

lemma ofShared_markedAllOneOnZero (rootEval : K → F2) (F : SharedMultFormula K) :
    (ofShared F).MarkedAllOneOnZero rootEval := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul _ _ ihA ihB => exact ⟨ihA, ihB⟩

lemma restrictSub_markedAllOneOnZero (a : K) (W : Submodule F2 K)
    {rootEval : K → F2} {F : MarkedFormula K} (h : F.MarkedAllOneOnZero rootEval) :
    (F.restrictSub a W).MarkedAllOneOnZero (fun w => rootEval (a + w.val)) := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul m A B ihA ihB =>
    cases m
    · exact ⟨ihA h.1, ihB h.2⟩
    · refine ⟨fun w hw => ?_, ihA h.2.1, ihB h.2.2⟩
      simpa [restrictSub_eval] using h.1 (a + w.val) hw

open Classical in
/-- Semantic constant simplification of a `MarkedFormula`: eliminates every AND-gate with a
semantically constant child (`0` or `1`) without increasing `andSize` or `unmarkedCount`, while
preserving `eval` and Core Invariant (G1) and establishing Non-Degeneracy (G2). -/
noncomputable def simplifyConst : MarkedFormula K → MarkedFormula K
  | .aff L c => .aff L c
  | .xor F₁ F₂ => .xor F₁.simplifyConst F₂.simplifyConst
  | .mul m A B =>
    let A' := A.simplifyConst
    let B' := B.simplifyConst
    if ∀ x : K, A'.eval x = 0 then .aff 0 0
    else if ∀ x : K, B'.eval x = 0 then .aff 0 0
    else if ∀ x : K, A'.eval x = 1 then B'
    else if ∀ x : K, B'.eval x = 1 then A'
    else .mul m A' B'

lemma simplifyConst_eval (F : MarkedFormula K) (x : K) :
    F.simplifyConst.eval x = F.eval x := by
  classical
  induction F with
  | aff _ _ => rfl
  | xor F₁ F₂ ih₁ ih₂ => simp [simplifyConst, ih₁, ih₂]
  | mul m A B ihA ihB =>
    unfold simplifyConst
    dsimp only
    split_ifs with hA0 hB0 hA1 hB1
    · simp [← ihA, hA0 x]
    · simp [← ihB, hB0 x]
    · simp [ihB, ← ihA, hA1 x]
    · simp [ihA, ← ihB, hB1 x]
    · simp [ihA, ihB]

lemma simplifyConst_andSize_le (F : MarkedFormula K) :
    F.simplifyConst.andSize ≤ F.andSize := by
  classical
  induction F with
  | aff _ _ => simp [simplifyConst]
  | xor F₁ F₂ ih₁ ih₂ => simp only [simplifyConst, andSize_xor]; omega
  | mul m A B ihA ihB =>
    unfold simplifyConst; dsimp only
    split_ifs <;> simp only [andSize_aff, andSize_mul] <;> omega

lemma simplifyConst_unmarkedCount_le (F : MarkedFormula K) :
    F.simplifyConst.unmarkedCount ≤ F.unmarkedCount := by
  classical
  induction F with
  | aff _ _ => simp [simplifyConst]
  | xor F₁ F₂ ih₁ ih₂ => simp only [simplifyConst, unmarkedCount]; omega
  | mul m A B ihA ihB =>
    unfold simplifyConst; dsimp only
    split_ifs <;> cases m <;> simp only [unmarkedCount, Bool.false_eq_true, ↓reduceIte] <;> omega

lemma simplifyConst_allNonDeg (F : MarkedFormula K) :
    F.simplifyConst.AllNonDeg := by
  classical
  induction F with
  | aff _ _ => trivial
  | xor F₁ F₂ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul m A B ihA ihB =>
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

lemma simplifyConst_markedAllOneOnZero {rootEval : K → F2} {F : MarkedFormula K}
    (h : F.MarkedAllOneOnZero rootEval) :
    F.simplifyConst.MarkedAllOneOnZero rootEval := by
  classical
  induction F with
  | aff _ _ => trivial
  | xor F₁ F₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mul m A B ihA ihB =>
    unfold simplifyConst; dsimp only
    cases m
    · split_ifs
      · trivial
      · trivial
      · exact ihB h.2
      · exact ihA h.1
      · exact ⟨ihA h.1, ihB h.2⟩
    · split_ifs
      · trivial
      · trivial
      · exact ihB h.2.2
      · exact ihA h.2.1
      · refine ⟨fun p hp => ?_, ihA h.2.1, ihB h.2.2⟩
        rw [simplifyConst_eval, simplifyConst_eval]
        exact h.1 p hp

/-- **4-Line Degree Bound:** If every unmarked AND-gate in `F` has size `< M₀` (`1 ≤ M₀`), then
`deg_{𝔽₂}(F) ≤ (F.markCount + 1) * M₀`. -/
lemma allUnmarkedLt_deg {M₀ : ℕ} (hM₀ : 1 ≤ M₀) {F : MarkedFormula K}
    (hlt : F.AllUnmarkedLt M₀) :
    IsSumOfAffineProducts ((F.markCount + 1) * M₀) F.eval := by
  induction F with
  | aff L c =>
    have h1 : 1 ≤ (0 + 1) * M₀ := by omega
    exact IsSumOfAffineProducts.of_affine h1 L c
  | xor F₁ F₂ ih₁ ih₂ =>
    have h₁ : IsSumOfAffineProducts ((F₁.markCount + F₂.markCount + 1) * M₀) F₁.eval :=
      (ih₁ hlt.1).mono (Nat.mul_le_mul_right M₀ (by omega))
    have h₂ : IsSumOfAffineProducts ((F₁.markCount + F₂.markCount + 1) * M₀) F₂.eval :=
      (ih₂ hlt.2).mono (Nat.mul_le_mul_right M₀ (by omega))
    exact h₁.add h₂
  | mul m A B ihA ihB =>
    cases m
    · have hsz : (MarkedFormula.mul false A B).andSize + 1 ≤ M₀ := by
        simp only [andSize_mul]; have := hlt.1; omega
      have hle : M₀ ≤ ((MarkedFormula.mul false A B).markCount + 1) * M₀ :=
        Nat.le_mul_of_pos_left M₀ (Nat.succ_pos _)
      exact (MarkedFormula.mul false A B).toFormula.eval_isSumOfAffineProducts.mono (le_trans hsz hle)
    · have hA := ihA hlt.1
      have hB := ihB hlt.2
      have hmul := hA.mul hB
      have heq : (A.markCount + 1) * M₀ + (B.markCount + 1) * M₀ =
          ((MarkedFormula.mul true A B).markCount + 1) * M₀ := by
        simp only [markCount, ↓reduceIte]; ring
      rw [heq] at hmul
      exact hmul

/-- Free child-ports of the promoted core `𝒢`: children of marked AND-gates containing no marked
AND-gates themselves. They are automatically pairwise disjoint and disjoint from `𝒢`. -/
def freePorts : MarkedFormula K → List (MarkedFormula K)
  | .aff _ _ => []
  | .xor F₁ F₂ => F₁.freePorts ++ F₂.freePorts
  | .mul false A B => A.freePorts ++ B.freePorts
  | .mul true A B =>
    (if A.markCount = 0 then [A] else A.freePorts) ++
    (if B.markCount = 0 then [B] else B.freePorts)

lemma freePorts_length_ge (F : MarkedFormula K) (hpos : 1 ≤ F.markCount) :
    F.markCount + 1 ≤ F.freePorts.length := by
  induction F with
  | aff _ _ => simp [markCount] at hpos
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [markCount, freePorts, List.length_append] at hpos ⊢
    by_cases h1 : 1 ≤ F₁.markCount
    · by_cases h2 : 1 ≤ F₂.markCount
      · have := ih₁ h1; have := ih₂ h2; omega
      · have := ih₁ h1; omega
    · have := ih₂ (by omega); omega
  | mul m A B ihA ihB =>
    cases m
    · simp only [markCount, Bool.false_eq_true, ↓reduceIte, add_zero, freePorts, List.length_append] at hpos ⊢
      by_cases h1 : 1 ≤ A.markCount
      · by_cases h2 : 1 ≤ B.markCount
        · have := ihA h1; have := ihB h2; omega
        · have := ihA h1; omega
      · have := ihB (by omega); omega
    · simp only [markCount, ↓reduceIte, freePorts, List.length_append]
      have hL : A.markCount + 1 ≤ (if A.markCount = 0 then [A] else A.freePorts).length := by
        split_ifs with h0
        · simp [h0]
        · exact ihA (by omega)
      have hR : B.markCount + 1 ≤ (if B.markCount = 0 then [B] else B.freePorts).length := by
        split_ifs with h0
        · simp [h0]
        · exact ihB (by omega)
      omega

lemma freePorts_size_sum_le (F : MarkedFormula K) :
    (F.freePorts.map MarkedFormula.andSize).sum + F.markCount ≤ F.andSize := by
  induction F with
  | aff _ _ => simp [freePorts, markCount]
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [freePorts, List.map_append, List.sum_append, markCount, andSize_xor]; omega
  | mul m A B ihA ihB =>
    cases m
    · simp only [freePorts, List.map_append, List.sum_append, markCount, Bool.false_eq_true,
        ↓reduceIte, add_zero, andSize_mul]; omega
    · simp only [freePorts, List.map_append, List.sum_append, markCount, ↓reduceIte, andSize_mul]
      have hL : ((if A.markCount = 0 then [A] else A.freePorts).map MarkedFormula.andSize).sum +
          A.markCount ≤ A.andSize := by
        split_ifs with h0
        · simp [h0]
        · exact ihA
      have hR : ((if B.markCount = 0 then [B] else B.freePorts).map MarkedFormula.andSize).sum +
          B.markCount ≤ B.andSize := by
        split_ifs with h0
        · simp [h0]
        · exact ihB
      omega

lemma freePorts_allNonDeg {F : MarkedFormula K} (hnd : F.AllNonDeg) :
    ∀ C ∈ F.freePorts, NonConst C.eval := by
  induction F with
  | aff _ _ => intro _ h; simp [freePorts] at h
  | xor F₁ F₂ ih₁ ih₂ =>
    intro C hC
    rcases List.mem_append.mp hC with h1 | h2
    · exact ih₁ hnd.1 C h1
    · exact ih₂ hnd.2 C h2
  | mul m A B ihA ihB =>
    cases m
    · intro C hC
      rcases List.mem_append.mp hC with h1 | h2
      · exact ihA hnd.2.2.1 C h1
      · exact ihB hnd.2.2.2 C h2
    · intro C hC
      rcases List.mem_append.mp hC with h1 | h2
      · split_ifs at h1
        · simp only [List.mem_singleton] at h1; subst h1; exact hnd.1
        · exact ihA hnd.2.2.1 C h1
      · split_ifs at h2
        · simp only [List.mem_singleton] at h2; subst h2; exact hnd.2.1
        · exact ihB hnd.2.2.2 C h2

lemma freePorts_allOneOnZero {rootEval : K → F2} {F : MarkedFormula K}
    (hg1 : F.MarkedAllOneOnZero rootEval) :
    ∀ C ∈ F.freePorts, ∀ p : K, rootEval p = 0 → C.eval p = 1 := by
  induction F with
  | aff _ _ => intro _ h; simp [freePorts] at h
  | xor F₁ F₂ ih₁ ih₂ =>
    intro C hC
    rcases List.mem_append.mp hC with h1 | h2
    · exact ih₁ hg1.1 C h1
    · exact ih₂ hg1.2 C h2
  | mul m A B ihA ihB =>
    cases m
    · intro C hC
      rcases List.mem_append.mp hC with h1 | h2
      · exact ihA hg1.1 C h1
      · exact ihB hg1.2 C h2
    · intro C hC
      rcases List.mem_append.mp hC with h1 | h2
      · split_ifs at h1
        · simp only [List.mem_singleton] at h1; subst h1
          exact fun p hp => (hg1.1 p hp).1
        · exact ihA hg1.2.1 C h1
      · split_ifs at h2
        · simp only [List.mem_singleton] at h2; subst h2
          exact fun p hp => (hg1.1 p hp).2
        · exact ihB hg1.2.2 C h2

private lemma list_exists_min_le_avg {α : Type*} (f : α → ℕ) :
    ∀ l : List α, l ≠ [] → ∃ x ∈ l, l.length * f x ≤ (l.map f).sum
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self .., by simp⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm_mem, hm_le⟩ := list_exists_min_le_avg f (b :: rest) (List.cons_ne_nil _ _)
    by_cases ha : f a ≤ f m
    · refine ⟨a, List.mem_cons_self .., ?_⟩
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hm_le ⊢
      have hmul : (b :: rest).length * f a ≤ (b :: rest).length * f m :=
        Nat.mul_le_mul_left _ ha
      nlinarith
    · refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hm_le ⊢
      nlinarith

/-- Whenever `1 ≤ F.markCount`, there exists a free child-port `C_star` satisfying
`(F.markCount + 1) * C_star.andSize + F.markCount ≤ F.andSize`, `NonConst C_star.eval`, and
`∀ p, rootEval p = 0 → C_star.eval p = 1`. -/
lemma exists_small_freePort {rootEval : K → F2} {F : MarkedFormula K}
    (hpos : 1 ≤ F.markCount) (hnd : F.AllNonDeg) (hg1 : F.MarkedAllOneOnZero rootEval) :
    ∃ C : MarkedFormula K,
      (F.markCount + 1) * C.andSize + F.markCount ≤ F.andSize ∧
      NonConst C.eval ∧
      ∀ p : K, rootEval p = 0 → C.eval p = 1 := by
  have hlen := F.freePorts_length_ge hpos
  have hne : F.freePorts ≠ [] := by
    intro hnil; rw [hnil] at hlen; simp at hlen
  obtain ⟨C, hC_mem, hC_avg⟩ := list_exists_min_le_avg MarkedFormula.andSize F.freePorts hne
  have hsum := F.freePorts_size_sum_le
  have hmul : (F.markCount + 1) * C.andSize ≤ F.freePorts.length * C.andSize :=
    Nat.mul_le_mul_right C.andSize hlen
  exact ⟨C, by omega, F.freePorts_allNonDeg hnd C hC_mem, F.freePorts_allOneOnZero hg1 C hC_mem⟩

end MarkedFormula

namespace MarkedCtx

variable {K : Type u} [AddCommGroup K] [Module F2 K]

def plug : MarkedCtx K → MarkedFormula K → MarkedFormula K
  | .hole, H => H
  | .xorL C R, H => .xor (C.plug H) R
  | .xorR L C, H => .xor L (C.plug H)
  | .mulL m C R, H => .mul m (C.plug H) R
  | .mulR m L C, H => .mul m L (C.plug H)

def ctxSize : MarkedCtx K → ℕ
  | .hole => 0
  | .xorL C R => C.ctxSize + R.andSize
  | .xorR L C => L.andSize + C.ctxSize
  | .mulL _ C R => C.ctxSize + R.andSize + 1
  | .mulR _ L C => L.andSize + C.ctxSize + 1

def ctxUnmarked : MarkedCtx K → ℕ
  | .hole => 0
  | .xorL C R => C.ctxUnmarked + R.unmarkedCount
  | .xorR L C => L.unmarkedCount + C.ctxUnmarked
  | .mulL m C R => C.ctxUnmarked + R.unmarkedCount + if m then 0 else 1
  | .mulR m L C => L.unmarkedCount + C.ctxUnmarked + if m then 0 else 1

def restrictSub (a : K) (W : Submodule F2 K) : MarkedCtx K → MarkedCtx W
  | .hole => .hole
  | .xorL C R => .xorL (C.restrictSub a W) (R.restrictSub a W)
  | .xorR L C => .xorR (L.restrictSub a W) (C.restrictSub a W)
  | .mulL m C R => .mulL m (C.restrictSub a W) (R.restrictSub a W)
  | .mulR m L C => .mulR m (L.restrictSub a W) (C.restrictSub a W)

lemma plug_andSize (C : MarkedCtx K) (H : MarkedFormula K) :
    (C.plug H).andSize = C.ctxSize + H.andSize := by
  induction C with
  | hole => simp [plug, ctxSize]
  | xorL _ _ ih => simp [plug, ctxSize, ih]; omega
  | xorR _ _ ih => simp [plug, ctxSize, ih]; omega
  | mulL _ _ _ ih => simp [plug, ctxSize, ih]; omega
  | mulR _ _ _ ih => simp [plug, ctxSize, ih]; omega

lemma plug_unmarkedCount (C : MarkedCtx K) (H : MarkedFormula K) :
    (C.plug H).unmarkedCount = C.ctxUnmarked + H.unmarkedCount := by
  induction C with
  | hole => simp [plug, ctxUnmarked]
  | xorL _ _ ih => simp [plug, ctxUnmarked, MarkedFormula.unmarkedCount, ih]; omega
  | xorR _ _ ih => simp [plug, ctxUnmarked, MarkedFormula.unmarkedCount, ih]; omega
  | mulL _ _ _ ih => simp [plug, ctxUnmarked, MarkedFormula.unmarkedCount, ih]; omega
  | mulR _ _ _ ih => simp [plug, ctxUnmarked, MarkedFormula.unmarkedCount, ih]; omega

lemma restrictSub_plug (a : K) (W : Submodule F2 K) (C : MarkedCtx K) (H : MarkedFormula K) :
    (C.restrictSub a W).plug (H.restrictSub a W) = (C.plug H).restrictSub a W := by
  induction C with
  | hole => rfl
  | xorL _ _ ih => simp [restrictSub, plug, MarkedFormula.restrictSub, ih]
  | xorR _ _ ih => simp [restrictSub, plug, MarkedFormula.restrictSub, ih]
  | mulL _ _ _ ih => simp [restrictSub, plug, MarkedFormula.restrictSub, ih]
  | mulR _ _ _ ih => simp [restrictSub, plug, MarkedFormula.restrictSub, ih]

lemma plug_eval_congr (C : MarkedCtx K) {H₁ H₂ : MarkedFormula K} {x : K}
    (heq : H₁.eval x = H₂.eval x) :
    (C.plug H₁).eval x = (C.plug H₂).eval x := by
  induction C with
  | hole => exact heq
  | xorL _ _ ih => simp [plug, ih]
  | xorR _ _ ih => simp [plug, ih]
  | mulL _ _ _ ih => simp [plug, ih]
  | mulR _ _ _ ih => simp [plug, ih]

lemma plug_allNonDeg_hole (C : MarkedCtx K) {H : MarkedFormula K}
    (h : (C.plug H).AllNonDeg) : H.AllNonDeg := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | mulL _ _ _ ih => exact ih h.2.2.1
  | mulR _ _ _ ih => exact ih h.2.2.2

lemma plug_allNonDeg_mark (C : MarkedCtx K) {A B : MarkedFormula K}
    (h : (C.plug (.mul false A B)).AllNonDeg) :
    (C.plug (.mul true A B)).AllNonDeg := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ⟨ih h.1, h.2⟩
  | xorR _ _ ih => exact ⟨h.1, ih h.2⟩
  | mulL _ C _ ih =>
    have heq : (C.plug (.mul true A B)).eval = (C.plug (.mul false A B)).eval :=
      funext fun x => C.plug_eval_congr rfl
    exact ⟨heq ▸ h.1, h.2.1, ih h.2.2.1, h.2.2.2⟩
  | mulR _ _ C ih =>
    have heq : (C.plug (.mul true A B)).eval = (C.plug (.mul false A B)).eval :=
      funext fun x => C.plug_eval_congr rfl
    exact ⟨h.1, heq ▸ h.2.1, h.2.2.1, ih h.2.2.2⟩

lemma plug_markedAllOneOnZero_hole {rootEval : K → F2} (C : MarkedCtx K) {H : MarkedFormula K}
    (h : (C.plug H).MarkedAllOneOnZero rootEval) : H.MarkedAllOneOnZero rootEval := by
  induction C with
  | hole => exact h
  | xorL _ _ ih => exact ih h.1
  | xorR _ _ ih => exact ih h.2
  | mulL m _ _ ih => cases m <;> [exact ih h.1; exact ih h.2.1]
  | mulR m _ _ ih => cases m <;> [exact ih h.2; exact ih h.2.2]

lemma plug_markedAllOneOnZero_replace {rootEval : K → F2} (C : MarkedCtx K)
    {H₁ H₂ : MarkedFormula K}
    (h₁ : (C.plug H₁).MarkedAllOneOnZero rootEval)
    (h₂ : H₂.MarkedAllOneOnZero rootEval)
    (heq : ∀ x : K, rootEval x = 0 → H₁.eval x = H₂.eval x) :
    (C.plug H₂).MarkedAllOneOnZero rootEval := by
  induction C with
  | hole => exact h₂
  | xorL _ _ ih => exact ⟨ih h₁.1, h₁.2⟩
  | xorR _ _ ih => exact ⟨h₁.1, ih h₁.2⟩
  | mulL m C R ih =>
    cases m
    · exact ⟨ih h₁.1, h₁.2⟩
    · refine ⟨fun p hp => ?_, ih h₁.2.1, h₁.2.2⟩
      rw [← C.plug_eval_congr (heq p hp)]
      exact h₁.1 p hp
  | mulR m L C ih =>
    cases m
    · exact ⟨h₁.1, ih h₁.2⟩
    · refine ⟨fun p hp => ?_, h₁.2.1, ih h₁.2.2⟩
      rw [← C.plug_eval_congr (heq p hp)]
      exact h₁.1 p hp

/-- Single-subtree saving propagation along any context `C : MarkedCtx K`. -/
lemma activePruneSize_propagate (C : MarkedCtx K) (H : MarkedFormula K) (p : K) (S : ℕ)
    (hsave : activePruneSize H.toFormula p + S ≤ H.andSize) :
    activePruneSize (C.plug H).toFormula p + S ≤ (C.plug H).andSize := by
  induction C with
  | hole => exact hsave
  | xorL C R ih =>
    have hR := activePruneSize_le_andSize R.toFormula p
    simp only [plug, MarkedFormula.toFormula, activePruneSize, MarkedFormula.andSize_xor] at ih ⊢
    change activePruneSize (C.plug H).toFormula p + activePruneSize R.toFormula p + S ≤
      (C.plug H).andSize + R.andSize
    have hR' : activePruneSize R.toFormula p ≤ R.andSize := hR
    omega
  | xorR L C ih =>
    have hL := activePruneSize_le_andSize L.toFormula p
    simp only [plug, MarkedFormula.toFormula, activePruneSize, MarkedFormula.andSize_xor] at ih ⊢
    have hL' : activePruneSize L.toFormula p ≤ L.andSize := hL
    omega
  | mulL m C R ih =>
    have hR : activePruneSize R.toFormula p ≤ R.andSize := activePruneSize_le_andSize R.toFormula p
    have hSP : S ≤ (C.plug H).andSize := by rw [C.plug_andSize]; omega
    simp only [plug, MarkedFormula.toFormula, activePruneSize, MarkedFormula.andSize_mul]
    split_ifs <;> omega
  | mulR m L C ih =>
    have hL : activePruneSize L.toFormula p ≤ L.andSize := activePruneSize_le_andSize L.toFormula p
    have hSP : S ≤ (C.plug H).andSize := by rw [C.plug_andSize]; omega
    simp only [plug, MarkedFormula.toFormula, activePruneSize, MarkedFormula.andSize_mul]
    split_ifs <;> omega

/-- **Lemma 1A(3) (`single_subtree_pruning_saving`):**
For EVERY AND-gate `g = A · B` anywhere inside `F = C.plug (.mul m A B)`:
- if `A.eval p = 0`, then `activePruneSize F.toFormula p + B.andSize ≤ F.andSize`;
- if `B.eval p = 0`, then `activePruneSize F.toFormula p + A.andSize ≤ F.andSize`. -/
theorem single_subtree_pruning_saving (C : MarkedCtx K) (m : Bool) (A B : MarkedFormula K) (p : K) :
    (A.eval p = 0 → activePruneSize (C.plug (.mul m A B)).toFormula p + B.andSize ≤
        (C.plug (.mul m A B)).andSize) ∧
    (B.eval p = 0 → activePruneSize (C.plug (.mul m A B)).toFormula p + A.andSize ≤
        (C.plug (.mul m A B)).andSize) := by
  have hA_le : activePruneSize A.toFormula p ≤ A.andSize := activePruneSize_le_andSize A.toFormula p
  have hB_le : activePruneSize B.toFormula p ≤ B.andSize := activePruneSize_le_andSize B.toFormula p
  constructor
  · intro hA0
    have hA_ne1 : A.toFormula.eval p ≠ 1 := by change A.eval p ≠ 1; rw [hA0]; decide
    refine C.activePruneSize_propagate (.mul m A B) p B.andSize ?_
    simp only [MarkedFormula.toFormula, activePruneSize, hA_ne1, ↓reduceIte, MarkedFormula.andSize_mul]
    split_ifs <;> omega
  · intro hB0
    have hB_ne1 : B.toFormula.eval p ≠ 1 := by change B.eval p ≠ 1; rw [hB0]; decide
    refine C.activePruneSize_propagate (.mul m A B) p A.andSize ?_
    simp only [MarkedFormula.toFormula, activePruneSize, hB_ne1, ↓reduceIte, MarkedFormula.andSize_mul]
    split_ifs <;> omega

/-- Either every unmarked AND-gate in `F` has size `< M₀`, or `F = C.plug (.mul false A B)` for
some unmarked AND-gate of size `≥ M₀`. -/
lemma exists_big_unmarked_or_all_small (M₀ : ℕ) (F : MarkedFormula K) :
    F.AllUnmarkedLt M₀ ∨
    ∃ (C : MarkedCtx K) (A B : MarkedFormula K),
      F = C.plug (.mul false A B) ∧ M₀ ≤ (MarkedFormula.mul false A B).andSize := by
  induction F with
  | aff _ _ => exact Or.inl trivial
  | xor F₁ F₂ ih₁ ih₂ =>
    rcases ih₁ with h1 | ⟨C, A, B, rfl, hsz⟩
    · rcases ih₂ with h2 | ⟨C, A, B, rfl, hsz⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨.xorR F₁ C, A, B, rfl, hsz⟩
    · exact Or.inr ⟨.xorL C F₂, A, B, rfl, hsz⟩
  | mul m A B ihA ihB =>
    cases m
    · by_cases hbig : M₀ ≤ (MarkedFormula.mul false A B).andSize
      · exact Or.inr ⟨.hole, A, B, rfl, hbig⟩
      · rcases ihA with hA | ⟨C, A', B', rfl, hsz⟩
        · rcases ihB with hB | ⟨C, A', B', rfl, hsz⟩
          · exact Or.inl ⟨by simp only [MarkedFormula.andSize_mul] at hbig; omega, hA, hB⟩
          · exact Or.inr ⟨.mulR false A C, A', B', rfl, hsz⟩
        · exact Or.inr ⟨.mulL false C B, A', B', rfl, hsz⟩
    · rcases ihA with hA | ⟨C, A', B', rfl, hsz⟩
      · rcases ihB with hB | ⟨C, A', B', rfl, hsz⟩
        · exact Or.inl ⟨hA, hB⟩
        · exact Or.inr ⟨.mulR true A C, A', B', rfl, hsz⟩
      · exact Or.inr ⟨.mulL true C B, A', B', rfl, hsz⟩

end MarkedCtx

/-- **Promotion-and-Kill Loop (`theorem_p_sharp_loop`):**
Maintains a semantically constant-simplified `MarkedFormula U` with budget `c_U ≤ T = γ₀ (Δ + 1)`,
saving invariant `c_U ≤ μ (K_sz - s(F))`, and invariants (G1)-(G2) until every unmarked AND-gate
has size `< M₀`. -/
private lemma theorem_p_sharp_loop {M₀ K_sz c₀ : ℕ} (hM₀ : 2 ≤ M₀) (hc₀ : c₀ ≤ K_sz + 1) :
    let Δ : ℕ := K_sz + 1 - c₀
    let γ₀ : ℝ := ((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1)
    let μ : ℝ := 1 / 2 + 1 / (2 * (M₀ : ℝ))
    let T : ℝ := γ₀ * ((Δ : ℝ) + 1)
    ∀ (m : ℕ) (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (F : MarkedFormula U) (c_U : ℕ),
      F.andSize + F.unmarkedCount ≤ m →
      F.andSize ≤ K_sz →
      F.AllNonDeg →
      F.MarkedAllOneOnZero F.eval →
      (c_U : ℝ) ≤ T →
      (c_U : ℝ) ≤ μ * ((K_sz - F.andSize : ℕ) : ℝ) →
      (∀ c_zero : ℕ, HasConstRestriction F.eval 0 c_zero → c₀ ≤ c_U + c_zero) →
      ∃ (a : U) (W : Submodule F2 U) (c_add : ℕ) (F_fin : MarkedFormula W),
        Module.finrank F2 U ≤ Module.finrank F2 W + c_add ∧
        ((c_U + c_add : ℕ) : ℝ) ≤ T ∧
        F_fin.andSize ≤ K_sz ∧
        F_fin.AllNonDeg ∧
        F_fin.MarkedAllOneOnZero F_fin.eval ∧
        F_fin.AllUnmarkedLt M₀ ∧
        ∀ w : W, F_fin.eval w = F.eval (a + w.val) := by
  intro Δ γ₀ μ T m
  have hM₀_r : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by linarith
  have hM₀_sub_pos : (0 : ℝ) < (M₀ : ℝ) - 1 := by linarith
  have hM₀_add_pos : (0 : ℝ) < (M₀ : ℝ) + 1 := by linarith
  let θ : ℝ := 1 / 2 - 1 / (2 * (M₀ : ℝ))
  have hθ_pos : 0 < θ := by
    dsimp only [θ]; rw [sub_pos, one_div_lt_one_div (by positivity) (by norm_num)]; linarith
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hθ_lt_μ : θ < μ := by dsimp only [θ, μ]; linarith [div_pos (one_pos : (0 : ℝ) < 1) (mul_pos (by norm_num : (0 : ℝ) < 2) hM₀_pos)]
  have hγ₀_gt1 : 1 < γ₀ := by
    dsimp only [γ₀]; rw [one_lt_div hM₀_sub_pos]; linarith
  have hγ₀_pos : 0 < γ₀ := by linarith
  have hγ₀_inv : 1 / γ₀ = θ / μ := by
    dsimp only [γ₀, θ, μ]; field_simp
  have hμ_inv : 1 / μ = 1 + 1 / γ₀ := by
    dsimp only [γ₀, μ]; field_simp; ring
  have hT_div_γ₀ : T / γ₀ = (Δ : ℝ) + 1 := by
    dsimp only [T]; field_simp
  have hΔ_real : (Δ : ℝ) = (K_sz : ℝ) + 1 - (c₀ : ℝ) := by
    have : Δ + c₀ = K_sz + 1 := Nat.sub_add_cancel hc₀
    have hq : (Δ : ℝ) + (c₀ : ℝ) = (K_sz : ℝ) + 1 := by exact_mod_cast this
    linarith
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U _ _ _ F c_U hm hF_sz hF_nd hF_g1 hcU_T hsave hc₀_le
    rcases MarkedCtx.exists_big_unmarked_or_all_small M₀ F with hAllSmall | ⟨C, A, B, hF_eq, hP_big⟩
    · -- Termination: every unmarked AND-gate has size `< M₀`!
      refine ⟨0, ⊤, 0, F.restrictSub 0 ⊤, by simp, by simpa using hcU_T,
        by rw [F.restrictSub_andSize]; exact hF_sz, ?_, ?_, ?_, fun w => F.restrictSub_eval 0 ⊤ w⟩
      · -- `AllNonDeg` transfers cleanly across `(0, ⊤)`
        have hnd_top : ∀ G : MarkedFormula U, G.AllNonDeg → (G.restrictSub 0 ⊤).AllNonDeg := by
          intro G hG
          induction G with
          | aff _ _ => trivial
          | xor _ _ ih₁ ih₂ => exact ⟨ih₁ hG.1, ih₂ hG.2⟩
          | mul _ X Y ihX ihY =>
            refine ⟨?_, ?_, ihX hG.2.2.1, ihY hG.2.2.2⟩
            · exact ⟨let ⟨x, hx⟩ := hG.1.1; ⟨⟨x, trivial⟩, by simpa [MarkedFormula.restrictSub_eval] using hx⟩,
                let ⟨x, hx⟩ := hG.1.2; ⟨⟨x, trivial⟩, by simpa [MarkedFormula.restrictSub_eval] using hx⟩⟩
            · exact ⟨let ⟨x, hx⟩ := hG.2.1.1; ⟨⟨x, trivial⟩, by simpa [MarkedFormula.restrictSub_eval] using hx⟩,
                let ⟨x, hx⟩ := hG.2.1.2; ⟨⟨x, trivial⟩, by simpa [MarkedFormula.restrictSub_eval] using hx⟩⟩
        exact hnd_top F hF_nd
      · have hg := F.restrictSub_markedAllOneOnZero 0 ⊤ hF_g1
        have hev : (fun w : (⊤ : Submodule F2 U) => F.eval (0 + w.val)) = (F.restrictSub 0 ⊤).eval :=
          funext fun w => (F.restrictSub_eval 0 ⊤ w).symm
        rwa [hev] at hg
      · have hsm_top : ∀ G : MarkedFormula U, G.AllUnmarkedLt M₀ → (G.restrictSub 0 ⊤).AllUnmarkedLt M₀ := by
          intro G hG
          induction G with
          | aff _ _ => trivial
          | xor _ _ ih₁ ih₂ => exact ⟨ih₁ hG.1, ih₂ hG.2⟩
          | mul mk X Y ihX ihY =>
            cases mk
            · exact ⟨by simpa [MarkedFormula.restrictSub_andSize] using hG.1, ihX hG.2.1, ihY hG.2.2⟩
            · exact ⟨ihX hG.1, ihY hG.2⟩
        exact hsm_top F hAllSmall
    · -- Found unmarked big gate `P = .mul false A B` with `M₀ ≤ P.andSize`!
      set P : MarkedFormula U := .mul false A B
      have hP_nd : P.AllNonDeg := C.plug_allNonDeg_hole (hF_eq ▸ hF_nd)
      have hA_nc : NonConst A.eval := hP_nd.1
      have hB_nc : NonConst B.eval := hP_nd.2.1
      set s_min : ℕ := min A.andSize B.andSize
      -- Helper: if `(Δ : ℝ) < S_save + s_min`, then `A(u) = B(u) = 1` on `F⁻¹(0)`, so promote `P`!
      have promote_of_gt : (Δ : ℝ) < ((K_sz - F.andSize : ℕ) : ℝ) - (c_U : ℝ) + (s_min : ℝ) →
          ∃ (a : U) (W : Submodule F2 U) (c_add : ℕ) (F_fin : MarkedFormula W),
            Module.finrank F2 U ≤ Module.finrank F2 W + c_add ∧
            ((c_U + c_add : ℕ) : ℝ) ≤ T ∧
            F_fin.andSize ≤ K_sz ∧
            F_fin.AllNonDeg ∧
            F_fin.MarkedAllOneOnZero F_fin.eval ∧
            F_fin.AllUnmarkedLt M₀ ∧
            ∀ w : W, F_fin.eval w = F.eval (a + w.val) := by
        intro hgt
        have hAB_one : ∀ u : U, F.eval u = 0 → A.eval u = 1 ∧ B.eval u = 1 := by
          intro u hu0
          obtain ⟨W_u, hdim_u, hconst_u⟩ := shared_formula_activePrune_const F.toFormula u
          have hc₀_u : c₀ ≤ c_U + activePruneSize F.toFormula u + 1 := by
            have := hc₀_le (activePruneSize F.toFormula u + 1)
              ⟨u, W_u, hdim_u, fun w => (hconst_u w).trans hu0⟩
            omega
          have hc₀_ur : (c₀ : ℝ) ≤ (c_U : ℝ) + (activePruneSize F.toFormula u : ℝ) + 1 := by
            exact_mod_cast hc₀_u
          have hKF : ((K_sz - F.andSize : ℕ) : ℝ) = (K_sz : ℝ) - (F.andSize : ℝ) :=
            Nat.cast_sub hF_sz
          have hsave_le : (F.andSize : ℝ) - (activePruneSize F.toFormula u : ℝ) ≤
              (Δ : ℝ) - (((K_sz - F.andSize : ℕ) : ℝ) - (c_U : ℝ)) := by
            linarith only [hΔ_real, hKF, hc₀_ur]
          have hss := C.single_subtree_pruning_saving false A B u
          rw [← hF_eq] at hss
          constructor
          · by_contra hA_ne1
            have hA0 : A.eval u = 0 := (f2_eq_zero_or_one _).resolve_right hA_ne1
            have hpr := hss.1 hA0
            have hpr_r : (activePruneSize F.toFormula u : ℝ) + (B.andSize : ℝ) ≤ (F.andSize : ℝ) := by
              exact_mod_cast hpr
            have hmin_B : (s_min : ℝ) ≤ (B.andSize : ℝ) := by
              exact_mod_cast min_le_right A.andSize B.andSize
            linarith only [hgt, hsave_le, hpr_r, hmin_B]
          · by_contra hB_ne1
            have hB0 : B.eval u = 0 := (f2_eq_zero_or_one _).resolve_right hB_ne1
            have hpr := hss.2 hB0
            have hpr_r : (activePruneSize F.toFormula u : ℝ) + (A.andSize : ℝ) ≤ (F.andSize : ℝ) := by
              exact_mod_cast hpr
            have hmin_A : (s_min : ℝ) ≤ (A.andSize : ℝ) := by
              exact_mod_cast min_le_left A.andSize B.andSize
            linarith only [hgt, hsave_le, hpr_r, hmin_A]
        let F_next : MarkedFormula U := C.plug (.mul true A B)
        have hFn_eval : F_next.eval = F.eval :=
          funext fun x => by rw [hF_eq]; exact C.plug_eval_congr rfl
        have hFn_sz : F_next.andSize = F.andSize := by
          rw [hF_eq, C.plug_andSize, C.plug_andSize]; rfl
        have hFn_unm : F_next.unmarkedCount + 1 = F.unmarkedCount := by
          rw [hF_eq, C.plug_unmarkedCount, C.plug_unmarkedCount]
          simp only [P, MarkedFormula.unmarkedCount, Bool.false_eq_true, ↓reduceIte]; omega
        have hFn_lt : F_next.andSize + F_next.unmarkedCount < m := by omega
        have hFn_nd : F_next.AllNonDeg := C.plug_allNonDeg_mark (hF_eq ▸ hF_nd)
        have hFn_g1 : F_next.MarkedAllOneOnZero F_next.eval := by
          rw [hFn_eval]
          have hF_g1' : (C.plug P).MarkedAllOneOnZero F.eval := by rwa [← hF_eq]
          have hP_g1 : P.MarkedAllOneOnZero F.eval := C.plug_markedAllOneOnZero_hole hF_g1'
          exact C.plug_markedAllOneOnZero_replace hF_g1'
            ⟨hAB_one, hP_g1.1, hP_g1.2⟩ (fun _ _ => rfl)
        obtain ⟨a, W, c_add, F_fin, hdim, hcT, hsz, hnd, hg1, hsm, hev⟩ :=
          ih (F_next.andSize + F_next.unmarkedCount) hFn_lt U F_next c_U le_rfl
            (by omega) hFn_nd hFn_g1 hcU_T (by rw [hFn_sz]; exact hsave)
            (fun cz hcz => hc₀_le cz (hFn_eval ▸ hcz))
        exact ⟨a, W, c_add, F_fin, hdim, hcT, hsz, hnd, hg1, hsm, fun w => (hev w).trans (congrFun hFn_eval _)⟩
      -- Helper: kill `P ≡ 0` on `a₁ + W₁` of codimension `c₁` with `c₁ ≤ μ * P.andSize` and `c_U + c₁ ≤ T`!
      have kill_of_const : ∀ (c₁ : ℕ), HasConstRestriction P.eval 0 c₁ →
          ((c_U + c₁ : ℕ) : ℝ) ≤ T → (c₁ : ℝ) ≤ μ * (P.andSize : ℝ) →
          ∃ (a : U) (W : Submodule F2 U) (c_add : ℕ) (F_fin : MarkedFormula W),
            Module.finrank F2 U ≤ Module.finrank F2 W + c_add ∧
            ((c_U + c_add : ℕ) : ℝ) ≤ T ∧
            F_fin.andSize ≤ K_sz ∧
            F_fin.AllNonDeg ∧
            F_fin.MarkedAllOneOnZero F_fin.eval ∧
            F_fin.AllUnmarkedLt M₀ ∧
            ∀ w : W, F_fin.eval w = F.eval (a + w.val) := by
        intro c₁ ⟨a₁, W₁, hdim₁, hP0⟩ hc₁_T hc₁_μ
        let C₁ : MarkedCtx W₁ := C.restrictSub a₁ W₁
        let F_zero : MarkedFormula W₁ := C₁.plug (.aff 0 0)
        let F_next : MarkedFormula W₁ := F_zero.simplifyConst
        have hFsub_eq : F.restrictSub a₁ W₁ = C₁.plug (P.restrictSub a₁ W₁) := by
          rw [hF_eq, C.restrictSub_plug a₁ W₁ P]
        have hFz_eval : ∀ w : W₁, F_zero.eval w = F.eval (a₁ + w.val) := fun w => by
          rw [← F.restrictSub_eval a₁ W₁ w, hFsub_eq]
          refine C₁.plug_eval_congr ?_
          simp only [MarkedFormula.eval_aff, LinearMap.zero_apply, add_zero,
            MarkedFormula.restrictSub_eval]
          exact (hP0 w).symm
        have hFn_eval : ∀ w : W₁, F_next.eval w = F.eval (a₁ + w.val) := fun w =>
          (F_zero.simplifyConst_eval w).trans (hFz_eval w)
        have hFz_sz : F_zero.andSize + P.andSize = F.andSize := by
          have h1 : F_zero.andSize = (C.plug (.aff 0 0)).andSize := by
            have heq : F_zero = (C.plug (.aff 0 0)).restrictSub a₁ W₁ :=
              C.restrictSub_plug a₁ W₁ (.aff 0 0)
            rw [heq, MarkedFormula.restrictSub_andSize]
          rw [h1, C.plug_andSize, hF_eq, C.plug_andSize, MarkedFormula.andSize_aff]; omega
        have hFn_sz_le : F_next.andSize + P.andSize ≤ F.andSize := by
          have hsc : F_next.andSize ≤ F_zero.andSize := F_zero.simplifyConst_andSize_le
          omega
        have hFz_unm : F_zero.unmarkedCount ≤ F.unmarkedCount := by
          have h1 : F_zero.unmarkedCount = (C.plug (.aff 0 0)).unmarkedCount := by
            have heq : F_zero = (C.plug (.aff 0 0)).restrictSub a₁ W₁ :=
              C.restrictSub_plug a₁ W₁ (.aff 0 0)
            rw [heq, MarkedFormula.restrictSub_unmarkedCount]
          rw [h1, C.plug_unmarkedCount, hF_eq, C.plug_unmarkedCount]
          simp only [MarkedFormula.unmarkedCount]; omega
        have hFn_lt : F_next.andSize + F_next.unmarkedCount < m := by
          have hsc : F_next.unmarkedCount ≤ F_zero.unmarkedCount := F_zero.simplifyConst_unmarkedCount_le
          have hP_pos : 1 ≤ P.andSize := by omega
          omega
        have hFn_g1 : F_next.MarkedAllOneOnZero F_next.eval := by
          have h1 : (F.restrictSub a₁ W₁).MarkedAllOneOnZero F_next.eval := by
            have hg := F.restrictSub_markedAllOneOnZero a₁ W₁ hF_g1
            have hev : (fun w : W₁ => F.eval (a₁ + w.val)) = F_next.eval :=
              funext fun w => (hFn_eval w).symm
            rwa [hev] at hg
          rw [hFsub_eq] at h1
          have h2 : F_zero.MarkedAllOneOnZero F_next.eval :=
            C₁.plug_markedAllOneOnZero_replace h1 trivial fun w _ => by
              simp only [MarkedFormula.restrictSub_eval, MarkedFormula.eval_aff,
                LinearMap.zero_apply, add_zero]
              exact hP0 w
          exact F_zero.simplifyConst_markedAllOneOnZero h2
        have hsave_next : ((c_U + c₁ : ℕ) : ℝ) ≤ μ * ((K_sz - F_next.andSize : ℕ) : ℝ) := by
          have hdiff : (K_sz - F.andSize) + P.andSize ≤ K_sz - F_next.andSize := by omega
          have hdiff_r : ((K_sz - F.andSize : ℕ) : ℝ) + (P.andSize : ℝ) ≤
              ((K_sz - F_next.andSize : ℕ) : ℝ) := by exact_mod_cast hdiff
          push_cast
          nlinarith only [hsave, hc₁_μ, hdiff_r, hμ_pos]
        have hc₀_next : ∀ c_zero : ℕ, HasConstRestriction F_next.eval 0 c_zero →
            c₀ ≤ (c_U + c₁) + c_zero := by
          intro cz hcz
          have hcz' : HasConstRestriction (fun w : W₁ => F.eval (a₁ + w.val)) 0 cz := by
            rwa [funext hFn_eval] at hcz
          have htr := hasConstRestriction_trans_subspace a₁ W₁ hdim₁ hcz'
          have := hc₀_le (c₁ + cz) htr
          omega
        obtain ⟨a₂, W₂, c_add₂, F_fin₂, hdim₂, hcT₂, hsz₂, hnd₂, hg1₂, hsm₂, hev₂⟩ :=
          ih (F_next.andSize + F_next.unmarkedCount) hFn_lt W₁ F_next (c_U + c₁) le_rfl
            (by omega) F_zero.simplifyConst_allNonDeg hFn_g1 hc₁_T hsave_next hc₀_next
        -- Compose subspaces `a₁ + a₂ + (W₂.map W₁.subtype)`
        let W : Submodule F2 U := W₂.map W₁.subtype
        let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
        have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ :=
          Submodule.finrank_map_subtype_eq W₁ W₂
        -- Transport `F_fin₂` along `e.symm`
        let mapF : ∀ {V₁ V₂ : Type u} [AddCommGroup V₁] [Module F2 V₁] [AddCommGroup V₂] [Module F2 V₂],
            (V₂ →ₗ[F2] V₁) → MarkedFormula V₁ → MarkedFormula V₂ :=
          fun φ G => MarkedFormula.rec
            (fun L c => .aff (L.comp φ) c)
            (fun _ _ ih₁ ih₂ => .xor ih₁ ih₂)
            (fun mk _ _ ih₁ ih₂ => .mul mk ih₁ ih₂) G
        have hmap_eval : ∀ (G : MarkedFormula W₂) (w : W),
            (mapF e.symm.toLinearMap G).eval w = G.eval (e.symm w) := by
          intro G w
          induction G with
          | aff L c => rfl
          | xor _ _ ih₁ ih₂ => simp [mapF, ih₁, ih₂]
          | mul _ _ _ ih₁ ih₂ => simp [mapF, ih₁, ih₂]
        have hmap_sz : ∀ (G : MarkedFormula W₂), (mapF e.symm.toLinearMap G).andSize = G.andSize := by
          intro G; induction G with
          | aff _ _ => rfl
          | xor _ _ ih₁ ih₂ => simp [mapF, ih₁, ih₂]
          | mul _ _ _ ih₁ ih₂ => simp [mapF, ih₁, ih₂]
        have hmap_nd : ∀ (G : MarkedFormula W₂), G.AllNonDeg → (mapF e.symm.toLinearMap G).AllNonDeg := by
          intro G hG; induction G with
          | aff _ _ => trivial
          | xor _ _ ih₁ ih₂ => exact ⟨ih₁ hG.1, ih₂ hG.2⟩
          | mul _ X Y ihX ihY =>
            refine ⟨?_, ?_, ihX hG.2.2.1, ihY hG.2.2.2⟩
            · exact ⟨let ⟨x, hx⟩ := hG.1.1; ⟨e x, by rw [hmap_eval, e.symm_apply_apply]; exact hx⟩,
                let ⟨x, hx⟩ := hG.1.2; ⟨e x, by rw [hmap_eval, e.symm_apply_apply]; exact hx⟩⟩
            · exact ⟨let ⟨x, hx⟩ := hG.2.1.1; ⟨e x, by rw [hmap_eval, e.symm_apply_apply]; exact hx⟩,
                let ⟨x, hx⟩ := hG.2.1.2; ⟨e x, by rw [hmap_eval, e.symm_apply_apply]; exact hx⟩⟩
        have hmap_g1 : ∀ (G : MarkedFormula W₂) (rE : W₂ → F2),
            G.MarkedAllOneOnZero rE →
            (mapF e.symm.toLinearMap G).MarkedAllOneOnZero (fun w => rE (e.symm w)) := by
          intro G rE hG; induction G with
          | aff _ _ => trivial
          | xor _ _ ih₁ ih₂ => exact ⟨ih₁ hG.1, ih₂ hG.2⟩
          | mul mk X Y ihX ihY =>
            cases mk
            · exact ⟨ihX hG.1, ihY hG.2⟩
            · refine ⟨fun w hw => ?_, ihX hG.2.1, ihY hG.2.2⟩
              rw [hmap_eval, hmap_eval]; exact hG.1 (e.symm w) hw
        have hmap_sm : ∀ (G : MarkedFormula W₂), G.AllUnmarkedLt M₀ →
            (mapF e.symm.toLinearMap G).AllUnmarkedLt M₀ := by
          intro G hG; induction G with
          | aff _ _ => trivial
          | xor _ _ ih₁ ih₂ => exact ⟨ih₁ hG.1, ih₂ hG.2⟩
          | mul mk X Y ihX ihY =>
            cases mk
            · have hXsz : (mapF e.symm.toLinearMap X).andSize = X.andSize := hmap_sz X
              have hYsz : (mapF e.symm.toLinearMap Y).andSize = Y.andSize := hmap_sz Y
              exact ⟨by change (mapF e.symm.toLinearMap X).andSize +
                (mapF e.symm.toLinearMap Y).andSize + 1 < M₀; have := hG.1; omega,
                ihX hG.2.1, ihY hG.2.2⟩
            · exact ⟨ihX hG.1, ihY hG.2⟩
        let F_fin : MarkedFormula W := mapF e.symm.toLinearMap F_fin₂
        refine ⟨a₁ + a₂.val, W, c₁ + c_add₂, F_fin, by omega,
          by have hadd : c_U + (c₁ + c_add₂) = c_U + c₁ + c_add₂ := by omega
             rw [hadd]; exact hcT₂,
          by rw [hmap_sz]; exact hsz₂, hmap_nd F_fin₂ hnd₂, ?_, hmap_sm F_fin₂ hsm₂, fun w => ?_⟩
        · have hg := hmap_g1 F_fin₂ F_fin₂.eval hg1₂
          have hev : (fun w : W => F_fin₂.eval (e.symm w)) = F_fin.eval :=
            funext fun w => (hmap_eval F_fin₂ w).symm
          rwa [hev] at hg
        · have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
          have hpt : a₁ + a₂.val + w.val = a₁ + (a₂ + (e.symm w).val).val := by
            rw [← hew, hval, add_assoc]; rfl
          rw [hmap_eval, hev₂ (e.symm w), hFn_eval, hpt]
      -- Saving inequality in `S_save` form: `(1 / γ₀) * c_U ≤ (K_sz - F.andSize) - c_U`
      have hSsave_ge : (1 / γ₀) * (c_U : ℝ) ≤ ((K_sz - F.andSize : ℕ) : ℝ) - (c_U : ℝ) := by
        have h1 : (1 / μ) * (c_U : ℝ) ≤ ((K_sz - F.andSize : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsave (le_of_lt (one_div_pos.mpr hμ_pos))
          have hcancel : (1 / μ) * (μ * ((K_sz - F.andSize : ℕ) : ℝ)) =
              ((K_sz - F.andSize : ℕ) : ℝ) := by field_simp
          linarith
        rw [hμ_inv] at h1
        linarith
      -- Branch on Rule 1 (`s_min + 1 ≤ θ * s(P)`) vs Rule 2 (`θ * s(P) < s_min + 1`)!
      by_cases hRule1 : ((s_min + 1 : ℕ) : ℝ) ≤ θ * (P.andSize : ℝ)
      · -- Rule 1
        by_cases h1a : ((c_U + (s_min + 1) : ℕ) : ℝ) ≤ T
        · -- Rule 1a: kill the smaller factor of `P` at codimension `s_min + 1`!
          have hKillP : HasConstRestriction P.eval 0 (s_min + 1) := by
            by_cases hAB : A.andSize ≤ B.andSize
            · have hsmin : s_min = A.andSize := min_eq_left hAB
              obtain ⟨a₁, W₁, hdim₁, hA0⟩ := shared_formula_hasConstRestriction A.toFormula hA_nc.1
              refine ⟨a₁, W₁, by rw [hsmin]; exact hdim₁, fun w => ?_⟩
              change A.toFormula.eval (a₁ + w.val) * B.toFormula.eval (a₁ + w.val) = 0
              rw [hA0 w, zero_mul]
            · have hsmin : s_min = B.andSize := min_eq_right (le_of_not_ge hAB)
              obtain ⟨a₁, W₁, hdim₁, hB0⟩ := shared_formula_hasConstRestriction B.toFormula hB_nc.1
              refine ⟨a₁, W₁, by rw [hsmin]; exact hdim₁, fun w => ?_⟩
              change A.toFormula.eval (a₁ + w.val) * B.toFormula.eval (a₁ + w.val) = 0
              rw [hB0 w, mul_zero]
          have hc₁_μ : ((s_min + 1 : ℕ) : ℝ) ≤ μ * (P.andSize : ℝ) := by
            have hP_nn : (0 : ℝ) ≤ (P.andSize : ℝ) := Nat.cast_nonneg _
            nlinarith only [hRule1, hθ_lt_μ, hP_nn]
          exact kill_of_const (s_min + 1) hKillP h1a hc₁_μ
        · -- Rule 1b: `T < c_U + s_min + 1` ⇒ `Δ < S_save + s_min` ⇒ promote `P`!
          push Not at h1a
          push_cast at h1a
          have hinv_pos : 0 < 1 / γ₀ := one_div_pos.mpr hγ₀_pos
          have hinv_lt1 : 1 / γ₀ < 1 := (div_lt_one hγ₀_pos).mpr hγ₀_gt1
          have hsmin_nn : (0 : ℝ) ≤ (s_min : ℝ) := Nat.cast_nonneg _
          have h1a' : T < (c_U : ℝ) + (s_min : ℝ) + 1 := by linarith only [h1a]
          have hmul : (1 / γ₀) * T < (1 / γ₀) * ((c_U : ℝ) + (s_min : ℝ) + 1) :=
            mul_lt_mul_of_pos_left h1a' hinv_pos
          have h1 : (1 / γ₀) * T = (Δ : ℝ) + 1 := by
            rw [one_div_mul_eq_div, hT_div_γ₀]
          have h2 : (1 - 1 / γ₀) * (s_min : ℝ) ≥ 0 := mul_nonneg (by linarith) hsmin_nn
          have hgt : (Δ : ℝ) < ((K_sz - F.andSize : ℕ) : ℝ) - (c_U : ℝ) + (s_min : ℝ) := by
            nlinarith only [hmul, h1, hSsave_ge, hinv_lt1, h2]
          exact promote_of_gt hgt
      · -- Rule 2: `θ * s(P) < s_min + 1`
        push Not at hRule1
        set c₂ : ℕ := (P.andSize + 1) / 2
        have hc₂_μ : (c₂ : ℝ) ≤ μ * (P.andSize : ℝ) :=
          nat_half_succ_le_mu_mul_real hM₀ hP_big
        by_cases h2a : ((c_U + c₂ : ℕ) : ℝ) ≤ T
        · -- Rule 2a: kill `P` via Lemma 1.1 (`andRooted_zero_forcing`) at codimension `(s(P) + 1) / 2`!
          have hKillP : HasConstRestriction P.eval 0 c₂ :=
            andRooted_zero_forcing A.toFormula B.toFormula hA_nc.1 hB_nc.1
          exact kill_of_const c₂ hKillP h2a hc₂_μ
        · -- Rule 2b: `T < c_U + c₂ ≤ c_U + μ * s(P)` ⇒ `Δ < S_save + s_min` ⇒ promote `P`!
          push Not at h2a
          push_cast at h2a hRule1
          have hinv_pos : 0 < 1 / γ₀ := one_div_pos.mpr hγ₀_pos
          have hT_lt : T < (c_U : ℝ) + μ * (P.andSize : ℝ) := by linarith only [h2a, hc₂_μ]
          have hmul : (1 / γ₀) * T < (1 / γ₀) * ((c_U : ℝ) + μ * (P.andSize : ℝ)) :=
            mul_lt_mul_of_pos_left hT_lt hinv_pos
          have h1 : (1 / γ₀) * T = (Δ : ℝ) + 1 := by rw [one_div_mul_eq_div, hT_div_γ₀]
          have h2 : (1 / γ₀) * (μ * (P.andSize : ℝ)) = θ * (P.andSize : ℝ) := by
            rw [hγ₀_inv]; field_simp
          have hgt : (Δ : ℝ) < ((K_sz - F.andSize : ℕ) : ℝ) - (c_U : ℝ) + (s_min : ℝ) := by
            linarith only [hmul, h1, h2, hSsave_ge, hRule1]
          exact promote_of_gt hgt

/-- **Theorem 1 (`theorem_p_sharp` — Exact Near-Maximal `c₀` Rigidity, 100% Shared-Variable Safe):**
For EVERY shared-variable multiplicative formula `F : SharedMultFormula K`, EVERY point `p : K`
with `F.eval p = 0` (`F ≢ 1`), EVERY `M₀ ≥ 2`, and EVERY `r > M₀`, setting
`Δ := F.andSize + 1 - affConstCodim F.eval 0` and `γ₀ := (M₀ + 1) / (M₀ - 1)`:

  `(affDegCodim F.eval r : ℝ) ≤ γ₀ * (Δ + 1) + (M₀ / r) * F.andSize + 1`. -/
theorem theorem_p_sharp {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (F : SharedMultFormula K) {p : K} (hp : F.eval p = 0)
    {M₀ r : ℕ} (hM₀ : 2 ≤ M₀) (hr : M₀ < r) :
    (affDegCodim F.eval r : ℝ) ≤
      (((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1)) *
        (((F.andSize + 1 - affConstCodim F.eval 0 : ℕ) : ℝ) + 1) +
      ((M₀ : ℝ) / (r : ℝ)) * (F.andSize : ℝ) + 1 := by
  set K_sz := F.andSize
  set c₀ := affConstCodim F.eval 0
  set Δ := K_sz + 1 - c₀
  set γ₀ : ℝ := ((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1)
  set μ : ℝ := 1 / 2 + 1 / (2 * (M₀ : ℝ))
  set T : ℝ := γ₀ * ((Δ : ℝ) + 1)
  have hc₀_le : c₀ ≤ K_sz + 1 :=
    affConstCodim_le_of_has (shared_formula_hasConstRestriction F ⟨p, hp⟩)
  have hM₀_r : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hγ₀_pos : 0 < γ₀ := by
    dsimp only [γ₀]; exact div_pos (by linarith) (by linarith)
  have hT_nn : 0 ≤ T := mul_nonneg (le_of_lt hγ₀_pos) (by positivity)
  let F₀ : MarkedFormula K := (MarkedFormula.ofShared F).simplifyConst
  have hF₀_eval : F₀.eval = F.eval := funext fun x => by
    rw [MarkedFormula.simplifyConst_eval]; simp [MarkedFormula.eval]
  have hF₀_sz : F₀.andSize ≤ K_sz := by
    calc F₀.andSize ≤ (MarkedFormula.ofShared F).andSize := MarkedFormula.simplifyConst_andSize_le _
      _ = K_sz := by simp [MarkedFormula.andSize]; rfl
  have hF₀_g1 : F₀.MarkedAllOneOnZero F₀.eval :=
    MarkedFormula.simplifyConst_markedAllOneOnZero (MarkedFormula.ofShared_markedAllOneOnZero _ F)
  obtain ⟨a, U, c_U, F_fin, hdimU, hcU_T, hFfin_sz, hFfin_nd, hFfin_g1, hFfin_sm, hFfin_eval⟩ :=
    theorem_p_sharp_loop hM₀ hc₀_le (F₀.andSize + F₀.unmarkedCount) K F₀ 0 le_rfl hF₀_sz
      (MarkedFormula.simplifyConst_allNonDeg _) hF₀_g1 (by simpa using hT_nn)
      (by simp only [Nat.cast_zero]; exact mul_nonneg (le_of_lt hμ_pos) (Nat.cast_nonneg _))
      (fun cz hcz => by rw [Nat.zero_add]; exact affConstCodim_le_of_has (hF₀_eval ▸ hcz))
  simp only [Nat.zero_add] at hcU_T
  have hFfin_eval' : ∀ u : U, F_fin.eval u = F.eval (a + u.val) := fun u =>
    (hFfin_eval u).trans (congrFun hF₀_eval _)
  by_cases hCaseA : (F_fin.markCount + 1) * M₀ < r
  · -- Case A: `deg(F_fin) ≤ (M + 1) * M₀ ≤ r - 1` directly on `a + U`!
    have hdeg : IsSumOfAffineProducts (r - 1) (fun u : U => F.eval (a + u.val)) := by
      have hfn : (fun u : U => F.eval (a + u.val)) = F_fin.eval := funext fun u => (hFfin_eval' u).symm
      rw [hfn]
      exact (F_fin.allUnmarkedLt_deg (by omega) hFfin_sm).mono (by omega)
    have hcod : affDegCodim F.eval r ≤ c_U := affDegCodim_le_of_has ⟨a, U, hdimU, hdeg⟩
    have hcod_r : (affDegCodim F.eval r : ℝ) ≤ (c_U : ℝ) := by exact_mod_cast hcod
    have hterm_nn : 0 ≤ ((M₀ : ℝ) / (r : ℝ)) * (K_sz : ℝ) + 1 := by positivity
    linarith only [hcod_r, hcU_T, hterm_nn]
  · -- Case B: `(M + 1) * M₀ ≥ r`, hence `1 ≤ F_fin.markCount`; kill smallest free child-port!
    push Not at hCaseA
    have hm_pos : 1 ≤ F_fin.markCount := by
      by_contra hm0
      have h0 : F_fin.markCount = 0 := by omega
      rw [h0] at hCaseA; omega
    obtain ⟨C_star, hC_bd, hC_nc, hC_one⟩ := F_fin.exists_small_freePort hm_pos hFfin_nd hFfin_g1
    obtain ⟨a₂, W₂, hdim₂, hC0⟩ := shared_formula_hasConstRestriction C_star.toFormula hC_nc.1
    have hFfin_one : ∀ w : W₂, F_fin.eval (a₂ + w.val) = 1 := by
      intro w
      by_contra hne1
      have h0 : F_fin.eval (a₂ + w.val) = 0 := (f2_eq_zero_or_one _).resolve_right hne1
      have h1 : C_star.eval (a₂ + w.val) = 1 := hC_one (a₂ + w.val) h0
      have h0' : C_star.eval (a₂ + w.val) = 0 := hC0 w
      rw [h0'] at h1; exact absurd h1 (by decide)
    have hdeg₂ : HasDegLtRestriction (fun u : U => F.eval (a + u.val)) r (C_star.andSize + 1) := by
      refine ⟨a₂, W₂, hdim₂, ?_⟩
      have hfn : (fun w : W₂ => F.eval (a + (a₂ + w.val).val)) = fun _ => 1 := funext fun w => by
        rw [← hFfin_eval' (a₂ + w.val)]; exact hFfin_one w
      rw [hfn]
      exact IsSumOfAffineProducts.of_const (r - 1) 1
    have hcod : affDegCodim F.eval r ≤ c_U + (C_star.andSize + 1) :=
      affDegCodim_le_of_has (hasDegLtRestriction_trans_subspace a U hdimU hdeg₂)
    have hC_sz_r : (C_star.andSize : ℝ) ≤ ((M₀ : ℝ) / (r : ℝ)) * (K_sz : ℝ) := by
      have hmul_nat : r * C_star.andSize ≤ M₀ * K_sz := by
        calc r * C_star.andSize
            ≤ ((F_fin.markCount + 1) * M₀) * C_star.andSize := Nat.mul_le_mul_right _ hCaseA
          _ = M₀ * ((F_fin.markCount + 1) * C_star.andSize) := by ring
          _ ≤ M₀ * K_sz := Nat.mul_le_mul_left M₀ (by omega)
      have hmul_r : (r : ℝ) * (C_star.andSize : ℝ) ≤ (M₀ : ℝ) * (K_sz : ℝ) := by exact_mod_cast hmul_nat
      rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
      linarith only [hmul_r]
    have hcod_r : (affDegCodim F.eval r : ℝ) ≤ (c_U : ℝ) + (C_star.andSize : ℝ) + 1 := by
      have : (affDegCodim F.eval r : ℝ) ≤ ((c_U + (C_star.andSize + 1) : ℕ) : ℝ) := by
        exact_mod_cast hcod
      push_cast at this; linarith
    linarith only [hcod_r, hcU_T, hC_sz_r]

end Theorem1_PSharp

/-! ## Section 4: Reusable 4-Line Kill-or-Freeze Loop & Theorem 2 (Exact Dyadic Chain `→ 1/3`) -/

section Theorem2_DyadicChain

universe u

/-- **4-Line Kill-or-Freeze Loop (Inner Pair-List Driver):**
Given a product dichotomy at `(r_out, M, α)` — every non-degenerate product `H = X · Y` of size
`≥ M` satisfies `c_0(H) ≤ α s(H)` or `c_{r_out}(H) ≤ α s(H)` — drains any list `R_cur` of minimal
pairs of size `≥ M` at total codimension `≤ α * sumPairSize R_cur`. -/
private lemma kill_or_freeze_list {r_out M : ℕ} {α : ℝ}
    (hM : 1 ≤ M) (hMr : M + 1 ≤ r_out) (hα_nn : 0 ≤ α)
    (hProd : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (X Y : SharedMultFormula U),
      NonConst X.eval → NonConst Y.eval →
      M ≤ (SharedMultFormula.mul X Y).andSize →
      (affConstCodim (SharedMultFormula.mul X Y).eval 0 : ℝ) ≤
        α * ((SharedMultFormula.mul X Y).andSize : ℝ) ∨
      (affDegCodim (SharedMultFormula.mul X Y).eval r_out : ℝ) ≤
        α * ((SharedMultFormula.mul X Y).andSize : ℝ)) :
    ∀ (b_bound : ℕ) (K : Type u) [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      (L_cur : SharedMultFormula K)
      (R_cur : List (SharedMultFormula K × SharedMultFormula K)),
      SharedMultFormula.sumPairSize R_cur ≤ b_bound →
      IsSumOfAffineProducts (r_out - 1) L_cur.eval →
      (∀ p ∈ R_cur, M ≤ SharedMultFormula.pairSize p ∧
        (SharedMultFormula.mul p.1 p.2).IsMinFormula) →
      ∃ c : ℕ,
        HasDegLtRestriction (fun x : K => L_cur.eval x + SharedMultFormula.evalPairList R_cur x) r_out c ∧
        (c : ℝ) ≤ α * (SharedMultFormula.sumPairSize R_cur : ℝ) := by
  intro b_bound
  induction b_bound using Nat.strong_induction_on with
  | h b_bound ih =>
    intro K _ _ _ L_cur R_cur hR_le hL_deg hR_big
    match R_cur with
    | [] =>
      refine ⟨0, ⟨0, ⊤, by simp, ?_⟩, by simp [SharedMultFormula.sumPairSize]⟩
      have hfn : (fun w : (⊤ : Submodule F2 K) =>
            L_cur.eval (0 + w.val) + SharedMultFormula.evalPairList [] (0 + w.val)) =
          fun w => L_cur.eval ((⊤ : Submodule F2 K).subtype w) := by
        funext w; simp [SharedMultFormula.evalPairList]
      rw [hfn]
      exact isSumOfAffineProducts_comp_linear hL_deg (⊤ : Submodule F2 K).subtype
    | p :: rest =>
      have hp_big := hR_big p (List.mem_cons_self ..)
      have hp_min := hp_big.2
      let P : SharedMultFormula K := .mul p.1 p.2
      let t_p : ℕ := SharedMultFormula.pairSize p
      have ht_eq : P.andSize = t_p := rfl
      have hR_cons : SharedMultFormula.sumPairSize (p :: rest) = t_p + SharedMultFormula.sumPairSize rest := rfl
      have hM_le_P : M ≤ P.andSize := hp_big.1
      rcases hProd K p.1 p.2 hp_min.nonConst_mul_left hp_min.nonConst_mul_right hM_le_P with
        hKill | hFreeze
      · -- Kill `P ≡ 0` at codimension `c₁ ≤ α * t_p`
        have hP_has0 : ∃ x : K, P.eval x = 0 := by
          rcases hp_min.nonConst_mul_left.1 with ⟨x, hx⟩
          exact ⟨x, by simp [P, SharedMultFormula.eval, hx]⟩
        obtain ⟨a₁, W₁, hdim₁, hP0⟩ := affConstCodim_spec hP_has0
        let c₁ : ℕ := affConstCodim P.eval 0
        let rest_sub := rest.map (fun q => (q.1.restrictSub a₁ W₁, q.2.restrictSub a₁ W₁))
        obtain ⟨Q_add, R_next, hres_eval, hres_sz, hQ_deg, hR_next_big⟩ :=
          SharedMultFormula.resimplifyBigList rest_sub hM
        have hrest_sz : SharedMultFormula.sumPairSize rest_sub = SharedMultFormula.sumPairSize rest :=
          restrictSub_pairList_size a₁ W₁ rest
        let L_next : SharedMultFormula W₁ := .xor (L_cur.restrictSub a₁ W₁) Q_add
        have hL_cur_sub : IsSumOfAffineProducts (r_out - 1) (L_cur.restrictSub a₁ W₁).eval := by
          have hfn : (L_cur.restrictSub a₁ W₁).eval = fun w : W₁ => L_cur.eval (a₁ + W₁.subtype w) :=
            funext (L_cur.restrictSub_eval a₁ W₁)
          rw [hfn]; exact isSumOfAffineProducts_comp_affine hL_deg a₁ W₁.subtype
        have hL_next_deg : IsSumOfAffineProducts (r_out - 1) L_next.eval :=
          hL_cur_sub.add (hQ_deg.mono (by omega))
        have hR_next_lt : SharedMultFormula.sumPairSize R_next < b_bound := by omega
        obtain ⟨c₂, hdeg₂, hc₂⟩ :=
          ih (SharedMultFormula.sumPairSize R_next) hR_next_lt W₁ L_next R_next le_rfl
            hL_next_deg hR_next_big
        have hfn_eq : (fun w : W₁ => L_next.eval w + SharedMultFormula.evalPairList R_next w) =
            fun w : W₁ => L_cur.eval (a₁ + w.val) + SharedMultFormula.evalPairList (p :: rest) (a₁ + w.val) := by
          funext w
          have h1 : L_next.eval w = L_cur.eval (a₁ + w.val) + Q_add.eval w := by
            simp [L_next, SharedMultFormula.eval, SharedMultFormula.restrictSub_eval]
          rw [h1, add_assoc, ← hres_eval w, restrictSub_pairList_eval]
          have hz : p.1.eval (a₁ + w.val) * p.2.eval (a₁ + w.val) = 0 := hP0 w
          change _ = L_cur.eval _ + (p.1.eval _ * p.2.eval _ + SharedMultFormula.evalPairList rest _)
          rw [hz, zero_add]
        rw [hfn_eq] at hdeg₂
        refine ⟨c₁ + c₂, hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hdeg₂, ?_⟩
        have hR_sub_r : (SharedMultFormula.sumPairSize R_next : ℝ) ≤ (SharedMultFormula.sumPairSize rest : ℝ) := by
          exact_mod_cast (by omega : SharedMultFormula.sumPairSize R_next ≤ SharedMultFormula.sumPairSize rest)
        have hc₁ : (c₁ : ℝ) ≤ α * (t_p : ℝ) := hKill
        rw [hR_cons]; push_cast
        nlinarith only [hc₁, hc₂, hR_sub_r, hα_nn]
      · -- Freeze `P` (`deg < r_out`) at codimension `c₁ ≤ α * t_p`
        obtain ⟨a₁, W₁, hdim₁, hP_deg⟩ := affDegCodim_spec P.eval r_out
        let c₁ : ℕ := affDegCodim P.eval r_out
        let rest_sub := rest.map (fun q => (q.1.restrictSub a₁ W₁, q.2.restrictSub a₁ W₁))
        obtain ⟨Q_add, R_next, hres_eval, hres_sz, hQ_deg, hR_next_big⟩ :=
          SharedMultFormula.resimplifyBigList rest_sub hM
        have hrest_sz : SharedMultFormula.sumPairSize rest_sub = SharedMultFormula.sumPairSize rest :=
          restrictSub_pairList_size a₁ W₁ rest
        let P_sub : SharedMultFormula W₁ := P.restrictSub a₁ W₁
        have hP_sub_deg : IsSumOfAffineProducts (r_out - 1) P_sub.eval := by
          have hfn : P_sub.eval = fun w : W₁ => P.eval (a₁ + w.val) := funext (P.restrictSub_eval a₁ W₁)
          rw [hfn]; exact hP_deg
        let L_next : SharedMultFormula W₁ := .xor (L_cur.restrictSub a₁ W₁) (.xor P_sub Q_add)
        have hL_cur_sub : IsSumOfAffineProducts (r_out - 1) (L_cur.restrictSub a₁ W₁).eval := by
          have hfn : (L_cur.restrictSub a₁ W₁).eval = fun w : W₁ => L_cur.eval (a₁ + W₁.subtype w) :=
            funext (L_cur.restrictSub_eval a₁ W₁)
          rw [hfn]; exact isSumOfAffineProducts_comp_affine hL_deg a₁ W₁.subtype
        have hL_next_deg : IsSumOfAffineProducts (r_out - 1) L_next.eval :=
          hL_cur_sub.add (hP_sub_deg.add (hQ_deg.mono (by omega)))
        have hR_next_lt : SharedMultFormula.sumPairSize R_next < b_bound := by omega
        obtain ⟨c₂, hdeg₂, hc₂⟩ :=
          ih (SharedMultFormula.sumPairSize R_next) hR_next_lt W₁ L_next R_next le_rfl
            hL_next_deg hR_next_big
        have hfn_eq : (fun w : W₁ => L_next.eval w + SharedMultFormula.evalPairList R_next w) =
            fun w : W₁ => L_cur.eval (a₁ + w.val) + SharedMultFormula.evalPairList (p :: rest) (a₁ + w.val) := by
          funext w
          have h1 : L_next.eval w = L_cur.eval (a₁ + w.val) +
              (p.1.eval (a₁ + w.val) * p.2.eval (a₁ + w.val) + Q_add.eval w) := by
            simp [L_next, P_sub, P, SharedMultFormula.eval, SharedMultFormula.restrictSub_eval]
          have h2 := hres_eval w
          rw [restrictSub_pairList_eval] at h2
          rw [h1]
          change L_cur.eval _ + (p.1.eval _ * p.2.eval _ + Q_add.eval w) + SharedMultFormula.evalPairList R_next w =
            L_cur.eval _ + (p.1.eval _ * p.2.eval _ + SharedMultFormula.evalPairList rest _)
          rw [h2]; ring
        rw [hfn_eq] at hdeg₂
        refine ⟨c₁ + c₂, hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hdeg₂, ?_⟩
        have hR_sub_r : (SharedMultFormula.sumPairSize R_next : ℝ) ≤ (SharedMultFormula.sumPairSize rest : ℝ) := by
          exact_mod_cast (by omega : SharedMultFormula.sumPairSize R_next ≤ SharedMultFormula.sumPairSize rest)
        have hc₁ : (c₁ : ℝ) ≤ α * (t_p : ℝ) := hFreeze
        rw [hR_cons]; push_cast
        nlinarith only [hc₁, hc₂, hR_sub_r, hα_nn]

/-- **4-Line Kill-or-Freeze Wrapper (`kill_or_freeze_of_product_dichotomy`):**
Converts ANY product dichotomy at `(r_out, M, α)` (`1 ≤ M`, `M + 1 ≤ r_out`, `0 ≤ α`) into the
global zero-additive-constant bound `(affDegCodim F.eval r_out : ℝ) ≤ α * F.andSize` for ALL
shared-variable formulas `F` of ALL finite sizes `s ≥ 0`. -/
theorem kill_or_freeze_of_product_dichotomy {r_out M : ℕ} {α : ℝ}
    (hM : 1 ≤ M) (hMr : M + 1 ≤ r_out) (hα_nn : 0 ≤ α)
    (hProd : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (X Y : SharedMultFormula U),
      NonConst X.eval → NonConst Y.eval →
      M ≤ (SharedMultFormula.mul X Y).andSize →
      (affConstCodim (SharedMultFormula.mul X Y).eval 0 : ℝ) ≤
        α * ((SharedMultFormula.mul X Y).andSize : ℝ) ∨
      (affDegCodim (SharedMultFormula.mul X Y).eval r_out : ℝ) ≤
        α * ((SharedMultFormula.mul X Y).andSize : ℝ))
    {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (F : SharedMultFormula K) :
    (affDegCodim F.eval r_out : ℝ) ≤ α * (F.andSize : ℝ) := by
  let L := (F.flattenXor).1
  let cF := (F.flattenXor).2.1
  let terms := (F.flattenXor).2.2
  obtain ⟨Q_add, R₀, hres_eval, hres_sz, hQ_deg, hR₀_big⟩ :=
    SharedMultFormula.resimplifyBigList terms hM
  let L₀ : SharedMultFormula K := .xor (.aff L cF) Q_add
  have hL₀_deg : IsSumOfAffineProducts (r_out - 1) L₀.eval :=
    (IsSumOfAffineProducts.of_affine (by omega) L cF).add (hQ_deg.mono (by omega))
  obtain ⟨c, hdeg, hc⟩ :=
    kill_or_freeze_list hM hMr hα_nn hProd (SharedMultFormula.sumPairSize R₀) K L₀ R₀
      le_rfl hL₀_deg hR₀_big
  have hFeq : (fun x : K => L₀.eval x + SharedMultFormula.evalPairList R₀ x) = F.eval := by
    funext x
    change (L x + cF) + Q_add.eval x + SharedMultFormula.evalPairList R₀ x = F.eval x
    rw [add_assoc, ← hres_eval x]
    exact F.flattenXor_eval x
  rw [hFeq] at hdeg
  have hcod : affDegCodim F.eval r_out ≤ c := affDegCodim_le_of_has hdeg
  have hcod_r : (affDegCodim F.eval r_out : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcod
  have hR₀_sz_le : SharedMultFormula.sumPairSize R₀ ≤ F.andSize := by
    have hts : SharedMultFormula.sumPairSize terms = F.andSize := F.flattenXor_andSize
    omega
  have hR₀_r : (SharedMultFormula.sumPairSize R₀ : ℝ) ≤ (F.andSize : ℝ) := by exact_mod_cast hR₀_sz_le
  nlinarith only [hcod_r, hc, hR₀_r, hα_nn]

/-- **Theorem 2 (`dyadic_chain_step` — Exact Closed-Form Kill-or-Freeze Dyadic Bootstrap):**
Given `∀ G, (affDegCodim G.eval r_k : ℝ) ≤ α_k * G.andSize` (`1 ≤ r_k`, `0 ≤ α_k ≤ 1`), for EVERY
`M₀ ≥ 2`, `r > M₀`, `M ≥ 1`, setting `γ₀ := (M₀ + 1) / (M₀ - 1)`:
EVERY shared-variable formula `F : SharedMultFormula K` of EVERY finite size `s ≥ 0` (ZERO additive
constant!) satisfies:

  `(affDegCodim F.eval (max (M + 1) (r + r_k - 1)) : ℝ) ≤`
    `((γ₀ + M₀ / r + α_k + (3 * γ₀ + 2) / M) / (2 * (1 + γ₀))) * F.andSize`. -/
theorem dyadic_chain_step {r_k M₀ r M : ℕ} {α_k : ℝ}
    (hr_k : 1 ≤ r_k) (hM₀ : 2 ≤ M₀) (hr : M₀ < r) (hM : 1 ≤ M)
    (hα_nn : 0 ≤ α_k) (hα_le : α_k ≤ 1)
    (hIH : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U), (affDegCodim G.eval r_k : ℝ) ≤ α_k * (G.andSize : ℝ))
    {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (F : SharedMultFormula K) :
    let γ₀ : ℝ := ((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1)
    (affDegCodim F.eval (max (M + 1) (r + r_k - 1)) : ℝ) ≤
      ((γ₀ + (M₀ : ℝ) / (r : ℝ) + α_k + (3 * γ₀ + 2) / (M : ℝ)) / (2 * (1 + γ₀))) *
        (F.andSize : ℝ) := by
  intro γ₀
  set η₀ : ℝ := (M₀ : ℝ) / (r : ℝ)
  set α_next : ℝ := (γ₀ + η₀ + α_k + (3 * γ₀ + 2) / (M : ℝ)) / (2 * (1 + γ₀))
  set r_next : ℕ := max (M + 1) (r + r_k - 1)
  have hM₀_r : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hγ₀_gt1 : 1 < γ₀ := by
    dsimp only [γ₀]; rw [one_lt_div (by linarith : (0 : ℝ) < (M₀ : ℝ) - 1)]; linarith
  have hγ₀_pos : 0 < γ₀ := by linarith
  have hη₀_pos : 0 < η₀ := div_pos (by linarith) hr_pos
  have hα_next_nn : 0 ≤ α_next := by
    dsimp only [α_next]; positivity
  refine kill_or_freeze_of_product_dichotomy hM (le_max_left _ _) hα_next_nn (fun U _ _ _ X₀ Y₀ hX₀_nc hY₀_nc ht_ge => ?_) F
  set H : SharedMultFormula U := .mul X₀ Y₀
  set t : ℕ := H.andSize
  by_cases hKill : (affConstCodim H.eval 0 : ℝ) ≤ α_next * (t : ℝ)
  · exact Or.inl hKill
  · right
    push Not at hKill
    -- WLOG `X.andSize ≤ Y.andSize`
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
      rw [hHeq]; exact affConstCodim_mul_le_left X Y ⟨p₀, hp₀⟩
    have hc₀_X_le : affConstCodim X.eval 0 ≤ X.andSize + 1 :=
      affConstCodim_le_of_has (shared_formula_hasConstRestriction X ⟨p₀, hp₀⟩)
    -- Apply Theorem 1 (`theorem_p_sharp`) to `X`!
    have hPsharp := theorem_p_sharp X hp₀ hM₀ hr
    obtain ⟨a₁, W₁, hdim₁, hX_deg⟩ := affDegCodim_spec X.eval r
    -- Apply inductive bound `(r_k, α_k)` to `Y|_{a₁ + W₁}`!
    let Y₁ : SharedMultFormula W₁ := Y.restrictSub a₁ W₁
    have hY₁_sz : Y₁.andSize = Y.andSize := Y.restrictSub_andSize a₁ W₁
    have hY_ih := hIH W₁ Y₁
    rw [hY₁_sz] at hY_ih
    obtain ⟨a₂, W₂, hdim₂, hY_deg⟩ := affDegCodim_spec Y₁.eval r_k
    have hH_degW₁ : HasDegLtRestriction (fun u : W₁ => H.eval (a₁ + u.val)) r_next (affDegCodim Y₁.eval r_k) := by
      refine ⟨a₂, W₂, hdim₂, ?_⟩
      have hX_on_W₂ : IsSumOfAffineProducts (r - 1) (fun w : W₂ => X.eval (a₁ + (a₂ + w.val).val)) :=
        isSumOfAffineProducts_comp_affine hX_deg a₂ W₂.subtype
      have hY_on_W₂ : IsSumOfAffineProducts (r_k - 1) (fun w : W₂ => Y.eval (a₁ + (a₂ + w.val).val)) := by
        have hfn : (fun w : W₂ => Y.eval (a₁ + (a₂ + w.val).val)) = fun w => Y₁.eval (a₂ + w.val) :=
          funext fun w => (Y.restrictSub_eval a₁ W₁ (a₂ + w.val)).symm
        rw [hfn]; exact hY_deg
      have hfn : (fun w : W₂ => H.eval (a₁ + (a₂ + w.val).val)) =
          fun w : W₂ => X.eval (a₁ + (a₂ + w.val).val) * Y.eval (a₁ + (a₂ + w.val).val) :=
        funext fun w => hH_eval _
      rw [hfn]
      exact (hX_on_W₂.mul hY_on_W₂).mono (by
        have h1 : r + r_k - 1 ≤ r_next := le_max_right _ _
        omega)
    have hcod_nat : affDegCodim H.eval r_next ≤ affDegCodim X.eval r + affDegCodim Y₁.eval r_k :=
      affDegCodim_le_of_has (hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hH_degW₁)
    have hcod_r : (affDegCodim H.eval r_next : ℝ) ≤
        (affDegCodim X.eval r : ℝ) + (affDegCodim Y₁.eval r_k : ℝ) := by exact_mod_cast hcod_nat
    -- Exact closed-form algebra!
    have hΔ_eq : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) =
        (X.andSize : ℝ) + 1 - (affConstCodim X.eval 0 : ℝ) := by
      have h1 : (X.andSize + 1 - affConstCodim X.eval 0) + affConstCodim X.eval 0 = X.andSize + 1 :=
        Nat.sub_add_cancel hc₀_X_le
      have h1r : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) + (affConstCodim X.eval 0 : ℝ) =
          (X.andSize : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hc₀_X_gt : α_next * (t : ℝ) < (affConstCodim X.eval 0 : ℝ) :=
      lt_of_lt_of_le hKill (by exact_mod_cast hc₀_H_le_X)
    have hΔ_lt : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) + 1 <
        (X.andSize : ℝ) + 2 - α_next * (t : ℝ) := by linarith only [hΔ_eq, hc₀_X_gt]
    have hX_ub : (affDegCodim X.eval r : ℝ) ≤
        (γ₀ + η₀) * (X.andSize : ℝ) - γ₀ * α_next * (t : ℝ) + (2 * γ₀ + 1) := by
      change (affDegCodim X.eval r : ℝ) ≤
        γ₀ * (((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) + 1) + η₀ * (X.andSize : ℝ) + 1 at hPsharp
      nlinarith only [hPsharp, hΔ_lt, hγ₀_pos]
    have hXY_sum : (X.andSize : ℝ) + (Y.andSize : ℝ) = (t : ℝ) - 1 := by
      have : (X.andSize : ℝ) + (Y.andSize : ℝ) + 1 = (t : ℝ) := by exact_mod_cast hXY_sz
      linarith
    have hXY_diff : (X.andSize : ℝ) ≤ (Y.andSize : ℝ) := by exact_mod_cast hXY_le
    have hlin_comb : (γ₀ + η₀) * (X.andSize : ℝ) + α_k * (Y.andSize : ℝ) ≤
        ((γ₀ + η₀ + α_k) / 2) * ((t : ℝ) - 1) := by
      have hid : (γ₀ + η₀) * (X.andSize : ℝ) + α_k * (Y.andSize : ℝ) =
          ((γ₀ + η₀ + α_k) / 2) * ((X.andSize : ℝ) + (Y.andSize : ℝ)) +
          ((γ₀ + η₀ - α_k) / 2) * ((X.andSize : ℝ) - (Y.andSize : ℝ)) := by ring
      rw [hid, hXY_sum]
      nlinarith only [hγ₀_gt1, hη₀_pos, hα_le, hXY_diff]
    have ht_ge_M : (M : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
    have h1_le_tM : (1 : ℝ) ≤ (t : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr ht_ge_M
    have hconst_le : (3 * γ₀ + 2) / 2 ≤ ((3 * γ₀ + 2) / (2 * (M : ℝ))) * (t : ℝ) := by
      have h3g_pos : 0 < (3 * γ₀ + 2) / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1_le_tM (le_of_lt h3g_pos)
      have hrhs : (3 * γ₀ + 2) / 2 * ((t : ℝ) / (M : ℝ)) = ((3 * γ₀ + 2) / (2 * (M : ℝ))) * (t : ℝ) := by
        field_simp
      linarith only [hmul, hrhs]
    have hident : ((γ₀ + η₀ + α_k) / 2 - γ₀ * α_next + (3 * γ₀ + 2) / (2 * (M : ℝ))) * (t : ℝ) =
        α_next * (t : ℝ) := by
      have hden : 2 * (1 + γ₀) ≠ 0 := by linarith
      dsimp only [α_next]
      field_simp
      ring
    linarith only [hcod_r, hX_ub, hY_ih, hlin_comb, hconst_le, hident, hη₀_pos, hα_nn]

/-- Explicit computable degree schedule `dyadicStageR k` achieving `α_k ≤ 1/3 + 1/(6 * 2^k)`. -/
def dyadicStageR : ℕ → ℕ
  | 0 => 4
  | k + 1 =>
    let M₀ := 12 * 2 ^ k + 2
    let r_step := 18 * 2 ^ k * M₀ + 1
    let M_step := 198 * 2 ^ k
    max (M_step + 1) (r_step + dyadicStageR k - 1)

lemma dyadicStageR_pos (k : ℕ) : 1 ≤ dyadicStageR k := by
  cases k with
  | zero => simp [dyadicStageR]
  | succ k =>
    unfold dyadicStageR
    exact le_trans (by omega : 1 ≤ 198 * 2 ^ k + 1) (le_max_left _ _)

/-- **Explicit `k`-Stage Dyadic Convergence Theorem (`shared_formula_dyadic_stage`):**
For EVERY `k : ℕ` and EVERY shared-variable formula `F : SharedMultFormula K`:

  `(affDegCodim F.eval (dyadicStageR k) : ℝ) ≤ (1 / 3 + 1 / (6 * (2 : ℝ) ^ k)) * F.andSize`. -/
theorem shared_formula_dyadic_stage :
    ∀ (k : ℕ) (K : Type u) [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      (F : SharedMultFormula K),
      (affDegCodim F.eval (dyadicStageR k) : ℝ) ≤
        (1 / 3 + 1 / (6 * (2 : ℝ) ^ k)) * (F.andSize : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro K _ _ _ F
    have h4 := shared_formula_c4_half_bound F
    have h4r : (2 : ℝ) * (affDegCodim F.eval 4 : ℝ) ≤ (F.andSize : ℝ) := by exact_mod_cast h4
    change (affDegCodim F.eval 4 : ℝ) ≤ (1 / 3 + 1 / (6 * (2 : ℝ) ^ 0)) * (F.andSize : ℝ)
    norm_num; linarith
  | succ k ih =>
    intro K _ _ _ F
    let M₀ : ℕ := 12 * 2 ^ k + 2
    let r_step : ℕ := 18 * 2 ^ k * M₀ + 1
    let M_step : ℕ := 198 * 2 ^ k
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hM₀_ge2 : 2 ≤ M₀ := by dsimp only [M₀]; omega
    have hr_gt : M₀ < r_step := by
      dsimp only [r_step]
      have : 1 * M₀ ≤ 18 * 2 ^ k * M₀ := Nat.mul_le_mul_right M₀ (by omega)
      omega
    have hM_ge1 : 1 ≤ M_step := by dsimp only [M_step]; omega
    have h2kr_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    set δ : ℝ := 1 / (6 * (2 : ℝ) ^ k)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hα_nn : 0 ≤ (1 / 3 : ℝ) + δ := by linarith
    have hα_le1 : (1 / 3 : ℝ) + δ ≤ 1 := by
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k_pos
      have : δ ≤ 1 / 6 := by
        dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hstep := dyadic_chain_step (dyadicStageR_pos k) hM₀_ge2 hr_gt hM_ge1 hα_nn hα_le1 ih F
    change (affDegCodim F.eval (dyadicStageR (k + 1)) : ℝ) ≤
      ((((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1) + (M₀ : ℝ) / (r_step : ℝ) + (1 / 3 + δ) +
        (3 * (((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1)) + 2) / (M_step : ℝ)) /
        (2 * (1 + ((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1)))) * (F.andSize : ℝ) at hstep
    -- Verify the step rate is `≤ 1 / 3 + δ / 2 = 1 / 3 + 1 / (6 * 2^(k+1))`!
    set γ₀ : ℝ := ((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1)
    have hM₀_eq : (M₀ : ℝ) = 12 * (2 : ℝ) ^ k + 2 := by dsimp only [M₀]; push_cast; ring
    have hr_eq : (r_step : ℝ) = 18 * (2 : ℝ) ^ k * (M₀ : ℝ) + 1 := by
      dsimp only [r_step]; push_cast; ring
    have hMstep_eq : (M_step : ℝ) = 198 * (2 : ℝ) ^ k := by dsimp only [M_step]; push_cast; ring
    have hM₀_sub_pos : (0 : ℝ) < (M₀ : ℝ) - 1 := by linarith
    have hγ₀_gt1 : 1 < γ₀ := by dsimp only [γ₀]; rw [one_lt_div hM₀_sub_pos]; linarith
    have hγ₀_le3 : γ₀ ≤ 3 := by dsimp only [γ₀]; rw [div_le_iff₀ hM₀_sub_pos]; linarith
    have h1_err : γ₀ - 1 ≤ δ := by
      have hsub : γ₀ - 1 = 2 / ((M₀ : ℝ) - 1) := by dsimp only [γ₀]; field_simp; ring
      rw [hsub]; dsimp only [δ]
      rw [div_le_div_iff₀ hM₀_sub_pos (by positivity)]
      linarith only [hM₀_eq]
    have h2_err : 3 * ((M₀ : ℝ) / (r_step : ℝ)) ≤ δ := by
      dsimp only [δ]
      have hr_pos : (0 : ℝ) < (r_step : ℝ) := by linarith [mul_pos h2kr_pos (by linarith : (0 : ℝ) < (M₀ : ℝ))]
      rw [mul_div_assoc', div_le_div_iff₀ hr_pos (by positivity)]
      nlinarith only [hr_eq, h2kr_pos, hM₀_eq]
    have h3_err : 3 * ((3 * γ₀ + 2) / (M_step : ℝ)) ≤ δ := by
      dsimp only [δ]
      have hMs_pos : (0 : ℝ) < (M_step : ℝ) := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ hMs_pos (by positivity)]
      nlinarith only [hMstep_eq, hγ₀_le3, h2kr_pos]
    have hrate_le :
        (γ₀ + (M₀ : ℝ) / (r_step : ℝ) + (1 / 3 + δ) + (3 * γ₀ + 2) / (M_step : ℝ)) /
          (2 * (1 + γ₀)) ≤ 1 / 3 + 1 / (6 * (2 : ℝ) ^ (k + 1)) := by
      have hδ_half : (1 : ℝ) / (6 * (2 : ℝ) ^ (k + 1)) = δ / 2 := by
        dsimp only [δ]; rw [pow_succ]; field_simp
      rw [hδ_half]
      have hden_pos : (0 : ℝ) < 2 * (1 + γ₀) := by linarith
      rw [div_le_iff₀ hden_pos]
      -- Equivalent to `(γ₀ - 1) + 3*(M₀/r_step) + 3*((3*γ₀+2)/M_step) ≤ 3*γ₀*δ`
      have h3g : 3 * δ ≤ 3 * γ₀ * δ := by nlinarith only [hγ₀_gt1, hδ_pos]
      linarith only [h1_err, h2_err, h3_err, h3g]
    have hF_nn : (0 : ℝ) ≤ (F.andSize : ℝ) := Nat.cast_nonneg _
    exact le_trans hstep (mul_le_mul_of_nonneg_right hrate_le hF_nn)

/-- **Universal `ε`-Limit Theorem (`shared_formula_approaches_one_third`):**
For EVERY `ε > 0`, there exists an explicit `r ≥ 1` such that for EVERY finite-dimensional
`𝔽₂`-space `K` and EVERY arbitrary shared-variable multiplicative formula `F : SharedMultFormula K`
of ANY finite size `s ≥ 0` (ZERO additive constant!):

  `(affDegCodim F.eval r : ℝ) ≤ (1 / 3 + ε) * F.andSize`. -/
theorem shared_formula_approaches_one_third {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 1 ≤ r ∧
      ∀ (K : Type u) [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
        (F : SharedMultFormula K),
        (affDegCodim F.eval r : ℝ) ≤ (1 / 3 + ε) * (F.andSize : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨dyadicStageR k, dyadicStageR_pos k, fun K _ _ _ F => ?_⟩
  have hst := shared_formula_dyadic_stage k K F
  have h2k_gt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hinv_le : 1 / (6 * (2 : ℝ) ^ k) ≤ ε := by
    have h6 : 1 / ε < 6 * (2 : ℝ) ^ k := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      linarith only [hk, h2k_gt, h1]
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hε).mp h6
    linarith only [hmul]
  have hF_nn : (0 : ℝ) ≤ (F.andSize : ℝ) := Nat.cast_nonneg _
  nlinarith only [hst, hinv_le, hF_nn]

/-- Integer form of `shared_formula_dyadic_stage` at `k = 3 * M`:
`(3 * M - 1) * affDegCodim F.eval (dyadicStageR (3 * M)) ≤ M * F.andSize` for EVERY `M ≥ 1`! -/
theorem shared_formula_dyadic_three_minus_inv_M {M : ℕ} (hM : 1 ≤ M)
    {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (F : SharedMultFormula K) :
    (3 * M - 1) * affDegCodim F.eval (dyadicStageR (3 * M)) ≤ M * F.andSize := by
  have hst := shared_formula_dyadic_stage (3 * M) K F
  have h3M_lt : 3 * M < 2 ^ (3 * M) := Nat.lt_two_pow_self
  have h3M_r : (3 * (M : ℝ) - 1) ≤ 2 * (2 : ℝ) ^ (3 * M) := by
    have h1 : (3 * (M : ℝ)) < (2 : ℝ) ^ (3 * M) := by exact_mod_cast h3M_lt
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (3 * M) := by positivity
    linarith
  have hden_pos : (0 : ℝ) < 3 * (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hrate : (1 / 3 : ℝ) + 1 / (6 * (2 : ℝ) ^ (3 * M)) ≤ (M : ℝ) / (3 * (M : ℝ) - 1) := by
    have hsub : (M : ℝ) / (3 * (M : ℝ) - 1) - 1 / 3 = 1 / (3 * (3 * (M : ℝ) - 1)) := by
      have hden_ne : 3 * (M : ℝ) - 1 ≠ 0 := ne_of_gt hden_pos
      rw [div_sub_div _ _ hden_ne (by norm_num : (3 : ℝ) ≠ 0)]
      ring
    have hcmp : 1 / (6 * (2 : ℝ) ^ (3 * M)) ≤ 1 / (3 * (3 * (M : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hF_nn : (0 : ℝ) ≤ (F.andSize : ℝ) := Nat.cast_nonneg _
  have hbound : (affDegCodim F.eval (dyadicStageR (3 * M)) : ℝ) ≤
      ((M : ℝ) / (3 * (M : ℝ) - 1)) * (F.andSize : ℝ) :=
    le_trans hst (mul_le_mul_of_nonneg_right hrate hF_nn)
  have hmul : (3 * (M : ℝ) - 1) * (affDegCodim F.eval (dyadicStageR (3 * M)) : ℝ) ≤
      (M : ℝ) * (F.andSize : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos] at hbound
    linarith
  have hsub_cast : ((3 * M - 1 : ℕ) : ℝ) = 3 * (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * M)]; push_cast; ring
  rw [← hsub_cast] at hmul
  exact_mod_cast hmul

/-! ### Explicit Concrete Certified Stages (Exact Integer Bounds, ALL `s ≥ 0`) -/

private lemma shared_formula_base_c4 {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (F : SharedMultFormula K) :
    (affDegCodim F.eval 4 : ℝ) ≤ (1 / 2 : ℝ) * (F.andSize : ℝ) := by
  have h := shared_formula_c4_half_bound F
  have hr : (2 : ℝ) * (affDegCodim F.eval 4 : ℝ) ≤ (F.andSize : ℝ) := by exact_mod_cast h
  linarith

/-- **Stage 1A (Compact `r = 3003`, `5 / 13`, `L^AND ≥ 2.6000 n`):**
`13 * affDegCodim F.eval 3003 ≤ 5 * F.andSize` for EVERY shared-variable formula `F`. -/
theorem shared_formula_stage1A_five_thirteenths {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (F : SharedMultFormula K) :
    13 * affDegCodim F.eval 3003 ≤ 5 * F.andSize := by
  have h := dyadic_chain_step (r_k := 4) (M₀ := 80) (r := 3000) (M := 1500) (α_k := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun U _ _ _ G => shared_formula_base_c4 G) F
  have hdeg : max (1500 + 1) (3000 + 4 - 1) = 3003 := by norm_num
  rw [hdeg] at h
  have hrate :
      ((((80 : ℝ) + 1) / ((80 : ℝ) - 1) + (80 : ℝ) / (3000 : ℝ) + (1 / 2 : ℝ) +
        (3 * (((80 : ℝ) + 1) / ((80 : ℝ) - 1)) + 2) / (1500 : ℝ)) /
        (2 * (1 + ((80 : ℝ) + 1) / ((80 : ℝ) - 1)))) ≤ 5 / 13 := by norm_num
  have hle : (affDegCodim F.eval 3003 : ℝ) ≤ (5 / 13 : ℝ) * (F.andSize : ℝ) :=
    le_trans h (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))
  have h13 : (13 : ℝ) * (affDegCodim F.eval 3003 : ℝ) ≤ (5 : ℝ) * (F.andSize : ℝ) := by linarith
  exact_mod_cast h13

/-- **Stage 1B (Lean-4 Prime Target `r = 10003`, `19 / 50 = 0.38`, `L^AND ≥ 2.6316 n`):**
`50 * affDegCodim F.eval 10003 ≤ 19 * F.andSize` for EVERY shared-variable formula `F`. -/
theorem shared_formula_stage1B_nineteen_fiftieths {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (F : SharedMultFormula K) :
    50 * affDegCodim F.eval 10003 ≤ 19 * F.andSize := by
  have h := dyadic_chain_step (r_k := 4) (M₀ := 150) (r := 10000) (M := 3000) (α_k := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun U _ _ _ G => shared_formula_base_c4 G) F
  have hdeg : max (3000 + 1) (10000 + 4 - 1) = 10003 := by norm_num
  rw [hdeg] at h
  have hrate :
      ((((150 : ℝ) + 1) / ((150 : ℝ) - 1) + (150 : ℝ) / (10000 : ℝ) + (1 / 2 : ℝ) +
        (3 * (((150 : ℝ) + 1) / ((150 : ℝ) - 1)) + 2) / (3000 : ℝ)) /
        (2 * (1 + ((150 : ℝ) + 1) / ((150 : ℝ) - 1)))) ≤ 19 / 50 := by norm_num
  have hle : (affDegCodim F.eval 10003 : ℝ) ≤ (19 / 50 : ℝ) * (F.andSize : ℝ) :=
    le_trans h (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))
  have h50 : (50 : ℝ) * (affDegCodim F.eval 10003 : ℝ) ≤ (19 : ℝ) * (F.andSize : ℝ) := by linarith
  exact_mod_cast h50

/-- **Stage 1C (Sharp 1-Stage `r = 400003`, `47 / 125 = 0.376`, `L^AND ≥ 2.6596 n`):**
`125 * affDegCodim F.eval 400003 ≤ 47 * F.andSize` for EVERY shared-variable formula `F`. -/
theorem shared_formula_stage1C_fortyseven_125 {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (F : SharedMultFormula K) :
    125 * affDegCodim F.eval 400003 ≤ 47 * F.andSize := by
  have h := dyadic_chain_step (r_k := 4) (M₀ := 1000) (r := 400000) (M := 10000) (α_k := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun U _ _ _ G => shared_formula_base_c4 G) F
  have hdeg : max (10000 + 1) (400000 + 4 - 1) = 400003 := by norm_num
  rw [hdeg] at h
  have hrate :
      ((((1000 : ℝ) + 1) / ((1000 : ℝ) - 1) + (1000 : ℝ) / (400000 : ℝ) + (1 / 2 : ℝ) +
        (3 * (((1000 : ℝ) + 1) / ((1000 : ℝ) - 1)) + 2) / (10000 : ℝ)) /
        (2 * (1 + ((1000 : ℝ) + 1) / ((1000 : ℝ) - 1)))) ≤ 47 / 125 := by norm_num
  have hle : (affDegCodim F.eval 400003 : ℝ) ≤ (47 / 125 : ℝ) * (F.andSize : ℝ) :=
    le_trans h (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))
  have h125 : (125 : ℝ) * (affDegCodim F.eval 400003 : ℝ) ≤ (47 : ℝ) * (F.andSize : ℝ) := by linarith
  exact_mod_cast h125

/-- **Stage 2 (`r = 2400000`, `3445 / 10000 = 0.3445`, `L^AND ≥ 2.9028 n`):**
`10000 * affDegCodim F.eval 2400000 ≤ 3445 * F.andSize` for EVERY shared-variable formula `F`. -/
theorem shared_formula_stage2_3445 {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (F : SharedMultFormula K) :
    10000 * affDegCodim F.eval 2400000 ≤ 3445 * F.andSize := by
  have hIH : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U), (affDegCodim G.eval 400003 : ℝ) ≤ (47 / 125 : ℝ) * (G.andSize : ℝ) := by
    intro U _ _ _ G
    have h1 := shared_formula_stage1C_fortyseven_125 G
    have h1r : (125 : ℝ) * (affDegCodim G.eval 400003 : ℝ) ≤ (47 : ℝ) * (G.andSize : ℝ) := by
      exact_mod_cast h1
    linarith
  have h := dyadic_chain_step (r_k := 400003) (M₀ := 2500) (r := 1999998) (M := 40000) (α_k := 47 / 125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hIH F
  have hdeg : max (40000 + 1) (1999998 + 400003 - 1) = 2400000 := by norm_num
  rw [hdeg] at h
  have hrate :
      ((((2500 : ℝ) + 1) / ((2500 : ℝ) - 1) + (2500 : ℝ) / (1999998 : ℝ) + (47 / 125 : ℝ) +
        (3 * (((2500 : ℝ) + 1) / ((2500 : ℝ) - 1)) + 2) / (40000 : ℝ)) /
        (2 * (1 + ((2500 : ℝ) + 1) / ((2500 : ℝ) - 1)))) ≤ 3445 / 10000 := by norm_num
  have hle : (affDegCodim F.eval 2400000 : ℝ) ≤ (3445 / 10000 : ℝ) * (F.andSize : ℝ) :=
    le_trans h (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))
  have h10k : (10000 : ℝ) * (affDegCodim F.eval 2400000 : ℝ) ≤ (3445 : ℝ) * (F.andSize : ℝ) := by linarith
  exact_mod_cast h10k

/-- **Stage 3 (`r = 8400000`, `3364 / 10000 = 0.3364`, `L^AND ≥ 2.9727 n`):**
`10000 * affDegCodim F.eval 8400000 ≤ 3364 * F.andSize` for EVERY shared-variable formula `F`. -/
theorem shared_formula_stage3_3364 {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (F : SharedMultFormula K) :
    10000 * affDegCodim F.eval 8400000 ≤ 3364 * F.andSize := by
  have hIH : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U), (affDegCodim G.eval 2400000 : ℝ) ≤ (3445 / 10000 : ℝ) * (G.andSize : ℝ) := by
    intro U _ _ _ G
    have h1 := shared_formula_stage2_3445 G
    have h1r : (10000 : ℝ) * (affDegCodim G.eval 2400000 : ℝ) ≤ (3445 : ℝ) * (G.andSize : ℝ) := by
      exact_mod_cast h1
    linarith
  have h := dyadic_chain_step (r_k := 2400000) (M₀ := 5000) (r := 6000001) (M := 100000)
    (α_k := 3445 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hIH F
  have hdeg : max (100000 + 1) (6000001 + 2400000 - 1) = 8400000 := by norm_num
  rw [hdeg] at h
  have hrate :
      ((((5000 : ℝ) + 1) / ((5000 : ℝ) - 1) + (5000 : ℝ) / (6000001 : ℝ) + (3445 / 10000 : ℝ) +
        (3 * (((5000 : ℝ) + 1) / ((5000 : ℝ) - 1)) + 2) / (100000 : ℝ)) /
        (2 * (1 + ((5000 : ℝ) + 1) / ((5000 : ℝ) - 1)))) ≤ 3364 / 10000 := by norm_num
  have hle : (affDegCodim F.eval 8400000 : ℝ) ≤ (3364 / 10000 : ℝ) * (F.andSize : ℝ) :=
    le_trans h (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))
  have h10k : (10000 : ℝ) * (affDegCodim F.eval 8400000 : ℝ) ≤ (3364 : ℝ) * (F.andSize : ℝ) := by linarith
  exact_mod_cast h10k

/-- **Stage 6 (`r = 603400000`, `3335 / 10000 = 0.3335`, `L^AND ≥ 2.9985 n`):**
Chaining Stages 4 → 5 → 6 certifies `10000 * affDegCodim F.eval 603400000 ≤ 3335 * F.andSize`
for EVERY shared-variable formula `F` of EVERY finite size `s ≥ 0`. -/
theorem shared_formula_stage6_3335 {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (F : SharedMultFormula K) :
    10000 * affDegCodim F.eval 603400000 ≤ 3335 * F.andSize := by
  have h3 : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U), (affDegCodim G.eval 8400000 : ℝ) ≤ (3364 / 10000 : ℝ) * (G.andSize : ℝ) := by
    intro U _ _ _ G
    have h1 := shared_formula_stage3_3364 G
    have h1r : (10000 : ℝ) * (affDegCodim G.eval 8400000 : ℝ) ≤ (3364 : ℝ) * (G.andSize : ℝ) := by
      exact_mod_cast h1
    linarith
  have h4 : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U), (affDegCodim G.eval 23400000 : ℝ) ≤ (3343 / 10000 : ℝ) * (G.andSize : ℝ) := by
    intro U _ _ _ G
    have hs := dyadic_chain_step (r_k := 8400000) (M₀ := 10000) (r := 15000001) (M := 200000)
      (α_k := 3364 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h3 G
    have hdeg : max (200000 + 1) (15000001 + 8400000 - 1) = 23400000 := by norm_num
    rw [hdeg] at hs
    have hrate :
        ((((10000 : ℝ) + 1) / ((10000 : ℝ) - 1) + (10000 : ℝ) / (15000001 : ℝ) + (3364 / 10000 : ℝ) +
          (3 * (((10000 : ℝ) + 1) / ((10000 : ℝ) - 1)) + 2) / (200000 : ℝ)) /
          (2 * (1 + ((10000 : ℝ) + 1) / ((10000 : ℝ) - 1)))) ≤ 3343 / 10000 := by norm_num
    exact le_trans hs (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))
  have h5 : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U), (affDegCodim G.eval 103400000 : ℝ) ≤ (3337 / 10000 : ℝ) * (G.andSize : ℝ) := by
    intro U _ _ _ G
    have hs := dyadic_chain_step (r_k := 23400000) (M₀ := 30000) (r := 80000001) (M := 600000)
      (α_k := 3343 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h4 G
    have hdeg : max (600000 + 1) (80000001 + 23400000 - 1) = 103400000 := by norm_num
    rw [hdeg] at hs
    have hrate :
        ((((30000 : ℝ) + 1) / ((30000 : ℝ) - 1) + (30000 : ℝ) / (80000001 : ℝ) + (3343 / 10000 : ℝ) +
          (3 * (((30000 : ℝ) + 1) / ((30000 : ℝ) - 1)) + 2) / (600000 : ℝ)) /
          (2 * (1 + ((30000 : ℝ) + 1) / ((30000 : ℝ) - 1)))) ≤ 3337 / 10000 := by norm_num
    exact le_trans hs (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))
  have hs6 := dyadic_chain_step (r_k := 103400000) (M₀ := 100000) (r := 500000001) (M := 2000000)
    (α_k := 3337 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h5 F
  have hdeg : max (2000000 + 1) (500000001 + 103400000 - 1) = 603400000 := by norm_num
  rw [hdeg] at hs6
  have hrate :
      ((((100000 : ℝ) + 1) / ((100000 : ℝ) - 1) + (100000 : ℝ) / (500000001 : ℝ) + (3337 / 10000 : ℝ) +
        (3 * (((100000 : ℝ) + 1) / ((100000 : ℝ) - 1)) + 2) / (2000000 : ℝ)) /
        (2 * (1 + ((100000 : ℝ) + 1) / ((100000 : ℝ) - 1)))) ≤ 3335 / 10000 := by norm_num
  have hle : (affDegCodim F.eval 603400000 : ℝ) ≤ (3335 / 10000 : ℝ) * (F.andSize : ℝ) :=
    le_trans hs6 (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))
  have h10k : (10000 : ℝ) * (affDegCodim F.eval 603400000 : ℝ) ≤ (3335 : ℝ) * (F.andSize : ℝ) := by linarith
  exact_mod_cast h10k

end Theorem2_DyadicChain

/-! ## Section 5: End-to-End Unconditional `(3 - ε) n` World-Record Trace Monomial Theorems -/

section EndToEndThreeMinusEpsLowerBounds

/-- **Concrete Stage 1B Prime-`n` World Record (`prime_n_shared_formula_fifty_nineteenths_lower_bound`):**
For EVERY prime `n ≥ 10003 ^ 2 = 100060009`, EVERY arbitrary shared-variable multiplicative
formula `F` computing `f_n(x) = Tr_{𝔽_{2^n}/𝔽_2}(x^{2^{⌊√n⌋ + 1} - 1})` satisfies:

  `50 * n ≤ 19 * F.andSize + 50 * k_n`

i.e., `L^AND(f_n) ≥ (50 / 19) n - O(n^{3/4}) ≈ 2.6316 n - O(n^{3/4})`! -/
theorem prime_n_shared_formula_fifty_nineteenths_lower_bound
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : 10003 ^ 2 ≤ n) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    (∀ (F : SharedMultFormula (GaloisField 2 n)),
      (∀ x, F.eval x = f_n x) →
      50 * n ≤ 19 * F.andSize + 50 * k_n) := by
  intro r w T k_n f_n
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime (by norm_num at hn ⊢; omega)
  refine ⟨hk_bound, fun F hcomp => ?_⟩
  have hr_ge : 10003 ≤ r := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by norm_num at hn; omega)
  have hcod_lb : n ≤ affDegCodim f_n 10003 + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := 10003) (by omega) hres
    rwa [hfin] at h1
  have hcod_eq : affDegCodim F.eval 10003 = affDegCodim f_n 10003 := by rw [funext hcomp]
  have hcod_ub := shared_formula_stage1B_nineteen_fiftieths F
  rw [hcod_eq] at hcod_ub
  omega

/-- **Concrete Stage 6 Prime-`n` World Record (`prime_n_shared_formula_world_record_29985_lower_bound`):**
For EVERY prime `n ≥ 603400000 ^ 2`, EVERY arbitrary shared-variable multiplicative formula `F`
computing `f_n(x) = Tr_{𝔽_{2^n}/𝔽_2}(x^{2^{⌊√n⌋ + 1} - 1})` satisfies:

  `10000 * n ≤ 3335 * F.andSize + 10000 * k_n`

i.e., `L^AND(f_n) ≥ 2.9985 n - O(n^{3/4})`! -/
theorem prime_n_shared_formula_world_record_29985_lower_bound
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : 603400000 ^ 2 ≤ n) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    (∀ (F : SharedMultFormula (GaloisField 2 n)),
      (∀ x, F.eval x = f_n x) →
      10000 * n ≤ 3335 * F.andSize + 10000 * k_n) := by
  intro r w T k_n f_n
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime (by norm_num at hn ⊢; omega)
  refine ⟨hk_bound, fun F hcomp => ?_⟩
  have hr_ge : 603400000 ≤ r := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by norm_num at hn; omega)
  have hcod_lb : n ≤ affDegCodim f_n 603400000 + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := 603400000) (by omega) hres
    rwa [hfin] at h1
  have hcod_eq : affDegCodim F.eval 603400000 = affDegCodim f_n 603400000 := by rw [funext hcomp]
  have hcod_ub := shared_formula_stage6_3335 F
  rw [hcod_eq] at hcod_ub
  omega

/-- **Unconditional `(3 - ε) n` Prime-`n` World Record (`prime_n_shared_formula_approaches_three_n`):**
For **EVERY `M ≥ 1`** (so `ε = 1 / M > 0`), with explicit threshold
`N₀ := max 1024 ((dyadicStageR (3 * M)) ^ 2)`, for **EVERY prime `n ≥ N₀`** and EVERY arbitrary
shared-variable `{∧, ⊕, 1}`-formula `F` computing `f_n(x) = Tr_{𝔽_{2^n}/𝔽_2}(x^{2^{⌊√n⌋ + 1} - 1})`:

  `(3 * M - 1) * n ≤ M * F.andSize + 3 * M * k_n`

(i.e., **`L^AND(f_n) ≥ (3 - 1 / M) n - O(n^{3/4})`** for EVERY `M ≥ 1`, ZERO black boxes!). -/
theorem prime_n_shared_formula_approaches_three_n {M : ℕ} (hM : 1 ≤ M) :
    let N₀ : ℕ := max 1024 ((dyadicStageR (3 * M)) ^ 2)
    ∀ {n : ℕ}, Nat.Prime n → N₀ ≤ n →
      let r := Nat.sqrt n
      let w := 2 * r + 4
      let T := Nat.sqrt (n / w)
      let k_n := n / (T + 1) + T * w + r - 1
      let f_n : GaloisField 2 n → F2 :=
        fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))
      k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
      (∀ (F : SharedMultFormula (GaloisField 2 n)),
        (∀ x, F.eval x = f_n x) →
        (3 * M - 1) * n ≤ M * F.andSize + 3 * M * k_n) := by
  intro N₀ n hn_prime hn r w T k_n f_n
  have hn_1024 : 1024 ≤ n := le_trans (le_max_left _ _) hn
  have hn_sq : (dyadicStageR (3 * M)) ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn_1024
  refine ⟨hk_bound, fun F hcomp => ?_⟩
  have hr_ge : dyadicStageR (3 * M) ≤ r := Nat.le_sqrt.mpr (by simpa [sq] using hn_sq)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hcod_lb : n ≤ affDegCodim f_n (dyadicStageR (3 * M)) + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := dyadicStageR (3 * M)) (by omega) hres
    rwa [hfin] at h1
  have hcod_eq : affDegCodim F.eval (dyadicStageR (3 * M)) = affDegCodim f_n (dyadicStageR (3 * M)) := by
    rw [funext hcomp]
  have hcod_ub := shared_formula_dyadic_three_minus_inv_M hM F
  rw [hcod_eq] at hcod_ub
  have hmul : (3 * M - 1) * n ≤ (3 * M - 1) * affDegCodim f_n (dyadicStageR (3 * M)) + (3 * M - 1) * k_n := by
    calc (3 * M - 1) * n ≤ (3 * M - 1) * (affDegCodim f_n (dyadicStageR (3 * M)) + k_n) :=
          Nat.mul_le_mul_left _ hcod_lb
      _ = _ := Nat.mul_add ..
  have hk_le : (3 * M - 1) * k_n ≤ 3 * M * k_n := Nat.mul_le_mul_right k_n (Nat.sub_le _ _)
  omega

/-- Helper extracting `IsDirectionalDegResistant` for the Theorem R3.5 constant-degree family. -/
private lemma constDeg_trace_degResistant_m26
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

/-- Explicit constant-degree parameter `M_ore(M)` for `all_n_const_deg_shared_formula_approaches_three_n`. -/
def threeMinusEpsOreParam (M : ℕ) : ℕ := max (6 * M) (dyadicStageR (6 * M))

/-- **Unconditional `(3 - ε) n` ALL-`n` Constant-Degree World Record (`all_n_const_deg_shared_formula_approaches_three_n`):**
For **EVERY `M ≥ 1`** (so `ε = 1 / M > 0`), let `M_ore := threeMinusEpsOreParam M`, constant
algebraic degree `d(M) := constDegD M_ore`, and constant threshold `C₀(M) := constDegC0 M_ore`.
Then for **EVERY integer `n ≥ C₀(M)`** (prime, composite, even, or odd!), there exists an explicit
single degree-`d(M)` trace monomial `f_{n,M} : (Fin n → F2) → F2` such that EVERY arbitrary
shared-variable `{∧, ⊕, 1}`-formula `F : SharedMultFormula (Fin n → F2)` computing `f_{n,M}`
satisfies:

  `(3 * M - 1) * n ≤ M * F.andSize + 3 * M * C₀(M)`

(i.e., **`L^AND(f_{n,M}) ≥ (3 - 1 / M) n - 3 C₀(M)` for ALL integers `n` at CONSTANT degree**,
ZERO black boxes!). -/
theorem all_n_const_deg_shared_formula_approaches_three_n
    {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (hnC₀ : constDegC0 (threeMinusEpsOreParam M) ≤ n) :
    let M_ore := threeMinusEpsOreParam M
    ∃ (e : GaloisField 2 (constDegN' M_ore n) ≃ₗ[F2] (Fin (constDegN' M_ore n) → F2)),
      ∀ (F : SharedMultFormula (Fin n → F2)),
        (∀ x : Fin n → F2, F.eval x =
          Algebra.trace F2 (GaloisField 2 (constDegN' M_ore n))
            ((e.symm (fun i : Fin (constDegN' M_ore n) =>
              x ⟨i.val, padIdx_of_le (Nat.factorial_pos (constDegT M_ore)) hnC₀ i⟩)) ^
              (2 ^ constDegD M_ore - 1))) →
        (3 * M - 1) * n ≤ M * F.andSize + 3 * M * constDegC0 M_ore := by
  intro M_ore
  have hMore_ge6M : 6 * M ≤ M_ore := le_max_left _ _
  have hMore_geR : dyadicStageR (6 * M) ≤ M_ore := le_max_right _ _
  have hMore_pos : 1 ≤ M_ore := by omega
  obtain ⟨k', hn'_pos, _, hn_lt_n'P, hMk_ub, hres⟩ :=
    constDeg_trace_degResistant_m26 hMore_pos n hnC₀
  let n' := constDegN' M_ore n
  let B := constDegB M_ore
  let P := constDegP M_ore
  let C₀ := constDegC0 M_ore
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
      F'.eval x = Algebra.trace F2 (GaloisField 2 n') (x ^ (2 ^ constDegD M_ore - 1)) := by
    intro x
    rw [F.restrictAffine_eval, zero_add, hcomp (ι x)]
    have hproj : (fun i : Fin n' =>
        ι x ⟨i.val, padIdx_of_le (Nat.factorial_pos (constDegT M_ore)) hnC₀ i⟩) = e x := by
      funext i
      change (if hi : i.val < n' then e x ⟨i.val, hi⟩ else 0) = e x i
      rw [dif_pos i.isLt]
    rw [hproj, e.symm_apply_apply]
  have hr_le : dyadicStageR (6 * M) ≤ constDegR M_ore := by
    have hT : M_ore ≤ constDegT M_ore := by unfold constDegT; omega
    have hmul : M_ore * 1 ≤ constDegT M_ore * (constDegT M_ore + 1) :=
      Nat.mul_le_mul hT (by omega)
    unfold constDegR; omega
  have hfin : Module.finrank F2 (GaloisField 2 n') = n' := GaloisField.finrank 2 hn'0
  have hcod_lb : n' ≤ affDegCodim F'.eval (dyadicStageR (6 * M)) + k' := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := dyadicStageR (6 * M)) (by omega) hres
    rw [hfin] at h1
    rwa [funext hF'_eval]
  -- Apply `shared_formula_dyadic_three_minus_inv_M` at `2 * M`:
  -- `(6 * M - 1) * affDegCodim F'.eval (dyadicStageR (6 * M)) ≤ 2 * M * F.andSize`!
  have hcod_ub : (6 * M - 1) * affDegCodim F'.eval (dyadicStageR (6 * M)) ≤ 2 * M * F.andSize := by
    have h2M := shared_formula_dyadic_three_minus_inv_M (M := 2 * M) (by omega) F'
    have h6eq : 3 * (2 * M) = 6 * M := by ring
    rw [h6eq, hF'_sz] at h2M
    exact h2M
  have h6n' : (6 * M - 1) * n' ≤ 2 * M * F.andSize + (6 * M - 1) * k' := by
    calc (6 * M - 1) * n'
        ≤ (6 * M - 1) * (affDegCodim F'.eval (dyadicStageR (6 * M)) + k') := Nat.mul_le_mul_left _ hcod_lb
      _ = (6 * M - 1) * affDegCodim F'.eval (dyadicStageR (6 * M)) + (6 * M - 1) * k' := Nat.mul_add ..
      _ ≤ 2 * M * F.andSize + (6 * M - 1) * k' := Nat.add_le_add_right hcod_ub _
  -- Eliminate `k'` using `M_ore * k' ≤ n' + M_ore * B` and `6 * M - 1 ≤ M_ore`!
  have hmain_n' : 2 * (3 * M - 1) * n' ≤ 2 * M * F.andSize + (6 * M - 1) * B := by
    have hmul : M_ore * ((6 * M - 1) * n') ≤
        M_ore * (2 * M * F.andSize) + (6 * M - 1) * (M_ore * k') := by
      calc M_ore * ((6 * M - 1) * n')
          ≤ M_ore * (2 * M * F.andSize + (6 * M - 1) * k') := Nat.mul_le_mul_left M_ore h6n'
        _ = M_ore * (2 * M * F.andSize) + (6 * M - 1) * (M_ore * k') := by ring
    have hMk : (6 * M - 1) * (M_ore * k') ≤ M_ore * n' + M_ore * ((6 * M - 1) * B) := by
      have h1 : (6 * M - 1) * (M_ore * k') ≤ (6 * M - 1) * (n' + M_ore * B) :=
        Nat.mul_le_mul_left _ hMk_ub
      have h2 : (6 * M - 1) * n' ≤ M_ore * n' := Nat.mul_le_mul_right n' (by omega)
      calc (6 * M - 1) * (M_ore * k') ≤ (6 * M - 1) * n' + (6 * M - 1) * (M_ore * B) := by
            rw [← Nat.mul_add]; exact h1
        _ ≤ M_ore * n' + M_ore * ((6 * M - 1) * B) := by
            have hcomm : (6 * M - 1) * (M_ore * B) = M_ore * ((6 * M - 1) * B) := by ring
            rw [hcomm]; exact Nat.add_le_add_right h2 _
    have hsub : 2 * (3 * M - 1) + 1 = 6 * M - 1 := by omega
    have hsplit : M_ore * ((6 * M - 1) * n') = M_ore * (2 * (3 * M - 1) * n') + M_ore * n' := by
      calc M_ore * ((6 * M - 1) * n') = M_ore * ((2 * (3 * M - 1) + 1) * n') := by rw [hsub]
        _ = M_ore * (2 * (3 * M - 1) * n') + M_ore * n' := by ring
    have hcancel : M_ore * (2 * (3 * M - 1) * n') ≤ M_ore * (2 * M * F.andSize + (6 * M - 1) * B) := by
      have : M_ore * (2 * M * F.andSize) + M_ore * ((6 * M - 1) * B) =
          M_ore * (2 * M * F.andSize + (6 * M - 1) * B) := by ring
      linarith
    exact Nat.le_of_mul_le_mul_left hcancel (by omega)
  -- Transfer `n'` → `n` via `n < n' + P` and `C₀ = 10 * B + 2 * P`!
  have htransfer : 2 * (3 * M - 1) * n ≤ 2 * (3 * M - 1) * n' + 2 * (3 * M - 1) * P := by
    have h1 : 2 * (3 * M - 1) * n ≤ 2 * (3 * M - 1) * (n' + P) := Nat.mul_le_mul_left _ (by omega)
    rwa [Nat.mul_add] at h1
  have hconst : (6 * M - 1) * B + 2 * (3 * M - 1) * P ≤ 2 * (3 * M * C₀) := by
    have hC0 : 2 * (3 * M * C₀) = 60 * (M * B) + 12 * (M * P) := by
      change 2 * (3 * M * (10 * B + 2 * P)) = _; ring
    have hB_le : (6 * M - 1) * B ≤ 60 * (M * B) := by
      have : 6 * M - 1 ≤ 60 * M := by omega
      calc (6 * M - 1) * B ≤ (60 * M) * B := Nat.mul_le_mul_right B this
        _ = 60 * (M * B) := by ring
    have hP_le : 2 * (3 * M - 1) * P ≤ 12 * (M * P) := by
      have : 2 * (3 * M - 1) ≤ 12 * M := by omega
      calc 2 * (3 * M - 1) * P ≤ (12 * M) * P := Nat.mul_le_mul_right P this
        _ = 12 * (M * P) := by ring
    linarith
  have h2tot : 2 * ((3 * M - 1) * n) ≤ 2 * (M * F.andSize + 3 * M * C₀) := by
    have h1 : 2 * ((3 * M - 1) * n) = 2 * (3 * M - 1) * n := by ring
    have h2 : 2 * (M * F.andSize + 3 * M * C₀) = 2 * M * F.andSize + 2 * (3 * M * C₀) := by ring
    linarith
  exact Nat.le_of_mul_le_mul_left h2tot (by norm_num)

end EndToEndThreeMinusEpsLowerBounds

/-! ## Section 6: Theorem 4 — Clean 6-Line `Conjecture K` Cubic-Shrinkage Bridge to `ω(n)` -/

section Theorem4_ConjectureKBridge

universe u

/-- **Theorem 4 (`conjecture_K_step_cubically_shrinks_alpha` — 6-Line `δ`-Decay-Free `ω(n)` Engine):**
Suppose `(r, α)` satisfies `(affDegCodim G.eval r : ℝ) ≤ α * G.andSize` for all shared-variable
formulas `G`, and `Conjecture K` holds at `(R, c)` (`c * α ≤ 1`, `c * α ^ 2 ≤ 1 / 4`, e.g. any
`0 < α ≤ 1 / 3` and `0 < c ≤ 2`): for every formula `X` with `X ≢ 1`,

  `(affConstCodim X.eval 0 : ℝ) ≤ (7 / 4) * α * X.andSize`
  `∨ (affDegCodim X.eval R : ℝ) ≤ (α - c * α ^ 2) * X.andSize`.

Then for EVERY shared-variable formula `F : SharedMultFormula K` of EVERY finite size `s ≥ 0`
(zero additive constant, zero `δ`-decay!):

  `(affDegCodim F.eval (R + r - 1) : ℝ) ≤ (α - (c / 2) * α ^ 3) * F.andSize`.

Iterating `α_{k+1} = α_k - (c / 2) * α_k^3` drives `α_k = Θ(k^{-1/2}) → 0`, yielding
`L^AND(f_n) = Ω(n √(log n / log log n)) = ω(n)`. -/
theorem conjecture_K_step_cubically_shrinks_alpha {r R : ℕ} {α c : ℝ}
    (hr : 1 ≤ r) (hR : 1 ≤ R) (hrR : 2 ≤ R + r - 1)
    (hα_pos : 0 < α) (hc_pos : 0 < c) (hcα : c * α ≤ 1) (hcα2 : c * α ^ 2 ≤ 1 / 4)
    (hIH : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U), (affDegCodim G.eval r : ℝ) ≤ α * (G.andSize : ℝ))
    (hConjK : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (X : SharedMultFormula U), (∃ p : U, X.eval p = 0) →
        (affConstCodim X.eval 0 : ℝ) ≤ (7 / 4 : ℝ) * α * (X.andSize : ℝ) ∨
        (affDegCodim X.eval R : ℝ) ≤ (α - c * α ^ 2) * (X.andSize : ℝ))
    {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (F : SharedMultFormula K) :
    (affDegCodim F.eval (R + r - 1) : ℝ) ≤ (α - (c / 2) * α ^ 3) * (F.andSize : ℝ) := by
  set θ : ℝ := α - (c / 2) * α ^ 3
  have hθ_ge : (7 / 8 : ℝ) * α ≤ θ := by
    dsimp only [θ]
    have h : (c / 2) * α ^ 3 = ((c * α ^ 2) / 2) * α := by ring
    nlinarith only [h, hcα2, hα_pos]
  have hθ_pos : 0 < θ := by linarith only [hθ_ge, hα_pos]
  refine kill_or_freeze_of_product_dichotomy (M := 1) le_rfl hrR (le_of_lt hθ_pos)
    (fun U _ _ _ X₀ Y₀ hX₀_nc hY₀_nc _ => ?_) F
  set H : SharedMultFormula U := .mul X₀ Y₀
  set t : ℕ := H.andSize
  by_cases hKill : (affConstCodim H.eval 0 : ℝ) ≤ θ * (t : ℝ)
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
    have hc₀_H_le_X : affConstCodim H.eval 0 ≤ affConstCodim X.eval 0 := by
      have hHeq : H.eval = (SharedMultFormula.mul X Y).eval := funext hH_eval
      rw [hHeq]; exact affConstCodim_mul_le_left X Y hX_nc.1
    have hc₀_X_gt : θ * (t : ℝ) < (affConstCodim X.eval 0 : ℝ) :=
      lt_of_lt_of_le hKill (by exact_mod_cast hc₀_H_le_X)
    -- `c₀(X) > θ * t ≥ 2 * θ * s(X) ≥ (7/4) * α * s(X)`, so `Conjecture K` fires on `X`!
    have h2X_le_t : 2 * (X.andSize : ℝ) ≤ (t : ℝ) := by
      have : 2 * X.andSize ≤ t := by omega
      exact_mod_cast this
    have hc₀_X_gt_74 : (7 / 4 : ℝ) * α * (X.andSize : ℝ) < (affConstCodim X.eval 0 : ℝ) := by
      have hX_nn : (0 : ℝ) ≤ (X.andSize : ℝ) := Nat.cast_nonneg _
      nlinarith only [hc₀_X_gt, h2X_le_t, hθ_ge, hθ_pos, hX_nn]
    have hX_deg_ub : (affDegCodim X.eval R : ℝ) ≤ (α - c * α ^ 2) * (X.andSize : ℝ) :=
      (hConjK U X hX_nc.1).resolve_left (not_le_of_gt hc₀_X_gt_74)
    -- Combine `X` (`deg < R`) with `Y|_{U_X}` (`deg < r`)!
    obtain ⟨a₁, W₁, hdim₁, hX_deg⟩ := affDegCodim_spec X.eval R
    let Y₁ : SharedMultFormula W₁ := Y.restrictSub a₁ W₁
    have hY₁_sz : Y₁.andSize = Y.andSize := Y.restrictSub_andSize a₁ W₁
    have hY_ih := hIH W₁ Y₁
    rw [hY₁_sz] at hY_ih
    obtain ⟨a₂, W₂, hdim₂, hY_deg⟩ := affDegCodim_spec Y₁.eval r
    have hH_degW₁ : HasDegLtRestriction (fun u : W₁ => H.eval (a₁ + u.val)) (R + r - 1)
        (affDegCodim Y₁.eval r) := by
      refine ⟨a₂, W₂, hdim₂, ?_⟩
      have hX_on_W₂ : IsSumOfAffineProducts (R - 1) (fun w : W₂ => X.eval (a₁ + (a₂ + w.val).val)) :=
        isSumOfAffineProducts_comp_affine hX_deg a₂ W₂.subtype
      have hY_on_W₂ : IsSumOfAffineProducts (r - 1) (fun w : W₂ => Y.eval (a₁ + (a₂ + w.val).val)) := by
        have hfn : (fun w : W₂ => Y.eval (a₁ + (a₂ + w.val).val)) = fun w => Y₁.eval (a₂ + w.val) :=
          funext fun w => (Y.restrictSub_eval a₁ W₁ (a₂ + w.val)).symm
        rw [hfn]; exact hY_deg
      have hfn : (fun w : W₂ => H.eval (a₁ + (a₂ + w.val).val)) =
          fun w : W₂ => X.eval (a₁ + (a₂ + w.val).val) * Y.eval (a₁ + (a₂ + w.val).val) :=
        funext fun w => hH_eval _
      rw [hfn]
      exact (hX_on_W₂.mul hY_on_W₂).mono (by omega)
    have hcod_nat : affDegCodim H.eval (R + r - 1) ≤ affDegCodim X.eval R + affDegCodim Y₁.eval r :=
      affDegCodim_le_of_has (hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hH_degW₁)
    have hcod_r : (affDegCodim H.eval (R + r - 1) : ℝ) ≤
        (affDegCodim X.eval R : ℝ) + (affDegCodim Y₁.eval r : ℝ) := by exact_mod_cast hcod_nat
    -- Exact finite-`t` algebra: `s(X) + 1 ≥ c₀(X) > θ * t` and `s(X) + s(Y) = t - 1` give a free `- α`!
    have hX_lb : θ * (t : ℝ) - 1 < (X.andSize : ℝ) := by
      have h1 : affConstCodim X.eval 0 ≤ X.andSize + 1 :=
        affConstCodim_le_of_has (shared_formula_hasConstRestriction X hX_nc.1)
      have h1r : (affConstCodim X.eval 0 : ℝ) ≤ (X.andSize : ℝ) + 1 := by exact_mod_cast h1
      linarith only [hc₀_X_gt, h1r]
    have hXY_sum : (X.andSize : ℝ) + (Y.andSize : ℝ) = (t : ℝ) - 1 := by
      have : (X.andSize : ℝ) + (Y.andSize : ℝ) + 1 = (t : ℝ) := by exact_mod_cast hXY_sz
      linarith
    have hcα2_pos : 0 < c * α ^ 2 := mul_pos hc_pos (sq_pos_of_pos hα_pos)
    have h1 : (α - c * α ^ 2) * (X.andSize : ℝ) + α * (Y.andSize : ℝ) =
        α * (t : ℝ) - α - (c * α ^ 2) * (X.andSize : ℝ) := by
      rw [show (Y.andSize : ℝ) = (t : ℝ) - 1 - (X.andSize : ℝ) by linarith]; ring
    have h2 : (c * α ^ 2) * (θ * (t : ℝ) - 1) ≤ (c * α ^ 2) * (X.andSize : ℝ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hX_lb) (le_of_lt hcα2_pos)
    have h3 : c * α ^ 2 ≤ α := by nlinarith only [hcα, hα_pos]
    have h4 : (c / 2) * α ^ 3 * (t : ℝ) ≤ (c * α ^ 2) * θ * (t : ℝ) := by
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
      have hcoef : (c / 2) * α ^ 3 ≤ (c * α ^ 2) * θ := by
        have heq : (c * α ^ 2) * ((7 / 8 : ℝ) * α) = (7 / 8 : ℝ) * c * α ^ 3 := by ring
        have hmul := mul_le_mul_of_nonneg_left hθ_ge (le_of_lt hcα2_pos)
        nlinarith only [hmul, heq, hcα2_pos, hα_pos]
      exact mul_le_mul_of_nonneg_right hcoef ht_nn
    have h5 : (c * α ^ 2) * (θ * (t : ℝ) - 1) = (c * α ^ 2) * θ * (t : ℝ) - c * α ^ 2 := by ring
    have hθ_t : θ * (t : ℝ) = α * (t : ℝ) - (c / 2) * α ^ 3 * (t : ℝ) := by
      dsimp only [θ]; ring
    linarith only [hcod_r, hX_deg_ub, hY_ih, h1, h2, h3, h4, h5, hθ_t]

end Theorem4_ConjectureKBridge

end ThreeMinusEpsSharedFormula
