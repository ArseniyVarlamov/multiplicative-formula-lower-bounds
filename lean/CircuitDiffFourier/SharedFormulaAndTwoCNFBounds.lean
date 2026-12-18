import Mathlib.Tactic
import CircuitDiffFourier.CutSinkAndReadOnceFormulaBounds

/-!
# Arbitrary-Depth Affine 2-CNF Collapse, Quadratic Correlation, Direct Interface-Derivative Killing, & Shared-Variable Multiplicative Formulas Breaking `2n` (`2.1053 n` / `2.1978 n`)

This module machine-verifies (0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice,
Quot.sound]` only) six Wave 3 theorems inside Track 15 Module 24:

## Part A: Arbitrary-Depth 2-CNF Collapse, Quadratic Correlation & Interface-Derivative Killing
1. **Theorem 1 (`universal_three_fourths_twoCNF_affine_collapse`):**
   Every arbitrary-depth `AndXorCircuit` `C` of size `s` on `K` (`n = finrank F2 K`) is strictly
   affine on an `s`-clause affine 2-CNF variety `V = {x : ∀ i, (ℓL i x + cL i) * (ℓR i x + cR i) = 0}`
   of density `≥ (3/4)^s` (`3 ^ s * 2 ^ n ≤ 4 ^ s * V.card`).
   - **Sink-Skipping Quadratic Upgrade (`universal_sink_skipping_twoCNF_quadratic_collapse`):**
     Skipping any sink set `S` (`q = S.card`), `C.eval` agrees with a sum of `q` products of pairs
     of affine functionals plus an affine functional on an `(s - q)`-clause variety of density
     `≥ (3/4)^(s - q)`.
   - **Exact Optimality (`three_fourths_collapse_exact_optimal`):**
     On the disjoint-monomial circuit `g_i(x) = x_{2i} * x_{2i+1}` (`n = 2s`), NO subset `A` of any
     kind on which all `s` gates agree with affine functions can have `A.card > 3 ^ s`
     (matching `4 ^ s * A.card ≤ 3 ^ s * 2 ^ (2 * s)` with equality on `{x : ∀ i, x_{2i} x_{2i+1} = 0}`).
2. **Theorem 2 (`universal_sink_skipping_quadratic_correlation`):**
   Every arbitrary-depth `AndXorCircuit` `C` of size `s` with sink set `S` (`q = S.card`) has a
   degree-`≤ 2` polynomial `Q : K → F2` (`IsSumOfAffineProducts 2 Q`) satisfying
   `3 ^ (s - q) * 2 ^ n ≤ 4 ^ (s - q) * Int.natAbs (∑ x : K, if C.eval x = Q x then (1 : ℤ) else -1)`.
3. **Theorem 3 (`direct_interface_derivative_killing` & `depth2_zero_log_loss_eleven_sixths_mc_lower_bound`):**
   For every arbitrary-depth `AndXorCircuit` `C` computing `IsDirectionalDisperser f k` and every
   upward-closed cut `B` (`A := univ \ B`, `A_below := A \ C.cutSinks A`):
   - `n ≤ A_below.card + 2 * B.card + k`,
   - **Universal Layer-Skipping Law (`universal_layer_skipping_law`):**
     `n ≤ (C.depthLeGates (L - 1)).card + 2 * (C.depthGtGates L).card + k`,
   - **Universal Depth-`≥ 2` Floor (`universal_depth_ge_two_floor`):**
     `n ≤ 2 * C.depthGeTwoGates.card + k`,
   - **Sharp Depth-2 Bound with ZERO `O(log n)` loss (`depth2_zero_log_loss_eleven_sixths_mc_lower_bound`):**
     `11 * n ≤ 6 * s + 9 * k + 6`.

## Part B: Arbitrary Shared-Variable Multiplicative Formulas — Breaking `2n` (`2.1053 n` / `2.1978 n`)
4. **Theorem B1 (`shared_formula_point_anchored_linearization`):**
   For every shared-variable formula `F : SharedMultFormula K` and every `p : K`,
   `pointAffDegCodim F.eval p 2 ≤ F.andSize` and `pointAffDegCodim F.eval p 1 ≤ F.andSize + 1`.
5. **Theorem B2 (`shared_formula_c3_bound`) & Theorem B3 (`shared_formula_c4_half_bound`):**
   - `3 * affDegCodim F.eval 3 ≤ 2 * F.andSize`,
   - `2 * affDegCodim F.eval 4 ≤ F.andSize`,
   wired into Track 15's Ore-bound trace monomials for both prime `n ≥ 1024`
   (`2 * n ≤ F.andSize + 2 * k_n`, i.e., `L^AND(Tr(x^{2^{sqrt(n)+1}-1})) ≥ 2n - O(n^{3/4})`) and
   ALL integers `n ≥ C₀(M)` at constant degree (`(2 * M - 1) * n ≤ M * F.andSize + M * C₀(M)`).
6. **Theorem B4 (`shared_formula_dynamic_resimplification_super_two_n`):**
   Dynamic Re-Simplification Loop + Hold-Back Dichotomy + Two-Level Unfolding certifying
   - `40 * affDegCodim F.eval 607 ≤ 19 * F.andSize` (`L^AND ≥ (40/19) n - O(n^{3/4}) ≈ 2.1053 n`),
   - 4-stage bootstrap `200 * affDegCodim F.eval 34049 ≤ 91 * F.andSize`
     (`L^AND ≥ (200/91) n - O(n^{3/4}) ≈ 2.1978 n`).
-/

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre
  SuperThreeHalvesMC CutSinkAndReadOnce

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace QuarticTraceMC.AndXorCircuit

variable {K : Type*} [AddCommGroup K] [Module F2 K]

/-- The set of gates of multiplicative depth `≥ 2` in `C`. -/
def depthGeTwoGates {s : ℕ} (C : AndXorCircuit K s) : Finset (Fin s) :=
  C.depthGtGates 1

lemma depthGeTwoGates_eq_filter_not_isDepthOne {s : ℕ} (C : AndXorCircuit K s) :
    C.depthGeTwoGates = Finset.univ.filter (fun i : Fin s => ¬ C.IsDepthOne i) := by
  ext i
  simp only [depthGeTwoGates, depthGtGates, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpos := C.gateDepth_pos i
  have hiff := C.gateDepth_eq_one_iff i
  constructor <;> intro h
  · intro h1; have := hiff.mpr h1; omega
  · have hne : C.gateDepth i ≠ 1 := fun h1 => h (hiff.mp h1)
    omega

lemma isUpwardClosed_depthGtGates {s : ℕ} (C : AndXorCircuit K s) (L : ℕ) :
    C.IsUpwardClosed (C.depthGtGates L) := by
  intro j hj i hdep
  simp only [depthGtGates, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_trans hj (C.gateDepth_lt_of_dep hdep)

end QuarticTraceMC.AndXorCircuit

namespace SharedFormulaAndTwoCNF

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre
  SuperThreeHalvesMC CutSinkAndReadOnce

/-! ## Part A: Arbitrary-Depth 2-CNF Collapse, Quadratic Correlation & Direct Interface-Derivative Killing -/

section PartA_TwoCNFCollapse

variable {K : Type*} [AddCommGroup K] [Module F2 K]

private lemma f2_eq_of_add_eq_zero {x y : F2} (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [f2_add_self, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private lemma f2_quad_clause_iff (a b u v : F2) :
    (a + u + 1) * (b + v + 1) = 0 ↔ ¬ (a = u ∧ b = v) := by
  revert a b u v; decide

private lemma f2_quad_affine_of_clause_zero {a b u v : F2}
    (h : (a + u + 1) * (b + v + 1) = 0) :
    a * b = (v + 1) * a + (u + 1) * b + (u + 1) * (v + 1) := by
  revert a b u v h; decide

/-- Character map `χ : F2 → ℤ`, sending `0 ↦ 1` and `1 ↦ -1`. -/
def f2Chi (b : F2) : ℤ := if b = 0 then 1 else -1

lemma f2Chi_zero : f2Chi 0 = 1 := rfl
lemma f2Chi_one : f2Chi 1 = -1 := rfl

lemma abs_f2Chi (b : F2) : |f2Chi b| = 1 := by
  revert b; decide

lemma f2Chi_add (a b : F2) : f2Chi (a + b) = f2Chi a * f2Chi b := by
  fin_cases a <;> fin_cases b <;> decide

lemma f2Chi_eq_ite (a b : F2) :
    f2Chi (a + b) = if a = b then (1 : ℤ) else -1 := by
  fin_cases a <;> fin_cases b <;> decide

lemma f2Chi_sum {ι : Type*} (S : Finset ι) (f : ι → F2) :
    f2Chi (∑ i ∈ S, f i) = ∏ i ∈ S, f2Chi (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [f2Chi_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, f2Chi_add, ih]

lemma one_add_f2Chi_nonneg (b : F2) : (0 : ℤ) ≤ 1 + f2Chi b := by
  fin_cases b <;> decide

lemma prod_one_add_f2Chi_eq_sum_powerset {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (g : ι → F2) :
    ∏ i ∈ S, (1 + f2Chi (g i)) = ∑ T ∈ S.powerset, f2Chi (∑ i ∈ T, g i) := by
  have h := Finset.prod_one_add (f := fun i => f2Chi (g i)) (s := S)
  rw [h]
  refine Finset.sum_congr rfl fun T _ => (f2Chi_sum T g).symm

/-- **Prefix `(3/4)^t` Affine 2-CNF Collapse Lemma:**
For any `AndXorCircuit K s` and any prefix length `t ≤ s`, there exists a `t`-clause affine 2-CNF
variety `V` of size `4 ^ t * V.card ≥ 3 ^ t * 2 ^ (finrank F2 K)` on which every gate `i < t` is
strictly affine. -/
theorem prefix_three_fourths_twoCNF_affine_collapse [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) (t : ℕ) (ht : t ≤ s) :
    ∃ (ℓL ℓR : Fin t → (K →ₗ[F2] F2)) (cL cR : Fin t → F2)
      (aL : Fin t → (K →ₗ[F2] F2)) (aC : Fin t → F2),
      let V : Finset K :=
        Finset.univ.filter (fun x : K => ∀ i : Fin t, (ℓL i x + cL i) * (ℓR i x + cR i) = 0)
      3 ^ t * 2 ^ Module.finrank F2 K ≤ 4 ^ t * V.card ∧
      ∀ x ∈ V, ∀ i : Fin t, C.evalGate x ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩ = aL i x + aC i := by
  classical
  induction t with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_⟩
    · simp only [pow_zero, one_mul]
      have hcardK : Fintype.card K = 2 ^ Module.finrank F2 K := by
        rw [Module.card_eq_pow_finrank (K := F2), ZMod.card]
      simp [hcardK]
    · intro _ _ i; exact Fin.elim0 i
  | succ t ih =>
    have ht_le : t ≤ s := Nat.le_of_succ_le ht
    obtain ⟨ℓL, ℓR, cL, cR, aL, aC, hcard_t, haff_t⟩ := ih ht_le
    let Vt : Finset K :=
      Finset.univ.filter (fun x : K => ∀ i : Fin t, (ℓL i x + cL i) * (ℓR i x + cR i) = 0)
    change 3 ^ t * 2 ^ Module.finrank F2 K ≤ 4 ^ t * Vt.card at hcard_t
    change ∀ x ∈ Vt, ∀ i : Fin t,
      C.evalGate x ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le⟩ = aL i x + aC i at haff_t
    let it : Fin s := ⟨t, ht⟩
    let Lt : K →ₗ[F2] F2 :=
      C.Lx it + ∑ i : Fin t, C.Lp it ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le⟩ • aL i
    let ct : F2 :=
      C.Lc it + ∑ i : Fin t, C.Lp it ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le⟩ * aC i
    let Rt : K →ₗ[F2] F2 :=
      C.Rx it + ∑ i : Fin t, C.Rp it ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le⟩ • aL i
    let dt : F2 :=
      C.Rc it + ∑ i : Fin t, C.Rp it ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le⟩ * aC i
    have hL_eq : ∀ x ∈ Vt, C.evalL x it = Lt x + ct := by
      intro x hx
      unfold AndXorCircuit.evalL
      have hsum : (∑ j : Fin s, C.Lp it j * C.evalGate x j) =
          ∑ i : Fin t, C.Lp it ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le⟩ * (aL i x + aC i) := by
        have hfilt : (∑ j : Fin s, C.Lp it j * C.evalGate x j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < t), C.Lp it j * C.evalGate x j := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
          have hge : t ≤ j.val := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
          rw [C.hLp it j hge, zero_mul]
        rw [hfilt]
        refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
          (fun i _ => ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩)
          (fun j hj => ?_)
        have hlt : j.val < t := (Finset.mem_filter.mp hj).2
        have hj_eq : j = ⟨(⟨j.val, hlt⟩ : Fin t).val, Nat.lt_of_lt_of_le hlt ht_le⟩ := by
          ext; rfl
        conv_lhs => rw [hj_eq]
        rw [haff_t x hx ⟨j.val, hlt⟩]
      rw [hsum]
      simp only [Lt, ct, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    have hR_eq : ∀ x ∈ Vt, C.evalR x it = Rt x + dt := by
      intro x hx
      unfold AndXorCircuit.evalR
      have hsum : (∑ j : Fin s, C.Rp it j * C.evalGate x j) =
          ∑ i : Fin t, C.Rp it ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le⟩ * (aL i x + aC i) := by
        have hfilt : (∑ j : Fin s, C.Rp it j * C.evalGate x j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < t), C.Rp it j * C.evalGate x j := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
          have hge : t ≤ j.val := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
          rw [C.hRp it j hge, zero_mul]
        rw [hfilt]
        refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
          (fun i _ => ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩)
          (fun j hj => ?_)
        have hlt : j.val < t := (Finset.mem_filter.mp hj).2
        have hj_eq : j = ⟨(⟨j.val, hlt⟩ : Fin t).val, Nat.lt_of_lt_of_le hlt ht_le⟩ := by
          ext; rfl
        conv_lhs => rw [hj_eq]
        rw [haff_t x hx ⟨j.val, hlt⟩]
      rw [hsum]
      simp only [Rt, dt, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    -- Partition `Vt` into the 4 quadrants of `(Lt x + ct, Rt x + dt) ∈ F2 × F2`
    let Q : F2 × F2 → Finset K := fun p =>
      Vt.filter (fun x => Lt x + ct = p.1 ∧ Rt x + dt = p.2)
    have hsumQ : ∑ p : F2 × F2, (Q p).card = Vt.card := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := fun x => (Lt x + ct, Rt x + dt))
        (s := Vt) (t := (Finset.univ : Finset (F2 × F2))) (fun _ _ => Finset.mem_univ _)
      rw [hpart]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1; ext x; simp [Q, Prod.ext_iff]
    have hex_min : ∃ p : F2 × F2, 4 * (Q p).card ≤ Vt.card := by
      by_contra hall
      push Not at hall
      have hsum_gt : ∑ _p : F2 × F2, Vt.card < ∑ p : F2 × F2, 4 * (Q p).card :=
        Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (F2 × F2)))
          ⟨(0, 0), Finset.mem_univ _⟩ (fun p _ => hall p)
      rw [Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, hsumQ] at hsum_gt
      have hcard4 : Fintype.card (F2 × F2) = 4 := by decide
      rw [hcard4, smul_eq_mul] at hsum_gt
      omega
    obtain ⟨⟨uStar, vStar⟩, hQmin⟩ := hex_min
    let ℓL' : Fin (t + 1) → (K →ₗ[F2] F2) := Fin.snoc ℓL Lt
    let ℓR' : Fin (t + 1) → (K →ₗ[F2] F2) := Fin.snoc ℓR Rt
    let cL' : Fin (t + 1) → F2 := Fin.snoc cL (ct + uStar + 1)
    let cR' : Fin (t + 1) → F2 := Fin.snoc cR (dt + vStar + 1)
    let aL_new : K →ₗ[F2] F2 := (vStar + 1) • Lt + (uStar + 1) • Rt
    let aC_new : F2 := (vStar + 1) * ct + (uStar + 1) * dt + (uStar + 1) * (vStar + 1)
    let aL' : Fin (t + 1) → (K →ₗ[F2] F2) := Fin.snoc aL aL_new
    let aC' : Fin (t + 1) → F2 := Fin.snoc aC aC_new
    refine ⟨ℓL', ℓR', cL', cR', aL', aC', ?_, ?_⟩
    · let Vnext : Finset K :=
        Finset.univ.filter (fun x : K => ∀ i : Fin (t + 1), (ℓL' i x + cL' i) * (ℓR' i x + cR' i) = 0)
      have hVnext_eq : Vnext = Vt.filter (fun x => ¬ (Lt x + ct = uStar ∧ Rt x + dt = vStar)) := by
        ext x
        simp only [Vnext, Vt, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hall
          refine ⟨fun i => ?_, ?_⟩
          · have hi := hall i.castSucc
            simpa [ℓL', ℓR', cL', cR', Fin.snoc_castSucc] using hi
          · have hlast := hall (Fin.last t)
            simp only [ℓL', ℓR', cL', cR', Fin.snoc_last] at hlast
            have hassoc : (Lt x + (ct + uStar + 1)) * (Rt x + (dt + vStar + 1)) =
                ((Lt x + ct) + uStar + 1) * ((Rt x + dt) + vStar + 1) := by ring
            rw [hassoc] at hlast
            exact (f2_quad_clause_iff _ _ _ _).mp hlast
        · rintro ⟨hprev, hnot⟩ i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [ℓL', ℓR', cL', cR', Fin.snoc_last]
            have hassoc : (Lt x + (ct + uStar + 1)) * (Rt x + (dt + vStar + 1)) =
                ((Lt x + ct) + uStar + 1) * ((Rt x + dt) + vStar + 1) := by ring
            rw [hassoc]
            exact (f2_quad_clause_iff _ _ _ _).mpr hnot
          · simpa [ℓL', ℓR', cL', cR', Fin.snoc_castSucc] using hprev j
      have hsplit : (Q (uStar, vStar)).card + Vnext.card = Vt.card := by
        rw [hVnext_eq]
        exact card_filter_add_card_filter_not Vt (fun x => Lt x + ct = uStar ∧ Rt x + dt = vStar)
      have h34 : 3 * Vt.card ≤ 4 * Vnext.card := by omega
      calc 3 ^ (t + 1) * 2 ^ Module.finrank F2 K
          = 3 * (3 ^ t * 2 ^ Module.finrank F2 K) := by ring
        _ ≤ 3 * (4 ^ t * Vt.card) := Nat.mul_le_mul_left 3 hcard_t
        _ = 4 ^ t * (3 * Vt.card) := by ring
        _ ≤ 4 ^ t * (4 * Vnext.card) := Nat.mul_le_mul_left (4 ^ t) h34
        _ = 4 ^ (t + 1) * Vnext.card := by ring
    · intro x hx i
      have hx_all : ∀ j : Fin (t + 1), (ℓL' j x + cL' j) * (ℓR' j x + cR' j) = 0 :=
        (Finset.mem_filter.mp hx).2
      have hx_Vt : x ∈ Vt := Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun j => by
        simpa [ℓL', ℓR', cL', cR', Fin.snoc_castSucc] using hx_all j.castSucc⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [aL', aC', Fin.snoc_last, Fin.val_last]
        have hgate : C.evalGate x it = (Lt x + ct) * (Rt x + dt) := by
          rw [C.evalGate_eq, hL_eq x hx_Vt, hR_eq x hx_Vt]
        have hclause : ((Lt x + ct) + uStar + 1) * ((Rt x + dt) + vStar + 1) = 0 := by
          have hlast := hx_all (Fin.last t)
          simp only [ℓL', ℓR', cL', cR', Fin.snoc_last] at hlast
          have hassoc : ((Lt x + ct) + uStar + 1) * ((Rt x + dt) + vStar + 1) =
              (Lt x + (ct + uStar + 1)) * (Rt x + (dt + vStar + 1)) := by ring
          rw [hassoc]; exact hlast
        have haff := f2_quad_affine_of_clause_zero hclause
        change C.evalGate x it = aL_new x + aC_new
        rw [hgate, haff]
        simp only [aL_new, aC_new, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      · simp only [aL', aC', Fin.snoc_castSucc, Fin.val_castSucc]
        exact haff_t x hx_Vt j

/-- **Theorem 1 (Universal Arbitrary-Depth `(3/4)^s` Affine 2-CNF Collapse):**
For EVERY arbitrary-depth `AndXorCircuit` `C` of size `s` on `K` (`n = finrank F2 K`), there exists
an `s`-clause affine 2-CNF variety `V = {x : ∀ i : Fin s, (ℓL i x + cL i) * (ℓR i x + cR i) = 0}`
such that:
1. `3 ^ s * 2 ^ n ≤ 4 ^ s * V.card` (`|V| ≥ (3/4)^s · 2^n`), and
2. `C.eval` is **strictly affine** on `V` (`∃ L c, ∀ x ∈ V, C.eval x = L x + c`). -/
theorem universal_three_fourths_twoCNF_affine_collapse [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) :
    ∃ (ℓL ℓR : Fin s → (K →ₗ[F2] F2)) (cL cR : Fin s → F2) (L : K →ₗ[F2] F2) (c : F2),
      let V : Finset K :=
        Finset.univ.filter (fun x : K => ∀ i : Fin s, (ℓL i x + cL i) * (ℓR i x + cR i) = 0)
      3 ^ s * 2 ^ Module.finrank F2 K ≤ 4 ^ s * V.card ∧
      ∀ x ∈ V, C.eval x = L x + c := by
  classical
  obtain ⟨ℓL, ℓR, cL, cR, aL, aC, hcard, haff⟩ :=
    prefix_three_fourths_twoCNF_affine_collapse C s le_rfl
  let L : K →ₗ[F2] F2 := C.Ox + ∑ i : Fin s, C.Op i • aL i
  let c : F2 := C.Oc + ∑ i : Fin s, C.Op i * aC i
  refine ⟨ℓL, ℓR, cL, cR, L, c, hcard, fun x hx => ?_⟩
  unfold AndXorCircuit.eval
  have hsum : (∑ i : Fin s, C.Op i * C.evalGate x i) =
      ∑ i : Fin s, C.Op i * (aL i x + aC i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := haff x hx i
    simp only [Fin.eta] at hi
    rw [hi]
  rw [hsum]
  simp only [L, c, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

/-- **Sink-Skipping Quadratic Upgrade (`universal_sink_skipping_twoCNF_quadratic_collapse`):**
For EVERY arbitrary-depth `AndXorCircuit` `C` of size `s` and ANY sink set `S : Finset (Fin s)`
(`q = S.card`, `m = s - q`), there exists an `m`-clause affine 2-CNF variety `V` of density
`≥ (3/4)^m` (`3 ^ m * 2 ^ n ≤ 4 ^ m * V.card`) on which `C.eval` agrees with an explicit
degree-`≤ 2` polynomial (sum of `q` products of pairs of affine functionals plus an affine
functional). -/
theorem universal_sink_skipping_twoCNF_quadratic_collapse [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) (S : Finset (Fin s)) (hS : ∀ i ∈ S, C.IsSink i) :
    let m := s - S.card
    ∃ (ℓL ℓR : Fin m → (K →ₗ[F2] F2)) (cL cR : Fin m → F2)
      (L : K →ₗ[F2] F2) (c : F2)
      (pL pR : Fin S.card → (K →ₗ[F2] F2)) (pcL pcR : Fin S.card → F2),
      let V : Finset K :=
        Finset.univ.filter (fun x : K => ∀ i : Fin m, (ℓL i x + cL i) * (ℓR i x + cR i) = 0)
      3 ^ m * 2 ^ Module.finrank F2 K ≤ 4 ^ m * V.card ∧
      ∀ x ∈ V, C.eval x = L x + c + ∑ j : Fin S.card, (pL j x + pcL j) * (pR j x + pcR j) := by
  classical
  set q := S.card
  set m := s - q
  have hq_le : q ≤ s := le_trans (Finset.card_le_univ S) (by simp)
  have hmq : m + q = s := Nat.sub_add_cancel hq_le
  have hcard_compl : Sᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin]
  obtain ⟨e, htop, hmem⟩ := C.exists_reindex_downwardClosed Sᶜ (C.isDownwardClosed_compl_sinks S hS)
  let C' := C.reindex e htop
  have hsink' : ∀ i : Fin s, m ≤ i.val → C'.IsSink i := by
    intro i hi
    rw [C.reindex_isSink e htop]
    have hnot : ¬ (e (e.symm i)).val < Sᶜ.card := by
      simp only [Equiv.apply_symm_apply, hcard_compl]; omega
    have hnot_compl : e.symm i ∉ Sᶜ := fun h => hnot ((hmem (e.symm i)).mpr h)
    rw [Finset.mem_compl, not_not] at hnot_compl
    exact hS (e.symm i) hnot_compl
  obtain ⟨ℓL, ℓR, cL, cR, aL, aC, hcard, haff⟩ :=
    prefix_three_fourths_twoCNF_affine_collapse C' m (by omega)
  let V : Finset K :=
    Finset.univ.filter (fun x : K => ∀ i : Fin m, (ℓL i x + cL i) * (ℓR i x + cR i) = 0)
  let L : K →ₗ[F2] F2 :=
    C'.Ox + ∑ i : Fin m, C'.Op ⟨i.val, by omega⟩ • aL i
  let c : F2 :=
    C'.Oc + ∑ i : Fin m, C'.Op ⟨i.val, by omega⟩ * aC i
  let pL : Fin q → (K →ₗ[F2] F2) := fun j =>
    let jg : Fin s := ⟨m + j.val, by omega⟩
    C'.Op jg • (C'.Lx jg + ∑ i : Fin m, C'.Lp jg ⟨i.val, by omega⟩ • aL i)
  let pcL : Fin q → F2 := fun j =>
    let jg : Fin s := ⟨m + j.val, by omega⟩
    C'.Op jg * (C'.Lc jg + ∑ i : Fin m, C'.Lp jg ⟨i.val, by omega⟩ * aC i)
  let pR : Fin q → (K →ₗ[F2] F2) := fun j =>
    let jg : Fin s := ⟨m + j.val, by omega⟩
    C'.Rx jg + ∑ i : Fin m, C'.Rp jg ⟨i.val, by omega⟩ • aL i
  let pcR : Fin q → F2 := fun j =>
    let jg : Fin s := ⟨m + j.val, by omega⟩
    C'.Rc jg + ∑ i : Fin m, C'.Rp jg ⟨i.val, by omega⟩ * aC i
  refine ⟨ℓL, ℓR, cL, cR, L, c, pL, pR, pcL, pcR, hcard, fun x hx => ?_⟩
  rw [← C.reindex_eval e htop x]
  change C'.eval x = _
  unfold AndXorCircuit.eval
  -- Split `∑ k : Fin s` into `k < m` and `m ≤ k`
  have hsplit : (∑ k : Fin s, C'.Op k * C'.evalGate x k) =
      (∑ i : Fin m, C'.Op ⟨i.val, by omega⟩ * C'.evalGate x ⟨i.val, by omega⟩) +
      (∑ j : Fin q, C'.Op ⟨m + j.val, by omega⟩ * C'.evalGate x ⟨m + j.val, by omega⟩) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s))
      (fun k : Fin s => k.val < m) (fun k => C'.Op k * C'.evalGate x k)).symm
    rw [hpart]
    congr 1
    · refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
        (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.sum_bij (fun k hk => ⟨k.val - m, by
          have hge : m ≤ k.val := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ hEq => by
          have h1 : m ≤ k₁.val := Nat.le_of_not_lt (Finset.mem_filter.mp hk₁).2
          have h2 : m ≤ k₂.val := Nat.le_of_not_lt (Finset.mem_filter.mp hk₂).2
          have hv : k₁.val - m = k₂.val - m := congrArg Fin.val hEq
          ext; omega)
        (fun j _ => ⟨⟨m + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩)
        (fun k hk => by
          have hge : m ≤ k.val := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
          have hlt : m + (k.val - m) < s := by omega
          have hkeq : k = ⟨m + (k.val - m), hlt⟩ := by ext; dsimp; omega
          conv_lhs => rw [hkeq])
  have hlow : (∑ i : Fin m, C'.Op ⟨i.val, by omega⟩ * C'.evalGate x ⟨i.val, by omega⟩) =
      ∑ i : Fin m, C'.Op ⟨i.val, by omega⟩ * (aL i x + aC i) :=
    Finset.sum_congr rfl fun i _ => by rw [haff x hx i]
  have hhigh : ∀ j : Fin q,
      C'.Op ⟨m + j.val, by omega⟩ * C'.evalGate x ⟨m + j.val, by omega⟩ =
        (pL j x + pcL j) * (pR j x + pcR j) := by
    intro j
    let jg : Fin s := ⟨m + j.val, by omega⟩
    have hL_j : C'.evalL x jg =
        (C'.Lx jg x + ∑ i : Fin m, C'.Lp jg ⟨i.val, by omega⟩ * aL i x) +
        (C'.Lc jg + ∑ i : Fin m, C'.Lp jg ⟨i.val, by omega⟩ * aC i) := by
      unfold AndXorCircuit.evalL
      have hs : (∑ k : Fin s, C'.Lp jg k * C'.evalGate x k) =
          ∑ i : Fin m, C'.Lp jg ⟨i.val, by omega⟩ * (aL i x + aC i) := by
        have hfilt : (∑ k : Fin s, C'.Lp jg k * C'.evalGate x k) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin s => k.val < m), C'.Lp jg k * C'.evalGate x k := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
          have hge : m ≤ k.val := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
          rw [(hsink' k hge jg).1, zero_mul]
        rw [hfilt]
        refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ _ k₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
          (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩)
          (fun k hk => by
            have hlt : k.val < m := (Finset.mem_filter.mp hk).2
            have hkeq : k = ⟨(⟨k.val, hlt⟩ : Fin m).val, by omega⟩ := by ext; rfl
            conv_lhs => rw [hkeq]
            rw [haff x hx ⟨k.val, hlt⟩])
      rw [hs]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    have hR_j : C'.evalR x jg = pR j x + pcR j := by
      unfold AndXorCircuit.evalR
      have hs : (∑ k : Fin s, C'.Rp jg k * C'.evalGate x k) =
          ∑ i : Fin m, C'.Rp jg ⟨i.val, by omega⟩ * (aL i x + aC i) := by
        have hfilt : (∑ k : Fin s, C'.Rp jg k * C'.evalGate x k) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin s => k.val < m), C'.Rp jg k * C'.evalGate x k := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
          have hge : m ≤ k.val := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
          rw [(hsink' k hge jg).2, zero_mul]
        rw [hfilt]
        refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ _ k₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
          (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩)
          (fun k hk => by
            have hlt : k.val < m := (Finset.mem_filter.mp hk).2
            have hkeq : k = ⟨(⟨k.val, hlt⟩ : Fin m).val, by omega⟩ := by ext; rfl
            conv_lhs => rw [hkeq]
            rw [haff x hx ⟨k.val, hlt⟩])
      rw [hs]
      simp only [pR, pcR, jg, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    change C'.Op jg * C'.evalGate x jg = (pL j x + pcL j) * (pR j x + pcR j)
    rw [C'.evalGate_eq, hL_j, hR_j]
    have hpL : pL j x + pcL j =
        C'.Op jg * ((C'.Lx jg x + ∑ i : Fin m, C'.Lp jg ⟨i.val, by omega⟩ * aL i x) +
          (C'.Lc jg + ∑ i : Fin m, C'.Lp jg ⟨i.val, by omega⟩ * aC i)) := by
      simp only [pL, pcL, jg, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, smul_eq_mul]
      ring
    rw [hpL, mul_assoc]
  rw [hsplit, hlow]
  have hhigh_sum : (∑ j : Fin q, C'.Op ⟨m + j.val, by omega⟩ * C'.evalGate x ⟨m + j.val, by omega⟩) =
      ∑ j : Fin q, (pL j x + pcL j) * (pR j x + pcR j) :=
    Finset.sum_congr rfl fun j _ => hhigh j
  rw [hhigh_sum]
  simp only [L, c, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

private lemma pair_bent_sum_abs_le_two (α β : F2) :
    |∑ p : F2 × F2, f2Chi (p.1 * p.2 + α * p.1 + β * p.2)| ≤ 2 := by
  fin_cases α <;> fin_cases β <;> decide

private lemma pair_lin_sum_abs_le_four (α β : F2) :
    |∑ p : F2 × F2, f2Chi (α * p.1 + β * p.2)| ≤ 4 := by
  fin_cases α <;> fin_cases β <;> decide

/-- Disjoint-monomial `s`-gate circuit `g_i(x) = x_{2i} * x_{2i+1}` on `Fin (2 * s) → F2`. -/
def disjointMonomialCircuit (s : ℕ) : AndXorCircuit (Fin (2 * s) → F2) s where
  Lx i := LinearMap.proj ⟨2 * i.val, by omega⟩
  Lp _ _ := 0
  Lc _ := 0
  Rx i := LinearMap.proj ⟨2 * i.val + 1, by omega⟩
  Rp _ _ := 0
  Rc _ := 0
  Ox := 0
  Op _ := 1
  Oc := 0
  hLp _ _ _ := rfl
  hRp _ _ _ := rfl

lemma disjointMonomialCircuit_evalGate (s : ℕ) (x : Fin (2 * s) → F2) (i : Fin s) :
    (disjointMonomialCircuit s).evalGate x i =
      x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by
  rw [AndXorCircuit.evalGate_eq]
  simp [AndXorCircuit.evalL, AndXorCircuit.evalR, disjointMonomialCircuit]

private def pairVecEquiv (s : ℕ) : (Fin s → F2 × F2) ≃ (Fin (2 * s) → F2) where
  toFun v j :=
    if j.val % 2 = 0 then (v ⟨j.val / 2, by omega⟩).1 else (v ⟨j.val / 2, by omega⟩).2
  invFun x i := (x ⟨2 * i.val, by omega⟩, x ⟨2 * i.val + 1, by omega⟩)
  left_inv v := by
    funext i
    ext <;> simp [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
      show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega]
  right_inv x := by
    funext j
    by_cases h : j.val % 2 = 0
    · simp only [h, ↓reduceIte]
      congr 1; ext; dsimp; omega
    · simp only [h, ↓reduceIte]
      congr 1; ext; dsimp; omega

private lemma linearMap_fin_two_mul_expand (s : ℕ) (L : (Fin (2 * s) → F2) →ₗ[F2] F2)
    (v : Fin s → F2 × F2) :
    L (pairVecEquiv s v) =
      ∑ i : Fin s,
        (L (Pi.single ⟨2 * i.val, by omega⟩ 1) * (v i).1 +
         L (Pi.single ⟨2 * i.val + 1, by omega⟩ 1) * (v i).2) := by
  have hx : pairVecEquiv s v =
      ∑ i : Fin s,
        ((v i).1 • Pi.single (⟨2 * i.val, by omega⟩ : Fin (2 * s)) (1 : F2) +
         (v i).2 • Pi.single (⟨2 * i.val + 1, by omega⟩ : Fin (2 * s)) (1 : F2)) := by
    funext j
    rw [Finset.sum_apply]
    have hsplit :
        (∑ i : Fin s,
          (((v i).1 • Pi.single (M := fun _ : Fin (2 * s) => F2) ⟨2 * i.val, by omega⟩ (1 : F2) +
            (v i).2 • Pi.single (M := fun _ : Fin (2 * s) => F2) ⟨2 * i.val + 1, by omega⟩ (1 : F2)) :
            Fin (2 * s) → F2) j) =
        (∑ i : Fin s, if (⟨2 * i.val, by omega⟩ : Fin (2 * s)) = j then (v i).1 else 0) +
        (∑ i : Fin s, if (⟨2 * i.val + 1, by omega⟩ : Fin (2 * s)) = j then (v i).2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.single_apply, eq_comm]
    rw [hsplit]
    let i0 : Fin s := ⟨j.val / 2, by omega⟩
    by_cases heven : j.val % 2 = 0
    · have h1 : (∑ i : Fin s, if (⟨2 * i.val, by omega⟩ : Fin (2 * s)) = j then (v i).1 else 0) =
          (v i0).1 := by
        rw [Finset.sum_eq_single i0]
        · have heq : (⟨2 * i0.val, by omega⟩ : Fin (2 * s)) = j := by ext; dsimp [i0]; omega
          rw [if_pos heq]
        · intro i _ hne
          rw [if_neg]; intro heq
          apply hne; ext; have := congrArg Fin.val heq; dsimp [i0] at *; omega
        · intro h; exact absurd (Finset.mem_univ i0) h
      have h2 : (∑ i : Fin s, if (⟨2 * i.val + 1, by omega⟩ : Fin (2 * s)) = j then (v i).2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]; intro heq
        have := congrArg Fin.val heq; dsimp at this; omega
      rw [h1, h2, add_zero]
      simp [pairVecEquiv, heven, i0]
    · have h1 : (∑ i : Fin s, if (⟨2 * i.val, by omega⟩ : Fin (2 * s)) = j then (v i).1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]; intro heq
        have := congrArg Fin.val heq; dsimp at this; omega
      have h2 : (∑ i : Fin s, if (⟨2 * i.val + 1, by omega⟩ : Fin (2 * s)) = j then (v i).2 else 0) =
          (v i0).2 := by
        rw [Finset.sum_eq_single i0]
        · have heq : (⟨2 * i0.val + 1, by omega⟩ : Fin (2 * s)) = j := by ext; dsimp [i0]; omega
          rw [if_pos heq]
        · intro i _ hne
          rw [if_neg]; intro heq
          apply hne; ext; have := congrArg Fin.val heq; dsimp [i0] at *; omega
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [h1, h2, zero_add]
      simp [pairVecEquiv, heven, i0]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (v i).2]

/-- **Exact Optimality of `(3/4)^s` (`three_fourths_collapse_exact_optimal`):**
For the disjoint-monomial `s`-gate circuit `C = disjointMonomialCircuit s` on `Fin (2 * s) → F2`,
NO subset `A` of ANY kind on which all `s` gates agree with affine functions can have
`A.card > 3 ^ s` (i.e., `4 ^ s * A.card ≤ 3 ^ s * 2 ^ (2 * s)`), AND equality `A.card = 3 ^ s` is
attained on `{x : ∀ i, C.evalGate x i = 0}`. -/
theorem three_fourths_collapse_exact_optimal (s : ℕ) :
    (∀ (A : Finset (Fin (2 * s) → F2))
      (aL : Fin s → ((Fin (2 * s) → F2) →ₗ[F2] F2)) (aC : Fin s → F2),
      (∀ x ∈ A, ∀ i : Fin s, (disjointMonomialCircuit s).evalGate x i = aL i x + aC i) →
      A.card ≤ 3 ^ s ∧ 4 ^ s * A.card ≤ 3 ^ s * 2 ^ (2 * s)) ∧
    (Finset.univ.filter (fun x : Fin (2 * s) → F2 =>
      ∀ i : Fin s, (disjointMonomialCircuit s).evalGate x i = 0)).card = 3 ^ s := by
  classical
  constructor
  · intro A aL aC haff
    have hA_le_3s : A.card ≤ 3 ^ s := by
      -- Lower bound: `2 ^ s * A.card ≤ ∑ x, ∏ i, (1 + χ(g_i x + a_i x))`
      have hlow : ((2 ^ s : ℕ) : ℤ) * (A.card : ℤ) ≤
          ∑ x : Fin (2 * s) → F2,
            ∏ i : Fin s, (1 + f2Chi ((disjointMonomialCircuit s).evalGate x i + (aL i x + aC i))) := by
        have hA_eq : ((2 ^ s : ℕ) : ℤ) * (A.card : ℤ) =
            ∑ x ∈ A, ∏ i : Fin s,
              (1 + f2Chi ((disjointMonomialCircuit s).evalGate x i + (aL i x + aC i))) := by
          have hterm : ∀ x ∈ A,
              (∏ i : Fin s, (1 + f2Chi ((disjointMonomialCircuit s).evalGate x i + (aL i x + aC i)))) =
              ((2 ^ s : ℕ) : ℤ) := by
            intro x hx
            have h1 : ∀ i : Fin s,
                1 + f2Chi ((disjointMonomialCircuit s).evalGate x i + (aL i x + aC i)) = (2 : ℤ) := by
              intro i
              rw [haff x hx i, f2_add_self, f2Chi_zero]; norm_num
            simp_rw [h1]
            simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hA_eq]
        refine Finset.sum_le_univ_sum_of_nonneg fun x => ?_
        exact Finset.prod_nonneg fun i _ => one_add_f2Chi_nonneg _
      -- Expand product over `S ⊆ Fin s` and bound each subset's bent character sum
      have hexpand :
          (∑ x : Fin (2 * s) → F2,
            ∏ i : Fin s, (1 + f2Chi ((disjointMonomialCircuit s).evalGate x i + (aL i x + aC i)))) =
          ∑ S : Finset (Fin s), ∑ x : Fin (2 * s) → F2,
            f2Chi (∑ i ∈ S, ((disjointMonomialCircuit s).evalGate x i + (aL i x + aC i))) := by
        simp_rw [prod_one_add_f2Chi_eq_sum_powerset]
        rw [Finset.sum_comm]
        simp only [Finset.powerset_univ]
      have hterm_bound : ∀ S : Finset (Fin s),
          ∑ x : Fin (2 * s) → F2,
            f2Chi (∑ i ∈ S, ((disjointMonomialCircuit s).evalGate x i + (aL i x + aC i))) ≤
          ∏ i : Fin s, (if i ∈ S then (2 : ℤ) else 4) := by
        intro S
        let L_S : (Fin (2 * s) → F2) →ₗ[F2] F2 := ∑ i ∈ S, aL i
        let c_S : F2 := ∑ i ∈ S, aC i
        let α : Fin s → F2 := fun i => L_S (Pi.single ⟨2 * i.val, by omega⟩ 1)
        let β : Fin s → F2 := fun i => L_S (Pi.single ⟨2 * i.val + 1, by omega⟩ 1)
        have hsum_eq :
            (∑ x : Fin (2 * s) → F2,
              f2Chi (∑ i ∈ S, ((disjointMonomialCircuit s).evalGate x i + (aL i x + aC i)))) =
            f2Chi c_S * ∏ i : Fin s, ∑ p : F2 × F2,
              f2Chi ((if i ∈ S then p.1 * p.2 else 0) + α i * p.1 + β i * p.2) := by
          rw [← (pairVecEquiv s).sum_comp]
          have hval : ∀ v : Fin s → F2 × F2,
              f2Chi (∑ i ∈ S, ((disjointMonomialCircuit s).evalGate (pairVecEquiv s v) i +
                (aL i (pairVecEquiv s v) + aC i))) =
              f2Chi c_S * ∏ i : Fin s,
                f2Chi ((if i ∈ S then (v i).1 * (v i).2 else 0) + α i * (v i).1 + β i * (v i).2) := by
            intro v
            rw [← f2Chi_sum, ← f2Chi_add]
            congr 1
            have hg : ∀ i : Fin s,
                (disjointMonomialCircuit s).evalGate (pairVecEquiv s v) i = (v i).1 * (v i).2 := by
              intro i
              rw [disjointMonomialCircuit_evalGate]
              have h1 : pairVecEquiv s v ⟨2 * i.val, by omega⟩ = (v i).1 := by
                have := (pairVecEquiv s).left_inv v
                exact congrArg (fun f => (f i).1) this
              have h2 : pairVecEquiv s v ⟨2 * i.val + 1, by omega⟩ = (v i).2 := by
                have := (pairVecEquiv s).left_inv v
                exact congrArg (fun f => (f i).2) this
              rw [h1, h2]
            simp_rw [hg]
            have hL : ∑ i ∈ S, aL i (pairVecEquiv s v) =
                ∑ i : Fin s, (α i * (v i).1 + β i * (v i).2) := by
              have h1 : (∑ i ∈ S, aL i (pairVecEquiv s v)) = L_S (pairVecEquiv s v) := by
                simp [L_S]
              rw [h1, linearMap_fin_two_mul_expand]
            have hS_prod : ∑ i ∈ S, (v i).1 * (v i).2 =
                ∑ i : Fin s, if i ∈ S then (v i).1 * (v i).2 else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
            calc ∑ i ∈ S, ((v i).1 * (v i).2 + (aL i (pairVecEquiv s v) + aC i))
                = (∑ i ∈ S, (v i).1 * (v i).2) + (∑ i ∈ S, aL i (pairVecEquiv s v)) + c_S := by
                  simp_rw [Finset.sum_add_distrib, c_S]; ring
              _ = c_S + ((∑ i : Fin s, if i ∈ S then (v i).1 * (v i).2 else 0) +
                  ∑ i : Fin s, (α i * (v i).1 + β i * (v i).2)) := by rw [hS_prod, hL]; ring
              _ = c_S + ∑ i : Fin s,
                  ((if i ∈ S then (v i).1 * (v i).2 else 0) + α i * (v i).1 + β i * (v i).2) := by
                  rw [← Finset.sum_add_distrib]
                  congr 1; refine Finset.sum_congr rfl fun i _ => by ring
          simp_rw [hval, ← Finset.mul_sum]
          congr 1
          exact (Fintype.prod_sum (fun i (p : F2 × F2) =>
            f2Chi ((if i ∈ S then p.1 * p.2 else 0) + α i * p.1 + β i * p.2))).symm
        rw [hsum_eq]
        calc f2Chi c_S * ∏ i : Fin s, ∑ p : F2 × F2,
              f2Chi ((if i ∈ S then p.1 * p.2 else 0) + α i * p.1 + β i * p.2)
            ≤ |f2Chi c_S * ∏ i : Fin s, ∑ p : F2 × F2,
              f2Chi ((if i ∈ S then p.1 * p.2 else 0) + α i * p.1 + β i * p.2)| := le_abs_self _
          _ = |f2Chi c_S| * ∏ i : Fin s, |∑ p : F2 × F2,
              f2Chi ((if i ∈ S then p.1 * p.2 else 0) + α i * p.1 + β i * p.2)| := by
              rw [abs_mul, Finset.abs_prod]
          _ = ∏ i : Fin s, |∑ p : F2 × F2,
              f2Chi ((if i ∈ S then p.1 * p.2 else 0) + α i * p.1 + β i * p.2)| := by
              rw [abs_f2Chi c_S, one_mul]
          _ ≤ ∏ i : Fin s, (if i ∈ S then (2 : ℤ) else 4) := by
              refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
              by_cases hi : i ∈ S
              · simp only [hi, ↓reduceIte]
                exact pair_bent_sum_abs_le_two (α i) (β i)
              · simp only [hi, ↓reduceIte, zero_add]
                exact pair_lin_sum_abs_le_four (α i) (β i)
      have hup : ∑ S : Finset (Fin s), ∏ i : Fin s, (if i ∈ S then (2 : ℤ) else 4) = (6 : ℤ) ^ s := by
        have h := Finset.prod_add (f := fun _ : Fin s => (2 : ℤ)) (g := fun _ : Fin s => (4 : ℤ))
          (s := (Finset.univ : Finset (Fin s)))
        have h6 : (∏ _i : Fin s, ((2 : ℤ) + 4)) = (6 : ℤ) ^ s := by
          norm_num
        rw [← h6, h]
        simp only [Finset.powerset_univ]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin s))
          (fun i => i ∈ S) (fun i => if i ∈ S then (2 : ℤ) else 4)).symm
        rw [hsplit]
        have hf1 : Finset.univ.filter (fun i : Fin s => i ∈ S) = S := by ext i; simp
        have hf2 : Finset.univ.filter (fun i : Fin s => i ∉ S) = Finset.univ \ S := by ext i; simp
        rw [hf1, hf2]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => by simp [hi]
        · refine Finset.prod_congr rfl fun i hi => by
            have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
            simp [hni]
      have hchain : ((2 ^ s : ℕ) : ℤ) * (A.card : ℤ) ≤ (6 : ℤ) ^ s :=
        le_trans hlow (by rw [hexpand, ← hup]; exact Finset.sum_le_sum fun S _ => hterm_bound S)
      have h6_eq : (6 : ℤ) ^ s = ((2 ^ s : ℕ) : ℤ) * ((3 ^ s : ℕ) : ℤ) := by
        push_cast; rw [← mul_pow]; norm_num
      rw [h6_eq] at hchain
      have h2pos : (0 : ℤ) < ((2 ^ s : ℕ) : ℤ) := by positivity
      have hle_int : (A.card : ℤ) ≤ ((3 ^ s : ℕ) : ℤ) := le_of_mul_le_mul_left hchain h2pos
      exact_mod_cast hle_int
    refine ⟨hA_le_3s, ?_⟩
    have h42 : 2 ^ (2 * s) = 4 ^ s := by rw [pow_mul]; norm_num
    rw [h42, mul_comm (3 ^ s)]
    exact Nat.mul_le_mul_left (4 ^ s) hA_le_3s
  · -- Exact attainment: `|{x : ∀ i, x_{2i} * x_{2i+1} = 0}| = 3 ^ s`
    let goodPair : Finset (F2 × F2) := Finset.univ.filter (fun p : F2 × F2 => p.1 * p.2 = 0)
    have hgood_card : goodPair.card = 3 := by decide
    have hbij :
        (Finset.univ.filter (fun x : Fin (2 * s) → F2 =>
          ∀ i : Fin s, (disjointMonomialCircuit s).evalGate x i = 0)).card =
        (Fintype.piFinset (fun _ : Fin s => goodPair)).card := by
      refine Finset.card_bij (fun x _ => (pairVecEquiv s).symm x) ?_ ?_ ?_
      · intro x hx
        rw [Fintype.mem_piFinset]
        intro i
        have hi := (Finset.mem_filter.mp hx).2 i
        rw [disjointMonomialCircuit_evalGate] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      · intro x₁ _ x₂ _ hEq; exact (pairVecEquiv s).symm.injective hEq
      · intro v hv
        rw [Fintype.mem_piFinset] at hv
        refine ⟨pairVecEquiv s v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩,
          (pairVecEquiv s).symm_apply_apply v⟩
        rw [disjointMonomialCircuit_evalGate]
        have h1 : pairVecEquiv s v ⟨2 * i.val, by omega⟩ = (v i).1 :=
          congrArg (fun f => (f i).1) ((pairVecEquiv s).left_inv v)
        have h2 : pairVecEquiv s v ⟨2 * i.val + 1, by omega⟩ = (v i).2 :=
          congrArg (fun f => (f i).2) ((pairVecEquiv s).left_inv v)
        rw [h1, h2]
        exact (Finset.mem_filter.mp (hv i)).2
    rw [hbij, Fintype.card_piFinset]
    simp [hgood_card]

end PartA_TwoCNFCollapse

section PartA_QuadraticCorrelation

variable {K : Type*} [AddCommGroup K] [Module F2 K]

private lemma isSumOfAffineProducts_two_of_pair (L₁ L₂ : K →ₗ[F2] F2) (c₁ c₂ : F2) :
    IsSumOfAffineProducts 2 (fun x : K => (L₁ x + c₁) * (L₂ x + c₂)) := by
  have h1 : IsSumOfAffineProducts 1 (fun x : K => L₁ x + c₁) :=
    IsSumOfAffineProducts.of_affine le_rfl L₁ c₁
  have h2 : IsSumOfAffineProducts 1 (fun x : K => L₂ x + c₂) :=
    IsSumOfAffineProducts.of_affine le_rfl L₂ c₂
  simpa using h1.mul h2

/-- **Theorem 2 (Universal Sink-Skipping Quadratic Correlation Lower Bound):**
For EVERY arbitrary-depth `AndXorCircuit` `C` of size `s` on `K` (`n = finrank F2 K`) and ANY sink
set `S : Finset (Fin s)` (`q = S.card`), there exists an explicit degree-`≤ 2` polynomial
`Q : K → F2` (`IsSumOfAffineProducts 2 Q`) — given explicitly as an affine functional plus a sum of
products of pairs of affine functionals — such that:

  `3 ^ (s - S.card) * 2 ^ n ≤ 4 ^ (s - S.card) * Int.natAbs (∑ x : K, if C.eval x = Q x then (1 : ℤ) else -1)`

(i.e. `corr_2(C) ≥ (3 / 4) ^ (s - q)`!). -/
theorem universal_sink_skipping_quadratic_correlation [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) (S : Finset (Fin s)) (hS : ∀ i ∈ S, C.IsSink i) :
    ∃ Q : K → F2,
      IsSumOfAffineProducts 2 Q ∧
      3 ^ (s - S.card) * 2 ^ Module.finrank F2 K ≤
        4 ^ (s - S.card) *
          Int.natAbs (∑ x : K, if C.eval x = Q x then (1 : ℤ) else -1) := by
  classical
  set m := s - S.card
  obtain ⟨ℓL, ℓR, cL, cR, L_out, c_out, pL, pR, pcL, pcR, hcard, hquad⟩ :=
    universal_sink_skipping_twoCNF_quadratic_collapse C S hS
  let Qclause : Fin m → K → F2 := fun i x => (ℓL i x + cL i) * (ℓR i x + cR i)
  let Qout : K → F2 := fun x =>
    L_out x + c_out + ∑ j : Fin S.card, (pL j x + pcL j) * (pR j x + pcR j)
  let V : Finset K := Finset.univ.filter (fun x : K => ∀ i : Fin m, Qclause i x = 0)
  change 3 ^ m * 2 ^ Module.finrank F2 K ≤ 4 ^ m * V.card at hcard
  change ∀ x ∈ V, C.eval x = Qout x at hquad
  -- Exact indicator identity: `χ(C + Qout) * ∏_i (1 + χ(Q_i)) = 2^m · 1_V`
  have hind : ∀ x : K,
      f2Chi (C.eval x + Qout x) * ∏ i : Fin m, (1 + f2Chi (Qclause i x)) =
        if x ∈ V then ((2 ^ m : ℕ) : ℤ) else 0 := by
    intro x
    by_cases hx : x ∈ V
    · simp only [hx, ↓reduceIte]
      have h0 : C.eval x + Qout x = 0 := by rw [hquad x hx, f2_add_self]
      rw [h0, f2Chi_zero, one_mul]
      have hfac : ∀ i : Fin m, 1 + f2Chi (Qclause i x) = (2 : ℤ) := by
        intro i
        rw [(Finset.mem_filter.mp hx).2 i, f2Chi_zero]; norm_num
      simp_rw [hfac]; simp
    · simp only [hx, ↓reduceIte]
      have hex : ∃ i : Fin m, Qclause i x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall⟩)
      rcases hex with ⟨i0, hi0⟩
      have hi1 : Qclause i0 x = 1 := (f2_eq_zero_or_one _).resolve_left hi0
      have hzero : 1 + f2Chi (Qclause i0 x) = 0 := by rw [hi1, f2Chi_one]; norm_num
      have hprod0 : ∏ i : Fin m, (1 + f2Chi (Qclause i x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) hzero
      rw [hprod0, mul_zero]
  -- Sum over `x : K` and expand `∏_i (1 + χ(Q_i)) = ∑_{T ⊆ Fin m} χ(∑_{i ∈ T} Q_i)`
  have hsum_eq :
      ((2 ^ m : ℕ) : ℤ) * (V.card : ℤ) =
        ∑ T : Finset (Fin m), ∑ x : K,
          f2Chi (C.eval x + (Qout x + ∑ i ∈ T, Qclause i x)) := by
    have h1 : ((2 ^ m : ℕ) : ℤ) * (V.card : ℤ) =
        ∑ x : K, (if x ∈ V then ((2 ^ m : ℕ) : ℤ) else 0) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1]
    simp_rw [← hind, prod_one_add_f2Chi_eq_sum_powerset, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← f2Chi_add, add_assoc]
  -- Pigeonhole over the `2^m` subsets `T : Finset (Fin m)`
  have hex_T : ∃ T : Finset (Fin m),
      (V.card : ℤ) ≤ ∑ x : K, f2Chi (C.eval x + (Qout x + ∑ i ∈ T, Qclause i x)) := by
    by_contra hall
    push Not at hall
    have hlt :
        ∑ T : Finset (Fin m), ∑ x : K, f2Chi (C.eval x + (Qout x + ∑ i ∈ T, Qclause i x)) <
        ∑ _T : Finset (Fin m), (V.card : ℤ) :=
      Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Finset (Fin m))))
        ⟨∅, Finset.mem_univ _⟩ (fun T _ => hall T)
    rw [← hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul] at hlt
    omega
  obtain ⟨TStar, hTStar⟩ := hex_T
  let Q : K → F2 := fun x => Qout x + ∑ i ∈ TStar, Qclause i x
  have hQ_deg : IsSumOfAffineProducts 2 Q := by
    have h1 : IsSumOfAffineProducts 2 (fun x : K => L_out x + c_out) :=
      IsSumOfAffineProducts.of_affine (by norm_num) L_out c_out
    have h2 : IsSumOfAffineProducts 2 (fun x : K => ∑ j : Fin S.card, (pL j x + pcL j) * (pR j x + pcR j)) :=
      IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ =>
        isSumOfAffineProducts_two_of_pair (pL j) (pR j) (pcL j) (pcR j)
    have h3 : IsSumOfAffineProducts 2 (fun x : K => ∑ i ∈ TStar, Qclause i x) :=
      IsSumOfAffineProducts.finset_sum TStar _ fun i _ =>
        isSumOfAffineProducts_two_of_pair (ℓL i) (ℓR i) (cL i) (cR i)
    exact (h1.add h2).add h3
  have hV_le_abs : V.card ≤ Int.natAbs (∑ x : K, if C.eval x = Q x then (1 : ℤ) else -1) := by
    have heq_sum : (∑ x : K, f2Chi (C.eval x + Q x)) =
        ∑ x : K, if C.eval x = Q x then (1 : ℤ) else -1 :=
      Finset.sum_congr rfl fun x _ => f2Chi_eq_ite (C.eval x) (Q x)
    rw [heq_sum] at hTStar
    have hle_abs : (V.card : ℤ) ≤ |(∑ x : K, if C.eval x = Q x then (1 : ℤ) else -1)| :=
      le_trans hTStar (le_abs_self _)
    rw [← Int.natCast_natAbs] at hle_abs
    exact_mod_cast hle_abs
  refine ⟨Q, hQ_deg, le_trans hcard (Nat.mul_le_mul_left (4 ^ m) hV_le_abs)⟩

end PartA_QuadraticCorrelation

section PartA_DirectInterfaceDerivativeKilling

variable {K : Type*} [AddCommGroup K] [Module F2 K]

/-- **Theorem 3 (Direct Interface-Derivative Killing — Zero Depth, Zero Sink, Zero `O(log n)` Loss!):**
For EVERY arbitrary-depth `AndXorCircuit` `C` of size `s` computing `IsDirectionalDisperser f k` and
EVERY upward-closed gate set `B : Finset (Fin s)`, setting `A := Finset.univ \ B` and
`A_below := A \ C.cutSinks A`:

  `Module.finrank F2 K ≤ A_below.card + 2 * B.card + k`

(equivalently `s ≥ n - |B| + |C.cutSinks A| - k`, with ZERO `O(log n)` loss and NO constraint on
`|B|` or `k`!). -/
theorem direct_interface_derivative_killing [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k : ℕ}
    (B : Finset (Fin s)) (hB : C.IsUpwardClosed B)
    (hf : IsDirectionalDisperser f k) (hcomp : ∀ x : K, C.eval x = f x) :
    let A := Finset.univ \ B
    let A_below := A \ C.cutSinks A
    Module.finrank F2 K ≤ A_below.card + 2 * B.card + k := by
  classical
  dsimp only
  set n := Module.finrank F2 K
  set A : Finset (Fin s) := Finset.univ \ B
  set Q_A : Finset (Fin s) := C.cutSinks A
  set A_below : Finset (Fin s) := A \ Q_A
  set r := B.card
  set t := A.card
  -- If `n ≤ 2 * r`, the inequality holds trivially!
  by_cases h2r : n ≤ 2 * r
  · omega
  push Not at h2r
  by_contra hlt
  push Not at hlt
  have hA_down : C.IsDownwardClosed A :=
    (C.isUpwardClosed_iff_sdiff_isDownwardClosed B).mp hB
  have htr : t + r = s := by
    have hdisj : Disjoint A B := Finset.sdiff_disjoint
    have hunion : A ∪ B = Finset.univ := by ext i; simp [A]
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  -- Step 1: Topological reindexing placing `A` at `{0, ..., t - 1}` and `B` at `{t, ..., s - 1}`.
  obtain ⟨e₁, htop₁, hmem₁⟩ := C.exists_reindex_downwardClosed A hA_down
  let C₁ := C.reindex e₁ htop₁
  have hC₁_eval : ∀ x : K, C₁.eval x = f x := fun x => by
    rw [C.reindex_eval e₁ htop₁]; exact hcomp x
  -- Interface map `T : K → (Fin r → F2 × F2)` for top `r` gates `{t, ..., s - 1}`.
  let Ufun : Fin r → K → F2 := fun j x =>
    C₁.Lx ⟨t + j.val, by omega⟩ x +
    (∑ i : Fin s, if i.val < t then C₁.Lp ⟨t + j.val, by omega⟩ i * C₁.evalGate x i else 0) +
    C₁.Lc ⟨t + j.val, by omega⟩
  let Wfun : Fin r → K → F2 := fun j x =>
    C₁.Rx ⟨t + j.val, by omega⟩ x +
    (∑ i : Fin s, if i.val < t then C₁.Rp ⟨t + j.val, by omega⟩ i * C₁.evalGate x i else 0) +
    C₁.Rc ⟨t + j.val, by omega⟩
  let T : K → (Fin r → F2 × F2) := fun x j => (Ufun j x, Wfun j x)
  have hcard_lt : Fintype.card (Fin r → F2 × F2) < Fintype.card K := by
    have hcardK : Fintype.card K = 2 ^ n := by
      rw [Module.card_eq_pow_finrank (K := F2), ZMod.card]
    have hcardCod : Fintype.card (Fin r → F2 × F2) = 2 ^ (2 * r) := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      rw [← pow_two, ← pow_mul]
    rw [hcardCod, hcardK]
    exact Nat.pow_lt_pow_right (by norm_num) h2r
  obtain ⟨a, b_pt, hab, hTab⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard_lt
  let h : K := b_pt - a
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab_eq : a + h = b_pt := add_sub_cancel a b_pt
  -- Step 2: Reindex `A_below'` in `C₁` and apply `two_point_affine_restriction` ONLY to `A_below'`.
  let A' : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => i.val < t)
  have hA'_mem : ∀ i : Fin s, i ∈ A' ↔ e₁.symm i ∈ A := fun i => by
    simp only [A', Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [Equiv.apply_symm_apply] using hmem₁ (e₁.symm i)
  have hA'_down : C₁.IsDownwardClosed A' := by
    intro i hi j hdep
    rw [hA'_mem] at hi ⊢
    exact hA_down (e₁.symm i) hi (e₁.symm j) hdep
  let Q_A' : Finset (Fin s) := Q_A.map e₁.toEmbedding
  have hQ_A'_sub : Q_A' ⊆ C₁.cutSinks A' := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨i0, hi0, rfl⟩
    rcases Finset.mem_filter.mp hi0 with ⟨hi0A, hsink0⟩
    refine Finset.mem_filter.mpr ⟨(hA'_mem (e₁ i0)).mpr (by simpa using hi0A), fun j hj => ?_⟩
    have hjA : e₁.symm j ∈ A := (hA'_mem j).mp hj
    simpa [C₁, AndXorCircuit.reindex] using hsink0 (e₁.symm j) hjA
  have hQ_A'_sub_A' : Q_A' ⊆ A' := Finset.Subset.trans hQ_A'_sub (C₁.cutSinks_subset A')
  let A_below' : Finset (Fin s) := A' \ Q_A'
  have hA_below'_down : C₁.IsDownwardClosed A_below' :=
    C₁.cutSinks_sdiff_isDownwardClosed hA'_down hQ_A'_sub
  have hA_below'_card : A_below'.card = A_below.card := by
    refine Finset.card_bij (fun i _ => e₁.symm i) ?_ (fun _ _ _ _ hEq => e₁.symm.injective hEq) ?_
    · intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hiA', hiQ'⟩
      refine Finset.mem_sdiff.mpr ⟨(hA'_mem i).mp hiA', fun hQ => hiQ' ?_⟩
      exact Finset.mem_map.mpr ⟨e₁.symm i, hQ, by simp⟩
    · intro i0 hi0
      rcases Finset.mem_sdiff.mp hi0 with ⟨hi0A, hi0Q⟩
      refine ⟨e₁ i0, Finset.mem_sdiff.mpr ⟨(hA'_mem (e₁ i0)).mpr (by simpa using hi0A), fun hQ' => ?_⟩,
        by simp⟩
      rcases Finset.mem_map.mp hQ' with ⟨j0, hj0, hEq⟩
      exact hi0Q (e₁.injective hEq ▸ hj0)
  obtain ⟨e₂, htop₂, hmem₂⟩ := C₁.exists_reindex_downwardClosed A_below' hA_below'_down
  let C₂ := C₁.reindex e₂ htop₂
  have hm_le : A_below'.card ≤ s := le_trans (Finset.card_le_univ _) (by simp)
  obtain ⟨W₀, hhW₀, hdimW₀, haff₂⟩ := C₂.two_point_affine_restriction A_below'.card hm_le a b_pt
  have haff_ex : ∀ i : Fin s, ∃ (L : W₀ →ₗ[F2] F2) (c : F2),
      i ∈ A_below' → ∀ w : W₀, C₁.evalGate (a + w.val) i = L w + c := fun i => by
    by_cases hi : i ∈ A_below'
    · obtain ⟨L, c, hL⟩ := haff₂ (e₂ i) ((hmem₂ i).mpr hi)
      refine ⟨L, c, fun _ w => ?_⟩
      have hre := C₁.reindex_evalGate e₂ htop₂ (a + w.val) (e₂ i)
      simp only [Equiv.symm_apply_apply] at hre
      rw [← hre]
      exact hL w
    · exact ⟨0, 0, fun h' => absurd h' hi⟩
  choose Laff caff hLaff using haff_ex
  -- Step 3: Every gate `i ∈ Q_A'` reads ONLY `x` and `A_below'`, so `D_h g_i|_{a + W₀}` is affine
  -- with linear part `δ i : W₀ →ₗ[F2] F2` satisfying `δ i ⟨h, hhW₀⟩ = 0`!
  let h₀ : W₀ := ⟨h, hhW₀⟩
  let φL_q : Fin s → (W₀ →ₗ[F2] F2) := fun i =>
    C₁.Lx i ∘ₗ W₀.subtype + ∑ j : Fin s, (if j ∈ A_below' then C₁.Lp i j else 0) • Laff j
  let cL_q : Fin s → F2 := fun i =>
    C₁.Lx i a + (∑ j : Fin s, if j ∈ A_below' then C₁.Lp i j * caff j else 0) + C₁.Lc i
  let φR_q : Fin s → (W₀ →ₗ[F2] F2) := fun i =>
    C₁.Rx i ∘ₗ W₀.subtype + ∑ j : Fin s, (if j ∈ A_below' then C₁.Rp i j else 0) • Laff j
  let cR_q : Fin s → F2 := fun i =>
    C₁.Rx i a + (∑ j : Fin s, if j ∈ A_below' then C₁.Rp i j * caff j else 0) + C₁.Rc i
  let δ : Fin s → (W₀ →ₗ[F2] F2) := fun i =>
    (φL_q i h₀) • φR_q i + (φR_q i h₀) • φL_q i
  have hδ_h0 : ∀ i : Fin s, δ i h₀ = 0 := fun i => by
    simp only [δ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [mul_comm (φR_q i h₀), f2_add_self]
  have hQ_deriv : ∀ i ∈ Q_A', ∀ w : W₀,
      C₁.evalGate (a + w.val + h) i + C₁.evalGate (a + w.val) i =
        δ i w + (C₁.evalGate b_pt i + C₁.evalGate a i) := by
    intro i hi w
    have hi_sink : i ∈ C₁.cutSinks A' := hQ_A'_sub hi
    have hi_A' : i ∈ A' := (Finset.mem_filter.mp hi_sink).1
    have hdep_below : ∀ j : Fin s, (C₁.Lp i j ≠ 0 ∨ C₁.Rp i j ≠ 0) → j ∈ A_below' := by
      intro j hdep
      have hjA' : j ∈ A' := hA'_down i hi_A' j hdep
      refine Finset.mem_sdiff.mpr ⟨hjA', fun hjQ => ?_⟩
      have hj_sink := (Finset.mem_filter.mp (hQ_A'_sub hjQ)).2 i hi_A'
      rcases hdep with hL | hR
      · exact hL hj_sink.1
      · exact hR hj_sink.2
    have hL_aff : ∀ u : W₀, C₁.evalL (a + u.val) i = φL_q i u + cL_q i := fun u => by
      unfold AndXorCircuit.evalL
      rw [map_add]
      have hsum :
          (∑ j : Fin s, C₁.Lp i j * C₁.evalGate (a + u.val) j) =
          (∑ j : Fin s, (if j ∈ A_below' then C₁.Lp i j else 0) * Laff j u) +
          (∑ j : Fin s, if j ∈ A_below' then C₁.Lp i j * caff j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ A_below'
        · simp only [hj, ↓reduceIte]; rw [hLaff j hj u]; ring
        · have hlp0 : C₁.Lp i j = 0 := by
            by_contra hne; exact hj (hdep_below j (Or.inl hne))
          simp [hj, hlp0]
      rw [hsum]
      simp only [φL_q, cL_q, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hR_aff : ∀ u : W₀, C₁.evalR (a + u.val) i = φR_q i u + cR_q i := fun u => by
      unfold AndXorCircuit.evalR
      rw [map_add]
      have hsum :
          (∑ j : Fin s, C₁.Rp i j * C₁.evalGate (a + u.val) j) =
          (∑ j : Fin s, (if j ∈ A_below' then C₁.Rp i j else 0) * Laff j u) +
          (∑ j : Fin s, if j ∈ A_below' then C₁.Rp i j * caff j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ A_below'
        · simp only [hj, ↓reduceIte]; rw [hLaff j hj u]; ring
        · have hrp0 : C₁.Rp i j = 0 := by
            by_contra hne; exact hj (hdep_below j (Or.inr hne))
          simp [hj, hrp0]
      rw [hsum]
      simp only [φR_q, cR_q, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hwh : a + w.val + h = a + (w + h₀).val := by simp [h₀, add_assoc]
    have ha0 : C₁.evalGate a i = cL_q i * cR_q i := by
      have hL0 := hL_aff 0; have hR0 := hR_aff 0
      simp only [ZeroMemClass.coe_zero, add_zero, map_zero, zero_add] at hL0 hR0
      rw [C₁.evalGate_eq, hL0, hR0]
    have hb0 : C₁.evalGate b_pt i = (φL_q i h₀ + cL_q i) * (φR_q i h₀ + cR_q i) := by
      have hLb := hL_aff h₀; have hRb := hR_aff h₀
      change C₁.evalL (a + h) i = _ at hLb
      change C₁.evalR (a + h) i = _ at hRb
      rw [hab_eq] at hLb hRb
      rw [C₁.evalGate_eq, hLb, hRb]
    rw [C₁.evalGate_eq, C₁.evalGate_eq, hwh, hL_aff (w + h₀), hR_aff (w + h₀),
      hL_aff w, hR_aff w, map_add, map_add, ha0, hb0]
    simp only [δ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have h2eq0 : ∀ z : F2, z + z = 0 := f2_add_self
    have hgoal :
        (φL_q i w + φL_q i h₀ + cL_q i) * (φR_q i w + φR_q i h₀ + cR_q i) +
          (φL_q i w + cL_q i) * (φR_q i w + cR_q i) =
        (φL_q i h₀ * φR_q i w + φR_q i h₀ * φL_q i w) +
          ((φL_q i h₀ + cL_q i) * (φR_q i h₀ + cR_q i) + cL_q i * cR_q i) := by
      have hdiff :
          ((φL_q i w + φL_q i h₀ + cL_q i) * (φR_q i w + φR_q i h₀ + cR_q i) +
            (φL_q i w + cL_q i) * (φR_q i w + cR_q i)) +
          ((φL_q i h₀ * φR_q i w + φR_q i h₀ * φL_q i w) +
            ((φL_q i h₀ + cL_q i) * (φR_q i h₀ + cR_q i) + cL_q i * cR_q i)) = 0 := by
        have hring :
            ((φL_q i w + φL_q i h₀ + cL_q i) * (φR_q i w + φR_q i h₀ + cR_q i) +
              (φL_q i w + cL_q i) * (φR_q i w + cR_q i)) +
            ((φL_q i h₀ * φR_q i w + φR_q i h₀ * φL_q i w) +
              ((φL_q i h₀ + cL_q i) * (φR_q i h₀ + cR_q i) + cL_q i * cR_q i)) =
            (φL_q i w * φR_q i w + φL_q i w * φR_q i w) +
            (φL_q i w * φR_q i h₀ + φL_q i w * φR_q i h₀) +
            (φL_q i w * cR_q i + φL_q i w * cR_q i) +
            (φL_q i h₀ * φR_q i w + φL_q i h₀ * φR_q i w) +
            (φL_q i h₀ * φR_q i h₀ + φL_q i h₀ * φR_q i h₀) +
            (φL_q i h₀ * cR_q i + φL_q i h₀ * cR_q i) +
            (cL_q i * φR_q i w + cL_q i * φR_q i w) +
            (cL_q i * φR_q i h₀ + cL_q i * φR_q i h₀) +
            (cL_q i * cR_q i + cL_q i * cR_q i) +
            (cL_q i * cR_q i + cL_q i * cR_q i) := by ring
        rw [hring]
        simp only [h2eq0]
      exact f2_eq_of_add_eq_zero hdiff
    exact hgoal
  -- Step 4: Interface derivatives `ψU j, ψW j` and output derivative `ψ_out`, ALL vanishing at `h₀`!
  let ψU : Fin r → (W₀ →ₗ[F2] F2) := fun j =>
    ∑ i ∈ Q_A', C₁.Lp ⟨t + j.val, by omega⟩ i • δ i
  let ψW : Fin r → (W₀ →ₗ[F2] F2) := fun j =>
    ∑ i ∈ Q_A', C₁.Rp ⟨t + j.val, by omega⟩ i • δ i
  let ψ_out : W₀ →ₗ[F2] F2 := ∑ i ∈ Q_A', C₁.Op i • δ i
  have hψU_h0 : ∀ j : Fin r, ψU j h₀ = 0 := fun j => by
    simp only [ψU, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hδ_h0, mul_zero,
      Finset.sum_const_zero]
  have hψW_h0 : ∀ j : Fin r, ψW j h₀ = 0 := fun j => by
    simp only [ψW, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hδ_h0, mul_zero,
      Finset.sum_const_zero]
  have hψout_h0 : ψ_out h₀ = 0 := by
    simp only [ψ_out, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hδ_h0, mul_zero,
      Finset.sum_const_zero]
  -- Exact directional derivatives of `Ufun j` and `Wfun j` on `a + W₀`:
  have hU_deriv : ∀ (j : Fin r) (w : W₀),
      Ufun j (a + w.val + h) + Ufun j (a + w.val) = ψU j w := by
    intro j w
    let jg : Fin s := ⟨t + j.val, by omega⟩
    have hTab_U : Ufun j b_pt + Ufun j a = 0 := by
      have hEq : Ufun j a = Ufun j b_pt := congrArg (fun p => (p j).1) hTab
      rw [hEq, f2_add_self]
    have hsplit_u : ∀ x : K,
        (∑ i : Fin s, if i.val < t then C₁.Lp jg i * C₁.evalGate x i else 0) =
        (∑ i ∈ A_below', C₁.Lp jg i * C₁.evalGate x i) +
        (∑ i ∈ Q_A', C₁.Lp jg i * C₁.evalGate x i) := by
      intro x
      have hdisj : Disjoint A_below' Q_A' := Finset.sdiff_disjoint
      have hunion : A_below' ∪ Q_A' = A' := Finset.sdiff_union_of_subset hQ_A'_sub_A'
      rw [← Finset.sum_union hdisj, hunion]
      rw [Finset.sum_filter]
    have hA_below_diff : ∀ i ∈ A_below',
        C₁.evalGate (a + w.val + h) i + C₁.evalGate (a + w.val) i =
        C₁.evalGate b_pt i + C₁.evalGate a i := by
      intro i hi
      have hwh : a + w.val + h = a + (w + h₀).val := by simp [h₀, add_assoc]
      have ha0 : C₁.evalGate a i = caff i := by have := hLaff i hi 0; simpa using this
      have hb0 : C₁.evalGate b_pt i = Laff i h₀ + caff i := by
        have := hLaff i hi h₀; change C₁.evalGate (a + h) i = _ at this; rwa [hab_eq] at this
      rw [hwh, hLaff i hi (w + h₀), hLaff i hi w, map_add, ha0, hb0]
      have h2 := f2_add_self (Laff i w)
      have hc2 := f2_add_self (caff i)
      calc Laff i w + Laff i h₀ + caff i + (Laff i w + caff i)
          = (Laff i w + Laff i w) + Laff i h₀ + (caff i + caff i) := by ring
        _ = Laff i h₀ := by rw [h2, hc2]; ring
        _ = Laff i h₀ + (caff i + caff i) := by rw [hc2, add_zero]
        _ = Laff i h₀ + caff i + caff i := by ring
    have hdiff_eq :
        (Ufun j (a + w.val + h) + Ufun j (a + w.val)) + (Ufun j b_pt + Ufun j a) = ψU j w := by
      dsimp only [Ufun]
      change (C₁.Lx jg (a + w.val + h) + _ + C₁.Lc jg + (C₁.Lx jg (a + w.val) + _ + C₁.Lc jg)) +
        (C₁.Lx jg b_pt + _ + C₁.Lc jg + (C₁.Lx jg a + _ + C₁.Lc jg)) = ψU j w
      rw [hsplit_u, hsplit_u, hsplit_u, hsplit_u]
      have hLx : (C₁.Lx jg (a + w.val + h) + C₁.Lx jg (a + w.val)) +
          (C₁.Lx jg b_pt + C₁.Lx jg a) = 0 := by
        rw [← hab_eq]
        simp only [map_add]
        have h1 := f2_add_self (C₁.Lx jg a)
        have h2 := f2_add_self (C₁.Lx jg w.val)
        have h3 := f2_add_self (C₁.Lx jg h)
        calc (C₁.Lx jg a + C₁.Lx jg w.val + C₁.Lx jg h + (C₁.Lx jg a + C₁.Lx jg w.val)) +
            (C₁.Lx jg a + C₁.Lx jg h + C₁.Lx jg a)
            = (C₁.Lx jg a + C₁.Lx jg a) + (C₁.Lx jg a + C₁.Lx jg a) +
              (C₁.Lx jg w.val + C₁.Lx jg w.val) + (C₁.Lx jg h + C₁.Lx jg h) := by ring
          _ = 0 := by rw [h1, h2, h3]; ring
      have hAb :
          ((∑ i ∈ A_below', C₁.Lp jg i * C₁.evalGate (a + w.val + h) i) +
           (∑ i ∈ A_below', C₁.Lp jg i * C₁.evalGate (a + w.val) i)) +
          ((∑ i ∈ A_below', C₁.Lp jg i * C₁.evalGate b_pt i) +
           (∑ i ∈ A_below', C₁.Lp jg i * C₁.evalGate a i)) = 0 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hmul : C₁.Lp jg i * C₁.evalGate (a + w.val + h) i +
            C₁.Lp jg i * C₁.evalGate (a + w.val) i +
            (C₁.Lp jg i * C₁.evalGate b_pt i + C₁.Lp jg i * C₁.evalGate a i) =
            C₁.Lp jg i * ((C₁.evalGate (a + w.val + h) i + C₁.evalGate (a + w.val) i) +
              (C₁.evalGate b_pt i + C₁.evalGate a i)) := by ring
        rw [hmul, hA_below_diff i hi, f2_add_self, mul_zero]
      have hQa :
          ((∑ i ∈ Q_A', C₁.Lp jg i * C₁.evalGate (a + w.val + h) i) +
           (∑ i ∈ Q_A', C₁.Lp jg i * C₁.evalGate (a + w.val) i)) +
          ((∑ i ∈ Q_A', C₁.Lp jg i * C₁.evalGate b_pt i) +
           (∑ i ∈ Q_A', C₁.Lp jg i * C₁.evalGate a i)) = ψU j w := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        simp only [ψU, jg, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hmul : C₁.Lp jg i * C₁.evalGate (a + w.val + h) i +
            C₁.Lp jg i * C₁.evalGate (a + w.val) i +
            (C₁.Lp jg i * C₁.evalGate b_pt i + C₁.Lp jg i * C₁.evalGate a i) =
            C₁.Lp jg i * ((C₁.evalGate (a + w.val + h) i + C₁.evalGate (a + w.val) i) +
              (C₁.evalGate b_pt i + C₁.evalGate a i)) := by ring
        rw [hmul, hQ_deriv i hi w, add_assoc, f2_add_self, add_zero]
      have hLc : (C₁.Lc jg + C₁.Lc jg) + (C₁.Lc jg + C₁.Lc jg) = 0 := by
        simp only [f2_add_self, add_zero]
      calc _ = ((C₁.Lx jg (a + w.val + h) + C₁.Lx jg (a + w.val)) + (C₁.Lx jg b_pt + C₁.Lx jg a)) +
            (((∑ i ∈ A_below', C₁.Lp jg i * C₁.evalGate (a + w.val + h) i) +
              (∑ i ∈ A_below', C₁.Lp jg i * C₁.evalGate (a + w.val) i)) +
             ((∑ i ∈ A_below', C₁.Lp jg i * C₁.evalGate b_pt i) +
              (∑ i ∈ A_below', C₁.Lp jg i * C₁.evalGate a i))) +
            (((∑ i ∈ Q_A', C₁.Lp jg i * C₁.evalGate (a + w.val + h) i) +
              (∑ i ∈ Q_A', C₁.Lp jg i * C₁.evalGate (a + w.val) i)) +
             ((∑ i ∈ Q_A', C₁.Lp jg i * C₁.evalGate b_pt i) +
              (∑ i ∈ Q_A', C₁.Lp jg i * C₁.evalGate a i))) +
            ((C₁.Lc jg + C₁.Lc jg) + (C₁.Lc jg + C₁.Lc jg)) := by ring
        _ = 0 + 0 + ψU j w + 0 := by rw [hLx, hAb, hQa, hLc]
        _ = ψU j w := by ring
    rw [hTab_U, add_zero] at hdiff_eq
    exact hdiff_eq
  have hW_deriv : ∀ (j : Fin r) (w : W₀),
      Wfun j (a + w.val + h) + Wfun j (a + w.val) = ψW j w := by
    intro j w
    let jg : Fin s := ⟨t + j.val, by omega⟩
    have hTab_W : Wfun j b_pt + Wfun j a = 0 := by
      have hEq : Wfun j a = Wfun j b_pt := congrArg (fun p => (p j).2) hTab
      rw [hEq, f2_add_self]
    have hsplit_w : ∀ x : K,
        (∑ i : Fin s, if i.val < t then C₁.Rp jg i * C₁.evalGate x i else 0) =
        (∑ i ∈ A_below', C₁.Rp jg i * C₁.evalGate x i) +
        (∑ i ∈ Q_A', C₁.Rp jg i * C₁.evalGate x i) := by
      intro x
      have hdisj : Disjoint A_below' Q_A' := Finset.sdiff_disjoint
      have hunion : A_below' ∪ Q_A' = A' := Finset.sdiff_union_of_subset hQ_A'_sub_A'
      rw [← Finset.sum_union hdisj, hunion, Finset.sum_filter]
    have hA_below_diff : ∀ i ∈ A_below',
        C₁.evalGate (a + w.val + h) i + C₁.evalGate (a + w.val) i =
        C₁.evalGate b_pt i + C₁.evalGate a i := by
      intro i hi
      have hwh : a + w.val + h = a + (w + h₀).val := by simp [h₀, add_assoc]
      have ha0 : C₁.evalGate a i = caff i := by have := hLaff i hi 0; simpa using this
      have hb0 : C₁.evalGate b_pt i = Laff i h₀ + caff i := by
        have := hLaff i hi h₀; change C₁.evalGate (a + h) i = _ at this; rwa [hab_eq] at this
      rw [hwh, hLaff i hi (w + h₀), hLaff i hi w, map_add, ha0, hb0]
      have h2 := f2_add_self (Laff i w)
      have hc2 := f2_add_self (caff i)
      calc Laff i w + Laff i h₀ + caff i + (Laff i w + caff i)
          = (Laff i w + Laff i w) + Laff i h₀ + (caff i + caff i) := by ring
        _ = Laff i h₀ := by rw [h2, hc2]; ring
        _ = Laff i h₀ + (caff i + caff i) := by rw [hc2, add_zero]
        _ = Laff i h₀ + caff i + caff i := by ring
    have hdiff_eq :
        (Wfun j (a + w.val + h) + Wfun j (a + w.val)) + (Wfun j b_pt + Wfun j a) = ψW j w := by
      dsimp only [Wfun]
      change (C₁.Rx jg (a + w.val + h) + _ + C₁.Rc jg + (C₁.Rx jg (a + w.val) + _ + C₁.Rc jg)) +
        (C₁.Rx jg b_pt + _ + C₁.Rc jg + (C₁.Rx jg a + _ + C₁.Rc jg)) = ψW j w
      rw [hsplit_w, hsplit_w, hsplit_w, hsplit_w]
      have hRx : (C₁.Rx jg (a + w.val + h) + C₁.Rx jg (a + w.val)) +
          (C₁.Rx jg b_pt + C₁.Rx jg a) = 0 := by
        rw [← hab_eq]
        simp only [map_add]
        have h1 := f2_add_self (C₁.Rx jg a)
        have h2 := f2_add_self (C₁.Rx jg w.val)
        have h3 := f2_add_self (C₁.Rx jg h)
        calc (C₁.Rx jg a + C₁.Rx jg w.val + C₁.Rx jg h + (C₁.Rx jg a + C₁.Rx jg w.val)) +
            (C₁.Rx jg a + C₁.Rx jg h + C₁.Rx jg a)
            = (C₁.Rx jg a + C₁.Rx jg a) + (C₁.Rx jg a + C₁.Rx jg a) +
              (C₁.Rx jg w.val + C₁.Rx jg w.val) + (C₁.Rx jg h + C₁.Rx jg h) := by ring
          _ = 0 := by rw [h1, h2, h3]; ring
      have hAb :
          ((∑ i ∈ A_below', C₁.Rp jg i * C₁.evalGate (a + w.val + h) i) +
           (∑ i ∈ A_below', C₁.Rp jg i * C₁.evalGate (a + w.val) i)) +
          ((∑ i ∈ A_below', C₁.Rp jg i * C₁.evalGate b_pt i) +
           (∑ i ∈ A_below', C₁.Rp jg i * C₁.evalGate a i)) = 0 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hmul : C₁.Rp jg i * C₁.evalGate (a + w.val + h) i +
            C₁.Rp jg i * C₁.evalGate (a + w.val) i +
            (C₁.Rp jg i * C₁.evalGate b_pt i + C₁.Rp jg i * C₁.evalGate a i) =
            C₁.Rp jg i * ((C₁.evalGate (a + w.val + h) i + C₁.evalGate (a + w.val) i) +
              (C₁.evalGate b_pt i + C₁.evalGate a i)) := by ring
        rw [hmul, hA_below_diff i hi, f2_add_self, mul_zero]
      have hQa :
          ((∑ i ∈ Q_A', C₁.Rp jg i * C₁.evalGate (a + w.val + h) i) +
           (∑ i ∈ Q_A', C₁.Rp jg i * C₁.evalGate (a + w.val) i)) +
          ((∑ i ∈ Q_A', C₁.Rp jg i * C₁.evalGate b_pt i) +
           (∑ i ∈ Q_A', C₁.Rp jg i * C₁.evalGate a i)) = ψW j w := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        simp only [ψW, jg, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hmul : C₁.Rp jg i * C₁.evalGate (a + w.val + h) i +
            C₁.Rp jg i * C₁.evalGate (a + w.val) i +
            (C₁.Rp jg i * C₁.evalGate b_pt i + C₁.Rp jg i * C₁.evalGate a i) =
            C₁.Rp jg i * ((C₁.evalGate (a + w.val + h) i + C₁.evalGate (a + w.val) i) +
              (C₁.evalGate b_pt i + C₁.evalGate a i)) := by ring
        rw [hmul, hQ_deriv i hi w, add_assoc, f2_add_self, add_zero]
      have hRc : (C₁.Rc jg + C₁.Rc jg) + (C₁.Rc jg + C₁.Rc jg) = 0 := by
        simp only [f2_add_self, add_zero]
      calc _ = ((C₁.Rx jg (a + w.val + h) + C₁.Rx jg (a + w.val)) + (C₁.Rx jg b_pt + C₁.Rx jg a)) +
            (((∑ i ∈ A_below', C₁.Rp jg i * C₁.evalGate (a + w.val + h) i) +
              (∑ i ∈ A_below', C₁.Rp jg i * C₁.evalGate (a + w.val) i)) +
             ((∑ i ∈ A_below', C₁.Rp jg i * C₁.evalGate b_pt i) +
              (∑ i ∈ A_below', C₁.Rp jg i * C₁.evalGate a i))) +
            (((∑ i ∈ Q_A', C₁.Rp jg i * C₁.evalGate (a + w.val + h) i) +
              (∑ i ∈ Q_A', C₁.Rp jg i * C₁.evalGate (a + w.val) i)) +
             ((∑ i ∈ Q_A', C₁.Rp jg i * C₁.evalGate b_pt i) +
              (∑ i ∈ Q_A', C₁.Rp jg i * C₁.evalGate a i))) +
            ((C₁.Rc jg + C₁.Rc jg) + (C₁.Rc jg + C₁.Rc jg)) := by ring
        _ = 0 + 0 + ψW j w + 0 := by rw [hRx, hAb, hQa, hRc]
        _ = ψW j w := by ring
    rw [hTab_W, add_zero] at hdiff_eq
    exact hdiff_eq
  -- Step 5: Intersect all `2 * r + 1` kernels inside `W₀` (preserving `h₀`!) and contradict `hf`.
  let W_pair : Submodule F2 W₀ :=
    (Finset.univ : Finset (Fin r)).inf (fun j => LinearMap.ker (ψU j) ⊓ LinearMap.ker (ψW j))
  let W_sub : Submodule F2 W₀ := W_pair ⊓ LinearMap.ker ψ_out
  have hh0_sub : h₀ ∈ W_sub := by
    refine ⟨(mem_finset_inf_pair_ker_iff Finset.univ ψU ψW h₀).mpr (fun j _ =>
      ⟨hψU_h0 j, hψW_h0 j⟩), hψout_h0⟩
  have hdim_sub : Module.finrank F2 W₀ ≤ Module.finrank F2 W_sub + (2 * r + 1) := by
    have h1 := finrank_finset_inf_pair_ker_add_two_card_ge (Finset.univ : Finset (Fin r)) ψU ψW
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change Module.finrank F2 W₀ ≤ Module.finrank F2 W_pair + 2 * r at h1
    have h2 := finrank_inf_ker_add_one_ge W_pair ψ_out
    change Module.finrank F2 W_pair ≤ Module.finrank F2 W_sub + 1 at h2
    omega
  let W : Submodule F2 K := W_sub.map W₀.subtype
  have hhW : h ∈ W := ⟨h₀, hh0_sub, rfl⟩
  have hdimW : k ≤ Module.finrank F2 W := by
    have hmap : Module.finrank F2 W = Module.finrank F2 W_sub :=
      Submodule.finrank_map_subtype_eq W₀ W_sub
    rw [hA_below'_card] at hdimW₀
    change n ≤ Module.finrank F2 W₀ + A_below.card at hdimW₀
    change A_below.card + 2 * r + k < n at hlt
    omega
  -- On `a + W`, every interface wire `Ufun j, Wfun j` is `+h`-invariant, hence EVERY gate in `B'` (`≥ t`) is `+h`-invariant!
  have hB_inv : ∀ (w₀ : W₀), w₀ ∈ W_sub → ∀ i : Fin s, t ≤ i.val →
      C₁.evalGate (a + w₀.val + h) i = C₁.evalGate (a + w₀.val) i := by
    intro w₀ hw₀ i hi
    induction hk : i.val using Nat.strong_induction_on generalizing i with
    | h idx ih =>
      let j : Fin r := ⟨i.val - t, by omega⟩
      have hj_eq : (⟨t + j.val, by omega⟩ : Fin s) = i := by ext; dsimp [j]; omega
      have hU0 : ψU j w₀ = 0 := ((mem_finset_inf_pair_ker_iff Finset.univ ψU ψW w₀).mp hw₀.1 j
        (Finset.mem_univ j)).1
      have hW0 : ψW j w₀ = 0 := ((mem_finset_inf_pair_ker_iff Finset.univ ψU ψW w₀).mp hw₀.1 j
        (Finset.mem_univ j)).2
      have hUeq : Ufun j (a + w₀.val + h) = Ufun j (a + w₀.val) :=
        f2_eq_of_add_eq_zero (by rw [hU_deriv j w₀, hU0])
      have hWeq : Wfun j (a + w₀.val + h) = Wfun j (a + w₀.val) :=
        f2_eq_of_add_eq_zero (by rw [hW_deriv j w₀, hW0])
      have hLeq : C₁.evalL (a + w₀.val + h) i = C₁.evalL (a + w₀.val) i := by
        have hdecomp : ∀ x : K, C₁.evalL x i = Ufun j x +
            ∑ g : Fin s, if ¬ g.val < t then C₁.Lp i g * C₁.evalGate x g else 0 := by
          intro x
          dsimp only [AndXorCircuit.evalL, Ufun]
          rw [hj_eq]
          have hsum_sp : (∑ g : Fin s, C₁.Lp i g * C₁.evalGate x g) =
              (∑ g : Fin s, if g.val < t then C₁.Lp i g * C₁.evalGate x g else 0) +
              (∑ g : Fin s, if ¬ g.val < t then C₁.Lp i g * C₁.evalGate x g else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g _ => by by_cases hlt' : g.val < t <;> simp [hlt']
          rw [hsum_sp]; ring
        rw [hdecomp, hdecomp, hUeq]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hg : g.val < t
        · simp [hg]
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          by_cases hgi : g.val < i.val
          · rw [ih g.val (hk ▸ hgi) g (Nat.le_of_not_lt hg) rfl]
          · rw [C₁.hLp i g (Nat.le_of_not_lt hgi), zero_mul, zero_mul]
      have hReq : C₁.evalR (a + w₀.val + h) i = C₁.evalR (a + w₀.val) i := by
        have hdecomp : ∀ x : K, C₁.evalR x i = Wfun j x +
            ∑ g : Fin s, if ¬ g.val < t then C₁.Rp i g * C₁.evalGate x g else 0 := by
          intro x
          dsimp only [AndXorCircuit.evalR, Wfun]
          rw [hj_eq]
          have hsum_sp : (∑ g : Fin s, C₁.Rp i g * C₁.evalGate x g) =
              (∑ g : Fin s, if g.val < t then C₁.Rp i g * C₁.evalGate x g else 0) +
              (∑ g : Fin s, if ¬ g.val < t then C₁.Rp i g * C₁.evalGate x g else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g _ => by by_cases hlt' : g.val < t <;> simp [hlt']
          rw [hsum_sp]; ring
        rw [hdecomp, hdecomp, hWeq]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hg : g.val < t
        · simp [hg]
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          by_cases hgi : g.val < i.val
          · rw [ih g.val (hk ▸ hgi) g (Nat.le_of_not_lt hg) rfl]
          · rw [C₁.hRp i g (Nat.le_of_not_lt hgi), zero_mul, zero_mul]
      rw [C₁.evalGate_eq, C₁.evalGate_eq, hLeq, hReq]
  -- Hence `D_h f|_{a + W}` is CONSTANT, contradicting `hf`!
  let c_out : F2 :=
    C₁.Ox h +
    (∑ i ∈ A_below', C₁.Op i * Laff i h₀) +
    (∑ i ∈ Q_A', C₁.Op i * (C₁.evalGate b_pt i + C₁.evalGate a i))
  refine hf a W h hdimW hhW hh_ne ⟨c_out, fun w => ?_⟩
  rcases w.2 with ⟨w₀, hw₀, hweq⟩
  change w₀.val = w.val at hweq
  rw [← hweq, ← hC₁_eval, ← hC₁_eval]
  unfold AndXorCircuit.eval
  have hOx : C₁.Ox (a + w₀.val + h) + C₁.Ox (a + w₀.val) = C₁.Ox h := by
    rw [map_add, add_comm (C₁.Ox (a + w₀.val)), add_assoc, f2_add_self, add_zero]
  have hsum_diff :
      (∑ i : Fin s, C₁.Op i * C₁.evalGate (a + w₀.val + h) i) +
      (∑ i : Fin s, C₁.Op i * C₁.evalGate (a + w₀.val) i) =
      (∑ i ∈ A_below', C₁.Op i * Laff i h₀) +
      (∑ i ∈ Q_A', C₁.Op i * (C₁.evalGate b_pt i + C₁.evalGate a i)) := by
    rw [← Finset.sum_add_distrib]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s))
      (fun i : Fin s => i.val < t)
      (fun i => C₁.Op i * C₁.evalGate (a + w₀.val + h) i +
        C₁.Op i * C₁.evalGate (a + w₀.val) i)).symm
    rw [hpart]
    have hhi0 : ∑ i ∈ Finset.univ.filter (fun i : Fin s => ¬ i.val < t),
        (C₁.Op i * C₁.evalGate (a + w₀.val + h) i + C₁.Op i * C₁.evalGate (a + w₀.val) i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hge : t ≤ i.val := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
      rw [hB_inv w₀ hw₀ i hge, f2_add_self]
    rw [hhi0, add_zero]
    have hdisj : Disjoint A_below' Q_A' := Finset.sdiff_disjoint
    have hunion : A_below' ∪ Q_A' = A' := Finset.sdiff_union_of_subset hQ_A'_sub_A'
    change ∑ i ∈ A', _ = _
    rw [← hunion, Finset.sum_union hdisj]
    have hAb_sum :
        ∑ i ∈ A_below', (C₁.Op i * C₁.evalGate (a + w₀.val + h) i +
          C₁.Op i * C₁.evalGate (a + w₀.val) i) =
        ∑ i ∈ A_below', C₁.Op i * Laff i h₀ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hwh : a + w₀.val + h = a + (w₀ + h₀).val := by simp [h₀, add_assoc]
      rw [hwh, hLaff i hi (w₀ + h₀), hLaff i hi w₀, map_add]
      have h1 := f2_add_self (Laff i w₀)
      have h2 := f2_add_self (caff i)
      calc C₁.Op i * (Laff i w₀ + Laff i h₀ + caff i) + C₁.Op i * (Laff i w₀ + caff i)
          = C₁.Op i * ((Laff i w₀ + Laff i w₀) + Laff i h₀ + (caff i + caff i)) := by ring
        _ = C₁.Op i * Laff i h₀ := by rw [h1, h2]; ring
    have hQa_sum :
        ∑ i ∈ Q_A', (C₁.Op i * C₁.evalGate (a + w₀.val + h) i +
          C₁.Op i * C₁.evalGate (a + w₀.val) i) =
        ∑ i ∈ Q_A', C₁.Op i * (C₁.evalGate b_pt i + C₁.evalGate a i) := by
      have hψ0 : ψ_out w₀ = 0 := hw₀.2
      have hrew :
          ∑ i ∈ Q_A', (C₁.Op i * C₁.evalGate (a + w₀.val + h) i +
            C₁.Op i * C₁.evalGate (a + w₀.val) i) =
          ψ_out w₀ + ∑ i ∈ Q_A', C₁.Op i * (C₁.evalGate b_pt i + C₁.evalGate a i) := by
        simp only [ψ_out, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hm : C₁.Op i * C₁.evalGate (a + w₀.val + h) i +
            C₁.Op i * C₁.evalGate (a + w₀.val) i =
            C₁.Op i * (C₁.evalGate (a + w₀.val + h) i + C₁.evalGate (a + w₀.val) i) := by ring
        rw [hm, hQ_deriv i hi w₀]; ring
      rw [hrew, hψ0, zero_add]
    rw [hAb_sum, hQa_sum]
  have hOc : C₁.Oc + C₁.Oc = 0 := f2_add_self C₁.Oc
  calc C₁.Ox (a + w₀.val + h) + (∑ i : Fin s, C₁.Op i * C₁.evalGate (a + w₀.val + h) i) + C₁.Oc +
        (C₁.Ox (a + w₀.val) + (∑ i : Fin s, C₁.Op i * C₁.evalGate (a + w₀.val) i) + C₁.Oc)
      = (C₁.Ox (a + w₀.val + h) + C₁.Ox (a + w₀.val)) +
        ((∑ i : Fin s, C₁.Op i * C₁.evalGate (a + w₀.val + h) i) +
         (∑ i : Fin s, C₁.Op i * C₁.evalGate (a + w₀.val) i)) + (C₁.Oc + C₁.Oc) := by ring
    _ = C₁.Ox h + ((∑ i ∈ A_below', C₁.Op i * Laff i h₀) +
        (∑ i ∈ Q_A', C₁.Op i * (C₁.evalGate b_pt i + C₁.evalGate a i))) + 0 := by
        rw [hOx, hsum_diff, hOc]
    _ = c_out := by dsimp only [c_out]; ring

/-- **Universal Layer-Skipping Law (`universal_layer_skipping_law`):**
For EVERY arbitrary-depth `AndXorCircuit` `C` computing `IsDirectionalDisperser f k` and EVERY
canonical layer `L ≥ 1`, skipping the entire `L`-th layer of arbitrary width gives:

  `Module.finrank F2 K ≤ (C.depthLeGates (L - 1)).card + 2 * (C.depthGtGates L).card + k`. -/
theorem universal_layer_skipping_law [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k : ℕ}
    (L : ℕ) (hL : 1 ≤ L)
    (hf : IsDirectionalDisperser f k) (hcomp : ∀ x : K, C.eval x = f x) :
    Module.finrank F2 K ≤ (C.depthLeGates (L - 1)).card + 2 * (C.depthGtGates L).card + k := by
  classical
  have hmain := direct_interface_derivative_killing C (C.depthGtGates L)
    (C.isUpwardClosed_depthGtGates L) hf hcomp
  dsimp only at hmain
  have hsub : (Finset.univ \ C.depthGtGates L) \ C.cutSinks (Finset.univ \ C.depthGtGates L) ⊆
      C.depthLeGates (L - 1) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiA, hiNotSink⟩
    have hi_le : C.gateDepth i ≤ L := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, depthGtGates, Finset.mem_filter, true_and,
        not_lt] at hiA
      exact hiA
    have hi_ne : C.gateDepth i ≠ L := by
      intro hEq
      apply hiNotSink
      refine Finset.mem_filter.mpr ⟨hiA, fun j hj => ?_⟩
      have hj_le : C.gateDepth j ≤ L := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, depthGtGates, Finset.mem_filter, true_and,
          not_lt] at hj
        exact hj
      constructor
      · by_contra hne
        have hlt := C.gateDepth_lt_of_dep (Or.inl hne)
        omega
      · by_contra hne
        have hlt := C.gateDepth_lt_of_dep (Or.inr hne)
        omega
    simp only [depthLeGates, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard_le := Finset.card_le_card hsub
  omega

/-- **Universal Depth-`≥ 2` Floor (`universal_depth_ge_two_floor`):**
EVERY arbitrary-depth `AndXorCircuit` `C` computing `IsDirectionalDisperser f k` MUST have at least
`(n - k) / 2` gates of multiplicative depth `≥ 2` — even with unboundedly many depth-1 gates and a
single sink gate:

  `Module.finrank F2 K ≤ 2 * C.depthGeTwoGates.card + k`. -/
theorem universal_depth_ge_two_floor [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k : ℕ}
    (hf : IsDirectionalDisperser f k) (hcomp : ∀ x : K, C.eval x = f x) :
    Module.finrank F2 K ≤ 2 * C.depthGeTwoGates.card + k := by
  have h := universal_layer_skipping_law C 1 le_rfl hf hcomp
  have h0 : C.depthLeGates 0 = ∅ := by
    ext i
    simp only [depthLeGates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_le]
    exact C.gateDepth_pos i
  simpa [depthGeTwoGates, h0] using h

/-- **Sharp Depth-2 `11/6 n` Bound with ZERO `O(log n)` Loss (`depth2_zero_log_loss_eleven_sixths_mc_lower_bound`):**
For EVERY depth-2 `AndXorCircuit` `C` of size `s` computing ANY ordinary `k`-directional affine
disperser `f` (`k + 1 ≤ finrank F2 K`, zero degree resistance, zero `O(log n)` loss!):

  `11 * Module.finrank F2 K ≤ 6 * s + 9 * k + 6`. -/
theorem depth2_zero_log_loss_eleven_sixths_mc_lower_bound [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k : ℕ}
    (hk : k + 1 ≤ Module.finrank F2 K) (hdepth : HasDepthAtMost C 2)
    (hf : IsDirectionalDisperser f k) (hcomp : ∀ x : K, C.eval x = f x) :
    11 * Module.finrank F2 K ≤ 6 * s + 9 * k + 6 := by
  classical
  have hfloor := universal_depth_ge_two_floor C hf hcomp
  have hdepth_le := C.hasDepthAtMost_iff_gateDepth_le.mp hdepth
  have hD2_sink : ∀ i ∈ C.depthGeTwoGates, C.IsSink i := by
    intro i hi j
    have hi_ge2 : 2 ≤ C.gateDepth i := by
      simp only [depthGeTwoGates, depthGtGates, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
    constructor
    · by_contra hL
      have hlt := C.gateDepth_lt_of_dep (Or.inl hL)
      have hj_le := hdepth_le j
      omega
    · by_contra hR
      have hlt := C.gateDepth_lt_of_dep (Or.inr hR)
      have hj_le := hdepth_le j
      omega
  have hD2_le : C.depthGeTwoGates.card ≤ s := le_trans (Finset.card_le_univ _) (by simp)
  have hD := sink_gate_disperser_mc_lower_bound C hk hf C.depthGeTwoGates hD2_sink hcomp
  omega

end PartA_DirectInterfaceDerivativeKilling

/-! ## Part B: Arbitrary Shared-Variable Multiplicative Formulas — Breaking `2n` (`2.1053 n` / `2.1978 n`) -/

section PartB_SharedFormulaCore

universe u

/-- An arbitrary **shared-variable multiplicative formula** over `{∧, ⊕, 1}` on any `F2`-vector
space `K`: leaves are arbitrary affine linear forms `L x + c`, binary `xor` gates are free
(`andSize` adds), and binary `mul` (AND) gates have fan-out 1 and cost `+1`. -/
inductive SharedMultFormula (K : Type u) [AddCommGroup K] [Module F2 K] : Type u
  | aff (L : K →ₗ[F2] F2) (c : F2) : SharedMultFormula K
  | xor (F₁ F₂ : SharedMultFormula K) : SharedMultFormula K
  | mul (F₁ F₂ : SharedMultFormula K) : SharedMultFormula K

namespace SharedMultFormula

variable {K : Type u} [AddCommGroup K] [Module F2 K]

/-- Multiplicative size (`# AND gates`) of a shared-variable formula. -/
def andSize : SharedMultFormula K → ℕ
  | .aff _ _ => 0
  | .xor F₁ F₂ => F₁.andSize + F₂.andSize
  | .mul F₁ F₂ => F₁.andSize + F₂.andSize + 1

/-- Boolean evaluation `K → F2` of a shared-variable formula. -/
def eval : SharedMultFormula K → K → F2
  | .aff L c, x => L x + c
  | .xor F₁ F₂, x => F₁.eval x + F₂.eval x
  | .mul F₁ F₂, x => F₁.eval x * F₂.eval x

/-- Pullback of a shared-variable formula along any affine map `u ↦ a + φ u`. -/
def restrictAffine {U : Type*} [AddCommGroup U] [Module F2 U]
    (a : K) (φ : U →ₗ[F2] K) : SharedMultFormula K → SharedMultFormula U
  | .aff L c => .aff (L.comp φ) (L a + c)
  | .xor F₁ F₂ => .xor (F₁.restrictAffine a φ) (F₂.restrictAffine a φ)
  | .mul F₁ F₂ => .mul (F₁.restrictAffine a φ) (F₂.restrictAffine a φ)

lemma restrictAffine_andSize {U : Type*} [AddCommGroup U] [Module F2 U]
    (a : K) (φ : U →ₗ[F2] K) (F : SharedMultFormula K) :
    (F.restrictAffine a φ).andSize = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ => simp [restrictAffine, andSize, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [restrictAffine, andSize, ih₁, ih₂]

lemma restrictAffine_eval {U : Type*} [AddCommGroup U] [Module F2 U]
    (a : K) (φ : U →ₗ[F2] K) (F : SharedMultFormula K) (u : U) :
    (F.restrictAffine a φ).eval u = F.eval (a + φ u) := by
  induction F with
  | aff L c =>
    simp only [restrictAffine, eval, LinearMap.comp_apply, map_add]
    ring
  | xor _ _ ih₁ ih₂ => simp [restrictAffine, eval, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [restrictAffine, eval, ih₁, ih₂]

/-- Restriction of a shared-variable formula to an affine subspace `a + W`. -/
def restrictSub (a : K) (W : Submodule F2 K) (F : SharedMultFormula K) : SharedMultFormula W :=
  F.restrictAffine a W.subtype

lemma restrictSub_andSize (a : K) (W : Submodule F2 K) (F : SharedMultFormula K) :
    (F.restrictSub a W).andSize = F.andSize :=
  restrictAffine_andSize a W.subtype F

lemma restrictSub_eval (a : K) (W : Submodule F2 K) (F : SharedMultFormula K) (w : W) :
    (F.restrictSub a W).eval w = F.eval (a + w.val) :=
  restrictAffine_eval a W.subtype F w

/-- Every shared-variable formula of multiplicative size `s` has `𝔽₂`-degree `≤ s + 1`. -/
lemma eval_isSumOfAffineProducts (F : SharedMultFormula K) :
    IsSumOfAffineProducts (F.andSize + 1) F.eval := by
  induction F with
  | aff L c => exact IsSumOfAffineProducts.of_affine le_rfl L c
  | xor F₁ F₂ ih₁ ih₂ =>
    change IsSumOfAffineProducts (F₁.andSize + F₂.andSize + 1) (fun x => F₁.eval x + F₂.eval x)
    exact (ih₁.mono (by omega)).add (ih₂.mono (by omega))
  | mul F₁ F₂ ih₁ ih₂ =>
    change IsSumOfAffineProducts (F₁.andSize + F₂.andSize + 1 + 1) (fun x => F₁.eval x * F₂.eval x)
    have hm := ih₁.mul ih₂
    exact hm.mono (by omega)

/-- A shared-variable formula `F` is **minimal-size** if no formula computing `F.eval` has
strictly smaller `andSize`. -/
def IsMinFormula (F : SharedMultFormula K) : Prop :=
  ∀ G : SharedMultFormula K, G.eval = F.eval → F.andSize ≤ G.andSize

lemma exists_minFormula (F : SharedMultFormula K) :
    ∃ G : SharedMultFormula K, G.eval = F.eval ∧ G.andSize ≤ F.andSize ∧ IsMinFormula G := by
  classical
  have hex : ∃ n : ℕ, ∃ G : SharedMultFormula K, G.eval = F.eval ∧ G.andSize = n :=
    ⟨F.andSize, F, rfl, rfl⟩
  let m := Nat.find hex
  obtain ⟨G, hGeval, hGsize⟩ := Nat.find_spec hex
  refine ⟨G, hGeval, ?_, fun H hHeval => ?_⟩
  · rw [hGsize]; exact Nat.find_min' hex ⟨F, rfl, rfl⟩
  · rw [hGsize]; exact Nat.find_min' hex ⟨H, hHeval.trans hGeval, rfl⟩

lemma IsMinFormula.nonConst_mul_left {A B : SharedMultFormula K}
    (hmin : IsMinFormula (SharedMultFormula.mul A B)) : NonConst A.eval := by
  constructor
  · by_contra hall
    push Not at hall
    have hA1 : ∀ x : K, A.eval x = 1 := fun x => (f2_eq_zero_or_one _).resolve_left (hall x)
    have hBeq : B.eval = (SharedMultFormula.mul A B).eval := funext fun x => by
      simp [eval, hA1 x]
    have hle := hmin B hBeq
    simp only [andSize] at hle; omega
  · by_contra hall
    push Not at hall
    have hA0 : ∀ x : K, A.eval x = 0 := fun x => (f2_eq_zero_or_one _).resolve_right (hall x)
    have h0eq : (SharedMultFormula.aff (K := K) 0 0).eval = (SharedMultFormula.mul A B).eval :=
      funext fun x => by simp [eval, hA0 x]
    have hle := hmin (SharedMultFormula.aff 0 0) h0eq
    simp only [andSize] at hle; omega

lemma IsMinFormula.nonConst_mul_right {A B : SharedMultFormula K}
    (hmin : IsMinFormula (SharedMultFormula.mul A B)) : NonConst B.eval := by
  have hswap : IsMinFormula (SharedMultFormula.mul B A) := by
    intro G hG
    have hGe : G.eval = (SharedMultFormula.mul A B).eval := by
      funext x; rw [hG]; simp [eval, mul_comm]
    have hle := hmin G hGe
    simp only [andSize] at hle ⊢; omega
  exact hswap.nonConst_mul_left

lemma IsMinFormula.of_mul_left {A B : SharedMultFormula K}
    (hmin : IsMinFormula (SharedMultFormula.mul A B)) : IsMinFormula A := by
  intro A' hA'
  have heq : (SharedMultFormula.mul A' B).eval = (SharedMultFormula.mul A B).eval := by
    funext x; simp [eval, hA']
  have hle := hmin (SharedMultFormula.mul A' B) heq
  simp only [andSize] at hle; omega

lemma IsMinFormula.of_mul_right {A B : SharedMultFormula K}
    (hmin : IsMinFormula (SharedMultFormula.mul A B)) : IsMinFormula B := by
  intro B' hB'
  have heq : (SharedMultFormula.mul A B').eval = (SharedMultFormula.mul A B).eval := by
    funext x; simp [eval, hB']
  have hle := hmin (SharedMultFormula.mul A B') heq
  simp only [andSize] at hle; omega

/-- Size of a single AND-rooted pair `(X, Y)` (counting the root AND gate). -/
def pairSize (p : SharedMultFormula K × SharedMultFormula K) : ℕ :=
  p.1.andSize + p.2.andSize + 1

/-- Total multiplicative size of a list of AND-rooted pairs. -/
def sumPairSize (ts : List (SharedMultFormula K × SharedMultFormula K)) : ℕ :=
  (ts.map pairSize).sum

/-- XOR-sum evaluation of a list of AND-rooted pairs. -/
def evalPairList (ts : List (SharedMultFormula K × SharedMultFormula K)) (x : K) : F2 :=
  (ts.map (fun p => p.1.eval x * p.2.eval x)).sum

lemma sumPairSize_append (ts₁ ts₂ : List (SharedMultFormula K × SharedMultFormula K)) :
    sumPairSize (ts₁ ++ ts₂) = sumPairSize ts₁ + sumPairSize ts₂ := by
  simp [sumPairSize, List.map_append, List.sum_append]

lemma evalPairList_append (ts₁ ts₂ : List (SharedMultFormula K × SharedMultFormula K)) (x : K) :
    evalPairList (ts₁ ++ ts₂) x = evalPairList ts₁ x + evalPairList ts₂ x := by
  simp [evalPairList, List.map_append, List.sum_append]

/-- Reconstruct a `SharedMultFormula K` from an affine part `(L, c)` and a list of AND-rooted pairs. -/
def ofXorList (L : K →ₗ[F2] F2) (c : F2) :
    List (SharedMultFormula K × SharedMultFormula K) → SharedMultFormula K
  | [] => .aff L c
  | p :: rest => .xor (.mul p.1 p.2) (ofXorList L c rest)

lemma ofXorList_andSize (L : K →ₗ[F2] F2) (c : F2)
    (ts : List (SharedMultFormula K × SharedMultFormula K)) :
    (ofXorList L c ts).andSize = sumPairSize ts := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    simp only [ofXorList, andSize, sumPairSize, List.map_cons, List.sum_cons, pairSize]
    rw [ih]; rfl

lemma ofXorList_eval (L : K →ₗ[F2] F2) (c : F2)
    (ts : List (SharedMultFormula K × SharedMultFormula K)) (x : K) :
    (ofXorList L c ts).eval x = (L x + c) + evalPairList ts x := by
  induction ts with
  | nil => simp [ofXorList, eval, evalPairList]
  | cons p rest ih =>
    simp only [ofXorList, eval, evalPairList, List.map_cons, List.sum_cons]
    rw [ih]; unfold evalPairList; ring

lemma ofXorList_isSumOfAffineProducts (L : K →ₗ[F2] F2) (c : F2)
    (ts : List (SharedMultFormula K × SharedMultFormula K)) {M : ℕ} (hM : 1 ≤ M)
    (hsmall : ∀ p ∈ ts, pairSize p < M) :
    IsSumOfAffineProducts M (ofXorList L c ts).eval := by
  induction ts with
  | nil =>
    exact IsSumOfAffineProducts.of_affine hM L c
  | cons p rest ih =>
    have hp : pairSize p < M := hsmall p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, pairSize q < M := fun q hq => hsmall q (List.mem_cons_of_mem p hq)
    have hhead : IsSumOfAffineProducts M (SharedMultFormula.mul p.1 p.2).eval :=
      ((SharedMultFormula.mul p.1 p.2).eval_isSumOfAffineProducts).mono (by
        simp only [andSize, pairSize] at hp ⊢; omega)
    exact hhead.add (ih hrest)

/-- Flatten top-level XORs of a `SharedMultFormula` into `(L, c, terms)` where each term in `terms`
is an AND-rooted product `(X, Y)`. -/
def flattenXor : SharedMultFormula K →
    (K →ₗ[F2] F2) × F2 × List (SharedMultFormula K × SharedMultFormula K)
  | .aff L c => (L, c, [])
  | .mul A B => (0, 0, [(A, B)])
  | .xor F₁ F₂ =>
    let r₁ := flattenXor F₁
    let r₂ := flattenXor F₂
    (r₁.1 + r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2 ++ r₂.2.2)

lemma flattenXor_andSize (F : SharedMultFormula K) :
    sumPairSize (flattenXor F).2.2 = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | mul A B => simp [flattenXor, sumPairSize, pairSize, andSize]
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [flattenXor, andSize, sumPairSize_append]
    rw [ih₁, ih₂]

lemma flattenXor_eval (F : SharedMultFormula K) (x : K) :
    ((flattenXor F).1 x + (flattenXor F).2.1) + evalPairList (flattenXor F).2.2 x = F.eval x := by
  induction F with
  | aff L c => simp [flattenXor, eval, evalPairList]
  | mul A B => simp [flattenXor, eval, evalPairList]
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [flattenXor, eval, evalPairList_append, LinearMap.add_apply]
    rw [← ih₁, ← ih₂]; ring

/-- In a minimal-size formula `F`, EVERY top-level AND-rooted term `(X, Y)` in `flattenXor F` is
itself minimal-size! -/
lemma IsMinFormula.mem_flattenXor_min {F : SharedMultFormula K} (hmin : IsMinFormula F)
    {p : SharedMultFormula K × SharedMultFormula K} (hp : p ∈ (flattenXor F).2.2) :
    IsMinFormula (SharedMultFormula.mul p.1 p.2) := by
  intro G hG
  rcases List.append_of_mem hp with ⟨pref, suff, hsplit⟩
  let L := (flattenXor F).1
  let c := (flattenXor F).2.1
  let H : SharedMultFormula K := .xor G (ofXorList L c (pref ++ suff))
  have hHeval : H.eval = F.eval := by
    funext x
    have hF := (flattenXor_eval F x).symm
    change F.eval x = (L x + c) + evalPairList (flattenXor F).2.2 x at hF
    rw [hsplit, evalPairList_append] at hF
    have hGx : G.eval x = p.1.eval x * p.2.eval x := congrFun hG x
    change G.eval x + (ofXorList L c (pref ++ suff)).eval x = F.eval x
    rw [hGx, ofXorList_eval, evalPairList_append, hF]
    change p.1.eval x * p.2.eval x + ((L x + c) + (evalPairList pref x + evalPairList suff x)) =
      (L x + c) + (evalPairList pref x + (p.1.eval x * p.2.eval x + evalPairList suff x))
    ring
  have hle := hmin H hHeval
  have hFsz : F.andSize = sumPairSize pref + pairSize p + sumPairSize suff := by
    rw [← flattenXor_andSize F, hsplit, sumPairSize_append]
    change sumPairSize pref + (pairSize p + sumPairSize suff) = _
    omega
  have hHsz : H.andSize = G.andSize + (sumPairSize pref + sumPairSize suff) := by
    simp [H, andSize, ofXorList_andSize, sumPairSize_append]
  simp only [andSize, pairSize] at hFsz ⊢
  omega

/-- **Individual-Term Re-Simplification Lemma (`resimplifyBigList`):**
Given any list `B_list` of AND-rooted pairs and threshold `M ≥ 1`, re-simplifying each pair
individually splits `evalPairList B_list` into a low-degree formula `Q_add` (`IsSumOfAffineProducts M`)
and a list `B_new` of minimal-size AND-rooted pairs of size `≥ M`, with exact monotone size budget
`Q_add.andSize + sumPairSize B_new ≤ sumPairSize B_list`! -/
lemma resimplifyBigList (B_list : List (SharedMultFormula K × SharedMultFormula K))
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ (Q_add : SharedMultFormula K)
      (B_new : List (SharedMultFormula K × SharedMultFormula K)),
      (∀ x : K, evalPairList B_list x = Q_add.eval x + evalPairList B_new x) ∧
      Q_add.andSize + sumPairSize B_new ≤ sumPairSize B_list ∧
      IsSumOfAffineProducts M Q_add.eval ∧
      ∀ p ∈ B_new, M ≤ pairSize p ∧ IsMinFormula (SharedMultFormula.mul p.1 p.2) := by
  induction B_list with
  | nil =>
    refine ⟨.aff 0 0, [], fun _ => by simp [evalPairList, eval], by simp [andSize, sumPairSize],
      IsSumOfAffineProducts.of_const M 0, fun _ h => absurd h (List.not_mem_nil)⟩
  | cons p rest ih =>
    obtain ⟨Q_tail, B_tail, htail_eval, htail_sz, htail_deg, htail_big⟩ := ih
    obtain ⟨H_min, hH_eval, hH_sz, hH_min⟩ := exists_minFormula (SharedMultFormula.mul p.1 p.2)
    let LH := (flattenXor H_min).1
    let cH := (flattenXor H_min).2.1
    let termsH := (flattenXor H_min).2.2
    let smallH := termsH.filter (fun q => decide (pairSize q < M))
    let bigH := termsH.filter (fun q => decide (M ≤ pairSize q))
    have hsplit_sz : sumPairSize smallH + sumPairSize bigH = sumPairSize termsH := by
      have hgen : ∀ l : List (SharedMultFormula K × SharedMultFormula K),
          sumPairSize (l.filter (fun q => decide (pairSize q < M))) +
          sumPairSize (l.filter (fun q => decide (M ≤ pairSize q))) = sumPairSize l := by
        intro l
        induction l with
        | nil => rfl
        | cons q qs ihs =>
          by_cases hlt : pairSize q < M
          · have hge : ¬ M ≤ pairSize q := by omega
            simp only [List.filter_cons, hlt, hge, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, sumPairSize, List.map_cons, List.sum_cons] at ihs ⊢
            omega
          · have hge : M ≤ pairSize q := by omega
            simp only [List.filter_cons, hlt, hge, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, sumPairSize, List.map_cons, List.sum_cons] at ihs ⊢
            omega
      exact hgen termsH
    have hsplit_eval : ∀ x : K, evalPairList smallH x + evalPairList bigH x = evalPairList termsH x := by
      intro x
      have hgen : ∀ l : List (SharedMultFormula K × SharedMultFormula K),
          evalPairList (l.filter (fun q => decide (pairSize q < M))) x +
          evalPairList (l.filter (fun q => decide (M ≤ pairSize q))) x = evalPairList l x := by
        intro l
        induction l with
        | nil => simp [evalPairList]
        | cons q qs ihs =>
          by_cases hlt : pairSize q < M
          · have hge : ¬ M ≤ pairSize q := by omega
            simp only [List.filter_cons, hlt, hge, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, evalPairList, List.map_cons, List.sum_cons] at ihs ⊢
            rw [← ihs]; ring
          · have hge : M ≤ pairSize q := by omega
            simp only [List.filter_cons, hlt, hge, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, evalPairList, List.map_cons, List.sum_cons] at ihs ⊢
            rw [← ihs]; ring
      exact hgen termsH
    let Q_head : SharedMultFormula K := ofXorList LH cH smallH
    have hQ_head_deg : IsSumOfAffineProducts M Q_head.eval := by
      refine ofXorList_isSumOfAffineProducts LH cH smallH hM fun q hq => ?_
      have := (List.mem_filter.mp hq).2
      exact of_decide_eq_true this
    have hhead_eval : ∀ x : K, p.1.eval x * p.2.eval x = Q_head.eval x + evalPairList bigH x := by
      intro x
      have h1 : p.1.eval x * p.2.eval x = H_min.eval x := (congrFun hH_eval x).symm
      rw [h1, ← flattenXor_eval H_min x]
      change (LH x + cH) + evalPairList termsH x = Q_head.eval x + evalPairList bigH x
      rw [← hsplit_eval x, ofXorList_eval]
      ring
    refine ⟨.xor Q_head Q_tail, bigH ++ B_tail, ?_, ?_, hQ_head_deg.add htail_deg, ?_⟩
    · intro x
      change p.1.eval x * p.2.eval x + evalPairList rest x =
        (Q_head.eval x + Q_tail.eval x) + evalPairList (bigH ++ B_tail) x
      rw [hhead_eval x, htail_eval x, evalPairList_append]
      ring
    · dsimp only [Q_head]
      rw [andSize, ofXorList_andSize, sumPairSize_append]
      have hH_sz' : sumPairSize termsH ≤ pairSize p := by
        rw [flattenXor_andSize H_min]; exact hH_sz
      change sumPairSize smallH + Q_tail.andSize + (sumPairSize bigH + sumPairSize B_tail) ≤
        pairSize p + sumPairSize rest
      omega
    · intro q hq
      rcases List.mem_append.mp hq with hqH | hqT
      · rcases List.mem_filter.mp hqH with ⟨hq_mem, hq_ge⟩
        exact ⟨of_decide_eq_true hq_ge, hH_min.mem_flattenXor_min hq_mem⟩
      · exact htail_big q hqT

end SharedMultFormula

/-! ### Subspace Composition & Point-Anchored Codimension Toolkit -/

variable {K : Type u} [AddCommGroup K] [Module F2 K]

/-- Point-anchored degree-`< r` restriction passing through a prescribed point `p : K`. -/
def HasPointDegLtRestriction (f : K → F2) (p : K) (r c : ℕ) : Prop :=
  ∃ W : Submodule F2 K,
    Module.finrank F2 K ≤ Module.finrank F2 W + c ∧
    IsSumOfAffineProducts (r - 1) (fun w : W => f (p + w.val))

lemma hasPointDegLtRestriction_exists (f : K → F2) (p : K) (r : ℕ) :
    ∃ c : ℕ, HasPointDegLtRestriction f p r c := by
  refine ⟨Module.finrank F2 K, ⊥, by simp, ?_⟩
  have hfn : (fun w : (⊥ : Submodule F2 K) => f (p + w.val)) = fun _ => f p := by
    funext w; have hw : w.val = 0 := w.2; rw [hw, add_zero]
  rw [hfn]
  exact IsSumOfAffineProducts.of_const (r - 1) (f p)

open Classical in
/-- Point-anchored degree-reduction codimension `c_r(f; p)`: minimum codimension of a linear
subspace `W ≤ K` such that `deg_{𝔽₂}(f|_{p + W}) < r`. -/
noncomputable def pointAffDegCodim (f : K → F2) (p : K) (r : ℕ) : ℕ :=
  Nat.find (hasPointDegLtRestriction_exists f p r)

lemma pointAffDegCodim_le_of_has {f : K → F2} {p : K} {r c : ℕ}
    (h : HasPointDegLtRestriction f p r c) :
    pointAffDegCodim f p r ≤ c := by
  classical
  unfold pointAffDegCodim
  exact Nat.find_min' (hasPointDegLtRestriction_exists f p r) h

lemma finrank_inf_add_le [FiniteDimensional F2 K]
    (W₁ W₂ : Submodule F2 K) {c₁ c₂ : ℕ}
    (h₁ : Module.finrank F2 K ≤ Module.finrank F2 W₁ + c₁)
    (h₂ : Module.finrank F2 K ≤ Module.finrank F2 W₂ + c₂) :
    Module.finrank F2 K ≤ Module.finrank F2 (W₁ ⊓ W₂ : Submodule F2 K) + (c₁ + c₂) := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hle : Module.finrank F2 (W₁ ⊔ W₂ : Submodule F2 K) ≤ Module.finrank F2 K :=
    Submodule.finrank_le _
  omega

/-- Transitivity of `HasConstRestriction` along a nested affine subspace `a₁ + W₁`. -/
lemma hasConstRestriction_trans_subspace [FiniteDimensional F2 K]
    {f : K → F2} {b : F2} {c₁ c₂ : ℕ} (a₁ : K) (W₁ : Submodule F2 K)
    (hdim₁ : Module.finrank F2 K ≤ Module.finrank F2 W₁ + c₁)
    (h₂ : HasConstRestriction (fun w : W₁ => f (a₁ + w.val)) b c₂) :
    HasConstRestriction f b (c₁ + c₂) := by
  rcases h₂ with ⟨a₂, W₂, hdim₂, hconst₂⟩
  let W : Submodule F2 K := W₂.map W₁.subtype
  have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ :=
    Submodule.finrank_map_subtype_eq W₁ W₂
  refine ⟨a₁ + a₂.val, W, by omega, fun w => ?_⟩
  rcases w.2 with ⟨u, huW₂, hueq⟩
  change u.val = w.val at hueq
  let u₂ : W₂ := ⟨u, huW₂⟩
  have heq : a₁ + a₂.val + w.val = a₁ + (a₂ + u₂.val).val := by
    simp [u₂, ← hueq, add_assoc]
  rw [heq]
  exact hconst₂ u₂

/-- Transitivity of `HasDegLtRestriction` along a nested affine subspace `a₁ + W₁`. -/
lemma hasDegLtRestriction_trans_subspace [FiniteDimensional F2 K]
    {f : K → F2} {r c₁ c₂ : ℕ} (a₁ : K) (W₁ : Submodule F2 K)
    (hdim₁ : Module.finrank F2 K ≤ Module.finrank F2 W₁ + c₁)
    (h₂ : HasDegLtRestriction (fun w : W₁ => f (a₁ + w.val)) r c₂) :
    HasDegLtRestriction f r (c₁ + c₂) := by
  rcases h₂ with ⟨a₂, W₂, hdim₂, hdeg₂⟩
  let e : W₂ ≃ₗ[F2] (W₂.map W₁.subtype : Submodule F2 K) :=
    Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
  let W : Submodule F2 K := W₂.map W₁.subtype
  have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ :=
    Submodule.finrank_map_subtype_eq W₁ W₂
  refine ⟨a₁ + a₂.val, W, by omega, ?_⟩
  have hpull := isSumOfAffineProducts_comp_linear hdeg₂ e.symm.toLinearMap
  have hfn : (fun w : W => f (a₁ + a₂.val + w.val)) =
      (fun w : W => f (a₁ + (a₂ + (e.symm w).val).val)) := by
    funext w
    have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
    have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
    rw [← hew, hval, add_assoc]; rfl
  rw [hfn]
  exact hpull

lemma affDegCodim_le_trans_subspace [FiniteDimensional F2 K]
    {f : K → F2} {r c₁ c₂ : ℕ} (a₁ : K) (W₁ : Submodule F2 K)
    (hdim₁ : Module.finrank F2 K ≤ Module.finrank F2 W₁ + c₁)
    (h₂ : affDegCodim (fun w : W₁ => f (a₁ + w.val)) r ≤ c₂) :
    affDegCodim f r ≤ c₁ + c₂ := by
  have hspec := affDegCodim_spec (fun w : W₁ => f (a₁ + w.val)) r
  have htr := hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hspec
  exact le_trans (affDegCodim_le_of_has htr) (by omega)

/-! ### Theorem B1: Point-Anchored Linearization (`c_2(F; p) ≤ s`, `c_1(F; p) ≤ s + 1`) -/

/-- Structural point-anchored linearization: for every `F : SharedMultFormula K` and every `p : K`,
there exists `W ≤ K` of codimension `≤ F.andSize` on which `F` is strictly affine on `p + W`. -/
theorem shared_formula_point_linearize [FiniteDimensional F2 K]
    (F : SharedMultFormula K) (p : K) :
    ∃ W : Submodule F2 K,
      Module.finrank F2 K ≤ Module.finrank F2 W + F.andSize ∧
      ∃ (L : W →ₗ[F2] F2) (c : F2), ∀ w : W, F.eval (p + w.val) = L w + c := by
  induction F with
  | aff L c =>
    refine ⟨⊤, by simp [SharedMultFormula.andSize], L.comp (⊤ : Submodule F2 K).subtype, L p + c, fun w => ?_⟩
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
  | mul F₁ F₂ ih₁ ih₂ =>
    obtain ⟨W₁, hdim₁, L₁, c₁, haff₁⟩ := ih₁
    obtain ⟨W₂, hdim₂, L₂, c₂, haff₂⟩ := ih₂
    let W₀ : Submodule F2 K := W₁ ⊓ W₂
    let ι₁ : W₀ →ₗ[F2] W₁ := Submodule.inclusion inf_le_left
    let ι₂ : W₀ →ₗ[F2] W₂ := Submodule.inclusion inf_le_right
    let L₁' : W₀ →ₗ[F2] F2 := L₁.comp ι₁
    let L₂' : W₀ →ₗ[F2] F2 := L₂.comp ι₂
    let W : Submodule F2 K := (LinearMap.ker L₁').map W₀.subtype
    have hdimW₀ : Module.finrank F2 K ≤ Module.finrank F2 W₀ + (F₁.andSize + F₂.andSize) :=
      finrank_inf_add_le W₁ W₂ hdim₁ hdim₂
    have hdimW : Module.finrank F2 K ≤ Module.finrank F2 W + (F₁.andSize + F₂.andSize + 1) := by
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
    have h1 : F₁.eval (p + w.val) = L₁' (inc w) + c₁ := by
      have := haff₁ (ι₁ (inc w)); exact this
    have h2 : F₂.eval (p + w.val) = L₂' (inc w) + c₂ := by
      have := haff₂ (ι₂ (inc w)); exact this
    simp only [SharedMultFormula.eval, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    rw [h1, h2, hker_w, zero_add]; ring

/-- Point-anchored constant restriction: for every `F : SharedMultFormula K` and every `p : K`,
there exists `W ≤ K` of codimension `≤ F.andSize + 1` on which `F|_{p + W} ≡ F.eval p`. -/
theorem shared_formula_point_const [FiniteDimensional F2 K]
    (F : SharedMultFormula K) (p : K) :
    ∃ W : Submodule F2 K,
      Module.finrank F2 K ≤ Module.finrank F2 W + (F.andSize + 1) ∧
      ∀ w : W, F.eval (p + w.val) = F.eval p := by
  obtain ⟨W₀, hdimW₀, L, c, haff⟩ := shared_formula_point_linearize F p
  have hc : F.eval p = c := by have := haff 0; simpa using this
  let W : Submodule F2 K := (LinearMap.ker L).map W₀.subtype
  have hdimW : Module.finrank F2 K ≤ Module.finrank F2 W + (F.andSize + 1) := by
    have hker := AndXorCircuit.finrank_ker_add_one_ge L
    have hmap : Module.finrank F2 W = Module.finrank F2 (LinearMap.ker L) :=
      Submodule.finrank_map_subtype_eq W₀ (LinearMap.ker L)
    omega
  refine ⟨W, hdimW, fun w => ?_⟩
  rcases w.2 with ⟨u, hu, hueq⟩
  change u.val = w.val at hueq
  rw [← hueq, haff u, hu, zero_add, hc]

/-- **Theorem B1 (`shared_formula_point_anchored_linearization`):**
For EVERY shared-variable multiplicative formula `F : SharedMultFormula K` and EVERY point `p : K`:

  `pointAffDegCodim F.eval p 2 ≤ F.andSize`  and  `pointAffDegCodim F.eval p 1 ≤ F.andSize + 1`. -/
theorem shared_formula_point_anchored_linearization [FiniteDimensional F2 K]
    (F : SharedMultFormula K) (p : K) :
    pointAffDegCodim F.eval p 2 ≤ F.andSize ∧
    pointAffDegCodim F.eval p 1 ≤ F.andSize + 1 := by
  constructor
  · obtain ⟨W, hdim, L, c, haff⟩ := shared_formula_point_linearize F p
    refine pointAffDegCodim_le_of_has ⟨W, hdim, ?_⟩
    have hfn : (fun w : W => F.eval (p + w.val)) = fun w => L w + c := funext haff
    rw [hfn]
    exact IsSumOfAffineProducts.of_affine le_rfl L c
  · obtain ⟨W, hdim, hconst⟩ := shared_formula_point_const F p
    refine pointAffDegCodim_le_of_has ⟨W, hdim, ?_⟩
    have hfn : (fun w : W => F.eval (p + w.val)) = fun _ => F.eval p := funext hconst
    rw [hfn]
    exact IsSumOfAffineProducts.of_const 0 (F.eval p)

lemma shared_formula_hasConstRestriction [FiniteDimensional F2 K]
    (F : SharedMultFormula K) {b : F2} (hex : ∃ p : K, F.eval p = b) :
    HasConstRestriction F.eval b (F.andSize + 1) := by
  rcases hex with ⟨p, hp⟩
  obtain ⟨W, hdim, hconst⟩ := shared_formula_point_const F p
  exact ⟨p, W, hdim, fun w => (hconst w).trans hp⟩

/-- **Lemma 1.1 (`andRooted_zero_forcing`):**
If `X * Y` has non-constant-1 factors (`¬ ∀ x, X.eval x = 1` and `¬ ∀ x, Y.eval x = 1`), then
`X * Y` can be forced to `0` at codimension `≤ (X.andSize + Y.andSize + 2) / 2`. -/
lemma andRooted_zero_forcing [FiniteDimensional F2 K]
    (X Y : SharedMultFormula K)
    (hX : ∃ x : K, X.eval x = 0) (hY : ∃ x : K, Y.eval x = 0) :
    HasConstRestriction (SharedMultFormula.mul X Y).eval 0
      ((X.andSize + Y.andSize + 1 + 1) / 2) := by
  by_cases hle : X.andSize ≤ Y.andSize
  · obtain ⟨p, W, hdim, hconst⟩ := shared_formula_hasConstRestriction X hX
    refine ⟨p, W, by omega, fun w => ?_⟩
    simp [SharedMultFormula.eval, hconst w]
  · obtain ⟨p, W, hdim, hconst⟩ := shared_formula_hasConstRestriction Y hY
    refine ⟨p, W, by omega, fun w => ?_⟩
    simp [SharedMultFormula.eval, hconst w]

end PartB_SharedFormulaCore

section PartB_Theorems2And3

universe u

/-- **Theorem B2 (`shared_formula_c3_bound` — Exact Tight Degree-3 Bound):**
For EVERY shared-variable multiplicative formula `F : SharedMultFormula K`:

  `affDegCodim F.eval 3 ≤ 2 * F.andSize / 3`  and  `3 * affDegCodim F.eval 3 ≤ 2 * F.andSize`. -/
theorem shared_formula_c3_bound_div :
    ∀ (s : ℕ) (K : Type u) [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      (F : SharedMultFormula K), F.andSize ≤ s →
      affDegCodim F.eval 3 ≤ 2 * F.andSize / 3 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro K _ _ _ F hFs
    obtain ⟨G, hGeval, hGsz, hGmin⟩ := F.exists_minFormula
    rw [← hGeval]
    suffices hG : affDegCodim G.eval 3 ≤ 2 * G.andSize / 3 by
      exact le_trans hG (Nat.div_le_div_right (Nat.mul_le_mul_left 2 hGsz))
    by_cases hlt : G.andSize < s
    · exact ih G.andSize hlt K G le_rfl
    have hGs : G.andSize = s := by omega
    by_cases hs1 : s ≤ 1
    · refine le_trans (affDegCodim_le_of_has ⟨0, ⊤, by rw [finrank_top, add_zero], ?_⟩) (Nat.zero_le _)
      have hdeg := G.eval_isSumOfAffineProducts.mono (by omega : G.andSize + 1 ≤ 2)
      have hfn : (fun w : (⊤ : Submodule F2 K) => G.eval (0 + w.val)) =
          fun w => G.eval ((⊤ : Submodule F2 K).subtype w) := by funext w; simp
      rw [hfn]
      exact isSumOfAffineProducts_comp_linear hdeg (⊤ : Submodule F2 K).subtype
    -- Now `s ≥ 2`: inspect top-level XOR flattening of minimal-size `G`!
    let L := (G.flattenXor).1
    let c := (G.flattenXor).2.1
    let terms := (G.flattenXor).2.2
    have hterms_sz : SharedMultFormula.sumPairSize terms = G.andSize := G.flattenXor_andSize
    have hterms_eval : ∀ x : K, (L x + c) + SharedMultFormula.evalPairList terms x = G.eval x :=
      G.flattenXor_eval
    match hts : terms with
    | [] =>
      simp [SharedMultFormula.sumPairSize] at hterms_sz; omega
    | [(X, Y)] =>
      have hmem : (X, Y) ∈ (G.flattenXor).2.2 := by
        change (X, Y) ∈ terms; rw [hts]; exact List.mem_cons_self ..
      have hXY_min : (SharedMultFormula.mul X Y).IsMinFormula := hGmin.mem_flattenXor_min hmem
      have hXY_sz : X.andSize + Y.andSize + 1 = G.andSize := by
        simpa [SharedMultFormula.sumPairSize, SharedMultFormula.pairSize] using hterms_sz
      obtain ⟨a, W, hdim, hzero⟩ :=
        andRooted_zero_forcing X Y hXY_min.nonConst_mul_left.1 hXY_min.nonConst_mul_right.1
      have hcod : (X.andSize + Y.andSize + 1 + 1) / 2 ≤ 2 * G.andSize / 3 := by omega
      refine le_trans (affDegCodim_le_of_has ⟨a, W, by omega, ?_⟩) hcod
      have hfn : (fun w : W => G.eval (a + w.val)) = fun w => (L.comp W.subtype) w + (L a + c) := by
        funext w
        rw [← hterms_eval (a + w.val)]
        have hz : X.eval (a + w.val) * Y.eval (a + w.val) = 0 := hzero w
        simp only [SharedMultFormula.evalPairList, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, hz, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
        ring
      rw [hfn]
      exact IsSumOfAffineProducts.of_affine (by norm_num) _ _
    | p₁ :: p₂ :: rest =>
      let G₁ : SharedMultFormula K := .mul p₁.1 p₁.2
      let G₂ : SharedMultFormula K := SharedMultFormula.ofXorList L c (p₂ :: rest)
      have hs1_pos : 1 ≤ G₁.andSize := by simp [G₁, SharedMultFormula.andSize]
      have hs2_pos : 1 ≤ G₂.andSize := by
        simp only [G₂, SharedMultFormula.ofXorList_andSize, SharedMultFormula.sumPairSize,
          List.map_cons, List.sum_cons, SharedMultFormula.pairSize]
        omega
      have hsum_sz : G₁.andSize + G₂.andSize = G.andSize := by
        rw [← hterms_sz]
        simp [G₁, G₂, SharedMultFormula.andSize, SharedMultFormula.ofXorList_andSize,
          SharedMultFormula.sumPairSize, SharedMultFormula.pairSize]
      have hG1_lt : G₁.andSize < s := by omega
      have hG2_lt : G₂.andSize < s := by omega
      have h1 := ih G₁.andSize hG1_lt K G₁ le_rfl
      obtain ⟨a₁, W₁, hdim₁, hdeg₁⟩ := affDegCodim_spec G₁.eval 3
      let G₂' : SharedMultFormula W₁ := G₂.restrictSub a₁ W₁
      have hG2'_sz : G₂'.andSize = G₂.andSize := G₂.restrictSub_andSize a₁ W₁
      have h2 := ih G₂.andSize hG2_lt W₁ G₂' (le_of_eq hG2'_sz)
      obtain ⟨a₂, W₂, hdim₂, hdeg₂⟩ := affDegCodim_spec G₂'.eval 3
      let W : Submodule F2 K := W₂.map W₁.subtype
      let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ :=
        Submodule.finrank_map_subtype_eq W₁ W₂
      have hcod_sum : affDegCodim G₁.eval 3 + affDegCodim G₂'.eval 3 ≤ 2 * G.andSize / 3 := by omega
      refine le_trans (affDegCodim_le_of_has ⟨a₁ + a₂.val, W, by omega, ?_⟩) hcod_sum
      -- On `a₁ + a₂ + W`, both `G₁` and `G₂` have degree `≤ 2`, hence `G = G₁ + G₂` has degree `≤ 2`!
      have hG1_on_W : IsSumOfAffineProducts 2 (fun w : W => G₁.eval (a₁ + a₂.val + w.val)) := by
        -- Translate `hdeg₁` by `a₂` and pull back along `W →ₗ W₁`
        rcases hdeg₁ with ⟨N, m, Lf, cf, hm, hEq⟩
        dsimp only at hEq
        let ιW : W →ₗ[F2] W₁ := W₂.subtype.comp e.symm.toLinearMap
        refine ⟨N, m, fun i j => (Lf i j).comp ιW, fun i j => Lf i j a₂ + cf i j, hm, fun w => ?_⟩
        dsimp only
        have hw_eq : a₁ + a₂.val + w.val = a₁ + (a₂ + ιW w).val := by
          have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          have hval : (e (e.symm w)).val = (ιW w).val := rfl
          rw [← hew, hval, add_assoc]; rfl
        rw [hw_eq, hEq (a₂ + ιW w)]
        refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        simp only [LinearMap.comp_apply, map_add]; ring
      have hG2_on_W : IsSumOfAffineProducts 2 (fun w : W => G₂.eval (a₁ + a₂.val + w.val)) := by
        have hpull := isSumOfAffineProducts_comp_linear hdeg₂ e.symm.toLinearMap
        have hfn : (fun w : W => G₂.eval (a₁ + a₂.val + w.val)) =
            fun w : W => G₂'.eval (a₂ + (e.symm w).val) := by
          funext w
          rw [G₂.restrictSub_eval]
          have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
          rw [← hew, hval, add_assoc]; rfl
        rw [hfn]; exact hpull
      have hG_eq : (fun w : W => G.eval (a₁ + a₂.val + w.val)) =
          fun w : W => G₁.eval (a₁ + a₂.val + w.val) + G₂.eval (a₁ + a₂.val + w.val) := by
        funext w
        rw [← hterms_eval (a₁ + a₂.val + w.val)]
        simp only [G₁, G₂, SharedMultFormula.eval, SharedMultFormula.ofXorList_eval,
          SharedMultFormula.evalPairList, List.map_cons, List.sum_cons]
        ring
      rw [hG_eq]
      exact hG1_on_W.add hG2_on_W

theorem shared_formula_c3_bound {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (F : SharedMultFormula K) :
    3 * affDegCodim F.eval 3 ≤ 2 * F.andSize := by
  have h := shared_formula_c3_bound_div F.andSize K F le_rfl
  omega

/-- Helper for Theorem B3 Subcase (a): if `G = (L + c) + A * B` has `A.andSize = B.andSize = k`,
`G.andSize = 2 * k + 1`, and some top-level term in `flattenXor A` has size `t ≥ 2`, then
`affDegCodim G.eval 4 ≤ k` (given the inductive hypothesis on formulas of size `≤ k`). -/
private lemma shared_formula_c4_subcase_a {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K]
    {k : ℕ} (L : K →ₗ[F2] F2) (c : F2) (A B : SharedMultFormula K)
    (hA_sz : A.andSize = k) (hB_sz : B.andSize = k)
    (hA_min : A.IsMinFormula)
    (p : SharedMultFormula K × SharedMultFormula K)
    (hp_mem : p ∈ (A.flattenXor).2.2) (hp_ge2 : 2 ≤ SharedMultFormula.pairSize p)
    (hIH_k : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (H : SharedMultFormula U), H.andSize ≤ k → affDegCodim H.eval 4 ≤ H.andSize / 2) :
    affDegCodim (fun x : K => (L x + c) + A.eval x * B.eval x) 4 ≤ k := by
  let t := SharedMultFormula.pairSize p
  have hp_min : (SharedMultFormula.mul p.1 p.2).IsMinFormula := hA_min.mem_flattenXor_min hp_mem
  rcases List.append_of_mem hp_mem with ⟨pref, suff, hsplit⟩
  have hAsz_split : k = SharedMultFormula.sumPairSize pref + t + SharedMultFormula.sumPairSize suff := by
    rw [← hA_sz, ← A.flattenXor_andSize, hsplit, SharedMultFormula.sumPairSize_append]
    change SharedMultFormula.sumPairSize pref + (t + SharedMultFormula.sumPairSize suff) = _
    omega
  have ht_le_k : t ≤ k := by omega
  obtain ⟨a₁, W₁, hdim₁, hp_zero⟩ :=
    andRooted_zero_forcing p.1 p.2 hp_min.nonConst_mul_left.1 hp_min.nonConst_mul_right.1
  let A_rem : SharedMultFormula W₁ :=
    (SharedMultFormula.ofXorList (A.flattenXor).1 (A.flattenXor).2.1 (pref ++ suff)).restrictSub a₁ W₁
  have hA_rem_sz : A_rem.andSize = k - t := by
    rw [SharedMultFormula.restrictSub_andSize, SharedMultFormula.ofXorList_andSize,
      SharedMultFormula.sumPairSize_append]
    omega
  have hA_rem_eval : ∀ w : W₁, A_rem.eval w = A.eval (a₁ + w.val) := by
    intro w
    rw [SharedMultFormula.restrictSub_eval, SharedMultFormula.ofXorList_eval,
      SharedMultFormula.evalPairList_append, ← A.flattenXor_eval (a₁ + w.val), hsplit,
      SharedMultFormula.evalPairList_append]
    have hz : p.1.eval (a₁ + w.val) * p.2.eval (a₁ + w.val) = 0 := hp_zero w
    change (A.flattenXor.1 (a₁ + w.val) + A.flattenXor.2.1) +
        (SharedMultFormula.evalPairList pref (a₁ + w.val) +
          SharedMultFormula.evalPairList suff (a₁ + w.val)) =
      (A.flattenXor.1 (a₁ + w.val) + A.flattenXor.2.1) +
        (SharedMultFormula.evalPairList pref (a₁ + w.val) +
          (p.1.eval (a₁ + w.val) * p.2.eval (a₁ + w.val) +
            SharedMultFormula.evalPairList suff (a₁ + w.val)))
    rw [hz, zero_add]
  by_cases hA1 : ∀ w : W₁, A_rem.eval w = 1
  · -- `A|_{a₁ + W₁} ≡ 1`: formula reduces to `(L + c) + B` of size `k`!
    let H : SharedMultFormula W₁ :=
      .xor (.aff (L.comp W₁.subtype) (L a₁ + c)) (B.restrictSub a₁ W₁)
    have hH_sz : H.andSize = k := by
      simp [H, SharedMultFormula.andSize, SharedMultFormula.restrictSub_andSize, hB_sz]
    have hH_eval : (fun w : W₁ => (L (a₁ + w.val) + c) + A.eval (a₁ + w.val) * B.eval (a₁ + w.val)) =
        H.eval := by
      funext w
      rw [← hA_rem_eval w, hA1 w, one_mul]
      simp only [H, SharedMultFormula.eval, SharedMultFormula.restrictSub_eval,
        LinearMap.comp_apply, Submodule.coe_subtype, map_add]
      ring
    have hcod₂ : affDegCodim H.eval 4 ≤ k / 2 := by
      simpa [hH_sz] using hIH_k W₁ H (le_of_eq hH_sz)
    rw [← hH_eval] at hcod₂
    have htot := affDegCodim_le_trans_subspace
      (f := fun x : K => (L x + c) + A.eval x * B.eval x) a₁ W₁ hdim₁ hcod₂
    have hbound : (p.1.andSize + p.2.andSize + 1 + 1) / 2 + k / 2 ≤ k := by
      change (t + 1) / 2 + k / 2 ≤ k; omega
    exact le_trans htot hbound
  · -- `∃ w₀ : W₁, A_rem.eval w₀ = 0`: force `A_rem = 0` via Theorem B1 at extra codim `≤ (k - t) + 1`!
    push Not at hA1
    rcases hA1 with ⟨w₀, hw₀⟩
    have hw₀0 : A_rem.eval w₀ = 0 := (f2_eq_zero_or_one _).resolve_right hw₀
    obtain ⟨a₂, W₂, hdim₂, hA0⟩ := shared_formula_hasConstRestriction A_rem ⟨w₀, hw₀0⟩
    have hdeg₂ : HasDegLtRestriction
        (fun w : W₁ => (L (a₁ + w.val) + c) + A.eval (a₁ + w.val) * B.eval (a₁ + w.val))
        4 (A_rem.andSize + 1) := by
      refine ⟨a₂, W₂, hdim₂, ?_⟩
      have hfn : (fun u : W₂ => (L (a₁ + (a₂ + u.val).val) + c) +
            A.eval (a₁ + (a₂ + u.val).val) * B.eval (a₁ + (a₂ + u.val).val)) =
          fun u : W₂ => (L.comp (W₁.subtype.comp W₂.subtype)) u + (L (a₁ + a₂.val) + c) := by
        funext u
        have h0 : A.eval (a₁ + (a₂ + u.val).val) = 0 := by
          rw [← hA_rem_eval]; exact hA0 u
        rw [h0, zero_mul, add_zero]
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_add, map_add]
        ring
      rw [hfn]
      exact IsSumOfAffineProducts.of_affine (by norm_num) _ _
    have htr := hasDegLtRestriction_trans_subspace
      (f := fun x : K => (L x + c) + A.eval x * B.eval x) a₁ W₁ hdim₁ hdeg₂
    have hbound : (p.1.andSize + p.2.andSize + 1 + 1) / 2 + (A_rem.andSize + 1) ≤ k := by
      rw [hA_rem_sz]
      change (t + 1) / 2 + (k - t + 1) ≤ k
      omega
    exact le_trans (affDegCodim_le_of_has htr) hbound

/-- **Theorem B3 (`shared_formula_c4_half_bound` — Exact Tight Degree-4 Bound):**
For EVERY shared-variable multiplicative formula `F : SharedMultFormula K`:

  `affDegCodim F.eval 4 ≤ F.andSize / 2`  and  `2 * affDegCodim F.eval 4 ≤ F.andSize`. -/
theorem shared_formula_c4_half_bound_div :
    ∀ (s : ℕ) (K : Type u) [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      (F : SharedMultFormula K), F.andSize ≤ s →
      affDegCodim F.eval 4 ≤ F.andSize / 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro K _ _ _ F hFs
    obtain ⟨G, hGeval, hGsz, hGmin⟩ := F.exists_minFormula
    rw [← hGeval]
    suffices hG : affDegCodim G.eval 4 ≤ G.andSize / 2 by
      exact le_trans hG (Nat.div_le_div_right hGsz)
    by_cases hlt : G.andSize < s
    · exact ih G.andSize hlt K G le_rfl
    have hGs : G.andSize = s := by omega
    by_cases hs2 : s ≤ 2
    · refine le_trans (affDegCodim_le_of_has ⟨0, ⊤, by rw [finrank_top, add_zero], ?_⟩) (Nat.zero_le _)
      have hdeg := G.eval_isSumOfAffineProducts.mono (by omega : G.andSize + 1 ≤ 3)
      have hfn : (fun w : (⊤ : Submodule F2 K) => G.eval (0 + w.val)) =
          fun w => G.eval ((⊤ : Submodule F2 K).subtype w) := by funext w; simp
      rw [hfn]
      exact isSumOfAffineProducts_comp_linear hdeg (⊤ : Submodule F2 K).subtype
    -- Now `s ≥ 3`: flatten top-level XORs of minimal-size `G`!
    let L := (G.flattenXor).1
    let c := (G.flattenXor).2.1
    let terms := (G.flattenXor).2.2
    have hterms_sz : SharedMultFormula.sumPairSize terms = G.andSize := G.flattenXor_andSize
    have hterms_eval : ∀ x : K, (L x + c) + SharedMultFormula.evalPairList terms x = G.eval x :=
      G.flattenXor_eval
    match hts : terms with
    | [] =>
      simp [SharedMultFormula.sumPairSize] at hterms_sz; omega
    | [(A, B)] =>
      have hmem : (A, B) ∈ (G.flattenXor).2.2 := by
        change (A, B) ∈ terms; rw [hts]; exact List.mem_cons_self ..
      have hAB_min : (SharedMultFormula.mul A B).IsMinFormula := hGmin.mem_flattenXor_min hmem
      have hAB_sz : A.andSize + B.andSize + 1 = s := by
        simpa [SharedMultFormula.sumPairSize, SharedMultFormula.pairSize, hGs] using hterms_sz
      have hG_form : G.eval = fun x : K => (L x + c) + A.eval x * B.eval x := by
        funext x
        rw [← hterms_eval x]
        simp [SharedMultFormula.evalPairList]
      rw [hG_form, hGs]
      -- Case 1: `min(A.andSize, B.andSize) + 1 ≤ s / 2` -> force smaller factor to `0` via Theorem B1!
      by_cases hA_sm : A.andSize + 1 ≤ s / 2
      · obtain ⟨a, W, hdim, hA0⟩ := shared_formula_hasConstRestriction A hAB_min.nonConst_mul_left.1
        refine le_trans (affDegCodim_le_of_has ⟨a, W, by omega, ?_⟩) hA_sm
        have hfn : (fun w : W => (L (a + w.val) + c) + A.eval (a + w.val) * B.eval (a + w.val)) =
            fun w : W => (L.comp W.subtype) w + (L a + c) := by
          funext w; rw [hA0 w, zero_mul, add_zero, LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
        rw [hfn]
        exact IsSumOfAffineProducts.of_affine (by norm_num) _ _
      by_cases hB_sm : B.andSize + 1 ≤ s / 2
      · obtain ⟨a, W, hdim, hB0⟩ := shared_formula_hasConstRestriction B hAB_min.nonConst_mul_right.1
        refine le_trans (affDegCodim_le_of_has ⟨a, W, by omega, ?_⟩) hB_sm
        have hfn : (fun w : W => (L (a + w.val) + c) + A.eval (a + w.val) * B.eval (a + w.val)) =
            fun w : W => (L.comp W.subtype) w + (L a + c) := by
          funext w; rw [hB0 w, mul_zero, add_zero, LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
        rw [hfn]
        exact IsSumOfAffineProducts.of_affine (by norm_num) _ _
      -- Otherwise, `s = 2 * k + 1` with `k = s / 2 ≥ 1` and `A.andSize = B.andSize = k`!
      set k := s / 2
      have hAk : A.andSize = k := by omega
      have hBk : B.andSize = k := by omega
      have hk_lt : k < s := by omega
      have hIH_k : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
          (H : SharedMultFormula U), H.andSize ≤ k → affDegCodim H.eval 4 ≤ H.andSize / 2 :=
        fun U _ _ _ H hH => ih k hk_lt U H hH
      -- Subcase (a): some top-level term in `A` or `B` has size `≥ 2`!
      by_cases hA_big : ∃ p ∈ (A.flattenXor).2.2, 2 ≤ SharedMultFormula.pairSize p
      · rcases hA_big with ⟨p, hp_mem, hp_ge2⟩
        exact shared_formula_c4_subcase_a L c A B hAk hBk hAB_min.of_mul_left p hp_mem hp_ge2 hIH_k
      by_cases hB_big : ∃ p ∈ (B.flattenXor).2.2, 2 ≤ SharedMultFormula.pairSize p
      · rcases hB_big with ⟨p, hp_mem, hp_ge2⟩
        have hswap : (fun x : K => (L x + c) + A.eval x * B.eval x) =
            fun x : K => (L x + c) + B.eval x * A.eval x := funext fun x => by ring
        rw [hswap]
        exact shared_formula_c4_subcase_a L c B A hBk hAk hAB_min.of_mul_right p hp_mem hp_ge2 hIH_k
      -- Subcase (b): every top-level term in `B` has size `< 2` (so `deg B ≤ 2`); linearize `A` at codim `k`!
      push Not at hB_big
      have hB_deg2 : IsSumOfAffineProducts 2 B.eval := by
        have hB_eq : B.eval = (SharedMultFormula.ofXorList (B.flattenXor).1 (B.flattenXor).2.1
            (B.flattenXor).2.2).eval := by
          funext x; rw [SharedMultFormula.ofXorList_eval, B.flattenXor_eval]
        rw [hB_eq]
        exact SharedMultFormula.ofXorList_isSumOfAffineProducts _ _ _ (by norm_num) (fun p hp => hB_big p hp)
      obtain ⟨W, hdimW, LA, cA, hAaff⟩ := shared_formula_point_linearize A 0
      refine affDegCodim_le_of_has ⟨0, W, by rw [hAk] at hdimW; exact hdimW, ?_⟩
      have hL_deg : IsSumOfAffineProducts 3 (fun w : W => L (0 + w.val) + c) := by
        have hfn : (fun w : W => L (0 + w.val) + c) = fun w => (L.comp W.subtype) w + c := by
          funext w; simp
        rw [hfn]
        exact IsSumOfAffineProducts.of_affine (by norm_num) _ _
      have hA_deg1 : IsSumOfAffineProducts 1 (fun w : W => A.eval (0 + w.val)) := by
        have hfn : (fun w : W => A.eval (0 + w.val)) = fun w => LA w + cA := funext hAaff
        rw [hfn]
        exact IsSumOfAffineProducts.of_affine le_rfl LA cA
      have hB_deg2_W : IsSumOfAffineProducts 2 (fun w : W => B.eval (0 + w.val)) := by
        have hfn : (fun w : W => B.eval (0 + w.val)) = fun w => B.eval (W.subtype w) := by
          funext w; simp
        rw [hfn]
        exact isSumOfAffineProducts_comp_linear hB_deg2 W.subtype
      exact hL_deg.add (hA_deg1.mul hB_deg2_W)
    | p₁ :: p₂ :: rest =>
      let G₁ : SharedMultFormula K := .mul p₁.1 p₁.2
      let G₂ : SharedMultFormula K := SharedMultFormula.ofXorList L c (p₂ :: rest)
      have hs1_pos : 1 ≤ G₁.andSize := by simp [G₁, SharedMultFormula.andSize]
      have hs2_pos : 1 ≤ G₂.andSize := by
        simp only [G₂, SharedMultFormula.ofXorList_andSize, SharedMultFormula.sumPairSize,
          List.map_cons, List.sum_cons, SharedMultFormula.pairSize]
        omega
      have hsum_sz : G₁.andSize + G₂.andSize = G.andSize := by
        rw [← hterms_sz]
        simp [G₁, G₂, SharedMultFormula.andSize, SharedMultFormula.ofXorList_andSize,
          SharedMultFormula.sumPairSize, SharedMultFormula.pairSize]
      have h1 := ih G₁.andSize (by omega) K G₁ le_rfl
      obtain ⟨a₁, W₁, hdim₁, hdeg₁⟩ := affDegCodim_spec G₁.eval 4
      let G₂' : SharedMultFormula W₁ := G₂.restrictSub a₁ W₁
      have hG2'_sz : G₂'.andSize = G₂.andSize := G₂.restrictSub_andSize a₁ W₁
      have h2 := ih G₂.andSize (by omega) W₁ G₂' (le_of_eq hG2'_sz)
      obtain ⟨a₂, W₂, hdim₂, hdeg₂⟩ := affDegCodim_spec G₂'.eval 4
      let W : Submodule F2 K := W₂.map W₁.subtype
      let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ :=
        Submodule.finrank_map_subtype_eq W₁ W₂
      have hcod_sum : affDegCodim G₁.eval 4 + affDegCodim G₂'.eval 4 ≤ G.andSize / 2 := by omega
      refine le_trans (affDegCodim_le_of_has ⟨a₁ + a₂.val, W, by omega, ?_⟩) hcod_sum
      have hG1_on_W : IsSumOfAffineProducts 3 (fun w : W => G₁.eval (a₁ + a₂.val + w.val)) := by
        rcases hdeg₁ with ⟨N, m, Lf, cf, hm, hEq⟩
        dsimp only at hEq
        let ιW : W →ₗ[F2] W₁ := W₂.subtype.comp e.symm.toLinearMap
        refine ⟨N, m, fun i j => (Lf i j).comp ιW, fun i j => Lf i j a₂ + cf i j, hm, fun w => ?_⟩
        dsimp only
        have hw_eq : a₁ + a₂.val + w.val = a₁ + (a₂ + ιW w).val := by
          have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          have hval : (e (e.symm w)).val = (ιW w).val := rfl
          rw [← hew, hval, add_assoc]; rfl
        rw [hw_eq, hEq (a₂ + ιW w)]
        refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        simp only [LinearMap.comp_apply, map_add]; ring
      have hG2_on_W : IsSumOfAffineProducts 3 (fun w : W => G₂.eval (a₁ + a₂.val + w.val)) := by
        have hpull := isSumOfAffineProducts_comp_linear hdeg₂ e.symm.toLinearMap
        have hfn : (fun w : W => G₂.eval (a₁ + a₂.val + w.val)) =
            fun w : W => G₂'.eval (a₂ + (e.symm w).val) := by
          funext w
          rw [G₂.restrictSub_eval]
          have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
          have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
          rw [← hew, hval, add_assoc]; rfl
        rw [hfn]; exact hpull
      have hG_eq : (fun w : W => G.eval (a₁ + a₂.val + w.val)) =
          fun w : W => G₁.eval (a₁ + a₂.val + w.val) + G₂.eval (a₁ + a₂.val + w.val) := by
        funext w
        rw [← hterms_eval (a₁ + a₂.val + w.val)]
        simp only [G₁, G₂, SharedMultFormula.eval, SharedMultFormula.ofXorList_eval,
          SharedMultFormula.evalPairList, List.map_cons, List.sum_cons]
        ring
      rw [hG_eq]
      exact hG1_on_W.add hG2_on_W

theorem shared_formula_c4_half_bound {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (F : SharedMultFormula K) :
    2 * affDegCodim F.eval 4 ≤ F.andSize := by
  have h := shared_formula_c4_half_bound_div F.andSize K F le_rfl
  omega

end PartB_Theorems2And3

section PartB_Theorem4_DynamicResimplification

universe u

private lemma nat_half_succ_le_mu_mul {M t : ℕ} (hM : 2 ≤ M) (ht : M ≤ t) :
    (((t + 1) / 2 : ℕ) : ℚ) ≤ (1 / 2 + 1 / (2 * (M : ℚ))) * (t : ℚ) := by
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hMt : (M : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have hq : 2 * ((t + 1) / 2) ≤ t + 1 := Nat.mul_div_le (t + 1) 2
  have hq_rat : (2 : ℚ) * (((t + 1) / 2 : ℕ) : ℚ) ≤ (t : ℚ) + 1 := by exact_mod_cast hq
  have h1 : (1 : ℚ) ≤ (t : ℚ) / (M : ℚ) := (one_le_div hM_pos).mpr hMt
  have hring : (1 / 2 + 1 / (2 * (M : ℚ))) * (t : ℚ) = (t : ℚ) / 2 + ((t : ℚ) / (M : ℚ)) / 2 := by
    field_simp
  linarith

private lemma isSumOfAffineProducts_translate_subspace {K : Type u} [AddCommGroup K] [Module F2 K]
    {d : ℕ} {f : K → F2} {a₁ : K} {W₁ : Submodule F2 K}
    (hdeg : IsSumOfAffineProducts d (fun w : W₁ => f (a₁ + w.val)))
    (a₂ : W₁) (W₂ : Submodule F2 W₁) :
    IsSumOfAffineProducts d (fun w : (W₂.map W₁.subtype : Submodule F2 K) => f (a₁ + a₂.val + w.val)) := by
  let W : Submodule F2 K := W₂.map W₁.subtype
  let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
  let ιW : W →ₗ[F2] W₁ := W₂.subtype.comp e.symm.toLinearMap
  rcases hdeg with ⟨N, m, Lf, cf, hm, hEq⟩
  dsimp only at hEq
  refine ⟨N, m, fun i j => (Lf i j).comp ιW, fun i j => Lf i j a₂ + cf i j, hm, fun w => ?_⟩
  dsimp only
  have hw_eq : a₁ + a₂.val + w.val = a₁ + (a₂ + ιW w).val := by
    have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
    have hval : (e (e.symm w)).val = (ιW w).val := rfl
    rw [← hew, hval, add_assoc]; rfl
  rw [hw_eq, hEq (a₂ + ιW w)]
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

/-- **Complete Dynamic Re-Simplification Drain (`dynamic_drain_big`):**
Given a low-degree part `Q_cur` (`IsSumOfAffineProducts M`) and a list `B_cur` of minimal-size
AND-rooted pairs of size `≥ M`, iteratively kills big pairs and re-simplifies each surviving pair
individually until `B_cur` is empty, achieving exact monotone budget `s_paid ≤ sumPairSize B_cur`,
`s_paid + Q_fin.andSize ≤ Q_cur.andSize + sumPairSize B_cur`, `codim ≤ μ * s_paid`, and
`IsSumOfAffineProducts M Q_fin.eval`. -/
private lemma dynamic_drain_big {M : ℕ} (hM : 2 ≤ M) :
    ∀ (b_bound : ℕ) (K : Type u) [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      (Q_cur : SharedMultFormula K)
      (B_cur : List (SharedMultFormula K × SharedMultFormula K)),
      SharedMultFormula.sumPairSize B_cur ≤ b_bound →
      IsSumOfAffineProducts M Q_cur.eval →
      (∀ p ∈ B_cur, M ≤ SharedMultFormula.pairSize p ∧
        (SharedMultFormula.mul p.1 p.2).IsMinFormula) →
      ∃ (a : K) (W : Submodule F2 K) (s_paid c : ℕ) (Q_fin : SharedMultFormula W),
        s_paid ≤ SharedMultFormula.sumPairSize B_cur ∧
        s_paid + Q_fin.andSize ≤ Q_cur.andSize + SharedMultFormula.sumPairSize B_cur ∧
        Module.finrank F2 K ≤ Module.finrank F2 W + c ∧
        (c : ℚ) ≤ (1 / 2 + 1 / (2 * (M : ℚ))) * (s_paid : ℚ) ∧
        IsSumOfAffineProducts M Q_fin.eval ∧
        ∀ w : W, Q_fin.eval w = Q_cur.eval (a + w.val) + SharedMultFormula.evalPairList B_cur (a + w.val) := by
  intro b_bound
  induction b_bound using Nat.strong_induction_on with
  | h b_bound ih =>
    intro K _ _ _ Q_cur B_cur hB_le hQ_deg hB_big
    match B_cur with
    | [] =>
      refine ⟨0, ⊤, 0, 0, Q_cur.restrictSub 0 ⊤, by simp, by simp [SharedMultFormula.restrictSub_andSize],
        by simp, by simp, ?_, fun w => by simp [SharedMultFormula.restrictSub_eval, SharedMultFormula.evalPairList]⟩
      have hfn : (Q_cur.restrictSub 0 ⊤).eval = fun w : (⊤ : Submodule F2 K) => Q_cur.eval ((⊤ : Submodule F2 K).subtype w) := by
        funext w; simp [SharedMultFormula.restrictSub_eval]
      rw [hfn]
      exact isSumOfAffineProducts_comp_linear hQ_deg (⊤ : Submodule F2 K).subtype
    | p :: rest =>
      have hp_big := hB_big p (List.mem_cons_self ..)
      have hp_M : M ≤ SharedMultFormula.pairSize p := hp_big.1
      have hp_min : (SharedMultFormula.mul p.1 p.2).IsMinFormula := hp_big.2
      let t := SharedMultFormula.pairSize p
      obtain ⟨a₁, W₁, hdim₁, hp_zero⟩ :=
        andRooted_zero_forcing p.1 p.2 hp_min.nonConst_mul_left.1 hp_min.nonConst_mul_right.1
      let c₁ : ℕ := (t + 1) / 2
      have hc₁_rat : (c₁ : ℚ) ≤ (1 / 2 + 1 / (2 * (M : ℚ))) * (t : ℚ) :=
        nat_half_succ_le_mu_mul hM hp_M
      let rest_sub := rest.map (fun q => (q.1.restrictSub a₁ W₁, q.2.restrictSub a₁ W₁))
      obtain ⟨Q_add, B_next, hres_eval, hres_sz, hQ_add_deg, hB_next_big⟩ :=
        SharedMultFormula.resimplifyBigList rest_sub (by omega : 1 ≤ M)
      have hrest_sz : SharedMultFormula.sumPairSize rest_sub = SharedMultFormula.sumPairSize rest :=
        restrictSub_pairList_size a₁ W₁ rest
      have hB_cons_sz : SharedMultFormula.sumPairSize (p :: rest) = t + SharedMultFormula.sumPairSize rest := rfl
      have hB_next_lt : SharedMultFormula.sumPairSize B_next < b_bound := by
        have h1 : SharedMultFormula.sumPairSize B_next ≤ SharedMultFormula.sumPairSize rest := by omega
        omega
      let Q_next : SharedMultFormula W₁ := .xor (Q_cur.restrictSub a₁ W₁) Q_add
      have hQ_cur_sub_deg : IsSumOfAffineProducts M (Q_cur.restrictSub a₁ W₁).eval := by
        have h1 : IsSumOfAffineProducts M (fun w : W₁ => Q_cur.eval (a₁ + w.val)) := by
          rcases hQ_deg with ⟨N, m, Lf, cf, hm, hEq⟩
          refine ⟨N, m, fun i j => (Lf i j).comp W₁.subtype, fun i j => Lf i j a₁ + cf i j, hm, fun w => ?_⟩
          dsimp only
          rw [hEq (a₁ + w.val)]
          refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
          simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
        have hfn : (Q_cur.restrictSub a₁ W₁).eval = fun w : W₁ => Q_cur.eval (a₁ + w.val) :=
          funext (Q_cur.restrictSub_eval a₁ W₁)
        rw [hfn]; exact h1
      have hQ_next_deg : IsSumOfAffineProducts M Q_next.eval := hQ_cur_sub_deg.add hQ_add_deg
      obtain ⟨a₂, W₂, s_paid₂, c₂, Q_fin₂, hs₂_le, hbud₂, hdim₂, hc₂_rat, hQ_fin_deg, hQ_fin_eval⟩ :=
        ih (SharedMultFormula.sumPairSize B_next) hB_next_lt W₁ Q_next B_next le_rfl hQ_next_deg hB_next_big
      -- Compose subspaces `a₁ + a₂ + (W₂.map W₁.subtype)`
      let W : Submodule F2 K := W₂.map W₁.subtype
      let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ :=
        Submodule.finrank_map_subtype_eq W₁ W₂
      let Q_fin : SharedMultFormula W := Q_fin₂.restrictAffine 0 e.symm.toLinearMap
      have hQ_fin_sz : Q_fin.andSize = Q_fin₂.andSize := Q_fin₂.restrictAffine_andSize 0 e.symm.toLinearMap
      have hQ_fin_deg' : IsSumOfAffineProducts M Q_fin.eval := by
        have hfn : Q_fin.eval = fun w : W => Q_fin₂.eval (e.symm.toLinearMap w) := by
          funext w; simp [Q_fin, SharedMultFormula.restrictAffine_eval]
        rw [hfn]
        exact isSumOfAffineProducts_comp_linear hQ_fin_deg e.symm.toLinearMap
      refine ⟨a₁ + a₂.val, W, t + s_paid₂, c₁ + c₂, Q_fin, ?_, ?_, ?_, ?_, hQ_fin_deg', fun w => ?_⟩
      · omega
      · have hQn_sz : Q_next.andSize = Q_cur.andSize + Q_add.andSize := by
          simp [Q_next, SharedMultFormula.andSize, SharedMultFormula.restrictSub_andSize]
        omega
      · change Module.finrank F2 K ≤ Module.finrank F2 W₁ + c₁ at hdim₁
        omega
      · push_cast; linarith
      · have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
        have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
        have hpt : a₁ + a₂.val + w.val = a₁ + (a₂ + (e.symm w).val).val := by
          rw [← hew, hval, add_assoc]; rfl
        have hqf : Q_fin.eval w = Q_fin₂.eval (e.symm w) := by
          simp [Q_fin, SharedMultFormula.restrictAffine_eval]
        rw [hqf, hQ_fin_eval (e.symm w), hpt]
        have hqn : Q_next.eval (a₂ + (e.symm w).val) =
            Q_cur.eval (a₁ + (a₂ + (e.symm w).val).val) + Q_add.eval (a₂ + (e.symm w).val) := by
          simp [Q_next, SharedMultFormula.eval, SharedMultFormula.restrictSub_eval]
        rw [hqn, add_assoc, ← hres_eval (a₂ + (e.symm w).val), restrictSub_pairList_eval]
        have hz : p.1.eval (a₁ + (a₂ + (e.symm w).val).val) *
            p.2.eval (a₁ + (a₂ + (e.symm w).val).val) = 0 := hp_zero (a₂ + (e.symm w).val)
        change _ = Q_cur.eval (a₁ + (a₂ + (e.symm w).val).val) +
          (p.1.eval (a₁ + (a₂ + (e.symm w).val).val) * p.2.eval (a₁ + (a₂ + (e.symm w).val).val) +
            SharedMultFormula.evalPairList rest (a₁ + (a₂ + (e.symm w).val).val))
        rw [hz, zero_add]

/-- Wrapper draining ALL terms of size `≥ M` from an arbitrary formula `G`. -/
private lemma dynamic_drain_formula {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (G : SharedMultFormula K) {M : ℕ} (hM : 2 ≤ M) :
    ∃ (a : K) (W : Submodule F2 K) (s_paid c : ℕ) (G_fin : SharedMultFormula W),
      s_paid + G_fin.andSize ≤ G.andSize ∧
      Module.finrank F2 K ≤ Module.finrank F2 W + c ∧
      (c : ℚ) ≤ (1 / 2 + 1 / (2 * (M : ℚ))) * (s_paid : ℚ) ∧
      IsSumOfAffineProducts M G_fin.eval ∧
      ∀ w : W, G_fin.eval w = G.eval (a + w.val) := by
  let L := (G.flattenXor).1
  let cG := (G.flattenXor).2.1
  let terms := (G.flattenXor).2.2
  obtain ⟨Q_add, B_init, hres_eval, hres_sz, hQ_deg, hB_big⟩ :=
    SharedMultFormula.resimplifyBigList terms (by omega : 1 ≤ M)
  let Q₀ : SharedMultFormula K := .xor (.aff L cG) Q_add
  have hQ₀_deg : IsSumOfAffineProducts M Q₀.eval :=
    (IsSumOfAffineProducts.of_affine (by omega : 1 ≤ M) L cG).add hQ_deg
  have hQ₀_sz : Q₀.andSize = Q_add.andSize := by simp [Q₀, SharedMultFormula.andSize]
  obtain ⟨a, W, s_paid, c, G_fin, _, hbud, hdim, hc_rat, hGf_deg, hGf_eval⟩ :=
    dynamic_drain_big hM (SharedMultFormula.sumPairSize B_init) K Q₀ B_init le_rfl hQ₀_deg hB_big
  refine ⟨a, W, s_paid, c, G_fin, ?_, hdim, hc_rat, hGf_deg, fun w => ?_⟩
  · have hG_sz : SharedMultFormula.sumPairSize terms = G.andSize := G.flattenXor_andSize
    omega
  · rw [hGf_eval w]
    change (L (a + w.val) + cG) + Q_add.eval (a + w.val) +
        SharedMultFormula.evalPairList B_init (a + w.val) = G.eval (a + w.val)
    rw [add_assoc, ← hres_eval (a + w.val)]
    exact G.flattenXor_eval (a + w.val)

/-- **Dynamic Hold-Back Re-Simplification Loop (`dynamic_holdback_loop`):**
Iteratively kills big terms (`≥ M`) while `s_Q + s_dead < q₀ K`, `s_B > 2 δ K`, and `|B| ≥ 2`,
re-simplifying surviving big terms individually and maintaining `s_paid ≤ (1 - δ) K` throughout! -/
private lemma dynamic_holdback_loop {M : ℕ} (hM : 2 ≤ M) (K_sz : ℕ) {q₀ δ : ℚ}
    (hδ_pos : 0 < δ) :
    ∀ (b_bound : ℕ) (K : Type u) [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      (Q_cur : SharedMultFormula K)
      (B_cur : List (SharedMultFormula K × SharedMultFormula K))
      (s_paid_init : ℕ),
      SharedMultFormula.sumPairSize B_cur ≤ b_bound →
      IsSumOfAffineProducts M Q_cur.eval →
      (∀ p ∈ B_cur, M ≤ SharedMultFormula.pairSize p ∧
        (SharedMultFormula.mul p.1 p.2).IsMinFormula) →
      s_paid_init + Q_cur.andSize + SharedMultFormula.sumPairSize B_cur ≤ K_sz →
      (s_paid_init : ℚ) ≤ (1 - δ) * (K_sz : ℚ) →
      ∃ (a : K) (W : Submodule F2 K) (s_paid_add c : ℕ) (Q_fin : SharedMultFormula W)
        (B_fin : List (SharedMultFormula W × SharedMultFormula W)),
        Module.finrank F2 K ≤ Module.finrank F2 W + c ∧
        (c : ℚ) ≤ (1 / 2 + 1 / (2 * (M : ℚ))) * (s_paid_add : ℚ) ∧
        (s_paid_init + s_paid_add) + Q_fin.andSize + SharedMultFormula.sumPairSize B_fin ≤ K_sz ∧
        (((s_paid_init + s_paid_add : ℕ) : ℚ)) ≤ (1 - δ) * (K_sz : ℚ) ∧
        IsSumOfAffineProducts M Q_fin.eval ∧
        (∀ p ∈ B_fin, M ≤ SharedMultFormula.pairSize p ∧
          (SharedMultFormula.mul p.1 p.2).IsMinFormula) ∧
        (∀ w : W, Q_fin.eval w + SharedMultFormula.evalPairList B_fin w =
          Q_cur.eval (a + w.val) + SharedMultFormula.evalPairList B_cur (a + w.val)) ∧
        ( (q₀ * (K_sz : ℚ) ≤ (K_sz : ℚ) - ((s_paid_init + s_paid_add : ℕ) : ℚ) -
            (SharedMultFormula.sumPairSize B_fin : ℚ)) ∨
          ((K_sz : ℚ) - ((s_paid_init + s_paid_add : ℕ) : ℚ) -
            (SharedMultFormula.sumPairSize B_fin : ℚ) < q₀ * (K_sz : ℚ) ∧
            (SharedMultFormula.sumPairSize B_fin : ℚ) ≤ 2 * δ * (K_sz : ℚ)) ∨
          ((K_sz : ℚ) - ((s_paid_init + s_paid_add : ℕ) : ℚ) -
            (SharedMultFormula.sumPairSize B_fin : ℚ) < q₀ * (K_sz : ℚ) ∧
            2 * δ * (K_sz : ℚ) < (SharedMultFormula.sumPairSize B_fin : ℚ) ∧
            ∃ X Y, B_fin = [(X, Y)]) ) := by
  intro b_bound
  induction b_bound using Nat.strong_induction_on with
  | h b_bound ih =>
    intro K _ _ _ Q_cur B_cur s_paid_init hB_le hQ_deg hB_big hbudget hpaid_le
    -- Helper: lift current state `(Q_cur, B_cur)` trivially onto `(0, ⊤)` when exiting immediately
    have hstop_lift :
        ∃ (Q_top : SharedMultFormula (⊤ : Submodule F2 K))
          (B_top : List (SharedMultFormula (⊤ : Submodule F2 K) × SharedMultFormula (⊤ : Submodule F2 K))),
          Q_top.andSize = Q_cur.andSize ∧
          SharedMultFormula.sumPairSize B_top = SharedMultFormula.sumPairSize B_cur ∧
          IsSumOfAffineProducts M Q_top.eval ∧
          (∀ p ∈ B_top, M ≤ SharedMultFormula.pairSize p ∧
            (SharedMultFormula.mul p.1 p.2).IsMinFormula) ∧
          (∀ w : (⊤ : Submodule F2 K), Q_top.eval w + SharedMultFormula.evalPairList B_top w =
            Q_cur.eval (0 + w.val) + SharedMultFormula.evalPairList B_cur (0 + w.val)) ∧
          (B_cur.length = 1 → ∃ X Y, B_top = [(X, Y)]) := by
      let eTop : (⊤ : Submodule F2 K) ≃ₗ[F2] K := Submodule.topEquiv
      let Q_top := Q_cur.restrictSub 0 ⊤
      let B_top := B_cur.map (fun p => (p.1.restrictSub 0 ⊤, p.2.restrictSub 0 ⊤))
      refine ⟨Q_top, B_top, Q_cur.restrictSub_andSize 0 ⊤, restrictSub_pairList_size 0 ⊤ B_cur,
        ?_, ?_, fun w => ?_, ?_⟩
      · have hfn : Q_top.eval = fun w : (⊤ : Submodule F2 K) => Q_cur.eval ((⊤ : Submodule F2 K).subtype w) := by
          funext w; simp [Q_top, SharedMultFormula.restrictSub_eval]
        rw [hfn]; exact isSumOfAffineProducts_comp_linear hQ_deg (⊤ : Submodule F2 K).subtype
      · intro p hp
        rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩
        have h0 := hB_big p0 hp0
        refine ⟨by simpa [SharedMultFormula.pairSize, SharedMultFormula.restrictSub_andSize] using h0.1, ?_⟩
        intro G hG
        let G0 : SharedMultFormula K := G.restrictAffine 0 eTop.symm.toLinearMap
        have hG0_eval : G0.eval = (SharedMultFormula.mul p0.1 p0.2).eval := by
          funext x
          have h1 : G0.eval x = G.eval (eTop.symm x) := by
            simp [G0, SharedMultFormula.restrictAffine_eval]
          rw [h1, hG]
          simp [SharedMultFormula.eval, SharedMultFormula.restrictSub_eval, eTop]
        have hle := h0.2 G0 hG0_eval
        have hsz0 : G0.andSize = G.andSize := G.restrictAffine_andSize 0 eTop.symm.toLinearMap
        simp only [SharedMultFormula.andSize, SharedMultFormula.restrictSub_andSize] at hle ⊢
        omega
      · simp [Q_top, B_top, SharedMultFormula.restrictSub_eval, restrictSub_pairList_eval]
      · intro hlen
        cases B_cur with
        | nil => simp at hlen
        | cons p rest =>
          cases rest with
          | nil => exact ⟨p.1.restrictSub 0 ⊤, p.2.restrictSub 0 ⊤, rfl⟩
          | cons _ _ => simp at hlen
    -- Check Exit 1:
    by_cases hEx1 : q₀ * (K_sz : ℚ) ≤ (K_sz : ℚ) - (s_paid_init : ℚ) - (SharedMultFormula.sumPairSize B_cur : ℚ)
    · obtain ⟨Q_top, B_top, hQsz, hBsz, hQdeg, hBbig, hEval, _⟩ := hstop_lift
      refine ⟨0, ⊤, 0, 0, Q_top, B_top, by simp, by simp, by omega, by simpa using hpaid_le,
        hQdeg, hBbig, hEval, Or.inl (by simpa [hBsz] using hEx1)⟩
    push Not at hEx1
    -- Check Exit 2:
    by_cases hEx2 : (SharedMultFormula.sumPairSize B_cur : ℚ) ≤ 2 * δ * (K_sz : ℚ)
    · obtain ⟨Q_top, B_top, hQsz, hBsz, hQdeg, hBbig, hEval, _⟩ := hstop_lift
      refine ⟨0, ⊤, 0, 0, Q_top, B_top, by simp, by simp, by omega, by simpa using hpaid_le,
        hQdeg, hBbig, hEval, Or.inr (Or.inl ⟨by simpa [hBsz] using hEx1, by simpa [hBsz] using hEx2⟩)⟩
    push Not at hEx2
    -- Check Exit 3 (`B_cur.length = 1`):
    by_cases hEx3 : B_cur.length = 1
    · obtain ⟨Q_top, B_top, hQsz, hBsz, hQdeg, hBbig, hEval, hSingle⟩ := hstop_lift
      refine ⟨0, ⊤, 0, 0, Q_top, B_top, by simp, by simp, by omega, by simpa using hpaid_le,
        hQdeg, hBbig, hEval,
        Or.inr (Or.inr ⟨by simpa [hBsz] using hEx1, by simpa [hBsz] using hEx2, hSingle hEx3⟩)⟩
    -- Otherwise: `sB > 2 * δ * K_sz ≥ 0`, so `B_cur` has at least 2 elements!
    -- Pick a term `p ∈ B_cur` such that `(sumPairSize B_cur - pairSize p : ℚ) > δ * K_sz`!
    have hex_pick : ∃ p ∈ B_cur,
        δ * (K_sz : ℚ) < ((SharedMultFormula.sumPairSize B_cur - SharedMultFormula.pairSize p : ℕ) : ℚ) := by
      by_cases hsm : ∃ p ∈ B_cur, (SharedMultFormula.pairSize p : ℚ) ≤ δ * (K_sz : ℚ)
      · rcases hsm with ⟨p, hp_mem, hp_le⟩
        rcases List.append_of_mem hp_mem with ⟨pref, suff, hsp⟩
        have hle_sum : SharedMultFormula.pairSize p ≤ SharedMultFormula.sumPairSize B_cur := by
          rw [hsp, SharedMultFormula.sumPairSize_append]
          change SharedMultFormula.pairSize p ≤
            SharedMultFormula.sumPairSize pref + (SharedMultFormula.pairSize p + SharedMultFormula.sumPairSize suff)
          omega
        refine ⟨p, hp_mem, ?_⟩
        rw [Nat.cast_sub hle_sum]
        linarith
      · push Not at hsm
        match B_cur with
        | [] =>
          simp only [SharedMultFormula.sumPairSize, List.map_nil, List.sum_nil, Nat.cast_zero] at hEx2
          have hK0 : (0 : ℚ) ≤ (K_sz : ℚ) := Nat.cast_nonneg K_sz
          nlinarith
        | [_] => simp at hEx3
        | p₁ :: p₂ :: rest =>
          have hp₂_gt : δ * (K_sz : ℚ) < (SharedMultFormula.pairSize p₂ : ℚ) :=
            hsm p₂ (List.mem_cons_of_mem p₁ (List.mem_cons_self ..))
          refine ⟨p₁, List.mem_cons_self .., ?_⟩
          have hsub : SharedMultFormula.pairSize p₂ ≤
              SharedMultFormula.sumPairSize (p₁ :: p₂ :: rest) - SharedMultFormula.pairSize p₁ := by
            change SharedMultFormula.pairSize p₂ ≤
              (SharedMultFormula.pairSize p₁ + (SharedMultFormula.pairSize p₂ +
                SharedMultFormula.sumPairSize rest)) - SharedMultFormula.pairSize p₁
            omega
          have hsub_rat : (SharedMultFormula.pairSize p₂ : ℚ) ≤
              ((SharedMultFormula.sumPairSize (p₁ :: p₂ :: rest) - SharedMultFormula.pairSize p₁ : ℕ) : ℚ) := by
            exact_mod_cast hsub
          linarith
    rcases hex_pick with ⟨p, hp_mem, hrem_gt⟩
    have hp_big := hB_big p hp_mem
    have hp_M : M ≤ SharedMultFormula.pairSize p := hp_big.1
    have hp_min : (SharedMultFormula.mul p.1 p.2).IsMinFormula := hp_big.2
    let t := SharedMultFormula.pairSize p
    rcases List.append_of_mem hp_mem with ⟨pref, suff, hsp⟩
    have hB_sz_eq : SharedMultFormula.sumPairSize B_cur =
        SharedMultFormula.sumPairSize pref + t + SharedMultFormula.sumPairSize suff := by
      rw [hsp, SharedMultFormula.sumPairSize_append]
      change SharedMultFormula.sumPairSize pref + (t + SharedMultFormula.sumPairSize suff) = _
      omega
    have hrem_eq : SharedMultFormula.sumPairSize (pref ++ suff) =
        SharedMultFormula.sumPairSize B_cur - t := by
      rw [SharedMultFormula.sumPairSize_append]; omega
    -- Kill `p.1 * p.2 = 0` via Lemma 1.1 at codim `c₁ ≤ (t + 1)/2 ≤ μ * t`!
    obtain ⟨a₁, W₁, hdim₁, hp_zero⟩ :=
      andRooted_zero_forcing p.1 p.2 hp_min.nonConst_mul_left.1 hp_min.nonConst_mul_right.1
    let c₁ : ℕ := (t + 1) / 2
    have hc₁_rat : (c₁ : ℚ) ≤ (1 / 2 + 1 / (2 * (M : ℚ))) * (t : ℚ) :=
      nat_half_succ_le_mu_mul hM hp_M
    let rem_sub := (pref ++ suff).map (fun q => (q.1.restrictSub a₁ W₁, q.2.restrictSub a₁ W₁))
    obtain ⟨Q_add, B_next, hres_eval, hres_sz, hQ_add_deg, hB_next_big⟩ :=
      SharedMultFormula.resimplifyBigList rem_sub (by omega : 1 ≤ M)
    have hrem_sub_sz : SharedMultFormula.sumPairSize rem_sub = SharedMultFormula.sumPairSize (pref ++ suff) :=
      restrictSub_pairList_size a₁ W₁ (pref ++ suff)
    let Q_next : SharedMultFormula W₁ := .xor (Q_cur.restrictSub a₁ W₁) Q_add
    have hQ_cur_sub_deg : IsSumOfAffineProducts M (Q_cur.restrictSub a₁ W₁).eval := by
      have h1 : IsSumOfAffineProducts M (fun w : W₁ => Q_cur.eval (a₁ + w.val)) := by
        rcases hQ_deg with ⟨N, m, Lf, cf, hm, hEq⟩
        refine ⟨N, m, fun i j => (Lf i j).comp W₁.subtype, fun i j => Lf i j a₁ + cf i j, hm, fun w => ?_⟩
        dsimp only
        rw [hEq (a₁ + w.val)]
        refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
      have hfn : (Q_cur.restrictSub a₁ W₁).eval = fun w : W₁ => Q_cur.eval (a₁ + w.val) :=
        funext (Q_cur.restrictSub_eval a₁ W₁)
      rw [hfn]; exact h1
    have hQ_next_deg : IsSumOfAffineProducts M Q_next.eval := hQ_cur_sub_deg.add hQ_add_deg
    have hQ_next_sz : Q_next.andSize = Q_cur.andSize + Q_add.andSize := by
      simp [Q_next, SharedMultFormula.andSize, SharedMultFormula.restrictSub_andSize]
    have hB_next_lt : SharedMultFormula.sumPairSize B_next < b_bound := by omega
    have hbud_next : (s_paid_init + t) + Q_next.andSize + SharedMultFormula.sumPairSize B_next ≤ K_sz := by
      omega
    have hpaid_next : (((s_paid_init + t : ℕ) : ℚ)) ≤ (1 - δ) * (K_sz : ℚ) := by
      have hsum_le : (s_paid_init + t) + (SharedMultFormula.sumPairSize B_cur - t) ≤ K_sz := by omega
      have hsum_rat : ((s_paid_init + t : ℕ) : ℚ) +
          ((SharedMultFormula.sumPairSize B_cur - t : ℕ) : ℚ) ≤ (K_sz : ℚ) := by
        exact_mod_cast hsum_le
      linarith
    obtain ⟨a₂, W₂, s_paid₂, c₂, Q_fin₂, B_fin₂, hdim₂, hc₂_rat, hbud₂, hpaid₂,
      hQ_fin_deg, hB_fin_big, hEval₂, hExit₂⟩ :=
      ih (SharedMultFormula.sumPairSize B_next) hB_next_lt W₁ Q_next B_next (s_paid_init + t)
        le_rfl hQ_next_deg hB_next_big hbud_next hpaid_next
    -- Compose subspaces `a₁ + a₂ + (W₂.map W₁.subtype)`
    let W : Submodule F2 K := W₂.map W₁.subtype
    let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
    have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ :=
      Submodule.finrank_map_subtype_eq W₁ W₂
    let Q_fin : SharedMultFormula W := Q_fin₂.restrictAffine 0 e.symm.toLinearMap
    let B_fin : List (SharedMultFormula W × SharedMultFormula W) :=
      B_fin₂.map (fun q => (q.1.restrictAffine 0 e.symm.toLinearMap, q.2.restrictAffine 0 e.symm.toLinearMap))
    have hQ_fin_sz : Q_fin.andSize = Q_fin₂.andSize := Q_fin₂.restrictAffine_andSize 0 e.symm.toLinearMap
    have hB_fin_sz : SharedMultFormula.sumPairSize B_fin = SharedMultFormula.sumPairSize B_fin₂ := by
      have hgen : ∀ l : List (SharedMultFormula W₂ × SharedMultFormula W₂),
          SharedMultFormula.sumPairSize
            (l.map (fun q => (q.1.restrictAffine 0 e.symm.toLinearMap, q.2.restrictAffine 0 e.symm.toLinearMap))) =
          SharedMultFormula.sumPairSize l := by
        intro l; induction l with
        | nil => rfl
        | cons q qs ihs =>
          simp only [List.map_cons, SharedMultFormula.sumPairSize, List.sum_cons,
            SharedMultFormula.pairSize, SharedMultFormula.restrictAffine_andSize] at ihs ⊢
          omega
      exact hgen B_fin₂
    have hQ_fin_deg' : IsSumOfAffineProducts M Q_fin.eval := by
      have hfn : Q_fin.eval = fun w : W => Q_fin₂.eval (e.symm.toLinearMap w) := by
        funext w; simp [Q_fin, SharedMultFormula.restrictAffine_eval]
      rw [hfn]; exact isSumOfAffineProducts_comp_linear hQ_fin_deg e.symm.toLinearMap
    have hB_fin_big' : ∀ q ∈ B_fin, M ≤ SharedMultFormula.pairSize q ∧
        (SharedMultFormula.mul q.1 q.2).IsMinFormula := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      have h0 := hB_fin_big q0 hq0
      refine ⟨by simpa [SharedMultFormula.pairSize, SharedMultFormula.restrictAffine_andSize] using h0.1, ?_⟩
      intro G hG
      let G0 : SharedMultFormula W₂ := G.restrictAffine 0 e.toLinearMap
      have hG0_eval : G0.eval = (SharedMultFormula.mul q0.1 q0.2).eval := by
        funext u
        have h1 : G0.eval u = G.eval (e u) := by simp [G0, SharedMultFormula.restrictAffine_eval]
        rw [h1, hG]
        simp [SharedMultFormula.eval, SharedMultFormula.restrictAffine_eval]
      have hle := h0.2 G0 hG0_eval
      have hsz0 : G0.andSize = G.andSize := G.restrictAffine_andSize 0 e.toLinearMap
      simp only [SharedMultFormula.andSize, SharedMultFormula.restrictAffine_andSize] at hle ⊢
      omega
    have hB_fin_eval : ∀ w : W, SharedMultFormula.evalPairList B_fin w =
        SharedMultFormula.evalPairList B_fin₂ (e.symm w) := by
      intro w
      have hgen : ∀ l : List (SharedMultFormula W₂ × SharedMultFormula W₂),
          SharedMultFormula.evalPairList
            (l.map (fun q => (q.1.restrictAffine 0 e.symm.toLinearMap, q.2.restrictAffine 0 e.symm.toLinearMap))) w =
          SharedMultFormula.evalPairList l (e.symm w) := by
        intro l; induction l with
        | nil => rfl
        | cons q qs ihs =>
          simp only [List.map_cons, SharedMultFormula.evalPairList, List.sum_cons,
            SharedMultFormula.restrictAffine_eval, zero_add, LinearEquiv.coe_coe] at ihs ⊢
          rw [ihs]
      exact hgen B_fin₂
    refine ⟨a₁ + a₂.val, W, t + s_paid₂, c₁ + c₂, Q_fin, B_fin, ?_, ?_, ?_, ?_,
      hQ_fin_deg', hB_fin_big', fun w => ?_, ?_⟩
    · change Module.finrank F2 K ≤ Module.finrank F2 W₁ + c₁ at hdim₁
      omega
    · push_cast; linarith
    · omega
    · have hEq : s_paid_init + (t + s_paid₂) = (s_paid_init + t) + s_paid₂ := by omega
      rw [hEq]; exact hpaid₂
    · have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
      have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
      have hpt : a₁ + a₂.val + w.val = a₁ + (a₂ + (e.symm w).val).val := by
        rw [← hew, hval, add_assoc]; rfl
      have hqf : Q_fin.eval w = Q_fin₂.eval (e.symm w) := by
        simp [Q_fin, SharedMultFormula.restrictAffine_eval]
      rw [hqf, hB_fin_eval w, hEval₂ (e.symm w), hpt]
      have hqn : Q_next.eval (a₂ + (e.symm w).val) =
          Q_cur.eval (a₁ + (a₂ + (e.symm w).val).val) + Q_add.eval (a₂ + (e.symm w).val) := by
        simp [Q_next, SharedMultFormula.eval, SharedMultFormula.restrictSub_eval]
      rw [hqn, add_assoc, ← hres_eval (a₂ + (e.symm w).val), restrictSub_pairList_eval,
        SharedMultFormula.evalPairList_append, hsp, SharedMultFormula.evalPairList_append]
      have hz : p.1.eval (a₁ + (a₂ + (e.symm w).val).val) *
          p.2.eval (a₁ + (a₂ + (e.symm w).val).val) = 0 := hp_zero (a₂ + (e.symm w).val)
      change Q_cur.eval (a₁ + (a₂ + (e.symm w).val).val) +
          (SharedMultFormula.evalPairList pref (a₁ + (a₂ + (e.symm w).val).val) +
            SharedMultFormula.evalPairList suff (a₁ + (a₂ + (e.symm w).val).val)) =
        Q_cur.eval (a₁ + (a₂ + (e.symm w).val).val) +
          (SharedMultFormula.evalPairList pref (a₁ + (a₂ + (e.symm w).val).val) +
            (p.1.eval (a₁ + (a₂ + (e.symm w).val).val) *
              p.2.eval (a₁ + (a₂ + (e.symm w).val).val) +
              SharedMultFormula.evalPairList suff (a₁ + (a₂ + (e.symm w).val).val)))
      rw [hz, zero_add]
    · have hEq : s_paid_init + (t + s_paid₂) = (s_paid_init + t) + s_paid₂ := by omega
      rw [hEq, hB_fin_sz]
      rcases hExit₂ with h1 | h2 | ⟨h3a, h3b, X, Y, h3c⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ⟨h3a, h3b, X.restrictAffine 0 e.symm.toLinearMap,
          Y.restrictAffine 0 e.symm.toLinearMap, ?_⟩)
        simp [B_fin, h3c]

/-- Certificate bundle of rational linear inequalities for one finite-`s` stage of Theorem B4's
Dynamic Re-Simplification Bootstrap `(r_prev, α_prev) ↦ (M + 2 * r_prev - 1, α)`. -/
structure DynamicBootstrapCert where
  r_prev : ℕ
  M : ℕ
  α_prev : ℚ
  α : ℚ
  q₀ : ℚ
  δ : ℚ
  γ_cut : ℚ
  hr_prev : 2 ≤ r_prev
  hM : 2 ≤ M
  hα_pos : 0 < α
  hα_le : α ≤ α_prev
  hαp_le : α_prev ≤ 1 / 2
  hq0_pos : 0 < q₀
  hδ_pos : 0 < δ
  hδ_lt : δ < 1
  hgcut_pos : 0 < γ_cut
  hgcut_lt : γ_cut < 1
  hα_eps : (1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ) < α
  h1A : (1 / 2 + 1 / (2 * (M : ℚ))) * (1 - q₀) ≤ α
  h1B : ((1 / 2 + 1 / (2 * (M : ℚ))) + (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * α_prev) / 2 +
        (1 / 2 + 1 / (2 * (M : ℚ))) * ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)) ≤ α
  h2A : (1 / 2 + 1 / (2 * (M : ℚ))) * (1 - δ) ≤ α
  h2B : ((1 / 2 + 1 / (2 * (M : ℚ))) + (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * (q₀ + 2 * δ)) / 2 +
        ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)) ≤ α
  h3a : ((1 / 2 + 1 / (2 * (M : ℚ))) + (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * (q₀ + γ_cut)) / 2 +
        ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)) ≤ α
  h3b_xs : (α + q₀) / 2 + 2 * ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)) ≤ α
  h3b_and : ((1 / 2 + 1 / (2 * (M : ℚ))) + (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * q₀) / 2 +
        ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)) ≤ α
  h3b_Pm0_le : (1 / 2 + 1 / (2 * (M : ℚ))) * (1 - γ_cut) +
        (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * q₀ ≤ α
  h3b_Pm0 : (1 - α) * ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)) ≤
        (α - ((1 / 2 + 1 / (2 * (M : ℚ))) * (1 - γ_cut) +
          (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * q₀)) *
          (α - ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)))
  h3b_col_nonneg : 0 ≤ 2 * (1 / 2 + 1 / (2 * (M : ℚ))) +
        (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * q₀ - α +
        (1 - 2 * (1 / 2 + 1 / (2 * (M : ℚ)))) * γ_cut
  h3b_col : (2 * (1 / 2 + 1 / (2 * (M : ℚ))) +
        (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * q₀ - α +
        (1 - 2 * (1 / 2 + 1 / (2 * (M : ℚ)))) * γ_cut) / 2 +
        (3 - α) * ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)) ≤ α
  h3b_y0_le : (1 / 2 + 1 / (2 * (M : ℚ))) * (1 - γ_cut / 2) +
        (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * q₀ ≤ α
  h3b_y0 : (1 - α) * ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)) ≤
        (α - ((1 / 2 + 1 / (2 * (M : ℚ))) * (1 - γ_cut / 2) +
          (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * q₀)) *
          (α - ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)))
  h3b_y1 : (1 + (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * q₀ -
        (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * α) / 2 +
        (2 + (1 - (1 / 2 + 1 / (2 * (M : ℚ)))) * (1 - α)) *
          ((1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)) ≤ α
  h3b_xi_lo :
        let μ := (1 / 2 + 1 / (2 * (M : ℚ)))
        let ε := (1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)
        let cK := μ + (1 - μ) * q₀ + ((1 - μ) * α_prev - μ) * γ_cut / 2 - (1 - μ) * α_prev - μ * α
        let cS := (1 - μ) * (α_prev - α)
        let c0 := 1 + μ - μ * α
        cK * (α - ε) + cS + c0 * ε ≤ 0
  h3b_xi_hi :
        let μ := (1 / 2 + 1 / (2 * (M : ℚ)))
        let ε := (1 : ℚ) / ((M + 2 * r_prev - 2 : ℕ) : ℚ)
        let cK := μ + (1 - μ) * q₀ + ((1 - μ) * α_prev - μ) * γ_cut / 2 - (1 - μ) * α_prev - μ * α
        let cS := (1 - μ) * (α_prev - α)
        let c0 := 1 + μ - μ * α
        cK * (1 / 2) + cS + c0 * ε ≤ 0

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

/-- Helper for Theorem B4 Subcase 3b (`b_H = 1`, Sub-branches X-II and X-I). -/
private lemma bootstrap_exit3b_bH1 (P : DynamicBootstrapCert)
    (hprev : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U),
      (affDegCodim G.eval P.r_prev : ℚ) ≤ P.α_prev * (G.andSize : ℚ))
    {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    {s K_sz K' sB x_sz y_sz c₁ q1_sz : ℕ}
    (G A B : SharedMultFormula K) (L : K →ₗ[F2] F2) (cG : F2)
    (a₁ : K) (W₁ : Submodule F2 K) (W₂ : Submodule F2 W₁)
    (X₂ Y₂ : SharedMultFormula W₂)
    (hdim₁ : Module.finrank F2 K ≤ Module.finrank F2 W₁ + c₁)
    (hdim₂ : Module.finrank F2 W₁ ≤ Module.finrank F2 W₂ + (q1_sz + 1))
    (hG_form : ∀ x : K, G.eval x = (L x + cG) + A.eval x * B.eval x)
    (hB_sz : B.andSize = K')
    (hAB_sz : K_sz + K' + 1 = s)
    (hK_le_half : (K_sz : ℚ) ≤ (s : ℚ) / 2)
    (hK_ge_lo : (P.α - (1 : ℚ) / ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ)) * (s : ℚ) ≤ (K_sz : ℚ))
    (h1_le_εs : (1 : ℚ) ≤ ((1 : ℚ) / ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ)) * (s : ℚ))
    (hsB_le_K : sB ≤ K_sz)
    (h3a_case : P.γ_cut * (K_sz : ℚ) < (sB : ℚ))
    (hX₂_sz : X₂.andSize = x_sz) (hY₂_sz : Y₂.andSize = y_sz)
    (hXY_le : x_sz ≤ y_sz) (hXY_sz : x_sz + y_sz + 1 = sB)
    (hx_small : P.α * ((K_sz + 1 : ℕ) : ℚ) <
      (1 / 2 + 1 / (2 * (P.M : ℚ))) * ((K_sz : ℚ) - (sB : ℚ)) + (x_sz : ℚ) + 1)
    (hcU2_bound : ((c₁ + (q1_sz + 1) : ℕ) : ℚ) ≤
      (1 / 2 + 1 / (2 * (P.M : ℚ))) * ((K_sz : ℚ) - (sB : ℚ)) +
        (1 - (1 / 2 + 1 / (2 * (P.M : ℚ)))) * P.q₀ * (K_sz : ℚ) + 1)
    (hcol_bound : (1 / 2 + 1 / (2 * (P.M : ℚ))) * ((K_sz : ℚ) - (sB : ℚ)) +
      (1 - (1 / 2 + 1 / (2 * (P.M : ℚ)))) * P.q₀ * (K_sz : ℚ) + (y_sz : ℚ) + 2 ≤ P.α * (s : ℚ))
    (hPm_const : ¬ ∃ cP : F2, ∀ u : W₂, X₂.eval u * Y₂.eval u = cP)
    (hA_W2_1 : ∀ u : W₂, A.eval (a₁ + u.val.val) = 1 + X₂.eval u * Y₂.eval u)
    (hgoal_A0 : ∀ (a : K) (W : Submodule F2 K) (c : ℕ),
      Module.finrank F2 K ≤ Module.finrank F2 W + c →
      (∀ w : W, A.eval (a + w.val) = 0) →
      (c : ℚ) ≤ P.α * (s : ℚ) →
      (affDegCodim G.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (s : ℚ))
    (hgoal_A1 : ∀ (a : K) (W : Submodule F2 K) (c : ℕ),
      Module.finrank F2 K ≤ Module.finrank F2 W + c →
      (∀ w : W, A.eval (a + w.val) = 1) →
      (c : ℚ) ≤ P.α * ((K_sz + 1 : ℕ) : ℚ) →
      (affDegCodim G.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (s : ℚ)) :
    (affDegCodim G.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (s : ℚ) := by
  set r : ℕ := P.M + 2 * P.r_prev - 1
  set μ : ℚ := 1 / 2 + 1 / (2 * (P.M : ℚ))
  set ε : ℚ := (1 : ℚ) / ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ)
  set cU2_K : ℚ := μ * ((K_sz : ℚ) - (sB : ℚ)) + (1 - μ) * P.q₀ * (K_sz : ℚ)
  have hM_ge2 : 2 ≤ P.M := P.hM
  have hM_pos : (0 : ℚ) < (P.M : ℚ) := by exact_mod_cast (show 0 < P.M by omega)
  have hμ_gt_half : (1 / 2 : ℚ) < μ := by
    dsimp only [μ]; have : (0 : ℚ) < 1 / (2 * (P.M : ℚ)) := by positivity
    linarith
  have hμ_le_34 : μ ≤ 3 / 4 := by
    dsimp only [μ]
    have hM2 : (2 : ℚ) ≤ (P.M : ℚ) := by exact_mod_cast hM_ge2
    have h1 : 1 / (2 * (P.M : ℚ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hμ_pos : 0 < μ := by linarith
  have h1mμ_pos : 0 < 1 - μ := by linarith
  have hμ_sub_ap : 0 < μ - (1 - μ) * P.α_prev := by nlinarith only [hμ_gt_half, h1mμ_pos, P.hαp_le]
  have hK'_eq : (K' : ℚ) = (s : ℚ) - 1 - (K_sz : ℚ) := by
    have h1_q : (K_sz : ℚ) + (K' : ℚ) + 1 = (s : ℚ) := by exact_mod_cast hAB_sz
    linarith only [h1_q]
  have h3b_y0_le : μ * (1 - P.γ_cut / 2) + (1 - μ) * P.q₀ ≤ P.α := P.h3b_y0_le
  have h3b_y0 : (1 - P.α) * ε ≤ (P.α - (μ * (1 - P.γ_cut / 2) + (1 - μ) * P.q₀)) * (P.α - ε) := P.h3b_y0
  have h3b_y1 : (1 + (1 - μ) * P.q₀ - (1 - μ) * P.α) / 2 + (2 + (1 - μ) * (1 - P.α)) * ε ≤ P.α := P.h3b_y1
  have h3b_xi_lo :
      (μ + (1 - μ) * P.q₀ + ((1 - μ) * P.α_prev - μ) * P.γ_cut / 2 - (1 - μ) * P.α_prev - μ * P.α) * (P.α - ε) +
      (1 - μ) * (P.α_prev - P.α) + (1 + μ - μ * P.α) * ε ≤ 0 := P.h3b_xi_lo
  have h3b_xi_hi :
      (μ + (1 - μ) * P.q₀ + ((1 - μ) * P.α_prev - μ) * P.γ_cut / 2 - (1 - μ) * P.α_prev - μ * P.α) * (1 / 2) +
      (1 - μ) * (P.α_prev - P.α) + (1 + μ - μ * P.α) * ε ≤ 0 := P.h3b_xi_hi
  have hlift_W2_zero : ∀ (c₃ : ℕ),
      HasConstRestriction (fun u : W₂ => A.eval (a₁ + u.val.val)) 0 c₃ →
      ((c₁ + (q1_sz + 1) + c₃ : ℕ) : ℚ) ≤ P.α * (s : ℚ) →
      (affDegCodim G.eval r : ℚ) ≤ P.α * (s : ℚ) := by
    intro c₃ hres hc_le
    have h1 : HasConstRestriction (fun w : W₁ => A.eval (a₁ + w.val)) 0 ((q1_sz + 1) + c₃) :=
      hasConstRestriction_trans_subspace (f := fun w : W₁ => A.eval (a₁ + w.val))
        0 W₂ hdim₂ (by simpa using hres)
    have h2 := hasConstRestriction_trans_subspace (f := A.eval) a₁ W₁ hdim₁ h1
    rcases h2 with ⟨aF, WF, hdimF, hAF0⟩
    exact hgoal_A0 aF WF (c₁ + (q1_sz + 1) + c₃) (by omega) hAF0 hc_le
  by_cases hX2_1 : ∀ u : W₂, X₂.eval u = 1
  · have hY2_1ex : ∃ u₀ : W₂, Y₂.eval u₀ = 1 := by
      by_contra hall; push Not at hall
      exact hPm_const ⟨0, fun u => by rw [hX2_1 u, (f2_eq_zero_or_one _).resolve_right (hall u), mul_zero]⟩
    obtain ⟨a₃, W₃, hdim₃, hY1⟩ := shared_formula_hasConstRestriction Y₂ hY2_1ex
    refine hlift_W2_zero (y_sz + 1)
      ⟨a₃, W₃, by rw [← hY₂_sz]; exact hdim₃, fun v => by
        dsimp only; rw [hA_W2_1, hX2_1, hY1 v, one_mul]; exact f2_add_self 1⟩ ?_
    push_cast at hcU2_bound ⊢; linarith only [hcU2_bound, hcol_bound]
  by_cases hY2_1 : ∀ u : W₂, Y₂.eval u = 1
  · have hX2_1ex : ∃ u₀ : W₂, X₂.eval u₀ = 1 := by
      by_contra hall; push Not at hall
      exact hPm_const ⟨0, fun u => by rw [hY2_1 u, (f2_eq_zero_or_one _).resolve_right (hall u), zero_mul]⟩
    obtain ⟨a₃, W₃, hdim₃, hX1⟩ := shared_formula_hasConstRestriction X₂ hX2_1ex
    refine hlift_W2_zero (x_sz + 1)
      ⟨a₃, W₃, by rw [← hX₂_sz]; exact hdim₃, fun v => by
        dsimp only; rw [hA_W2_1, hX1 v, hY2_1, one_mul]; exact f2_add_self 1⟩ ?_
    have hxy_q : (x_sz : ℚ) ≤ (y_sz : ℚ) := by exact_mod_cast hXY_le
    push_cast at hcU2_bound ⊢; linarith only [hcU2_bound, hcol_bound, hxy_q]
  obtain ⟨a₃, W₃, spX, c₃, X_fin, hspX_bud, hdim₃, hc₃_rat, hXf_deg, hXf_eval⟩ :=
    dynamic_drain_formula X₂ hM_ge2
  change (c₃ : ℚ) ≤ μ * (spX : ℚ) at hc₃_rat
  rw [hX₂_sz] at hspX_bud
  let Y₃ : SharedMultFormula W₃ := Y₂.restrictSub a₃ W₃
  have hY₃_sz : Y₃.andSize = y_sz := by rw [Y₂.restrictSub_andSize, hY₂_sz]
  have hA_on_W3 : ∀ v : W₃, A.eval (a₁ + (a₃ + v.val).val.val) = 1 + X_fin.eval v * Y₃.eval v :=
    fun v => by rw [hA_W2_1, hXf_eval v, Y₂.restrictSub_eval]
  by_cases hXf1 : ∀ v : W₃, X_fin.eval v = 1
  · -- Sub-branch X-II (`X_fin ≡ 1`)
    have hspX_le_x : (spX : ℚ) ≤ (x_sz : ℚ) := by exact_mod_cast (show spX ≤ x_sz by omega)
    have hc3_le_μx : (c₃ : ℚ) ≤ μ * (x_sz : ℚ) :=
      le_trans hc₃_rat (mul_le_mul_of_nonneg_left hspX_le_x (le_of_lt hμ_pos))
    by_cases hY3_0 : ∀ v : W₃, Y₃.eval v = 0
    · have htr_1 : HasConstRestriction A.eval 1 (c₁ + ((q1_sz + 1) + c₃)) := by
        have h1 : HasConstRestriction (fun u : W₂ => A.eval (a₁ + u.val.val)) 1 c₃ :=
          ⟨a₃, W₃, hdim₃, fun v => by dsimp only; rw [hA_on_W3 v, hXf1 v, hY3_0 v, mul_zero, add_zero]⟩
        have h2 : HasConstRestriction (fun w : W₁ => A.eval (a₁ + w.val)) 1 ((q1_sz + 1) + c₃) :=
          hasConstRestriction_trans_subspace (f := fun w : W₁ => A.eval (a₁ + w.val))
            0 W₂ hdim₂ (by simpa using h1)
        exact hasConstRestriction_trans_subspace (f := A.eval) a₁ W₁ hdim₁ h2
      rcases htr_1 with ⟨aF, WF, hdimF, hAF1⟩
      refine hgoal_A1 aF WF (c₁ + ((q1_sz + 1) + c₃)) hdimF hAF1 ?_
      have hx_half : (x_sz : ℚ) ≤ (sB : ℚ) / 2 := by
        have : 2 * x_sz ≤ sB := by omega
        have : (2 : ℚ) * (x_sz : ℚ) ≤ (sB : ℚ) := by exact_mod_cast this
        linarith only [this]
      let coef_y0 : ℚ := μ * (1 - P.γ_cut / 2) + (1 - μ) * P.q₀
      have hstep1 : cU2_K + μ * (x_sz : ℚ) ≤ coef_y0 * (K_sz : ℚ) := by
        dsimp only [cU2_K, coef_y0]
        have h1 : μ * (x_sz : ℚ) ≤ (μ / 2) * (sB : ℚ) := by nlinarith only [hμ_pos, hx_half]
        have h2 : -(μ / 2) * (sB : ℚ) ≤ -(μ / 2) * (P.γ_cut * (K_sz : ℚ)) := by
          nlinarith only [hμ_pos, h3a_case]
        linarith only [h1, h2]
      have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
      have hstep2 : (coef_y0 - P.α) * (K_sz : ℚ) ≤ (coef_y0 - P.α) * ((P.α - ε) * (s : ℚ)) :=
        mul_le_mul_of_nonpos_left hK_ge_lo (by dsimp only [coef_y0]; linarith only [h3b_y0_le])
      have hstep3 : 1 - P.α ≤ (1 - P.α) * (ε * (s : ℚ)) := by
        nlinarith only [h1_le_εs, P.hα_le, P.hαp_le]
      have hstep4 : ((coef_y0 - P.α) * (P.α - ε) + (1 - P.α) * ε) * (s : ℚ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by dsimp only [coef_y0]; linarith only [h3b_y0]) hs_nn
      push_cast at hcU2_bound ⊢
      linarith only [hcU2_bound, hc3_le_μx, hstep1, hstep2, hstep3, hstep4]
    · push Not at hY3_0
      rcases hY3_0 with ⟨v₀, hv₀⟩
      have hv₀1 : Y₃.eval v₀ = 1 := (f2_eq_zero_or_one _).resolve_left hv₀
      obtain ⟨a₄, W₄, hdim₄, hY1⟩ := shared_formula_hasConstRestriction Y₃ ⟨v₀, hv₀1⟩
      rw [hY₃_sz] at hdim₄
      have htr_W2 : HasConstRestriction (fun u : W₂ => A.eval (a₁ + u.val.val)) 0 (c₃ + (y_sz + 1)) :=
        hasConstRestriction_trans_subspace (f := fun u : W₂ => A.eval (a₁ + u.val.val))
          a₃ W₃ hdim₃ ⟨a₄, W₄, hdim₄, fun z => by
            dsimp only; rw [hA_on_W3 (a₄ + z.val), hXf1 (a₄ + z.val), hY1 z, one_mul]; exact f2_add_self 1⟩
      refine hlift_W2_zero (c₃ + (y_sz + 1)) htr_W2 ?_
      have hxy_q : (x_sz : ℚ) + (y_sz : ℚ) + 1 = (sB : ℚ) := by exact_mod_cast hXY_sz
      have hsB_le_K_q : (sB : ℚ) ≤ (K_sz : ℚ) := by exact_mod_cast hsB_le_K
      have hstep1 : cU2_K + μ * (x_sz : ℚ) + (y_sz : ℚ) + 2 ≤
          (1 + (1 - μ) * P.q₀ - (1 - μ) * P.α) * (K_sz : ℚ) + (2 + (1 - μ) * (1 - P.α)) := by
        have h1 : μ * (x_sz : ℚ) + (y_sz : ℚ) ≤ (sB : ℚ) - (1 - μ) * (x_sz : ℚ) := by
          linarith only [hxy_q]
        have h2 : -(1 - μ) * (x_sz : ℚ) ≤
            (1 - μ) * (-P.α * ((K_sz : ℚ) + 1) + μ * ((K_sz : ℚ) - (sB : ℚ)) + 1) := by
          push_cast at hx_small
          nlinarith only [h1mμ_pos, hx_small]
        have h3 : (1 - μ) ^ 2 * (sB : ℚ) ≤ (1 - μ) ^ 2 * (K_sz : ℚ) :=
          mul_le_mul_of_nonneg_left hsB_le_K_q (sq_nonneg _)
        have hid :
            (μ * ((K_sz : ℚ) - (sB : ℚ)) + (1 - μ) * P.q₀ * (K_sz : ℚ)) + (sB : ℚ) +
            (1 - μ) * (-P.α * ((K_sz : ℚ) + 1) + μ * ((K_sz : ℚ) - (sB : ℚ)) + 1) + 2 =
            (1 + (1 - μ) * P.q₀ - (1 - μ) * P.α) * (K_sz : ℚ) + (2 + (1 - μ) * (1 - P.α)) +
            ((1 - μ) ^ 2 * (sB : ℚ) - (1 - μ) ^ 2 * (K_sz : ℚ)) := by ring
        dsimp only [cU2_K]
        linarith only [h1, h2, h3, hid]
      have hcoef_nn : (0 : ℚ) ≤ 1 + (1 - μ) * P.q₀ - (1 - μ) * P.α := by
        nlinarith only [h1mμ_pos, hμ_pos, P.hq0_pos, P.hα_le, P.hαp_le]
      have hconst_nn : (0 : ℚ) ≤ 2 + (1 - μ) * (1 - P.α) := by
        nlinarith only [h1mμ_pos, P.hα_le, P.hαp_le]
      have hstep2 : (1 + (1 - μ) * P.q₀ - (1 - μ) * P.α) * (K_sz : ℚ) +
          (2 + (1 - μ) * (1 - P.α)) ≤
          (1 + (1 - μ) * P.q₀ - (1 - μ) * P.α) * ((s : ℚ) / 2) +
          (2 + (1 - μ) * (1 - P.α)) * (ε * (s : ℚ)) := by
        have ha := mul_le_mul_of_nonneg_left hK_le_half hcoef_nn
        have hb := mul_le_mul_of_nonneg_left h1_le_εs hconst_nn
        linarith only [ha, hb]
      have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
      have hstep3 : ((1 + (1 - μ) * P.q₀ - (1 - μ) * P.α) / 2 +
          (2 + (1 - μ) * (1 - P.α)) * ε) * (s : ℚ) ≤ P.α * (s : ℚ) :=
        mul_le_mul_of_nonneg_right h3b_y1 hs_nn
      push_cast at hcU2_bound ⊢
      linarith only [hcU2_bound, hc3_le_μx, hstep1, hstep2, hstep3]
  · -- Sub-branch X-I (`∃ v₀, X_fin v₀ = 0`)
    push Not at hXf1
    rcases hXf1 with ⟨v₀, hv₀⟩
    have hv₀0 : X_fin.eval v₀ = 0 := (f2_eq_zero_or_one _).resolve_right hv₀
    let CostA : ℚ := cU2_K + (x_sz : ℚ) - (1 - μ) * (spX : ℚ) + 2 - P.α * ((K_sz : ℚ) + 1)
    let CostB : ℚ := cU2_K + μ * (spX : ℚ) + P.α_prev * (y_sz : ℚ) + P.α_prev * (K' : ℚ) + 1 - P.α * (s : ℚ)
    have hcomb : μ * CostA + (1 - μ) * CostB ≤ 0 := by
      have hid : μ * CostA + (1 - μ) * CostB =
          cU2_K + μ * (x_sz : ℚ) + (1 - μ) * P.α_prev * (y_sz : ℚ) +
          (1 - μ) * P.α_prev * (K' : ℚ) + (1 + μ - μ * P.α) -
          μ * P.α * (K_sz : ℚ) - (1 - μ) * P.α * (s : ℚ) := by
        dsimp only [CostA, CostB]; ring
      rw [hid]
      have hxy_q : (x_sz : ℚ) + (y_sz : ℚ) + 1 = (sB : ℚ) := by exact_mod_cast hXY_sz
      have hx_half : (x_sz : ℚ) ≤ (sB : ℚ) / 2 := by
        have : 2 * x_sz ≤ sB := by omega
        have : (2 : ℚ) * (x_sz : ℚ) ≤ (sB : ℚ) := by exact_mod_cast this
        linarith only [this]
      have hαp_nn : (0 : ℚ) ≤ P.α_prev := by linarith only [P.hα_pos, P.hα_le]
      have h1 : μ * (x_sz : ℚ) + (1 - μ) * P.α_prev * (y_sz : ℚ) ≤
          ((μ + (1 - μ) * P.α_prev) / 2) * (sB : ℚ) := by
        have ha : (y_sz : ℚ) ≤ (sB : ℚ) - (x_sz : ℚ) := by linarith only [hxy_q]
        have hb : (1 - μ) * P.α_prev * (y_sz : ℚ) ≤ (1 - μ) * P.α_prev * ((sB : ℚ) - (x_sz : ℚ)) :=
          mul_le_mul_of_nonneg_left ha (mul_nonneg (le_of_lt h1mμ_pos) hαp_nn)
        have hc : (μ - (1 - μ) * P.α_prev) * (x_sz : ℚ) ≤ (μ - (1 - μ) * P.α_prev) * ((sB : ℚ) / 2) :=
          mul_le_mul_of_nonneg_left hx_half (le_of_lt hμ_sub_ap)
        linarith only [hb, hc]
      have h2 : (((1 - μ) * P.α_prev - μ) / 2) * (sB : ℚ) ≤
          (((1 - μ) * P.α_prev - μ) / 2) * (P.γ_cut * (K_sz : ℚ)) :=
        mul_le_mul_of_nonpos_left (le_of_lt h3a_case) (by linarith only [hμ_sub_ap])
      have h3 : (1 - μ) * P.α_prev * (K' : ℚ) ≤ (1 - μ) * P.α_prev * ((s : ℚ) - (K_sz : ℚ)) := by
        rw [hK'_eq]
        have hnn : (0 : ℚ) ≤ (1 - μ) * P.α_prev := mul_nonneg (le_of_lt h1mμ_pos) hαp_nn
        nlinarith only [hnn]
      let cK : ℚ := μ + (1 - μ) * P.q₀ + ((1 - μ) * P.α_prev - μ) * P.γ_cut / 2 -
        (1 - μ) * P.α_prev - μ * P.α
      let cS : ℚ := (1 - μ) * (P.α_prev - P.α)
      let c0 : ℚ := 1 + μ - μ * P.α
      have h4 : cU2_K + μ * (x_sz : ℚ) + (1 - μ) * P.α_prev * (y_sz : ℚ) +
          (1 - μ) * P.α_prev * (K' : ℚ) + (1 + μ - μ * P.α) -
          μ * P.α * (K_sz : ℚ) - (1 - μ) * P.α * (s : ℚ) ≤
          cK * (K_sz : ℚ) + cS * (s : ℚ) + c0 := by
        dsimp only [cU2_K, cK, cS, c0]; linarith only [h1, h2, h3]
      have hc0_nn : (0 : ℚ) ≤ c0 := by dsimp only [c0]; nlinarith only [hμ_pos, P.hα_le, P.hαp_le]
      have h5 : c0 ≤ c0 * (ε * (s : ℚ)) := by nlinarith only [hc0_nn, h1_le_εs]
      have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
      have h6 : cK * (K_sz : ℚ) + (cS + c0 * ε) * (s : ℚ) ≤ 0 := by
        by_cases hcK_sgn : cK ≤ 0
        · have hK_bd : cK * (K_sz : ℚ) ≤ cK * ((P.α - ε) * (s : ℚ)) :=
            mul_le_mul_of_nonpos_left hK_ge_lo hcK_sgn
          have hlo : (cK * (P.α - ε) + cS + c0 * ε) * (s : ℚ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg h3b_xi_lo hs_nn
          linarith only [hK_bd, hlo]
        · push Not at hcK_sgn
          have hK_bd : cK * (K_sz : ℚ) ≤ cK * ((s : ℚ) / 2) :=
            mul_le_mul_of_nonneg_left hK_le_half (le_of_lt hcK_sgn)
          have hhi : (cK * (1 / 2) + cS + c0 * ε) * (s : ℚ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg h3b_xi_hi hs_nn
          linarith only [hK_bd, hhi]
      linarith only [h4, h5, h6]
    by_cases hCA : CostA ≤ 0
    · obtain ⟨a₄, W₄, hdim₄, hXf0⟩ := shared_formula_hasConstRestriction X_fin ⟨v₀, hv₀0⟩
      have htr_W2 : HasConstRestriction (fun u : W₂ => A.eval (a₁ + u.val.val)) 1
          (c₃ + (X_fin.andSize + 1)) :=
        hasConstRestriction_trans_subspace (f := fun u : W₂ => A.eval (a₁ + u.val.val))
          a₃ W₃ hdim₃ ⟨a₄, W₄, hdim₄, fun z => by
            dsimp only; rw [hA_on_W3 (a₄ + z.val), hXf0 z, zero_mul, add_zero]⟩
      have htr_W1 : HasConstRestriction (fun w : W₁ => A.eval (a₁ + w.val)) 1
          ((q1_sz + 1) + (c₃ + (X_fin.andSize + 1))) :=
        hasConstRestriction_trans_subspace (f := fun w : W₁ => A.eval (a₁ + w.val))
          0 W₂ hdim₂ (by simpa using htr_W2)
      have htr_K := hasConstRestriction_trans_subspace (f := A.eval) a₁ W₁ hdim₁ htr_W1
      rcases htr_K with ⟨aF, WF, hdimF, hAF1⟩
      refine hgoal_A1 aF WF (c₁ + ((q1_sz + 1) + (c₃ + (X_fin.andSize + 1)))) hdimF hAF1 ?_
      have hXf_le : (X_fin.andSize : ℚ) ≤ (x_sz : ℚ) - (spX : ℚ) := by
        have : (spX : ℚ) + (X_fin.andSize : ℚ) ≤ (x_sz : ℚ) := by exact_mod_cast hspX_bud
        linarith only [this]
      push_cast at hcU2_bound ⊢
      dsimp only [CostA] at hCA
      linarith only [hcU2_bound, hc₃_rat, hXf_le, hCA]
    · have hCB : CostB ≤ 0 := by nlinarith only [hcomb, hCA, hμ_pos, h1mμ_pos]
      have hY_prev := hprev W₃ Y₃
      rw [hY₃_sz] at hY_prev
      obtain ⟨a₄, W₄, hdim₄, hY_deg⟩ := affDegCodim_spec Y₃.eval P.r_prev
      let inc3 : W₃ →ₗ[F2] K := W₁.subtype.comp (W₂.subtype.comp W₃.subtype)
      let inc4 : W₄ →ₗ[F2] K := inc3.comp W₄.subtype
      have hinc4_inj : Function.Injective inc4 :=
        (W₁.injective_subtype.comp (W₂.injective_subtype.comp W₃.injective_subtype)).comp
          W₄.injective_subtype
      let U₄ : Submodule F2 K := LinearMap.range inc4
      let e₄ : W₄ ≃ₗ[F2] U₄ := LinearEquiv.ofInjective inc4 hinc4_inj
      let a_base4 : K := a₁ + (a₃ + a₄.val).val.val
      have hU₄_finrank : Module.finrank F2 U₄ = Module.finrank F2 W₄ := e₄.symm.finrank_eq
      have hdim_U4 : Module.finrank F2 K ≤
          Module.finrank F2 U₄ + (c₁ + (q1_sz + 1) + c₃ + affDegCodim Y₃.eval P.r_prev) := by
        omega
      let B₄ : SharedMultFormula U₄ := B.restrictSub a_base4 U₄
      have hB₄_sz : B₄.andSize = K' := by rw [B.restrictSub_andSize, hB_sz]
      have hB_prev := hprev U₄ B₄
      rw [hB₄_sz] at hB_prev
      obtain ⟨a₅, W₅, hdim₅, hB_deg⟩ := affDegCodim_spec B₄.eval P.r_prev
      let φ : W₅ →ₗ[F2] W₄ := e₄.symm.toLinearMap.comp W₅.subtype
      let a₅' : W₄ := e₄.symm a₅
      have hU4_pt : ∀ x : U₄, a_base4 + x.val = a₁ + (a₃ + (a₄ + (e₄.symm x).val).val).val.val := by
        intro x
        have hx : x.val = inc4 (e₄.symm x) := by
          have he := e₄.apply_symm_apply x
          have hv := congrArg Subtype.val he
          exact hv.symm
        rw [hx]
        simp only [a_base4, inc4, inc3, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.coe_add, add_assoc]
      have hdeg_U4 : HasDegLtRestriction (fun x : U₄ => G.eval (a_base4 + x.val)) r
          (affDegCodim B₄.eval P.r_prev) := by
        refine ⟨a₅, W₅, hdim₅, ?_⟩
        have hL_deg : IsSumOfAffineProducts (r - 1)
            (fun u : W₅ => L (a_base4 + (a₅ + u.val).val) + cG) := by
          have hfn : (fun u : W₅ => L (a_base4 + (a₅ + u.val).val) + cG) =
              fun u : W₅ => (L.comp (U₄.subtype.comp W₅.subtype)) u + (L (a_base4 + a₅.val) + cG) := by
            funext u
            simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_add, map_add]
            ring
          rw [hfn]; exact IsSumOfAffineProducts.of_affine (by have := P.hr_prev; omega) _ _
        have hX_deg5 : IsSumOfAffineProducts P.M
            (fun u : W₅ => X_fin.eval (a₄ + (e₄.symm (a₅ + u.val)).val)) := by
          have hfn : (fun u : W₅ => X_fin.eval (a₄ + (e₄.symm (a₅ + u.val)).val)) =
              fun u : W₅ => X_fin.eval ((a₄ + a₅'.val) + (W₄.subtype.comp φ) u) := by
            funext u
            congr 1
            simp only [a₅', φ, LinearMap.comp_apply, Submodule.coe_subtype, map_add,
              Submodule.coe_add, add_assoc, LinearEquiv.coe_coe]
          rw [hfn]
          exact isSumOfAffineProducts_comp_affine hXf_deg (a₄ + a₅'.val) (W₄.subtype.comp φ)
        have hY_deg5 : IsSumOfAffineProducts (P.r_prev - 1)
            (fun u : W₅ => Y₃.eval (a₄ + (e₄.symm (a₅ + u.val)).val)) := by
          have hfn : (fun u : W₅ => Y₃.eval (a₄ + (e₄.symm (a₅ + u.val)).val)) =
              fun u : W₅ => (fun z : W₄ => Y₃.eval (a₄ + z.val)) (a₅' + φ u) := by
            funext u
            simp only [a₅', φ, LinearMap.comp_apply, Submodule.coe_subtype, map_add,
              LinearEquiv.coe_coe]
          rw [hfn]
          exact isSumOfAffineProducts_comp_affine hY_deg a₅' φ
        have hB_deg5 : IsSumOfAffineProducts (P.r_prev - 1)
            (fun u : W₅ => B.eval (a_base4 + (a₅ + u.val).val)) := by
          have hfn : (fun u : W₅ => B.eval (a_base4 + (a₅ + u.val).val)) =
              fun u : W₅ => B₄.eval (a₅ + u.val) :=
            funext fun u => (B.restrictSub_eval a_base4 U₄ (a₅ + u.val)).symm
          rw [hfn]; exact hB_deg
        have hA_deg5 : IsSumOfAffineProducts (P.M + (P.r_prev - 1))
            (fun u : W₅ => A.eval (a_base4 + (a₅ + u.val).val)) := by
          have hfn : (fun u : W₅ => A.eval (a_base4 + (a₅ + u.val).val)) =
              fun u : W₅ => 1 + X_fin.eval (a₄ + (e₄.symm (a₅ + u.val)).val) *
                Y₃.eval (a₄ + (e₄.symm (a₅ + u.val)).val) :=
            funext fun u => by rw [hU4_pt (a₅ + u.val), hA_on_W3 (a₄ + (e₄.symm (a₅ + u.val)).val)]
          rw [hfn]
          exact (IsSumOfAffineProducts.of_const _ 1).add (hX_deg5.mul hY_deg5)
        have hG_eq5 : (fun u : W₅ => G.eval (a_base4 + (a₅ + u.val).val)) =
            fun u : W₅ => (L (a_base4 + (a₅ + u.val).val) + cG) +
              A.eval (a_base4 + (a₅ + u.val).val) * B.eval (a_base4 + (a₅ + u.val).val) :=
          funext fun u => hG_form _
        rw [hG_eq5]
        have hprod_deg := (hA_deg5.mul hB_deg5).mono (by
          have := P.hr_prev; omega : P.M + (P.r_prev - 1) + (P.r_prev - 1) ≤ r - 1)
        exact hL_deg.add hprod_deg
      have hdeg_K := hasDegLtRestriction_trans_subspace (f := G.eval) a_base4 U₄ hdim_U4 hdeg_U4
      have hcod_nat := affDegCodim_le_of_has hdeg_K
      have hcod_q : (affDegCodim G.eval r : ℚ) ≤
          ((c₁ + (q1_sz + 1) : ℕ) : ℚ) + (c₃ : ℚ) +
          (affDegCodim Y₃.eval P.r_prev : ℚ) + (affDegCodim B₄.eval P.r_prev : ℚ) := by
        have hnat : affDegCodim G.eval r ≤
            (c₁ + (q1_sz + 1)) + c₃ +
            affDegCodim Y₃.eval P.r_prev + affDegCodim B₄.eval P.r_prev := by omega
        exact_mod_cast hnat
      dsimp only [CostB] at hCB
      linarith only [hcod_q, hcU2_bound, hc₃_rat, hY_prev, hB_prev, hCB]

/-- Helper for Theorem B4 Subcase 3b (`γ_cut * K_sz < sB`). -/
private lemma bootstrap_exit3b (P : DynamicBootstrapCert)
    (hprev : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U),
      (affDegCodim G.eval P.r_prev : ℚ) ≤ P.α_prev * (G.andSize : ℚ))
    {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    {s K_sz K' s_paid₁ c₁ sB : ℕ}
    (G A B : SharedMultFormula K) (L : K →ₗ[F2] F2) (cG : F2)
    (a₁ : K) (W₁ : Submodule F2 K) (Q₁ X_m Y_m : SharedMultFormula W₁)
    (hdim₁ : Module.finrank F2 K ≤ Module.finrank F2 W₁ + c₁)
    (hc₁_rat : (c₁ : ℚ) ≤ (1 / 2 + 1 / (2 * (P.M : ℚ))) * (s_paid₁ : ℚ))
    (hbud₁ : s_paid₁ + Q₁.andSize + sB ≤ K_sz)
    (hQ1_lt_q0 : (Q₁.andSize : ℚ) < P.q₀ * (K_sz : ℚ))
    (hG_form : ∀ x : K, G.eval x = (L x + cG) + A.eval x * B.eval x)
    (hB_sz : B.andSize = K')
    (hAB_sz : K_sz + K' + 1 = s)
    (hK_le_half : (K_sz : ℚ) ≤ (s : ℚ) / 2)
    (hK_ge_lo : (P.α - (1 : ℚ) / ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ)) * (s : ℚ) ≤ (K_sz : ℚ))
    (h1_le_εs : (1 : ℚ) ≤ ((1 : ℚ) / ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ)) * (s : ℚ))
    (hsB_def : sB = SharedMultFormula.pairSize (X_m, Y_m))
    (hsB_geM : P.M ≤ sB)
    (hPm_min : (SharedMultFormula.mul X_m Y_m).IsMinFormula)
    (h3a_case : P.γ_cut * (K_sz : ℚ) < (sB : ℚ))
    (hA_on_W1' : ∀ w : W₁, A.eval (a₁ + w.val) = Q₁.eval w + X_m.eval w * Y_m.eval w)
    (hgoal_A0 : ∀ (a : K) (W : Submodule F2 K) (c : ℕ),
      Module.finrank F2 K ≤ Module.finrank F2 W + c →
      (∀ w : W, A.eval (a + w.val) = 0) →
      (c : ℚ) ≤ P.α * (s : ℚ) →
      (affDegCodim G.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (s : ℚ))
    (hgoal_A1 : ∀ (a : K) (W : Submodule F2 K) (c : ℕ),
      Module.finrank F2 K ≤ Module.finrank F2 W + c →
      (∀ w : W, A.eval (a + w.val) = 1) →
      (c : ℚ) ≤ P.α * ((K_sz + 1 : ℕ) : ℚ) →
      (affDegCodim G.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (s : ℚ)) :
    (affDegCodim G.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (s : ℚ) := by
  set r : ℕ := P.M + 2 * P.r_prev - 1
  set μ : ℚ := 1 / 2 + 1 / (2 * (P.M : ℚ))
  set ε : ℚ := (1 : ℚ) / ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ)
  have hM_ge2 : 2 ≤ P.M := P.hM
  have hM_pos : (0 : ℚ) < (P.M : ℚ) := by exact_mod_cast (show 0 < P.M by omega)
  have hμ_gt_half : (1 / 2 : ℚ) < μ := by
    dsimp only [μ]; have : (0 : ℚ) < 1 / (2 * (P.M : ℚ)) := by positivity
    linarith
  have hμ_le_34 : μ ≤ 3 / 4 := by
    dsimp only [μ]
    have hM2 : (2 : ℚ) ≤ (P.M : ℚ) := by exact_mod_cast hM_ge2
    have h1 : 1 / (2 * (P.M : ℚ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hμ_pos : 0 < μ := by linarith
  have h1mμ_pos : 0 < 1 - μ := by linarith
  have h1_2μ_neg : 1 - 2 * μ ≤ 0 := by linarith
  have h3b_xs : (P.α + P.q₀) / 2 + 2 * ε ≤ P.α := P.h3b_xs
  have h3b_and : (μ + (1 - μ) * P.q₀) / 2 + ε ≤ P.α := P.h3b_and
  have h3b_Pm0_le : μ * (1 - P.γ_cut) + (1 - μ) * P.q₀ ≤ P.α := P.h3b_Pm0_le
  have h3b_Pm0 : (1 - P.α) * ε ≤ (P.α - (μ * (1 - P.γ_cut) + (1 - μ) * P.q₀)) * (P.α - ε) := P.h3b_Pm0
  have h3b_col_nn : 0 ≤ 2 * μ + (1 - μ) * P.q₀ - P.α + (1 - 2 * μ) * P.γ_cut := P.h3b_col_nonneg
  have h3b_col : (2 * μ + (1 - μ) * P.q₀ - P.α + (1 - 2 * μ) * P.γ_cut) / 2 + (3 - P.α) * ε ≤ P.α := P.h3b_col
  let X : SharedMultFormula W₁ := if X_m.andSize ≤ Y_m.andSize then X_m else Y_m
  let Y : SharedMultFormula W₁ := if X_m.andSize ≤ Y_m.andSize then Y_m else X_m
  have hXY_le : X.andSize ≤ Y.andSize := by dsimp only [X, Y]; split_ifs with h <;> omega
  have hXY_sz : X.andSize + Y.andSize + 1 = sB := by
    dsimp only [X, Y]; rw [hsB_def]; dsimp only [SharedMultFormula.pairSize]; split_ifs <;> omega
  have hX_nc : NonConst X.eval := by
    dsimp only [X]; split_ifs
    · exact hPm_min.nonConst_mul_left
    · exact hPm_min.nonConst_mul_right
  have hA_on_W1'' : ∀ w : W₁, A.eval (a₁ + w.val) = Q₁.eval w + X.eval w * Y.eval w := fun w => by
    rw [hA_on_W1' w]; dsimp only [X, Y]; split_ifs <;> ring
  set x_sz : ℕ := X.andSize
  set y_sz : ℕ := Y.andSize
  by_cases hx_small : μ * ((K_sz : ℚ) - (sB : ℚ)) + (x_sz : ℚ) + 1 ≤ P.α * ((K_sz + 1 : ℕ) : ℚ)
  · obtain ⟨a₂, W₂, hdim₂, hX0⟩ := shared_formula_hasConstRestriction X hX_nc.1
    have hA_on_W2 : ∀ u : W₂, A.eval (a₁ + (a₂ + u.val).val) = Q₁.eval (a₂ + u.val) := fun u => by
      rw [hA_on_W1'', hX0 u, zero_mul, add_zero]
    have hsp1_le : (s_paid₁ : ℚ) ≤ (K_sz : ℚ) - (sB : ℚ) := by
      have h1 : (s_paid₁ : ℚ) + (sB : ℚ) ≤ (K_sz : ℚ) := by exact_mod_cast (show s_paid₁ + sB ≤ K_sz by omega)
      linarith only [h1]
    have hc12_le : ((c₁ + (x_sz + 1) : ℕ) : ℚ) ≤ P.α * ((K_sz + 1 : ℕ) : ℚ) := by
      have ha := mul_le_mul_of_nonneg_left hsp1_le (le_of_lt hμ_pos)
      push_cast at hx_small ⊢; linarith only [hc₁_rat, ha, hx_small]
    by_cases hQ1_eq1 : ∀ u : W₂, Q₁.eval (a₂ + u.val) = 1
    · let W12 : Submodule F2 K := W₂.map W₁.subtype
      let e12 : W₂ ≃ₗ[F2] W12 := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      have hdim12 : Module.finrank F2 K ≤ Module.finrank F2 W12 + (c₁ + (x_sz + 1)) := by
        have hm : Module.finrank F2 W12 = Module.finrank F2 W₂ := Submodule.finrank_map_subtype_eq W₁ W₂
        omega
      refine hgoal_A1 (a₁ + a₂.val) W12 (c₁ + (x_sz + 1)) hdim12 (fun w => ?_) hc12_le
      have hew : (e12 (e12.symm w)).val = w.val := congrArg Subtype.val (e12.apply_symm_apply w)
      have hval : (e12 (e12.symm w)).val = ((e12.symm w).val : W₁).val := rfl
      have hpt : a₁ + a₂.val + w.val = a₁ + (a₂ + (e12.symm w).val).val := by
        rw [← hew, hval, add_assoc]; rfl
      rw [hpt, hA_on_W2 (e12.symm w), hQ1_eq1]
    · push Not at hQ1_eq1
      rcases hQ1_eq1 with ⟨u₀, hu₀⟩
      have hu₀0 : (Q₁.restrictSub a₂ W₂).eval u₀ = 0 := by
        rw [Q₁.restrictSub_eval]; exact (f2_eq_zero_or_one _).resolve_right hu₀
      obtain ⟨a₃, W₃, hdim₃, hQ0⟩ :=
        shared_formula_hasConstRestriction (Q₁.restrictSub a₂ W₂) ⟨u₀, hu₀0⟩
      have htr1 : HasConstRestriction (fun w : W₁ => A.eval (a₁ + w.val)) 0
          ((x_sz + 1) + (Q₁.andSize + 1)) :=
        hasConstRestriction_trans_subspace (f := fun w : W₁ => A.eval (a₁ + w.val))
          a₂ W₂ hdim₂ ⟨a₃, W₃, by simpa [SharedMultFormula.restrictSub_andSize] using hdim₃,
            fun v => by dsimp only; rw [hA_on_W2, ← Q₁.restrictSub_eval]; exact hQ0 v⟩
      have htr2 := hasConstRestriction_trans_subspace (f := A.eval) a₁ W₁ hdim₁ htr1
      rcases htr2 with ⟨aF, WF, hdimF, hAF0⟩
      refine hgoal_A0 aF WF (c₁ + ((x_sz + 1) + (Q₁.andSize + 1))) hdimF hAF0 ?_
      have hstep1 : ((c₁ + ((x_sz + 1) + (Q₁.andSize + 1)) : ℕ) : ℚ) ≤
          (P.α + P.q₀) * (K_sz : ℚ) + 2 := by
        push_cast at hc12_le ⊢
        linarith only [hc12_le, hQ1_lt_q0, P.hα_le, P.hαp_le]
      have hcoef_nn : (0 : ℚ) ≤ P.α + P.q₀ := by linarith only [P.hα_pos, P.hq0_pos]
      have hstep2 : (P.α + P.q₀) * (K_sz : ℚ) + 2 ≤
          (P.α + P.q₀) * ((s : ℚ) / 2) + 2 * (ε * (s : ℚ)) := by
        have ha := mul_le_mul_of_nonneg_left hK_le_half hcoef_nn
        linarith only [ha, h1_le_εs]
      have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
      have hstep3 : ((P.α + P.q₀) / 2 + 2 * ε) * (s : ℚ) ≤ P.α * (s : ℚ) :=
        mul_le_mul_of_nonneg_right h3b_xs hs_nn
      linarith only [hstep1, hstep2, hstep3]
  push Not at hx_small
  let b_H : F2 := Q₁.eval 0
  obtain ⟨W₂, hdim₂, hQ1_const⟩ := shared_formula_point_const Q₁ 0
  let cU2_K : ℚ := μ * ((K_sz : ℚ) - (sB : ℚ)) + (1 - μ) * P.q₀ * (K_sz : ℚ)
  have hcU2_bound : ((c₁ + (Q₁.andSize + 1) : ℕ) : ℚ) ≤ cU2_K + 1 := by
    have h1 : (s_paid₁ : ℚ) ≤ (K_sz : ℚ) - (sB : ℚ) - (Q₁.andSize : ℚ) := by
      have hb : (s_paid₁ : ℚ) + (Q₁.andSize : ℚ) + (sB : ℚ) ≤ (K_sz : ℚ) := by exact_mod_cast hbud₁
      linarith only [hb]
    have ha := mul_le_mul_of_nonneg_left h1 (le_of_lt hμ_pos)
    have hb := mul_le_mul_of_nonneg_left (le_of_lt hQ1_lt_q0) (le_of_lt h1mμ_pos)
    push_cast
    dsimp only [cU2_K]
    linarith only [hc₁_rat, ha, hb]
  let cU2_max : ℚ := μ * (1 - P.γ_cut) + (1 - μ) * P.q₀
  have hcU2_le_max : cU2_K ≤ cU2_max * (K_sz : ℚ) := by
    dsimp only [cU2_K, cU2_max]
    have ha := mul_le_mul_of_nonneg_left (le_of_lt h3a_case) (le_of_lt hμ_pos)
    linarith only [ha]
  let X₂ : SharedMultFormula W₂ := X.restrictSub 0 W₂
  let Y₂ : SharedMultFormula W₂ := Y.restrictSub 0 W₂
  have hX₂_sz : X₂.andSize = x_sz := X.restrictSub_andSize 0 W₂
  have hY₂_sz : Y₂.andSize = y_sz := Y.restrictSub_andSize 0 W₂
  have hA_on_W2 : ∀ u : W₂, A.eval (a₁ + u.val.val) = b_H + X₂.eval u * Y₂.eval u := fun u => by
    have hq := hQ1_const u
    rw [zero_add] at hq
    have hA := hA_on_W1'' u.val
    rw [hq] at hA
    simpa [X₂, Y₂, SharedMultFormula.restrictSub_eval] using hA
  by_cases hPm_const : ∃ cP : F2, ∀ u : W₂, X₂.eval u * Y₂.eval u = cP
  · rcases hPm_const with ⟨cP, hcP⟩
    let W12 : Submodule F2 K := W₂.map W₁.subtype
    let e12 : W₂ ≃ₗ[F2] W12 := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
    have hdim12 : Module.finrank F2 K ≤ Module.finrank F2 W12 + (c₁ + (Q₁.andSize + 1)) := by
      have hm : Module.finrank F2 W12 = Module.finrank F2 W₂ := Submodule.finrank_map_subtype_eq W₁ W₂
      omega
    have hA_const : ∀ w : W12, A.eval (a₁ + w.val) = b_H + cP := fun w => by
      have hew : (e12 (e12.symm w)).val = w.val := congrArg Subtype.val (e12.apply_symm_apply w)
      have hval : (e12 (e12.symm w)).val = ((e12.symm w).val : W₁).val := rfl
      rw [← hew, hval, hA_on_W2 (e12.symm w), hcP]
    have hPm0_core : cU2_K + 1 ≤ P.α * ((K_sz + 1 : ℕ) : ℚ) := by
      have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
      have hA : (cU2_max - P.α) * (K_sz : ℚ) ≤ (cU2_max - P.α) * ((P.α - ε) * (s : ℚ)) :=
        mul_le_mul_of_nonpos_left hK_ge_lo (by dsimp only [cU2_max]; linarith only [h3b_Pm0_le])
      have hB : 1 - P.α ≤ (1 - P.α) * (ε * (s : ℚ)) := by
        nlinarith only [h1_le_εs, P.hα_le, P.hαp_le]
      have hC : ((cU2_max - P.α) * (P.α - ε) + (1 - P.α) * ε) * (s : ℚ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by dsimp only [cU2_max]; linarith only [h3b_Pm0]) hs_nn
      push_cast; linarith only [hcU2_le_max, hA, hB, hC]
    rcases f2_eq_zero_or_one (b_H + cP) with h0 | h1
    · refine hgoal_A0 a₁ W12 (c₁ + (Q₁.andSize + 1)) hdim12 (fun w => (hA_const w).trans h0) ?_
      have hK1_le_s : ((K_sz + 1 : ℕ) : ℚ) ≤ (s : ℚ) := by
        exact_mod_cast (show K_sz + 1 ≤ s by omega)
      have ha := mul_le_mul_of_nonneg_left hK1_le_s (le_of_lt P.hα_pos)
      linarith only [hcU2_bound, hPm0_core, ha]
    · refine hgoal_A1 a₁ W12 (c₁ + (Q₁.andSize + 1)) hdim12 (fun w => (hA_const w).trans h1) ?_
      linarith only [hcU2_bound, hPm0_core]
  have hcol_bound : cU2_K + (y_sz : ℚ) + 2 ≤ P.α * (s : ℚ) := by
    have hxy_q : (x_sz : ℚ) + (y_sz : ℚ) + 1 = (sB : ℚ) := by exact_mod_cast hXY_sz
    have hstep1 : cU2_K + (y_sz : ℚ) + 2 ≤
        (2 * μ + (1 - μ) * P.q₀ - P.α) * (K_sz : ℚ) + (1 - 2 * μ) * (sB : ℚ) + (3 - P.α) := by
      dsimp only [cU2_K]
      push_cast at hx_small
      linarith only [hxy_q, hx_small]
    have hstep2 : (1 - 2 * μ) * (sB : ℚ) ≤ (1 - 2 * μ) * (P.γ_cut * (K_sz : ℚ)) :=
      mul_le_mul_of_nonpos_left (le_of_lt h3a_case) h1_2μ_neg
    let coef_col : ℚ := 2 * μ + (1 - μ) * P.q₀ - P.α + (1 - 2 * μ) * P.γ_cut
    have hstep3 : coef_col * (K_sz : ℚ) ≤ coef_col * ((s : ℚ) / 2) :=
      mul_le_mul_of_nonneg_left hK_le_half h3b_col_nn
    have hstep4 : 3 - P.α ≤ (3 - P.α) * (ε * (s : ℚ)) := by
      nlinarith only [h1_le_εs, P.hα_le, P.hαp_le]
    have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
    have hstep5 : (coef_col / 2 + (3 - P.α) * ε) * (s : ℚ) ≤ P.α * (s : ℚ) :=
      mul_le_mul_of_nonneg_right h3b_col hs_nn
    dsimp only [coef_col] at hstep3 hstep5
    linarith only [hstep1, hstep2, hstep3, hstep4, hstep5]
  have hlift_W2_zero : ∀ (c₃ : ℕ),
      HasConstRestriction (fun u : W₂ => A.eval (a₁ + u.val.val)) 0 c₃ →
      ((c₁ + (Q₁.andSize + 1) + c₃ : ℕ) : ℚ) ≤ P.α * (s : ℚ) →
      (affDegCodim G.eval r : ℚ) ≤ P.α * (s : ℚ) := by
    intro c₃ hres hc_le
    have h1 : HasConstRestriction (fun w : W₁ => A.eval (a₁ + w.val)) 0 ((Q₁.andSize + 1) + c₃) :=
      hasConstRestriction_trans_subspace (f := fun w : W₁ => A.eval (a₁ + w.val))
        0 W₂ hdim₂ (by simpa using hres)
    have h2 := hasConstRestriction_trans_subspace (f := A.eval) a₁ W₁ hdim₁ h1
    rcases h2 with ⟨aF, WF, hdimF, hAF0⟩
    exact hgoal_A0 aF WF (c₁ + (Q₁.andSize + 1) + c₃) (by omega) hAF0 hc_le
  rcases f2_eq_zero_or_one b_H with hbH0 | hbH1
  · have hA_W2_0 : ∀ u : W₂, A.eval (a₁ + u.val.val) = X₂.eval u * Y₂.eval u := fun u => by
      rw [hA_on_W2 u, hbH0, zero_add]
    by_cases hX2_1 : ∀ u : W₂, X₂.eval u = 1
    · have hY2_0 : ∃ u₀ : W₂, Y₂.eval u₀ = 0 := by
        by_contra hall; push Not at hall
        exact hPm_const ⟨1, fun u => by rw [hX2_1 u, (f2_eq_zero_or_one _).resolve_left (hall u), one_mul]⟩
      obtain ⟨a₃, W₃, hdim₃, hY0⟩ := shared_formula_hasConstRestriction Y₂ hY2_0
      refine hlift_W2_zero (y_sz + 1)
        ⟨a₃, W₃, by rw [← hY₂_sz]; exact hdim₃, fun v => by dsimp only; rw [hA_W2_0, hY0 v, mul_zero]⟩ ?_
      push_cast at hcU2_bound ⊢; linarith only [hcU2_bound, hcol_bound]
    by_cases hY2_1 : ∀ u : W₂, Y₂.eval u = 1
    · have hX2_0 : ∃ u₀ : W₂, X₂.eval u₀ = 0 := by
        by_contra hall; push Not at hall
        exact hPm_const ⟨1, fun u => by rw [hY2_1 u, (f2_eq_zero_or_one _).resolve_left (hall u), mul_one]⟩
      obtain ⟨a₃, W₃, hdim₃, hX0⟩ := shared_formula_hasConstRestriction X₂ hX2_0
      refine hlift_W2_zero (x_sz + 1)
        ⟨a₃, W₃, by rw [← hX₂_sz]; exact hdim₃, fun v => by dsimp only; rw [hA_W2_0, hX0 v, zero_mul]⟩ ?_
      have hxy_q : (x_sz : ℚ) ≤ (y_sz : ℚ) := by exact_mod_cast hXY_le
      push_cast at hcU2_bound ⊢; linarith only [hcU2_bound, hcol_bound, hxy_q]
    push Not at hX2_1 hY2_1
    rcases hX2_1 with ⟨uX, huX⟩
    rcases hY2_1 with ⟨uY, huY⟩
    obtain ⟨a₃, W₃, hdim₃, hP0⟩ := andRooted_zero_forcing X₂ Y₂
      ⟨uX, (f2_eq_zero_or_one _).resolve_right huX⟩
      ⟨uY, (f2_eq_zero_or_one _).resolve_right huY⟩
    have hc3_eq : (X₂.andSize + Y₂.andSize + 1 + 1) / 2 = (sB + 1) / 2 := by
      rw [hX₂_sz, hY₂_sz, hXY_sz]
    rw [hc3_eq] at hdim₃
    refine hlift_W2_zero ((sB + 1) / 2)
      ⟨a₃, W₃, hdim₃, fun v => by dsimp only; rw [hA_W2_0]; exact hP0 v⟩ ?_
    have hc3_rat : (((sB + 1) / 2 : ℕ) : ℚ) ≤ μ * (sB : ℚ) :=
      nat_half_succ_le_mu_mul hM_ge2 hsB_geM
    have hstep1 : cU2_K + 1 + μ * (sB : ℚ) = (μ + (1 - μ) * P.q₀) * (K_sz : ℚ) + 1 := by
      dsimp only [cU2_K]; ring
    have hcoef_nn : (0 : ℚ) ≤ μ + (1 - μ) * P.q₀ := by nlinarith only [hμ_pos, h1mμ_pos, P.hq0_pos]
    have hstep2 : (μ + (1 - μ) * P.q₀) * (K_sz : ℚ) + 1 ≤
        (μ + (1 - μ) * P.q₀) * ((s : ℚ) / 2) + ε * (s : ℚ) := by
      have ha := mul_le_mul_of_nonneg_left hK_le_half hcoef_nn
      linarith only [ha, h1_le_εs]
    have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
    have hstep3 : ((μ + (1 - μ) * P.q₀) / 2 + ε) * (s : ℚ) ≤ P.α * (s : ℚ) :=
      mul_le_mul_of_nonneg_right h3b_and hs_nn
    push_cast at hcU2_bound ⊢; linarith only [hcU2_bound, hc3_rat, hstep1, hstep2, hstep3]
  · exact bootstrap_exit3b_bH1 P hprev G A B L cG a₁ W₁ W₂ X₂ Y₂ hdim₁ hdim₂ hG_form hB_sz
      hAB_sz hK_le_half hK_ge_lo h1_le_εs (by omega) h3a_case hX₂_sz hY₂_sz hXY_le hXY_sz
      hx_small hcU2_bound hcol_bound hPm_const (fun u => by rw [hA_on_W2 u, hbH1])
      hgoal_A0 hgoal_A1

/-- Helper for Theorem B4 Exit 1 (`s_Q + s_dead ≥ q₀ * K_sz`). -/
private lemma bootstrap_exit1 (P : DynamicBootstrapCert)
    (hprev : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U),
      (affDegCodim G.eval P.r_prev : ℚ) ≤ P.α_prev * (G.andSize : ℚ))
    {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    {s K_sz K' s_paid₁ c₁ : ℕ}
    (G A B : SharedMultFormula K) (L : K →ₗ[F2] F2) (cG : F2)
    (a₁ : K) (W₁ : Submodule F2 K) (Q₁ : SharedMultFormula W₁)
    (B₁ : List (SharedMultFormula W₁ × SharedMultFormula W₁))
    (hdim₁ : Module.finrank F2 K ≤ Module.finrank F2 W₁ + c₁)
    (hc₁_rat : (c₁ : ℚ) ≤ (1 / 2 + 1 / (2 * (P.M : ℚ))) * (s_paid₁ : ℚ))
    (hbud₁ : s_paid₁ + Q₁.andSize + SharedMultFormula.sumPairSize B₁ ≤ K_sz)
    (hQ₁_deg : IsSumOfAffineProducts P.M Q₁.eval)
    (hB₁_big : ∀ p ∈ B₁, P.M ≤ SharedMultFormula.pairSize p ∧
      (SharedMultFormula.mul p.1 p.2).IsMinFormula)
    (hA_on_W₁ : ∀ w : W₁, Q₁.eval w + SharedMultFormula.evalPairList B₁ w = A.eval (a₁ + w.val))
    (hEx1 : P.q₀ * (K_sz : ℚ) ≤ (K_sz : ℚ) - (s_paid₁ : ℚ) - (SharedMultFormula.sumPairSize B₁ : ℚ))
    (hG_form : ∀ x : K, G.eval x = (L x + cG) + A.eval x * B.eval x)
    (hB_sz : B.andSize = K')
    (hAB_sz : K_sz + K' + 1 = s)
    (hK_le_half : (K_sz : ℚ) ≤ (s : ℚ) / 2)
    (hK_pos : (0 : ℚ) < (K_sz : ℚ))
    (h1_le_εs : (1 : ℚ) ≤ ((1 : ℚ) / ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ)) * (s : ℚ))
    (hgoal_A0 : ∀ (a : K) (W : Submodule F2 K) (c : ℕ),
      Module.finrank F2 K ≤ Module.finrank F2 W + c →
      (∀ w : W, A.eval (a + w.val) = 0) →
      (c : ℚ) ≤ P.α * (s : ℚ) →
      (affDegCodim G.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (s : ℚ))
    (hgoal_A1 : ∀ (a : K) (W : Submodule F2 K) (c : ℕ),
      Module.finrank F2 K ≤ Module.finrank F2 W + c →
      (∀ w : W, A.eval (a + w.val) = 1) →
      (c : ℚ) ≤ P.α * ((K_sz + 1 : ℕ) : ℚ) →
      (affDegCodim G.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (s : ℚ)) :
    (affDegCodim G.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (s : ℚ) := by
  set r : ℕ := P.M + 2 * P.r_prev - 1
  set μ : ℚ := 1 / 2 + 1 / (2 * (P.M : ℚ))
  set ε : ℚ := (1 : ℚ) / ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ)
  have hM_ge2 : 2 ≤ P.M := P.hM
  have hM_pos : (0 : ℚ) < (P.M : ℚ) := by exact_mod_cast (show 0 < P.M by omega)
  have hμ_gt_half : (1 / 2 : ℚ) < μ := by
    dsimp only [μ]; have : (0 : ℚ) < 1 / (2 * (P.M : ℚ)) := by positivity
    linarith
  have hμ_le_34 : μ ≤ 3 / 4 := by
    dsimp only [μ]
    have hM2 : (2 : ℚ) ≤ (P.M : ℚ) := by exact_mod_cast hM_ge2
    have h1 : 1 / (2 * (P.M : ℚ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hμ_pos : 0 < μ := by linarith
  have h1mμ_pos : 0 < 1 - μ := by linarith
  have hμ_sub_ap : 0 < μ - (1 - μ) * P.α_prev := by nlinarith only [hμ_gt_half, h1mμ_pos, P.hαp_le]
  have hK'_eq : (K' : ℚ) = (s : ℚ) - 1 - (K_sz : ℚ) := by
    have h1_q : (K_sz : ℚ) + (K' : ℚ) + 1 = (s : ℚ) := by exact_mod_cast hAB_sz
    linarith only [h1_q]
  have h1A : μ * (1 - P.q₀) ≤ P.α := P.h1A
  have h1B : (μ + (1 - μ) * P.α_prev) / 2 + μ * ε ≤ P.α := P.h1B
  obtain ⟨a₂, W₂, s_paid₂, c₂, Q_fin, hs₂_le, hbud₂, hdim₂, hc₂_rat, hQf_deg, hQf_eval⟩ :=
    dynamic_drain_big hM_ge2 (SharedMultFormula.sumPairSize B₁) W₁ Q₁ B₁ le_rfl hQ₁_deg hB₁_big
  let W_12 : Submodule F2 K := W₂.map W₁.subtype
  let e12 : W₂ ≃ₗ[F2] W_12 := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
  have hdim12 : Module.finrank F2 K ≤ Module.finrank F2 W_12 + (c₁ + c₂) := by
    have hm : Module.finrank F2 W_12 = Module.finrank F2 W₂ := Submodule.finrank_map_subtype_eq W₁ W₂
    omega
  let s_paid_tot : ℕ := s_paid₁ + s_paid₂
  have hsp_tot_le : (s_paid_tot : ℚ) ≤ (1 - P.q₀) * (K_sz : ℚ) := by
    have h1 : s_paid_tot ≤ s_paid₁ + SharedMultFormula.sumPairSize B₁ := by omega
    have h1_q : (s_paid_tot : ℚ) ≤ (s_paid₁ : ℚ) + (SharedMultFormula.sumPairSize B₁ : ℚ) := by
      exact_mod_cast h1
    linarith only [h1_q, hEx1]
  have hsp_Qfin : s_paid_tot + Q_fin.andSize ≤ K_sz := by omega
  change (c₂ : ℚ) ≤ μ * (s_paid₂ : ℚ) at hc₂_rat
  have hc12_rat : ((c₁ + c₂ : ℕ) : ℚ) ≤ μ * (s_paid_tot : ℚ) := by
    dsimp only [s_paid_tot]; push_cast; linarith only [hc₁_rat, hc₂_rat]
  have hA_on_W2 : ∀ u : W₂, Q_fin.eval u = A.eval (a₁ + (a₂ + u.val).val) := fun u => by
    rw [hQf_eval u, hA_on_W₁ (a₂ + u.val)]
  by_cases hA1 : ∀ u : W₂, Q_fin.eval u = 1
  · refine hgoal_A1 (a₁ + a₂.val) W_12 (c₁ + c₂) hdim12 (fun w => ?_) ?_
    · have hew : (e12 (e12.symm w)).val = w.val := congrArg Subtype.val (e12.apply_symm_apply w)
      have hval : (e12 (e12.symm w)).val = ((e12.symm w).val : W₁).val := rfl
      have hpt : a₁ + a₂.val + w.val = a₁ + (a₂ + (e12.symm w).val).val := by
        rw [← hew, hval, add_assoc]; rfl
      rw [hpt, ← hA_on_W2 (e12.symm w), hA1]
    · have h1 : μ * (s_paid_tot : ℚ) ≤ μ * ((1 - P.q₀) * (K_sz : ℚ)) :=
        mul_le_mul_of_nonneg_left hsp_tot_le (le_of_lt hμ_pos)
      have h2 : μ * (1 - P.q₀) * (K_sz : ℚ) ≤ P.α * (K_sz : ℚ) :=
        mul_le_mul_of_nonneg_right h1A (le_of_lt hK_pos)
      have h3 : P.α * (K_sz : ℚ) ≤ P.α * ((K_sz + 1 : ℕ) : ℚ) := by
        push_cast; linarith only [P.hα_pos]
      linarith only [hc12_rat, h1, h2, h3]
  · push Not at hA1
    rcases hA1 with ⟨u₀, hu₀⟩
    have hu₀0 : Q_fin.eval u₀ = 0 := (f2_eq_zero_or_one _).resolve_right hu₀
    let CostA : ℚ := (K_sz : ℚ) - (1 - μ) * (s_paid_tot : ℚ) + 1 - P.α * (s : ℚ)
    let CostB : ℚ := μ * (s_paid_tot : ℚ) + P.α_prev * (K' : ℚ) - P.α * (s : ℚ)
    have hcomb : μ * CostA + (1 - μ) * CostB ≤ 0 := by
      have hid : μ * CostA + (1 - μ) * CostB =
          (μ - (1 - μ) * P.α_prev) * (K_sz : ℚ) +
          ((1 - μ) * P.α_prev - P.α) * (s : ℚ) + μ - (1 - μ) * P.α_prev := by
        dsimp only [CostA, CostB]; rw [hK'_eq]; ring
      rw [hid]
      have h1 : (μ - (1 - μ) * P.α_prev) * (K_sz : ℚ) ≤ (μ - (1 - μ) * P.α_prev) * ((s : ℚ) / 2) :=
        mul_le_mul_of_nonneg_left hK_le_half (le_of_lt hμ_sub_ap)
      have h2 : μ ≤ μ * (ε * (s : ℚ)) := by nlinarith only [hμ_pos, h1_le_εs]
      have h3 : (0 : ℚ) ≤ (1 - μ) * P.α_prev :=
        mul_nonneg (le_of_lt h1mμ_pos) (by linarith only [P.hα_pos, P.hα_le])
      have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
      have h4 : ((μ + (1 - μ) * P.α_prev) / 2 + μ * ε - P.α) * (s : ℚ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1B]) hs_nn
      linarith only [h1, h2, h3, h4]
    by_cases hCA : CostA ≤ 0
    · obtain ⟨a₃, W₃, hdim₃, hQ0⟩ := shared_formula_hasConstRestriction Q_fin ⟨u₀, hu₀0⟩
      have htr : HasConstRestriction A.eval 0 ((c₁ + c₂) + (Q_fin.andSize + 1)) := by
        have h1 : HasConstRestriction (fun u : W₂ => A.eval (a₁ + (a₂ + u.val).val)) 0 (Q_fin.andSize + 1) :=
          ⟨a₃, W₃, hdim₃, fun v => by dsimp only; rw [← hA_on_W2]; exact hQ0 v⟩
        have h2 : HasConstRestriction (fun w : W₁ => A.eval (a₁ + w.val)) 0 (c₂ + (Q_fin.andSize + 1)) :=
          hasConstRestriction_trans_subspace (f := fun w : W₁ => A.eval (a₁ + w.val)) a₂ W₂ hdim₂ h1
        have h3 := hasConstRestriction_trans_subspace (f := A.eval) a₁ W₁ hdim₁ h2
        simpa [add_assoc] using h3
      rcases htr with ⟨aF, WF, hdimF, hAF0⟩
      refine hgoal_A0 aF WF ((c₁ + c₂) + (Q_fin.andSize + 1)) hdimF hAF0 ?_
      have hQf_le : (Q_fin.andSize : ℚ) ≤ (K_sz : ℚ) - (s_paid_tot : ℚ) := by
        have h1 : (s_paid_tot : ℚ) + (Q_fin.andSize : ℚ) ≤ (K_sz : ℚ) := by exact_mod_cast hsp_Qfin
        linarith only [h1]
      push_cast at hc12_rat ⊢
      dsimp only [CostA] at hCA
      linarith only [hc12_rat, hQf_le, hCA]
    · have hCB : CostB ≤ 0 := by nlinarith only [hcomb, hCA, hμ_pos, h1mμ_pos]
      let B_sub : SharedMultFormula W₂ := B.restrictAffine (a₁ + a₂.val) (W₁.subtype.comp W₂.subtype)
      have hB_sub_sz : B_sub.andSize = K' := by rw [B.restrictAffine_andSize, hB_sz]
      have hB_prev := hprev W₂ B_sub
      rw [hB_sub_sz] at hB_prev
      obtain ⟨a₃, W₃, hdim₃, hB_deg⟩ := affDegCodim_spec B_sub.eval P.r_prev
      have hdeg_on_W2 : HasDegLtRestriction (fun u : W₂ => G.eval (a₁ + (a₂ + u.val).val))
          r (affDegCodim B_sub.eval P.r_prev) := by
        refine ⟨a₃, W₃, hdim₃, ?_⟩
        have hL_deg : IsSumOfAffineProducts (r - 1)
            (fun v : W₃ => L (a₁ + (a₂ + (a₃ + v.val).val).val) + cG) := by
          have hfn : (fun v : W₃ => L (a₁ + (a₂ + (a₃ + v.val).val).val) + cG) =
              fun v : W₃ => (L.comp (W₁.subtype.comp (W₂.subtype.comp W₃.subtype))) v +
                (L (a₁ + (a₂ + a₃.val).val) + cG) := by
            funext v
            simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_add, map_add]; ring
          rw [hfn]; exact IsSumOfAffineProducts.of_affine (by have := P.hr_prev; omega) _ _
        have hA_deg : IsSumOfAffineProducts P.M
            (fun v : W₃ => A.eval (a₁ + (a₂ + (a₃ + v.val).val).val)) := by
          have hfn : (fun v : W₃ => A.eval (a₁ + (a₂ + (a₃ + v.val).val).val)) =
              fun v : W₃ => Q_fin.eval (a₃ + v.val) := funext fun v => (hA_on_W2 _).symm
          rw [hfn]
          exact isSumOfAffineProducts_comp_affine hQf_deg a₃ W₃.subtype
        have hB_deg' : IsSumOfAffineProducts (P.r_prev - 1)
            (fun v : W₃ => B.eval (a₁ + (a₂ + (a₃ + v.val).val).val)) := by
          have hfn : (fun v : W₃ => B.eval (a₁ + (a₂ + (a₃ + v.val).val).val)) =
              fun v : W₃ => B_sub.eval (a₃ + v.val) := by
            funext v
            simp only [B_sub, SharedMultFormula.restrictAffine_eval, LinearMap.comp_apply,
              Submodule.coe_subtype, Submodule.coe_add, add_assoc]
          rw [hfn]; exact hB_deg
        have hG_eq : (fun v : W₃ => G.eval (a₁ + (a₂ + (a₃ + v.val).val).val)) =
            fun v : W₃ => (L (a₁ + (a₂ + (a₃ + v.val).val).val) + cG) +
              A.eval (a₁ + (a₂ + (a₃ + v.val).val).val) * B.eval (a₁ + (a₂ + (a₃ + v.val).val).val) :=
          funext fun v => hG_form _
        rw [hG_eq]
        have hmul_deg := (hA_deg.mul hB_deg').mono (by have := P.hr_prev; omega : P.M + (P.r_prev - 1) ≤ r - 1)
        exact hL_deg.add hmul_deg
      have htr1 := hasDegLtRestriction_trans_subspace (f := fun w : W₁ => G.eval (a₁ + w.val))
        a₂ W₂ hdim₂ hdeg_on_W2
      have htr2 := hasDegLtRestriction_trans_subspace (f := G.eval) a₁ W₁ hdim₁ htr1
      have hcod_nat := affDegCodim_le_of_has htr2
      have hcod_q : (affDegCodim G.eval r : ℚ) ≤
          ((c₁ + c₂ : ℕ) : ℚ) + (affDegCodim B_sub.eval P.r_prev : ℚ) := by
        have : affDegCodim G.eval r ≤ (c₁ + c₂) + affDegCodim B_sub.eval P.r_prev := by omega
        exact_mod_cast this
      dsimp only [CostB] at hCB
      linarith only [hcod_q, hc12_rat, hB_prev, hCB]

/-- **Generic Dynamic Re-Simplification Bootstrap Theorem (`shared_formula_dynamic_bootstrap`):**
Given any certified parameter tuple `P : DynamicBootstrapCert` and base bound
`(affDegCodim G.eval P.r_prev : ℚ) ≤ P.α_prev * (G.andSize : ℚ)` for all shared-variable formulas,
proves `(affDegCodim F.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (F.andSize : ℚ)` for EVERY
shared-variable formula `F` of EVERY finite size `s ≥ 0` (with ZERO additive constant!). -/
theorem shared_formula_dynamic_bootstrap (P : DynamicBootstrapCert)
    (hprev : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U),
      (affDegCodim G.eval P.r_prev : ℚ) ≤ P.α_prev * (G.andSize : ℚ)) :
    ∀ (s : ℕ) (K : Type u) [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      (F : SharedMultFormula K), F.andSize ≤ s →
      (affDegCodim F.eval (P.M + 2 * P.r_prev - 1) : ℚ) ≤ P.α * (F.andSize : ℚ) := by
  set r : ℕ := P.M + 2 * P.r_prev - 1
  set μ : ℚ := 1 / 2 + 1 / (2 * (P.M : ℚ))
  set ε : ℚ := (1 : ℚ) / ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ)
  have hM_ge2 : 2 ≤ P.M := P.hM
  have hr_ge5 : 5 ≤ r := by have := P.hr_prev; omega
  have hr_sub1 : r - 1 = P.M + 2 * P.r_prev - 2 := by omega
  have hM_pos : (0 : ℚ) < (P.M : ℚ) := by exact_mod_cast (show 0 < P.M by omega)
  have hμ_gt_half : (1 / 2 : ℚ) < μ := by
    dsimp only [μ]; have : (0 : ℚ) < 1 / (2 * (P.M : ℚ)) := by positivity
    linarith
  have hμ_le_34 : μ ≤ 3 / 4 := by
    dsimp only [μ]
    have hM2 : (2 : ℚ) ≤ (P.M : ℚ) := by exact_mod_cast hM_ge2
    have h1 : 1 / (2 * (P.M : ℚ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hμ_pos : 0 < μ := by linarith
  have h1mμ_pos : 0 < 1 - μ := by linarith
  have h1_2μ_neg : 1 - 2 * μ ≤ 0 := by linarith
  have hμ_sub_ap : 0 < μ - (1 - μ) * P.α_prev := by nlinarith [P.hαp_le]
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have : (0 : ℚ) < ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < P.M + 2 * P.r_prev - 2 by omega)
    positivity
  have hα_eps : ε < P.α := P.hα_eps
  have h1A : μ * (1 - P.q₀) ≤ P.α := P.h1A
  have h1B : (μ + (1 - μ) * P.α_prev) / 2 + μ * ε ≤ P.α := P.h1B
  have h2A : μ * (1 - P.δ) ≤ P.α := P.h2A
  have h2B : (μ + (1 - μ) * (P.q₀ + 2 * P.δ)) / 2 + ε ≤ P.α := P.h2B
  have h3a : (μ + (1 - μ) * (P.q₀ + P.γ_cut)) / 2 + ε ≤ P.α := P.h3a
  have h3b_xs : (P.α + P.q₀) / 2 + 2 * ε ≤ P.α := P.h3b_xs
  have h3b_and : (μ + (1 - μ) * P.q₀) / 2 + ε ≤ P.α := P.h3b_and
  have h3b_Pm0_le : μ * (1 - P.γ_cut) + (1 - μ) * P.q₀ ≤ P.α := P.h3b_Pm0_le
  have h3b_Pm0 : (1 - P.α) * ε ≤ (P.α - (μ * (1 - P.γ_cut) + (1 - μ) * P.q₀)) * (P.α - ε) := P.h3b_Pm0
  have h3b_col_nn : 0 ≤ 2 * μ + (1 - μ) * P.q₀ - P.α + (1 - 2 * μ) * P.γ_cut := P.h3b_col_nonneg
  have h3b_col : (2 * μ + (1 - μ) * P.q₀ - P.α + (1 - 2 * μ) * P.γ_cut) / 2 + (3 - P.α) * ε ≤ P.α := P.h3b_col
  have h3b_y0_le : μ * (1 - P.γ_cut / 2) + (1 - μ) * P.q₀ ≤ P.α := P.h3b_y0_le
  have h3b_y0 : (1 - P.α) * ε ≤ (P.α - (μ * (1 - P.γ_cut / 2) + (1 - μ) * P.q₀)) * (P.α - ε) := P.h3b_y0
  have h3b_y1 : (1 + (1 - μ) * P.q₀ - (1 - μ) * P.α) / 2 + (2 + (1 - μ) * (1 - P.α)) * ε ≤ P.α := P.h3b_y1
  have h3b_xi_lo :
      (μ + (1 - μ) * P.q₀ + ((1 - μ) * P.α_prev - μ) * P.γ_cut / 2 - (1 - μ) * P.α_prev - μ * P.α) * (P.α - ε) +
      (1 - μ) * (P.α_prev - P.α) + (1 + μ - μ * P.α) * ε ≤ 0 := P.h3b_xi_lo
  have h3b_xi_hi :
      (μ + (1 - μ) * P.q₀ + ((1 - μ) * P.α_prev - μ) * P.γ_cut / 2 - (1 - μ) * P.α_prev - μ * P.α) * (1 / 2) +
      (1 - μ) * (P.α_prev - P.α) + (1 + μ - μ * P.α) * ε ≤ 0 := P.h3b_xi_hi
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro K _ _ _ F hFs
    obtain ⟨G, hGeval, hGsz, hGmin⟩ := F.exists_minFormula
    rw [← hGeval]
    suffices hG : (affDegCodim G.eval r : ℚ) ≤ P.α * (G.andSize : ℚ) by
      have hGsz_q : (G.andSize : ℚ) ≤ (F.andSize : ℚ) := by exact_mod_cast hGsz
      nlinarith [P.hα_pos]
    by_cases hlt : G.andSize < s
    · exact ih G.andSize hlt K G le_rfl
    have hGs : G.andSize = s := by omega
    -- Base case: `s ≤ r - 2` => `deg(G) ≤ s + 1 ≤ r - 1` => `affDegCodim G.eval r = 0`!
    by_cases hbase : s ≤ r - 2
    · have h0 : affDegCodim G.eval r = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine affDegCodim_le_of_has ⟨0, ⊤, by rw [finrank_top, add_zero], ?_⟩
        have hdeg := G.eval_isSumOfAffineProducts.mono (by omega : G.andSize + 1 ≤ r - 1)
        have hfn : (fun w : (⊤ : Submodule F2 K) => G.eval (0 + w.val)) =
            fun w => G.eval ((⊤ : Submodule F2 K).subtype w) := by funext w; simp
        rw [hfn]
        exact isSumOfAffineProducts_comp_linear hdeg (⊤ : Submodule F2 K).subtype
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (le_of_lt P.hα_pos) (Nat.cast_nonneg _)
    -- Now `s ≥ r - 1`! Hence `1 ≤ ε * s`!
    have hs_ge : r - 1 ≤ s := by omega
    have h1_le_εs : (1 : ℚ) ≤ ε * (s : ℚ) := by
      dsimp only [ε]
      have hd_pos : (0 : ℚ) < ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ) := by
        exact_mod_cast (show 0 < P.M + 2 * P.r_prev - 2 by omega)
      have hs_ge_q : ((P.M + 2 * P.r_prev - 2 : ℕ) : ℚ) ≤ (s : ℚ) := by
        exact_mod_cast (show P.M + 2 * P.r_prev - 2 ≤ s by omega)
      rw [one_div, inv_mul_eq_div, one_le_div hd_pos]
      exact hs_ge_q
    -- Flatten top-level XORs of minimal-size `G`!
    let L := (G.flattenXor).1
    let cG := (G.flattenXor).2.1
    let terms := (G.flattenXor).2.2
    have hterms_sz : SharedMultFormula.sumPairSize terms = G.andSize := G.flattenXor_andSize
    have hterms_eval : ∀ x : K, (L x + cG) + SharedMultFormula.evalPairList terms x = G.eval x :=
      G.flattenXor_eval
    match hts : terms with
    | [] =>
      simp [SharedMultFormula.sumPairSize] at hterms_sz; omega
    | p₁ :: p₂ :: rest =>
      -- XOR case: sequential restriction on `G₁` and `G₂` (`s₁ + s₂ = s`, `s₁, s₂ ≥ 1`)!
      let G₁ : SharedMultFormula K := .mul p₁.1 p₁.2
      let G₂ : SharedMultFormula K := SharedMultFormula.ofXorList L cG (p₂ :: rest)
      have hs1_pos : 1 ≤ G₁.andSize := by simp [G₁, SharedMultFormula.andSize]
      have hs2_pos : 1 ≤ G₂.andSize := by
        simp only [G₂, SharedMultFormula.ofXorList_andSize, SharedMultFormula.sumPairSize,
          List.map_cons, List.sum_cons, SharedMultFormula.pairSize]
        omega
      have hsum_sz : G₁.andSize + G₂.andSize = G.andSize := by
        rw [← hterms_sz]
        simp [G₁, G₂, SharedMultFormula.andSize, SharedMultFormula.ofXorList_andSize,
          SharedMultFormula.sumPairSize, SharedMultFormula.pairSize]
      have h1 := ih G₁.andSize (by omega) K G₁ le_rfl
      obtain ⟨a₁, W₁, hdim₁, hdeg₁⟩ := affDegCodim_spec G₁.eval r
      let G₂' : SharedMultFormula W₁ := G₂.restrictSub a₁ W₁
      have hG2'_sz : G₂'.andSize = G₂.andSize := G₂.restrictSub_andSize a₁ W₁
      have h2 := ih G₂.andSize (by omega) W₁ G₂' (le_of_eq hG2'_sz)
      obtain ⟨a₂, W₂, hdim₂, hdeg₂⟩ := affDegCodim_spec G₂'.eval r
      let W : Submodule F2 K := W₂.map W₁.subtype
      let e : W₂ ≃ₗ[F2] W := Submodule.equivMapOfInjective W₁.subtype W₁.injective_subtype W₂
      have hdimW : Module.finrank F2 W = Module.finrank F2 W₂ :=
        Submodule.finrank_map_subtype_eq W₁ W₂
      have hG_deg : HasDegLtRestriction G.eval r (affDegCodim G₁.eval r + affDegCodim G₂'.eval r) := by
        refine ⟨a₁ + a₂.val, W, by omega, ?_⟩
        have hG1_W := isSumOfAffineProducts_translate_subspace hdeg₁ a₂ W₂
        have hG2_W : IsSumOfAffineProducts (r - 1) (fun w : W => G₂.eval (a₁ + a₂.val + w.val)) := by
          have hpull := isSumOfAffineProducts_comp_linear hdeg₂ e.symm.toLinearMap
          have hfn : (fun w : W => G₂.eval (a₁ + a₂.val + w.val)) =
              fun w : W => G₂'.eval (a₂ + (e.symm w).val) := by
            funext w
            rw [G₂.restrictSub_eval]
            have hew : (e (e.symm w)).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
            have hval : (e (e.symm w)).val = ((e.symm w).val : W₁).val := rfl
            rw [← hew, hval, add_assoc]; rfl
          rw [hfn]; exact hpull
        have hG_eq : (fun w : W => G.eval (a₁ + a₂.val + w.val)) =
            fun w : W => G₁.eval (a₁ + a₂.val + w.val) + G₂.eval (a₁ + a₂.val + w.val) := by
          funext w
          rw [← hterms_eval (a₁ + a₂.val + w.val)]
          simp only [G₁, G₂, SharedMultFormula.eval, SharedMultFormula.ofXorList_eval,
            SharedMultFormula.evalPairList, List.map_cons, List.sum_cons]
          ring
        rw [hG_eq]
        exact hG1_W.add hG2_W
      have hcod_nat := affDegCodim_le_of_has hG_deg
      have hcod_q : (affDegCodim G.eval r : ℚ) ≤
          (affDegCodim G₁.eval r : ℚ) + (affDegCodim G₂'.eval r : ℚ) := by exact_mod_cast hcod_nat
      have hsum_q : (G₁.andSize : ℚ) + (G₂'.andSize : ℚ) = (G.andSize : ℚ) := by
        rw [hG2'_sz]; exact_mod_cast hsum_sz
      change (affDegCodim G₁.eval r : ℚ) ≤ P.α * (G₁.andSize : ℚ) at h1
      change (affDegCodim G₂'.eval r : ℚ) ≤ P.α * (G₂'.andSize : ℚ) at h2
      rw [← hsum_q, mul_add]
      linarith only [h1, h2, hcod_q]
    | [(A0, B0)] =>
      -- AND-rooted case: `G.eval x = (L x + cG) + A0.eval x * B0.eval x`, WLOG `A.andSize ≤ B.andSize`!
      have hmem : (A0, B0) ∈ (G.flattenXor).2.2 := by
        change (A0, B0) ∈ terms; rw [hts]; exact List.mem_cons_self ..
      have hAB0_min : (SharedMultFormula.mul A0 B0).IsMinFormula := hGmin.mem_flattenXor_min hmem
      have hAB0_sz : A0.andSize + B0.andSize + 1 = s := by
        simpa [SharedMultFormula.sumPairSize, SharedMultFormula.pairSize, hGs] using hterms_sz
      -- Swap WLOG so `A.andSize ≤ B.andSize`:
      let A : SharedMultFormula K := if A0.andSize ≤ B0.andSize then A0 else B0
      let B : SharedMultFormula K := if A0.andSize ≤ B0.andSize then B0 else A0
      have hAB_le : A.andSize ≤ B.andSize := by
        dsimp only [A, B]; split_ifs with h <;> omega
      have hAB_sz : A.andSize + B.andSize + 1 = s := by
        dsimp only [A, B]; split_ifs <;> omega
      have hA_nc : NonConst A.eval := by
        dsimp only [A]; split_ifs
        · exact hAB0_min.nonConst_mul_left
        · exact hAB0_min.nonConst_mul_right
      have hG_form : ∀ x : K, G.eval x = (L x + cG) + A.eval x * B.eval x := fun x => by
        rw [← hterms_eval x]
        simp only [SharedMultFormula.evalPairList, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        dsimp only [A, B]; split_ifs <;> ring
      set K_sz : ℕ := A.andSize
      set K' : ℕ := B.andSize
      rw [hGs]
      -- Helper 1: forcing `A = 0` on `a + W` at codim `c` makes `G = L + cG` (deg `≤ 1 ≤ r - 1`)!
      have hgoal_A0 : ∀ (a : K) (W : Submodule F2 K) (c : ℕ),
          Module.finrank F2 K ≤ Module.finrank F2 W + c →
          (∀ w : W, A.eval (a + w.val) = 0) →
          (c : ℚ) ≤ P.α * (s : ℚ) →
          (affDegCodim G.eval r : ℚ) ≤ P.α * (s : ℚ) := by
        intro a W c hdim hA0 hc_le
        have hdeg : HasDegLtRestriction G.eval r c := by
          refine ⟨a, W, hdim, ?_⟩
          have hfn : (fun w : W => G.eval (a + w.val)) =
              fun w : W => (L.comp W.subtype) w + (L a + cG) := by
            funext w
            rw [hG_form, hA0 w, zero_mul, add_zero, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
            ring
          rw [hfn]
          exact IsSumOfAffineProducts.of_affine (by omega : 1 ≤ r - 1) _ _
        exact le_trans (by exact_mod_cast affDegCodim_le_of_has hdeg) hc_le
      -- Helper 2: forcing `A = 1` on `a + W` at codim `c` with `c ≤ α * (K_sz + 1)` closes via IH on `B`!
      have hgoal_A1 : ∀ (a : K) (W : Submodule F2 K) (c : ℕ),
          Module.finrank F2 K ≤ Module.finrank F2 W + c →
          (∀ w : W, A.eval (a + w.val) = 1) →
          (c : ℚ) ≤ P.α * ((K_sz + 1 : ℕ) : ℚ) →
          (affDegCodim G.eval r : ℚ) ≤ P.α * (s : ℚ) := by
        intro a W c hdim hA1 hc_le
        let H : SharedMultFormula W := .xor (.aff (L.comp W.subtype) (L a + cG)) (B.restrictSub a W)
        have hH_sz : H.andSize = K' := by
          simp [H, SharedMultFormula.andSize, SharedMultFormula.restrictSub_andSize, K']
        have hH_eval : (fun w : W => G.eval (a + w.val)) = H.eval := by
          funext w
          rw [hG_form, hA1 w, one_mul]
          simp only [H, SharedMultFormula.eval, SharedMultFormula.restrictSub_eval,
            LinearMap.comp_apply, Submodule.coe_subtype, map_add]
          ring
        have hIH_H := ih K' (by omega) W H (le_of_eq hH_sz)
        rw [hH_sz, ← hH_eval] at hIH_H
        change (affDegCodim (fun w : W => G.eval (a + w.val)) r : ℚ) ≤ P.α * (K' : ℚ) at hIH_H
        have htr := affDegCodim_le_trans_subspace (f := G.eval) (r := r) a W hdim (le_refl _)
        have htr_q : (affDegCodim G.eval r : ℚ) ≤
            (c : ℚ) + (affDegCodim (fun w : W => G.eval (a + w.val)) r : ℚ) := by exact_mod_cast htr
        have hs_eq_q : ((K_sz + 1 : ℕ) : ℚ) + (K' : ℚ) = (s : ℚ) := by exact_mod_cast (by omega : K_sz + 1 + K' = s)
        rw [← hs_eq_q, mul_add]
        linarith only [htr_q, hc_le, hIH_H]
      -- Subcase 0: `(K_sz + 1 : ℚ) ≤ P.α * s` -> force `A = 0` via Theorem B1!
      by_cases hSub0 : ((K_sz + 1 : ℕ) : ℚ) ≤ P.α * (s : ℚ)
      · obtain ⟨a, W, hdim, hA0⟩ := shared_formula_hasConstRestriction A hA_nc.1
        exact hgoal_A0 a W (K_sz + 1) hdim hA0 hSub0
      push Not at hSub0
      -- Now we have exact bounds on `K_sz` and `K'`:
      have hK_le_half : (K_sz : ℚ) ≤ (s : ℚ) / 2 := by
        have h2K : 2 * K_sz ≤ s := by omega
        have h2K_q : (2 : ℚ) * (K_sz : ℚ) ≤ (s : ℚ) := by exact_mod_cast h2K
        linarith
      have hK_ge_lo : (P.α - ε) * (s : ℚ) ≤ (K_sz : ℚ) := by
        push_cast at hSub0; linarith
      have hK_pos : (0 : ℚ) < (K_sz : ℚ) := by
        have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
        have : 0 < (P.α - ε) * (s : ℚ) := mul_pos (by linarith [P.hα_eps]) hs_pos
        linarith
      have hK'_eq : (K' : ℚ) = (s : ℚ) - 1 - (K_sz : ℚ) := by
        have h1 : K_sz + K' + 1 = s := hAB_sz
        have h1_q : (K_sz : ℚ) + (K' : ℚ) + 1 = (s : ℚ) := by exact_mod_cast h1
        linarith
      -- Initialize Dynamic Hold-Back Loop on `A`!
      obtain ⟨Q_init, B_init, hA_res_eval, hA_res_sz, hQ_init_deg, hB_init_big⟩ :=
        SharedMultFormula.resimplifyBigList (A.flattenXor).2.2 (by omega : 1 ≤ P.M)
      let Q₀ : SharedMultFormula K := .xor (.aff (A.flattenXor).1 (A.flattenXor).2.1) Q_init
      have hQ₀_deg : IsSumOfAffineProducts P.M Q₀.eval :=
        (IsSumOfAffineProducts.of_affine (by omega : 1 ≤ P.M) _ _).add hQ_init_deg
      have hQ₀_bud : 0 + Q₀.andSize + SharedMultFormula.sumPairSize B_init ≤ K_sz := by
        have h1 : Q₀.andSize = Q_init.andSize := by simp [Q₀, SharedMultFormula.andSize]
        have h2 : SharedMultFormula.sumPairSize (A.flattenXor).2.2 = K_sz := A.flattenXor_andSize
        omega
      have hQ₀_eval : ∀ x : K, Q₀.eval x + SharedMultFormula.evalPairList B_init x = A.eval x := fun x => by
        change ((A.flattenXor).1 x + (A.flattenXor).2.1) + Q_init.eval x +
          SharedMultFormula.evalPairList B_init x = A.eval x
        rw [add_assoc, ← hA_res_eval x]
        exact A.flattenXor_eval x
      obtain ⟨a₁, W₁, s_paid₁, c₁, Q₁, B₁, hdim₁, hc₁_rat, hbud₁, hpaid₁_le,
        hQ₁_deg, hB₁_big, hEval₁, hExit⟩ :=
        dynamic_holdback_loop hM_ge2 K_sz (q₀ := P.q₀) P.hδ_pos (SharedMultFormula.sumPairSize B_init)
          K Q₀ B_init 0 le_rfl hQ₀_deg hB_init_big hQ₀_bud (by
            simp only [Nat.cast_zero]; exact mul_nonneg (by linarith only [P.hδ_lt]) (le_of_lt hK_pos))
      simp only [zero_add] at hbud₁ hpaid₁_le hExit
      change (c₁ : ℚ) ≤ μ * (s_paid₁ : ℚ) at hc₁_rat
      have hA_on_W₁ : ∀ w : W₁, Q₁.eval w + SharedMultFormula.evalPairList B₁ w = A.eval (a₁ + w.val) :=
        fun w => (hEval₁ w).trans (hQ₀_eval (a₁ + w.val))
      -- Split on the 3 exits of the Hold-Back Loop!
      rcases hExit with hEx1 | ⟨hEx2_q0, hEx2_sB⟩ | ⟨hEx3_q0, hEx3_sB, X_m, Y_m, hB₁_single⟩
      · -- ==================== EXIT 1: `s_Q + s_dead ≥ q₀ * K_sz` ====================
        exact bootstrap_exit1 P hprev G A B L cG a₁ W₁ Q₁ B₁ hdim₁ hc₁_rat hbud₁ hQ₁_deg hB₁_big
          hA_on_W₁ hEx1 hG_form rfl hAB_sz hK_le_half hK_pos h1_le_εs hgoal_A0 hgoal_A1
      · -- ==================== EXIT 2: `s_Q + s_dead < q₀ K` AND `s_B ≤ 2 δ K` ====================
        let A₁ : SharedMultFormula W₁ := .xor Q₁ (SharedMultFormula.ofXorList 0 0 B₁)
        have hA₁_eval : ∀ w : W₁, A₁.eval w = A.eval (a₁ + w.val) := fun w => by
          simp only [A₁, SharedMultFormula.eval, SharedMultFormula.ofXorList_eval,
            LinearMap.zero_apply, zero_add]
          exact hA_on_W₁ w
        have hA₁_sz : A₁.andSize = Q₁.andSize + SharedMultFormula.sumPairSize B₁ := by
          simp [A₁, SharedMultFormula.andSize, SharedMultFormula.ofXorList_andSize]
        by_cases hA1 : ∀ w : W₁, A₁.eval w = 1
        · -- Branch 2A: `A|_{U_1} ≡ 1`, `s_paid₁ ≤ (1 - δ) * K_sz`!
          refine hgoal_A1 a₁ W₁ c₁ hdim₁ (fun w => (hA₁_eval w).symm.trans (hA1 w)) ?_
          have h1 : μ * (s_paid₁ : ℚ) ≤ μ * ((1 - P.δ) * (K_sz : ℚ)) :=
            mul_le_mul_of_nonneg_left hpaid₁_le (le_of_lt hμ_pos)
          have h2 : μ * (1 - P.δ) * (K_sz : ℚ) ≤ P.α * (K_sz : ℚ) :=
            mul_le_mul_of_nonneg_right h2A (le_of_lt hK_pos)
          have h3 : P.α * (K_sz : ℚ) ≤ P.α * ((K_sz + 1 : ℕ) : ℚ) := by
            push_cast; linarith only [P.hα_pos]
          linarith only [hc₁_rat, h1, h2, h3]
        · -- Branch 2B: `∃ w₀, A₁.eval w₀ = 0`: Linearization on `A₁` (`s_rem ≤ (q₀ + 2δ) K`)!
          push Not at hA1
          rcases hA1 with ⟨w₀, hw₀⟩
          have hw₀0 : A₁.eval w₀ = 0 := (f2_eq_zero_or_one _).resolve_right hw₀
          obtain ⟨a₂, W₂, hdim₂, hA0⟩ := shared_formula_hasConstRestriction A₁ ⟨w₀, hw₀0⟩
          have htr := hasConstRestriction_trans_subspace (f := A.eval) a₁ W₁ hdim₁
            ⟨a₂, W₂, hdim₂, fun v => by dsimp only; exact (hA₁_eval _).symm.trans (hA0 v)⟩
          rcases htr with ⟨aF, WF, hdimF, hAF0⟩
          refine hgoal_A0 aF WF (c₁ + (A₁.andSize + 1)) hdimF hAF0 ?_
          have hQ1_lt : (Q₁.andSize : ℚ) ≤ (K_sz : ℚ) - (s_paid₁ : ℚ) - (SharedMultFormula.sumPairSize B₁ : ℚ) := by
            have h1 : (s_paid₁ : ℚ) + (Q₁.andSize : ℚ) + (SharedMultFormula.sumPairSize B₁ : ℚ) ≤ (K_sz : ℚ) := by
              exact_mod_cast hbud₁
            linarith only [h1]
          have hsrem_le : (A₁.andSize : ℚ) ≤ (P.q₀ + 2 * P.δ) * (K_sz : ℚ) := by
            rw [hA₁_sz]; push_cast; linarith only [hQ1_lt, hEx2_q0, hEx2_sB]
          have hsp_le : (s_paid₁ : ℚ) ≤ (K_sz : ℚ) - (A₁.andSize : ℚ) := by
            have h1 : s_paid₁ + A₁.andSize ≤ K_sz := by omega
            have h1_q : (s_paid₁ : ℚ) + (A₁.andSize : ℚ) ≤ (K_sz : ℚ) := by exact_mod_cast h1
            linarith only [h1_q]
          have hstep1 : (c₁ : ℚ) + (A₁.andSize : ℚ) + 1 ≤
              (μ + (1 - μ) * (P.q₀ + 2 * P.δ)) * (K_sz : ℚ) + 1 := by
            have ha : μ * (s_paid₁ : ℚ) ≤ μ * ((K_sz : ℚ) - (A₁.andSize : ℚ)) :=
              mul_le_mul_of_nonneg_left hsp_le (le_of_lt hμ_pos)
            have hb : (1 - μ) * (A₁.andSize : ℚ) ≤ (1 - μ) * ((P.q₀ + 2 * P.δ) * (K_sz : ℚ)) :=
              mul_le_mul_of_nonneg_left hsrem_le (le_of_lt h1mμ_pos)
            linarith only [hc₁_rat, ha, hb]
          have hcoef_nn : (0 : ℚ) ≤ μ + (1 - μ) * (P.q₀ + 2 * P.δ) := by
            nlinarith only [hμ_pos, h1mμ_pos, P.hq0_pos, P.hδ_pos]
          have hstep2 : (μ + (1 - μ) * (P.q₀ + 2 * P.δ)) * (K_sz : ℚ) + 1 ≤
              (μ + (1 - μ) * (P.q₀ + 2 * P.δ)) * ((s : ℚ) / 2) + ε * (s : ℚ) := by
            have ha := mul_le_mul_of_nonneg_left hK_le_half hcoef_nn
            linarith only [ha, h1_le_εs]
          have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
          have hstep3 : ((μ + (1 - μ) * (P.q₀ + 2 * P.δ)) / 2 + ε) * (s : ℚ) ≤ P.α * (s : ℚ) :=
            mul_le_mul_of_nonneg_right h2B hs_nn
          push_cast; linarith only [hstep1, hstep2, hstep3]
      · -- ==================== EXIT 3: `B₁ = [(X_m, Y_m)]` with `sB > 2 δ K` ====================
        set sB : ℕ := SharedMultFormula.pairSize (X_m, Y_m)
        have hB₁_sz : SharedMultFormula.sumPairSize B₁ = sB := by
          rw [hB₁_single]; simp [SharedMultFormula.sumPairSize, sB]
        have hPm_big := hB₁_big (X_m, Y_m) (by rw [hB₁_single]; exact List.mem_cons_self ..)
        have hsB_geM : P.M ≤ sB := hPm_big.1
        have hPm_min : (SharedMultFormula.mul X_m Y_m).IsMinFormula := hPm_big.2
        rw [hB₁_sz] at hbud₁ hEx3_q0 hEx3_sB
        have hQ1_lt_q0 : (Q₁.andSize : ℚ) < P.q₀ * (K_sz : ℚ) := by
          have h1 : (s_paid₁ : ℚ) + (Q₁.andSize : ℚ) + (sB : ℚ) ≤ (K_sz : ℚ) := by exact_mod_cast hbud₁
          linarith only [h1, hEx3_q0]
        have hA_on_W1' : ∀ w : W₁, A.eval (a₁ + w.val) = Q₁.eval w + X_m.eval w * Y_m.eval w := fun w => by
          rw [← hA_on_W₁ w, hB₁_single]
          simp [SharedMultFormula.evalPairList]
        -- Subcase 3a (`sB ≤ γ_cut * K_sz`) vs Subcase 3b (`γ_cut * K_sz < sB`)
        by_cases h3a_case : (sB : ℚ) ≤ P.γ_cut * (K_sz : ℚ)
        · -- ==================== SUBCASE 3a ====================
          let A₁ : SharedMultFormula W₁ := .xor Q₁ (.mul X_m Y_m)
          have hA₁_eval : ∀ w : W₁, A₁.eval w = A.eval (a₁ + w.val) := fun w => by
            rw [hA_on_W1']; rfl
          have hA₁_sz : A₁.andSize = Q₁.andSize + sB := rfl
          by_cases hA1 : ∀ w : W₁, A₁.eval w = 1
          · refine hgoal_A1 a₁ W₁ c₁ hdim₁ (fun w => (hA₁_eval w).symm.trans (hA1 w)) ?_
            have h1 : μ * (s_paid₁ : ℚ) ≤ μ * ((1 - P.δ) * (K_sz : ℚ)) :=
              mul_le_mul_of_nonneg_left hpaid₁_le (le_of_lt hμ_pos)
            have h2 : μ * (1 - P.δ) * (K_sz : ℚ) ≤ P.α * (K_sz : ℚ) :=
              mul_le_mul_of_nonneg_right h2A (le_of_lt hK_pos)
            have h3 : P.α * (K_sz : ℚ) ≤ P.α * ((K_sz + 1 : ℕ) : ℚ) := by
              push_cast; linarith only [P.hα_pos]
            linarith only [hc₁_rat, h1, h2, h3]
          · push Not at hA1
            rcases hA1 with ⟨w₀, hw₀⟩
            have hw₀0 : A₁.eval w₀ = 0 := (f2_eq_zero_or_one _).resolve_right hw₀
            obtain ⟨a₂, W₂, hdim₂, hA0⟩ := shared_formula_hasConstRestriction A₁ ⟨w₀, hw₀0⟩
            have htr := hasConstRestriction_trans_subspace (f := A.eval) a₁ W₁ hdim₁
              ⟨a₂, W₂, hdim₂, fun v => by dsimp only; exact (hA₁_eval _).symm.trans (hA0 v)⟩
            rcases htr with ⟨aF, WF, hdimF, hAF0⟩
            refine hgoal_A0 aF WF (c₁ + (A₁.andSize + 1)) hdimF hAF0 ?_
            have hsrem_le : (A₁.andSize : ℚ) ≤ (P.q₀ + P.γ_cut) * (K_sz : ℚ) := by
              rw [hA₁_sz]; push_cast; linarith only [hQ1_lt_q0, h3a_case]
            have hsp_le : (s_paid₁ : ℚ) ≤ (K_sz : ℚ) - (A₁.andSize : ℚ) := by
              have h1 : s_paid₁ + A₁.andSize ≤ K_sz := by omega
              have h1_q : (s_paid₁ : ℚ) + (A₁.andSize : ℚ) ≤ (K_sz : ℚ) := by exact_mod_cast h1
              linarith only [h1_q]
            have hstep1 : (c₁ : ℚ) + (A₁.andSize : ℚ) + 1 ≤
                (μ + (1 - μ) * (P.q₀ + P.γ_cut)) * (K_sz : ℚ) + 1 := by
              have ha : μ * (s_paid₁ : ℚ) ≤ μ * ((K_sz : ℚ) - (A₁.andSize : ℚ)) :=
                mul_le_mul_of_nonneg_left hsp_le (le_of_lt hμ_pos)
              have hb : (1 - μ) * (A₁.andSize : ℚ) ≤ (1 - μ) * ((P.q₀ + P.γ_cut) * (K_sz : ℚ)) :=
                mul_le_mul_of_nonneg_left hsrem_le (le_of_lt h1mμ_pos)
              linarith only [hc₁_rat, ha, hb]
            have hcoef_nn : (0 : ℚ) ≤ μ + (1 - μ) * (P.q₀ + P.γ_cut) := by
              nlinarith only [hμ_pos, h1mμ_pos, P.hq0_pos, P.hgcut_pos]
            have hstep2 : (μ + (1 - μ) * (P.q₀ + P.γ_cut)) * (K_sz : ℚ) + 1 ≤
                (μ + (1 - μ) * (P.q₀ + P.γ_cut)) * ((s : ℚ) / 2) + ε * (s : ℚ) := by
              have ha := mul_le_mul_of_nonneg_left hK_le_half hcoef_nn
              linarith only [ha, h1_le_εs]
            have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
            have hstep3 : ((μ + (1 - μ) * (P.q₀ + P.γ_cut)) / 2 + ε) * (s : ℚ) ≤ P.α * (s : ℚ) :=
              mul_le_mul_of_nonneg_right h3a hs_nn
            push_cast; linarith only [hstep1, hstep2, hstep3]
        · -- ==================== SUBCASE 3b (`γ_cut * K_sz < sB`) ====================
          push Not at h3a_case
          exact bootstrap_exit3b P hprev G A B L cG a₁ W₁ Q₁ X_m Y_m hdim₁ hc₁_rat hbud₁
            hQ1_lt_q0 hG_form rfl hAB_sz hK_le_half hK_ge_lo h1_le_εs rfl hsB_geM hPm_min
            h3a_case hA_on_W1' hgoal_A0 hgoal_A1

/-! ### Certified Concrete Stages (`19/40` at `r = 607` AND 4-Stage Chain `91/200` at `r = 34049`!) -/

private def certStage1_19_40 : DynamicBootstrapCert where
  r_prev := 4
  M := 600
  α_prev := 1 / 2
  α := 19 / 40
  q₀ := 55 / 1000
  δ := 55 / 1000
  γ_cut := 77 / 100
  hr_prev := by norm_num
  hM := by norm_num
  hα_pos := by norm_num
  hα_le := by norm_num
  hαp_le := by norm_num
  hq0_pos := by norm_num
  hδ_pos := by norm_num
  hδ_lt := by norm_num
  hgcut_pos := by norm_num
  hgcut_lt := by norm_num
  hα_eps := by norm_num
  h1A := by norm_num
  h1B := by norm_num
  h2A := by norm_num
  h2B := by norm_num
  h3a := by norm_num
  h3b_xs := by norm_num
  h3b_and := by norm_num
  h3b_Pm0_le := by norm_num
  h3b_Pm0 := by norm_num
  h3b_col_nonneg := by norm_num
  h3b_col := by norm_num
  h3b_y0_le := by norm_num
  h3b_y0 := by norm_num
  h3b_y1 := by norm_num
  h3b_xi_lo := by norm_num
  h3b_xi_hi := by norm_num

private def certChain1 : DynamicBootstrapCert where
  r_prev := 4
  M := 2000
  α_prev := 1 / 2
  α := 466 / 1000
  q₀ := 70 / 1000
  δ := 70 / 1000
  γ_cut := 77 / 100
  hr_prev := by norm_num
  hM := by norm_num
  hα_pos := by norm_num
  hα_le := by norm_num
  hαp_le := by norm_num
  hq0_pos := by norm_num
  hδ_pos := by norm_num
  hδ_lt := by norm_num
  hgcut_pos := by norm_num
  hgcut_lt := by norm_num
  hα_eps := by norm_num
  h1A := by norm_num
  h1B := by norm_num
  h2A := by norm_num
  h2B := by norm_num
  h3a := by norm_num
  h3b_xs := by norm_num
  h3b_and := by norm_num
  h3b_Pm0_le := by norm_num
  h3b_Pm0 := by norm_num
  h3b_col_nonneg := by norm_num
  h3b_col := by norm_num
  h3b_y0_le := by norm_num
  h3b_y0 := by norm_num
  h3b_y1 := by norm_num
  h3b_xi_lo := by norm_num
  h3b_xi_hi := by norm_num

private def certChain2 : DynamicBootstrapCert where
  r_prev := 2007
  M := 2000
  α_prev := 466 / 1000
  α := 458 / 1000
  q₀ := 86 / 1000
  δ := 86 / 1000
  γ_cut := 72 / 100
  hr_prev := by norm_num
  hM := by norm_num
  hα_pos := by norm_num
  hα_le := by norm_num
  hαp_le := by norm_num
  hq0_pos := by norm_num
  hδ_pos := by norm_num
  hδ_lt := by norm_num
  hgcut_pos := by norm_num
  hgcut_lt := by norm_num
  hα_eps := by norm_num
  h1A := by norm_num
  h1B := by norm_num
  h2A := by norm_num
  h2B := by norm_num
  h3a := by norm_num
  h3b_xs := by norm_num
  h3b_and := by norm_num
  h3b_Pm0_le := by norm_num
  h3b_Pm0 := by norm_num
  h3b_col_nonneg := by norm_num
  h3b_col := by norm_num
  h3b_y0_le := by norm_num
  h3b_y0 := by norm_num
  h3b_y1 := by norm_num
  h3b_xi_lo := by norm_num
  h3b_xi_hi := by norm_num

private def certChain3 : DynamicBootstrapCert where
  r_prev := 6013
  M := 3000
  α_prev := 458 / 1000
  α := 456 / 1000
  q₀ := 90 / 1000
  δ := 90 / 1000
  γ_cut := 71 / 100
  hr_prev := by norm_num
  hM := by norm_num
  hα_pos := by norm_num
  hα_le := by norm_num
  hαp_le := by norm_num
  hq0_pos := by norm_num
  hδ_pos := by norm_num
  hδ_lt := by norm_num
  hgcut_pos := by norm_num
  hgcut_lt := by norm_num
  hα_eps := by norm_num
  h1A := by norm_num
  h1B := by norm_num
  h2A := by norm_num
  h2B := by norm_num
  h3a := by norm_num
  h3b_xs := by norm_num
  h3b_and := by norm_num
  h3b_Pm0_le := by norm_num
  h3b_Pm0 := by norm_num
  h3b_col_nonneg := by norm_num
  h3b_col := by norm_num
  h3b_y0_le := by norm_num
  h3b_y0 := by norm_num
  h3b_y1 := by norm_num
  h3b_xi_lo := by norm_num
  h3b_xi_hi := by norm_num

private def certChain4 : DynamicBootstrapCert where
  r_prev := 15025
  M := 4000
  α_prev := 456 / 1000
  α := 91 / 200
  q₀ := 92 / 1000
  δ := 92 / 1000
  γ_cut := 71 / 100
  hr_prev := by norm_num
  hM := by norm_num
  hα_pos := by norm_num
  hα_le := by norm_num
  hαp_le := by norm_num
  hq0_pos := by norm_num
  hδ_pos := by norm_num
  hδ_lt := by norm_num
  hgcut_pos := by norm_num
  hgcut_lt := by norm_num
  hα_eps := by norm_num
  h1A := by norm_num
  h1B := by norm_num
  h2A := by norm_num
  h2B := by norm_num
  h3a := by norm_num
  h3b_xs := by norm_num
  h3b_and := by norm_num
  h3b_Pm0_le := by norm_num
  h3b_Pm0 := by norm_num
  h3b_col_nonneg := by norm_num
  h3b_col := by norm_num
  h3b_y0_le := by norm_num
  h3b_y0 := by norm_num
  h3b_y1 := by norm_num
  h3b_xi_lo := by norm_num
  h3b_xi_hi := by norm_num

/-- **Theorem B4 (Single-Stage Super-`2n` Bound — `40 * c_607(F) ≤ 19 * s(F)`):**
For EVERY arbitrary shared-variable multiplicative formula `F : SharedMultFormula K` of EVERY
finite size `s ≥ 0`:

  `40 * affDegCodim F.eval 607 ≤ 19 * F.andSize`

(strictly breaking `1/2`: `c_607(F) ≤ 0.475 * s(F)`, yielding `L^AND ≥ (40/19) n ≈ 2.1053 n`!). -/
theorem shared_formula_dynamic_resimplification_super_two_n {K : Type u}
    [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (F : SharedMultFormula K) :
    40 * affDegCodim F.eval 607 ≤ 19 * F.andSize := by
  have hbase : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U),
      (affDegCodim G.eval 4 : ℚ) ≤ (1 / 2 : ℚ) * (G.andSize : ℚ) := by
    intro U _ _ _ G
    have h2 := shared_formula_c4_half_bound G
    have h2_q : (2 : ℚ) * (affDegCodim G.eval 4 : ℚ) ≤ (G.andSize : ℚ) := by exact_mod_cast h2
    linarith
  have hq := shared_formula_dynamic_bootstrap certStage1_19_40 hbase F.andSize K F le_rfl
  change (affDegCodim F.eval 607 : ℚ) ≤ (19 / 40 : ℚ) * (F.andSize : ℚ) at hq
  have h40 : (40 : ℚ) * (affDegCodim F.eval 607 : ℚ) ≤ (19 : ℚ) * (F.andSize : ℚ) := by linarith
  exact_mod_cast h40

/-- **Theorem B4 (4-Stage Certified Bootstrap — `200 * c_34049(F) ≤ 91 * s(F)`):**
Chaining 4 certified Dynamic Re-Simplification stages (`4 → 2007 → 6013 → 15025 → 34049`) proves for
EVERY arbitrary shared-variable multiplicative formula `F : SharedMultFormula K` of EVERY finite
size `s ≥ 0`:

  `200 * affDegCodim F.eval 34049 ≤ 91 * F.andSize`

(`c_34049(F) ≤ 0.455 * s(F)`, yielding `L^AND ≥ (200/91) n ≈ 2.1978 n`!). -/
theorem shared_formula_four_stage_bootstrap_super_two_n {K : Type u}
    [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (F : SharedMultFormula K) :
    200 * affDegCodim F.eval 34049 ≤ 91 * F.andSize := by
  have h0 : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U),
      (affDegCodim G.eval 4 : ℚ) ≤ (1 / 2 : ℚ) * (G.andSize : ℚ) := by
    intro U _ _ _ G
    have h2 := shared_formula_c4_half_bound G
    have h2_q : (2 : ℚ) * (affDegCodim G.eval 4 : ℚ) ≤ (G.andSize : ℚ) := by exact_mod_cast h2
    linarith
  have h1 : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U),
      (affDegCodim G.eval 2007 : ℚ) ≤ (466 / 1000 : ℚ) * (G.andSize : ℚ) :=
    fun U _ _ _ G => shared_formula_dynamic_bootstrap certChain1 h0 G.andSize U G le_rfl
  have h2 : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U),
      (affDegCodim G.eval 6013 : ℚ) ≤ (458 / 1000 : ℚ) * (G.andSize : ℚ) :=
    fun U _ _ _ G => shared_formula_dynamic_bootstrap certChain2 h1 G.andSize U G le_rfl
  have h3 : ∀ (U : Type u) [AddCommGroup U] [Module F2 U] [FiniteDimensional F2 U]
      (G : SharedMultFormula U),
      (affDegCodim G.eval 15025 : ℚ) ≤ (456 / 1000 : ℚ) * (G.andSize : ℚ) :=
    fun U _ _ _ G => shared_formula_dynamic_bootstrap certChain3 h2 G.andSize U G le_rfl
  have h4 := shared_formula_dynamic_bootstrap certChain4 h3 F.andSize K F le_rfl
  change (affDegCodim F.eval 34049 : ℚ) ≤ (91 / 200 : ℚ) * (F.andSize : ℚ) at h4
  have h200 : (200 : ℚ) * (affDegCodim F.eval 34049 : ℚ) ≤ (91 : ℚ) * (F.andSize : ℚ) := by linarith
  exact_mod_cast h200

end PartB_Theorem4_DynamicResimplification

/-! ## Part B End-to-End Trace Monomial Lower Bounds (Prime `n` & All-`n` Constant Degree) -/

section PartB_EndToEndTraceLowerBounds

/-- **Bridge Lemma (`IsDirectionalDegResistant` → `affDegCodim` Lower Bound):**
If `f : K → F2` is `(k, D_deg)`-directional degree-resistant and `r - 1 ≤ D_deg`, then
EVERY affine subspace `a + W` on which `f` has degree `< r` must have codimension `≥ n - k`, i.e.,

  `Module.finrank F2 K ≤ affDegCodim f r + k`. -/
theorem finrank_le_affDegCodim_add_of_degResistant
    {K : Type*} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    {f : K → F2} {k D_deg r : ℕ}
    (hr : r - 1 ≤ D_deg)
    (hres : IsDirectionalDegResistant f k D_deg) :
    Module.finrank F2 K ≤ affDegCodim f r + k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, W, hdim, hdeg⟩ := affDegCodim_spec f r
  have hW_gt_k : k < Module.finrank F2 W := by omega
  have hW_pos : 0 < Module.finrank F2 W := by omega
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hW_pos
    omega
  obtain ⟨h, hhW, hh_ne⟩ := (Submodule.ne_bot_iff W).mp hW_ne_bot
  let h0 : W := ⟨h, hhW⟩
  have hshift : IsSumOfAffineProducts (r - 1) (fun w : W => f (a + w.val + h)) := by
    have hfn : (fun w : W => f (a + w.val + h)) =
        fun w : W => (fun u : W => f (a + u.val)) (h0 + (LinearMap.id : W →ₗ[F2] W) w) := funext fun w => by
      simp only [LinearMap.id_apply, Submodule.coe_add, h0]
      congr 1; abel
    rw [hfn]
    exact isSumOfAffineProducts_comp_affine hdeg h0 (LinearMap.id : W →ₗ[F2] W)
  have hderiv : IsSumOfAffineProducts D_deg (fun w : W => f (a + w.val + h) + f (a + w.val)) :=
    (hshift.add hdeg).mono hr
  exact hres a W h (by omega) hhW hh_ne hderiv

/-- **End-to-End Theorem B3 (Prime `n ≥ 1024`, Breaking `3n/2` to `2n - O(n^{3/4})`):**
For EVERY prime `n ≥ 1024`, let `r := Nat.sqrt n`, `w := 2 * r + 4`, `T := Nat.sqrt (n / w)`, and
`k_n := n / (T + 1) + T * w + r - 1 = O(n^{3/4})`. Then for the single explicit trace monomial
`f_n(x) := Tr(x^{2^(r+1) - 1})`, EVERY arbitrary shared-variable multiplicative formula
`F : SharedMultFormula (GaloisField 2 n)` computing `f_n` satisfies:

  `2 * n ≤ F.andSize + 2 * k_n`

i.e., `L^AND(f_n) ≥ 2 * n - O(n^{3/4})`! -/
theorem prime_n_shared_formula_two_n_lower_bound
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : 1024 ≤ n) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    (∀ (F : SharedMultFormula (GaloisField 2 n)),
      (∀ x, F.eval x = f_n x) →
      2 * n ≤ F.andSize + 2 * k_n) := by
  intro r w T k_n f_n
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn
  refine ⟨hk_bound, fun F hcomp => ?_⟩
  have hr_ge : 32 ≤ r := Nat.le_sqrt.mpr (by omega : 32 * 32 ≤ n)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hcod_lb : n ≤ affDegCodim f_n 4 + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := 4) (by omega) hres
    rwa [hfin] at h1
  have hcod_eq : affDegCodim F.eval 4 = affDegCodim f_n 4 := by
    rw [funext hcomp]
  have hcod_ub := shared_formula_c4_half_bound F
  rw [hcod_eq] at hcod_ub
  omega

/-- **End-to-End Theorem B4 (Prime `n ≥ 607^2 = 368449`, Breaking `2n` to `(40/19) n - O(n^{3/4}) ≈ 2.1053 n`):**
For EVERY prime `n ≥ 368449`, the single explicit trace monomial `f_n(x) := Tr(x^{2^(Nat.sqrt n + 1) - 1})`
requires EVERY arbitrary shared-variable multiplicative formula `F : SharedMultFormula (GaloisField 2 n)`
computing `f_n` to satisfy:

  `40 * n ≤ 19 * F.andSize + 40 * k_n`

with `k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n = O(n^{3/4})`! -/
theorem prime_n_shared_formula_forty_nineteenths_lower_bound
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : 368449 ≤ n) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    (∀ (F : SharedMultFormula (GaloisField 2 n)),
      (∀ x, F.eval x = f_n x) →
      40 * n ≤ 19 * F.andSize + 40 * k_n) := by
  intro r w T k_n f_n
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime (by omega)
  refine ⟨hk_bound, fun F hcomp => ?_⟩
  have hr_ge : 607 ≤ r := Nat.le_sqrt.mpr (by omega : 607 * 607 ≤ n)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hcod_lb : n ≤ affDegCodim f_n 607 + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := 607) (by omega) hres
    rwa [hfin] at h1
  have hcod_eq : affDegCodim F.eval 607 = affDegCodim f_n 607 := by
    rw [funext hcomp]
  have hcod_ub := shared_formula_dynamic_resimplification_super_two_n F
  rw [hcod_eq] at hcod_ub
  omega

/-- **End-to-End Theorem B4 4-Stage (Prime `n ≥ 34049^2 = 1159334401`, Reaching `(200/91) n - O(n^{3/4}) ≈ 2.1978 n`):**
For EVERY prime `n ≥ 1159334401`, the single explicit trace monomial
`f_n(x) := Tr(x^{2^(Nat.sqrt n + 1) - 1})` requires EVERY arbitrary shared-variable multiplicative
formula `F : SharedMultFormula (GaloisField 2 n)` computing `f_n` to satisfy:

  `200 * n ≤ 91 * F.andSize + 200 * k_n`

with `k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n = O(n^{3/4})`! -/
theorem prime_n_shared_formula_two_hundred_ninety_firsts_lower_bound
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : 1159334401 ≤ n) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    (∀ (F : SharedMultFormula (GaloisField 2 n)),
      (∀ x, F.eval x = f_n x) →
      200 * n ≤ 91 * F.andSize + 200 * k_n) := by
  intro r w T k_n f_n
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime (by omega)
  refine ⟨hk_bound, fun F hcomp => ?_⟩
  have hr_ge : 34049 ≤ r := Nat.le_sqrt.mpr (by omega : 34049 * 34049 ≤ n)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hcod_lb : n ≤ affDegCodim f_n 34049 + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := 34049) (by omega) hres
    rwa [hfin] at h1
  have hcod_eq : affDegCodim F.eval 34049 = affDegCodim f_n 34049 := by
    rw [funext hcomp]
  have hcod_ub := shared_formula_four_stage_bootstrap_super_two_n F
  rw [hcod_eq] at hcod_ub
  omega

/-- Private helper extracting the exact `IsDirectionalDegResistant` witness for the constant-degree
Theorem R3.5 family (`constDegN' M n`, `constDegR M`, `constDegD M`, `constDegB M`, `constDegP M`,
`constDegC0 M`) for EVERY `M ≥ 1` and EVERY integer `n ≥ constDegC0 M`. -/
private lemma constDeg_trace_isDirectionalDegResistant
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
      calc 5 * (n' / (T + 1))
          = (n' / (T + 1)) * 5 := by ring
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
      calc 2 * M * (n' / (T + 1))
          = (n' / (T + 1)) * (2 * M) := by ring
        _ ≤ (n' / (T + 1)) * (T + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n' := Nat.div_mul_le_self n' (T + 1)
    calc M * (k' + 1)
        ≤ M * (2 * (n' / (T + 1)) + B) := Nat.mul_le_mul_left M hk'_ub
      _ = 2 * M * (n' / (T + 1)) + M * B := by ring
      _ ≤ n' + M * B := Nat.add_le_add_right h2M_div _
  exact ⟨k' + 1, hn'_pos, hn'_le_n, hn_lt_n'P, hMk_ub, hres⟩

/-- **End-to-End Theorem B3 (ALL Integers `n ≥ C₀(2M)` at Constant Degree — `(2 - 1/M) * n - C₀`):**
For EVERY `M ≥ 1` and EVERY integer `n ≥ constDegC0 (2 * M)` (odd, even, composite, or prime!),
there exists an explicit single constant-degree trace monomial `f_n : (Fin n → F2) → F2` of
constant degree `constDegD (2 * M)` (padded on `constDegN' (2 * M) n` coordinates) such that EVERY
arbitrary shared-variable multiplicative formula `F : SharedMultFormula (Fin n → F2)` computing
`f_n` satisfies:

  `(2 * M - 1) * n ≤ M * F.andSize + M * constDegC0 (2 * M)`

i.e., `L^AND(f_n) ≥ (2 - 1 / M) * n - constDegC0 (2 * M)`! -/
theorem all_n_const_deg_shared_formula_two_n_lower_bound
    {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (hnC₀ : constDegC0 (2 * M) ≤ n) :
    ∃ (e : GaloisField 2 (constDegN' (2 * M) n) ≃ₗ[F2] (Fin (constDegN' (2 * M) n) → F2)),
      ∀ (F : SharedMultFormula (Fin n → F2)),
        (∀ x : Fin n → F2, F.eval x =
          Algebra.trace F2 (GaloisField 2 (constDegN' (2 * M) n))
            ((e.symm (fun i : Fin (constDegN' (2 * M) n) =>
              x ⟨i.val, padIdx_of_le (Nat.factorial_pos (constDegT (2 * M))) hnC₀ i⟩)) ^
              (2 ^ constDegD (2 * M) - 1))) →
        (2 * M - 1) * n ≤ M * F.andSize + M * constDegC0 (2 * M) := by
  let M' := 2 * M
  have hM' : 1 ≤ M' := by omega
  obtain ⟨k', hn'_pos, _, hn_lt_n'P, hMk_ub, hres⟩ :=
    constDeg_trace_isDirectionalDegResistant hM' n hnC₀
  let n' := constDegN' M' n
  let B' := constDegB M'
  let P' := constDegP M'
  let C₀' := constDegC0 M'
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
      F'.eval x = Algebra.trace F2 (GaloisField 2 n') (x ^ (2 ^ constDegD M' - 1)) := by
    intro x
    rw [F.restrictAffine_eval, zero_add, hcomp (ι x)]
    have hproj : (fun i : Fin n' =>
        ι x ⟨i.val, padIdx_of_le (Nat.factorial_pos (constDegT M')) hnC₀ i⟩) = e x := by
      funext i
      change (if hi : i.val < n' then e x ⟨i.val, hi⟩ else 0) = e x i
      rw [dif_pos i.isLt]
    rw [hproj, e.symm_apply_apply]
  have hr_ge4 : 4 ≤ constDegR M' := by
    have hT4 : 4 ≤ constDegT M' := by unfold constDegT; omega
    have hmul : 4 * 5 ≤ constDegT M' * (constDegT M' + 1) := Nat.mul_le_mul hT4 (by omega)
    unfold constDegR; omega
  have hfin : Module.finrank F2 (GaloisField 2 n') = n' := GaloisField.finrank 2 hn'0
  have hcod_lb : n' ≤ affDegCodim F'.eval 4 + k' := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := 4) (by omega) hres
    rw [hfin] at h1
    rwa [funext hF'_eval]
  have hcod_ub : 2 * affDegCodim F'.eval 4 ≤ F.andSize := by
    rw [← hF'_sz]; exact shared_formula_c4_half_bound F'
  have h2n' : 2 * n' ≤ F.andSize + 2 * k' := by omega
  have hmain_n' : (2 * M - 1) * n' ≤ M * F.andSize + 2 * M * B' := by
    have hM2 : 2 * M * n' ≤ M * F.andSize + M' * k' := by
      calc 2 * M * n' = M * (2 * n') := by ring
        _ ≤ M * (F.andSize + 2 * k') := Nat.mul_le_mul_left M h2n'
        _ = M * F.andSize + M' * k' := by dsimp only [M']; ring
    have hsub : (2 * M - 1) * n' + n' = 2 * M * n' := by
      zify [show 1 ≤ 2 * M by omega]; ring
    have hMk' : M' * k' ≤ n' + 2 * M * B' := hMk_ub
    linarith
  have htransfer : (2 * M - 1) * n ≤ (2 * M - 1) * n' + 2 * M * P' := by
    have h1 : (2 * M - 1) * n ≤ (2 * M - 1) * (n' + P') := Nat.mul_le_mul_left _ (by omega)
    have h2 : (2 * M - 1) * P' ≤ 2 * M * P' := Nat.mul_le_mul_right P' (Nat.sub_le _ _)
    rw [Nat.mul_add] at h1
    exact le_trans h1 (Nat.add_le_add_left h2 _)
  have hconst : 2 * M * B' + 2 * M * P' ≤ M * C₀' := by
    have hC0 : M * C₀' = 10 * (M * B') + 2 * (M * P') := by
      change M * (10 * B' + 2 * P') = _; ring
    have hL : 2 * M * B' + 2 * M * P' = 2 * (M * B') + 2 * (M * P') := by ring
    omega
  change (2 * M - 1) * n ≤ M * F.andSize + M * C₀'
  linarith

/-- **End-to-End Theorem B4 (ALL Integers `n ≥ C₀(M)` at Constant Degree — Approaching `(40/19) n` & Strictly Breaking `2n` for ALL `n`):**
For EVERY `M ≥ 12` (so constant degree `constDegD M` has `constDegR M ≥ 706 ≥ 607`; for `M ≥ 21`,
`(40 * M - 40) / (19 * M) > 2`!) and EVERY integer `n ≥ constDegC0 M`, there exists an explicit
single constant-degree trace monomial `f_n : (Fin n → F2) → F2` such that EVERY arbitrary
shared-variable multiplicative formula `F : SharedMultFormula (Fin n → F2)` computing `f_n` satisfies:

  `(40 * M - 40) * n ≤ 19 * M * F.andSize + 20 * M * constDegC0 M`

i.e., `L^AND(f_n) ≥ (40 / 19) * (1 - 1 / M) * n - (20 / 19) * constDegC0 M` — strictly breaking `2n`
for EVERY sufficiently large integer `n` (prime, composite, even, or odd!) at CONSTANT degree! -/
theorem all_n_const_deg_shared_formula_forty_nineteenths_lower_bound
    {M : ℕ} (hM : 12 ≤ M) (n : ℕ) (hnC₀ : constDegC0 M ≤ n) :
    ∃ (e : GaloisField 2 (constDegN' M n) ≃ₗ[F2] (Fin (constDegN' M n) → F2)),
      ∀ (F : SharedMultFormula (Fin n → F2)),
        (∀ x : Fin n → F2, F.eval x =
          Algebra.trace F2 (GaloisField 2 (constDegN' M n))
            ((e.symm (fun i : Fin (constDegN' M n) =>
              x ⟨i.val, padIdx_of_le (Nat.factorial_pos (constDegT M)) hnC₀ i⟩)) ^
              (2 ^ constDegD M - 1))) →
        (40 * M - 40) * n ≤ 19 * M * F.andSize + 20 * M * constDegC0 M := by
  obtain ⟨k', hn'_pos, _, hn_lt_n'P, hMk_ub, hres⟩ :=
    constDeg_trace_isDirectionalDegResistant (by omega : 1 ≤ M) n hnC₀
  let n' := constDegN' M n
  let B := constDegB M
  let P := constDegP M
  let C₀ := constDegC0 M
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
    have hproj : (fun i : Fin n' =>
        ι x ⟨i.val, padIdx_of_le (Nat.factorial_pos (constDegT M)) hnC₀ i⟩) = e x := by
      funext i
      change (if hi : i.val < n' then e x ⟨i.val, hi⟩ else 0) = e x i
      rw [dif_pos i.isLt]
    rw [hproj, e.symm_apply_apply]
  have hr_ge607 : 607 ≤ constDegR M := by
    have hT26 : 26 ≤ constDegT M := by unfold constDegT; omega
    have hmul : 26 * 27 ≤ constDegT M * (constDegT M + 1) := Nat.mul_le_mul hT26 (by omega)
    unfold constDegR; omega
  have hfin : Module.finrank F2 (GaloisField 2 n') = n' := GaloisField.finrank 2 hn'0
  have hcod_lb : n' ≤ affDegCodim F'.eval 607 + k' := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := 607) (by omega) hres
    rw [hfin] at h1
    rwa [funext hF'_eval]
  have hcod_ub : 40 * affDegCodim F'.eval 607 ≤ 19 * F.andSize := by
    rw [← hF'_sz]; exact shared_formula_dynamic_resimplification_super_two_n F'
  have h40n' : 40 * n' ≤ 19 * F.andSize + 40 * k' := by omega
  have hmain_n' : (40 * M - 40) * n' ≤ 19 * M * F.andSize + 40 * M * B := by
    have hM40 : 40 * M * n' ≤ 19 * M * F.andSize + 40 * (M * k') := by
      calc 40 * M * n' = M * (40 * n') := by ring
        _ ≤ M * (19 * F.andSize + 40 * k') := Nat.mul_le_mul_left M h40n'
        _ = 19 * M * F.andSize + 40 * (M * k') := by ring
    have hsub : (40 * M - 40) * n' + 40 * n' = 40 * M * n' := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 40 ≤ 40 * M)]
    have h40Mk : 40 * (M * k') ≤ 40 * n' + 40 * M * B := by
      calc 40 * (M * k') ≤ 40 * (n' + M * B) := Nat.mul_le_mul_left 40 hMk_ub
        _ = 40 * n' + 40 * M * B := by ring
    linarith
  have htransfer : (40 * M - 40) * n ≤ (40 * M - 40) * n' + 40 * M * P := by
    have h1 : (40 * M - 40) * n ≤ (40 * M - 40) * (n' + P) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (40 * M - 40) * P ≤ 40 * M * P := Nat.mul_le_mul_right P (Nat.sub_le _ _)
    rw [Nat.mul_add] at h1
    exact le_trans h1 (Nat.add_le_add_left h2 _)
  have hconst : 40 * M * B + 40 * M * P ≤ 20 * M * C₀ := by
    have hC0 : 20 * M * C₀ = 200 * (M * B) + 40 * (M * P) := by
      change 20 * M * (10 * B + 2 * P) = _; ring
    have hL : 40 * M * B + 40 * M * P = 40 * (M * B) + 40 * (M * P) := by ring
    omega
  change (40 * M - 40) * n ≤ 19 * M * F.andSize + 20 * M * C₀
  linarith

end PartB_EndToEndTraceLowerBounds

end SharedFormulaAndTwoCNF
