import Mathlib.Tactic
import CircuitDiffFourier.HeavyLightSqrtLogAndPfaffianSeparationBounds
import CircuitDiffFourier.FrobeniusMultiOutputAndArbitraryDepthAMGM
import CircuitDiffFourier.DecoupledIndicatorOmegaNDAGAndMod3GowersBounds

/-!
# Track 15 Module 35: `SparseDAG(1)` `Ω(n²)`, Arbitrary-Arity `|V_{≥2}| = k` `Ω(n² / (k + 1))` DAGs, `StrictSparseDAG(1, 1)` `φ ≡ 1`-Immune Dynamic Potential & AM-GM Fusion (`2.1163 n - 0.6164 r_x`, Multi-Output `3.1163 n - 0.6164 r_x`, Depth-2 `3.00 n`), and Unconditional `D_2 = 1` `73/111` Graph Cut Theorem

This module machine-verifies (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `maxHeartbeats`
overrides, 0 custom axioms, 0 compiler warnings, standard Lean axioms
`[propext, Classical.choice, Quot.sound]` only) all four Wave 19 Strike C breakthroughs:

1. **Part A — `SparseDAG(1)` Dynamic Centroid-Contraction (`Ω(n²)`) & Arbitrary-Arity `D_{≥2}(C) ≤ L` (`Ω(n² / 2^L)`):**
   - `sparseDAG1_dynamic_centroid_degCodim`: `affDegCodim C.eval (d + 2) ≤ s / (d + 1)` for every
     `SparseDAG(1)` circuit `C : AndXorCircuit K s` (arbitrary depth `D = ∞`, arbitrary fan-out
     `B = ∞`, unlimited free `Lx, Rx`, arbitrary `Op`, handling same-parent `(g_p + L)(g_p + R)`
     and all `φ ≡ 1` collapses!).
   - Concrete `Ω(n²)` lower bound on `elemSymm` via Module 32 Pfaffian, `Ω(n^{3/2})` on
     `Tr(x^{2^{√n+1}-1})` via Module 21 Ore resistance, and the arbitrary-arity `L`-layer
     `D_{≥2}(C) ≤ L` lift `affDegCodim C.eval ((2^(L+1) - 1) * (d + 1) + 1) ≤ |V_{≤1}| / (d + 1)`
     (`Ω(n² / 2^L)`).

2. **Part B (HEADLINE) — Decoupled `k = |V_{≥2}|` Arbitrary-Arity (`r = ∞`), Arbitrary-Fan-Out (`B = ∞`), Arbitrary-Depth (`D = ∞`) `Ω(n² / (k + 1))` Theorem + Hybrid `H_lin + U`:**
   - Disjoint `SparseDAG(1)` out-forest partition `F_0, F_1, ..., F_k` of `Finset.univ \ U` +
     `2`-specialization + causal Decoupled Indicator Identity `I_b = J_b` proving:
     `affDegCodim C.eval ((2 * k + 1) * (d + 1) + 1) ≤ (2 * (s - k) - |F_0|) / (d + 1) ≤ 2 * (s - k) / (d + 1)`.
   - Explicit `Ω(n² / (k + 1))` polynomial superlinear lower bound on `elemSymm` (completely
     removing Module 34's `r = O(1)` arity restriction!) and Hybrid `H_lin + U` unification.

3. **Part C — 10-Line `φ ≡ 1`-Immune Dynamic Potential for `StrictSparseDAG(1, 1)` & AM-GM Fusion:**
   - Exact integer triple potential `potential3 C = 2 * |U_{≥1}| + |U_0| + |S_act|` proving
     `affDegCodim C.eval (d + 2) ≤ potential3 C / 3 + s / (d + 1)` with all five corollaries:
     unconditional `q_1' + s_1 + |U_0| + 2 * d_deg` bonus, `d_deg`-free AM-GM Fusion
     `> 2.1163 n - 0.6164 r_x`, Multi-Output `> 3.1163 n - 0.6164 r_x`, Depth-2 exact `3.00 n`,
     and Bounded-Edge-Density `6/(2+c) n` (`StrictSparseDAG(1, 1)`) & `4/(3c) n` (general `r = ∞`).

4. **Part D — Unconditional Graph-Theoretic `D_2 = 1` `73/111` Cut Theorem & Non-Collapsing `111/73 n` Lower Bound:**
   - Pure graph-theoretic `111 * K.card ≤ 73 * s` with `D_2(G[V \ K]) ≤ 1` for EVERY max-in-degree-2
     DAG on `s` vertices (plus strict 1-parent-in-`F` `50 * K.card ≤ 33 * s` companion), connected
     directly to `affDegCodim` for cut-linearizable / non-collapsing `StrictSparseDAG(1, 1)` circuits.
-/

namespace SparseDAGAndBoundedMultiParent

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre
  SuperThreeHalvesMC CutSinkAndReadOnce SharedFormulaAndTwoCNF
  SuperlinearSharedFormulaOmegaN HeavyLightSqrtLogAndPfaffian
  FrobeniusMultiOutputAndArbDepthAMGM DecoupledIndicatorOmegaNDAG

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

universe u

/-! ============================================================================
    SHARED HELPERS: AFFINE POLYNOMIALS, SUBSPACE COMPOSITION & CIRCUIT GRAPH
    ============================================================================ -/

section SharedHelpers

lemma isSumOfAffineProducts_congr {W : Type*} [AddCommGroup W] [Module F2 W]
    {d : ℕ} {g₁ g₂ : W → F2} (h : IsSumOfAffineProducts d g₁) (heq : ∀ w, g₁ w = g₂ w) :
    IsSumOfAffineProducts d g₂ := by
  have : g₁ = g₂ := funext heq
  rwa [← this]

lemma isSumOfAffineProducts_comp_aff {V₁ V₂ : Type*}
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

lemma isSumOfAffineProducts_finset_prod {W ι : Type*}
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

/-- Algebraic identity in `F2`: `(a * u + L) * (b * u + R) = u * (a * R + b * L + a * b) + L * R`. -/
lemma f2_sparse1_gate_expand (u a b L R : F2) :
    (a * u + L) * (b * u + R) = u * (a * R + b * L + a * b) + L * R := by
  have hu2 : u * u = u := f2_mul_self u
  calc (a * u + L) * (b * u + R)
      = a * b * (u * u) + u * (a * R + b * L) + L * R := by ring
    _ = a * b * u + u * (a * R + b * L) + L * R := by rw [hu2]
    _ = u * (a * R + b * L + a * b) + L * R := by ring

/-- One `SparseDAG(1)` multiplication step on a degree-`≤ Δ` (`Δ ≥ 1`) parent adds at most `+1`
to algebraic degree (covering `(a, b) ∈ {(0,0), (1,0), (0,1), (1,1)}` uniformly!). -/
lemma isSumOfAffineProducts_sparse1_step {W : Type*} [AddCommGroup W] [Module F2 W]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {u : W → F2} (hu : IsSumOfAffineProducts Δ u)
    (a b : F2) (Lx Rx : W →ₗ[F2] F2) (Lc Rc : F2) :
    IsSumOfAffineProducts (Δ + 1)
      (fun w : W => (a * u w + (Lx w + Lc)) * (b * u w + (Rx w + Rc))) := by
  have hfun : (fun w : W => (a * u w + (Lx w + Lc)) * (b * u w + (Rx w + Rc))) =
      fun w : W => u w * ((a • Rx + b • Lx) w + (a * Rc + b * Lc + a * b)) +
        (Lx w + Lc) * (Rx w + Rc) := funext fun w => by
    rw [f2_sparse1_gate_expand]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  have h1 : IsSumOfAffineProducts (Δ + 1)
      (fun w : W => u w * ((a • Rx + b • Lx) w + (a * Rc + b * Lc + a * b))) :=
    hu.mul (IsSumOfAffineProducts.of_affine le_rfl _ _)
  have h2 : IsSumOfAffineProducts (Δ + 1) (fun w : W => (Lx w + Lc) * (Rx w + Rc)) :=
    ((IsSumOfAffineProducts.of_affine le_rfl Lx Lc).mul
      (IsSumOfAffineProducts.of_affine le_rfl Rx Rc)).mono (by omega)
  exact h1.add h2

/-- Compose two nested affine subspace restrictions `a₁ + W₁` and `a₂ + W₂` (`W₂ ≤ W₁`) into a
single affine subspace `a₃ + W₃` (`W₃ ≤ V`) with additive codimension bound and exact linear
equivalence `W₂ ≃ₗ[F2] W₃`. -/
lemma subspace_compose_aff {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {c₁ c₂ : ℕ} (a₁ : V) (W₁ : Submodule F2 V)
    (hdim₁ : Module.finrank F2 V ≤ Module.finrank F2 W₁ + c₁)
    (a₂ : W₁) (W₂ : Submodule F2 W₁)
    (hdim₂ : Module.finrank F2 W₁ ≤ Module.finrank F2 W₂ + c₂) :
    ∃ (a₃ : V) (W₃ : Submodule F2 V) (e : W₂ ≃ₗ[F2] W₃),
      Module.finrank F2 V ≤ Module.finrank F2 W₃ + (c₁ + c₂) ∧
      (∀ w : W₃, a₃ + w.val = a₁ + (a₂ + (e.symm w).val).val) := by
  let φ : W₂ →ₗ[F2] V := W₁.subtype.comp W₂.subtype
  have hinj : Function.Injective φ :=
    (Submodule.injective_subtype W₁).comp (Submodule.injective_subtype W₂)
  let W₃ : Submodule F2 V := LinearMap.range φ
  let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective φ hinj
  have hdim₃ : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.finrank_eq.symm
  refine ⟨a₁ + a₂.val, W₃, e, by omega, fun w => ?_⟩
  have hev : ((e.symm w : W₂) : W₁).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
  simp only [Submodule.coe_add, hev, add_assoc]

/-- Every nonzero linear functional `L : V →ₗ[F2] F2` and constant `c : F2` admit an affine
hyperplane `a₀ + ker L` of codimension `≤ 1` on which `L (a₀ + w) + c = 0` identically. -/
lemma exists_aff_hyperplane_vanish {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (L : V →ₗ[F2] F2) (hL : L ≠ 0) (c : F2) :
    ∃ a₀ : V,
      Module.finrank F2 V ≤ Module.finrank F2 (LinearMap.ker L) + 1 ∧
      ∀ w : LinearMap.ker L, L (a₀ + w.val) + c = 0 := by
  have hex : ∃ x : V, L x = 1 := by
    by_contra h
    push Not at h
    apply hL
    ext x
    exact (f2_eq_zero_or_one (L x)).resolve_right (h x)
  rcases hex with ⟨x₀, hx₀⟩
  refine ⟨c • x₀, AndXorCircuit.finrank_ker_add_one_ge L, fun w => ?_⟩
  rw [map_add, map_smul, hx₀, smul_eq_mul, mul_one, LinearMap.mem_ker.mp w.2, add_zero, f2_add_self]

/-- Left-wire parent gates of gate `i` in `C : AndXorCircuit K s`. -/
def leftParents {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (i : Fin s) : Finset (Fin s) :=
  Finset.univ.filter fun j => C.Lp i j ≠ 0

/-- Right-wire parent gates of gate `i` in `C : AndXorCircuit K s`. -/
def rightParents {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (i : Fin s) : Finset (Fin s) :=
  Finset.univ.filter fun j => C.Rp i j ≠ 0

/-- Combined parent gate set `supp(Lp_i) ∪ supp(Rp_i)` of gate `i` in `C : AndXorCircuit K s`. -/
def parentSet {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (i : Fin s) : Finset (Fin s) :=
  Finset.univ.filter fun j => C.Lp i j ≠ 0 ∨ C.Rp i j ≠ 0

lemma parentSet_eq_union {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (i : Fin s) :
    parentSet C i = leftParents C i ∪ rightParents C i := by
  ext j; simp [parentSet, leftParents, rightParents]

lemma mem_parentSet_lt {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) {i j : Fin s} (hj : j ∈ parentSet C i) :
    j.val < i.val := by
  rcases (Finset.mem_filter.mp hj).2 with hL | hR
  · by_contra hge; exact hL (C.hLp i j (Nat.le_of_not_lt hge))
  · by_contra hge; exact hR (C.hRp i j (Nat.le_of_not_lt hge))

/-- **`SparseDAG(1)`:** every AND gate depends on at most ONE prior AND gate across both wires
(`|supp(Lp_i) ∪ supp(Rp_i)| ≤ 1`; same-parent `(g_p + L)(g_p + R)` is allowed, arbitrary depth
`D = ∞`, arbitrary fan-out `B = ∞`, unlimited free `Lx, Rx`, arbitrary `Op`). -/
def IsSparseDAG1 {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) : Prop :=
  ∀ i : Fin s, (parentSet C i).card ≤ 1

/-- **`StrictSparseDAG(1, 1)`:** every AND gate has at most ONE prior AND gate on its left wire
and at most ONE prior AND gate on its right wire (`|supp(Lp_i)| ≤ 1 ∧ |supp(Rp_i)| ≤ 1`). -/
def IsStrictSparseDAG11 {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) : Prop :=
  ∀ i : Fin s, (leftParents C i).card ≤ 1 ∧ (rightParents C i).card ≤ 1

lemma IsStrictSparseDAG11.parentSet_card_le_two {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    {C : AndXorCircuit K s} (h : IsStrictSparseDAG11 C) (i : Fin s) :
    (parentSet C i).card ≤ 2 := by
  rw [parentSet_eq_union]
  have := Finset.card_union_le (leftParents C i) (rightParents C i)
  have hi := h i
  omega

/-- Set of multi-parent gates `V_{≥2}(C) := {i : |parentSet C i| ≥ 2}`. -/
def multiParentGates {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) : Finset (Fin s) :=
  Finset.univ.filter fun i => 2 ≤ (parentSet C i).card

/-- Set of single-or-zero-parent gates `V_{≤1}(C) := {i : |parentSet C i| ≤ 1}`. -/
def singleParentGates {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) : Finset (Fin s) :=
  Finset.univ.filter fun i => (parentSet C i).card ≤ 1

/-- Total number of directed gate-to-gate edges `|E_DAG(C)| := ∑ i, |parentSet C i|`. -/
def dagEdgeCount {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) : ℕ :=
  ∑ i : Fin s, (parentSet C i).card

/-- Restrict an `AndXorCircuit K s` to an affine subspace `a + W` (`W ≤ K`). -/
def restrictAffCircuit {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (a : K) (W : Submodule F2 K) (C : AndXorCircuit K s) : AndXorCircuit W s where
  Lx i := (C.Lx i).comp W.subtype
  Lp := C.Lp
  Lc i := C.Lx i a + C.Lc i
  Rx i := (C.Rx i).comp W.subtype
  Rp := C.Rp
  Rc i := C.Rx i a + C.Rc i
  Ox := C.Ox.comp W.subtype
  Op := C.Op
  Oc := C.Ox a + C.Oc
  hLp := C.hLp
  hRp := C.hRp

lemma restrictAffCircuit_evalGate {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (a : K) (W : Submodule F2 K) (C : AndXorCircuit K s) (w : W) (i : Fin s) :
    (restrictAffCircuit a W C).evalGate w i = C.evalGate (a + w.val) i := by
  have hnat : ∀ k : ℕ, (restrictAffCircuit a W C).evalGateNat w k = C.evalGateNat (a + w.val) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [AndXorCircuit.evalGateNat, AndXorCircuit.evalGateNat]
      by_cases hk : k < s
      · simp only [hk, ↓reduceDIte]
        have hLsum : (∑ j : Fin s, if j.val < k then (restrictAffCircuit a W C).Lp ⟨k, hk⟩ j *
              (restrictAffCircuit a W C).evalGateNat w j.val else 0) =
            ∑ j : Fin s, if j.val < k then C.Lp ⟨k, hk⟩ j * C.evalGateNat (a + w.val) j.val else 0 :=
          Finset.sum_congr rfl fun j _ => by
            split_ifs with hlt
            · rw [ih j.val hlt]; rfl
            · rfl
        have hRsum : (∑ j : Fin s, if j.val < k then (restrictAffCircuit a W C).Rp ⟨k, hk⟩ j *
              (restrictAffCircuit a W C).evalGateNat w j.val else 0) =
            ∑ j : Fin s, if j.val < k then C.Rp ⟨k, hk⟩ j * C.evalGateNat (a + w.val) j.val else 0 :=
          Finset.sum_congr rfl fun j _ => by
            split_ifs with hlt
            · rw [ih j.val hlt]; rfl
            · rfl
        rw [hLsum, hRsum]
        simp only [restrictAffCircuit, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
        ring
      · simp [hk]
  exact hnat i.val

lemma restrictAffCircuit_eval {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (a : K) (W : Submodule F2 K) (C : AndXorCircuit K s) (w : W) :
    (restrictAffCircuit a W C).eval w = C.eval (a + w.val) := by
  unfold AndXorCircuit.eval
  simp_rw [restrictAffCircuit_evalGate]
  simp only [restrictAffCircuit, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
  ring

@[simp] lemma restrictAffCircuit_parentSet {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (a : K) (W : Submodule F2 K) (C : AndXorCircuit K s) (i : Fin s) :
    parentSet (restrictAffCircuit a W C) i = parentSet C i := rfl

@[simp] lemma restrictAffCircuit_leftParents {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (a : K) (W : Submodule F2 K) (C : AndXorCircuit K s) (i : Fin s) :
    leftParents (restrictAffCircuit a W C) i = leftParents C i := rfl

@[simp] lemma restrictAffCircuit_rightParents {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (a : K) (W : Submodule F2 K) (C : AndXorCircuit K s) (i : Fin s) :
    rightParents (restrictAffCircuit a W C) i = rightParents C i := rfl

/-- Helper: `∑ i ∈ s, f i / m ≤ (∑ i ∈ s, f i) / m` for natural numbers. -/
lemma sum_div_le_div_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (m : ℕ) :
    (∑ i ∈ s, f i / m) ≤ (∑ i ∈ s, f i) / m := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self (f i) m

end SharedHelpers

/-! ============================================================================
    PART A: `SparseDAG(1)` DYNAMIC CENTROID-CONTRACTION (`Ω(n²)`) &
            ARBITRARY-ARITY `D_{≥2}(C) ≤ L` LIFT (`Ω(n² / 2^L)`)
    ============================================================================ -/

section PartA_SparseDAG1AndBoundedMultiParentDepth

/-- A generalized `SparseDAG(1)` system of `m` gates over `V` where each gate has at most one
parent: either `none` (Layer-1), `some (Sum.inl p)` (internal earlier gate `p < i`), or
`some (Sum.inr E)` (external parent function `E : V → F2` of degree `≤ Δ`).
Unifies BOTH pure `SparseDAG(1)` (`Δ = 1`) AND each `V_{≤1}` layer of the `D_{≥2}(C) ≤ L` lift! -/
structure ExtSparse1Sys (V : Type u) [AddCommGroup V] [Module F2 V] (m Δ : ℕ) where
  par : Fin m → Option (Sum (Fin m) (V → F2))
  hpar_lt : ∀ (i p : Fin m), par i = some (Sum.inl p) → p.val < i.val
  hpar_deg : ∀ (i : Fin m) (E : V → F2), par i = some (Sum.inr E) → IsSumOfAffineProducts Δ E
  a : Fin m → F2
  b : Fin m → F2
  Lx : Fin m → (V →ₗ[F2] F2)
  Lc : Fin m → F2
  Rx : Fin m → (V →ₗ[F2] F2)
  Rc : Fin m → F2

namespace ExtSparse1Sys

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-- Well-founded evaluation of gate `k : ℕ` in `ExtSparse1Sys V m Δ`. -/
def evalGateNat {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (x : V) : ℕ → F2
  | k =>
    if hk : k < m then
      let i : Fin m := ⟨k, hk⟩
      let pVal : F2 :=
        match h : S.par i with
        | none => 0
        | some (Sum.inl p) =>
            have _ : p.val < k := S.hpar_lt i p h
            S.evalGateNat x p.val
        | some (Sum.inr E) => E x
      (S.a i * pVal + (S.Lx i x + S.Lc i)) * (S.b i * pVal + (S.Rx i x + S.Rc i))
    else 0
termination_by k => k

/-- Output of gate `i : Fin m` in `ExtSparse1Sys V m Δ`. -/
def evalGate {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (x : V) (i : Fin m) : F2 :=
  S.evalGateNat x i.val

/-- Evaluate the parent slot of gate `i`. -/
def evalPar {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (x : V) :
    Option (Sum (Fin m) (V → F2)) → F2
  | none => 0
  | some (Sum.inl p) => S.evalGate x p
  | some (Sum.inr E) => E x

lemma evalGate_eq {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (x : V) (i : Fin m) :
    S.evalGate x i =
      (S.a i * S.evalPar x (S.par i) + (S.Lx i x + S.Lc i)) *
      (S.b i * S.evalPar x (S.par i) + (S.Rx i x + S.Rc i)) := by
  unfold evalGate
  conv_lhs => rw [evalGateNat]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]
  cases h : S.par i with
  | none => rfl
  | some val =>
    cases val with
    | inl p => rfl
    | inr E => rfl

/-- Ancestor chain of gate `k` inside the internal out-forest of `S`. -/
def ancestorsNat {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) : ℕ → Finset (Fin m)
  | k =>
    if hk : k < m then
      let i : Fin m := ⟨k, hk⟩
      match h : S.par i with
      | some (Sum.inl p) =>
          have _ : p.val < k := S.hpar_lt i p h
          insert i (S.ancestorsNat p.val)
      | _ => {i}
    else ∅
termination_by k => k

def ancestors {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (i : Fin m) : Finset (Fin m) :=
  S.ancestorsNat i.val

lemma ancestors_eq {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (i : Fin m) :
    S.ancestors i =
      match S.par i with
      | some (Sum.inl p) => insert i (S.ancestors p)
      | _ => {i} := by
  unfold ancestors
  conv_lhs => rw [ancestorsNat]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]
  cases h : S.par i with
  | none => rfl
  | some val =>
    cases val with
    | inl p => rfl
    | inr E => rfl

lemma self_mem_ancestors {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (i : Fin m) :
    i ∈ S.ancestors i := by
  rw [ancestors_eq]
  cases S.par i with
  | none => exact Finset.mem_singleton_self i
  | some val =>
    cases val with
    | inl p => exact Finset.mem_insert_self i _
    | inr E => exact Finset.mem_singleton_self i

lemma mem_ancestors_le {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) :
    ∀ (k : ℕ) (hk : k < m) {j : Fin m}, j ∈ S.ancestors ⟨k, hk⟩ → j.val ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk j hj
    rw [ancestors_eq] at hj
    cases hpar : S.par ⟨k, hk⟩ with
    | none =>
      rw [hpar] at hj; simp only [Finset.mem_singleton] at hj; rw [hj]
    | some val =>
      cases val with
      | inl p =>
        rw [hpar] at hj
        rcases Finset.mem_insert.mp hj with rfl | hjp
        · exact le_rfl
        · have hlt := S.hpar_lt ⟨k, hk⟩ p hpar
          exact le_of_lt (lt_of_le_of_lt (ih p.val hlt p.isLt hjp) hlt)
      | inr E =>
        rw [hpar] at hj; simp only [Finset.mem_singleton] at hj; rw [hj]

lemma ancestors_subset_of_mem {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) :
    ∀ (k : ℕ) (hk : k < m) {j : Fin m}, j ∈ S.ancestors ⟨k, hk⟩ →
      S.ancestors j ⊆ S.ancestors ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk j hj
    rw [ancestors_eq] at hj
    cases hpar : S.par ⟨k, hk⟩ with
    | none =>
      rw [hpar] at hj; simp only [Finset.mem_singleton] at hj
      subst hj; exact Finset.Subset.refl _
    | some val =>
      cases val with
      | inl p =>
        rw [hpar] at hj
        rcases Finset.mem_insert.mp hj with rfl | hjp
        · exact Finset.Subset.refl _
        · have hlt := S.hpar_lt ⟨k, hk⟩ p hpar
          have hstep : S.ancestors j ⊆ S.ancestors p := ih p.val hlt p.isLt hjp
          refine hstep.trans fun u hu => ?_
          rw [ancestors_eq, hpar]; exact Finset.mem_insert_of_mem hu
      | inr E =>
        rw [hpar] at hj; simp only [Finset.mem_singleton] at hj
        subst hj; exact Finset.Subset.refl _

/-- Subtree rooted at `v : Fin m` in the internal out-forest of `S`. -/
def subtree {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (v : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun u => v ∈ S.ancestors u

lemma self_mem_subtree {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (v : Fin m) :
    v ∈ S.subtree v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.self_mem_ancestors v⟩

lemma ancestors_card_le_max_subtree {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) {d : ℕ}
    (hsub : ∀ v : Fin m, (S.subtree v).card ≤ d) (i : Fin m) :
    (S.ancestors i).card ≤ d := by
  have hne : (S.ancestors i).Nonempty := ⟨i, S.self_mem_ancestors i⟩
  let r : Fin m := (S.ancestors i).min' hne
  have hr_mem : r ∈ S.ancestors i := Finset.min'_mem _ hne
  have hanc_sub : S.ancestors i ⊆ S.subtree r := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    have hwalk : ∀ (k : ℕ) (hk : k < m),
        r ∈ S.ancestors ⟨k, hk⟩ → u ∈ S.ancestors ⟨k, hk⟩ →
        (∀ w ∈ S.ancestors ⟨k, hk⟩, r ≤ w) →
        r ∈ S.ancestors u := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk hr_k hu_k hmin_k
        rw [ancestors_eq] at hr_k hu_k
        cases hpar : S.par ⟨k, hk⟩ with
        | none =>
          rw [hpar, Finset.mem_singleton] at hr_k hu_k
          rw [hu_k, hr_k]; exact S.self_mem_ancestors _
        | some val =>
          cases val with
          | inl p =>
            rw [hpar] at hr_k hu_k
            have hlt : p.val < k := S.hpar_lt ⟨k, hk⟩ p hpar
            rcases Finset.mem_insert.mp hu_k with rfl | hup
            · rw [ancestors_eq, hpar]; exact hr_k
            · rcases Finset.mem_insert.mp hr_k with hreq | hrp
              · have hp_mem : p ∈ S.ancestors ⟨k, hk⟩ := by
                  rw [ancestors_eq, hpar]
                  exact Finset.mem_insert_of_mem (S.self_mem_ancestors p)
                have hle : r ≤ p := hmin_k p hp_mem
                rw [hreq] at hle
                exact absurd (Fin.le_def.mp hle) (not_le.mpr hlt)
              · exact ih p.val hlt p.isLt hrp hup fun w hw =>
                  hmin_k w (by rw [ancestors_eq, hpar]; exact Finset.mem_insert_of_mem hw)
          | inr E =>
            rw [hpar, Finset.mem_singleton] at hr_k hu_k
            rw [hu_k, hr_k]; exact S.self_mem_ancestors _
    exact hwalk i.val i.isLt hr_mem hu fun w hw => Finset.min'_le _ w hw
  exact le_trans (Finset.card_le_card hanc_sub) (hsub r)

/-- Degree bound for EVERY gate in `ExtSparse1Sys V m Δ` (`Δ ≥ 1`):
`IsSumOfAffineProducts (Δ + (S.ancestors i).card) (fun x => S.evalGate x i)`. -/
lemma evalGate_deg_le_add_ancestors {m Δ : ℕ} (hΔ : 1 ≤ Δ) (S : ExtSparse1Sys V m Δ) :
    ∀ (k : ℕ) (hk : k < m),
      IsSumOfAffineProducts (Δ + (S.ancestors ⟨k, hk⟩).card)
        (fun x : V => S.evalGate x ⟨k, hk⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let i : Fin m := ⟨k, hk⟩
    have heq : (fun x : V => S.evalGate x i) =
        fun x : V =>
          (S.a i * S.evalPar x (S.par i) + (S.Lx i x + S.Lc i)) *
          (S.b i * S.evalPar x (S.par i) + (S.Rx i x + S.Rc i)) :=
      funext fun x => S.evalGate_eq x i
    rw [heq]
    cases hpar : S.par i with
    | none =>
      have hcard : (S.ancestors i).card = 1 := by rw [ancestors_eq, hpar]; simp
      rw [hcard]
      have h0 : IsSumOfAffineProducts Δ (fun _ : V => (0 : F2)) :=
        IsSumOfAffineProducts.of_const Δ 0
      simpa [evalPar] using isSumOfAffineProducts_sparse1_step hΔ h0 (S.a i) (S.b i)
        (S.Lx i) (S.Rx i) (S.Lc i) (S.Rc i)
    | some val =>
      cases val with
      | inl p =>
        have hlt : p.val < k := S.hpar_lt i p hpar
        have hi_not : i ∉ S.ancestors p := fun hm => by
          have hle := S.mem_ancestors_le p.val p.isLt hm
          have hval : i.val = k := rfl
          omega
        have hcard : (S.ancestors i).card = (S.ancestors p).card + 1 := by
          rw [ancestors_eq, hpar, Finset.card_insert_of_notMem hi_not]
        rw [hcard, ← add_assoc]
        have hp_deg := ih p.val hlt p.isLt
        simpa [evalPar] using isSumOfAffineProducts_sparse1_step (by omega) hp_deg
          (S.a i) (S.b i) (S.Lx i) (S.Rx i) (S.Lc i) (S.Rc i)
      | inr E =>
        have hcard : (S.ancestors i).card = 1 := by rw [ancestors_eq, hpar]; simp
        rw [hcard]
        have hE_deg := S.hpar_deg i E hpar
        simpa [evalPar] using isSumOfAffineProducts_sparse1_step hΔ hE_deg
          (S.a i) (S.b i) (S.Lx i) (S.Rx i) (S.Lc i) (S.Rc i)

/-- Restrict an `ExtSparse1Sys V m Δ` to an affine subspace `a₀ + W₀`. -/
def restrictAff {m Δ : ℕ} (a₀ : V) (W₀ : Submodule F2 V) (S : ExtSparse1Sys V m Δ) :
    ExtSparse1Sys W₀ m Δ where
  par i :=
    match S.par i with
    | none => none
    | some (Sum.inl p) => some (Sum.inl p)
    | some (Sum.inr E) => some (Sum.inr (fun w : W₀ => E (a₀ + w.val)))
  hpar_lt i p h := by
    cases hS : S.par i with
    | none => simp [hS] at h
    | some val =>
      cases val with
      | inl q =>
        simp only [hS, Option.some.injEq, Sum.inl.injEq] at h
        subst h; exact S.hpar_lt i q hS
      | inr E => simp [hS] at h
  hpar_deg i E h := by
    cases hS : S.par i with
    | none => simp [hS] at h
    | some val =>
      cases val with
      | inl q => simp [hS] at h
      | inr E₀ =>
        simp only [hS, Option.some.injEq, Sum.inr.injEq] at h
        subst h
        exact isSumOfAffineProducts_comp_aff (S.hpar_deg i E₀ hS) a₀ W₀.subtype
  a := S.a
  b := S.b
  Lx i := (S.Lx i).comp W₀.subtype
  Lc i := S.Lx i a₀ + S.Lc i
  Rx i := (S.Rx i).comp W₀.subtype
  Rc i := S.Rx i a₀ + S.Rc i

lemma restrictAff_evalGate {m Δ : ℕ} (a₀ : V) (W₀ : Submodule F2 V)
    (S : ExtSparse1Sys V m Δ) (w : W₀) :
    ∀ (k : ℕ) (hk : k < m),
      (S.restrictAff a₀ W₀).evalGate w ⟨k, hk⟩ = S.evalGate (a₀ + w.val) ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let i : Fin m := ⟨k, hk⟩
    rw [evalGate_eq, evalGate_eq]
    have hp : (S.restrictAff a₀ W₀).evalPar w ((S.restrictAff a₀ W₀).par i) =
        S.evalPar (a₀ + w.val) (S.par i) := by
      dsimp only [restrictAff, evalPar]
      cases hS : S.par i with
      | none => rfl
      | some val =>
        cases val with
        | inl p => exact ih p.val (S.hpar_lt i p hS) p.isLt
        | inr E => rfl
    rw [hp]
    simp only [restrictAff, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
    ring

/-- Order-preserving inverse of `i₀.succAbove` on `p ≠ i₀`. -/
noncomputable def finRemove {m : ℕ} (i₀ p : Fin (m + 1)) (hp : p ≠ i₀) : Fin m :=
  (Fin.exists_succAbove_eq hp).choose

lemma succAbove_finRemove {m : ℕ} (i₀ p : Fin (m + 1)) (hp : p ≠ i₀) :
    i₀.succAbove (finRemove i₀ p hp) = p :=
  (Fin.exists_succAbove_eq hp).choose_spec

/-- Delete a single gate `i₀ : Fin (m + 1)` that is affine (`evalGate x i₀ = A x + c`) by
substituting `A x + c` into every child of `i₀`. -/
noncomputable def deleteAff {m Δ : ℕ} (S : ExtSparse1Sys V (m + 1) Δ) (i₀ : Fin (m + 1))
    (A : V →ₗ[F2] F2) (c : F2) : ExtSparse1Sys V m Δ where
  par i :=
    match S.par (i₀.succAbove i) with
    | none => none
    | some (Sum.inr E) => some (Sum.inr E)
    | some (Sum.inl p) =>
        if hp : p = i₀ then none
        else some (Sum.inl (finRemove i₀ p hp))
  hpar_lt i q h := by
    cases hS : S.par (i₀.succAbove i) with
    | none => rw [hS] at h; cases h
    | some val =>
      cases val with
      | inr E => rw [hS] at h; cases h
      | inl p =>
        rw [hS] at h; dsimp only at h
        by_cases hp : p = i₀
        · rw [dif_pos hp] at h; cases h
        · rw [dif_neg hp] at h
          simp only [Option.some.injEq, Sum.inl.injEq] at h
          subst h
          have hlt := S.hpar_lt (i₀.succAbove i) p hS
          have hsucc : i₀.succAbove (finRemove i₀ p hp) = p := succAbove_finRemove i₀ p hp
          have : i₀.succAbove (finRemove i₀ p hp) < i₀.succAbove i := by
            rw [hsucc]; exact hlt
          exact (Fin.succAbove_lt_succAbove_iff).mp this
  hpar_deg i E h := by
    cases hS : S.par (i₀.succAbove i) with
    | none => rw [hS] at h; cases h
    | some val =>
      cases val with
      | inr E₀ =>
        rw [hS] at h; dsimp only at h
        simp only [Option.some.injEq, Sum.inr.injEq] at h
        subst h; exact S.hpar_deg (i₀.succAbove i) E₀ hS
      | inl p =>
        rw [hS] at h; dsimp only at h
        by_cases hp : p = i₀
        · rw [dif_pos hp] at h; cases h
        · rw [dif_neg hp] at h; cases h
  a i := match S.par (i₀.succAbove i) with
    | some (Sum.inl p) => if p = i₀ then 0 else S.a (i₀.succAbove i)
    | _ => S.a (i₀.succAbove i)
  b i := match S.par (i₀.succAbove i) with
    | some (Sum.inl p) => if p = i₀ then 0 else S.b (i₀.succAbove i)
    | _ => S.b (i₀.succAbove i)
  Lx i := match S.par (i₀.succAbove i) with
    | some (Sum.inl p) => if p = i₀ then S.a (i₀.succAbove i) • A + S.Lx (i₀.succAbove i) else S.Lx (i₀.succAbove i)
    | _ => S.Lx (i₀.succAbove i)
  Lc i := match S.par (i₀.succAbove i) with
    | some (Sum.inl p) => if p = i₀ then S.a (i₀.succAbove i) * c + S.Lc (i₀.succAbove i) else S.Lc (i₀.succAbove i)
    | _ => S.Lc (i₀.succAbove i)
  Rx i := match S.par (i₀.succAbove i) with
    | some (Sum.inl p) => if p = i₀ then S.b (i₀.succAbove i) • A + S.Rx (i₀.succAbove i) else S.Rx (i₀.succAbove i)
    | _ => S.Rx (i₀.succAbove i)
  Rc i := match S.par (i₀.succAbove i) with
    | some (Sum.inl p) => if p = i₀ then S.b (i₀.succAbove i) * c + S.Rc (i₀.succAbove i) else S.Rc (i₀.succAbove i)
    | _ => S.Rc (i₀.succAbove i)

lemma deleteAff_evalGate {m Δ : ℕ} (S : ExtSparse1Sys V (m + 1) Δ) (i₀ : Fin (m + 1))
    (A : V →ₗ[F2] F2) (c : F2) (haff : ∀ x : V, S.evalGate x i₀ = A x + c) (x : V) :
    ∀ (k : ℕ) (hk : k < m),
      (S.deleteAff i₀ A c).evalGate x ⟨k, hk⟩ = S.evalGate x (i₀.succAbove ⟨k, hk⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let i : Fin m := ⟨k, hk⟩
    change (S.deleteAff i₀ A c).evalGate x i = S.evalGate x (i₀.succAbove i)
    rw [evalGate_eq, evalGate_eq]
    cases hS : S.par (i₀.succAbove i) with
    | none =>
      simp only [deleteAff, evalPar, hS]
    | some val =>
      cases val with
      | inr E =>
        simp only [deleteAff, evalPar, hS]
      | inl p =>
        by_cases hp : p = i₀
        · subst hp
          simp only [deleteAff, evalPar, hS, ↓reduceDIte, ↓reduceIte, zero_mul, zero_add,
            LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, haff x]
          ring
        · have hlt_orig : p.val < (i₀.succAbove i).val := S.hpar_lt (i₀.succAbove i) p hS
          have hsucc : i₀.succAbove (finRemove i₀ p hp) = p := succAbove_finRemove i₀ p hp
          have hlt_k : (finRemove i₀ p hp).val < k := by
            have : i₀.succAbove (finRemove i₀ p hp) < i₀.succAbove i := by
              rw [hsucc]; exact hlt_orig
            exact (Fin.succAbove_lt_succAbove_iff).mp this
          have hih := ih (finRemove i₀ p hp).val hlt_k (finRemove i₀ p hp).isLt
          simp only [Fin.eta] at hih
          have hpar_eq : (S.deleteAff i₀ A c).evalPar x ((S.deleteAff i₀ A c).par i) = S.evalGate x p := by
            dsimp only [deleteAff, evalPar]
            rw [hS]; dsimp only; rw [dif_neg hp]
            change (S.deleteAff i₀ A c).evalGate x (finRemove i₀ p hp) = S.evalGate x p
            rw [hih, hsucc]
          rw [hpar_eq]
          simp only [deleteAff, evalPar, hS, if_neg hp]

/-- Delete a single gate `i₀ : Fin (m + 1)` that aliases its parent (`evalGate x i₀ = evalPar x (par i₀) + A x + c`)
by rewiring every child of `i₀` directly onto `par i₀` (preserving `ExtSparse1Sys V m Δ`!). -/
noncomputable def deleteAlias {m Δ : ℕ} (S : ExtSparse1Sys V (m + 1) Δ) (i₀ : Fin (m + 1))
    (A : V →ₗ[F2] F2) (c : F2) : ExtSparse1Sys V m Δ where
  par i :=
    match S.par (i₀.succAbove i) with
    | none => none
    | some (Sum.inr E) => some (Sum.inr E)
    | some (Sum.inl p) =>
        if hp : p = i₀ then
          match S.par i₀ with
          | none => none
          | some (Sum.inr E) => some (Sum.inr E)
          | some (Sum.inl r) =>
              if hr : r = i₀ then none else some (Sum.inl (finRemove i₀ r hr))
        else some (Sum.inl (finRemove i₀ p hp))
  hpar_lt i q h := by
    cases hS : S.par (i₀.succAbove i) with
    | none => rw [hS] at h; cases h
    | some val =>
      cases val with
      | inr E => rw [hS] at h; cases h
      | inl p =>
        rw [hS] at h; dsimp only at h
        by_cases hp : p = i₀
        · subst hp
          rw [dif_pos rfl] at h
          cases h0 : S.par p with
          | none => rw [h0] at h; cases h
          | some val0 =>
            cases val0 with
            | inr E => rw [h0] at h; cases h
            | inl r =>
              rw [h0] at h; dsimp only at h
              have hr_ne : r ≠ p := fun heq => by
                have := S.hpar_lt p r h0; rw [heq] at this; exact lt_irrefl _ this
              rw [dif_neg hr_ne] at h
              simp only [Option.some.injEq, Sum.inl.injEq] at h
              subst h
              have h1 := S.hpar_lt p r h0
              have h2 := S.hpar_lt (p.succAbove i) p hS
              have hsucc : p.succAbove (finRemove p r hr_ne) = r := succAbove_finRemove p r hr_ne
              have : p.succAbove (finRemove p r hr_ne) < p.succAbove i := by
                rw [hsucc]; exact lt_trans h1 h2
              exact (Fin.succAbove_lt_succAbove_iff).mp this
        · rw [dif_neg hp] at h
          simp only [Option.some.injEq, Sum.inl.injEq] at h
          subst h
          have hlt := S.hpar_lt (i₀.succAbove i) p hS
          have hsucc : i₀.succAbove (finRemove i₀ p hp) = p := succAbove_finRemove i₀ p hp
          have : i₀.succAbove (finRemove i₀ p hp) < i₀.succAbove i := by
            rw [hsucc]; exact hlt
          exact (Fin.succAbove_lt_succAbove_iff).mp this
  hpar_deg i E h := by
    cases hS : S.par (i₀.succAbove i) with
    | none => rw [hS] at h; cases h
    | some val =>
      cases val with
      | inr E₀ =>
        rw [hS] at h; dsimp only at h
        simp only [Option.some.injEq, Sum.inr.injEq] at h
        subst h; exact S.hpar_deg (i₀.succAbove i) E₀ hS
      | inl p =>
        rw [hS] at h; dsimp only at h
        by_cases hp : p = i₀
        · subst hp
          rw [dif_pos rfl] at h
          cases h0 : S.par p with
          | none => rw [h0] at h; cases h
          | some val0 =>
            cases val0 with
            | inl r =>
              rw [h0] at h; dsimp only at h
              by_cases hr : r = p
              · rw [dif_pos hr] at h; cases h
              · rw [dif_neg hr] at h; cases h
            | inr E₀ =>
              rw [h0] at h; dsimp only at h
              simp only [Option.some.injEq, Sum.inr.injEq] at h
              subst h; exact S.hpar_deg p E₀ h0
        · rw [dif_neg hp] at h; cases h
  a i := S.a (i₀.succAbove i)
  b i := S.b (i₀.succAbove i)
  Lx i := match S.par (i₀.succAbove i) with
    | some (Sum.inl p) => if p = i₀ then S.a (i₀.succAbove i) • A + S.Lx (i₀.succAbove i) else S.Lx (i₀.succAbove i)
    | _ => S.Lx (i₀.succAbove i)
  Lc i := match S.par (i₀.succAbove i) with
    | some (Sum.inl p) => if p = i₀ then S.a (i₀.succAbove i) * c + S.Lc (i₀.succAbove i) else S.Lc (i₀.succAbove i)
    | _ => S.Lc (i₀.succAbove i)
  Rx i := match S.par (i₀.succAbove i) with
    | some (Sum.inl p) => if p = i₀ then S.b (i₀.succAbove i) • A + S.Rx (i₀.succAbove i) else S.Rx (i₀.succAbove i)
    | _ => S.Rx (i₀.succAbove i)
  Rc i := match S.par (i₀.succAbove i) with
    | some (Sum.inl p) => if p = i₀ then S.b (i₀.succAbove i) * c + S.Rc (i₀.succAbove i) else S.Rc (i₀.succAbove i)
    | _ => S.Rc (i₀.succAbove i)

lemma deleteAlias_evalGate {m Δ : ℕ} (S : ExtSparse1Sys V (m + 1) Δ) (i₀ : Fin (m + 1))
    (A : V →ₗ[F2] F2) (c : F2)
    (halias : ∀ x : V, S.evalGate x i₀ = S.evalPar x (S.par i₀) + A x + c) (x : V) :
    ∀ (k : ℕ) (hk : k < m),
      (S.deleteAlias i₀ A c).evalGate x ⟨k, hk⟩ = S.evalGate x (i₀.succAbove ⟨k, hk⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let i : Fin m := ⟨k, hk⟩
    change (S.deleteAlias i₀ A c).evalGate x i = S.evalGate x (i₀.succAbove i)
    rw [evalGate_eq, evalGate_eq]
    cases hS : S.par (i₀.succAbove i) with
    | none =>
      simp only [deleteAlias, evalPar, hS]
    | some val =>
      cases val with
      | inr E =>
        simp only [deleteAlias, evalPar, hS]
      | inl p =>
        by_cases hp : p = i₀
        · subst hp
          have hpar_eq : (S.deleteAlias p A c).evalPar x ((S.deleteAlias p A c).par i) =
              S.evalPar x (S.par p) := by
            have hpar_def : (S.deleteAlias p A c).par i =
                match S.par p with
                | none => none
                | some (Sum.inr E) => some (Sum.inr E)
                | some (Sum.inl r) => if hr : r = p then none else some (Sum.inl (finRemove p r hr)) := by
              simp only [deleteAlias, hS, ↓reduceDIte]
            rw [hpar_def]
            cases h0 : S.par p with
            | none => rfl
            | some val0 =>
              cases val0 with
              | inr E => rfl
              | inl r =>
                dsimp only
                have h1 := S.hpar_lt p r h0
                have h2 := S.hpar_lt (p.succAbove i) p hS
                have hr_ne : r ≠ p := fun heq => by rw [heq] at h1; exact lt_irrefl _ h1
                rw [dif_neg hr_ne]
                have hsucc : p.succAbove (finRemove p r hr_ne) = r := succAbove_finRemove p r hr_ne
                have hlt_k : (finRemove p r hr_ne).val < k := by
                  have : p.succAbove (finRemove p r hr_ne) < p.succAbove i := by
                    rw [hsucc]; exact lt_trans h1 h2
                  exact (Fin.succAbove_lt_succAbove_iff).mp this
                change (S.deleteAlias p A c).evalGate x (finRemove p r hr_ne) = S.evalGate x r
                have hih := ih (finRemove p r hr_ne).val hlt_k (finRemove p r hr_ne).isLt
                simp only [Fin.eta] at hih
                rw [hih, hsucc]
          rw [hpar_eq]
          simp only [deleteAlias, evalPar, hS, ↓reduceIte, LinearMap.add_apply,
            LinearMap.smul_apply, smul_eq_mul, halias x]
          ring
        · have hlt_orig : p.val < (i₀.succAbove i).val := S.hpar_lt (i₀.succAbove i) p hS
          have hsucc : i₀.succAbove (finRemove i₀ p hp) = p := succAbove_finRemove i₀ p hp
          have hlt_k : (finRemove i₀ p hp).val < k := by
            have : i₀.succAbove (finRemove i₀ p hp) < i₀.succAbove i := by
              rw [hsucc]; exact hlt_orig
            exact (Fin.succAbove_lt_succAbove_iff).mp this
          have hih := ih (finRemove i₀ p hp).val hlt_k (finRemove i₀ p hp).isLt
          simp only [Fin.eta] at hih
          have hpar_eq : (S.deleteAlias i₀ A c).evalPar x ((S.deleteAlias i₀ A c).par i) = S.evalGate x p := by
            dsimp only [deleteAlias, evalPar]
            rw [hS]; dsimp only; rw [dif_neg hp]
            change (S.deleteAlias i₀ A c).evalGate x (finRemove i₀ p hp) = S.evalGate x p
            rw [hih, hsucc]
          rw [hpar_eq]
          simp only [deleteAlias, evalPar, hS, if_neg hp]

/-- Truncate `S : ExtSparse1Sys V m Δ` to the downward-closed complement `Finset.univ \ S.subtree v`. -/
noncomputable def truncateOutsideSubtree {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (v : Fin m) :
    ExtSparse1Sys V (Finset.univ \ S.subtree v).card Δ := by
  classical
  let rem := Finset.univ \ S.subtree v
  let e : Fin rem.card ≃o rem := rem.orderIsoOfFin rfl
  refine
    { par := fun i =>
        match S.par (e i).val with
        | none => none
        | some (Sum.inr E) => some (Sum.inr E)
        | some (Sum.inl p) =>
            if hp : p ∈ rem then some (Sum.inl (e.symm ⟨p, hp⟩)) else none
      hpar_lt := fun i q h => ?_
      hpar_deg := fun i E h => ?_
      a := fun i => S.a (e i).val
      b := fun i => S.b (e i).val
      Lx := fun i => S.Lx (e i).val
      Lc := fun i => S.Lc (e i).val
      Rx := fun i => S.Rx (e i).val
      Rc := fun i => S.Rc (e i).val }
  · cases hS : S.par (e i).val with
    | none => rw [hS] at h; cases h
    | some val =>
      cases val with
      | inr E => rw [hS] at h; cases h
      | inl p =>
        rw [hS] at h; dsimp only at h
        by_cases hp : p ∈ rem
        · rw [dif_pos hp] at h
          simp only [Option.some.injEq, Sum.inl.injEq] at h
          subst h
          have hlt := S.hpar_lt (e i).val p hS
          have hlt' : (⟨p, hp⟩ : rem) < e i := hlt
          exact Fin.lt_def.mp ((e.symm.lt_iff_lt.mpr hlt').trans_eq (e.symm_apply_apply i))
        · rw [dif_neg hp] at h; cases h
  · cases hS : S.par (e i).val with
    | none => rw [hS] at h; cases h
    | some val =>
      cases val with
      | inl p =>
        rw [hS] at h; dsimp only at h
        by_cases hp : p ∈ rem
        · rw [dif_pos hp] at h; cases h
        · rw [dif_neg hp] at h; cases h
      | inr E₀ =>
        rw [hS] at h; dsimp only at h
        simp only [Option.some.injEq, Sum.inr.injEq] at h
        subst h; exact S.hpar_deg (e i).val E₀ hS

lemma truncateOutsideSubtree_evalGate {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (v : Fin m) (x : V) :
    let rem := Finset.univ \ S.subtree v
    let e : Fin rem.card ≃o rem := rem.orderIsoOfFin rfl
    ∀ (k : ℕ) (hk : k < rem.card),
      (S.truncateOutsideSubtree v).evalGate x ⟨k, hk⟩ = S.evalGate x (e ⟨k, hk⟩).val := by
  classical
  intro rem e k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let i : Fin rem.card := ⟨k, hk⟩
    rw [evalGate_eq, evalGate_eq]
    have hpar_eq : (S.truncateOutsideSubtree v).evalPar x ((S.truncateOutsideSubtree v).par i) =
        S.evalPar x (S.par (e i).val) := by
      dsimp only [truncateOutsideSubtree]
      cases hS : S.par (e i).val with
      | none => rfl
      | some val =>
        cases val with
        | inr E => rfl
        | inl p =>
          have hp_rem : p ∈ rem := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun hp_sub => ?_⟩
            have hv_p : v ∈ S.ancestors p := (Finset.mem_filter.mp hp_sub).2
            have hv_ei : v ∈ S.ancestors (e i).val := by
              rw [ancestors_eq, hS]; exact Finset.mem_insert_of_mem hv_p
            exact (Finset.mem_sdiff.mp (e i).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ei⟩)
          dsimp only
          rw [dif_pos hp_rem]
          have hlt := S.hpar_lt (e i).val p hS
          have hlt_k : (e.symm ⟨p, hp_rem⟩).val < k := by
            have hlt' : (⟨p, hp_rem⟩ : rem) < e i := hlt
            exact Fin.lt_def.mp ((e.symm.lt_iff_lt.mpr hlt').trans_eq (e.symm_apply_apply i))
          change (S.truncateOutsideSubtree v).evalGate x (e.symm ⟨p, hp_rem⟩) = S.evalGate x p
          have hih := ih (e.symm ⟨p, hp_rem⟩).val hlt_k (e.symm ⟨p, hp_rem⟩).isLt
          simp only [Fin.eta] at hih
          rw [hih]
          simp
    rw [hpar_eq]
    rfl

/-- Every gate in an `ExtSparse1Sys` either is affine, aliases its parent, or admits a nonzero
killing linear functional `L ≠ 0` and constant `c` whose zero set forces `evalGate x i = 0`. -/
lemma gate_aff_alias_or_kill {m Δ : ℕ} (S : ExtSparse1Sys V m Δ) (i : Fin m) :
    (∃ (A : V →ₗ[F2] F2) (c : F2), ∀ x : V, S.evalGate x i = A x + c) ∨
    (∃ (A : V →ₗ[F2] F2) (c : F2), ∀ x : V, S.evalGate x i = S.evalPar x (S.par i) + A x + c) ∨
    (∃ (L : V →ₗ[F2] F2) (c : F2), L ≠ 0 ∧ ∀ x : V, L x + c = 0 → S.evalGate x i = 0) := by
  rcases f2_eq_zero_or_one (S.a i) with ha | ha <;>
    rcases f2_eq_zero_or_one (S.b i) with hb | hb
  · -- `(0, 0)`: `(Lx + Lc)(Rx + Rc)`
    by_cases hL : S.Lx i = 0
    · left
      refine ⟨S.Lc i • S.Rx i, S.Lc i * S.Rc i, fun x => ?_⟩
      rw [evalGate_eq, ha, hb, hL]; simp [mul_add]
    · right; right
      refine ⟨S.Lx i, S.Lc i, hL, fun x hx => ?_⟩
      rw [evalGate_eq, ha, hb, zero_mul, zero_add, hx, zero_mul]
  · -- `(0, 1)`: `(Lx + Lc)(P + Rx + Rc)`
    by_cases hL : S.Lx i = 0
    · rcases f2_eq_zero_or_one (S.Lc i) with hLc | hLc
      · left
        refine ⟨0, 0, fun x => ?_⟩
        rw [evalGate_eq, ha, hL, hLc]; simp
      · right; left
        refine ⟨S.Rx i, S.Rc i, fun x => ?_⟩
        rw [evalGate_eq, ha, hb, hL, hLc]; simp [add_assoc]
    · right; right
      refine ⟨S.Lx i, S.Lc i, hL, fun x hx => ?_⟩
      rw [evalGate_eq, ha, zero_mul, zero_add, hx, zero_mul]
  · -- `(1, 0)`: `(P + Lx + Lc)(Rx + Rc)`
    by_cases hR : S.Rx i = 0
    · rcases f2_eq_zero_or_one (S.Rc i) with hRc | hRc
      · left
        refine ⟨0, 0, fun x => ?_⟩
        rw [evalGate_eq, hb, hR, hRc]; simp
      · right; left
        refine ⟨S.Lx i, S.Lc i, fun x => ?_⟩
        rw [evalGate_eq, ha, hb, hR, hRc]; simp [add_assoc]
    · right; right
      refine ⟨S.Rx i, S.Rc i, hR, fun x hx => ?_⟩
      rw [evalGate_eq, hb, zero_mul, zero_add, hx, mul_zero]
  · -- `(1, 1)`: `(P + Lx + Lc)(P + Rx + Rc) = P*(Lx + Rx + Lc + Rc + 1) + (Lx + Lc)*(Rx + Rc)`
    by_cases hLR : S.Lx i + S.Rx i = 0
    · have hRx_eq : ∀ x : V, S.Rx i x = S.Lx i x := fun x => by
        have h0 : S.Lx i x + S.Rx i x = 0 := by
          have := congrArg (fun f : V →ₗ[F2] F2 => f x) hLR
          simpa using this
        calc S.Rx i x = S.Lx i x + (S.Lx i x + S.Rx i x) := by rw [← add_assoc, f2_add_self, zero_add]
          _ = S.Lx i x := by rw [h0, add_zero]
      rcases f2_eq_zero_or_one (S.Lc i + S.Rc i + 1) with h1 | h1
      · left
        refine ⟨0, 0, fun x => ?_⟩
        rw [evalGate_eq, ha, hb, one_mul, hRx_eq x]
        have hRc : S.Rc i = S.Lc i + 1 := by
          rcases f2_eq_zero_or_one (S.Lc i) with h2 | h2 <;>
            rcases f2_eq_zero_or_one (S.Rc i) with h3 | h3 <;>
            simp_all [f2_add_self]
        rw [hRc]
        set z := S.evalPar x (S.par i) + S.Lx i x + S.Lc i
        have hfac : (S.evalPar x (S.par i) + (S.Lx i x + S.Lc i)) *
            (S.evalPar x (S.par i) + (S.Lx i x + (S.Lc i + 1))) = z * (z + 1) := by
          dsimp only [z]; ring
        rw [hfac]
        rcases f2_eq_zero_or_one z with hz | hz <;> simp [hz, f2_add_self]
      · right; left
        refine ⟨S.Lx i, S.Lc i, fun x => ?_⟩
        rw [evalGate_eq, ha, hb, one_mul, hRx_eq x]
        have hRc : S.Rc i = S.Lc i := by
          rcases f2_eq_zero_or_one (S.Lc i) with h2 | h2 <;>
            rcases f2_eq_zero_or_one (S.Rc i) with h3 | h3 <;>
            simp_all [f2_add_self]
        rw [hRc, f2_mul_self]; ring
    · right; right
      refine ⟨S.Lx i + S.Rx i, S.Lc i + S.Rc i + 1, hLR, fun x hx => ?_⟩
      rw [evalGate_eq, ha, hb, one_mul]
      have hRx_eq : S.Rx i x + S.Rc i = S.Lx i x + S.Lc i + 1 := by
        simp only [LinearMap.add_apply] at hx
        have hx' : (S.Lx i x + S.Lc i) + (S.Rx i x + S.Rc i) + 1 = 0 := by linear_combination hx
        rcases f2_eq_zero_or_one (S.Lx i x + S.Lc i) with h1 | h1 <;>
          rcases f2_eq_zero_or_one (S.Rx i x + S.Rc i) with h2 | h2 <;>
          simp_all [f2_add_self]
      rw [hRx_eq]
      set z := S.evalPar x (S.par i) + (S.Lx i x + S.Lc i)
      have hfac : (S.evalPar x (S.par i) + (S.Lx i x + S.Lc i)) *
          (S.evalPar x (S.par i) + (S.Lx i x + S.Lc i + 1)) = z * (z + 1) := by
        dsimp only [z]; ring
      rw [hfac]
      rcases f2_eq_zero_or_one z with hz | hz <;> simp [hz, f2_add_self]

/-- **CORE ENGINE — Generalized Dynamic Centroid-Contraction for `ExtSparse1Sys V m Δ` (`Δ ≥ 1, d ≥ 1`):**
Produces an affine subspace `a + W` of codimension `c ≤ m / (d + 1)` on which EVERY gate
`i : Fin m` has `IsSumOfAffineProducts (Δ + d)`. Handles same-parent `(g_p + L)(g_p + R)`,
external degree-`≤ Δ` parents, and ALL `φ ≡ 0` / `φ ≡ 1` collapses with zero gaps! -/
theorem extSparse1Sys_dynamic_centroid {d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) :
    ∀ (m : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (S : ExtSparse1Sys V m Δ),
      ∃ (a : V) (W : Submodule F2 V) (c : ℕ),
        Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
        c ≤ m / (d + 1) ∧
        ∀ i : Fin m, IsSumOfAffineProducts (Δ + d) (fun w : W => S.evalGate (a + w.val) i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ _ S
    classical
    -- Case 1a: Some gate `i₀` is already affine!
    by_cases hAff : ∃ (i₀ : Fin m) (A : V →ₗ[F2] F2) (c : F2), ∀ x : V, S.evalGate x i₀ = A x + c
    · rcases hAff with ⟨i₀, A, cA, haff⟩
      cases m with
      | zero => exact i₀.elim0
      | succ m' =>
        let S' := S.deleteAff i₀ A cA
        obtain ⟨a, W, c, hdim, hc, hdeg⟩ := ih m' (Nat.lt_succ_self m') V S'
        refine ⟨a, W, c, hdim, le_trans hc (Nat.div_le_div_right (Nat.le_succ m')), fun i => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          have hfn : (fun w : W => S.evalGate (a + w.val) i) =
              fun w : W => (A.comp W.subtype) w + (A a + cA) := funext fun w => by
            rw [haff (a + w.val)]; simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
          rw [hfn]
          exact IsSumOfAffineProducts.of_affine (by omega) _ _
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have hfn : (fun w : W => S.evalGate (a + w.val) (i₀.succAbove j)) =
              fun w : W => S'.evalGate (a + w.val) j :=
            funext fun w => (S.deleteAff_evalGate i₀ A cA haff (a + w.val) j.val j.isLt).symm
          rw [hfn]; exact hdeg j
    -- Case 1b: Some gate `i₀` aliases its parent (`g_{i₀} = evalPar (par i₀) + A x + c`)!
    by_cases hAlias : ∃ (i₀ : Fin m) (A : V →ₗ[F2] F2) (c : F2),
        ∀ x : V, S.evalGate x i₀ = S.evalPar x (S.par i₀) + A x + c
    · rcases hAlias with ⟨i₀, A, cA, halias⟩
      cases m with
      | zero => exact i₀.elim0
      | succ m' =>
        let S' := S.deleteAlias i₀ A cA
        obtain ⟨a, W, c, hdim, hc, hdeg⟩ := ih m' (Nat.lt_succ_self m') V S'
        refine ⟨a, W, c, hdim, le_trans hc (Nat.div_le_div_right (Nat.le_succ m')), fun i => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          have hpar_deg : IsSumOfAffineProducts (Δ + d)
              (fun w : W => S.evalPar (a + w.val) (S.par i)) := by
            cases hS : S.par i with
            | none => exact IsSumOfAffineProducts.of_const _ 0
            | some val =>
              cases val with
              | inr E =>
                exact (isSumOfAffineProducts_comp_aff (S.hpar_deg i E hS) a W.subtype).mono (by omega)
              | inl p =>
                have hp_ne : p ≠ i := fun h => by
                  have := S.hpar_lt i p hS; rw [h] at this; exact lt_irrefl _ this
                obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hp_ne
                have hfn : (fun w : W => S.evalGate (a + w.val) (i.succAbove j)) =
                    fun w : W => S'.evalGate (a + w.val) j :=
                  funext fun w => (S.deleteAlias_evalGate i A cA halias (a + w.val) j.val j.isLt).symm
                simpa [evalPar, hfn] using hdeg j
          have haff_deg : IsSumOfAffineProducts (Δ + d) (fun w : W => (A.comp W.subtype) w + (A a + cA)) :=
            IsSumOfAffineProducts.of_affine (by omega) _ _
          refine isSumOfAffineProducts_congr (hpar_deg.add haff_deg) fun w => ?_
          rw [halias (a + w.val)]
          simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have hfn : (fun w : W => S.evalGate (a + w.val) (i₀.succAbove j)) =
              fun w : W => S'.evalGate (a + w.val) j :=
            funext fun w => (S.deleteAlias_evalGate i₀ A cA halias (a + w.val) j.val j.isLt).symm
          rw [hfn]; exact hdeg j
    -- Case 2: Every subtree has size ≤ d (`c = 0`)!
    by_cases hSmall : ∀ v : Fin m, (S.subtree v).card ≤ d
    · refine ⟨0, ⊤, 0, by simp, Nat.zero_le _, fun i => ?_⟩
      have hanc := S.ancestors_card_le_max_subtree hSmall i
      have hdeg_i := (S.evalGate_deg_le_add_ancestors hΔ i.val i.isLt).mono (by omega : Δ + (S.ancestors i).card ≤ Δ + d)
      exact isSumOfAffineProducts_congr
        (isSumOfAffineProducts_comp_aff hdeg_i 0 (⊤ : Submodule F2 V).subtype)
        fun w => by simp
    -- Case 3: Pick largest index `v` with `|(S.subtree v)| ≥ d + 1`, kill `v` (codim +1), detach `T_v`!
    · push Not at hSmall
      let bigSet : Finset (Fin m) := Finset.univ.filter fun u => d + 1 ≤ (S.subtree u).card
      have hbig_ne : bigSet.Nonempty := by
        rcases hSmall with ⟨u, hu⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
      let v : Fin m := bigSet.max' hbig_ne
      have hv_big : d + 1 ≤ (S.subtree v).card := (Finset.mem_filter.mp (Finset.max'_mem bigSet hbig_ne)).2
      have hv_max : ∀ u : Fin m, v < u → (S.subtree u).card ≤ d := by
        intro u hu
        by_contra hgt
        have hu_mem : u ∈ bigSet := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩
        exact absurd (Finset.le_max' bigSet u hu_mem) (not_le.mpr hu)
      -- Obtain nonzero killing form `(Lk, ck)` for `v`!
      have hkill : ∃ (Lk : V →ₗ[F2] F2) (ck : F2), Lk ≠ 0 ∧ ∀ x : V, Lk x + ck = 0 → S.evalGate x v = 0 := by
        rcases S.gate_aff_alias_or_kill v with ⟨A, cA, h⟩ | ⟨A, cA, h⟩ | h
        · exact absurd ⟨v, A, cA, h⟩ hAff
        · exact absurd ⟨v, A, cA, h⟩ hAlias
        · exact h
      rcases hkill with ⟨Lk, ck, hLk_ne, hLk_kill⟩
      obtain ⟨a₀, hdim₀, hvan₀⟩ := exists_aff_hyperplane_vanish Lk hLk_ne ck
      let W₀ : Submodule F2 V := LinearMap.ker Lk
      have hv_zero : ∀ w : W₀, S.evalGate (a₀ + w.val) v = 0 := fun w => hLk_kill _ (hvan₀ w)
      -- First prove EVERY gate `u ∈ S.subtree v` ALREADY has degree `≤ Δ + d` on `a₀ + W₀`!
      have hTv_deg : ∀ u ∈ S.subtree v,
          IsSumOfAffineProducts (Δ + d) (fun w : W₀ => S.evalGate (a₀ + w.val) u) := by
        -- Prove by strong induction on `k := u.val`: for `u ∈ subtree v \ {v}`,
        -- `deg(g_u|_{a₀ + W₀}) ≤ Δ + |(ancestors u).filter (v.val < ·.val)| ≤ Δ + d`!
        let strictAnc : Fin m → Finset (Fin m) := fun u =>
          (S.ancestors u).filter fun z => v.val < z.val
        have hstrict_deg : ∀ (k : ℕ) (hk : k < m),
            (⟨k, hk⟩ : Fin m) ∈ S.subtree v →
            IsSumOfAffineProducts (Δ + (strictAnc ⟨k, hk⟩).card)
              (fun w : W₀ => S.evalGate (a₀ + w.val) ⟨k, hk⟩) := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
            intro hk hu_sub
            let u : Fin m := ⟨k, hk⟩
            by_cases huv : u = v
            · exact isSumOfAffineProducts_congr (IsSumOfAffineProducts.of_const _ 0)
                fun w => by change 0 = S.evalGate (a₀ + w.val) u; rw [huv, hv_zero w]
            · have hv_anc : v ∈ S.ancestors u := (Finset.mem_filter.mp hu_sub).2
              have hv_lt_u : v.val < u.val := by
                have hle := S.mem_ancestors_le u.val u.isLt hv_anc
                have hne : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
                omega
              -- Since `v ∈ ancestors u` and `u ≠ v`, `S.par u` MUST be `some (Sum.inl p)` with `v ∈ ancestors p`!
              cases hpar : S.par u with
              | none =>
                rw [ancestors_eq, hpar, Finset.mem_singleton] at hv_anc
                exact absurd hv_anc.symm huv
              | some val =>
                cases val with
                | inr E =>
                  rw [ancestors_eq, hpar, Finset.mem_singleton] at hv_anc
                  exact absurd hv_anc.symm huv
                | inl p =>
                  have hv_p : v ∈ S.ancestors p := by
                    rw [ancestors_eq, hpar] at hv_anc
                    exact (Finset.mem_insert.mp hv_anc).resolve_left (Ne.symm huv)
                  have hlt_p : p.val < k := S.hpar_lt u p hpar
                  have hu_not_p : u ∉ strictAnc p := fun hm => by
                    have hle := S.mem_ancestors_le p.val p.isLt (Finset.mem_filter.mp hm).1
                    have hval : u.val = k := rfl
                    omega
                  have hcard_eq : (strictAnc u).card = (strictAnc p).card + 1 := by
                    have hset : strictAnc u = insert u (strictAnc p) := by
                      ext z
                      simp only [strictAnc, Finset.mem_filter, Finset.mem_insert]
                      rw [ancestors_eq, hpar, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hz, hlt⟩
                        · exact Or.inl rfl
                        · exact Or.inr ⟨hz, hlt⟩
                      · rintro (rfl | ⟨hz, hlt⟩)
                        · exact ⟨Or.inl rfl, hv_lt_u⟩
                        · exact ⟨Or.inr hz, hlt⟩
                    rw [hset, Finset.card_insert_of_notMem hu_not_p]
                  have hp_deg := ih p.val hlt_p p.isLt (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hv_p⟩)
                  rw [hcard_eq, ← add_assoc]
                  have hstep := isSumOfAffineProducts_sparse1_step (by omega) hp_deg
                    (S.a u) (S.b u) ((S.Lx u).comp W₀.subtype) ((S.Rx u).comp W₀.subtype)
                    (S.Lx u a₀ + S.Lc u) (S.Rx u a₀ + S.Rc u)
                  refine isSumOfAffineProducts_congr hstep fun w => ?_
                  rw [S.evalGate_eq (a₀ + w.val) u, hpar]
                  simp only [evalPar, LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
        intro u hu_sub
        refine (hstrict_deg u.val u.isLt hu_sub).mono (Nat.add_le_add_left ?_ Δ)
        by_cases hne : (strictAnc u).Nonempty
        · let c₀ : Fin m := (strictAnc u).min' hne
          have hc₀_mem : c₀ ∈ strictAnc u := Finset.min'_mem _ hne
          have hc₀_gt : v < c₀ := (Finset.mem_filter.mp hc₀_mem).2
          -- Every `z ∈ strictAnc u` satisfies `c₀ ∈ ancestors z`!
          have hsub_c0 : strictAnc u ⊆ S.subtree c₀ := by
            intro z hz
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
            have hc₀_anc : c₀ ∈ S.ancestors u := (Finset.mem_filter.mp hc₀_mem).1
            have hz_anc : z ∈ S.ancestors u := (Finset.mem_filter.mp hz).1
            have hz_gt : v.val < z.val := (Finset.mem_filter.mp hz).2
            -- Strong induction on `u`:
            have hwalk : ∀ (k : ℕ) (hk : k < m),
                c₀ ∈ S.ancestors ⟨k, hk⟩ → z ∈ S.ancestors ⟨k, hk⟩ →
                (∀ w ∈ S.ancestors ⟨k, hk⟩, v.val < w.val → c₀ ≤ w) →
                c₀ ∈ S.ancestors z := by
              intro k
              induction k using Nat.strong_induction_on with
              | h k ihk =>
                intro hk hc_k hz_k hmin_k
                rw [ancestors_eq] at hc_k hz_k
                cases hpar : S.par ⟨k, hk⟩ with
                | none =>
                  rw [hpar, Finset.mem_singleton] at hc_k hz_k
                  rw [hz_k, hc_k]; exact S.self_mem_ancestors _
                | some val =>
                  cases val with
                  | inr E =>
                    rw [hpar, Finset.mem_singleton] at hc_k hz_k
                    rw [hz_k, hc_k]; exact S.self_mem_ancestors _
                  | inl p =>
                    rw [hpar] at hc_k hz_k
                    rcases Finset.mem_insert.mp hz_k with rfl | hzp
                    · rw [ancestors_eq, hpar]; exact hc_k
                    · rcases Finset.mem_insert.mp hc_k with hceq | hcp
                      · -- `c₀ = ⟨k, hk⟩`, contradicting `z ∈ ancestors p` (so `z ≤ p < c₀`) and `c₀ ≤ z`!
                        have hle_z : c₀ ≤ z := hmin_k z (by rw [ancestors_eq, hpar]; exact Finset.mem_insert_of_mem hzp) hz_gt
                        have hzp_le := S.mem_ancestors_le p.val p.isLt hzp
                        have hlt_pk := S.hpar_lt ⟨k, hk⟩ p hpar
                        rw [hceq] at hle_z
                        exact absurd hle_z (not_le.mpr (lt_of_le_of_lt hzp_le hlt_pk))
                      · exact ihk p.val (S.hpar_lt ⟨k, hk⟩ p hpar) p.isLt hcp hzp fun w hw hvw =>
                          hmin_k w (by rw [ancestors_eq, hpar]; exact Finset.mem_insert_of_mem hw) hvw
            exact hwalk u.val u.isLt hc₀_anc hz_anc fun w hw hvw =>
              Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hw, hvw⟩)
          exact le_trans (Finset.card_le_card hsub_c0) (hv_max c₀ hc₀_gt)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
      -- Now truncate `S.restrictAff a₀ W₀` to `univ \ (S.restrictAff a₀ W₀).subtree v`!
      have hsub_eq : (S.restrictAff a₀ W₀).subtree v = S.subtree v := by
        have hanc_eq : ∀ (k : ℕ) (hk : k < m), (S.restrictAff a₀ W₀).ancestors ⟨k, hk⟩ = S.ancestors ⟨k, hk⟩ := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ihk =>
            intro hk
            rw [ancestors_eq, ancestors_eq]
            cases hS : S.par ⟨k, hk⟩ with
            | none =>
              have hR : (S.restrictAff a₀ W₀).par ⟨k, hk⟩ = none := by simp only [restrictAff, hS]
              rw [hR]
            | some val =>
              cases val with
              | inr E =>
                have hR : (S.restrictAff a₀ W₀).par ⟨k, hk⟩ = some (Sum.inr (fun w : W₀ => E (a₀ + w.val))) := by
                  simp only [restrictAff, hS]
                rw [hR]
              | inl p =>
                have hR : (S.restrictAff a₀ W₀).par ⟨k, hk⟩ = some (Sum.inl p) := by
                  simp only [restrictAff, hS]
                rw [hR]
                dsimp only
                have hih := ihk p.val (S.hpar_lt ⟨k, hk⟩ p hS) p.isLt
                simp only [Fin.eta] at hih
                rw [hih]
        ext u; simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and, hanc_eq u.val u.isLt]
      let rem := Finset.univ \ S.subtree v
      have hrem_card : rem.card = m - (S.subtree v).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
      have hsub_le_m : (S.subtree v).card ≤ m := le_trans (Finset.card_le_univ _) (by simp)
      have hrem_lt : rem.card < m := by omega
      let S_rem := (S.restrictAff a₀ W₀).truncateOutsideSubtree v
      have hrem_card' : (Finset.univ \ (S.restrictAff a₀ W₀).subtree v).card = rem.card := by
        rw [hsub_eq]
      obtain ⟨a₁, W₁, c₁, hdim₁, hc₁, hdeg₁⟩ :=
        ih (Finset.univ \ (S.restrictAff a₀ W₀).subtree v).card (by rw [hrem_card']; exact hrem_lt) W₀ S_rem
      obtain ⟨a₃, W₃, eqW, hdim₃, ha₃⟩ := subspace_compose_aff a₀ W₀ hdim₀ a₁ W₁ hdim₁
      refine ⟨a₃, W₃, 1 + c₁, hdim₃, ?_, fun i => ?_⟩
      · have hdiv_step : 1 + (m - (S.subtree v).card) / (d + 1) ≤ m / (d + 1) := by
          have h1 : (m - (S.subtree v).card) / (d + 1) ≤ (m - (d + 1)) / (d + 1) :=
            Nat.div_le_div_right (by omega)
          have h2 : 1 + (m - (d + 1)) / (d + 1) = m / (d + 1) := by
            have hle : d + 1 ≤ m := le_trans hv_big hsub_le_m
            conv_rhs => rw [show m = (m - (d + 1)) + (d + 1) by omega]
            rw [Nat.add_div_right _ (by omega : 0 < d + 1), add_comm]
          omega
        rw [hrem_card', hrem_card] at hc₁
        omega
      · by_cases hi : i ∈ S.subtree v
        · have hcomp := isSumOfAffineProducts_comp_aff (hTv_deg i hi) a₁ (W₁.subtype.comp eqW.symm.toLinearMap)
          refine isSumOfAffineProducts_congr hcomp fun w => ?_
          rw [ha₃ w]; rfl
        · have hi_rem : i ∈ Finset.univ \ (S.restrictAff a₀ W₀).subtree v := by
            rw [hsub_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          let e' := (Finset.univ \ (S.restrictAff a₀ W₀).subtree v).orderIsoOfFin rfl
          let j := e'.symm ⟨i, hi_rem⟩
          have hdeg_j := hdeg₁ j
          have hcomp := isSumOfAffineProducts_comp_aff hdeg_j 0 eqW.symm.toLinearMap
          refine isSumOfAffineProducts_congr hcomp fun w => ?_
          rw [zero_add, LinearEquiv.coe_toLinearMap]
          have h1 := (S.restrictAff a₀ W₀).truncateOutsideSubtree_evalGate v (a₁ + (eqW.symm w).val) j.val j.isLt
          simp only [Fin.eta] at h1
          have h2 : (e' j).val = i := by simp [j]
          change S_rem.evalGate (a₁ + (eqW.symm w).val) j = S.evalGate (a₃ + w.val) i
          rw [h1, h2, S.restrictAff_evalGate a₀ W₀ (a₁ + (eqW.symm w).val) i.val i.isLt, ha₃ w]

end ExtSparse1Sys

/-- Convert any `SparseDAG(1)` circuit `C : AndXorCircuit V s` into `ExtSparse1Sys V s 1`
(preserving every gate output `evalGate` identically!). -/
noncomputable def toExtSparse1Sys {V : Type u} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (_hsp : IsSparseDAG1 C) : ExtSparse1Sys V s 1 where
  par i :=
    if h : (parentSet C i).Nonempty then some (Sum.inl ((parentSet C i).min' h)) else none
  hpar_lt i p hp := by
    by_cases h : (parentSet C i).Nonempty
    · rw [dif_pos h] at hp
      simp only [Option.some.injEq, Sum.inl.injEq] at hp
      subst hp
      exact mem_parentSet_lt C (Finset.min'_mem _ h)
    · rw [dif_neg h] at hp; cases hp
  hpar_deg i E h := by
    by_cases hne : (parentSet C i).Nonempty
    · rw [dif_pos hne] at h; cases h
    · rw [dif_neg hne] at h; cases h
  a i := if h : (parentSet C i).Nonempty then C.Lp i ((parentSet C i).min' h) else 0
  b i := if h : (parentSet C i).Nonempty then C.Rp i ((parentSet C i).min' h) else 0
  Lx := C.Lx
  Lc := C.Lc
  Rx := C.Rx
  Rc := C.Rc

lemma toExtSparse1Sys_evalGate {V : Type u} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (hsp : IsSparseDAG1 C) (x : V) :
    ∀ (k : ℕ) (hk : k < s),
      (toExtSparse1Sys C hsp).evalGate x ⟨k, hk⟩ = C.evalGate x ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let i : Fin s := ⟨k, hk⟩
    rw [ExtSparse1Sys.evalGate_eq, AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
    by_cases hne : (parentSet C i).Nonempty
    · let p := (parentSet C i).min' hne
      have hp_mem : p ∈ parentSet C i := Finset.min'_mem _ hne
      have hsing : parentSet C i = {p} := by
        have hcard1 : (parentSet C i).card = 1 := le_antisymm (hsp i) (Finset.card_pos.mpr hne)
        rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq⟩
        rw [hq] at hp_mem ⊢
        rw [Finset.mem_singleton.mp hp_mem]
      have hLsum : (∑ j : Fin s, C.Lp i j * C.evalGate x j) = C.Lp i p * C.evalGate x p := by
        rw [Finset.sum_eq_single p]
        · intro j _ hjp
          have hj_not : j ∉ parentSet C i := by rw [hsing, Finset.mem_singleton]; exact hjp
          have h0 : C.Lp i j = 0 := by
            by_contra hneL
            exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hneL⟩)
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ p) h
      have hRsum : (∑ j : Fin s, C.Rp i j * C.evalGate x j) = C.Rp i p * C.evalGate x p := by
        rw [Finset.sum_eq_single p]
        · intro j _ hjp
          have hj_not : j ∉ parentSet C i := by rw [hsing, Finset.mem_singleton]; exact hjp
          have h0 : C.Rp i j = 0 := by
            by_contra hneR
            exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hneR⟩)
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ p) h
      have hih := ih p.val (mem_parentSet_lt C hp_mem) p.isLt
      simp only [Fin.eta] at hih
      have hpar_eq : (toExtSparse1Sys C hsp).evalPar x ((toExtSparse1Sys C hsp).par i) = C.evalGate x p := by
        dsimp only [toExtSparse1Sys, ExtSparse1Sys.evalPar]
        rw [dif_pos hne]
        exact hih
      have ha_eq : (toExtSparse1Sys C hsp).a i = C.Lp i p := by dsimp only [toExtSparse1Sys]; rw [dif_pos hne]
      have hb_eq : (toExtSparse1Sys C hsp).b i = C.Rp i p := by dsimp only [toExtSparse1Sys]; rw [dif_pos hne]
      rw [hLsum, hRsum]
      change ((toExtSparse1Sys C hsp).a i * (toExtSparse1Sys C hsp).evalPar x ((toExtSparse1Sys C hsp).par i) +
          (C.Lx i x + C.Lc i)) *
        ((toExtSparse1Sys C hsp).b i * (toExtSparse1Sys C hsp).evalPar x ((toExtSparse1Sys C hsp).par i) +
          (C.Rx i x + C.Rc i)) = _
      rw [hpar_eq, ha_eq, hb_eq]; ring
    · have hemp : parentSet C i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hL0 : (∑ j : Fin s, C.Lp i j * C.evalGate x j) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have h0 : C.Lp i j = 0 := by
            by_contra hneL
            have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hneL⟩
            rw [hemp] at this; exact Finset.notMem_empty j this
          rw [h0, zero_mul]
      have hR0 : (∑ j : Fin s, C.Rp i j * C.evalGate x j) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have h0 : C.Rp i j = 0 := by
            by_contra hneR
            have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hneR⟩
            rw [hemp] at this; exact Finset.notMem_empty j this
          rw [h0, zero_mul]
      have ha0 : (toExtSparse1Sys C hsp).a i = 0 := by dsimp only [toExtSparse1Sys]; rw [dif_neg hne]
      have hb0 : (toExtSparse1Sys C hsp).b i = 0 := by dsimp only [toExtSparse1Sys]; rw [dif_neg hne]
      rw [hL0, hR0]
      change ((toExtSparse1Sys C hsp).a i * _ + (C.Lx i x + C.Lc i)) *
        ((toExtSparse1Sys C hsp).b i * _ + (C.Rx i x + C.Rc i)) = _
      rw [ha0, hb0]; simp [i]

/-- **THEOREM 1A (`sparseDAG1_dynamic_centroid_gates`):**
For EVERY `SparseDAG(1)` circuit `C : AndXorCircuit V s` and EVERY `d ≥ 1`, there exists an
affine subspace `a + W` of codimension `c ≤ s / (d + 1)` on which EVERY gate `g_i` has degree
`≤ d + 1` (`IsSumOfAffineProducts (d + 1)`). -/
theorem sparseDAG1_dynamic_centroid_gates {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s d : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (hsp : IsSparseDAG1 C) :
    ∃ (a : V) (W : Submodule F2 V) (c : ℕ),
      Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
      c ≤ s / (d + 1) ∧
      ∀ i : Fin s, IsSumOfAffineProducts (d + 1) (fun w : W => C.evalGate (a + w.val) i) := by
  obtain ⟨a, W, c, hdim, hc, hdeg⟩ :=
    ExtSparse1Sys.extSparse1Sys_dynamic_centroid hd le_rfl s V (toExtSparse1Sys C hsp)
  refine ⟨a, W, c, hdim, hc, fun i => ?_⟩
  have h1 := (hdeg i).mono (by omega : 1 + d ≤ d + 1)
  exact isSumOfAffineProducts_congr h1 fun w => toExtSparse1Sys_evalGate C hsp (a + w.val) i.val i.isLt

/-- **THEOREM 1 (`sparseDAG1_dynamic_centroid_degCodim`):**
For EVERY `SparseDAG(1)` circuit `C : AndXorCircuit V s` (arbitrary depth `D = ∞`, arbitrary
fan-out `B = ∞`, unlimited free `Lx, Rx`, arbitrary `Op`) and EVERY `d ≥ 1`:
  **`affDegCodim C.eval (d + 2) ≤ s / (d + 1)`**. -/
theorem sparseDAG1_dynamic_centroid_degCodim {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s d : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (hsp : IsSparseDAG1 C) :
    affDegCodim C.eval (d + 2) ≤ s / (d + 1) := by
  obtain ⟨a, W, c, hdim, hc, hdeg⟩ := sparseDAG1_dynamic_centroid_gates hd C hsp
  have hout : IsSumOfAffineProducts (d + 1) (fun w : W => C.eval (a + w.val)) := by
    have hfun : (fun w : W => C.eval (a + w.val)) =
        fun w : W => ((C.Ox.comp W.subtype) w + (C.Ox a + C.Oc)) +
          ∑ i : Fin s, C.Op i * C.evalGate (a + w.val) i := funext fun w => by
      unfold AndXorCircuit.eval
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
    rw [hfun]
    exact (IsSumOfAffineProducts.of_affine (by omega) _ _).add
      (IsSumOfAffineProducts.finset_sum Finset.univ _ fun i _ => (hdeg i).smul_const (C.Op i))
  exact le_trans (affDegCodim_le_of_has ⟨a, W, hdim, by simpa using hout⟩) hc

/-- **COROLLARY 1A (`sparseDAG1_elemSymm_omega_n2_lower_bound`):**
Unconditional **`Ω(n²)`** lower bound for `SparseDAG(1)` circuits (`D = ∞, B = ∞`) computing
`elemSymm n (2 * m)` via Module 32's Pfaffian theorem:
1. Exact general bound for ALL `2 ≤ m, 2 * m ≤ n`: **`(n - 2 * m) * (2 * m - 1) ≤ 2 * s`**.
2. Concrete `2^k ∈ (n / 8, n / 4]` (`m = 2 ^ (k - 1)`): **`3 * n ^ 2 ≤ 64 * s + 24 * n`**. -/
theorem sparseDAG1_elemSymm_omega_n2_lower_bound {n m s : ℕ}
    (hm : 2 ≤ m) (hle : 2 * m ≤ n)
    (C : AndXorCircuit (Fin n → F2) s) (hsp : IsSparseDAG1 C)
    (hcomp : ∀ x : Fin n → F2, C.eval x = elemSymm n (2 * m) x) :
    (n - 2 * m) * (2 * m - 1) ≤ 2 * s := by
  have hpf := elemSymm_even_affDegCodim_ge_half_sub (n := n) (m := m) (by omega) hle
  have hcod_eq : affDegCodim C.eval (2 * m) = affDegCodim (elemSymm n (2 * m)) (2 * m) := by
    rw [funext hcomp]
  have hub := sparseDAG1_dynamic_centroid_degCodim (d := 2 * m - 2) (by omega) C hsp
  have hd2 : (2 * m - 2) + 2 = 2 * m := by omega
  have hd1 : (2 * m - 2) + 1 = 2 * m - 1 := by omega
  rw [hd2, hd1, hcod_eq] at hub
  have hmul : (n - 2 * m) * (2 * m - 1) ≤ 2 * (s / (2 * m - 1)) * (2 * m - 1) :=
    Nat.mul_le_mul_right (2 * m - 1) (by omega)
  have hdiv : (s / (2 * m - 1)) * (2 * m - 1) ≤ s := Nat.div_mul_le_self s (2 * m - 1)
  nlinarith

/-- Concrete explicit constant `3 * n ^ 2 ≤ 64 * s + 24 * n` on `elemSymm n (2 ^ k)` when
`n / 8 < 2 ^ k ≤ n / 4` (`k ≥ 2`). -/
theorem sparseDAG1_elemSymm_pow2_explicit_n2 {n k s : ℕ}
    (hk : 2 ≤ k) (hlo : n / 8 < 2 ^ k) (hhi : 2 ^ k ≤ n / 4)
    (C : AndXorCircuit (Fin n → F2) s) (hsp : IsSparseDAG1 C)
    (hcomp : ∀ x : Fin n → F2, C.eval x = elemSymm n (2 ^ k) x) :
    3 * n ^ 2 ≤ 64 * s + 24 * n := by
  let m := 2 ^ (k - 1)
  have h2m : 2 * m = 2 ^ k := by
    dsimp only [m]
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hm2 : 2 ≤ m := by
    dsimp only [m]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbase := sparseDAG1_elemSymm_omega_n2_lower_bound hm2 (by omega) C hsp
    (fun x => by rw [h2m]; exact hcomp x)
  rw [h2m] at hbase
  have h1 : 3 * n ≤ 4 * (n - 2 ^ k) := by omega
  have h2 : n ≤ 8 * (2 ^ k - 1) + 8 := by omega
  nlinarith

/-- **COROLLARY 1B (`sparseDAG1_trace_omega_n_three_halves`):**
Unconditional **`Ω(n^{3/2})`** lower bound for `SparseDAG(1)` circuits (`D = ∞, B = ∞`) computing
`Tr(x^{2^{Nat.sqrt n + 1} - 1})` on every prime `n ≥ 1024`:
  **`(n - k_n) * (Nat.sqrt n - 1) ≤ s`**. -/
theorem sparseDAG1_trace_omega_n_three_halves {n s : ℕ} (hn_prime : Nat.Prime n) (hn : 1024 ≤ n)
    (C : AndXorCircuit (GaloisField 2 n) s) (hsp : IsSparseDAG1 C)
    (hcomp : ∀ x : GaloisField 2 n,
      C.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1))) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    (n - k_n) * (r - 1) ≤ s := by
  intro r w T k_n
  obtain ⟨hk_ub, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn
  refine ⟨hk_ub, ?_⟩
  have hr32 : 32 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hcod_lb : n ≤ affDegCodim C.eval r + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := r) le_rfl hres
    rw [hfin] at h1
    have hEq : affDegCodim C.eval r =
        affDegCodim (fun x : GaloisField 2 n => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))) r := by
      rw [funext hcomp]
    rwa [hEq]
  have hub := sparseDAG1_dynamic_centroid_degCodim (d := r - 2) (by omega) C hsp
  have hr2 : (r - 2) + 2 = r := by omega
  have hr1 : (r - 2) + 1 = r - 1 := by omega
  rw [hr2, hr1] at hub
  have hle : n - k_n ≤ s / (r - 1) := by omega
  calc (n - k_n) * (r - 1) ≤ (s / (r - 1)) * (r - 1) := Nat.mul_le_mul_right _ hle
    _ ≤ s := Nat.div_mul_le_self s (r - 1)

/-! ### Arbitrary-Arity `L`-Layer `D_{≥2}(C) ≤ L` Lift (`Ω(n² / 2^L)`) -/

/-- Exact maximum number of `V_{≥2}`-gates on any directed path ending at gate `k : ℕ` in `C`. -/
def multiParentDepthNat {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) : ℕ → ℕ
  | k =>
    if hk : k < s then
      let i : Fin s := ⟨k, hk⟩
      let prevMax : ℕ :=
        (parentSet C i).sup fun j =>
          if _ : j.val < k then multiParentDepthNat C j.val else 0
      prevMax + if 2 ≤ (parentSet C i).card then 1 else 0
    else 0
termination_by k => k

def multiParentDepth {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (i : Fin s) : ℕ :=
  multiParentDepthNat C i.val

lemma multiParentDepth_eq {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (i : Fin s) :
    multiParentDepth C i =
      (parentSet C i).sup (fun j => multiParentDepth C j) +
      if 2 ≤ (parentSet C i).card then 1 else 0 := by
  unfold multiParentDepth
  conv_lhs => rw [multiParentDepthNat]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]
  congr 1
  refine Finset.sup_congr rfl fun j hj => ?_
  rw [dif_pos (mem_parentSet_lt C hj)]

lemma multiParentDepth_parent_le {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) {i j : Fin s} (hj : j ∈ parentSet C i) :
    multiParentDepth C j + (if 2 ≤ (parentSet C i).card then 1 else 0) ≤ multiParentDepth C i := by
  conv_rhs => rw [multiParentDepth_eq]
  have hle : multiParentDepth C j ≤ (parentSet C i).sup (fun u => multiParentDepth C u) :=
    Finset.le_sup (f := fun u => multiParentDepth C u) hj
  omega

/-- Layer `ℓ` of `V_{≤1}`-gates: gates with `|parentSet| ≤ 1` and `multiParentDepth = ℓ`. -/
def singleParentLayer {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (ℓ : ℕ) : Finset (Fin s) :=
  (singleParentGates C).filter fun i => multiParentDepth C i = ℓ

/-- **THEOREM 1C (`bounded_multiParentDepth_degCodim`):**
For EVERY arbitrary-depth (`D = ∞`), arbitrary-fan-out (`B = ∞`), arbitrary-arity (`r = ∞`)
`AndXorCircuit K s` with `D_{≥2}(C) ≤ L` (`∀ i, multiParentDepth C i ≤ L`) and EVERY `d ≥ 1`:
  `affDegCodim C.eval ((2^(L + 1) - 1) * (d + 1) + 1) ≤ (singleParentGates C).card / (d + 1)`
and a fortiori `affDegCodim C.eval (2^(L + 1) * (d + 1) + 1) ≤ s / (d + 1)`! -/
theorem bounded_multiParentDepth_degCodim {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s L d : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (hL : ∀ i : Fin s, multiParentDepth C i ≤ L) :
    affDegCodim C.eval ((2 ^ (L + 1) - 1) * (d + 1) + 1) ≤ (singleParentGates C).card / (d + 1) ∧
    affDegCodim C.eval (2 ^ (L + 1) * (d + 1) + 1) ≤ s / (d + 1) := by
  classical
  -- Induct on `ℓ = 0, ..., L`: produce `(a, W, c)` with `c ≤ ∑_{t ≤ ℓ} |L_t| / (d + 1)` on which
  -- EVERY gate `i` with `multiParentDepth C i ≤ ℓ` has degree `≤ (2^(ℓ + 1) - 1) * (d + 1)`!
  have hlayer : ∀ ℓ : ℕ,
      ∃ (a : V) (W : Submodule F2 V) (c : ℕ),
        Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
        c ≤ ∑ t ∈ Finset.range (ℓ + 1), (singleParentLayer C t).card / (d + 1) ∧
        ∀ i : Fin s, multiParentDepth C i ≤ ℓ →
          IsSumOfAffineProducts ((2 ^ (ℓ + 1) - 1) * (d + 1)) (fun w : W => C.evalGate (a + w.val) i) := by
    intro ℓ
    induction ℓ with
    | zero =>
      let L0 := singleParentLayer C 0
      let e0 : Fin L0.card ≃o L0 := L0.orderIsoOfFin rfl
      -- Every gate in `L0` has `parentSet ⊆ L0` and `|parentSet| ≤ 1`!
      let S0 : ExtSparse1Sys V L0.card 1 :=
        { par := fun idx =>
            let i := (e0 idx).val
            if h : (parentSet C i).Nonempty then
              let p := (parentSet C i).min' h
              if hp : p ∈ L0 then some (Sum.inl (e0.symm ⟨p, hp⟩)) else none
            else none
          hpar_lt := fun idx q hq => by
            dsimp only at hq
            by_cases h : (parentSet C (e0 idx).val).Nonempty
            · rw [dif_pos h] at hq
              by_cases hp : (parentSet C (e0 idx).val).min' h ∈ L0
              · rw [dif_pos hp] at hq
                simp only [Option.some.injEq, Sum.inl.injEq] at hq
                subst hq
                have hlt := mem_parentSet_lt C (Finset.min'_mem _ h)
                have hlt' : (⟨(parentSet C (e0 idx).val).min' h, hp⟩ : L0) < e0 idx := hlt
                exact Fin.lt_def.mp ((e0.symm.lt_iff_lt.mpr hlt').trans_eq (e0.symm_apply_apply idx))
              · rw [dif_neg hp] at hq; cases hq
            · rw [dif_neg h] at hq; cases hq
          hpar_deg := fun idx E hE => by
            dsimp only at hE
            by_cases h : (parentSet C (e0 idx).val).Nonempty
            · rw [dif_pos h] at hE
              by_cases hp : (parentSet C (e0 idx).val).min' h ∈ L0
              · rw [dif_pos hp] at hE; cases hE
              · rw [dif_neg hp] at hE; cases hE
            · rw [dif_neg h] at hE; cases hE
          a := fun idx =>
            if h : (parentSet C (e0 idx).val).Nonempty then C.Lp (e0 idx).val ((parentSet C (e0 idx).val).min' h) else 0
          b := fun idx =>
            if h : (parentSet C (e0 idx).val).Nonempty then C.Rp (e0 idx).val ((parentSet C (e0 idx).val).min' h) else 0
          Lx := fun idx => C.Lx (e0 idx).val
          Lc := fun idx => C.Lc (e0 idx).val
          Rx := fun idx => C.Rx (e0 idx).val
          Rc := fun idx => C.Rc (e0 idx).val }
      have hS0_eval : ∀ (x : V) (k : ℕ) (hk : k < L0.card),
          S0.evalGate x ⟨k, hk⟩ = C.evalGate x (e0 ⟨k, hk⟩).val := by
        intro x k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          intro hk
          let idx : Fin L0.card := ⟨k, hk⟩
          let i := (e0 idx).val
          have hi_L0 : i ∈ L0 := (e0 idx).2
          have hi_sp : (parentSet C i).card ≤ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi_L0).1).2
          have hi_d0 : multiParentDepth C i = 0 := (Finset.mem_filter.mp hi_L0).2
          rw [ExtSparse1Sys.evalGate_eq, AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
          by_cases hne : (parentSet C i).Nonempty
          · let p := (parentSet C i).min' hne
            have hp_mem : p ∈ parentSet C i := Finset.min'_mem _ hne
            have hp_d0 : multiParentDepth C p = 0 := by
              have := multiParentDepth_parent_le C hp_mem; omega
            have hp_sp : (parentSet C p).card ≤ 1 := by
              by_contra hgt
              have := multiParentDepth_eq C p
              rw [if_pos (by omega)] at this; omega
            have hp_L0 : p ∈ L0 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_sp⟩, hp_d0⟩
            have hsing : parentSet C i = {p} := by
              have hcard1 : (parentSet C i).card = 1 := le_antisymm hi_sp (Finset.card_pos.mpr hne)
              rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq⟩
              rw [hq] at hp_mem ⊢; rw [Finset.mem_singleton.mp hp_mem]
            have hLsum : (∑ j : Fin s, C.Lp i j * C.evalGate x j) = C.Lp i p * C.evalGate x p := by
              rw [Finset.sum_eq_single p]
              · intro j _ hjp
                have hj0 : C.Lp i j = 0 := by
                  by_contra hneL
                  have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hneL⟩
                  rw [hsing, Finset.mem_singleton] at this; exact hjp this
                rw [hj0, zero_mul]
              · intro h; exact absurd (Finset.mem_univ p) h
            have hRsum : (∑ j : Fin s, C.Rp i j * C.evalGate x j) = C.Rp i p * C.evalGate x p := by
              rw [Finset.sum_eq_single p]
              · intro j _ hjp
                have hj0 : C.Rp i j = 0 := by
                  by_contra hneR
                  have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hneR⟩
                  rw [hsing, Finset.mem_singleton] at this; exact hjp this
                rw [hj0, zero_mul]
              · intro h; exact absurd (Finset.mem_univ p) h
            have hlt_k : (e0.symm ⟨p, hp_L0⟩).val < k := by
              have hlt' : (⟨p, hp_L0⟩ : L0) < e0 idx := mem_parentSet_lt C hp_mem
              exact Fin.lt_def.mp ((e0.symm.lt_iff_lt.mpr hlt').trans_eq (e0.symm_apply_apply idx))
            have hih := ihk (e0.symm ⟨p, hp_L0⟩).val hlt_k (e0.symm ⟨p, hp_L0⟩).isLt
            simp only [Fin.eta] at hih
            rw [hLsum, hRsum]
            change (S0.a idx * S0.evalPar x (S0.par idx) + (C.Lx i x + C.Lc i)) *
              (S0.b idx * S0.evalPar x (S0.par idx) + (C.Rx i x + C.Rc i)) = _
            have hpar : S0.evalPar x (S0.par idx) = C.evalGate x p := by
              dsimp only [S0, ExtSparse1Sys.evalPar]
              rw [dif_pos hne, dif_pos hp_L0]
              change S0.evalGate x (e0.symm ⟨p, hp_L0⟩) = C.evalGate x p
              rw [hih]; simp
            have ha_eq : S0.a idx = C.Lp i p := by dsimp only [S0]; rw [dif_pos hne]
            have hb_eq : S0.b idx = C.Rp i p := by dsimp only [S0]; rw [dif_pos hne]
            rw [hpar, ha_eq, hb_eq]; ring
          · have hemp : parentSet C i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            have hL0 : (∑ j : Fin s, C.Lp i j * C.evalGate x j) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have h0 : C.Lp i j = 0 := by
                  by_contra hneL
                  have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hneL⟩
                  rw [hemp] at this; exact Finset.notMem_empty j this
                rw [h0, zero_mul]
            have hR0 : (∑ j : Fin s, C.Rp i j * C.evalGate x j) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have h0 : C.Rp i j = 0 := by
                  by_contra hneR
                  have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hneR⟩
                  rw [hemp] at this; exact Finset.notMem_empty j this
                rw [h0, zero_mul]
            have ha0 : S0.a idx = 0 := by dsimp only [S0]; rw [dif_neg hne]
            have hb0 : S0.b idx = 0 := by dsimp only [S0]; rw [dif_neg hne]
            rw [hL0, hR0]
            change (S0.a idx * _ + (C.Lx i x + C.Lc i)) * (S0.b idx * _ + (C.Rx i x + C.Rc i)) = _
            rw [ha0, hb0]; simp [i, idx]
      obtain ⟨a, W, c, hdim, hc, hdeg⟩ :=
        ExtSparse1Sys.extSparse1Sys_dynamic_centroid hd le_rfl L0.card V S0
      refine ⟨a, W, c, hdim, by simpa [L0] using hc, fun i hi => ?_⟩
      have hi0 : multiParentDepth C i = 0 := by omega
      have hi_sp : (parentSet C i).card ≤ 1 := by
        by_contra hgt
        have := multiParentDepth_eq C i; rw [if_pos (by omega)] at this; omega
      have hi_L0 : i ∈ L0 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_sp⟩, hi0⟩
      let idx := e0.symm ⟨i, hi_L0⟩
      have hdeg_idx := (hdeg idx).mono (by norm_num; omega : 1 + d ≤ (2 ^ 1 - 1) * (d + 1))
      refine isSumOfAffineProducts_congr hdeg_idx fun w => ?_
      have h1 := hS0_eval (a + w.val) idx.val idx.isLt
      simp only [Fin.eta] at h1
      rw [h1]; simp [idx]
    | succ ℓ ih =>
      obtain ⟨a₁, W₁, c₁, hdim₁, hc₁, hdeg₁⟩ := ih
      set Δ_prev := (2 ^ (ℓ + 1) - 1) * (d + 1)
      have hΔ_pos : 1 ≤ Δ_prev := by
        have h2 : 2 ≤ 2 ^ (ℓ + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Nat.mul_pos (by omega) (by omega)
      -- Step 1: Every `V_{≥2}`-gate `u` with `multiParentDepth C u = ℓ + 1` has all parents at
      -- `multiParentDepth ≤ ℓ`, hence has degree `≤ 2 * Δ_prev` on `a₁ + W₁` (0 extra codim)!
      have hV2_deg : ∀ u : Fin s, 2 ≤ (parentSet C u).card → multiParentDepth C u = ℓ + 1 →
          IsSumOfAffineProducts (2 * Δ_prev) (fun w : W₁ => C.evalGate (a₁ + w.val) u) := by
        intro u hu2 hu_dep
        have hL_deg : IsSumOfAffineProducts Δ_prev (fun w : W₁ => C.evalL (a₁ + w.val) u) := by
          have hfn : (fun w : W₁ => C.evalL (a₁ + w.val) u) =
              fun w : W₁ => ((C.Lx u).comp W₁.subtype w + (C.Lx u a₁ + C.Lc u)) +
                ∑ j : Fin s, C.Lp u j * C.evalGate (a₁ + w.val) j := funext fun w => by
            unfold AndXorCircuit.evalL
            simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
          rw [hfn]
          refine (IsSumOfAffineProducts.of_affine hΔ_pos _ _).add
            (IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_)
          by_cases hj : C.Lp u j ≠ 0
          · have hjp : j ∈ parentSet C u := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hj⟩
            have hj_dep : multiParentDepth C j ≤ ℓ := by
              have := multiParentDepth_parent_le C hjp
              rw [if_pos hu2, hu_dep] at this; omega
            exact (hdeg₁ j hj_dep).smul_const (C.Lp u j)
          · push Not at hj
            simpa [hj] using IsSumOfAffineProducts.of_const (W := W₁) Δ_prev 0
        have hR_deg : IsSumOfAffineProducts Δ_prev (fun w : W₁ => C.evalR (a₁ + w.val) u) := by
          have hfn : (fun w : W₁ => C.evalR (a₁ + w.val) u) =
              fun w : W₁ => ((C.Rx u).comp W₁.subtype w + (C.Rx u a₁ + C.Rc u)) +
                ∑ j : Fin s, C.Rp u j * C.evalGate (a₁ + w.val) j := funext fun w => by
            unfold AndXorCircuit.evalR
            simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
          rw [hfn]
          refine (IsSumOfAffineProducts.of_affine hΔ_pos _ _).add
            (IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_)
          by_cases hj : C.Rp u j ≠ 0
          · have hjp : j ∈ parentSet C u := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hj⟩
            have hj_dep : multiParentDepth C j ≤ ℓ := by
              have := multiParentDepth_parent_le C hjp
              rw [if_pos hu2, hu_dep] at this; omega
            exact (hdeg₁ j hj_dep).smul_const (C.Rp u j)
          · push Not at hj
            simpa [hj] using IsSumOfAffineProducts.of_const (W := W₁) Δ_prev 0
        have hmul := (hL_deg.mul hR_deg).mono (by omega : Δ_prev + Δ_prev ≤ 2 * Δ_prev)
        exact isSumOfAffineProducts_congr hmul fun w => (C.evalGate_eq (a₁ + w.val) u).symm
      -- Step 2: Build `ExtSparse1Sys W₁ |L_{ℓ+1}| (2 * Δ_prev)` on `L_{ℓ+1}`!
      let Lnext := singleParentLayer C (ℓ + 1)
      let en : Fin Lnext.card ≃o Lnext := Lnext.orderIsoOfFin rfl
      let Snext : ExtSparse1Sys W₁ Lnext.card (2 * Δ_prev) :=
        { par := fun idx =>
            let i := (en idx).val
            if h : (parentSet C i).Nonempty then
              let p := (parentSet C i).min' h
              if hp : p ∈ Lnext then some (Sum.inl (en.symm ⟨p, hp⟩))
              else some (Sum.inr (fun w : W₁ => C.evalGate (a₁ + w.val) p))
            else none
          hpar_lt := fun idx q hq => by
            dsimp only at hq
            by_cases h : (parentSet C (en idx).val).Nonempty
            · rw [dif_pos h] at hq
              by_cases hp : (parentSet C (en idx).val).min' h ∈ Lnext
              · rw [dif_pos hp] at hq
                simp only [Option.some.injEq, Sum.inl.injEq] at hq
                subst hq
                have hlt := mem_parentSet_lt C (Finset.min'_mem _ h)
                have hlt' : (⟨(parentSet C (en idx).val).min' h, hp⟩ : Lnext) < en idx := hlt
                exact Fin.lt_def.mp ((en.symm.lt_iff_lt.mpr hlt').trans_eq (en.symm_apply_apply idx))
              · rw [dif_neg hp] at hq; cases hq
            · rw [dif_neg h] at hq; cases hq
          hpar_deg := fun idx E hE => by
            dsimp only at hE
            by_cases h : (parentSet C (en idx).val).Nonempty
            · rw [dif_pos h] at hE
              by_cases hp : (parentSet C (en idx).val).min' h ∈ Lnext
              · rw [dif_pos hp] at hE; cases hE
              · rw [dif_neg hp] at hE
                simp only [Option.some.injEq, Sum.inr.injEq] at hE
                subst hE
                set i := (en idx).val
                set p := (parentSet C i).min' h
                have hp_mem : p ∈ parentSet C i := Finset.min'_mem _ h
                have hi_dep : multiParentDepth C i = ℓ + 1 := (Finset.mem_filter.mp (en idx).2).2
                have hp_le : multiParentDepth C p ≤ ℓ + 1 := by
                  have := multiParentDepth_parent_le C hp_mem; omega
                by_cases hpd : multiParentDepth C p ≤ ℓ
                · exact (hdeg₁ p hpd).mono (by omega)
                · have hp_eq : multiParentDepth C p = ℓ + 1 := by omega
                  have hp2 : 2 ≤ (parentSet C p).card := by
                    by_contra hlt2
                    exact hp (Finset.mem_filter.mpr
                      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩, hp_eq⟩)
                  exact hV2_deg p hp2 hp_eq
            · rw [dif_neg h] at hE; cases hE
          a := fun idx =>
            if h : (parentSet C (en idx).val).Nonempty then C.Lp (en idx).val ((parentSet C (en idx).val).min' h) else 0
          b := fun idx =>
            if h : (parentSet C (en idx).val).Nonempty then C.Rp (en idx).val ((parentSet C (en idx).val).min' h) else 0
          Lx := fun idx => (C.Lx (en idx).val).comp W₁.subtype
          Lc := fun idx => C.Lx (en idx).val a₁ + C.Lc (en idx).val
          Rx := fun idx => (C.Rx (en idx).val).comp W₁.subtype
          Rc := fun idx => C.Rx (en idx).val a₁ + C.Rc (en idx).val }
      have hSn_eval : ∀ (w : W₁) (k : ℕ) (hk : k < Lnext.card),
          Snext.evalGate w ⟨k, hk⟩ = C.evalGate (a₁ + w.val) (en ⟨k, hk⟩).val := by
        intro w k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          intro hk
          let idx : Fin Lnext.card := ⟨k, hk⟩
          let i := (en idx).val
          have hi_sp : (parentSet C i).card ≤ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (en idx).2).1).2
          rw [ExtSparse1Sys.evalGate_eq, AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
          by_cases hne : (parentSet C i).Nonempty
          · let p := (parentSet C i).min' hne
            have hp_mem : p ∈ parentSet C i := Finset.min'_mem _ hne
            have hsing : parentSet C i = {p} := by
              have hcard1 : (parentSet C i).card = 1 := le_antisymm hi_sp (Finset.card_pos.mpr hne)
              rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq⟩
              rw [hq] at hp_mem ⊢; rw [Finset.mem_singleton.mp hp_mem]
            have hLsum : (∑ j : Fin s, C.Lp i j * C.evalGate (a₁ + w.val) j) =
                C.Lp i p * C.evalGate (a₁ + w.val) p := by
              rw [Finset.sum_eq_single p]
              · intro j _ hjp
                have hj0 : C.Lp i j = 0 := by
                  by_contra hneL
                  have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hneL⟩
                  rw [hsing, Finset.mem_singleton] at this; exact hjp this
                rw [hj0, zero_mul]
              · intro h; exact absurd (Finset.mem_univ p) h
            have hRsum : (∑ j : Fin s, C.Rp i j * C.evalGate (a₁ + w.val) j) =
                C.Rp i p * C.evalGate (a₁ + w.val) p := by
              rw [Finset.sum_eq_single p]
              · intro j _ hjp
                have hj0 : C.Rp i j = 0 := by
                  by_contra hneR
                  have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hneR⟩
                  rw [hsing, Finset.mem_singleton] at this; exact hjp this
                rw [hj0, zero_mul]
              · intro h; exact absurd (Finset.mem_univ p) h
            have hpar : Snext.evalPar w (Snext.par idx) = C.evalGate (a₁ + w.val) p := by
              dsimp only [Snext, ExtSparse1Sys.evalPar]
              rw [dif_pos hne]
              by_cases hp : p ∈ Lnext
              · rw [dif_pos hp]
                have hlt_k : (en.symm ⟨p, hp⟩).val < k := by
                  have hlt' : (⟨p, hp⟩ : Lnext) < en idx := mem_parentSet_lt C hp_mem
                  exact Fin.lt_def.mp ((en.symm.lt_iff_lt.mpr hlt').trans_eq (en.symm_apply_apply idx))
                change Snext.evalGate w (en.symm ⟨p, hp⟩) = C.evalGate (a₁ + w.val) p
                have hih := ihk (en.symm ⟨p, hp⟩).val hlt_k (en.symm ⟨p, hp⟩).isLt
                simp only [Fin.eta] at hih
                rw [hih]; simp
              · rw [dif_neg hp]
            have ha_eq : Snext.a idx = C.Lp i p := by dsimp only [Snext]; rw [dif_pos hne]
            have hb_eq : Snext.b idx = C.Rp i p := by dsimp only [Snext]; rw [dif_pos hne]
            rw [hLsum, hRsum, hpar, ha_eq, hb_eq]
            simp only [Snext, LinearMap.comp_apply, Submodule.coe_subtype, map_add, i]; ring
          · have hemp : parentSet C i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            have hL0 : (∑ j : Fin s, C.Lp i j * C.evalGate (a₁ + w.val) j) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have h0 : C.Lp i j = 0 := by
                  by_contra hneL
                  have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hneL⟩
                  rw [hemp] at this; exact Finset.notMem_empty j this
                rw [h0, zero_mul]
            have hR0 : (∑ j : Fin s, C.Rp i j * C.evalGate (a₁ + w.val) j) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have h0 : C.Rp i j = 0 := by
                  by_contra hneR
                  have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hneR⟩
                  rw [hemp] at this; exact Finset.notMem_empty j this
                rw [h0, zero_mul]
            have ha0 : Snext.a idx = 0 := by dsimp only [Snext]; rw [dif_neg hne]
            have hb0 : Snext.b idx = 0 := by dsimp only [Snext]; rw [dif_neg hne]
            rw [hL0, hR0]
            change (Snext.a idx * _ + ((C.Lx i).comp W₁.subtype w + (C.Lx i a₁ + C.Lc i))) *
              (Snext.b idx * _ + ((C.Rx i).comp W₁.subtype w + (C.Rx i a₁ + C.Rc i))) = _
            rw [ha0, hb0]
            simp only [zero_mul, zero_add, LinearMap.comp_apply, Submodule.coe_subtype, map_add, add_zero]
            ring
      obtain ⟨a₂, W₂, c₂, hdim₂, hc₂, hdeg₂⟩ :=
        ExtSparse1Sys.extSparse1Sys_dynamic_centroid hd (by omega : 1 ≤ 2 * Δ_prev) Lnext.card W₁ Snext
      obtain ⟨a₃, W₃, eqW, hdim₃, ha₃⟩ := subspace_compose_aff a₁ W₁ hdim₁ a₂ W₂ hdim₂
      have hdeg_cap_eq : 2 * Δ_prev + d ≤ (2 ^ (ℓ + 2) - 1) * (d + 1) := by
        dsimp only [Δ_prev]
        have hpow : 2 ^ (ℓ + 2) = 2 * 2 ^ (ℓ + 1) := by rw [pow_succ']
        have h1 : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_pow _ 2 (by norm_num)
        rw [hpow]
        zify [h1, show 1 ≤ 2 * 2 ^ (ℓ + 1) by omega]
        linarith
      refine ⟨a₃, W₃, c₁ + c₂, hdim₃, ?_, fun i hi => ?_⟩
      · rw [Finset.sum_range_succ]
        exact Nat.add_le_add hc₁ hc₂
      · by_cases hi_prev : multiParentDepth C i ≤ ℓ
        · have h1 := (hdeg₁ i hi_prev).mono (by omega : Δ_prev ≤ (2 ^ (ℓ + 2) - 1) * (d + 1))
          have hcomp := isSumOfAffineProducts_comp_aff h1 a₂ (W₂.subtype.comp eqW.symm.toLinearMap)
          refine isSumOfAffineProducts_congr hcomp fun w => ?_
          rw [ha₃ w]; rfl
        · have hi_eq : multiParentDepth C i = ℓ + 1 := by omega
          by_cases hi2 : 2 ≤ (parentSet C i).card
          · have h1 := (hV2_deg i hi2 hi_eq).mono (by omega : 2 * Δ_prev ≤ (2 ^ (ℓ + 2) - 1) * (d + 1))
            have hcomp := isSumOfAffineProducts_comp_aff h1 a₂ (W₂.subtype.comp eqW.symm.toLinearMap)
            refine isSumOfAffineProducts_congr hcomp fun w => ?_
            rw [ha₃ w]; rfl
          · have hi_Lnext : i ∈ Lnext := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩, hi_eq⟩
            let idx := en.symm ⟨i, hi_Lnext⟩
            have h1 := (hdeg₂ idx).mono hdeg_cap_eq
            have hcomp := isSumOfAffineProducts_comp_aff h1 0 eqW.symm.toLinearMap
            refine isSumOfAffineProducts_congr hcomp fun w => ?_
            rw [zero_add, LinearEquiv.coe_toLinearMap]
            have hev := hSn_eval (a₂ + (eqW.symm w).val) idx.val idx.isLt
            simp only [Fin.eta] at hev
            change Snext.evalGate (a₂ + (eqW.symm w).val) idx = C.evalGate (a₃ + w.val) i
            rw [hev, ha₃ w]; simp [idx]
  obtain ⟨a, W, c, hdim, hc, hdeg⟩ := hlayer L
  have hsum_layers : (∑ t ∈ Finset.range (L + 1), (singleParentLayer C t).card) =
      (singleParentGates C).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_range, singleParentLayer, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hi, _⟩; exact hi
      · intro hi; exact ⟨multiParentDepth C i, Nat.lt_succ_of_le (hL i), hi, rfl⟩
    · intro t₁ _ t₂ _ hne
      change Disjoint (singleParentLayer C t₁) (singleParentLayer C t₂)
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hc_le : c ≤ (singleParentGates C).card / (d + 1) := by
    calc c ≤ ∑ t ∈ Finset.range (L + 1), (singleParentLayer C t).card / (d + 1) := hc
      _ ≤ (∑ t ∈ Finset.range (L + 1), (singleParentLayer C t).card) / (d + 1) :=
          sum_div_le_div_sum _ _ _
      _ = (singleParentGates C).card / (d + 1) := by rw [hsum_layers]
  have hout : IsSumOfAffineProducts ((2 ^ (L + 1) - 1) * (d + 1)) (fun w : W => C.eval (a + w.val)) := by
    have hfun : (fun w : W => C.eval (a + w.val)) =
        fun w : W => ((C.Ox.comp W.subtype) w + (C.Ox a + C.Oc)) +
          ∑ i : Fin s, C.Op i * C.evalGate (a + w.val) i := funext fun w => by
      unfold AndXorCircuit.eval
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
    rw [hfun]
    have h1 : 1 ≤ (2 ^ (L + 1) - 1) * (d + 1) := by
      have h2 : 2 ≤ 2 ^ (L + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.mul_pos (by omega) (by omega)
    exact (IsSumOfAffineProducts.of_affine h1 _ _).add
      (IsSumOfAffineProducts.finset_sum Finset.univ _ fun i _ => (hdeg i (hL i)).smul_const (C.Op i))
  have hmain : affDegCodim C.eval ((2 ^ (L + 1) - 1) * (d + 1) + 1) ≤ (singleParentGates C).card / (d + 1) :=
    le_trans (affDegCodim_le_of_has ⟨a, W, hdim, by simpa using hout⟩) hc_le
  refine ⟨hmain, ?_⟩
  have hanti : affDegCodim C.eval (2 ^ (L + 1) * (d + 1) + 1) ≤
      affDegCodim C.eval ((2 ^ (L + 1) - 1) * (d + 1) + 1) :=
    affDegCodim_anti C.eval (by
      have h1 : 2 ^ (L + 1) - 1 ≤ 2 ^ (L + 1) := Nat.sub_le _ _
      exact Nat.add_le_add_right (Nat.mul_le_mul_right (d + 1) h1) 1)
  have hcard_le : (singleParentGates C).card ≤ s := le_trans (Finset.card_le_univ _) (by simp)
  exact le_trans hanti (le_trans hmain (Nat.div_le_div_right hcard_le))

/-- **COROLLARY 1C (`bounded_multiParentDepth_elemSymm_omega_n2_div_2powL`):**
For EVERY arbitrary-arity (`r = ∞`), arbitrary-fan-out (`B = ∞`), arbitrary-depth (`D = ∞`)
`AndXorCircuit (Fin n → F2) s` with `D_{≥2}(C) ≤ L` computing `elemSymm n (2 * m)` (`1 ≤ m, 2 * m ≤ n`),
whenever `2 * (2 ^ (L + 1) - 1) ≤ 2 * m - 1`:
  **`(n - 2 * m) * ((2 * m - 1) / (2 ^ (L + 1) - 1)) ≤ 2 * (singleParentGates C).card ≤ 2 * s`**
(yielding `s = Ω(n² / 2^L)`, polynomially superlinear all the way to `L ≤ (1 - ε) log₂ n`!). -/
theorem bounded_multiParentDepth_elemSymm_omega_n2_div_2powL {n m s L : ℕ}
    (hm : 1 ≤ m) (hle : 2 * m ≤ n) (hL_small : 2 * (2 ^ (L + 1) - 1) ≤ 2 * m - 1)
    (C : AndXorCircuit (Fin n → F2) s) (hL : ∀ i : Fin s, multiParentDepth C i ≤ L)
    (hcomp : ∀ x : Fin n → F2, C.eval x = elemSymm n (2 * m) x) :
    (n - 2 * m) * ((2 * m - 1) / (2 ^ (L + 1) - 1)) ≤ 2 * (singleParentGates C).card ∧
    (n - 2 * m) * ((2 * m - 1) / (2 ^ (L + 1) - 1)) ≤ 2 * s := by
  set B := 2 ^ (L + 1) - 1
  have hB_pos : 1 ≤ B := by
    have h2 : 2 ≤ 2 ^ (L + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set q := (2 * m - 1) / B
  have hq_ge2 : 2 ≤ q := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < B)]
    omega
  set d := q - 1
  have hd1 : 1 ≤ d := by omega
  have hd_add : d + 1 = q := by omega
  have hdeg_le : B * (d + 1) + 1 ≤ 2 * m := by
    rw [hd_add]
    have hmul : q * B ≤ 2 * m - 1 := Nat.div_mul_le_self (2 * m - 1) B
    rw [mul_comm] at hmul
    omega
  have hpf := elemSymm_even_affDegCodim_ge_half_sub hm hle
  have hcod_eq : affDegCodim C.eval (2 * m) = affDegCodim (elemSymm n (2 * m)) (2 * m) := by
    rw [funext hcomp]
  have hanti : affDegCodim C.eval (2 * m) ≤ affDegCodim C.eval (B * q + 1) := by
    rw [← hd_add]; exact affDegCodim_anti C.eval hdeg_le
  have hub := (bounded_multiParentDepth_degCodim hd1 C hL).1
  rw [hd_add] at hub
  have h1 : n - 2 * m ≤ 2 * ((singleParentGates C).card / q) := by
    rw [← hcod_eq] at hpf; change affDegCodim C.eval (B * q + 1) ≤ _ at hub; omega
  have h2 : (n - 2 * m) * q ≤ 2 * (singleParentGates C).card := by
    have hdiv := Nat.div_mul_le_self (singleParentGates C).card q
    nlinarith
  have hcard_le : (singleParentGates C).card ≤ s := le_trans (Finset.card_le_univ _) (by simp)
  exact ⟨h2, by omega⟩

end PartA_SparseDAG1AndBoundedMultiParentDepth

/-! ============================================================================
    PART B (HEADLINE): DECOUPLED `k = |V_{≥2}|` ARBITRARY-ARITY (`r = ∞`),
            ARBITRARY-FAN-OUT (`B = ∞`), ARBITRARY-DEPTH (`D = ∞`) `Ω(n² / (k + 1))`
            THEOREM + HYBRID `H_lin + U` UNIFICATION
    ============================================================================ -/

section PartB_DecoupledKMultiParentAndHybrid

/-- **Abstract Causal Decoupled Indicator Identity (`decoupled_indicator_identity_of_causal`):**
Generalizes Module 34's `decoupled_indicator_identity` to arbitrary-fan-out causal circuit
specializations: if `U_spec j b = g j` whenever `b` agrees with `g` on all strictly earlier
indices `i < j`, then `∏ j, (g j + b j + 1) = ∏ j, (U_spec j b + b j + 1)`! -/
theorem decoupled_indicator_identity_of_causal {k : ℕ}
    (g : Fin k → F2) (U_spec : Fin k → (Fin k → F2) → F2) (b : Fin k → F2)
    (hcausal : ∀ j : Fin k, (∀ i : Fin k, i.val < j.val → g i = b i) → U_spec j b = g j) :
    (∏ j : Fin k, (g j + b j + 1)) = ∏ j : Fin k, (U_spec j b + b j + 1) := by
  classical
  by_cases hall : ∀ j : Fin k, g j = b j
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [hcausal j (fun i _ => hall i)]
  · push Not at hall
    have hex : ∃ m : ℕ, ∃ hm : m < k, g ⟨m, hm⟩ ≠ b ⟨m, hm⟩ := by
      rcases hall with ⟨j, hj⟩
      exact ⟨j.val, j.isLt, hj⟩
    let m₀ : ℕ := Nat.find hex
    obtain ⟨hm₀, hne₀⟩ := Nat.find_spec hex
    let j₀ : Fin k := ⟨m₀, hm₀⟩
    have hne₀' : g j₀ ≠ b j₀ := hne₀
    have hzero : g j₀ + b j₀ + 1 = 0 := by
      rcases f2_eq_zero_or_one (g j₀) with hg | hg <;>
        rcases f2_eq_zero_or_one (b j₀) with hb | hb <;>
        simp_all [f2_add_self]
    have hagree : ∀ i : Fin k, i.val < j₀.val → g i = b i := by
      intro i hi
      by_contra hne
      exact Nat.find_min hex hi ⟨i.isLt, hne⟩
    have hspec₀ : U_spec j₀ b = g j₀ := hcausal j₀ hagree
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero,
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hspec₀]; exact hzero)]

/-- Pointwise decoupled expansion `outVal = ∑ b, (∏ j, (U_spec j b + b j + 1)) * outSpec b`. -/
lemma decoupled_eval_expansion_of_causal {k : ℕ}
    (g : Fin k → F2) (U_spec : Fin k → (Fin k → F2) → F2)
    (outVal : F2) (outSpec : (Fin k → F2) → F2)
    (hcausal : ∀ (b : Fin k → F2) (j : Fin k),
      (∀ i : Fin k, i.val < j.val → g i = b i) → U_spec j b = g j)
    (hout : outSpec g = outVal) :
    outVal = ∑ b : Fin k → F2, (∏ j : Fin k, (U_spec j b + b j + 1)) * outSpec b := by
  have hraw : outVal = ∑ b : Fin k → F2, (∏ j : Fin k, (g j + b j + 1)) * outSpec b := by
    rw [Finset.sum_eq_single g]
    · have h1 : (∏ j : Fin k, (g j + g j + 1)) = 1 :=
        Finset.prod_eq_one fun j _ => by rw [f2_add_self, zero_add]
      rw [h1, one_mul, hout]
    · intro b _ hne
      have hex : ∃ j : Fin k, g j ≠ b j := by
        by_contra hall; push Not at hall
        exact hne (funext fun j => (hall j).symm)
      rcases hex with ⟨j₀, hj₀⟩
      have hzero : g j₀ + b j₀ + 1 = 0 := by
        rcases f2_eq_zero_or_one (g j₀) with hg | hg <;>
          rcases f2_eq_zero_or_one (b j₀) with hb | hb <;>
          simp_all [f2_add_self]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ g) h
  rw [hraw]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [decoupled_indicator_identity_of_causal g U_spec b (hcausal b)]

/-- Sequential `SparseDAG(1)` Dynamic Centroid-Contraction across a list of `SparseDAG(1)` circuits. -/
lemma sequential_sparseDAG1_restrict {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {d : ℕ} (hd : 1 ≤ d) :
    ∀ (Cs : List (Σ m : ℕ, AndXorCircuit V m)),
      (∀ p ∈ Cs, IsSparseDAG1 p.2) →
      ∃ (a : V) (W : Submodule F2 V) (c : ℕ),
        Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
        c ≤ (Cs.map fun p => p.1 / (d + 1)).sum ∧
        ∀ p ∈ Cs, ∀ i : Fin p.1,
          IsSumOfAffineProducts (d + 1) (fun w : W => p.2.evalGate (a + w.val) i) := by
  intro Cs
  induction Cs with
  | nil =>
    intro _
    exact ⟨0, ⊤, 0, by simp, by simp, fun _ h => absurd h List.not_mem_nil⟩
  | cons hdC tl ih =>
    intro hsp
    obtain ⟨a₁, W₁, c₁, hdim₁, hc₁, hdeg₁⟩ :=
      ih fun p hp => hsp p (List.mem_cons_of_mem hdC hp)
    let C1 : AndXorCircuit W₁ hdC.1 := restrictAffCircuit a₁ W₁ hdC.2
    have hsp1 : IsSparseDAG1 C1 := hsp hdC (List.mem_cons_self ..)
    obtain ⟨a₂, W₂, c₂, hdim₂, hc₂, hdeg₂⟩ := sparseDAG1_dynamic_centroid_gates hd C1 hsp1
    obtain ⟨a₃, W₃, eqW, hdim₃, ha₃⟩ := subspace_compose_aff a₁ W₁ hdim₁ a₂ W₂ hdim₂
    refine ⟨a₃, W₃, c₁ + c₂, hdim₃, ?_, fun p hp i => ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      omega
    · rcases List.mem_cons.mp hp with rfl | hmem
      · have hcomp := isSumOfAffineProducts_comp_aff (hdeg₂ i) 0 eqW.symm.toLinearMap
        refine isSumOfAffineProducts_congr hcomp fun w => ?_
        rw [zero_add, LinearEquiv.coe_toLinearMap]
        change C1.evalGate (a₂ + (eqW.symm w).val) i = _
        rw [restrictAffCircuit_evalGate, ha₃ w]
      · have hcomp := isSumOfAffineProducts_comp_aff (hdeg₁ p hmem i) a₂
          (W₂.subtype.comp eqW.symm.toLinearMap)
        refine isSumOfAffineProducts_congr hcomp fun w => ?_
        rw [ha₃ w]; rfl

/-! ### Disjoint `SparseDAG(1)` Out-Forest Partition `F_0, F_1, ..., F_k` of `Finset.univ \ U` -/

/-- Unique nearest `U`-ancestor of gate `i : ℕ` (walking backward along single parents outside `U`). -/
noncomputable def uAncestorNat {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) : ℕ → Option (Fin U.card)
  | i =>
    if hi : i < s then
      let v : Fin s := ⟨i, hi⟩
      if hv : v ∈ U then
        some ((U.orderIsoOfFin rfl).symm ⟨v, hv⟩)
      else if hne : (parentSet C v).Nonempty then
        let p := (parentSet C v).min' hne
        have _ : p.val < i := mem_parentSet_lt C (Finset.min'_mem _ hne)
        uAncestorNat C U p.val
      else none
    else none
termination_by i => i

noncomputable def uAncestor {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) (v : Fin s) : Option (Fin U.card) :=
  uAncestorNat C U v.val

lemma uAncestor_of_mem {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) {v : Fin s} (hv : v ∈ U) :
    uAncestor C U v = some ((U.orderIsoOfFin rfl).symm ⟨v, hv⟩) := by
  unfold uAncestor
  conv_lhs => rw [uAncestorNat]
  simp only [v.isLt, ↓reduceDIte, Fin.eta, hv]

lemma uAncestor_of_notMem {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) {v : Fin s} (hv : v ∉ U) :
    uAncestor C U v =
      if hne : (parentSet C v).Nonempty then uAncestor C U ((parentSet C v).min' hne) else none := by
  unfold uAncestor
  conv_lhs => rw [uAncestorNat]
  simp only [v.isLt, ↓reduceDIte, Fin.eta, hv]

/-- `F_0`: gates in `Finset.univ \ U` with NO ancestor in `U`. -/
noncomputable def forest0 {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) : Finset (Fin s) :=
  (Finset.univ \ U).filter fun v => uAncestor C U v = none

/-- `F_j` (`j : Fin U.card`): gates in `Finset.univ \ U` whose unique nearest `U`-ancestor is `u_j`. -/
noncomputable def forestJ {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) (j : Fin U.card) : Finset (Fin s) :=
  (Finset.univ \ U).filter fun v => uAncestor C U v = some j

lemma forest0_add_sum_forestJ_card {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) :
    (forest0 C U).card + (∑ j : Fin U.card, (forestJ C U j).card) = s - U.card := by
  classical
  have hsum_J : (∑ j : Fin U.card, (forestJ C U j).card) =
      ((Finset.univ : Finset (Fin U.card)).biUnion (forestJ C U)).card := by
    rw [Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    change Disjoint (forestJ C U j₁) (forestJ C U j₂)
    rw [Finset.disjoint_left]
    intro v h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact hne (Option.some.inj (e1.symm.trans e2))
  have hdisj : Disjoint (forest0 C U) ((Finset.univ : Finset (Fin U.card)).biUnion (forestJ C U)) := by
    rw [Finset.disjoint_left]
    intro v h0 hJ
    rcases Finset.mem_biUnion.mp hJ with ⟨j, _, hvj⟩
    have e0 := (Finset.mem_filter.mp h0).2
    have ej := (Finset.mem_filter.mp hvj).2
    rw [e0] at ej; cases ej
  have hun : forest0 C U ∪ (Finset.univ : Finset (Fin U.card)).biUnion (forestJ C U) =
      Finset.univ \ U := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      forest0, forestJ, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨_, hv, _⟩) <;> exact hv
    · intro hv
      cases h : uAncestor C U v with
      | none => exact Or.inl ⟨hv, rfl⟩
      | some j => exact Or.inr ⟨j, hv, rfl⟩
  rw [hsum_J, ← Finset.card_union_of_disjoint hdisj, hun, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]

lemma uAncestor_parent_eq {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1)
    {v p : Fin s} (hv : v ∉ U) (hp : p ∈ parentSet C v) :
    uAncestor C U v = uAncestor C U p := by
  have hne : (parentSet C v).Nonempty := ⟨p, hp⟩
  have hcard1 : (parentSet C v).card = 1 := le_antisymm (hU v hv) (Finset.card_pos.mpr hne)
  rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq⟩
  have hpq : p = q := by rw [hq, Finset.mem_singleton] at hp; exact hp
  have hmin : (parentSet C v).min' hne = q := by
    have hm : (parentSet C v).min' hne ∈ ({q} : Finset (Fin s)) := hq ▸ Finset.min'_mem (parentSet C v) hne
    exact Finset.mem_singleton.mp hm
  rw [uAncestor_of_notMem C U hv, dif_pos hne, hmin, hpq]

lemma forestJ_gt_uIdx {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) :
    ∀ (k : ℕ) (hk : k < s) (j : Fin U.card),
      (⟨k, hk⟩ : Fin s) ∈ forestJ C U j →
      ((U.orderIsoOfFin rfl) j).val.val < k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk j hv
    let v : Fin s := ⟨k, hk⟩
    have hvU : v ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    have hanc : uAncestor C U v = some j := (Finset.mem_filter.mp hv).2
    rw [uAncestor_of_notMem C U hvU] at hanc
    by_cases hne : (parentSet C v).Nonempty
    · rw [dif_pos hne] at hanc
      let p := (parentSet C v).min' hne
      have hlt : p.val < k := mem_parentSet_lt C (Finset.min'_mem _ hne)
      by_cases hpU : p ∈ U
      · rw [uAncestor_of_mem C U hpU] at hanc
        have hj : (U.orderIsoOfFin rfl).symm ⟨p, hpU⟩ = j := Option.some.inj hanc
        have hp_eq : ((U.orderIsoOfFin rfl) j).val = p := by
          rw [← hj, OrderIso.apply_symm_apply]
        rw [hp_eq]; exact hlt
      · have hpJ : p ∈ forestJ C U j :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpU⟩, hanc⟩
        exact lt_trans (ih p.val hlt p.isLt j hpJ) hlt
    · rw [dif_neg hne] at hanc; cases hanc

/-- Specialized `SparseDAG(1)` circuit on `F_0` (downward-closed, zero dependence on `U`!). -/
noncomputable def forest0Circuit {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) : AndXorCircuit V (forest0 C U).card :=
  let e := (forest0 C U).orderIsoOfFin rfl
  { Lx := fun idx => C.Lx (e idx).val
    Lp := fun i j => C.Lp (e i).val (e j).val
    Lc := fun idx => C.Lc (e idx).val
    Rx := fun idx => C.Rx (e idx).val
    Rp := fun i j => C.Rp (e i).val (e j).val
    Rc := fun idx => C.Rc (e idx).val
    Ox := 0
    Op := fun _ => 0
    Oc := 0
    hLp := fun i j hij => C.hLp (e i).val (e j).val (by
      have hle : i ≤ j := hij
      exact Fin.le_def.mp (e.le_iff_le.mpr hle))
    hRp := fun i j hij => C.hRp (e i).val (e j).val (by
      have hle : i ≤ j := hij
      exact Fin.le_def.mp (e.le_iff_le.mpr hle)) }

lemma forest0Circuit_isSparseDAG1 {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1) :
    IsSparseDAG1 (forest0Circuit C U) := by
  intro idx
  let e := (forest0 C U).orderIsoOfFin rfl
  have hvU : (e idx).val ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (e idx).2).1).2
  have hle : (parentSet (forest0Circuit C U) idx).card ≤ (parentSet C (e idx).val).card :=
    Finset.card_le_card_of_injOn (fun j => (e j).val)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
  exact le_trans hle (hU _ hvU)

lemma forest0Circuit_evalGate {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1) (x : V) :
    let e := (forest0 C U).orderIsoOfFin rfl
    ∀ (k : ℕ) (hk : k < (forest0 C U).card),
      (forest0Circuit C U).evalGate x ⟨k, hk⟩ = C.evalGate x (e ⟨k, hk⟩).val := by
  classical
  intro e k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let idx : Fin (forest0 C U).card := ⟨k, hk⟩
    let v : Fin s := (e idx).val
    have hvU : v ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (e idx).2).1).2
    have hv0 : uAncestor C U v = none := (Finset.mem_filter.mp (e idx).2).2
    have hpar_mem : ∀ p ∈ parentSet C v, p ∈ forest0 C U := fun p hp => by
      have hanc := uAncestor_parent_eq C U hU hvU hp
      rw [hv0] at hanc
      have hpU : p ∉ U := fun hm => by rw [uAncestor_of_mem C U hm] at hanc; cases hanc
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpU⟩, hanc.symm⟩
    rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq,
      AndXorCircuit.evalL, AndXorCircuit.evalL, AndXorCircuit.evalR, AndXorCircuit.evalR]
    have hL : (∑ j : Fin (forest0 C U).card, (forest0Circuit C U).Lp idx j * (forest0Circuit C U).evalGate x j) =
        ∑ p : Fin s, C.Lp v p * C.evalGate x p := by
      have hsub : (∑ p : Fin s, C.Lp v p * C.evalGate x p) =
          ∑ p ∈ forest0 C U, C.Lp v p * C.evalGate x p := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp_not => ?_
        have h0 : C.Lp v p = 0 := by
          by_contra hne
          exact hp_not (hpar_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, Or.inl hne⟩))
        rw [h0, zero_mul]
      rw [hsub]
      refine Finset.sum_bij (fun j _ => (e j).val) (fun j _ => (e j).2)
        (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
        (fun p hp => ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩) fun j _ => ?_
      change C.Lp v (e j).val * (forest0Circuit C U).evalGate x j = C.Lp v (e j).val * C.evalGate x (e j).val
      by_cases hne : C.Lp v (e j).val = 0
      · rw [hne, zero_mul, zero_mul]
      · have hlt_v : (e j).val.val < v.val := mem_parentSet_lt C
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hne⟩)
        have hlt_j : j.val < k := Fin.lt_def.mp (e.lt_iff_lt.mp hlt_v)
        rw [ih j.val hlt_j j.isLt]
    have hR : (∑ j : Fin (forest0 C U).card, (forest0Circuit C U).Rp idx j * (forest0Circuit C U).evalGate x j) =
        ∑ p : Fin s, C.Rp v p * C.evalGate x p := by
      have hsub : (∑ p : Fin s, C.Rp v p * C.evalGate x p) =
          ∑ p ∈ forest0 C U, C.Rp v p * C.evalGate x p := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp_not => ?_
        have h0 : C.Rp v p = 0 := by
          by_contra hne
          exact hp_not (hpar_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, Or.inr hne⟩))
        rw [h0, zero_mul]
      rw [hsub]
      refine Finset.sum_bij (fun j _ => (e j).val) (fun j _ => (e j).2)
        (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
        (fun p hp => ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩) fun j _ => ?_
      change C.Rp v (e j).val * (forest0Circuit C U).evalGate x j = C.Rp v (e j).val * C.evalGate x (e j).val
      by_cases hne : C.Rp v (e j).val = 0
      · rw [hne, zero_mul, zero_mul]
      · have hlt_v : (e j).val.val < v.val := mem_parentSet_lt C
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hne⟩)
        have hlt_j : j.val < k := Fin.lt_def.mp (e.lt_iff_lt.mp hlt_v)
        rw [ih j.val hlt_j j.isLt]
    rw [hL, hR]; rfl

/-- Specialized `SparseDAG(1)` circuit `F_{j, β}` (`j : Fin U.card`, `β : F2`) obtained by
hardwiring `g_{u_j} := β` into the forest `F_j` (size `|F_j|`, ONLY `2` copies per `j`, NOT `2^r`!). -/
noncomputable def forestJCircuit {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) (j : Fin U.card) (β : F2) :
    AndXorCircuit V (forestJ C U j).card :=
  let e := (forestJ C U j).orderIsoOfFin rfl
  let u_j : Fin s := ((U.orderIsoOfFin rfl) j).val
  { Lx := fun idx => C.Lx (e idx).val
    Lp := fun i t => C.Lp (e i).val (e t).val
    Lc := fun idx => C.Lc (e idx).val + C.Lp (e idx).val u_j * β
    Rx := fun idx => C.Rx (e idx).val
    Rp := fun i t => C.Rp (e i).val (e t).val
    Rc := fun idx => C.Rc (e idx).val + C.Rp (e idx).val u_j * β
    Ox := 0
    Op := fun _ => 0
    Oc := 0
    hLp := fun i t hit => C.hLp (e i).val (e t).val (Fin.le_def.mp (e.le_iff_le.mpr hit))
    hRp := fun i t hit => C.hRp (e i).val (e t).val (Fin.le_def.mp (e.le_iff_le.mpr hit)) }

lemma forestJCircuit_isSparseDAG1 {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1) (j : Fin U.card) (β : F2) :
    IsSparseDAG1 (forestJCircuit C U j β) := by
  intro idx
  let e := (forestJ C U j).orderIsoOfFin rfl
  have hvU : (e idx).val ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (e idx).2).1).2
  have hle : (parentSet (forestJCircuit C U j β) idx).card ≤ (parentSet C (e idx).val).card :=
    Finset.card_le_card_of_injOn (fun t => (e t).val)
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
      (fun t₁ _ t₂ _ h => e.injective (Subtype.ext h))
  exact le_trans hle (hU _ hvU)

lemma forestJCircuit_evalGate {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1)
    (j : Fin U.card) (β : F2) (x : V)
    (huj : C.evalGate x ((U.orderIsoOfFin rfl) j).val = β) :
    let e := (forestJ C U j).orderIsoOfFin rfl
    ∀ (k : ℕ) (hk : k < (forestJ C U j).card),
      (forestJCircuit C U j β).evalGate x ⟨k, hk⟩ = C.evalGate x (e ⟨k, hk⟩).val := by
  classical
  intro e k
  let u_j : Fin s := ((U.orderIsoOfFin rfl) j).val
  have hu_not_fj : u_j ∉ forestJ C U j := fun hm =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 ((U.orderIsoOfFin rfl) j).2
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let idx : Fin (forestJ C U j).card := ⟨k, hk⟩
    let v : Fin s := (e idx).val
    have hvU : v ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (e idx).2).1).2
    have hvj : uAncestor C U v = some j := (Finset.mem_filter.mp (e idx).2).2
    have hpar_mem : ∀ p ∈ parentSet C v, p = u_j ∨ p ∈ forestJ C U j := fun p hp => by
      have hanc := uAncestor_parent_eq C U hU hvU hp
      rw [hvj] at hanc
      by_cases hpU : p ∈ U
      · left
        rw [uAncestor_of_mem C U hpU] at hanc
        have hjeq := Option.some.inj hanc
        have : ((U.orderIsoOfFin rfl) j).val = p := by
          rw [hjeq, OrderIso.apply_symm_apply]
        exact this.symm
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpU⟩, hanc.symm⟩
    rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq,
      AndXorCircuit.evalL, AndXorCircuit.evalL, AndXorCircuit.evalR, AndXorCircuit.evalR]
    have hL : (∑ t : Fin (forestJ C U j).card, (forestJCircuit C U j β).Lp idx t *
          (forestJCircuit C U j β).evalGate x t) + C.Lp v u_j * β =
        ∑ p : Fin s, C.Lp v p * C.evalGate x p := by
      have hsub : (∑ p : Fin s, C.Lp v p * C.evalGate x p) =
          ∑ p ∈ insert u_j (forestJ C U j), C.Lp v p * C.evalGate x p := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp_not => ?_
        have h0 : C.Lp v p = 0 := by
          by_contra hne
          rcases hpar_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, Or.inl hne⟩) with rfl | hmem
          · exact hp_not (Finset.mem_insert_self _ _)
          · exact hp_not (Finset.mem_insert_of_mem hmem)
        rw [h0, zero_mul]
      rw [hsub, Finset.sum_insert hu_not_fj, huj, add_comm]
      congr 1
      refine Finset.sum_bij (fun t _ => (e t).val) (fun t _ => (e t).2)
        (fun t₁ _ t₂ _ h => e.injective (Subtype.ext h))
        (fun p hp => ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩) fun t _ => ?_
      change C.Lp v (e t).val * (forestJCircuit C U j β).evalGate x t = C.Lp v (e t).val * C.evalGate x (e t).val
      by_cases hne : C.Lp v (e t).val = 0
      · rw [hne, zero_mul, zero_mul]
      · have hlt_v : (e t).val.val < v.val := mem_parentSet_lt C
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hne⟩)
        have hlt_t : t.val < k := Fin.lt_def.mp (e.lt_iff_lt.mp hlt_v)
        rw [ih t.val hlt_t t.isLt]
    have hR : (∑ t : Fin (forestJ C U j).card, (forestJCircuit C U j β).Rp idx t *
          (forestJCircuit C U j β).evalGate x t) + C.Rp v u_j * β =
        ∑ p : Fin s, C.Rp v p * C.evalGate x p := by
      have hsub : (∑ p : Fin s, C.Rp v p * C.evalGate x p) =
          ∑ p ∈ insert u_j (forestJ C U j), C.Rp v p * C.evalGate x p := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp_not => ?_
        have h0 : C.Rp v p = 0 := by
          by_contra hne
          rcases hpar_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, Or.inr hne⟩) with rfl | hmem
          · exact hp_not (Finset.mem_insert_self _ _)
          · exact hp_not (Finset.mem_insert_of_mem hmem)
        rw [h0, zero_mul]
      rw [hsub, Finset.sum_insert hu_not_fj, huj, add_comm]
      congr 1
      refine Finset.sum_bij (fun t _ => (e t).val) (fun t _ => (e t).2)
        (fun t₁ _ t₂ _ h => e.injective (Subtype.ext h))
        (fun p hp => ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩) fun t _ => ?_
      change C.Rp v (e t).val * (forestJCircuit C U j β).evalGate x t = C.Rp v (e t).val * C.evalGate x (e t).val
      by_cases hne : C.Rp v (e t).val = 0
      · rw [hne, zero_mul, zero_mul]
      · have hlt_v : (e t).val.val < v.val := mem_parentSet_lt C
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hne⟩)
        have hlt_t : t.val < k := Fin.lt_def.mp (e.lt_iff_lt.mp hlt_v)
        rw [ih t.val hlt_t t.isLt]
    change (C.Lx v x + (∑ t : Fin (forestJ C U j).card, (forestJCircuit C U j β).Lp idx t *
          (forestJCircuit C U j β).evalGate x t) + (C.Lc v + C.Lp v u_j * β)) *
        (C.Rx v x + (∑ t : Fin (forestJ C U j).card, (forestJCircuit C U j β).Rp idx t *
          (forestJCircuit C U j β).evalGate x t) + (C.Rc v + C.Rp v u_j * β)) = _
    rw [← hL, ← hR]; ring

/-- Decoupled specialized value of gate `p : Fin s` under `U`-assignment `b : Fin U.card → F2`. -/
private noncomputable def decoupledSpecVal {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) (b : Fin U.card → F2) (x : V) (p : Fin s) : F2 :=
  if hpU : p ∈ U then b ((U.orderIsoOfFin rfl).symm ⟨p, hpU⟩)
  else if hp0 : p ∈ forest0 C U then
    (forest0Circuit C U).evalGate x ((forest0 C U).orderIsoOfFin rfl |>.symm ⟨p, hp0⟩)
  else match uAncestor C U p with
    | none => 0
    | some j =>
      if hpj : p ∈ forestJ C U j then
        (forestJCircuit C U j (b j)).evalGate x ((forestJ C U j).orderIsoOfFin rfl |>.symm ⟨p, hpj⟩)
      else 0

private noncomputable def decoupledUSpec {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) (x : V) (j : Fin U.card) (b : Fin U.card → F2) : F2 :=
  let u := ((U.orderIsoOfFin rfl) j).val
  (C.Lx u x + (∑ p : Fin s, C.Lp u p * decoupledSpecVal C U b x p) + C.Lc u) *
  (C.Rx u x + (∑ p : Fin s, C.Rp u p * decoupledSpecVal C U b x p) + C.Rc u)

private noncomputable def decoupledOutSpec {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s)) (x : V) (b : Fin U.card → F2) : F2 :=
  C.Ox x + (∑ p : Fin s, C.Op p * decoupledSpecVal C U b x p) + C.Oc

private lemma decoupledSpecVal_agree_lt {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1)
    (x : V) (b : Fin U.card → F2) (j : Fin U.card)
    (hagree : ∀ i : Fin U.card, i.val < j.val → C.evalGate x ((U.orderIsoOfFin rfl) i).val = b i)
    (p : Fin s) (hplt : p.val < ((U.orderIsoOfFin rfl) j).val.val) :
    decoupledSpecVal C U b x p = C.evalGate x p := by
  unfold decoupledSpecVal
  let uIdx := U.orderIsoOfFin rfl
  let e0 := (forest0 C U).orderIsoOfFin rfl
  by_cases hpU : p ∈ U
  · rw [dif_pos hpU]
    let i := uIdx.symm ⟨p, hpU⟩
    have hi_eq : (uIdx i).val = p := by simp [i]
    have hilt : i.val < j.val := by
      have hlt' : uIdx i < uIdx j := by show (uIdx i).val < (uIdx j).val; rw [hi_eq]; exact hplt
      exact Fin.lt_def.mp (uIdx.lt_iff_lt.mp hlt')
    change b i = C.evalGate x p
    rw [← hagree i hilt, hi_eq]
  · rw [dif_neg hpU]
    by_cases hp0 : p ∈ forest0 C U
    · rw [dif_pos hp0]
      have hev := forest0Circuit_evalGate C U hU x (e0.symm ⟨p, hp0⟩).val (e0.symm ⟨p, hp0⟩).isLt
      simp only [Fin.eta] at hev
      change (forest0Circuit C U).evalGate x (e0.symm ⟨p, hp0⟩) = C.evalGate x p
      rw [hev]; simp [e0]
    · rw [dif_neg hp0]
      cases hanc : uAncestor C U p with
      | none =>
        exfalso
        exact hp0 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpU⟩, hanc⟩)
      | some i =>
        dsimp only
        have hpi : p ∈ forestJ C U i :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpU⟩, hanc⟩
        rw [dif_pos hpi]
        have hui_lt_p : (uIdx i).val.val < p.val := forestJ_gt_uIdx C U p.val p.isLt i hpi
        have hilt : i.val < j.val := by
          have hlt' : uIdx i < uIdx j := by
            show (uIdx i).val < (uIdx j).val
            exact lt_trans hui_lt_p hplt
          exact Fin.lt_def.mp (uIdx.lt_iff_lt.mp hlt')
        let ei := (forestJ C U i).orderIsoOfFin rfl
        have hev := forestJCircuit_evalGate C U hU i (b i) x (hagree i hilt)
          (ei.symm ⟨p, hpi⟩).val (ei.symm ⟨p, hpi⟩).isLt
        simp only [Fin.eta] at hev
        change (forestJCircuit C U i (b i)).evalGate x (ei.symm ⟨p, hpi⟩) = C.evalGate x p
        rw [hev]; simp [ei]

private lemma decoupledSpecVal_agree_all {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1)
    (x : V) (p : Fin s) :
    decoupledSpecVal C U (fun j => C.evalGate x ((U.orderIsoOfFin rfl) j).val) x p = C.evalGate x p := by
  unfold decoupledSpecVal
  let e0 := (forest0 C U).orderIsoOfFin rfl
  by_cases hpU : p ∈ U
  · rw [dif_pos hpU]; simp
  · rw [dif_neg hpU]
    by_cases hp0 : p ∈ forest0 C U
    · rw [dif_pos hp0]
      have hev := forest0Circuit_evalGate C U hU x (e0.symm ⟨p, hp0⟩).val (e0.symm ⟨p, hp0⟩).isLt
      simp only [Fin.eta] at hev
      change (forest0Circuit C U).evalGate x (e0.symm ⟨p, hp0⟩) = C.evalGate x p
      rw [hev]; simp [e0]
    · rw [dif_neg hp0]
      cases hanc : uAncestor C U p with
      | none =>
        exfalso
        exact hp0 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpU⟩, hanc⟩)
      | some i =>
        dsimp only
        have hpi : p ∈ forestJ C U i :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpU⟩, hanc⟩
        rw [dif_pos hpi]
        let ei := (forestJ C U i).orderIsoOfFin rfl
        have hev := forestJCircuit_evalGate C U hU i (C.evalGate x ((U.orderIsoOfFin rfl) i).val) x rfl
          (ei.symm ⟨p, hpi⟩).val (ei.symm ⟨p, hpi⟩).isLt
        simp only [Fin.eta] at hev
        change (forestJCircuit C U i (C.evalGate x ((U.orderIsoOfFin rfl) i).val)).evalGate x
          (ei.symm ⟨p, hpi⟩) = C.evalGate x p
        rw [hev]; simp [ei]

private lemma decoupled_k_multiparent_expansion {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1) (x : V) :
    C.eval x =
      ∑ b : Fin U.card → F2,
        (∏ j : Fin U.card, (decoupledUSpec C U x j b + b j + 1)) * decoupledOutSpec C U x b := by
  refine decoupled_eval_expansion_of_causal (fun j => C.evalGate x ((U.orderIsoOfFin rfl) j).val)
    (decoupledUSpec C U x) (C.eval x) (decoupledOutSpec C U x) (fun b j hagree => ?_) ?_
  · unfold decoupledUSpec
    rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
    have hL : (∑ p : Fin s, C.Lp ((U.orderIsoOfFin rfl) j).val p * decoupledSpecVal C U b x p) =
        ∑ p : Fin s, C.Lp ((U.orderIsoOfFin rfl) j).val p * C.evalGate x p :=
      Finset.sum_congr rfl fun p _ => by
        by_cases hlt : p.val < ((U.orderIsoOfFin rfl) j).val.val
        · rw [decoupledSpecVal_agree_lt C U hU x b j hagree p hlt]
        · rw [C.hLp _ p (Nat.le_of_not_lt hlt), zero_mul, zero_mul]
    have hR : (∑ p : Fin s, C.Rp ((U.orderIsoOfFin rfl) j).val p * decoupledSpecVal C U b x p) =
        ∑ p : Fin s, C.Rp ((U.orderIsoOfFin rfl) j).val p * C.evalGate x p :=
      Finset.sum_congr rfl fun p _ => by
        by_cases hlt : p.val < ((U.orderIsoOfFin rfl) j).val.val
        · rw [decoupledSpecVal_agree_lt C U hU x b j hagree p hlt]
        · rw [C.hRp _ p (Nat.le_of_not_lt hlt), zero_mul, zero_mul]
    dsimp only
    rw [hL, hR]
  · unfold decoupledOutSpec AndXorCircuit.eval
    simp_rw [decoupledSpecVal_agree_all C U hU x]

private lemma decoupled_k_multiparent_deg_bound {V : Type u} [AddCommGroup V] [Module F2 V]
    {s d : ℕ} (C : AndXorCircuit V s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1)
    (a : V) (W : Submodule F2 V)
    (hspec_deg : ∀ (b : Fin U.card → F2) (p : Fin s),
      IsSumOfAffineProducts (d + 1) (fun w : W => decoupledSpecVal C U b (a + w.val) p)) :
    IsSumOfAffineProducts ((2 * U.card + 1) * (d + 1)) (fun w : W => C.eval (a + w.val)) := by
  have hfun : (fun w : W => C.eval (a + w.val)) =
      fun w : W => ∑ b : Fin U.card → F2,
        (∏ j : Fin U.card, (decoupledUSpec C U (a + w.val) j b + b j + 1)) *
        decoupledOutSpec C U (a + w.val) b :=
    funext fun w => decoupled_k_multiparent_expansion C U hU (a + w.val)
  rw [hfun]
  refine IsSumOfAffineProducts.finset_sum Finset.univ _ fun b _ => ?_
  have hU_deg : ∀ j : Fin U.card, IsSumOfAffineProducts (2 * (d + 1))
      (fun w : W => decoupledUSpec C U (a + w.val) j b + b j + 1) := fun j => by
    let u := ((U.orderIsoOfFin rfl) j).val
    have hL : IsSumOfAffineProducts (d + 1)
        (fun w : W => C.Lx u (a + w.val) + (∑ p : Fin s, C.Lp u p * decoupledSpecVal C U b (a + w.val) p) + C.Lc u) := by
      have hf : (fun w : W => C.Lx u (a + w.val) + (∑ p : Fin s, C.Lp u p * decoupledSpecVal C U b (a + w.val) p) + C.Lc u) =
          fun w : W => ((C.Lx u).comp W.subtype w + (C.Lx u a + C.Lc u)) +
            ∑ p : Fin s, C.Lp u p * decoupledSpecVal C U b (a + w.val) p := funext fun w => by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
      rw [hf]
      exact (IsSumOfAffineProducts.of_affine (by omega) _ _).add
        (IsSumOfAffineProducts.finset_sum Finset.univ _ fun p _ => (hspec_deg b p).smul_const _)
    have hR : IsSumOfAffineProducts (d + 1)
        (fun w : W => C.Rx u (a + w.val) + (∑ p : Fin s, C.Rp u p * decoupledSpecVal C U b (a + w.val) p) + C.Rc u) := by
      have hf : (fun w : W => C.Rx u (a + w.val) + (∑ p : Fin s, C.Rp u p * decoupledSpecVal C U b (a + w.val) p) + C.Rc u) =
          fun w : W => ((C.Rx u).comp W.subtype w + (C.Rx u a + C.Rc u)) +
            ∑ p : Fin s, C.Rp u p * decoupledSpecVal C U b (a + w.val) p := funext fun w => by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
      rw [hf]
      exact (IsSumOfAffineProducts.of_affine (by omega) _ _).add
        (IsSumOfAffineProducts.finset_sum Finset.univ _ fun p _ => (hspec_deg b p).smul_const _)
    have hprod := (hL.mul hR).mono (by omega : (d + 1) + (d + 1) ≤ 2 * (d + 1))
    exact isSumOfAffineProducts_congr (hprod.add (IsSumOfAffineProducts.of_const _ (b j + 1)))
      fun w => by unfold decoupledUSpec; dsimp only [u]; ring
  have hprod_all : IsSumOfAffineProducts (U.card * (2 * (d + 1)))
      (fun w : W => ∏ j : Fin U.card, (decoupledUSpec C U (a + w.val) j b + b j + 1)) := by
    have hp := isSumOfAffineProducts_finset_prod (W := W) (Finset.univ : Finset (Fin U.card))
      (fun _ => 2 * (d + 1)) (fun j (w : W) => decoupledUSpec C U (a + w.val) j b + b j + 1)
      (fun j _ => hU_deg j)
    exact hp.mono (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]))
  have hOut : IsSumOfAffineProducts (d + 1) (fun w : W => decoupledOutSpec C U (a + w.val) b) := by
    have hf : (fun w : W => decoupledOutSpec C U (a + w.val) b) =
        fun w : W => ((C.Ox.comp W.subtype) w + (C.Ox a + C.Oc)) +
          ∑ p : Fin s, C.Op p * decoupledSpecVal C U b (a + w.val) p := funext fun w => by
      unfold decoupledOutSpec; simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
    rw [hf]
    exact (IsSumOfAffineProducts.of_affine (by omega) _ _).add
      (IsSumOfAffineProducts.finset_sum Finset.univ _ fun p _ => (hspec_deg b p).smul_const _)
  exact (hprod_all.mul hOut).mono (le_of_eq (by ring))

/-- **HEADLINE THEOREM 2 (`decoupled_k_multiparent_dag_degCodim`):**
For EVERY arbitrary-arity (`r = ∞`), arbitrary-fan-out (`B = ∞`), arbitrary-depth (`D = ∞`)
`AndXorCircuit V s`, ANY subset `U : Finset (Fin s)` covering all multi-parent gates `V_{≥2}(C)`
(`∀ v ∉ U, |parentSet C v| ≤ 1`), and EVERY `d ≥ 1`:
  **`affDegCodim C.eval ((2 * U.card + 1) * (d + 1) + 1) ≤ (2 * (s - U.card) - (forest0 C U).card) / (d + 1) ≤ 2 * (s - U.card) / (d + 1)`**! -/
theorem decoupled_k_multiparent_dag_degCodim {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s d : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1) :
    affDegCodim C.eval ((2 * U.card + 1) * (d + 1) + 1) ≤
      (2 * (s - U.card) - (forest0 C U).card) / (d + 1) ∧
    affDegCodim C.eval ((2 * U.card + 1) * (d + 1) + 1) ≤
      2 * (s - U.card) / (d + 1) := by
  let c0 : Σ m : ℕ, AndXorCircuit V m := ⟨(forest0 C U).card, forest0Circuit C U⟩
  let cj : Fin U.card → F2 → Σ m : ℕ, AndXorCircuit V m :=
    fun j β => ⟨(forestJ C U j).card, forestJCircuit C U j β⟩
  let allCs : List (Σ m : ℕ, AndXorCircuit V m) :=
    c0 :: (List.finRange U.card).flatMap (fun j => [cj j 0, cj j 1])
  have hall_sp : ∀ p ∈ allCs, IsSparseDAG1 p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact forest0Circuit_isSparseDAG1 C U hU
    · rcases List.mem_flatMap.mp htl with ⟨j, _, hpair⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl <;> exact forestJCircuit_isSparseDAG1 C U hU j _
  obtain ⟨a, W, c, hdim, hc_sum, hdeg_all⟩ := sequential_sparseDAG1_restrict hd allCs hall_sp
  have hsum_flat : (((List.finRange U.card).flatMap fun j => [cj j 0, cj j 1]).map
      fun p => p.1 / (d + 1)).sum =
      ∑ j : Fin U.card, ((forestJ C U j).card / (d + 1) + (forestJ C U j).card / (d + 1)) := by
    have hlist : ∀ l : List (Fin U.card),
        ((l.flatMap fun j => [cj j 0, cj j 1]).map fun p => p.1 / (d + 1)).sum =
        (l.map fun j => (forestJ C U j).card / (d + 1) + (forestJ C U j).card / (d + 1)).sum := by
      intro l; induction l with
      | nil => rfl
      | cons x t ih => simp [cj, ih]; omega
    rw [hlist, ← Fin.sum_univ_def]
  have hc_le : c ≤ (2 * (s - U.card) - (forest0 C U).card) / (d + 1) := by
    have hpart := forest0_add_sum_forestJ_card C U
    have h2sum : (forest0 C U).card + ∑ j : Fin U.card, ((forestJ C U j).card + (forestJ C U j).card) =
        2 * (s - U.card) - (forest0 C U).card := by
      rw [Finset.sum_add_distrib]; omega
    have hstep1 : c ≤ (forest0 C U).card / (d + 1) +
        ∑ j : Fin U.card, ((forestJ C U j).card / (d + 1) + (forestJ C U j).card / (d + 1)) := by
      simpa [allCs, c0, hsum_flat] using hc_sum
    have hdiv_add : ∀ x y : ℕ, x / (d + 1) + y / (d + 1) ≤ (x + y) / (d + 1) := fun x y => by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < d + 1), add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self x (d + 1)) (Nat.div_mul_le_self y (d + 1))
    have hstep2 : (∑ j : Fin U.card, ((forestJ C U j).card / (d + 1) + (forestJ C U j).card / (d + 1))) ≤
        (∑ j : Fin U.card, ((forestJ C U j).card + (forestJ C U j).card)) / (d + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs := sum_div_le_div_sum (Finset.univ : Finset (Fin U.card)) (fun j => (forestJ C U j).card) (d + 1)
      exact le_trans (Nat.add_le_add hs hs) (hdiv_add _ _)
    calc c ≤ (forest0 C U).card / (d + 1) +
          (∑ j : Fin U.card, ((forestJ C U j).card + (forestJ C U j).card)) / (d + 1) :=
          le_trans hstep1 (Nat.add_le_add_left hstep2 _)
      _ ≤ ((forest0 C U).card + ∑ j : Fin U.card, ((forestJ C U j).card + (forestJ C U j).card)) / (d + 1) :=
          hdiv_add _ _
      _ = (2 * (s - U.card) - (forest0 C U).card) / (d + 1) := by rw [h2sum]
  have hspec_deg : ∀ (b : Fin U.card → F2) (p : Fin s),
      IsSumOfAffineProducts (d + 1) (fun w : W => decoupledSpecVal C U b (a + w.val) p) := by
    intro b p
    unfold decoupledSpecVal
    by_cases hpU : p ∈ U
    · simp only [dif_pos hpU]
      exact IsSumOfAffineProducts.of_const _ _
    · simp only [dif_neg hpU]
      by_cases hp0 : p ∈ forest0 C U
      · simp only [dif_pos hp0]
        exact hdeg_all c0 (List.mem_cons_self ..) _
      · simp only [dif_neg hp0]
        cases hanc : uAncestor C U p with
        | none => exact IsSumOfAffineProducts.of_const _ 0
        | some j =>
          by_cases hpj : p ∈ forestJ C U j
          · simp only [dif_pos hpj]
            have hmem_cj : cj j (b j) ∈ allCs := by
              refine List.mem_cons_of_mem c0 (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
              rcases f2_eq_zero_or_one (b j) with hb | hb <;> simp [hb]
            exact hdeg_all (cj j (b j)) hmem_cj _
          · simp only [dif_neg hpj]
            exact IsSumOfAffineProducts.of_const _ 0
  have hout_deg := decoupled_k_multiparent_deg_bound C U hU a W hspec_deg
  have hmain : affDegCodim C.eval ((2 * U.card + 1) * (d + 1) + 1) ≤
      (2 * (s - U.card) - (forest0 C U).card) / (d + 1) :=
    le_trans (affDegCodim_le_of_has ⟨a, W, hdim, by rw [Nat.add_sub_cancel]; exact hout_deg⟩) hc_le
  exact ⟨hmain, le_trans hmain (Nat.div_le_div_right (Nat.sub_le _ _))⟩

/-- **COROLLARY 2A (`decoupled_k_multiparent_elemSymm_omega_n2_div_k`):**
Polynomial superlinear **`Ω(n² / (k + 1))`** lower bound on `elemSymm n (2 * m)` for EVERY
arbitrary-arity (`r = ∞`), arbitrary-fan-out (`B = ∞`), arbitrary-depth (`D = ∞`) circuit
with `k := U.card` multi-parent gates (`2 * (2 * k + 1) ≤ 2 * m - 1`):
  **`(n - 2 * m) * ((2 * m - 1) / (2 * k + 1)) ≤ 4 * (s - k)`**
(completely shattering Module 34's `r = O(1)` arity restriction and upgrading `√(log n / log log n)`
to polynomial **`Ω(n^{1 + ε})`** for all `k ≤ n^{1 - ε}`!). -/
theorem decoupled_k_multiparent_elemSymm_omega_n2_div_k {n m s : ℕ}
    (hm : 1 ≤ m) (hle : 2 * m ≤ n)
    (C : AndXorCircuit (Fin n → F2) s) (U : Finset (Fin s))
    (hU : ∀ v : Fin s, v ∉ U → (parentSet C v).card ≤ 1)
    (hk_small : 2 * (2 * U.card + 1) ≤ 2 * m - 1)
    (hcomp : ∀ x : Fin n → F2, C.eval x = elemSymm n (2 * m) x) :
    (n - 2 * m) * ((2 * m - 1) / (2 * U.card + 1)) ≤ 4 * (s - U.card) := by
  set B := 2 * U.card + 1
  have hB_pos : 1 ≤ B := by omega
  set q := (2 * m - 1) / B
  have hq_ge2 : 2 ≤ q := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < B)]
    omega
  set d := q - 1
  have hd1 : 1 ≤ d := by omega
  have hd_add : d + 1 = q := by omega
  have hdeg_le : B * q + 1 ≤ 2 * m := by
    have hmul : q * B ≤ 2 * m - 1 := Nat.div_mul_le_self (2 * m - 1) B
    rw [mul_comm] at hmul; omega
  have hpf := elemSymm_even_affDegCodim_ge_half_sub hm hle
  have hcod_eq : affDegCodim C.eval (2 * m) = affDegCodim (elemSymm n (2 * m)) (2 * m) := by
    rw [funext hcomp]
  have hanti : affDegCodim C.eval (2 * m) ≤ affDegCodim C.eval (B * q + 1) :=
    affDegCodim_anti C.eval hdeg_le
  have hub := (decoupled_k_multiparent_dag_degCodim hd1 C U hU).2
  rw [hd_add] at hub
  have h1 : n - 2 * m ≤ 2 * (2 * (s - U.card) / q) := by
    rw [← hcod_eq] at hpf; change affDegCodim C.eval (B * q + 1) ≤ _ at hub; omega
  have hdiv := Nat.div_mul_le_self (2 * (s - U.card)) q
  nlinarith

/-! ### Hybrid `H_lin + U` Unification -/

/-- Helper: linearize the first `h ≤ s` gates of `C : AndXorCircuit V s` on a subspace `W ≤ V`
of codimension `≤ h`, returning a reduced circuit `C' : AndXorCircuit W (s - h)` on the remaining
`s - h` gates with identical evaluation on `W` and parents restricted to `{h, ..., s - 1}`. -/
lemma linearize_prefix_reduce_circuit {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s h : ℕ} (hh : h ≤ s) (C : AndXorCircuit V s) :
    ∃ (W : Submodule F2 V) (C' : AndXorCircuit W (s - h)),
      Module.finrank F2 V ≤ Module.finrank F2 W + h ∧
      (∀ w : W, C'.eval w = C.eval w.val) ∧
      (∀ i j : Fin (s - h),
        C'.Lp i j = C.Lp ⟨h + i.val, by omega⟩ ⟨h + j.val, by omega⟩ ∧
        C'.Rp i j = C.Rp ⟨h + i.val, by omega⟩ ⟨h + j.val, by omega⟩) := by
  classical
  -- Use `two_point_affine_restriction` at `a = b = 0`!
  obtain ⟨W, _, hdim, haff_raw⟩ := C.two_point_affine_restriction h hh 0 0
  let Ag : Fin s → (W →ₗ[F2] F2) := fun g =>
    if hg : g.val < h then (haff_raw g hg).choose else 0
  let cg : Fin s → F2 := fun g =>
    if hg : g.val < h then (haff_raw g hg).choose_spec.choose else 0
  have hAff : ∀ g : Fin s, g.val < h → ∀ w : W, C.evalGate w.val g = Ag g w + cg g := fun g hg w => by
    dsimp only [Ag, cg]; rw [dif_pos hg, dif_pos hg]
    simpa [zero_add] using (haff_raw g hg).choose_spec.choose_spec w
  let liftIdx : Fin (s - h) → Fin s := fun i => ⟨h + i.val, by omega⟩
  let prefSet : Finset (Fin s) := Finset.univ.filter fun g : Fin s => g.val < h
  let C' : AndXorCircuit W (s - h) :=
    { Lx := fun i => (C.Lx (liftIdx i)).comp W.subtype + ∑ g ∈ prefSet, C.Lp (liftIdx i) g • Ag g
      Lp := fun i j => C.Lp (liftIdx i) (liftIdx j)
      Lc := fun i => C.Lc (liftIdx i) + ∑ g ∈ prefSet, C.Lp (liftIdx i) g * cg g
      Rx := fun i => (C.Rx (liftIdx i)).comp W.subtype + ∑ g ∈ prefSet, C.Rp (liftIdx i) g • Ag g
      Rp := fun i j => C.Rp (liftIdx i) (liftIdx j)
      Rc := fun i => C.Rc (liftIdx i) + ∑ g ∈ prefSet, C.Rp (liftIdx i) g * cg g
      Ox := C.Ox.comp W.subtype + ∑ g ∈ prefSet, C.Op g • Ag g
      Op := fun i => C.Op (liftIdx i)
      Oc := C.Oc + ∑ g ∈ prefSet, C.Op g * cg g
      hLp := fun i j hij => C.hLp (liftIdx i) (liftIdx j) (by dsimp only [liftIdx]; omega)
      hRp := fun i j hij => C.hRp (liftIdx i) (liftIdx j) (by dsimp only [liftIdx]; omega) }
  have hgate_eq : ∀ (w : W) (k : ℕ) (hk : k < s - h),
      C'.evalGate w ⟨k, hk⟩ = C.evalGate w.val (liftIdx ⟨k, hk⟩) := by
    intro w k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let i : Fin (s - h) := ⟨k, hk⟩
      rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq,
        AndXorCircuit.evalL, AndXorCircuit.evalL, AndXorCircuit.evalR, AndXorCircuit.evalR]
      have hsplit_sum : ∀ (coef : Fin s → F2),
          (∑ g ∈ prefSet, coef g * (Ag g w + cg g)) +
          (∑ j : Fin (s - h), coef (liftIdx j) * C.evalGate w.val (liftIdx j)) =
          ∑ g : Fin s, coef g * C.evalGate w.val g := by
        intro coef
        have h1 : (∑ g ∈ prefSet, coef g * (Ag g w + cg g)) =
            ∑ g ∈ prefSet, coef g * C.evalGate w.val g :=
          Finset.sum_congr rfl fun g hg => by rw [hAff g (Finset.mem_filter.mp hg).2 w]
        have h2 : (∑ j : Fin (s - h), coef (liftIdx j) * C.evalGate w.val (liftIdx j)) =
            ∑ g ∈ Finset.univ \ prefSet, coef g * C.evalGate w.val g :=
          Finset.sum_bij (fun j _ => liftIdx j)
            (fun j _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [prefSet, liftIdx]⟩)
            (fun j₁ _ j₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp only [liftIdx] at this; omega))
            (fun g hg => ⟨⟨g.val - h, by
                have hge : h ≤ g.val := by
                  have := (Finset.mem_sdiff.mp hg).2; simp [prefSet] at this; exact this
                omega⟩, Finset.mem_univ _, Fin.ext (by
                have hge : h ≤ g.val := by
                  have := (Finset.mem_sdiff.mp hg).2; simp [prefSet] at this; exact this
                dsimp only [liftIdx]; omega)⟩)
            (fun _ _ => rfl)
        rw [h1, h2, ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ prefSet)]
      have hLsum : (∑ j : Fin (s - h), C'.Lp i j * C'.evalGate w j) =
          ∑ j : Fin (s - h), C.Lp (liftIdx i) (liftIdx j) * C.evalGate w.val (liftIdx j) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : j.val < k
          · exact congrArg (C.Lp (liftIdx i) (liftIdx j) * ·) (ih j.val hj j.isLt)
          · have h0 : C.Lp (liftIdx i) (liftIdx j) = 0 := C.hLp _ _ (by dsimp only [liftIdx, i]; omega)
            change C.Lp (liftIdx i) (liftIdx j) * _ = _
            rw [h0, zero_mul, zero_mul]
      have hRsum : (∑ j : Fin (s - h), C'.Rp i j * C'.evalGate w j) =
          ∑ j : Fin (s - h), C.Rp (liftIdx i) (liftIdx j) * C.evalGate w.val (liftIdx j) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : j.val < k
          · exact congrArg (C.Rp (liftIdx i) (liftIdx j) * ·) (ih j.val hj j.isLt)
          · have h0 : C.Rp (liftIdx i) (liftIdx j) = 0 := C.hRp _ _ (by dsimp only [liftIdx, i]; omega)
            change C.Rp (liftIdx i) (liftIdx j) * _ = _
            rw [h0, zero_mul, zero_mul]
      rw [hLsum, hRsum]
      have hLeq : C'.Lx i w + (∑ j : Fin (s - h), C.Lp (liftIdx i) (liftIdx j) * C.evalGate w.val (liftIdx j)) + C'.Lc i =
          C.Lx (liftIdx i) w.val + (∑ g : Fin s, C.Lp (liftIdx i) g * C.evalGate w.val g) + C.Lc (liftIdx i) := by
        simp only [C', LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        have hsp := hsplit_sum (C.Lp (liftIdx i))
        simp_rw [mul_add, Finset.sum_add_distrib] at hsp
        linear_combination hsp
      have hReq : C'.Rx i w + (∑ j : Fin (s - h), C.Rp (liftIdx i) (liftIdx j) * C.evalGate w.val (liftIdx j)) + C'.Rc i =
          C.Rx (liftIdx i) w.val + (∑ g : Fin s, C.Rp (liftIdx i) g * C.evalGate w.val g) + C.Rc (liftIdx i) := by
        simp only [C', LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        have hsp := hsplit_sum (C.Rp (liftIdx i))
        simp_rw [mul_add, Finset.sum_add_distrib] at hsp
        linear_combination hsp
      rw [hLeq, hReq]
  refine ⟨W, C', hdim, fun w => ?_, fun i j => ⟨rfl, rfl⟩⟩
  unfold AndXorCircuit.eval
  have hOsum : (∑ j : Fin (s - h), C'.Op j * C'.evalGate w j) =
      ∑ j : Fin (s - h), C.Op (liftIdx j) * C.evalGate w.val (liftIdx j) :=
    Finset.sum_congr rfl fun j _ => congrArg (C.Op (liftIdx j) * ·) (hgate_eq w j.val j.isLt)
  rw [hOsum]
  simp only [C', LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have h1 : (∑ g ∈ prefSet, C.Op g * Ag g w) + (∑ g ∈ prefSet, C.Op g * cg g) =
      ∑ g ∈ prefSet, C.Op g * C.evalGate w.val g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g hg => by rw [hAff g (Finset.mem_filter.mp hg).2 w]; ring
  have h2 : (∑ j : Fin (s - h), C.Op (liftIdx j) * C.evalGate w.val (liftIdx j)) =
      ∑ g ∈ Finset.univ \ prefSet, C.Op g * C.evalGate w.val g :=
    Finset.sum_bij (fun j _ => liftIdx j)
      (fun j _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [prefSet, liftIdx]⟩)
      (fun j₁ _ j₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp only [liftIdx] at this; omega))
      (fun g hg => ⟨⟨g.val - h, by
          have hge : h ≤ g.val := by
            have := (Finset.mem_sdiff.mp hg).2; simp [prefSet] at this; exact this
          omega⟩, Finset.mem_univ _, Fin.ext (by
          have hge : h ≤ g.val := by
            have := (Finset.mem_sdiff.mp hg).2; simp [prefSet] at this; exact this
          dsimp only [liftIdx]; omega)⟩)
      (fun _ _ => rfl)
  have htot : (∑ g : Fin s, C.Op g * C.evalGate w.val g) =
      (∑ g ∈ prefSet, C.Op g * C.evalGate w.val g) +
      (∑ g ∈ Finset.univ \ prefSet, C.Op g * C.evalGate w.val g) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ prefSet)]
  rw [h2, htot]; linear_combination h1

/-- **THEOREM 2B (Hybrid `H_lin + U` Unification — `hybrid_Hlin_U_multiparent_degCodim`):**
If `H_lin : Finset (Fin s)` is downward-closed (`h := H_lin.card`) and `U : Finset (Fin s)`
(`k := U.card`, disjoint from `H_lin`) covers every gate outside `H_lin` that has `≥ 2` parents
outside `H_lin` (`∀ v, v ∉ H_lin → v ∉ U → (parentSet C v \ H_lin).card ≤ 1`), then for every `d ≥ 1`:
  **`affDegCodim C.eval ((2 * U.card + 1) * (d + 1) + 1) ≤ H_lin.card + 2 * (s - H_lin.card - U.card) / (d + 1)`**! -/
theorem hybrid_Hlin_U_multiparent_degCodim {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s d : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (H_lin U : Finset (Fin s))
    (hH_dc : C.IsDownwardClosed H_lin) (hdisj : Disjoint H_lin U)
    (hU : ∀ v : Fin s, v ∉ H_lin → v ∉ U → (parentSet C v \ H_lin).card ≤ 1) :
    affDegCodim C.eval ((2 * U.card + 1) * (d + 1) + 1) ≤
      H_lin.card + 2 * (s - H_lin.card - U.card) / (d + 1) := by
  classical
  obtain ⟨e, he_topo, he_mem⟩ := C.exists_reindex_downwardClosed H_lin hH_dc
  let C1 : AndXorCircuit V s := C.reindex e he_topo
  set h := H_lin.card
  have hh_le_s : h ≤ s := le_trans (Finset.card_le_univ H_lin) (by simp)
  obtain ⟨W, C', hdim, heval', hLP'⟩ := linearize_prefix_reduce_circuit hh_le_s C1
  let liftIdx : Fin (s - h) → Fin s := fun i => ⟨h + i.val, by omega⟩
  let U' : Finset (Fin (s - h)) := Finset.univ.filter fun i => e.symm (liftIdx i) ∈ U
  have hU'_card : U'.card = U.card := by
    refine Finset.card_bij (fun i _ => e.symm (liftIdx i)) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ hEq => Fin.ext (by
        have h1 := congrArg (fun x => (e x).val) hEq
        simp only [Equiv.apply_symm_apply, liftIdx] at h1; omega))
      (fun u hu => ?_)
    have hu_notH : u ∉ H_lin := Finset.disjoint_right.mp hdisj hu
    have heu_ge : h ≤ (e u).val := by
      by_contra hlt; exact hu_notH ((he_mem u).mp (by omega))
    refine ⟨⟨(e u).val - h, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hl : liftIdx ⟨(e u).val - h, by omega⟩ = e u := Fin.ext (by dsimp only [liftIdx]; omega)
      rw [hl, e.symm_apply_apply]; exact hu
    · have hl : liftIdx ⟨(e u).val - h, by omega⟩ = e u := Fin.ext (by dsimp only [liftIdx]; omega)
      rw [hl, e.symm_apply_apply]
  have hU'_cov : ∀ i : Fin (s - h), i ∉ U' → (parentSet C' i).card ≤ 1 := by
    intro i hiU'
    set v : Fin s := e.symm (liftIdx i)
    have hv_notH : v ∉ H_lin := fun hvH => by
      have hlt := (he_mem v).mpr hvH
      simp only [v, Equiv.apply_symm_apply, liftIdx] at hlt; omega
    have hv_notU : v ∉ U := fun hvU => hiU' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvU⟩)
    have hle : (parentSet C' i).card ≤ (parentSet C v \ H_lin).card := by
      refine Finset.card_le_card_of_injOn (fun j => e.symm (liftIdx j)) ?_
        (fun j₁ _ j₂ _ hEq => Fin.ext (by
          have h1 := congrArg (fun x => (e x).val) hEq
          simp only [Equiv.apply_symm_apply, liftIdx] at h1; omega))
      intro j hj
      have hj_notH : e.symm (liftIdx j) ∉ H_lin := fun hjH => by
        have hlt := (he_mem (e.symm (liftIdx j))).mpr hjH
        simp only [Equiv.apply_symm_apply, liftIdx] at hlt; omega
      have hdep : C.Lp v (e.symm (liftIdx j)) ≠ 0 ∨ C.Rp v (e.symm (liftIdx j)) ≠ 0 := by
        rcases (Finset.mem_filter.mp hj).2 with hL | hR
        · rw [(hLP' i j).1] at hL; exact Or.inl hL
        · rw [(hLP' i j).2] at hR; exact Or.inr hR
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep⟩, hj_notH⟩
    exact le_trans hle (hU v hv_notH hv_notU)
  have hsub := (decoupled_k_multiparent_dag_degCodim hd C' U' hU'_cov).2
  rw [hU'_card] at hsub
  have hfn : (fun w : W => C.eval (0 + w.val)) = C'.eval := funext fun w => by
    rw [zero_add, heval' w]; exact (C.reindex_eval e he_topo w.val).symm
  exact affDegCodim_le_trans_subspace 0 W hdim (by rw [hfn]; exact hsub)

end PartB_DecoupledKMultiParentAndHybrid

/-! ============================================================================
    PART C: 10-LINE `φ ≡ 1`-IMMUNE DYNAMIC POTENTIAL FOR `StrictSparseDAG(1, 1)`
            & AM-GM FUSION (`2.1163 n - 0.6164 r_x`, MULTI-OUTPUT `3.1163 n`,
            DEPTH-2 `3.00 n`, AND BOUNDED-EDGE-DENSITY `6/(2+c) n` / `4/(3c) n`)
    ============================================================================ -/

section PartC_StrictSparseDAG11PotentialAndAMGMFusion

/-! ### C.1: Exact Integer Triple Potential `potential3 C = 2|U_{≥1}| + |U_0| + |S_act|` -/

/-- Out-degree of gate `v` into `multiParentGates C` (`U`). -/
def uOutDeg {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (v : Fin s) : ℕ :=
  ((multiParentGates C).filter fun u => v ∈ parentSet C u).card

/-- `U_{≥1}`: multi-parent gates having at least one multi-parent child. -/
def uGe1 {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) : Finset (Fin s) :=
  (multiParentGates C).filter fun u => 1 ≤ uOutDeg C u

/-- `U_0`: multi-parent gates with no multi-parent child (`V_2`-sinks). -/
def uZero {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) : Finset (Fin s) :=
  (multiParentGates C).filter fun u => uOutDeg C u = 0

/-- `S_act`: single/zero-parent gates having at least one multi-parent child. -/
def sAct {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) : Finset (Fin s) :=
  (Finset.univ \ multiParentGates C).filter fun a => 1 ≤ uOutDeg C a

/-- `actGates`: ALL gates (whether in `U` or outside `U`) having at least one multi-parent child. -/
def actGates {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) : Finset (Fin s) :=
  Finset.univ.filter fun v => 1 ≤ uOutDeg C v

/-- Exact in-degree-1 gates `S_1 := {i : |parentSet C i| = 1}`. -/
def indegOneGates {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) : Finset (Fin s) :=
  Finset.univ.filter fun i => (parentSet C i).card = 1

/-- Exact integer triple potential `3 * Φ(C) = 2 * |U_{≥1}| + |U_0| + |S_act|`. -/
def potential3 {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) : ℕ :=
  2 * (uGe1 C).card + (uZero C).card + (sAct C).card

/-- Clean structural identity `potential3 C = |U| + |actGates|`. -/
lemma potential3_eq_uGates_add_actGates {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) :
    potential3 C = (multiParentGates C).card + (actGates C).card := by
  have hU_disj : Disjoint (uGe1 C) (uZero C) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2; omega
  have hU_un : uGe1 C ∪ uZero C = multiParentGates C := by
    ext x; simp only [uGe1, uZero, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h0 : uOutDeg C x = 0
      · exact Or.inr ⟨h, h0⟩
      · exact Or.inl ⟨h, by omega⟩
  have hA_disj : Disjoint (uGe1 C) (sAct C) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  have hA_un : uGe1 C ∪ sAct C = actGates C := by
    ext x; simp only [uGe1, sAct, actGates, Finset.mem_union, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h; by_cases hU : x ∈ multiParentGates C
      · exact Or.inl ⟨hU, h⟩
      · exact Or.inr ⟨hU, h⟩
  have h1 := Finset.card_union_of_disjoint hU_disj
  have h2 := Finset.card_union_of_disjoint hA_disj
  rw [hU_un] at h1; rw [hA_un] at h2
  unfold potential3; omega

lemma mem_actGates_iff {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) (v : Fin s) :
    v ∈ actGates C ↔ ∃ u ∈ multiParentGates C, v ∈ parentSet C u := by
  simp only [actGates, uOutDeg, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_forall,
    Classical.not_not, exists_prop]

@[simp] lemma restrictAffCircuit_potential3 {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (a : V) (W : Submodule F2 V) (C : AndXorCircuit V s) :
    potential3 (restrictAffCircuit a W C) = potential3 C := rfl

/-! ### C.2: Single-Gate Affine Deletion & `φ ≡ 1`-Alias Contraction on `StrictSparseDAG(1, 1)` -/

/-- Delete an affine gate `i₀ : Fin (m + 1)` (`evalGate x i₀ = A x + c`) from `C : AndXorCircuit V (m + 1)`. -/
def deleteAffGate {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    (C : AndXorCircuit V (m + 1)) (i₀ : Fin (m + 1)) (A : V →ₗ[F2] F2) (c : F2) :
    AndXorCircuit V m where
  Lx i := C.Lx (i₀.succAbove i) + C.Lp (i₀.succAbove i) i₀ • A
  Lp i j := C.Lp (i₀.succAbove i) (i₀.succAbove j)
  Lc i := C.Lc (i₀.succAbove i) + C.Lp (i₀.succAbove i) i₀ * c
  Rx i := C.Rx (i₀.succAbove i) + C.Rp (i₀.succAbove i) i₀ • A
  Rp i j := C.Rp (i₀.succAbove i) (i₀.succAbove j)
  Rc i := C.Rc (i₀.succAbove i) + C.Rp (i₀.succAbove i) i₀ * c
  Ox := C.Ox + C.Op i₀ • A
  Op j := C.Op (i₀.succAbove j)
  Oc := C.Oc + C.Op i₀ * c
  hLp i j hij := C.hLp (i₀.succAbove i) (i₀.succAbove j)
    (Fin.le_def.mp ((Fin.succAbove_le_succAbove_iff).mpr hij))
  hRp i j hij := C.hRp (i₀.succAbove i) (i₀.succAbove j)
    (Fin.le_def.mp ((Fin.succAbove_le_succAbove_iff).mpr hij))

lemma deleteAffGate_evalGate {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    (C : AndXorCircuit V (m + 1)) (i₀ : Fin (m + 1)) (A : V →ₗ[F2] F2) (c : F2)
    (haff : ∀ x : V, C.evalGate x i₀ = A x + c) (x : V) :
    ∀ (k : ℕ) (hk : k < m),
      (deleteAffGate C i₀ A c).evalGate x ⟨k, hk⟩ = C.evalGate x (i₀.succAbove ⟨k, hk⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let i : Fin m := ⟨k, hk⟩
    change (deleteAffGate C i₀ A c).evalGate x i = C.evalGate x (i₀.succAbove i)
    rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq,
      AndXorCircuit.evalL, AndXorCircuit.evalL, AndXorCircuit.evalR, AndXorCircuit.evalR]
    have hLsum : (∑ j : Fin m, (deleteAffGate C i₀ A c).Lp i j * (deleteAffGate C i₀ A c).evalGate x j) +
        C.Lp (i₀.succAbove i) i₀ * (A x + c) =
        ∑ p : Fin (m + 1), C.Lp (i₀.succAbove i) p * C.evalGate x p := by
      rw [i₀.sum_univ_succAbove (fun p => C.Lp (i₀.succAbove i) p * C.evalGate x p), haff x, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change C.Lp (i₀.succAbove i) (i₀.succAbove j) * (deleteAffGate C i₀ A c).evalGate x j = _
      by_cases hlt : j.val < k
      · rw [ih j.val hlt j.isLt]
      · have h0 : C.Lp (i₀.succAbove i) (i₀.succAbove j) = 0 :=
          C.hLp _ _ (Fin.le_def.mp ((Fin.succAbove_le_succAbove_iff).mpr (Fin.le_def.mpr (by show k ≤ j.val; omega))))
        rw [h0, zero_mul, zero_mul]
    have hRsum : (∑ j : Fin m, (deleteAffGate C i₀ A c).Rp i j * (deleteAffGate C i₀ A c).evalGate x j) +
        C.Rp (i₀.succAbove i) i₀ * (A x + c) =
        ∑ p : Fin (m + 1), C.Rp (i₀.succAbove i) p * C.evalGate x p := by
      rw [i₀.sum_univ_succAbove (fun p => C.Rp (i₀.succAbove i) p * C.evalGate x p), haff x, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change C.Rp (i₀.succAbove i) (i₀.succAbove j) * (deleteAffGate C i₀ A c).evalGate x j = _
      by_cases hlt : j.val < k
      · rw [ih j.val hlt j.isLt]
      · have h0 : C.Rp (i₀.succAbove i) (i₀.succAbove j) = 0 :=
          C.hRp _ _ (Fin.le_def.mp ((Fin.succAbove_le_succAbove_iff).mpr (Fin.le_def.mpr (by show k ≤ j.val; omega))))
        rw [h0, zero_mul, zero_mul]
    simp only [deleteAffGate, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hL' : C.Lx (i₀.succAbove i) x + C.Lp (i₀.succAbove i) i₀ * A x +
        (∑ j : Fin m, (deleteAffGate C i₀ A c).Lp i j * (deleteAffGate C i₀ A c).evalGate x j) +
        (C.Lc (i₀.succAbove i) + C.Lp (i₀.succAbove i) i₀ * c) =
        C.Lx (i₀.succAbove i) x + (∑ p : Fin (m + 1), C.Lp (i₀.succAbove i) p * C.evalGate x p) +
        C.Lc (i₀.succAbove i) := by linear_combination hLsum
    have hR' : C.Rx (i₀.succAbove i) x + C.Rp (i₀.succAbove i) i₀ * A x +
        (∑ j : Fin m, (deleteAffGate C i₀ A c).Rp i j * (deleteAffGate C i₀ A c).evalGate x j) +
        (C.Rc (i₀.succAbove i) + C.Rp (i₀.succAbove i) i₀ * c) =
        C.Rx (i₀.succAbove i) x + (∑ p : Fin (m + 1), C.Rp (i₀.succAbove i) p * C.evalGate x p) +
        C.Rc (i₀.succAbove i) := by linear_combination hRsum
    change (C.Lx (i₀.succAbove i) x + C.Lp (i₀.succAbove i) i₀ * A x +
        (∑ j : Fin m, (deleteAffGate C i₀ A c).Lp i j * (deleteAffGate C i₀ A c).evalGate x j) +
        (C.Lc (i₀.succAbove i) + C.Lp (i₀.succAbove i) i₀ * c)) *
      (C.Rx (i₀.succAbove i) x + C.Rp (i₀.succAbove i) i₀ * A x +
        (∑ j : Fin m, (deleteAffGate C i₀ A c).Rp i j * (deleteAffGate C i₀ A c).evalGate x j) +
        (C.Rc (i₀.succAbove i) + C.Rp (i₀.succAbove i) i₀ * c)) = _
    rw [hL', hR']

lemma deleteAffGate_isStrictSparseDAG11 {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    {C : AndXorCircuit V (m + 1)} (hss : IsStrictSparseDAG11 C)
    (i₀ : Fin (m + 1)) (A : V →ₗ[F2] F2) (c : F2) :
    IsStrictSparseDAG11 (deleteAffGate C i₀ A c) := by
  intro i
  refine ⟨?_, ?_⟩
  · have hle : (leftParents (deleteAffGate C i₀ A c) i).card ≤ (leftParents C (i₀.succAbove i)).card :=
      Finset.card_le_card_of_injOn (i₀.succAbove)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
    exact le_trans hle (hss _).1
  · have hle : (rightParents (deleteAffGate C i₀ A c) i).card ≤ (rightParents C (i₀.succAbove i)).card :=
      Finset.card_le_card_of_injOn (i₀.succAbove)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
    exact le_trans hle (hss _).2

lemma deleteAffGate_parentSet_mem {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    (C : AndXorCircuit V (m + 1)) (i₀ : Fin (m + 1)) (A : V →ₗ[F2] F2) (c : F2)
    {i j : Fin m} (hj : j ∈ parentSet (deleteAffGate C i₀ A c) i) :
    i₀.succAbove j ∈ parentSet C (i₀.succAbove i) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

lemma deleteAffGate_uGates_mem {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    (C : AndXorCircuit V (m + 1)) (i₀ : Fin (m + 1)) (A : V →ₗ[F2] F2) (c : F2)
    {i : Fin m} (hi : i ∈ multiParentGates (deleteAffGate C i₀ A c)) :
    i₀.succAbove i ∈ multiParentGates C := by
  have hle : (parentSet (deleteAffGate C i₀ A c) i).card ≤ (parentSet C (i₀.succAbove i)).card :=
    Finset.card_le_card_of_injOn i₀.succAbove
      (fun j hj => deleteAffGate_parentSet_mem C i₀ A c hj)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hi).2 hle⟩

lemma deleteAffGate_actGates_mem {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    (C : AndXorCircuit V (m + 1)) (i₀ : Fin (m + 1)) (A : V →ₗ[F2] F2) (c : F2)
    {v : Fin m} (hv : v ∈ actGates (deleteAffGate C i₀ A c)) :
    i₀.succAbove v ∈ actGates C := by
  rw [mem_actGates_iff] at hv ⊢
  rcases hv with ⟨u, hu, hvu⟩
  exact ⟨i₀.succAbove u, deleteAffGate_uGates_mem C i₀ A c hu,
    deleteAffGate_parentSet_mem C i₀ A c hvu⟩

lemma deleteAffGate_potential3_le {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    (C : AndXorCircuit V (m + 1)) (i₀ : Fin (m + 1)) (A : V →ₗ[F2] F2) (c : F2) :
    potential3 (deleteAffGate C i₀ A c) ≤ potential3 C := by
  rw [potential3_eq_uGates_add_actGates, potential3_eq_uGates_add_actGates]
  refine Nat.add_le_add ?_ ?_
  · exact Finset.card_le_card_of_injOn i₀.succAbove
      (fun i hi => deleteAffGate_uGates_mem C i₀ A c hi)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)
  · exact Finset.card_le_card_of_injOn i₀.succAbove
      (fun v hv => deleteAffGate_actGates_mem C i₀ A c hv)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)

/-- When `C` is `StrictSparseDAG(1, 1)` and `i₀` is a parent of `i₀.succAbove u`, deleting `i₀`
drops `u` OUT of `multiParentGates`! -/
lemma deleteAffGate_not_mem_uGates_of_parent {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    {C : AndXorCircuit V (m + 1)} (hss : IsStrictSparseDAG11 C)
    (i₀ : Fin (m + 1)) (A : V →ₗ[F2] F2) (c : F2)
    {u : Fin m} (hpar : i₀ ∈ parentSet C (i₀.succAbove u)) :
    u ∉ multiParentGates (deleteAffGate C i₀ A c) := by
  intro hu
  have hcard_le : (parentSet (deleteAffGate C i₀ A c) u).card ≤ ((parentSet C (i₀.succAbove u)).erase i₀).card :=
    Finset.card_le_card_of_injOn i₀.succAbove
      (fun j hj => Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ j, deleteAffGate_parentSet_mem C i₀ A c hj⟩)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)
  have h2 := hss.parentSet_card_le_two (i₀.succAbove u)
  have her : ((parentSet C (i₀.succAbove u)).erase i₀).card + 1 = (parentSet C (i₀.succAbove u)).card :=
    Finset.card_erase_add_one hpar
  have hge := (Finset.mem_filter.mp hu).2
  omega

/-- Contract a `φ ≡ 1`-aliased gate `i₀ : Fin (m + 1)` onto its earlier parent `p < i₀`
(`evalGate x i₀ = evalGate x p + A x + c`). Preserves `StrictSparseDAG(1, 1)` AND `potential3`! -/
noncomputable def deleteAliasGate {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    (C : AndXorCircuit V (m + 1)) (i₀ p : Fin (m + 1)) (hp_lt : p.val < i₀.val)
    (A : V →ₗ[F2] F2) (c : F2) : AndXorCircuit V m :=
  let hp_ne : p ≠ i₀ := fun h => by rw [h] at hp_lt; exact lt_irrefl _ hp_lt
  let p' : Fin m := ExtSparse1Sys.finRemove i₀ p hp_ne
  { Lx := fun i => C.Lx (i₀.succAbove i) + C.Lp (i₀.succAbove i) i₀ • A
    Lp := fun i j => C.Lp (i₀.succAbove i) (i₀.succAbove j) + if j = p' then C.Lp (i₀.succAbove i) i₀ else 0
    Lc := fun i => C.Lc (i₀.succAbove i) + C.Lp (i₀.succAbove i) i₀ * c
    Rx := fun i => C.Rx (i₀.succAbove i) + C.Rp (i₀.succAbove i) i₀ • A
    Rp := fun i j => C.Rp (i₀.succAbove i) (i₀.succAbove j) + if j = p' then C.Rp (i₀.succAbove i) i₀ else 0
    Rc := fun i => C.Rc (i₀.succAbove i) + C.Rp (i₀.succAbove i) i₀ * c
    Ox := C.Ox + C.Op i₀ • A
    Op := fun j => C.Op (i₀.succAbove j) + if j = p' then C.Op i₀ else 0
    Oc := C.Oc + C.Op i₀ * c
    hLp := fun i j hij => by
      have h1 : C.Lp (i₀.succAbove i) (i₀.succAbove j) = 0 :=
        C.hLp _ _ (Fin.le_def.mp ((Fin.succAbove_le_succAbove_iff).mpr hij))
      rw [h1, zero_add]
      split_ifs with hjp
      · subst hjp
        have hsucc : i₀.succAbove p' = p := ExtSparse1Sys.succAbove_finRemove i₀ p hp_ne
        have hi_le_p : (i₀.succAbove i).val ≤ p.val := by
          rw [← hsucc]; exact Fin.le_def.mp ((Fin.succAbove_le_succAbove_iff).mpr hij)
        exact C.hLp (i₀.succAbove i) i₀ (le_of_lt (lt_of_le_of_lt hi_le_p hp_lt))
      · rfl
    hRp := fun i j hij => by
      have h1 : C.Rp (i₀.succAbove i) (i₀.succAbove j) = 0 :=
        C.hRp _ _ (Fin.le_def.mp ((Fin.succAbove_le_succAbove_iff).mpr hij))
      rw [h1, zero_add]
      split_ifs with hjp
      · subst hjp
        have hsucc : i₀.succAbove p' = p := ExtSparse1Sys.succAbove_finRemove i₀ p hp_ne
        have hi_le_p : (i₀.succAbove i).val ≤ p.val := by
          rw [← hsucc]; exact Fin.le_def.mp ((Fin.succAbove_le_succAbove_iff).mpr hij)
        exact C.hRp (i₀.succAbove i) i₀ (le_of_lt (lt_of_le_of_lt hi_le_p hp_lt))
      · rfl }

lemma deleteAliasGate_evalGate {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    (C : AndXorCircuit V (m + 1)) (i₀ p : Fin (m + 1)) (hp_lt : p.val < i₀.val)
    (A : V →ₗ[F2] F2) (c : F2)
    (halias : ∀ x : V, C.evalGate x i₀ = C.evalGate x p + A x + c) (x : V) :
    ∀ (k : ℕ) (hk : k < m),
      (deleteAliasGate C i₀ p hp_lt A c).evalGate x ⟨k, hk⟩ = C.evalGate x (i₀.succAbove ⟨k, hk⟩) := by
  have hp_ne : p ≠ i₀ := fun h => by rw [h] at hp_lt; exact lt_irrefl _ hp_lt
  let p' : Fin m := ExtSparse1Sys.finRemove i₀ p hp_ne
  have hsucc_p : i₀.succAbove p' = p := ExtSparse1Sys.succAbove_finRemove i₀ p hp_ne
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let i : Fin m := ⟨k, hk⟩
    change (deleteAliasGate C i₀ p hp_lt A c).evalGate x i = C.evalGate x (i₀.succAbove i)
    rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq,
      AndXorCircuit.evalL, AndXorCircuit.evalL, AndXorCircuit.evalR, AndXorCircuit.evalR]
    have hsum_helper : ∀ (coef : Fin (m + 1) → F2),
        (∀ q : Fin (m + 1), (i₀.succAbove i).val ≤ q.val → coef q = 0) →
        (∑ j : Fin m, (coef (i₀.succAbove j) + if j = p' then coef i₀ else 0) *
            (deleteAliasGate C i₀ p hp_lt A c).evalGate x j) + coef i₀ * (A x + c) =
        ∑ q : Fin (m + 1), coef q * C.evalGate x q := by
      intro coef hcoef
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : (∑ j : Fin m, coef (i₀.succAbove j) * (deleteAliasGate C i₀ p hp_lt A c).evalGate x j) =
          ∑ j : Fin m, coef (i₀.succAbove j) * C.evalGate x (i₀.succAbove j) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hlt : j.val < k
          · rw [ih j.val hlt j.isLt]
          · have h0 : coef (i₀.succAbove j) = 0 :=
              hcoef _ (Fin.le_def.mp ((Fin.succAbove_le_succAbove_iff).mpr (Fin.le_def.mpr (by show k ≤ j.val; omega))))
            rw [h0, zero_mul, zero_mul]
      have h2 : (∑ j : Fin m, (if j = p' then coef i₀ else 0) * (deleteAliasGate C i₀ p hp_lt A c).evalGate x j) =
          coef i₀ * C.evalGate x p := by
        rw [Finset.sum_eq_single p']
        · rw [if_pos rfl]
          by_cases hlt : p'.val < k
          · rw [ih p'.val hlt p'.isLt, hsucc_p]
          · have hp_ge : (i₀.succAbove i).val ≤ p.val := by
              rw [← hsucc_p]
              exact Fin.le_def.mp ((Fin.succAbove_le_succAbove_iff).mpr (Fin.le_def.mpr (by show k ≤ p'.val; omega)))
            have h0 : coef i₀ = 0 := hcoef i₀ (le_of_lt (lt_of_le_of_lt hp_ge hp_lt))
            rw [h0, zero_mul, zero_mul]
        · intro j _ hjp; rw [if_neg hjp, zero_mul]
        · intro h; exact absurd (Finset.mem_univ p') h
      rw [h1, h2, i₀.sum_univ_succAbove (fun q => coef q * C.evalGate x q), halias x]; ring
    have hL := hsum_helper (C.Lp (i₀.succAbove i)) (C.hLp (i₀.succAbove i))
    have hR := hsum_helper (C.Rp (i₀.succAbove i)) (C.hRp (i₀.succAbove i))
    change (C.Lx (i₀.succAbove i) x + C.Lp (i₀.succAbove i) i₀ * A x +
        (∑ j : Fin m, (C.Lp (i₀.succAbove i) (i₀.succAbove j) + if j = p' then C.Lp (i₀.succAbove i) i₀ else 0) *
            (deleteAliasGate C i₀ p hp_lt A c).evalGate x j) +
        (C.Lc (i₀.succAbove i) + C.Lp (i₀.succAbove i) i₀ * c)) *
      (C.Rx (i₀.succAbove i) x + C.Rp (i₀.succAbove i) i₀ * A x +
        (∑ j : Fin m, (C.Rp (i₀.succAbove i) (i₀.succAbove j) + if j = p' then C.Rp (i₀.succAbove i) i₀ else 0) *
            (deleteAliasGate C i₀ p hp_lt A c).evalGate x j) +
        (C.Rc (i₀.succAbove i) + C.Rp (i₀.succAbove i) i₀ * c)) = _
    have hLeq : C.Lx (i₀.succAbove i) x + C.Lp (i₀.succAbove i) i₀ * A x +
        (∑ j : Fin m, (C.Lp (i₀.succAbove i) (i₀.succAbove j) + if j = p' then C.Lp (i₀.succAbove i) i₀ else 0) *
            (deleteAliasGate C i₀ p hp_lt A c).evalGate x j) +
        (C.Lc (i₀.succAbove i) + C.Lp (i₀.succAbove i) i₀ * c) =
        C.Lx (i₀.succAbove i) x + (∑ q : Fin (m + 1), C.Lp (i₀.succAbove i) q * C.evalGate x q) +
        C.Lc (i₀.succAbove i) := by linear_combination hL
    have hReq : C.Rx (i₀.succAbove i) x + C.Rp (i₀.succAbove i) i₀ * A x +
        (∑ j : Fin m, (C.Rp (i₀.succAbove i) (i₀.succAbove j) + if j = p' then C.Rp (i₀.succAbove i) i₀ else 0) *
            (deleteAliasGate C i₀ p hp_lt A c).evalGate x j) +
        (C.Rc (i₀.succAbove i) + C.Rp (i₀.succAbove i) i₀ * c) =
        C.Rx (i₀.succAbove i) x + (∑ q : Fin (m + 1), C.Rp (i₀.succAbove i) q * C.evalGate x q) +
        C.Rc (i₀.succAbove i) := by linear_combination hR
    rw [hLeq, hReq]

lemma deleteAliasGate_isStrictSparseDAG11 {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    {C : AndXorCircuit V (m + 1)} (hss : IsStrictSparseDAG11 C)
    (i₀ p : Fin (m + 1)) (hp_lt : p.val < i₀.val) (A : V →ₗ[F2] F2) (c : F2) :
    IsStrictSparseDAG11 (deleteAliasGate C i₀ p hp_lt A c) := by
  have hp_ne : p ≠ i₀ := fun h => by rw [h] at hp_lt; exact lt_irrefl _ hp_lt
  let p' : Fin m := ExtSparse1Sys.finRemove i₀ p hp_ne
  intro i
  refine ⟨?_, ?_⟩
  · by_cases hL0 : C.Lp (i₀.succAbove i) i₀ = 0
    · have hle : (leftParents (deleteAliasGate C i₀ p hp_lt A c) i).card ≤
          (leftParents C (i₀.succAbove i)).card :=
        Finset.card_le_card_of_injOn i₀.succAbove
          (fun j hj => by
            have hne := (Finset.mem_filter.mp hj).2
            change C.Lp (i₀.succAbove i) (i₀.succAbove j) + (if j = p' then C.Lp (i₀.succAbove i) i₀ else 0) ≠ 0 at hne
            simp [hL0] at hne
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h)
      exact le_trans hle (hss _).1
    · have hsub : leftParents (deleteAliasGate C i₀ p hp_lt A c) i ⊆ {p'} := by
        intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        change C.Lp (i₀.succAbove i) (i₀.succAbove j) + (if j = p' then C.Lp (i₀.succAbove i) i₀ else 0) ≠ 0 at hne
        have hother0 : C.Lp (i₀.succAbove i) (i₀.succAbove j) = 0 := by
          by_contra hjne
          have hmem1 : i₀ ∈ leftParents C (i₀.succAbove i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL0⟩
          have hmem2 : i₀.succAbove j ∈ leftParents C (i₀.succAbove i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩
          have hcard2 : 2 ≤ (leftParents C (i₀.succAbove i)).card :=
            Finset.one_lt_card.mpr ⟨_, hmem1, _, hmem2, (Fin.succAbove_ne i₀ j).symm⟩
          have := (hss (i₀.succAbove i)).1; omega
        rw [hother0, zero_add] at hne
        by_contra hjp
        rw [Finset.mem_singleton] at hjp
        rw [if_neg hjp] at hne; exact hne rfl
      exact le_trans (Finset.card_le_card hsub) (by simp)
  · by_cases hR0 : C.Rp (i₀.succAbove i) i₀ = 0
    · have hle : (rightParents (deleteAliasGate C i₀ p hp_lt A c) i).card ≤
          (rightParents C (i₀.succAbove i)).card :=
        Finset.card_le_card_of_injOn i₀.succAbove
          (fun j hj => by
            have hne := (Finset.mem_filter.mp hj).2
            change C.Rp (i₀.succAbove i) (i₀.succAbove j) + (if j = p' then C.Rp (i₀.succAbove i) i₀ else 0) ≠ 0 at hne
            simp [hR0] at hne
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h)
      exact le_trans hle (hss _).2
    · have hsub : rightParents (deleteAliasGate C i₀ p hp_lt A c) i ⊆ {p'} := by
        intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        change C.Rp (i₀.succAbove i) (i₀.succAbove j) + (if j = p' then C.Rp (i₀.succAbove i) i₀ else 0) ≠ 0 at hne
        have hother0 : C.Rp (i₀.succAbove i) (i₀.succAbove j) = 0 := by
          by_contra hjne
          have hmem1 : i₀ ∈ rightParents C (i₀.succAbove i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR0⟩
          have hmem2 : i₀.succAbove j ∈ rightParents C (i₀.succAbove i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩
          have hcard2 : 2 ≤ (rightParents C (i₀.succAbove i)).card :=
            Finset.one_lt_card.mpr ⟨_, hmem1, _, hmem2, (Fin.succAbove_ne i₀ j).symm⟩
          have := (hss (i₀.succAbove i)).2; omega
        rw [hother0, zero_add] at hne
        by_contra hjp
        rw [Finset.mem_singleton] at hjp
        rw [if_neg hjp] at hne; exact hne rfl
      exact le_trans (Finset.card_le_card hsub) (by simp)

/-- **6-LINE `φ ≡ 1`-COLLAPSE POTENTIAL MONOTONICITY (`deleteAliasGate_potential3_le`):**
Contracting a `φ ≡ 1`-aliased gate `i₀` onto its earlier parent `p < i₀` NEVER increases
`potential3 C = |U| + |actGates|`! -/
lemma deleteAliasGate_potential3_le {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    (C : AndXorCircuit V (m + 1)) (i₀ p : Fin (m + 1)) (hp_lt : p.val < i₀.val)
    (A : V →ₗ[F2] F2) (c : F2) :
    potential3 (deleteAliasGate C i₀ p hp_lt A c) ≤ potential3 C := by
  have hp_ne : p ≠ i₀ := fun h => by rw [h] at hp_lt; exact lt_irrefl _ hp_lt
  let p' : Fin m := ExtSparse1Sys.finRemove i₀ p hp_ne
  have hsucc_p : i₀.succAbove p' = p := ExtSparse1Sys.succAbove_finRemove i₀ p hp_ne
  let C' := deleteAliasGate C i₀ p hp_lt A c
  have hpar_cases : ∀ (i j : Fin m), j ∈ parentSet C' i →
      i₀.succAbove j ∈ parentSet C (i₀.succAbove i) ∨
      (j = p' ∧ i₀ ∈ parentSet C (i₀.succAbove i)) := by
    intro i j hj
    rcases (Finset.mem_filter.mp hj).2 with hL | hR
    · change C.Lp (i₀.succAbove i) (i₀.succAbove j) + (if j = p' then C.Lp (i₀.succAbove i) i₀ else 0) ≠ 0 at hL
      by_cases h1 : C.Lp (i₀.succAbove i) (i₀.succAbove j) ≠ 0
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩)
      · push Not at h1; rw [h1, zero_add] at hL
        by_cases hjp : j = p'
        · rw [if_pos hjp] at hL
          exact Or.inr ⟨hjp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hL⟩⟩
        · rw [if_neg hjp] at hL; exact absurd rfl hL
    · change C.Rp (i₀.succAbove i) (i₀.succAbove j) + (if j = p' then C.Rp (i₀.succAbove i) i₀ else 0) ≠ 0 at hR
      by_cases h1 : C.Rp (i₀.succAbove i) (i₀.succAbove j) ≠ 0
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩)
      · push Not at h1; rw [h1, zero_add] at hR
        by_cases hjp : j = p'
        · rw [if_pos hjp] at hR
          exact Or.inr ⟨hjp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hR⟩⟩
        · rw [if_neg hjp] at hR; exact absurd rfl hR
  -- 1. `|uGates C'| ≤ |uGates C|`!
  have hu_mem : ∀ i : Fin m, i ∈ multiParentGates C' → i₀.succAbove i ∈ multiParentGates C := by
    intro i hi
    have hcard_le : (parentSet C' i).card ≤ (parentSet C (i₀.succAbove i)).card := by
      by_cases hi0 : i₀ ∈ parentSet C (i₀.succAbove i)
      · have hle : (parentSet C' i).card ≤ (insert p ((parentSet C (i₀.succAbove i)).erase i₀)).card :=
          Finset.card_le_card_of_injOn i₀.succAbove
            (fun j hj => by
              rcases hpar_cases i j hj with hmem | ⟨rfl, _⟩
              · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ j, hmem⟩)
              · rw [hsucc_p]; exact Finset.mem_insert_self _ _)
            (fun _ _ _ _ h => Fin.succAbove_right_injective h)
        have h1 : (insert p ((parentSet C (i₀.succAbove i)).erase i₀)).card ≤
            ((parentSet C (i₀.succAbove i)).erase i₀).card + 1 := Finset.card_insert_le _ _
        have h2 : ((parentSet C (i₀.succAbove i)).erase i₀).card + 1 =
            (parentSet C (i₀.succAbove i)).card := Finset.card_erase_add_one hi0
        omega
      · exact Finset.card_le_card_of_injOn i₀.succAbove
          (fun j hj => (hpar_cases i j hj).resolve_right (fun h => hi0 h.2))
          (fun _ _ _ _ h => Fin.succAbove_right_injective h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hi).2 hcard_le⟩
  have hU_le : (multiParentGates C').card ≤ (multiParentGates C).card :=
    Finset.card_le_card_of_injOn i₀.succAbove (fun i hi => hu_mem i hi)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)
  -- 2. `|actGates C'| ≤ |actGates C|`!
  have hA_le : (actGates C').card ≤ (actGates C).card := by
    by_cases hi0A : i₀ ∈ actGates C
    · have hle : (actGates C').card ≤ (insert p ((actGates C).erase i₀)).card :=
        Finset.card_le_card_of_injOn i₀.succAbove
          (fun v hv => by
            have hv' := (mem_actGates_iff C' v).mp (Finset.mem_coe.mp hv)
            rcases hv' with ⟨u, hu, hvu⟩
            rcases hpar_cases u v hvu with hmem | ⟨rfl, _⟩
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨Fin.succAbove_ne i₀ v, (mem_actGates_iff C _).mpr ⟨i₀.succAbove u, hu_mem u hu, hmem⟩⟩)
            · rw [hsucc_p]; exact Finset.mem_insert_self _ _)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h)
      have h1 := Finset.card_insert_le p ((actGates C).erase i₀)
      have h2 := Finset.card_erase_add_one hi0A
      omega
    · exact Finset.card_le_card_of_injOn i₀.succAbove
        (fun v hv => by
          have hv' := (mem_actGates_iff C' v).mp (Finset.mem_coe.mp hv)
          rcases hv' with ⟨u, hu, hvu⟩
          rcases hpar_cases u v hvu with hmem | ⟨_, hi0u⟩
          · exact (mem_actGates_iff C _).mpr ⟨i₀.succAbove u, hu_mem u hu, hmem⟩
          · exact absurd ((mem_actGates_iff C i₀).mpr ⟨i₀.succAbove u, hu_mem u hu, hi0u⟩) hi0A)
        (fun _ _ _ _ h => Fin.succAbove_right_injective h)
  rw [potential3_eq_uGates_add_actGates, potential3_eq_uGates_add_actGates]
  exact Nat.add_le_add hU_le hA_le

/-- Trichotomy for any gate `i` with `|parentSet C i| ≤ 1`: affine, aliased to its unique parent
`p < i`, or admits a nonzero killing linear functional `L ≠ 0`. -/
lemma singleParent_gate_aff_alias_or_kill {V : Type*} [AddCommGroup V] [Module F2 V] {m : ℕ}
    (C : AndXorCircuit V m) {i : Fin m} (hsp : (parentSet C i).card ≤ 1) :
    (∃ (A : V →ₗ[F2] F2) (c : F2), ∀ x : V, C.evalGate x i = A x + c) ∨
    (∃ (p : Fin m), p.val < i.val ∧ ∃ (A : V →ₗ[F2] F2) (c : F2),
      ∀ x : V, C.evalGate x i = C.evalGate x p + A x + c) ∨
    (∃ (L : V →ₗ[F2] F2) (c : F2), L ≠ 0 ∧ ∀ x : V, L x + c = 0 → C.evalGate x i = 0) := by
  by_cases hne : (parentSet C i).Nonempty
  · let p := (parentSet C i).min' hne
    have hp_mem : p ∈ parentSet C i := Finset.min'_mem _ hne
    have hp_lt : p.val < i.val := mem_parentSet_lt C hp_mem
    have hsing : parentSet C i = {p} := by
      have hcard1 : (parentSet C i).card = 1 := le_antisymm hsp (Finset.card_pos.mpr hne)
      rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq⟩
      rw [hq] at hp_mem ⊢; rw [Finset.mem_singleton.mp hp_mem]
    have hev : ∀ x : V, C.evalGate x i =
        (C.Lp i p * C.evalGate x p + (C.Lx i x + C.Lc i)) *
        (C.Rp i p * C.evalGate x p + (C.Rx i x + C.Rc i)) := fun x => by
      rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
      have hL : (∑ j : Fin m, C.Lp i j * C.evalGate x j) = C.Lp i p * C.evalGate x p := by
        rw [Finset.sum_eq_single p]
        · intro j _ hjp
          have h0 : C.Lp i j = 0 := by
            by_contra hneL
            have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hneL⟩
            rw [hsing, Finset.mem_singleton] at this; exact hjp this
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ p) h
      have hR : (∑ j : Fin m, C.Rp i j * C.evalGate x j) = C.Rp i p * C.evalGate x p := by
        rw [Finset.sum_eq_single p]
        · intro j _ hjp
          have h0 : C.Rp i j = 0 := by
            by_contra hneR
            have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hneR⟩
            rw [hsing, Finset.mem_singleton] at this; exact hjp this
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [hL, hR]; ring
    rcases f2_eq_zero_or_one (C.Lp i p) with ha | ha <;>
      rcases f2_eq_zero_or_one (C.Rp i p) with hb | hb
    · exfalso
      rcases (Finset.mem_filter.mp hp_mem).2 with h | h <;> simp_all
    · by_cases hL : C.Lx i = 0
      · rcases f2_eq_zero_or_one (C.Lc i) with hLc | hLc
        · left; exact ⟨0, 0, fun x => by rw [hev x, ha, hL, hLc]; simp⟩
        · right; left; exact ⟨p, hp_lt, C.Rx i, C.Rc i, fun x => by rw [hev x, ha, hb, hL, hLc]; simp [add_assoc]⟩
      · right; right; exact ⟨C.Lx i, C.Lc i, hL, fun x hx => by rw [hev x, ha, zero_mul, zero_add, hx, zero_mul]⟩
    · by_cases hR : C.Rx i = 0
      · rcases f2_eq_zero_or_one (C.Rc i) with hRc | hRc
        · left; exact ⟨0, 0, fun x => by rw [hev x, hb, hR, hRc]; simp⟩
        · right; left; exact ⟨p, hp_lt, C.Lx i, C.Lc i, fun x => by rw [hev x, ha, hb, hR, hRc]; simp [add_assoc]⟩
      · right; right; exact ⟨C.Rx i, C.Rc i, hR, fun x hx => by rw [hev x, hb, zero_mul, zero_add, hx, mul_zero]⟩
    · by_cases hLR : C.Lx i + C.Rx i = 0
      · have hRx_eq : ∀ x : V, C.Rx i x = C.Lx i x := fun x => by
          have h0 : C.Lx i x + C.Rx i x = 0 := by
            have := congrArg (fun f : V →ₗ[F2] F2 => f x) hLR; simpa using this
          calc C.Rx i x = C.Lx i x + (C.Lx i x + C.Rx i x) := by rw [← add_assoc, f2_add_self, zero_add]
            _ = C.Lx i x := by rw [h0, add_zero]
        rcases f2_eq_zero_or_one (C.Lc i + C.Rc i + 1) with h1 | h1
        · left
          refine ⟨0, 0, fun x => ?_⟩
          rw [hev x, ha, hb, one_mul, hRx_eq x]
          have hRc : C.Rc i = C.Lc i + 1 := by
            rcases f2_eq_zero_or_one (C.Lc i) with h2 | h2 <;>
              rcases f2_eq_zero_or_one (C.Rc i) with h3 | h3 <;> simp_all [f2_add_self]
          rw [hRc]
          set z := C.evalGate x p + C.Lx i x + C.Lc i
          have hfac : (C.evalGate x p + (C.Lx i x + C.Lc i)) *
              (C.evalGate x p + (C.Lx i x + (C.Lc i + 1))) = z * (z + 1) := by dsimp only [z]; ring
          rw [hfac]
          rcases f2_eq_zero_or_one z with hz | hz <;> simp [hz, f2_add_self]
        · right; left
          refine ⟨p, hp_lt, C.Lx i, C.Lc i, fun x => ?_⟩
          rw [hev x, ha, hb, one_mul, hRx_eq x]
          have hRc : C.Rc i = C.Lc i := by
            rcases f2_eq_zero_or_one (C.Lc i) with h2 | h2 <;>
              rcases f2_eq_zero_or_one (C.Rc i) with h3 | h3 <;> simp_all [f2_add_self]
          rw [hRc, f2_mul_self]; ring
      · right; right
        refine ⟨C.Lx i + C.Rx i, C.Lc i + C.Rc i + 1, hLR, fun x hx => ?_⟩
        rw [hev x, ha, hb, one_mul]
        have hRx_eq : C.Rx i x + C.Rc i = C.Lx i x + C.Lc i + 1 := by
          simp only [LinearMap.add_apply] at hx
          have hx' : (C.Lx i x + C.Lc i) + (C.Rx i x + C.Rc i) + 1 = 0 := by linear_combination hx
          rcases f2_eq_zero_or_one (C.Lx i x + C.Lc i) with h1 | h1 <;>
            rcases f2_eq_zero_or_one (C.Rx i x + C.Rc i) with h2 | h2 <;> simp_all [f2_add_self]
        rw [hRx_eq]
        set z := C.evalGate x p + (C.Lx i x + C.Lc i)
        have hfac : (C.evalGate x p + (C.Lx i x + C.Lc i)) *
            (C.evalGate x p + (C.Lx i x + C.Lc i + 1)) = z * (z + 1) := by dsimp only [z]; ring
        rw [hfac]
        rcases f2_eq_zero_or_one z with hz | hz <;> simp [hz, f2_add_self]
  · have hemp : parentSet C i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hev : ∀ x : V, C.evalGate x i = (C.Lx i x + C.Lc i) * (C.Rx i x + C.Rc i) := fun x => by
      rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
      have hL0 : (∑ j : Fin m, C.Lp i j * C.evalGate x j) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have h0 : C.Lp i j = 0 := by
            by_contra hneL
            have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hneL⟩
            rw [hemp] at this; exact Finset.notMem_empty j this
          rw [h0, zero_mul]
      have hR0 : (∑ j : Fin m, C.Rp i j * C.evalGate x j) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have h0 : C.Rp i j = 0 := by
            by_contra hneR
            have : j ∈ parentSet C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hneR⟩
            rw [hemp] at this; exact Finset.notMem_empty j this
          rw [h0, zero_mul]
      rw [hL0, hR0, add_zero, add_zero]
    by_cases hL : C.Lx i = 0
    · left; exact ⟨C.Lc i • C.Rx i, C.Lc i * C.Rc i, fun x => by rw [hev x, hL]; simp [mul_add]⟩
    · right; right; exact ⟨C.Lx i, C.Lc i, hL, fun x hx => by rw [hev x, hx, zero_mul]⟩

/-! ### C.3: Theorem 3 — 10-Line `φ ≡ 1`-Immune Dynamic Potential for `StrictSparseDAG(1, 1)` -/

/-- **THEOREM 3A (`strictSparseDAG11_dynamic_potential_gates`):**
For EVERY `StrictSparseDAG(1, 1)` circuit `C : AndXorCircuit V m` (arbitrary depth `D = ∞`,
arbitrary fan-out `B = ∞`, unlimited free `Lx, Rx`, arbitrary `Op`) and EVERY `d ≥ 1`, there exists
an affine subspace `a + W` of codimension `c ≤ potential3 C / 3 + m / (d + 1)` on which EVERY gate
`g_i` has degree `≤ d + 1`. -/
theorem strictSparseDAG11_dynamic_potential_gates {d : ℕ} (hd : 1 ≤ d) :
    ∀ (m : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (C : AndXorCircuit V m), IsStrictSparseDAG11 C →
      ∃ (a : V) (W : Submodule F2 V) (c : ℕ),
        Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
        c ≤ potential3 C / 3 + m / (d + 1) ∧
        ∀ i : Fin m, IsSumOfAffineProducts (d + 1) (fun w : W => C.evalGate (a + w.val) i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ _ C hss
    -- Base case: `U = ∅` ⇒ `C` is `SparseDAG(1)`!
    by_cases hU_emp : multiParentGates C = ∅
    · have hsp : IsSparseDAG1 C := fun i => by
        by_contra hgt
        have hi : i ∈ multiParentGates C := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
        rw [hU_emp] at hi; exact Finset.notMem_empty i hi
      obtain ⟨a, W, c, hdim, hc, hdeg⟩ := sparseDAG1_dynamic_centroid_gates hd C hsp
      exact ⟨a, W, c, hdim, le_trans hc (Nat.le_add_left _ _), hdeg⟩
    -- Free collapse 1a: Some gate `i₀ ∉ U` is affine!
    by_cases hAff : ∃ (i₀ : Fin m), i₀ ∉ multiParentGates C ∧
        ∃ (A : V →ₗ[F2] F2) (c : F2), ∀ x : V, C.evalGate x i₀ = A x + c
    · rcases hAff with ⟨i₀, _, A, cA, haff⟩
      cases m with
      | zero => exact i₀.elim0
      | succ m' =>
        let C' := deleteAffGate C i₀ A cA
        obtain ⟨a, W, c, hdim, hc, hdeg⟩ :=
          ih m' (Nat.lt_succ_self m') V C' (deleteAffGate_isStrictSparseDAG11 hss i₀ A cA)
        have hpot_le : potential3 C' ≤ potential3 C := deleteAffGate_potential3_le C i₀ A cA
        refine ⟨a, W, c, hdim,
          le_trans hc (Nat.add_le_add (Nat.div_le_div_right hpot_le) (Nat.div_le_div_right (Nat.le_succ m'))),
          fun i => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          have hfn : (fun w : W => C.evalGate (a + w.val) i) =
              fun w : W => (A.comp W.subtype) w + (A a + cA) := funext fun w => by
            rw [haff (a + w.val)]; simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
          rw [hfn]; exact IsSumOfAffineProducts.of_affine (by omega) _ _
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          refine isSumOfAffineProducts_congr (hdeg j) fun w =>
            deleteAffGate_evalGate C i₀ A cA haff (a + w.val) j.val j.isLt
    -- Free collapse 1b: Some gate `i₀ ∉ U` aliases its parent `p < i₀` (`φ ≡ 1`)!
    by_cases hAlias : ∃ (i₀ : Fin m), i₀ ∉ multiParentGates C ∧
        ∃ (p : Fin m), p.val < i₀.val ∧
        ∃ (A : V →ₗ[F2] F2) (c : F2), ∀ x : V, C.evalGate x i₀ = C.evalGate x p + A x + c
    · rcases hAlias with ⟨i₀, _, p, hp_lt, A, cA, halias⟩
      cases m with
      | zero => exact i₀.elim0
      | succ m' =>
        let C' := deleteAliasGate C i₀ p hp_lt A cA
        obtain ⟨a, W, c, hdim, hc, hdeg⟩ :=
          ih m' (Nat.lt_succ_self m') V C' (deleteAliasGate_isStrictSparseDAG11 hss i₀ p hp_lt A cA)
        have hpot_le : potential3 C' ≤ potential3 C := deleteAliasGate_potential3_le C i₀ p hp_lt A cA
        refine ⟨a, W, c, hdim,
          le_trans hc (Nat.add_le_add (Nat.div_le_div_right hpot_le) (Nat.div_le_div_right (Nat.le_succ m'))),
          fun i => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          have hp_ne : p ≠ i := fun h => by rw [h] at hp_lt; exact lt_irrefl _ hp_lt
          obtain ⟨jp, hjp⟩ := Fin.exists_succAbove_eq hp_ne
          have hp_deg : IsSumOfAffineProducts (d + 1) (fun w : W => C.evalGate (a + w.val) p) := by
            rw [← hjp]
            exact isSumOfAffineProducts_congr (hdeg jp) fun w =>
              deleteAliasGate_evalGate C i p hp_lt A cA halias (a + w.val) jp.val jp.isLt
          have haff_deg : IsSumOfAffineProducts (d + 1) (fun w : W => (A.comp W.subtype) w + (A a + cA)) :=
            IsSumOfAffineProducts.of_affine (by omega) _ _
          refine isSumOfAffineProducts_congr (hp_deg.add haff_deg) fun w => ?_
          rw [halias (a + w.val)]
          simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          refine isSumOfAffineProducts_congr (hdeg j) fun w =>
            deleteAliasGate_evalGate C i₀ p hp_lt A cA halias (a + w.val) j.val j.isLt
    -- Active Kill Step (`U ≠ ∅`, no free collapses outside `U`): pick `a_kill ∈ sAct C` with `Δ(potential3) ≤ -3`!
    · have hU_ne : (multiParentGates C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hU_emp
      let u₀ : Fin m := (multiParentGates C).min' hU_ne
      have hu₀_mem : u₀ ∈ multiParentGates C := Finset.min'_mem _ hU_ne
      have hu₀_card : 2 ≤ (parentSet C u₀).card := (Finset.mem_filter.mp hu₀_mem).2
      obtain ⟨pa, hpa_mem, pb, hpb_mem, hpab_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (parentSet C u₀).card)
      have hpa_notU : pa ∉ multiParentGates C := fun hmem => by
        have hle := Finset.min'_le _ pa hmem
        exact absurd (Fin.le_def.mp hle) (not_le.mpr (mem_parentSet_lt C hpa_mem))
      have hpb_notU : pb ∉ multiParentGates C := fun hmem => by
        have hle := Finset.min'_le _ pb hmem
        exact absurd (Fin.le_def.mp hle) (not_le.mpr (mem_parentSet_lt C hpb_mem))
      have hpa_sAct : pa ∈ sAct C := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpa_notU⟩,
          Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀_mem, hpa_mem⟩⟩⟩
      have hpb_sAct : pb ∈ sAct C := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpb_notU⟩,
          Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀_mem, hpb_mem⟩⟩⟩
      cases m with
      | zero => exact u₀.elim0
      | succ m' =>
        -- Choose `a_kill ∈ sAct C`: either some `a ∈ sAct C` with `2 ≤ uOutDeg C a`, or `pa`!
        have hchoose : ∃ (a_kill : Fin (m' + 1)), a_kill ∈ sAct C ∧
            potential3 (deleteAffGate C a_kill 0 0) + 3 ≤ potential3 C := by
          by_cases hheavy : ∃ a ∈ sAct C, 2 ≤ uOutDeg C a
          · rcases hheavy with ⟨a_kill, ha_sAct, ha_deg2⟩
            refine ⟨a_kill, ha_sAct, ?_⟩
            let C' := deleteAffGate C a_kill 0 0
            -- `a_kill` has `≥ 2` distinct `U`-children `u₁ ≠ u₂`, BOTH dropped from `uGates C'`, AND `a_kill` deleted from `actGates`!
            obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < uOutDeg C a_kill)
            have hu₁_U : u₁ ∈ multiParentGates C := (Finset.mem_filter.mp hu₁).1
            have hu₂_U : u₂ ∈ multiParentGates C := (Finset.mem_filter.mp hu₂).1
            have hu₁_par : a_kill ∈ parentSet C u₁ := (Finset.mem_filter.mp hu₁).2
            have hu₂_par : a_kill ∈ parentSet C u₂ := (Finset.mem_filter.mp hu₂).2
            have hU_drop : (multiParentGates C').card + 2 ≤ (multiParentGates C).card := by
              have hle : (multiParentGates C').card ≤ (((multiParentGates C).erase u₁).erase u₂).card :=
                Finset.card_le_card_of_injOn a_kill.succAbove
                  (fun i hi => by
                    have hmemC := deleteAffGate_uGates_mem C a_kill 0 0 hi
                    have hne1 : a_kill.succAbove i ≠ u₁ := fun hEq =>
                      deleteAffGate_not_mem_uGates_of_parent hss a_kill 0 0 (hEq.symm ▸ hu₁_par) hi
                    have hne2 : a_kill.succAbove i ≠ u₂ := fun hEq =>
                      deleteAffGate_not_mem_uGates_of_parent hss a_kill 0 0 (hEq.symm ▸ hu₂_par) hi
                    exact Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hmemC⟩⟩)
                  (fun _ _ _ _ h => Fin.succAbove_right_injective h)
              have he2 : (((multiParentGates C).erase u₁).erase u₂).card + 1 = ((multiParentGates C).erase u₁).card :=
                Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hu12.symm, hu₂_U⟩)
              have he1 : ((multiParentGates C).erase u₁).card + 1 = (multiParentGates C).card :=
                Finset.card_erase_add_one hu₁_U
              omega
            have hA_drop : (actGates C').card + 1 ≤ (actGates C).card := by
              have ha_act : a_kill ∈ actGates C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha_sAct).2⟩
              have hle : (actGates C').card ≤ ((actGates C).erase a_kill).card :=
                Finset.card_le_card_of_injOn a_kill.succAbove
                  (fun v hv => Finset.mem_erase.mpr ⟨Fin.succAbove_ne a_kill v,
                    deleteAffGate_actGates_mem C a_kill 0 0 hv⟩)
                  (fun _ _ _ _ h => Fin.succAbove_right_injective h)
              have he := Finset.card_erase_add_one ha_act
              omega
            change potential3 C' + 3 ≤ potential3 C
            rw [potential3_eq_uGates_add_actGates, potential3_eq_uGates_add_actGates]; omega
          · push Not at hheavy
            refine ⟨pa, hpa_sAct, ?_⟩
            let C' := deleteAffGate C pa 0 0
            -- `u₀` drops from `uGates` (`-1`), AND BOTH `pa` (deleted) and `pb` (unique `U`-child was `u₀`!) drop from `actGates` (`-2`)!
            have hU_drop : (multiParentGates C').card + 1 ≤ (multiParentGates C).card := by
              have hle : (multiParentGates C').card ≤ ((multiParentGates C).erase u₀).card :=
                Finset.card_le_card_of_injOn pa.succAbove
                  (fun i hi => Finset.mem_erase.mpr ⟨fun hEq =>
                    deleteAffGate_not_mem_uGates_of_parent hss pa 0 0 (hEq.symm ▸ hpa_mem) hi,
                    deleteAffGate_uGates_mem C pa 0 0 hi⟩)
                  (fun _ _ _ _ h => Fin.succAbove_right_injective h)
              have he := Finset.card_erase_add_one hu₀_mem
              omega
            have hpb_unique_u0 : ∀ u ∈ multiParentGates C, pb ∈ parentSet C u → u = u₀ := by
              intro u hu hpb_u
              by_contra hne
              have h2 : 2 ≤ uOutDeg C pb := Finset.one_lt_card.mpr
                ⟨u, Finset.mem_filter.mpr ⟨hu, hpb_u⟩, u₀, Finset.mem_filter.mpr ⟨hu₀_mem, hpb_mem⟩, hne⟩
              have hlt := hheavy pb hpb_sAct
              omega
            have hA_drop : (actGates C').card + 2 ≤ (actGates C).card := by
              have hpa_act : pa ∈ actGates C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpa_sAct).2⟩
              have hpb_act : pb ∈ actGates C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpb_sAct).2⟩
              have hle : (actGates C').card ≤ (((actGates C).erase pa).erase pb).card :=
                Finset.card_le_card_of_injOn pa.succAbove
                  (fun v hv => by
                    have hvC := deleteAffGate_actGates_mem C pa 0 0 hv
                    have hne_pa : pa.succAbove v ≠ pa := Fin.succAbove_ne pa v
                    have hne_pb : pa.succAbove v ≠ pb := fun hEq => by
                      have hv' := (mem_actGates_iff C' v).mp (Finset.mem_coe.mp hv)
                      rcases hv' with ⟨u, hu, hvu⟩
                      have huC := deleteAffGate_uGates_mem C pa 0 0 hu
                      have hpb_u : pb ∈ parentSet C (pa.succAbove u) := by
                        rw [← hEq]; exact deleteAffGate_parentSet_mem C pa 0 0 hvu
                      have hu_eq : pa.succAbove u = u₀ := hpb_unique_u0 (pa.succAbove u) huC hpb_u
                      exact deleteAffGate_not_mem_uGates_of_parent hss pa 0 0 (hu_eq.symm ▸ hpa_mem) hu
                    exact Finset.mem_erase.mpr ⟨hne_pb, Finset.mem_erase.mpr ⟨hne_pa, hvC⟩⟩)
                  (fun _ _ _ _ h => Fin.succAbove_right_injective h)
              have he2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hpab_ne.symm, hpb_act⟩)
              have he1 := Finset.card_erase_add_one hpa_act
              omega
            change potential3 C' + 3 ≤ potential3 C
            rw [potential3_eq_uGates_add_actGates, potential3_eq_uGates_add_actGates]; omega
        rcases hchoose with ⟨a_kill, ha_sAct, hpot_drop⟩
        have ha_notU : a_kill ∉ multiParentGates C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha_sAct).1).2
        have ha_sp : (parentSet C a_kill).card ≤ 1 := by
          by_contra hgt; exact ha_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hkill : ∃ (Lk : V →ₗ[F2] F2) (ck : F2), Lk ≠ 0 ∧ ∀ x : V, Lk x + ck = 0 → C.evalGate x a_kill = 0 := by
          rcases singleParent_gate_aff_alias_or_kill C ha_sp with ⟨A, cA, h⟩ | ⟨p, hp, A, cA, h⟩ | h
          · exact absurd ⟨a_kill, ha_notU, A, cA, h⟩ hAff
          · exact absurd ⟨a_kill, ha_notU, p, hp, A, cA, h⟩ hAlias
          · exact h
        rcases hkill with ⟨Lk, ck, hLk_ne, hLk_kill⟩
        obtain ⟨a₀, hdim₀, hvan₀⟩ := exists_aff_hyperplane_vanish Lk hLk_ne ck
        let W₀ : Submodule F2 V := LinearMap.ker Lk
        let C_res : AndXorCircuit W₀ (m' + 1) := restrictAffCircuit a₀ W₀ C
        have ha_zero : ∀ w : W₀, C_res.evalGate w a_kill = (0 : W₀ →ₗ[F2] F2) w + 0 := fun w => by
          rw [restrictAffCircuit_evalGate, hLk_kill _ (hvan₀ w)]; simp
        let C' : AndXorCircuit W₀ m' := deleteAffGate C_res a_kill 0 0
        have hss' : IsStrictSparseDAG11 C' :=
          deleteAffGate_isStrictSparseDAG11 (fun i => hss i) a_kill 0 0
        obtain ⟨a₁, W₁, c₁, hdim₁, hc₁, hdeg₁⟩ := ih m' (Nat.lt_succ_self m') W₀ C' hss'
        obtain ⟨a₃, W₃, eqW, hdim₃, ha₃⟩ := subspace_compose_aff a₀ W₀ hdim₀ a₁ W₁ hdim₁
        refine ⟨a₃, W₃, 1 + c₁, hdim₃, ?_, fun i => ?_⟩
        · have hpot_eq : potential3 C' = potential3 (deleteAffGate C a_kill 0 0) := rfl
          have hstep : 1 + potential3 C' / 3 ≤ potential3 C / 3 := by
            rw [hpot_eq]
            have h1 : (potential3 (deleteAffGate C a_kill 0 0) + 3) / 3 ≤ potential3 C / 3 :=
              Nat.div_le_div_right hpot_drop
            rw [Nat.add_div_right _ (by norm_num : 0 < 3)] at h1; omega
          have hm_div : m' / (d + 1) ≤ (m' + 1) / (d + 1) := Nat.div_le_div_right (Nat.le_succ m')
          omega
        · by_cases hi : i = a_kill
          · subst hi
            refine isSumOfAffineProducts_congr (IsSumOfAffineProducts.of_const (d + 1) 0) fun w => ?_
            rw [ha₃ w, ← restrictAffCircuit_evalGate]
            have hz := ha_zero (a₁ + (eqW.symm w).val)
            simpa using hz.symm
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            have hcomp := isSumOfAffineProducts_comp_aff (hdeg₁ j) 0 eqW.symm.toLinearMap
            refine isSumOfAffineProducts_congr hcomp fun w => ?_
            rw [zero_add, LinearEquiv.coe_toLinearMap, ha₃ w]
            change C'.evalGate (a₁ + (eqW.symm w).val) j = C.evalGate (a₀ + (a₁ + (eqW.symm w).val).val) (a_kill.succAbove j)
            rw [deleteAffGate_evalGate C_res a_kill 0 0 ha_zero (a₁ + (eqW.symm w).val) j.val j.isLt,
              restrictAffCircuit_evalGate]

/-- **THEOREM 3 (`strictSparseDAG11_dynamic_potential_degCodim`):**
For EVERY `StrictSparseDAG(1, 1)` circuit `C : AndXorCircuit V s` and EVERY `d ≥ 1`:
  **`affDegCodim C.eval (d + 2) ≤ (2 * |uGe1 C| + |uZero C| + |sAct C|) / 3 + s / (d + 1)`**. -/
theorem strictSparseDAG11_dynamic_potential_degCodim {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s d : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (hss : IsStrictSparseDAG11 C) :
    affDegCodim C.eval (d + 2) ≤ potential3 C / 3 + s / (d + 1) := by
  obtain ⟨a, W, c, hdim, hc, hdeg⟩ := strictSparseDAG11_dynamic_potential_gates hd s V C hss
  have hout : IsSumOfAffineProducts (d + 1) (fun w : W => C.eval (a + w.val)) := by
    have hfun : (fun w : W => C.eval (a + w.val)) =
        fun w : W => ((C.Ox.comp W.subtype) w + (C.Ox a + C.Oc)) +
          ∑ i : Fin s, C.Op i * C.evalGate (a + w.val) i := funext fun w => by
      unfold AndXorCircuit.eval
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add]; ring
    rw [hfun]
    exact (IsSumOfAffineProducts.of_affine (by omega) _ _).add
      (IsSumOfAffineProducts.finset_sum Finset.univ _ fun i _ => (hdeg i).smul_const (C.Op i))
  exact le_trans (affDegCodim_le_of_has ⟨a, W, hdim, by simpa using hout⟩) hc

/-! ### C.4: All Five Corollaries (Layer-1/Sink Bonus, `d_deg`-Free AM-GM Fusion, Multi-Output, Depth-2, Bounded-Edge-Density) -/

/-- Helper: every degenerate Layer-1 gate `g ∈ degLayer1Gates C` is strictly affine on `V`. -/
private lemma degLayer1_is_affine' {V : Type*} [AddCommGroup V] [Module F2 V] {s : ℕ}
    (C : AndXorCircuit V s) {g : Fin s} (hg : g ∈ degLayer1Gates C) :
    ∃ (A : V →ₗ[F2] F2) (c : F2), ∀ x : V, C.evalGate x g = A x + c := by
  classical
  have hg1 : g ∈ C.depthOneGates := (Finset.mem_sdiff.mp hg).1
  have hnot : g ∉ nonDegLayer1Gates C := (Finset.mem_sdiff.mp hg).2
  have hd1 : C.IsDepthOne g := (C.gateDepth_eq_one_iff g).mp (Finset.mem_filter.mp hg1).2
  have hev : ∀ x : V, C.evalGate x g = (C.Lx g x + C.Lc g) * (C.Rx g x + C.Rc g) := fun x => by
    rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
    have hL : (∑ j : Fin s, C.Lp g j * C.evalGate x j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [(hd1 j).1, zero_mul]
    have hR : (∑ j : Fin s, C.Rp g j * C.evalGate x j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [(hd1 j).2, zero_mul]
    rw [hL, hR, add_zero, add_zero]
  have hdisj : C.Lx g = 0 ∨ C.Rx g = 0 ∨ C.Lx g = C.Rx g := by
    by_contra h; push Not at h
    exact hnot (Finset.mem_filter.mpr ⟨hg1, h.1, h.2.1, h.2.2⟩)
  rcases hdisj with hL0 | hR0 | hLR
  · exact ⟨C.Lc g • C.Rx g, C.Lc g * C.Rc g, fun x => by rw [hev x, hL0]; simp [mul_add]⟩
  · exact ⟨C.Rc g • C.Lx g, C.Lc g * C.Rc g, fun x => by
      rw [hev x, hR0]; simp only [LinearMap.zero_apply, zero_add, LinearMap.smul_apply, smul_eq_mul]; ring⟩
  · exact ⟨(1 + C.Lc g + C.Rc g) • C.Lx g, C.Lc g * C.Rc g, fun x => by
      rw [hev x, ← hLR]; simp only [LinearMap.smul_apply, smul_eq_mul]
      rcases f2_eq_zero_or_one (C.Lx g x) with h | h <;> rw [h] <;> ring⟩

/-- **COROLLARY 3.1 (Unconditional Layer-1 / `V_1` / `V_2`-Sink / `d_deg` Bonus — `strictSparseDAG11_degCodim_with_bonus`):**
Absorbing `degLayer1Gates C` at 0 codimension cost before running Theorem 3 yields for EVERY
`StrictSparseDAG(1, 1)` circuit `C : AndXorCircuit V s` and EVERY `d ≥ 1`:
  **`3 * affDegCodim C.eval (d + 2) + (nonDegLayer1Gates C).card + (indegOneGates C).card + (uZero C).card + 2 * (degLayer1Gates C).card ≤ 2 * s + 3 * (s / (d + 1))`**! -/
theorem strictSparseDAG11_degCodim_with_bonus {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s d : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (hss : IsStrictSparseDAG11 C) :
    3 * affDegCodim C.eval (d + 2) + (nonDegLayer1Gates C).card + (indegOneGates C).card +
        (uZero C).card + 2 * (degLayer1Gates C).card ≤
      2 * s + 3 * (s / (d + 1)) := by
  classical
  set D := degLayer1Gates C
  let Ag : Fin s → (V →ₗ[F2] F2) := fun g =>
    if h : g ∈ D then (degLayer1_is_affine' C h).choose else 0
  let cg : Fin s → F2 := fun g =>
    if h : g ∈ D then (degLayer1_is_affine' C h).choose_spec.choose else 0
  have hAff : ∀ g ∈ D, ∀ x : V, C.evalGate x g = Ag g x + cg g := fun g hg x => by
    dsimp only [Ag, cg]; rw [dif_pos hg, dif_pos hg]
    exact (degLayer1_is_affine' C hg).choose_spec.choose_spec x
  let rem := Finset.univ \ D
  let e : Fin rem.card ≃o rem := rem.orderIsoOfFin rfl
  let C_abs : AndXorCircuit V rem.card :=
    { Lx := fun i => C.Lx (e i).val + ∑ g ∈ D, C.Lp (e i).val g • Ag g
      Lp := fun i j => C.Lp (e i).val (e j).val
      Lc := fun i => C.Lc (e i).val + ∑ g ∈ D, C.Lp (e i).val g * cg g
      Rx := fun i => C.Rx (e i).val + ∑ g ∈ D, C.Rp (e i).val g • Ag g
      Rp := fun i j => C.Rp (e i).val (e j).val
      Rc := fun i => C.Rc (e i).val + ∑ g ∈ D, C.Rp (e i).val g * cg g
      Ox := C.Ox + ∑ g ∈ D, C.Op g • Ag g
      Op := fun i => C.Op (e i).val
      Oc := C.Oc + ∑ g ∈ D, C.Op g * cg g
      hLp := fun i j hij => C.hLp _ _ (Fin.le_def.mp (e.le_iff_le.mpr hij))
      hRp := fun i j hij => C.hRp _ _ (Fin.le_def.mp (e.le_iff_le.mpr hij)) }
  have hgate_eq : ∀ (x : V) (k : ℕ) (hk : k < rem.card),
      C_abs.evalGate x ⟨k, hk⟩ = C.evalGate x (e ⟨k, hk⟩).val := by
    intro x k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let i : Fin rem.card := ⟨k, hk⟩
      let v : Fin s := (e i).val
      change C_abs.evalGate x i = C.evalGate x v
      rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq,
        AndXorCircuit.evalL, AndXorCircuit.evalL, AndXorCircuit.evalR, AndXorCircuit.evalR]
      have hsplit : ∀ (coef : Fin s → F2),
          (∀ q : Fin s, v.val ≤ q.val → coef q = 0) →
          (∑ g ∈ D, coef g * Ag g x) + (∑ g ∈ D, coef g * cg g) +
          (∑ j : Fin rem.card, coef (e j).val * C_abs.evalGate x j) =
          ∑ q : Fin s, coef q * C.evalGate x q := by
        intro coef hcoef
        have hD : (∑ g ∈ D, coef g * Ag g x) + (∑ g ∈ D, coef g * cg g) =
            ∑ g ∈ D, coef g * C.evalGate x g := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun g hg => by rw [hAff g hg x]; ring
        have hR : (∑ j : Fin rem.card, coef (e j).val * C_abs.evalGate x j) =
            ∑ q ∈ rem, coef q * C.evalGate x q :=
          Finset.sum_bij (fun j _ => (e j).val) (fun j _ => (e j).2)
            (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
            (fun q hq => ⟨e.symm ⟨q, hq⟩, Finset.mem_univ _, by simp⟩) fun j _ => by
              by_cases hlt : j.val < k
              · rw [ih j.val hlt j.isLt]
              · have h0 : coef (e j).val = 0 := hcoef _ (Fin.le_def.mp (e.le_iff_le.mpr (Fin.le_def.mpr (by show k ≤ j.val; omega))))
                rw [h0, zero_mul, zero_mul]
        rw [hD, hR, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ D)]
      have hL := hsplit (C.Lp v) (C.hLp v)
      have hR := hsplit (C.Rp v) (C.hRp v)
      simp only [C_abs, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have hLeq : C.Lx v x + (∑ g ∈ D, C.Lp v g * Ag g x) + (∑ j : Fin rem.card, C.Lp v (e j).val * C_abs.evalGate x j) +
          (C.Lc v + ∑ g ∈ D, C.Lp v g * cg g) =
          C.Lx v x + (∑ q : Fin s, C.Lp v q * C.evalGate x q) + C.Lc v := by linear_combination hL
      have hReq : C.Rx v x + (∑ g ∈ D, C.Rp v g * Ag g x) + (∑ j : Fin rem.card, C.Rp v (e j).val * C_abs.evalGate x j) +
          (C.Rc v + ∑ g ∈ D, C.Rp v g * cg g) =
          C.Rx v x + (∑ q : Fin s, C.Rp v q * C.evalGate x q) + C.Rc v := by linear_combination hR
      rw [hLeq, hReq]
  have heval_abs : ∀ x : V, C_abs.eval x = C.eval x := fun x => by
    unfold AndXorCircuit.eval
    have hD : (∑ g ∈ D, C.Op g * Ag g x) + (∑ g ∈ D, C.Op g * cg g) =
        ∑ g ∈ D, C.Op g * C.evalGate x g := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g hg => by rw [hAff g hg x]; ring
    have hR : (∑ j : Fin rem.card, C_abs.Op j * C_abs.evalGate x j) =
        ∑ q ∈ rem, C.Op q * C.evalGate x q :=
      Finset.sum_bij (fun j _ => (e j).val) (fun j _ => (e j).2)
        (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
        (fun q hq => ⟨e.symm ⟨q, hq⟩, Finset.mem_univ _, by simp⟩) fun j _ => by
          change C.Op (e j).val * C_abs.evalGate x j = _; rw [hgate_eq x j.val j.isLt]
    have htot : (∑ q : Fin s, C.Op q * C.evalGate x q) =
        (∑ g ∈ D, C.Op g * C.evalGate x g) + (∑ q ∈ rem, C.Op q * C.evalGate x q) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ D)]
    simp only [C_abs, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hR' : (∑ j : Fin rem.card, C.Op (e j).val * C_abs.evalGate x j) =
        ∑ q ∈ rem, C.Op q * C.evalGate x q := hR
    rw [hR', htot]; linear_combination hD
  have hss_abs : IsStrictSparseDAG11 C_abs := fun i => ⟨
    le_trans (Finset.card_le_card_of_injOn (fun j => (e j).val)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h))) (hss _).1,
    le_trans (Finset.card_le_card_of_injOn (fun j => (e j).val)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h))) (hss _).2⟩
  -- Bound `potential3 C_abs = |uGates C_abs| + |actGates C_abs|`!
  have hpar_sub : ∀ (i j : Fin rem.card), j ∈ parentSet C_abs i → (e j).val ∈ parentSet C (e i).val :=
    fun _ _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  have hU_sub : ∀ i ∈ multiParentGates C_abs, (e i).val ∈ multiParentGates C := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hi).2
      (Finset.card_le_card_of_injOn (fun j => (e j).val) (fun j hj => hpar_sub i j hj)
        (fun _ _ _ _ h => e.injective (Subtype.ext h)))⟩
  have hU_abs_le : (multiParentGates C_abs).card ≤ (multiParentGates C).card :=
    Finset.card_le_card_of_injOn (fun i => (e i).val) hU_sub (fun _ _ _ _ h => e.injective (Subtype.ext h))
  -- Partition `Finset.univ` of `C` into `depthOneGates ⊔ indegOneGates ⊔ multiParentGates`!
  have hpart_all : C.depthOneGates.card + (indegOneGates C).card + (multiParentGates C).card = s := by
    have hd1_eq : C.depthOneGates = Finset.univ.filter (fun i : Fin s => (parentSet C i).card = 0) := by
      ext i; simp only [AndXorCircuit.depthOneGates, parentSet, Finset.mem_filter, Finset.mem_univ, true_and,
        C.gateDepth_eq_one_iff, AndXorCircuit.IsDepthOne, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, not_or, not_not, true_implies]
    have hdisj1 : Disjoint C.depthOneGates (indegOneGates C) := by
      rw [hd1_eq, Finset.disjoint_left]; intro i h1 h2
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
    have hdisj2 : Disjoint (C.depthOneGates ∪ indegOneGates C) (multiParentGates C) := by
      rw [hd1_eq, Finset.disjoint_left]; intro i h1 h2
      have a2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
    have hun : (C.depthOneGates ∪ indegOneGates C) ∪ multiParentGates C = Finset.univ := by
      ext i; rw [hd1_eq]
      simp only [indegOneGates, multiParentGates, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      omega
    have hc := Finset.card_union_of_disjoint hdisj2
    rw [hun, Finset.card_union_of_disjoint hdisj1, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  have hd1_split : (nonDegLayer1Gates C).card + D.card = C.depthOneGates.card := by
    have h1 := card_nonDeg_add_deg_add_geTwo C
    have h2 : C.depthOneGates.card + C.depthGeTwoGates.card = s := by
      have hd : Disjoint C.depthOneGates C.depthGeTwoGates := by
        rw [Finset.disjoint_left]; intro g h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hu : C.depthOneGates ∪ C.depthGeTwoGates = Finset.univ := by
        ext g; simp only [AndXorCircuit.depthOneGates, AndXorCircuit.depthGeTwoGates,
          AndXorCircuit.depthGtGates, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := C.gateDepth_pos g; omega
      have := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at this; exact this.symm
    change (nonDegLayer1Gates C).card + D.card + C.depthGeTwoGates.card = s at h1
    omega
  -- `actGates C_abs` is disjoint from `uZero C` (embedded into `rem`)!
  have hact_abs_le : (actGates C_abs).card + (uZero C).card ≤ rem.card := by
    have hu0_sub_rem : uZero C ⊆ rem := by
      intro u hu
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huD => ?_⟩
      have hu1 : u ∈ C.depthOneGates := (Finset.mem_sdiff.mp huD).1
      have hd1 : C.IsDepthOne u := (C.gateDepth_eq_one_iff u).mp (Finset.mem_filter.mp hu1).2
      have h0 : parentSet C u = ∅ := by
        unfold parentSet; rw [Finset.filter_eq_empty_iff]; intro j _; simp [(hd1 j).1, (hd1 j).2]
      have hge := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      rw [h0, Finset.card_empty] at hge; omega
    have hact_le : (actGates C_abs).card ≤ (rem \ uZero C).card :=
      Finset.card_le_card_of_injOn (fun v => (e v).val)
        (fun v hv => Finset.mem_sdiff.mpr ⟨(e v).2, fun hvu0 => by
          have hv' := (mem_actGates_iff C_abs v).mp (Finset.mem_coe.mp hv)
          rcases hv' with ⟨u, hu, hvu⟩
          have huC := hU_sub u hu
          have hpar := hpar_sub u v hvu
          have hpos : 1 ≤ uOutDeg C (e v).val :=
            Finset.card_pos.mpr ⟨(e u).val, Finset.mem_filter.mpr ⟨huC, hpar⟩⟩
          have h0 : uOutDeg C (e v).val = 0 := (Finset.mem_filter.mp hvu0).2
          omega⟩)
        (fun _ _ _ _ h => e.injective (Subtype.ext h))
    have hsd : (rem \ uZero C).card + (uZero C).card = rem.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hu0_sub_rem]
      have := Finset.card_le_card hu0_sub_rem; omega
    omega
  have hrem_card : rem.card = s - D.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hpot_ub : potential3 C_abs + (nonDegLayer1Gates C).card + (indegOneGates C).card +
      (uZero C).card + 2 * D.card ≤ 2 * s := by
    rw [potential3_eq_uGates_add_actGates]
    have hD_le : D.card ≤ s := le_trans (Finset.card_le_univ D) (by simp)
    omega
  have hub := strictSparseDAG11_dynamic_potential_degCodim hd C_abs hss_abs
  have hcod_eq : affDegCodim C.eval (d + 2) = affDegCodim C_abs.eval (d + 2) := by
    rw [funext heval_abs]
  rw [hcod_eq]
  have hdiv_le : rem.card / (d + 1) ≤ s / (d + 1) := Nat.div_le_div_right (by omega)
  have h3div : 3 * (potential3 C_abs / 3) ≤ potential3 C_abs := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ 3
  omega

/-- **COROLLARY 3.2 (AM-GM FUSION — `d_deg`-FREE!! `> 2.1163 n - 0.6164 r_x + (1/2) s_1`):**
Fusing Corollary 3.1 with Module 33's `amgm_layer1_entropy_or_three_bucket_cs` cancels `d_deg`
with **ZERO loss** (`620 < 1006`) for EVERY `StrictSparseDAG(1, 1)` circuit `C : AndXorCircuit K s`
computing any `(k, d + 1)`-directional degree-resistant function `f` (`1 ≤ d`, `k ≤ finrank F2 K`):
1. Exact integer form:
   `2129 * n + 503 * s_1 + 503 * |U_0| ≤ 1006 * s + 620 * r_x + 2129 * k + 620 * d₀ + 1509 * (s / (d + 1))`
2. Certified decimal form (`s ≥ 2.1163 n - 0.6164 r_x + 0.5 s_1 - O(k + log n + s/d)`):
   `21163 * n + 5000 * s_1 ≤ 10000 * s + 6164 * r_x + 21163 * k + 6164 * d₀ + 15000 * (s / (d + 1))`. -/
theorem strictSparseDAG11_amgm_fusion_super_two_point_one_one_n {K : Type u}
    [AddCommGroup K] [Module F2 K] [Fintype K] [FiniteDimensional F2 K]
    {s k d : ℕ} (hd : 1 ≤ d) (hk : k ≤ Module.finrank F2 K)
    (C : AndXorCircuit K s) (hss : IsStrictSparseDAG11 C)
    {f : K → F2} (hf : IsDirectionalDegResistant f k (d + 1))
    (hcomp : ∀ x : K, C.eval x = f x) :
    let n := Module.finrank F2 K
    let r_x := upperRawXRank C
    let d₀ := Nat.log 2 (n + 1) + 1
    (2129 * n + 503 * (indegOneGates C).card + 503 * (uZero C).card ≤
      1006 * s + 620 * r_x + 2129 * k + 620 * d₀ + 1509 * (s / (d + 1))) ∧
    (21163 * n + 5000 * (indegOneGates C).card ≤
      10000 * s + 6164 * r_x + 21163 * k + 6164 * d₀ + 15000 * (s / (d + 1))) := by
  set n := Module.finrank F2 K
  set r_x := upperRawXRank C
  set d₀ := Nat.log 2 (n + 1) + 1
  set q₁' := (nonDegLayer1Gates C).card
  set d_deg := (degLayer1Gates C).card
  set s₁ := (indegOneGates C).card
  set u₀ := (uZero C).card
  have hcod_lb : n ≤ affDegCodim C.eval (d + 2) + k := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := d + 2) (by omega) hf
    have hEq : affDegCodim C.eval (d + 2) = affDegCodim f (d + 2) := by rw [funext hcomp]
    rw [hEq]; exact h1
  have hpot := strictSparseDAG11_degCodim_with_bonus hd C hss
  have hbase : 3 * n + q₁' + s₁ + u₀ + 2 * d_deg ≤ 2 * s + 3 * k + 3 * (s / (d + 1)) := by omega
  have hdisj := (amgm_layer1_entropy_or_three_bucket_cs C hk hf.to_disperser hcomp).2
  change 3 * (n - k) ≤ 2 * q₁' ∨ 620 * n ≤ 503 * q₁' + 620 * (r_x + d_deg + d₀) at hdisj
  have hmain : 2129 * n + 503 * s₁ + 503 * u₀ ≤
      1006 * s + 620 * r_x + 2129 * k + 620 * d₀ + 1509 * (s / (d + 1)) := by
    rcases hdisj with hcs | hent
    · omega
    · omega
  refine ⟨hmain, ?_⟩
  -- `21163 * 1006 = 21289978 ≤ 21290000 = 2129 * 10000`, `6164 * 1006 = 6200984 ≥ 6200000 = 620 * 10000`!
  omega

/-- Concrete prime-`n ≥ 1024` single-output `StrictSparseDAG(1, 1)` AM-GM Fusion bound on
`Tr(x^{2^{Nat.sqrt n + 1} - 1})` with NO `s` on the RHS error term! -/
theorem strictSparseDAG11_trace_amgm_fusion_explicit {n s : ℕ}
    (hn_prime : Nat.Prime n) (hn : 1024 ≤ n)
    (C : AndXorCircuit (GaloisField 2 n) s) (hss : IsStrictSparseDAG11 C)
    (hcomp : ∀ x : GaloisField 2 n,
      C.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1))) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let r_x := upperRawXRank C
    let d₀ := Nat.log 2 (n + 1) + 1
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    2129 * n ≤ 1006 * s + 620 * r_x + 2129 * k_n + 620 * d₀ + 1509 * (3 * n / (r - 1)) ∧
    21163 * n ≤ 10000 * s + 6164 * r_x + 21163 * k_n + 6164 * d₀ + 15000 * (3 * n / (r - 1)) := by
  classical
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hfin : Module.finrank F2 K = n := GaloisField.finrank 2 (by omega)
  set r := Nat.sqrt n
  set w := 2 * r + 4
  set T := Nat.sqrt (n / w)
  set k_n := n / (T + 1) + T * w + r - 1
  obtain ⟨hk_ub, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn
  have hr32 : 32 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hk_le_n : k_n ≤ n := by
    have hr_sq : r * r ≤ n := Nat.sqrt_le n
    have h32r : 32 * r ≤ n := le_trans (Nat.mul_le_mul_right r hr32) hr_sq
    set S := Nat.sqrt (n * (2 * r + 4))
    have h3S : 3 * S ≤ n := by
      by_contra hgt
      have hge : n + 1 ≤ 3 * S := by omega
      have hsq1 : (n + 1) * (n + 1) ≤ (3 * S) * (3 * S) := Nat.mul_le_mul hge hge
      have hS_sq : S * S ≤ n * (2 * r + 4) := Nat.sqrt_le _
      nlinarith
    change k_n ≤ 2 * S + r at hk_ub
    omega
  refine ⟨hk_ub, ?_, ?_⟩
  · change 2129 * n ≤ 1006 * s + 620 * upperRawXRank C + 2129 * k_n + 620 * (Nat.log 2 (n + 1) + 1) + 1509 * (3 * n / (r - 1))
    by_cases hs : 3 * n ≤ s
    · omega
    · have hfus := (strictSparseDAG11_amgm_fusion_super_two_point_one_one_n (k := k_n) (d := r - 2)
        (by omega) (by rw [hfin]; exact hk_le_n) C hss (by
          have hr1 : (r - 2) + 1 = r - 1 := by omega
          rw [hr1]; exact hres) hcomp).1
      rw [hfin, show (r - 2) + 1 = r - 1 by omega] at hfus
      have hdiv : s / (r - 1) ≤ 3 * n / (r - 1) := Nat.div_le_div_right (by omega)
      omega
  · change 21163 * n ≤ 10000 * s + 6164 * upperRawXRank C + 21163 * k_n + 6164 * (Nat.log 2 (n + 1) + 1) + 15000 * (3 * n / (r - 1))
    by_cases hs : 3 * n ≤ s
    · omega
    · have hfus := (strictSparseDAG11_amgm_fusion_super_two_point_one_one_n (k := k_n) (d := r - 2)
        (by omega) (by rw [hfin]; exact hk_le_n) C hss (by
          have hr1 : (r - 2) + 1 = r - 1 := by omega
          rw [hr1]; exact hres) hcomp).2
      rw [hfin, show (r - 2) + 1 = r - 1 by omega] at hfus
      have hdiv : s / (r - 1) ≤ 3 * n / (r - 1) := Nat.div_le_div_right (by omega)
      omega

/-- Helper: uniform `(k_n, r - 1)`-directional degree resistance for EVERY nonzero linear component
`Tr(α * x^{2^{Nat.sqrt n + 1} - 1})` on prime `n ≥ 1024`. -/
private lemma prime_n_mersenne_uniform_ddr' {n : ℕ} (hn_prime : Nat.Prime n) (hn : 1024 ≤ n)
    {α : GaloisField 2 n} (hα : α ≠ 0) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    IsDirectionalDegResistant
      (fun x : GaloisField 2 n => Algebra.trace F2 (GaloisField 2 n) (α * x ^ (2 ^ (r + 1) - 1)))
      k_n (r - 1) := by
  classical
  let K := GaloisField 2 n
  have hn0 : n ≠ 0 := by omega
  set r := Nat.sqrt n
  have hr_ge : 32 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hr_lt : r + 1 < n := by have hsq := Nat.sqrt_le n; nlinarith
  have hcop_r1 : Nat.Coprime (r + 1) n :=
    (hn_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hr_lt)).symm
  have hcop_pow : Nat.Coprime (2 ^ (r + 1) - 1) (2 ^ n - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, gcd_two_pow_sub_one, hcop_r1.gcd_eq_one]; norm_num
  obtain ⟨β, hβ_ne, hβ_pow⟩ := exists_pow_eq_of_coprime_galoisField hn0 hcop_pow hα
  have hbase_ddr := (prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn).2.1
  dsimp only
  intro a W h hdim hhW hh_ne hdeg
  let mulβ : K →ₗ[F2] K := LinearMap.mulLeft F2 β
  have hmulβ_inj : Function.Injective mulβ := fun x y hxy => mul_left_cancel₀ hβ_ne hxy
  let W' : Submodule F2 K := W.map mulβ
  have hdimW' : Module.finrank F2 W' = Module.finrank F2 W := by
    have hker : LinearMap.ker (mulβ.comp W.subtype) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (hmulβ_inj.comp W.injective_subtype)
    have hrange : LinearMap.range (mulβ.comp W.subtype) = W' := by
      ext y; simp only [W', LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists, exists_prop]; rfl
    have h1 := LinearMap.finrank_range_add_finrank_ker (mulβ.comp W.subtype)
    rw [hrange, hker, finrank_bot, add_zero] at h1; exact h1
  let invW : W' →ₗ[F2] W :=
    { toFun := fun w' => ⟨β⁻¹ * w'.val, by
        rcases Submodule.mem_map.mp w'.2 with ⟨w, hw, hw_eq⟩
        have : β⁻¹ * w'.val = w := by
          rw [← hw_eq]; change β⁻¹ * (β * w) = w; rw [← mul_assoc, inv_mul_cancel₀ hβ_ne, one_mul]
        rwa [this]⟩
      map_add' := fun u v => Subtype.ext (by simp [mul_add])
      map_smul' := fun c u => Subtype.ext (by simp) }
  have hdeg' : IsSumOfAffineProducts (r - 1)
      (fun w' : W' => Algebra.trace F2 K ((β * a + w'.val + β * h) ^ (2 ^ (r + 1) - 1)) +
        Algebra.trace F2 K ((β * a + w'.val) ^ (2 ^ (r + 1) - 1))) := by
    have hcomp := isSumOfAffineProducts_comp_aff hdeg 0 invW
    refine isSumOfAffineProducts_congr hcomp fun w' => ?_
    have hw_eq : β * (invW w').val = w'.val := by
      change β * (β⁻¹ * w'.val) = w'.val; rw [← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul]
    dsimp only
    rw [zero_add, ← hβ_pow, ← mul_pow, ← mul_pow]; simp only [mul_add, hw_eq]; rfl
  exact hbase_ddr (β * a) W' (β * h) (by rw [hdimW']; exact hdim)
    (Submodule.mem_map.mpr ⟨h, hhW, rfl⟩) (mul_ne_zero hβ_ne hh_ne) hdeg'

/-- **COROLLARY 3.3 (MULTI-OUTPUT `n → n` WORLD RECORD `> 3.1163 n - 0.6164 r_x`!):**
Via Module 33's `multi_output_upward_truncation` of `n - 1` upper-layer gates, EVERY arbitrary-depth
`StrictSparseDAG(1, 1)` multi-output circuit computing `F_n(x) = x^{2^{Nat.sqrt n + 1} - 1}` on
prime `n ≥ 1024` obeys:
1. `3135 * n ≤ 1006 * s + 620 * r_x + 2129 * k_n + 620 * d₀ + 1509 * (3 * n / (r - 1)) + 1006`,
2. `31163 * n ≤ 10000 * s + 6164 * r_x + 21163 * k_n + 6164 * d₀ + 15000 * (3 * n / (r - 1)) + 10000`
(**breaking `3 n` at arbitrary unbounded depth for all `r_x < 0.1887 n`!**). -/
theorem strictSparseDAG11_multi_output_amgm_fusion_world_record {n s : ℕ}
    (hn_prime : Nat.Prime n) (hn : 1024 ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s)
    (hss : IsStrictSparseDAG11 C.baseCircuit)
    (hcomp : ∀ x : GaloisField 2 n, C.evalVec x = e (x ^ (2 ^ (Nat.sqrt n + 1) - 1))) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let r_x := upperRawXRank C.baseCircuit
    let d₀ := Nat.log 2 (n + 1) + 1
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    3135 * n ≤ 1006 * s + 620 * r_x + 2129 * k_n + 620 * d₀ + 1509 * (3 * n / (r - 1)) + 1006 ∧
    31163 * n ≤ 10000 * s + 6164 * r_x + 21163 * k_n + 6164 * d₀ + 15000 * (3 * n / (r - 1)) + 10000 := by
  classical
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn0 : n ≠ 0 := by omega
  have hfin : Module.finrank F2 K = n := GaloisField.finrank 2 hn0
  set r := Nat.sqrt n
  set w := 2 * r + 4
  set T_p := Nat.sqrt (n / w)
  set k_n := n / (T_p + 1) + T_p * w + r - 1
  set r_x := upperRawXRank C.baseCircuit
  set d₀ := Nat.log 2 (n + 1) + 1
  have hr32 : 32 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hkn_ub : k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n :=
    (prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn).1
  have hk_lt : k_n + 10 ≤ n := by
    have hr_sq : r * r ≤ n := Nat.sqrt_le n
    have h32r : 32 * r ≤ n := le_trans (Nat.mul_le_mul_right r hr32) hr_sq
    set S := Nat.sqrt (n * (2 * r + 4))
    have h3S : 3 * S ≤ n := by
      by_contra hgt
      have hge : n + 1 ≤ 3 * S := by omega
      have hsq1 : (n + 1) * (n + 1) ≤ (3 * S) * (3 * S) := Nat.mul_le_mul hge hge
      have hS_sq : S * S ≤ n * (2 * r + 4) := Nat.sqrt_le _
      nlinarith
    change k_n ≤ 2 * S + r at hkn_ub
    omega
  have hv_ddr : ∀ v : Fin n → F2, v ≠ 0 →
      IsDirectionalDegResistant (fun x : K => ∑ j : Fin n, v j * C.evalOut x j) k_n (r - 1) := by
    intro v hv_ne
    let linV : K →ₗ[F2] F2 :=
      { toFun := fun y => ∑ j : Fin n, v j * e y j
        map_add' := fun y₁ y₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y => by simp [map_smul, mul_left_comm, Finset.mul_sum] }
    obtain ⟨α, hα_eq⟩ := exists_trace_repr_linear hn0 linV
    have hα_ne : α ≠ 0 := by
      intro hα0; apply hv_ne; funext j₀
      have h0 : linV (e.symm (Pi.single j₀ 1)) = 0 := by rw [hα_eq, hα0, zero_mul, map_zero]
      change (∑ j : Fin n, v j * e (e.symm (Pi.single j₀ 1)) j) = 0 at h0
      rw [e.apply_symm_apply, Finset.sum_eq_single j₀] at h0
      · simpa using h0
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hfn : (fun x : K => ∑ j : Fin n, v j * C.evalOut x j) =
        fun x : K => Algebra.trace F2 K (α * x ^ (2 ^ (r + 1) - 1)) := funext fun x => by
      have hvec := hcomp x
      have h1 : (∑ j : Fin n, v j * C.evalOut x j) = ∑ j : Fin n, v j * e (x ^ (2 ^ (r + 1) - 1)) j :=
        Finset.sum_congr rfl fun j _ => by
          have := congrFun hvec j; dsimp only [MultiOutputAndXorCircuit.evalVec] at this; rw [this]
      rw [h1]; exact hα_eq _
    rw [hfn]
    exact prime_n_mersenne_uniform_ddr' hn_prime hn hα_ne
  -- From Module 33 Theorem 8, `3 * n ≤ 2 * depthGeTwoGates.card + k_n + 2`, hence `n - 1 ≤ depthGeTwoGates.card`!
  have hge2_ge : n - 1 ≤ C.baseCircuit.depthGeTwoGates.card := by
    have hM33 := (arbitrary_depth_multi_output_five_halves_and_beyond hn_prime hn e C hcomp).2.2.1
    change 3 * n ≤ 2 * C.baseCircuit.depthGeTwoGates.card + k_n + 2 at hM33
    omega
  have hge2_uc : C.baseCircuit.IsUpwardClosed C.baseCircuit.depthGeTwoGates :=
    C.baseCircuit.isUpwardClosed_depthGtGates 1
  obtain ⟨T, hT_sub, hT_uc, hT_card⟩ := exists_upwardClosed_subset_card C.baseCircuit hge2_uc hge2_ge
  obtain ⟨v, C', emb, hv_ne, _, _, hC'_eval, hdep, hLR, hLP, _⟩ :=
    multi_output_upward_truncation C hT_uc (by omega)
  have hss' : IsStrictSparseDAG11 C' := fun i => ⟨
    le_trans (Finset.card_le_card_of_injOn emb
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change C.Lp (emb i) (emb j) ≠ 0
        rw [← (hLP i j).1]; exact (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => emb.injective h)) (hss _).1,
    le_trans (Finset.card_le_card_of_injOn emb
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change C.Rp (emb i) (emb j) ≠ 0
        rw [← (hLP i j).2]; exact (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => emb.injective h)) (hss _).2⟩
  have hrx_le : upperRawXRank C' ≤ r_x := by
    apply Submodule.finrank_mono
    unfold upperRawXSubspace
    rw [Submodule.span_le]
    rintro ℓ ⟨i, hi, rfl | rfl⟩
    · have hi2 : emb i ∈ C.baseCircuit.depthGeTwoGates :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hdep i]; exact (Finset.mem_filter.mp hi).2⟩
      rw [(hLR i).1]; exact Submodule.subset_span ⟨emb i, hi2, Or.inl rfl⟩
    · have hi2 : emb i ∈ C.baseCircuit.depthGeTwoGates :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hdep i]; exact (Finset.mem_filter.mp hi).2⟩
      rw [(hLR i).2]; exact Submodule.subset_span ⟨emb i, hi2, Or.inr rfl⟩
  have hcard_s' : (Finset.univ \ T).card = s - (n - 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
      Finset.card_univ, Fintype.card_fin, hT_card]
  have hs_ge_n1 : n - 1 ≤ s := by
    have hle : C.baseCircuit.depthGeTwoGates.card ≤ s := le_trans (Finset.card_le_univ _) (by simp)
    omega
  refine ⟨hkn_ub, ?_, ?_⟩
  · change 3135 * n ≤ 1006 * s + 620 * r_x + 2129 * k_n + 620 * d₀ + 1509 * (3 * n / (r - 1)) + 1006
    by_cases hs' : 3 * n ≤ (Finset.univ \ T).card
    · omega
    · have hfus := (strictSparseDAG11_amgm_fusion_super_two_point_one_one_n (k := k_n) (d := r - 2)
        (by omega) (by rw [hfin]; omega) C' hss' (by
          have hr1 : (r - 2) + 1 = r - 1 := by omega
          rw [hr1]; exact hv_ddr v hv_ne) hC'_eval).1
      rw [hfin, show (r - 2) + 1 = r - 1 by omega] at hfus
      have hdiv : (Finset.univ \ T).card / (r - 1) ≤ 3 * n / (r - 1) := Nat.div_le_div_right (by omega)
      omega
  · change 31163 * n ≤ 10000 * s + 6164 * r_x + 21163 * k_n + 6164 * d₀ + 15000 * (3 * n / (r - 1)) + 10000
    by_cases hs' : 3 * n ≤ (Finset.univ \ T).card
    · omega
    · have hfus := (strictSparseDAG11_amgm_fusion_super_two_point_one_one_n (k := k_n) (d := r - 2)
        (by omega) (by rw [hfin]; omega) C' hss' (by
          have hr1 : (r - 2) + 1 = r - 1 := by omega
          rw [hr1]; exact hv_ddr v hv_ne) hC'_eval).2
      rw [hfin, show (r - 2) + 1 = r - 1 by omega] at hfus
      have hdiv : (Finset.univ \ T).card / (r - 1) ≤ 3 * n / (r - 1) := Nat.div_le_div_right (by omega)
      omega

/-- **COROLLARY 3.4 (DEPTH-2 `StrictSparseDAG(1, 1)` EXACT `3.00 n` LOWER BOUND):**
At depth `≤ 2`, every `U`-gate has depth `2` and therefore `uOutDeg = 0` (`uGe1 = ∅`), giving
`potential3 C ≤ s`, `3 * affDegCodim C.eval (d + 2) ≤ s + 3 * (s / (d + 1))`, and
`3 * n ≤ s + 3 * k_n + 9 * n / (Nat.sqrt n - 1)` on `Tr(x^{2^{Nat.sqrt n + 1} - 1})`! -/
theorem strictSparseDAG11_depth2_exact_three_n {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s d : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (hss : IsStrictSparseDAG11 C) (hD2 : HasDepthAtMost C 2) :
    uGe1 C = ∅ ∧ potential3 C ≤ s ∧
    3 * affDegCodim C.eval (d + 2) ≤ s + 3 * (s / (d + 1)) := by
  have hdepth_le : ∀ i : Fin s, C.gateDepth i ≤ 2 :=
    (AndXorCircuit.hasDepthAtMost_iff_gateDepth_le C (D := 2)).mp hD2
  have huGe1_emp : uGe1 C = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have huU : u ∈ multiParentGates C := (Finset.mem_filter.mp hu).1
    have hu_out : 1 ≤ uOutDeg C u := (Finset.mem_filter.mp hu).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hu_out
    have hu_par_w : u ∈ parentSet C w := (Finset.mem_filter.mp hw).2
    have hpar_u_ne : (parentSet C u).Nonempty := Finset.card_pos.mp (by
      have := (Finset.mem_filter.mp huU).2; omega)
    rcases hpar_u_ne with ⟨p, hp⟩
    have h1 : C.gateDepth p < C.gateDepth u := C.gateDepth_lt_of_dep (Finset.mem_filter.mp hp).2
    have h2 : C.gateDepth u < C.gateDepth w := C.gateDepth_lt_of_dep (Finset.mem_filter.mp hu_par_w).2
    have hp_pos : 1 ≤ C.gateDepth p := C.gateDepth_pos p
    have hw_le : C.gateDepth w ≤ 2 := hdepth_le w
    omega
  have hpot_le_s : potential3 C ≤ s := by
    unfold potential3
    rw [huGe1_emp, Finset.card_empty, mul_zero, zero_add]
    have hdisj : Disjoint (uZero C) (sAct C) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hub := strictSparseDAG11_dynamic_potential_degCodim hd C hss
  have h3div : 3 * (potential3 C / 3) ≤ potential3 C := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ 3
  exact ⟨huGe1_emp, hpot_le_s, by omega⟩

theorem strictSparseDAG11_depth2_trace_three_n {n s : ℕ}
    (hn_prime : Nat.Prime n) (hn : 1024 ≤ n)
    (C : AndXorCircuit (GaloisField 2 n) s) (hss : IsStrictSparseDAG11 C) (hD2 : HasDepthAtMost C 2)
    (hcomp : ∀ x : GaloisField 2 n,
      C.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1))) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    3 * n ≤ s + 3 * k_n + 3 * (3 * n / (r - 1)) := by
  set r := Nat.sqrt n
  set w := 2 * r + 4
  set T := Nat.sqrt (n / w)
  set k_n := n / (T + 1) + T * w + r - 1
  change 3 * n ≤ s + 3 * k_n + 3 * (3 * n / (r - 1))
  by_cases hs : 3 * n ≤ s
  · omega
  · obtain ⟨_, hres, _, _⟩ :=
      prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn
    have hr32 : 32 ≤ r := Nat.le_sqrt.mpr (by omega)
    have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
    have hcod_lb : n ≤ affDegCodim C.eval r + k_n := by
      change IsDirectionalDegResistant
        (fun x : GaloisField 2 n => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1)))
        k_n (r - 1) at hres
      have h1 := finrank_le_affDegCodim_add_of_degResistant (r := r) (by omega) hres
      rw [hfin] at h1
      have hEq : affDegCodim C.eval r =
          affDegCodim (fun x : GaloisField 2 n => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))) r := by
        rw [funext hcomp]
      rwa [hEq]
    have h3 := (strictSparseDAG11_depth2_exact_three_n (d := r - 2) (by omega) C hss hD2).2.2
    rw [show (r - 2) + 2 = r by omega, show (r - 2) + 1 = r - 1 by omega] at h3
    have hdiv : s / (r - 1) ≤ 3 * n / (r - 1) := Nat.div_le_div_right (by omega)
    omega

/-- **COROLLARY 3.5 (BOUNDED-EDGE-DENSITY `|E_DAG| ≤ (p/q) * s` — BOTH `StrictSparseDAG(1, 1)` & GENERAL `r = ∞`!):**
1. **`StrictSparseDAG(1, 1)` (`s ≥ 6/(2+c) n`, beating `3/2 n` for ALL `c < 2`):**
   `q * dagEdgeCount C ≤ p * s → 6 * q * affDegCodim C.eval (d + 2) ≤ (2 * q + p) * s + 6 * q * (s / (d + 1))`.
2. **General `r = ∞` `AndXorCircuit K s` (`s ≥ 4/(3c) n`, beating `3/2 n` for ALL `c < 8/9`):**
   `q * dagEdgeCount C ≤ p * s → 4 * q * n ≤ 3 * p * s + 3 * q * (k + 1)`. -/
theorem bounded_edge_density_strictSparse11_degCodim {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s d p q : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (hss : IsStrictSparseDAG11 C)
    (hedge : q * dagEdgeCount C ≤ p * s) :
    6 * q * affDegCodim C.eval (d + 2) ≤ (2 * q + p) * s + 6 * q * (s / (d + 1)) := by
  have h2U_le_E : 2 * (multiParentGates C).card ≤ dagEdgeCount C := by
    unfold dagEdgeCount
    calc 2 * (multiParentGates C).card
        = ∑ _i ∈ multiParentGates C, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ multiParentGates C, (parentSet C i).card :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin s, (parentSet C i).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hact_le_s : (actGates C).card ≤ s := le_trans (Finset.card_le_univ _) (by simp)
  have h2pot : 2 * potential3 C ≤ 2 * s + dagEdgeCount C := by
    rw [potential3_eq_uGates_add_actGates]; omega
  have hub := strictSparseDAG11_dynamic_potential_degCodim hd C hss
  have h6 : 6 * affDegCodim C.eval (d + 2) ≤ 2 * s + dagEdgeCount C + 6 * (s / (d + 1)) := by
    have h3div : 3 * (potential3 C / 3) ≤ potential3 C := by rw [mul_comm]; exact Nat.div_mul_le_self _ 3
    omega
  have hmul := Nat.mul_le_mul_left q h6
  nlinarith

theorem bounded_edge_density_general_dag_mc_lower_bound {K : Type*} [AddCommGroup K] [Module F2 K]
    [Fintype K] [FiniteDimensional F2 K] {s k p q : ℕ}
    (C : AndXorCircuit K s) {f : K → F2}
    (hk : k + 1 ≤ Module.finrank F2 K) (hf : IsDirectionalDisperser f k)
    (hcomp : ∀ x : K, C.eval x = f x)
    (hedge : q * dagEdgeCount C ≤ p * s) :
    4 * q * Module.finrank F2 K ≤ 3 * p * s + 3 * q * (k + 1) := by
  classical
  have hsink := sink_gate_disperser_mc_lower_bound C hk hf (sinkGates C)
    (fun i hi => by unfold sinkGates at hi; exact (Finset.mem_filter.mp hi).2) hcomp
  -- Every non-sink gate has out-degree ≥ 1, so `s - |sinkGates C| ≤ dagEdgeCount C`!
  have hnonsink_le_E : s - (sinkGates C).card ≤ dagEdgeCount C := by
    have hcard : (Finset.univ \ sinkGates C).card = s - (sinkGates C).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hcard]
    have hswap : dagEdgeCount C =
        ∑ i : Fin s, (Finset.univ.filter fun j : Fin s => i ∈ parentSet C j).card := by
      unfold dagEdgeCount
      simp_rw [Finset.card_filter, Finset.card_eq_sum_ones]
      have h1 : ∀ j : Fin s, (∑ _i ∈ parentSet C j, 1) =
          ∑ i : Fin s, if i ∈ parentSet C j then 1 else 0 := fun j => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap]
    calc (Finset.univ \ sinkGates C).card
        = ∑ _i ∈ Finset.univ \ sinkGates C, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ \ sinkGates C, (Finset.univ.filter fun j : Fin s => i ∈ parentSet C j).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hns : ¬ C.IsSink i := fun hs => (Finset.mem_sdiff.mp hi).2 (by unfold sinkGates; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
          unfold AndXorCircuit.IsSink at hns
          push Not at hns
          rcases hns with ⟨j, hj⟩
          refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          by_cases hL : C.Lp j i = 0
          · exact Or.inr (hj hL)
          · exact Or.inl hL
      _ ≤ ∑ i : Fin s, (Finset.univ.filter fun j : Fin s => i ∈ parentSet C j).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h4 : 4 * Module.finrank F2 K ≤ 3 * (dagEdgeCount C + k + 1) := by omega
  have hmul := Nat.mul_le_mul_left q h4
  nlinarith

end PartC_StrictSparseDAG11PotentialAndAMGMFusion

/-! ============================================================================
    PART D: UNCONDITIONAL GRAPH-THEORETIC `D_2 = 1` `73/111` CUT THEOREM
    (`111 * |K| ≤ 73 * s`) + STRICT-1-PARENT `33/50` COMPANION +
    NON-COLLAPSING `StrictSparseDAG(1, 1)` `111/73 n` & `50/33 n` LOWER BOUNDS
    ============================================================================ -/

section PartD_GraphTheoreticD2One73Over111CutAndCircuitBounds

/-! ### D.1: Induced `D_2` Depth & Co-Parent Graph Machinery -/

/-- Exact maximum number of vertices with `2 ≤ |par(u) ∩ F|` on any directed path inside `F`
ending at `k : ℕ`, for an arbitrary DAG `par : Fin s → Finset (Fin s)`. -/
def d2InSubNat {s : ℕ} (par : Fin s → Finset (Fin s)) (F : Finset (Fin s)) : ℕ → ℕ
  | k =>
    if hk : k < s then
      let i : Fin s := ⟨k, hk⟩
      let prevMax : ℕ :=
        (par i ∩ F).sup fun j =>
          if _ : j.val < k then d2InSubNat par F j.val else 0
      prevMax + if 2 ≤ (par i ∩ F).card then 1 else 0
    else 0
termination_by k => k

/-- Induced `D_2` depth of vertex `i` inside the induced sub-DAG `G[F]`. -/
def d2InSub {s : ℕ} (par : Fin s → Finset (Fin s)) (F : Finset (Fin s)) (i : Fin s) : ℕ :=
  d2InSubNat par F i.val

lemma d2InSub_eq {s : ℕ} (par : Fin s → Finset (Fin s))
    (h_dag : ∀ i j : Fin s, j ∈ par i → j.val < i.val)
    (F : Finset (Fin s)) (i : Fin s) :
    d2InSub par F i =
      (par i ∩ F).sup (fun j => d2InSub par F j) +
      if 2 ≤ (par i ∩ F).card then 1 else 0 := by
  unfold d2InSub
  conv_lhs => rw [d2InSubNat]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]
  congr 1
  refine Finset.sup_congr rfl fun j hj => ?_
  rw [dif_pos (h_dag i j (Finset.mem_inter.mp hj).1)]

/-- If every vertex `u ∈ F` having `2 ≤ |par u ∩ F|` has NO out-neighbor in `F`, then
every vertex `i ∈ F` satisfies `d2InSub par F i ≤ 1`! -/
lemma d2InSub_le_one_of_deg2_sinks {s : ℕ} (par : Fin s → Finset (Fin s))
    (h_dag : ∀ i j : Fin s, j ∈ par i → j.val < i.val)
    (F : Finset (Fin s))
    (hsink : ∀ u ∈ F, 2 ≤ (par u ∩ F).card → ∀ w ∈ F, u ∉ par w) :
    ∀ i ∈ F, d2InSub par F i ≤ 1 := by
  -- First prove every `j ∈ F` that HAS an out-neighbor in `F` satisfies `d2InSub par F j = 0`!
  have hzero : ∀ (k : ℕ) (hk : k < s),
      let j : Fin s := ⟨k, hk⟩
      j ∈ F → (∃ w ∈ F, j ∈ par w) → d2InSub par F j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk j hjF ⟨w, hwF, hjw⟩
      rw [d2InSub_eq par h_dag F j]
      have hnot2 : ¬ (2 ≤ (par j ∩ F).card) := fun h2 => hsink j hjF h2 w hwF hjw
      rw [if_neg hnot2, add_zero]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun p hp => by
        have hp_par : p ∈ par j := (Finset.mem_inter.mp hp).1
        have hpF : p ∈ F := (Finset.mem_inter.mp hp).2
        rw [ih p.val (h_dag j p hp_par) p.isLt hpF ⟨j, hjF, hp_par⟩])
  intro i hiF
  rw [d2InSub_eq par h_dag F i]
  have hsup0 : (par i ∩ F).sup (fun j => d2InSub par F j) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun j hj => by
      rw [hzero j.val j.isLt (Finset.mem_inter.mp hj).2 ⟨i, hiF, (Finset.mem_inter.mp hj).1⟩])
  rw [hsup0, zero_add]
  split_ifs <;> omega

/-- Ordered pair representation `(min x y, max x y)` of an undirected pair `{x, y}`. -/
private def ordPair {s : ℕ} (x y : Fin s) : Fin s × Fin s :=
  if x < y then (x, y) else (y, x)

private lemma ordPair_eq_iff {s : ℕ} {x y a b : Fin s} (hxy : x ≠ y) (hab : a ≠ b) :
    ordPair x y = ordPair a b ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold ordPair
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hab with h2 | h2
  · rw [if_pos h1, if_pos h2, Prod.mk.injEq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨rfl, rfl⟩)
      · exact h
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · rw [if_pos h1, if_neg (not_lt.mpr (le_of_lt h2)), Prod.mk.injEq]
    constructor
    · exact fun ⟨h3, h4⟩ => Or.inr ⟨h3, h4⟩
    · rintro (⟨rfl, rfl⟩ | h)
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact h
  · rw [if_neg (not_lt.mpr (le_of_lt h1)), if_pos h2, Prod.mk.injEq]
    constructor
    · exact fun ⟨h3, h4⟩ => Or.inr ⟨h4, h3⟩
    · rintro (⟨rfl, rfl⟩ | ⟨h3, h4⟩)
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact ⟨h4, h3⟩
  · rw [if_neg (not_lt.mpr (le_of_lt h1)), if_neg (not_lt.mpr (le_of_lt h2)), Prod.mk.injEq]
    constructor
    · exact fun ⟨h3, h4⟩ => Or.inl ⟨h4, h3⟩
    · rintro (⟨h3, h4⟩ | ⟨rfl, rfl⟩)
      · exact ⟨h4, h3⟩
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)

/-- Co-parent adjacency `H_pair` of `par`: distinct `u ≠ w` sharing a common child `v`. -/
private def coParAdj {s : ℕ} (par : Fin s → Finset (Fin s)) (u w : Fin s) : Prop :=
  u ≠ w ∧ ∃ v : Fin s, u ∈ par v ∧ w ∈ par v

private lemma coParAdj_symm {s : ℕ} {par : Fin s → Finset (Fin s)} {u w : Fin s}
    (h : coParAdj par u w) : coParAdj par w u :=
  ⟨h.1.symm, let ⟨v, h1, h2⟩ := h.2; ⟨v, h2, h1⟩⟩

private lemma coParAdj_irrefl {s : ℕ} {par : Fin s → Finset (Fin s)} (u : Fin s) :
    ¬ coParAdj par u u := fun h => h.1 rfl

/-- Undirected edges of `H_pair[A]` encoded as ordered pairs `(u, w)` with `u < w`. -/
private noncomputable def hEdges {s : ℕ} (par : Fin s → Finset (Fin s))
    (A : Finset (Fin s)) : Finset (Fin s × Fin s) := by
  classical
  exact (A ×ˢ A).filter fun p => p.1 < p.2 ∧ coParAdj par p.1 p.2

/-- Neighborhood of `v` in `H_pair[A]`. -/
private noncomputable def hNbrs {s : ℕ} (par : Fin s → Finset (Fin s))
    (A : Finset (Fin s)) (v : Fin s) : Finset (Fin s) := by
  classical
  exact A.filter fun w => coParAdj par v w

private lemma mem_hEdges_iff {s : ℕ} (par : Fin s → Finset (Fin s)) (A : Finset (Fin s))
    (p : Fin s × Fin s) :
    p ∈ hEdges par A ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ coParAdj par p.1 p.2 := by
  classical
  simp [hEdges, and_assoc]

private lemma mem_hNbrs_iff {s : ℕ} (par : Fin s → Finset (Fin s)) (A : Finset (Fin s))
    (v w : Fin s) :
    w ∈ hNbrs par A v ↔ w ∈ A ∧ coParAdj par v w := by
  classical
  simp [hNbrs]

private lemma ordPair_mem_hEdges {s : ℕ} {par : Fin s → Finset (Fin s)} {A : Finset (Fin s)}
    {x y : Fin s} (hx : x ∈ A) (hy : y ∈ A) (hadj : coParAdj par x y) :
    ordPair x y ∈ hEdges par A := by
  rw [mem_hEdges_iff]; unfold ordPair
  rcases lt_or_gt_of_ne hadj.1 with hlt | hlt
  · rw [if_pos hlt]; exact ⟨hx, hy, hlt, hadj⟩
  · rw [if_neg (not_lt.mpr (le_of_lt hlt))]; exact ⟨hy, hx, hlt, coParAdj_symm hadj⟩

private lemma hEdges_univ_card_le {s : ℕ} (par : Fin s → Finset (Fin s))
    (h_deg : ∀ i : Fin s, (par i).card ≤ 2) :
    (hEdges par Finset.univ).card ≤ s := by
  classical
  let rep : Fin s × Fin s → Fin s := fun p =>
    if h : ∃ v : Fin s, p.1 ∈ par v ∧ p.2 ∈ par v then h.choose else p.1
  have hle : (hEdges par Finset.univ).card ≤ (Finset.univ : Finset (Fin s)).card :=
    Finset.card_le_card_of_injOn rep (fun _ _ => Finset.mem_univ _) fun p₁ hp₁ p₂ hp₂ hEq => by
      have hp₁' := (mem_hEdges_iff par Finset.univ p₁).mp (Finset.mem_coe.mp hp₁)
      have hp₂' := (mem_hEdges_iff par Finset.univ p₂).mp (Finset.mem_coe.mp hp₂)
      have hex₁ : ∃ v, p₁.1 ∈ par v ∧ p₁.2 ∈ par v := hp₁'.2.2.2.2
      have hex₂ : ∃ v, p₂.1 ∈ par v ∧ p₂.2 ∈ par v := hp₂'.2.2.2.2
      dsimp only [rep] at hEq
      rw [dif_pos hex₁, dif_pos hex₂] at hEq
      set v := hex₁.choose
      have hv₁ : p₁.1 ∈ par v ∧ p₁.2 ∈ par v := hex₁.choose_spec
      have hv₂ : p₂.1 ∈ par v ∧ p₂.2 ∈ par v := hEq ▸ hex₂.choose_spec
      have hpar₁ : ({p₁.1, p₁.2} : Finset (Fin s)) = par v := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hv₁.1
          · rw [Finset.mem_singleton.mp hx]; exact hv₁.2
        · rw [Finset.card_pair (ne_of_lt hp₁'.2.2.1)]; exact h_deg v
      have hpar₂ : ({p₂.1, p₂.2} : Finset (Fin s)) = par v := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hv₂.1
          · rw [Finset.mem_singleton.mp hx]; exact hv₂.2
        · rw [Finset.card_pair (ne_of_lt hp₂'.2.2.1)]; exact h_deg v
      have hset : ({p₁.1, p₁.2} : Finset (Fin s)) = {p₂.1, p₂.2} := hpar₁.trans hpar₂.symm
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin s)) := hset ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin s)) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hm1 with h11 | h12 <;>
        rcases Finset.mem_insert.mp hm2 with h21 | h22
      · rw [h11, h21] at hp₁'; exact absurd hp₁'.2.2.1 (lt_irrefl _)
      · rw [Finset.mem_singleton] at h22; exact Prod.ext h11 h22
      · rw [Finset.mem_singleton] at h12
        rw [h12, h21] at hp₁'; exact absurd (lt_trans hp₁'.2.2.1 hp₂'.2.2.1) (lt_irrefl _)
      · rw [Finset.mem_singleton] at h12 h22
        rw [h12, h22] at hp₁'; exact absurd hp₁'.2.2.1 (lt_irrefl _)
  simpa using hle

private lemma hEdges_erase_add_deg_le {s : ℕ} (par : Fin s → Finset (Fin s))
    (A : Finset (Fin s)) {v : Fin s} (hv : v ∈ A) :
    (hEdges par (A.erase v)).card + (hNbrs par A v).card ≤ (hEdges par A).card := by
  classical
  have hsub : hEdges par (A.erase v) ⊆ hEdges par A := by
    intro p hp; rw [mem_hEdges_iff] at hp ⊢
    exact ⟨Finset.mem_of_mem_erase hp.1, Finset.mem_of_mem_erase hp.2.1, hp.2.2⟩
  have hdiff : (hEdges par (A.erase v)).card + (hEdges par A \ hEdges par (A.erase v)).card =
      (hEdges par A).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have := Finset.card_le_card hsub; omega
  have hnbr_le : (hNbrs par A v).card ≤ (hEdges par A \ hEdges par (A.erase v)).card := by
    refine Finset.card_le_card_of_injOn (fun w => ordPair v w) ?_ ?_
    · intro w hw
      have hw' := (mem_hNbrs_iff par A v w).mp (Finset.mem_coe.mp hw)
      refine Finset.mem_sdiff.mpr ⟨ordPair_mem_hEdges hv hw'.1 hw'.2, fun hmem => ?_⟩
      have hm := (mem_hEdges_iff par (A.erase v) _).mp hmem
      dsimp only [ordPair] at hm
      split_ifs at hm
      · exact (Finset.mem_erase.mp hm.1).1 rfl
      · exact (Finset.mem_erase.mp hm.2.1).1 rfl
    · intro w₁ hw₁ w₂ hw₂ hEq
      have h1 := (mem_hNbrs_iff par A v w₁).mp (Finset.mem_coe.mp hw₁)
      have h2 := (mem_hNbrs_iff par A v w₂).mp (Finset.mem_coe.mp hw₂)
      rcases (ordPair_eq_iff h1.2.1 h2.2.1).mp hEq with ⟨_, rfl⟩ | ⟨hvw, _⟩
      · rfl
      · exact absurd hvw h2.2.1
  omega

/-- Greedy deletion of `deg ≥ 3` vertices in `H_pair` leaves `A ⊆ Finset.univ` with
`Δ(H_pair[A]) ≤ 2` and `|E(H_pair[A])| + 3 * (s - |A|) ≤ s`. -/
private lemma greedy_delete_deg_ge_three {s : ℕ} (par : Fin s → Finset (Fin s))
    (h_deg : ∀ i : Fin s, (par i).card ≤ 2) :
    ∃ A : Finset (Fin s),
      (∀ v ∈ A, (hNbrs par A v).card ≤ 2) ∧
      (hEdges par A).card + 3 * (s - A.card) ≤ s := by
  have hgen : ∀ (k : ℕ) (A : Finset (Fin s)), A.card = k →
      ∃ B : Finset (Fin s), B ⊆ A ∧
        (∀ v ∈ B, (hNbrs par B v).card ≤ 2) ∧
        (hEdges par B).card + 3 * (A.card - B.card) ≤ (hEdges par A).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hAk
      by_cases h3 : ∃ v ∈ A, 3 ≤ (hNbrs par A v).card
      · rcases h3 with ⟨v, hvA, hv3⟩
        set A' := A.erase v
        have hA'_card : A'.card + 1 = A.card := Finset.card_erase_add_one hvA
        obtain ⟨B, hBA', hBdeg, hBedg⟩ := ih A'.card (by omega) A' rfl
        have hdrop : (hEdges par A').card + (hNbrs par A v).card ≤ (hEdges par A).card :=
          hEdges_erase_add_deg_le par A hvA
        have hB_le_A' : B.card ≤ A'.card := Finset.card_le_card hBA'
        exact ⟨B, hBA'.trans (Finset.erase_subset v A), hBdeg, by omega⟩
      · push Not at h3
        exact ⟨A, Finset.Subset.refl A, fun v hv => by have := h3 v hv; omega, by simp⟩
  obtain ⟨A, _, hAdeg, hAedg⟩ := hgen s Finset.univ (by simp)
  have hEu := hEdges_univ_card_le par h_deg
  have hU : (Finset.univ : Finset (Fin s)).card = s := by simp
  rw [hU] at hAedg
  exact ⟨A, hAdeg, le_trans hAedg hEu⟩

/-- **20-LINE STRONG INDUCTION (`triangleFree_maxDeg2_indep_bound`):**
Every triangle-free induced subgraph `H_pair[B]` with max degree `≤ 2` has an independent set
`I ⊆ B` obeying `3 * B.card ≤ 5 * I.card + (hEdges par B).card` (tight at `C_5`)! -/
private lemma triangleFree_maxDeg2_indep_bound {s : ℕ} (par : Fin s → Finset (Fin s)) :
    ∀ (k : ℕ) (B : Finset (Fin s)), B.card = k →
      (∀ v ∈ B, (hNbrs par B v).card ≤ 2) →
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, coParAdj par x y → coParAdj par y z → ¬ coParAdj par x z) →
      ∃ I : Finset (Fin s), I ⊆ B ∧
        (∀ x ∈ I, ∀ y ∈ I, ¬ coParAdj par x y) ∧
        3 * B.card ≤ 5 * I.card + (hEdges par B).card := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B hBk hBdeg hBtf
    by_cases hBemp : B = ∅
    · subst hBemp; exact ⟨∅, Finset.Subset.refl _, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    -- Case 1: Some vertex `v ∈ B` has degree `0` in `B`.
    by_cases hdeg0 : ∃ v ∈ B, (hNbrs par B v).card = 0
    · rcases hdeg0 with ⟨v, hvB, hv0⟩
      let B' := B.erase v
      have hB'_sub : B' ⊆ B := Finset.erase_subset v B
      have hB'_card : B'.card + 1 = B.card := Finset.card_erase_add_one hvB
      obtain ⟨I', hI'B', hI'ind, hI'bnd⟩ := ih B'.card (by omega) B' rfl
        (fun x hx => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hB'_sub))
          (hBdeg x (hB'_sub hx)))
        (fun x hx y hy z hz => hBtf x (hB'_sub hx) y (hB'_sub hy) z (hB'_sub hz))
      have hv_notI' : v ∉ I' := fun hv => (Finset.mem_erase.mp (hI'B' hv)).1 rfl
      have hE_le : (hEdges par B').card ≤ (hEdges par B).card :=
        Finset.card_le_card fun p hp => by
          rw [mem_hEdges_iff] at hp ⊢; exact ⟨hB'_sub hp.1, hB'_sub hp.2.1, hp.2.2⟩
      refine ⟨insert v I', Finset.insert_subset hvB (hI'B'.trans hB'_sub), ?_, ?_⟩
      · intro x hx y hy hadj
        have hv_no_nbr : ∀ w ∈ B, ¬ coParAdj par v w := fun w hwB hvw => by
          have hpos : 0 < (hNbrs par B v).card :=
            Finset.card_pos.mpr ⟨w, (mem_hNbrs_iff par B v w).mpr ⟨hwB, hvw⟩⟩
          omega
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact coParAdj_irrefl _ hadj
        · exact hv_no_nbr y (hB'_sub (hI'B' hy')) hadj
        · exact hv_no_nbr x (hB'_sub (hI'B' hx')) (coParAdj_symm hadj)
        · exact hI'ind x hx' y hy' hadj
      · rw [Finset.card_insert_of_notMem hv_notI']; omega
    -- Case 2: Some vertex `v ∈ B` has degree `1` in `B`.
    by_cases hdeg1 : ∃ v ∈ B, (hNbrs par B v).card = 1
    · rcases hdeg1 with ⟨v, hvB, hv1⟩
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hv1
      have hu_mem : u ∈ hNbrs par B v := by rw [hu_eq]; exact Finset.mem_singleton_self u
      have huB : u ∈ B := ((mem_hNbrs_iff par B v u).mp hu_mem).1
      have hvu_adj : coParAdj par v u := ((mem_hNbrs_iff par B v u).mp hu_mem).2
      set B' := (B.erase v).erase u
      have hB'_sub : B' ⊆ B := (Finset.erase_subset u _).trans (Finset.erase_subset v B)
      have hu_in_ev : u ∈ B.erase v := Finset.mem_erase.mpr ⟨hvu_adj.1.symm, huB⟩
      have hB'_card : B'.card + 2 = B.card := by
        have h1 : B'.card + 1 = (B.erase v).card := Finset.card_erase_add_one hu_in_ev
        have h2 := Finset.card_erase_add_one hvB
        omega
      obtain ⟨I', hI'B', hI'ind, hI'bnd⟩ := ih B'.card (by omega) B' rfl
        (fun x hx => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hB'_sub))
          (hBdeg x (hB'_sub hx)))
        (fun x hx y hy z hz => hBtf x (hB'_sub hx) y (hB'_sub hy) z (hB'_sub hz))
      have hv_notI' : v ∉ I' := fun hv => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hI'B' hv))).1 rfl
      have hE_drop : (hEdges par B').card + 1 ≤ (hEdges par B).card := by
        have h1 := hEdges_erase_add_deg_le par B hvB
        have h2 : (hEdges par B').card ≤ (hEdges par (B.erase v)).card :=
          Finset.card_le_card fun p hp => by
            rw [mem_hEdges_iff] at hp ⊢
            exact ⟨Finset.mem_of_mem_erase hp.1, Finset.mem_of_mem_erase hp.2.1, hp.2.2⟩
        omega
      refine ⟨insert v I', Finset.insert_subset hvB (hI'B'.trans hB'_sub), ?_, ?_⟩
      · intro x hx y hy hadj
        have hv_no_B' : ∀ w ∈ B', ¬ coParAdj par v w := fun w hwB' hvw => by
          have hw_nbr : w ∈ hNbrs par B v := (mem_hNbrs_iff par B v w).mpr ⟨hB'_sub hwB', hvw⟩
          rw [hu_eq, Finset.mem_singleton] at hw_nbr
          exact (Finset.mem_erase.mp hwB').1 hw_nbr
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact coParAdj_irrefl _ hadj
        · exact hv_no_B' y (hI'B' hy') hadj
        · exact hv_no_B' x (hI'B' hx') (coParAdj_symm hadj)
        · exact hI'ind x hx' y hy' hadj
      · rw [Finset.card_insert_of_notMem hv_notI']; omega
    -- Case 3: EVERY `v ∈ B` has degree `2` in `B`! Deleting `{v, u, w}` drops `3` vertices & `≥ 4` edges!
    · push Not at hdeg0 hdeg1
      have hall2 : ∀ x ∈ B, (hNbrs par B x).card = 2 := fun x hx => by
        have hle := hBdeg x hx; have h0 := hdeg0 x hx; have h1 := hdeg1 x hx; omega
      obtain ⟨v, hvB⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
      obtain ⟨u, w, huw_ne, hNv_eq⟩ := Finset.card_eq_two.mp (hall2 v hvB)
      have hu_nbr : u ∈ hNbrs par B v := by rw [hNv_eq]; exact Finset.mem_insert_self _ _
      have hw_nbr : w ∈ hNbrs par B v := by rw [hNv_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have huB : u ∈ B := ((mem_hNbrs_iff par B v u).mp hu_nbr).1
      have hwB : w ∈ B := ((mem_hNbrs_iff par B v w).mp hw_nbr).1
      have hvu : coParAdj par v u := ((mem_hNbrs_iff par B v u).mp hu_nbr).2
      have hvw : coParAdj par v w := ((mem_hNbrs_iff par B v w).mp hw_nbr).2
      have hnot_uw : ¬ coParAdj par u w := fun huw => hBtf u huB v hvB w hwB (coParAdj_symm hvu) hvw huw
      -- `u` has a second neighbor `u' ∈ B` (`u' ≠ v`), and `w` has a second neighbor `w' ∈ B` (`w' ≠ v`)!
      have hv_in_Nu : v ∈ hNbrs par B u := (mem_hNbrs_iff par B u v).mpr ⟨hvB, coParAdj_symm hvu⟩
      have hu'_ex : ((hNbrs par B u).erase v).Nonempty := Finset.card_pos.mp (by
        have h1 := Finset.card_erase_add_one hv_in_Nu; have h2 := hall2 u huB; omega)
      obtain ⟨u', hu'_mem⟩ := hu'_ex
      have hu'_ne_v : u' ≠ v := (Finset.mem_erase.mp hu'_mem).1
      have hu'B : u' ∈ B := ((mem_hNbrs_iff par B u u').mp (Finset.mem_of_mem_erase hu'_mem)).1
      have huu' : coParAdj par u u' := ((mem_hNbrs_iff par B u u').mp (Finset.mem_of_mem_erase hu'_mem)).2
      have hv_in_Nw : v ∈ hNbrs par B w := (mem_hNbrs_iff par B w v).mpr ⟨hvB, coParAdj_symm hvw⟩
      have hw'_ex : ((hNbrs par B w).erase v).Nonempty := Finset.card_pos.mp (by
        have h1 := Finset.card_erase_add_one hv_in_Nw; have h2 := hall2 w hwB; omega)
      obtain ⟨w', hw'_mem⟩ := hw'_ex
      have hw'_ne_v : w' ≠ v := (Finset.mem_erase.mp hw'_mem).1
      have hw'B : w' ∈ B := ((mem_hNbrs_iff par B w w').mp (Finset.mem_of_mem_erase hw'_mem)).1
      have hww' : coParAdj par w w' := ((mem_hNbrs_iff par B w w').mp (Finset.mem_of_mem_erase hw'_mem)).2
      have hu_ne_w' : u ≠ w' := fun h => hnot_uw (coParAdj_symm (h ▸ hww'))
      -- Recurse on `B' := ((B.erase v).erase u).erase w`!
      set B' := ((B.erase v).erase u).erase w
      have hB'_sub : B' ⊆ B :=
        (Finset.erase_subset w _).trans ((Finset.erase_subset u _).trans (Finset.erase_subset v B))
      have hu_in_1 : u ∈ B.erase v := Finset.mem_erase.mpr ⟨hvu.1.symm, huB⟩
      have hw_in_2 : w ∈ (B.erase v).erase u :=
        Finset.mem_erase.mpr ⟨huw_ne.symm, Finset.mem_erase.mpr ⟨hvw.1.symm, hwB⟩⟩
      have hB'_card : B'.card + 3 = B.card := by
        have h1 : B'.card + 1 = ((B.erase v).erase u).card := Finset.card_erase_add_one hw_in_2
        have h2 := Finset.card_erase_add_one hu_in_1
        have h3 := Finset.card_erase_add_one hvB
        omega
      obtain ⟨I', hI'B', hI'ind, hI'bnd⟩ := ih B'.card (by omega) B' rfl
        (fun x hx => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hB'_sub))
          (hBdeg x (hB'_sub hx)))
        (fun x hx y hy z hz => hBtf x (hB'_sub hx) y (hB'_sub hy) z (hB'_sub hz))
      have hv_notI' : v ∉ I' := fun hv =>
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hI'B' hv)))).1 rfl
      -- The 4 edges `{ordPair v u, ordPair v w, ordPair u u', ordPair w w'}` are pairwise distinct and all dropped!
      let e1 := ordPair v u
      let e2 := ordPair v w
      let e3 := ordPair u u'
      let e4 := ordPair w w'
      have he12 : e1 ≠ e2 := fun h => by
        rcases (ordPair_eq_iff hvu.1 hvw.1).mp h with ⟨_, h⟩ | ⟨h, _⟩
        · exact huw_ne h
        · exact hvw.1 h
      have he13 : e1 ≠ e3 := fun h => by
        rcases (ordPair_eq_iff hvu.1 huu'.1).mp h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hvu.1 h
        · exact hu'_ne_v h.symm
      have he14 : e1 ≠ e4 := fun h => by
        rcases (ordPair_eq_iff hvu.1 hww'.1).mp h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hvw.1 h
        · exact hw'_ne_v h.symm
      have he23 : e2 ≠ e3 := fun h => by
        rcases (ordPair_eq_iff hvw.1 huu'.1).mp h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hvu.1 h
        · exact hu'_ne_v h.symm
      have he24 : e2 ≠ e4 := fun h => by
        rcases (ordPair_eq_iff hvw.1 hww'.1).mp h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hvw.1 h
        · exact hw'_ne_v h.symm
      have he34 : e3 ≠ e4 := fun h => by
        rcases (ordPair_eq_iff huu'.1 hww'.1).mp h with ⟨h, _⟩ | ⟨h, _⟩
        · exact huw_ne h
        · exact hu_ne_w' h
      let S4 : Finset (Fin s × Fin s) := {e1, e2, e3, e4}
      have hS4_card : S4.card = 4 := by
        simp only [S4, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
          he12, he13, he14, he23, he24, he34, or_self, not_false_eq_true, Finset.card_singleton]
      have hE_sub : hEdges par B' ⊆ hEdges par B := fun p hp => by
        rw [mem_hEdges_iff] at hp ⊢; exact ⟨hB'_sub hp.1, hB'_sub hp.2.1, hp.2.2⟩
      have hS4_sub : S4 ⊆ hEdges par B \ hEdges par B' := by
        have hnot_in : ∀ (x y : Fin s), x ∉ B' → ordPair x y ∉ hEdges par B' := fun x y hx hm => by
          have hm' := (mem_hEdges_iff par B' _).mp hm
          unfold ordPair at hm'; split_ifs at hm'
          · exact hx hm'.1
          · exact hx hm'.2.1
        have hv_notB' : v ∉ B' := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).1 rfl
        have hu_notB' : u ∉ B' := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
        have hw_notB' : w ∉ B' := fun h => (Finset.mem_erase.mp h).1 rfl
        intro p hp
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨ordPair_mem_hEdges hvB huB hvu, hnot_in v u hv_notB'⟩
        · exact Finset.mem_sdiff.mpr ⟨ordPair_mem_hEdges hvB hwB hvw, hnot_in v w hv_notB'⟩
        · exact Finset.mem_sdiff.mpr ⟨ordPair_mem_hEdges huB hu'B huu', hnot_in u u' hu_notB'⟩
        · exact Finset.mem_sdiff.mpr ⟨ordPair_mem_hEdges hwB hw'B hww', hnot_in w w' hw_notB'⟩
      have hE_drop : (hEdges par B').card + 4 ≤ (hEdges par B).card := by
        have h1 : (hEdges par B').card + (hEdges par B \ hEdges par B').card = (hEdges par B).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE_sub]
          have := Finset.card_le_card hE_sub; omega
        have h2 := Finset.card_le_card hS4_sub
        rw [hS4_card] at h2; omega
      refine ⟨insert v I', Finset.insert_subset hvB (hI'B'.trans hB'_sub), ?_, ?_⟩
      · intro x hx y hy hadj
        have hv_no_B' : ∀ z ∈ B', ¬ coParAdj par v z := fun z hzB' hvz => by
          have hz_nbr : z ∈ hNbrs par B v := (mem_hNbrs_iff par B v z).mpr ⟨hB'_sub hzB', hvz⟩
          rw [hNv_eq, Finset.mem_insert, Finset.mem_singleton] at hz_nbr
          rcases hz_nbr with rfl | rfl
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzB')).1 rfl
          · exact (Finset.mem_erase.mp hzB').1 rfl
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact coParAdj_irrefl _ hadj
        · exact hv_no_B' y (hI'B' hy') hadj
        · exact hv_no_B' x (hI'B' hx') (coParAdj_symm hadj)
        · exact hI'ind x hx' y hy' hadj
      · rw [Finset.card_insert_of_notMem hv_notI']; omega

/-- Generic greedy independent-set bound for any symmetric conflict relation of max degree `≤ D`. -/
private lemma greedy_indep_of_maxDeg {α : Type*} [DecidableEq α]
    (conflict : α → α → Prop) [DecidableRel conflict]
    (h_symm : ∀ x y, conflict x y → conflict y x) (D : ℕ) :
    ∀ (k : ℕ) (U : Finset α), U.card = k →
      (∀ x ∈ U, (U.filter fun y => y ≠ x ∧ conflict x y).card ≤ D) →
      ∃ S : Finset α, S ⊆ U ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ conflict x y) ∧
        U.card ≤ (D + 1) * S.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U hUk hUdeg
    by_cases hUemp : U = ∅
    · subst hUemp; exact ⟨∅, Finset.Subset.refl _, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    obtain ⟨x, hxU⟩ := Finset.nonempty_iff_ne_empty.mpr hUemp
    let N := U.filter fun y => y ≠ x ∧ conflict x y
    let U' := U \ insert x N
    have hU'_sub : U' ⊆ U := Finset.sdiff_subset
    have hx_notU' : x ∉ U' := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
    have hU'_lt : U'.card < U.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU'_sub, fun hEq => hx_notU' (hEq ▸ hxU)⟩)
    obtain ⟨S', hS'U', hS'ind, hS'bnd⟩ := ih U'.card (by omega) U' rfl fun y hy =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hU'_sub)) (hUdeg y (hU'_sub hy))
    have hx_notS' : x ∉ S' := fun h => hx_notU' (hS'U' h)
    have hdrop : U.card ≤ U'.card + (D + 1) := by
      have h1 : U.card ≤ U'.card + (insert x N).card := by
        have hu : U ⊆ U' ∪ insert x N := fun y hy => by
          by_cases hm : y ∈ insert x N
          · exact Finset.mem_union_right _ hm
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hm⟩)
        exact le_trans (Finset.card_le_card hu) (Finset.card_union_le _ _)
      have h2 : (insert x N).card ≤ N.card + 1 := Finset.card_insert_le _ _
      have h3 : N.card ≤ D := hUdeg x hxU
      omega
    refine ⟨insert x S', Finset.insert_subset hxU (hS'U'.trans hU'_sub), ?_, ?_⟩
    · intro a ha b hb hab hconf
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hab rfl
      · exact (Finset.mem_sdiff.mp (hS'U' hb')).2
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hU'_sub (hS'U' hb'), hab.symm, hconf⟩))
      · exact (Finset.mem_sdiff.mp (hS'U' ha')).2
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hU'_sub (hS'U' ha'), hab, h_symm _ _ hconf⟩))
      · exact hS'ind a ha' b hb' hab hconf
    · rw [Finset.card_insert_of_notMem hx_notS', mul_add, mul_one]; omega

/-- Number of strictly ordered pairs `(x, y)` (`x < y`) in a `3`-element finset `T` is `3`. -/
private lemma card_lt_pairs_eq_three {s : ℕ} {T : Finset (Fin s)} (hT : T.card = 3) :
    ((T ×ˢ T).filter fun p => p.1 < p.2).card = 3 := by
  let L := (T ×ˢ T).filter fun p => p.1 < p.2
  let G := (T ×ˢ T).filter fun p => p.2 < p.1
  let D := (T ×ˢ T).filter fun p => p.1 = p.2
  have hLG : L.card = G.card :=
    Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        simp only [L, G, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simp_all)
      (fun p hp => ⟨(p.2, p.1), by
        simp only [L, G, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
  have hD : D.card = T.card :=
    Finset.card_bij (fun p _ => p.1)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h => by
        have e1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
        have e2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (by rw [← e1, ← e2, h]))
      (fun x hx => ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
  have hd1 : Disjoint L G := Finset.disjoint_left.mpr fun p h1 h2 =>
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd2 : Disjoint (L ∪ G) D := Finset.disjoint_left.mpr fun p h1 h2 => by
    have heq := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · exact ne_of_lt (Finset.mem_filter.mp h).2 heq
    · exact ne_of_gt (Finset.mem_filter.mp h).2 heq
  have hun : (L ∪ G) ∪ D = T ×ˢ T := by
    ext p
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
  have htot := Finset.card_union_of_disjoint hd2
  rw [hun, Finset.card_union_of_disjoint hd1, Finset.card_product, hLG, hD, hT] at htot
  change L.card = 3; omega

/-! ### D.2: Unified Core Engine for BOTH `73/111` (`D_2 = 1`) & `33/50` (`D_2 = 1` + Strict-1-Parent) -/

private def dagOutNbrs {s : ℕ} (par : Fin s → Finset (Fin s)) (v : Fin s) : Finset (Fin s) :=
  Finset.univ.filter fun w => v ∈ par w

private def dagTargets {s : ℕ} (par : Fin s → Finset (Fin s)) (e : Fin s × Fin s) : Finset (Fin s) :=
  Finset.univ.filter fun v => e.1 ∈ par v ∧ e.2 ∈ par v

private def dagTriEdges {s : ℕ} (T : Finset (Fin s)) : Finset (Fin s × Fin s) :=
  (T ×ˢ T).filter fun p => p.1 < p.2

/-- Clean modular carrier for the isolated-`K_3` + triangle-free decomposition and bad-edge bound
of a max-in-degree-2 DAG. -/
private structure DagTriDecomp {s : ℕ} (par : Fin s → Finset (Fin s)) where
  A : Finset (Fin s)
  T_set : Finset (Finset (Fin s))
  I_tf : Finset (Fin s)
  BadTE : Finset (Fin s × Fin s)
  hT_subA : ∀ T ∈ T_set, T ⊆ A
  hT_card : ∀ T ∈ T_set, T.card = 3
  hT_isolated : ∀ T ∈ T_set, ∀ u ∈ T, ∀ w ∈ A, coParAdj par u w → w ∈ T
  hT_disj : ∀ T₁ ∈ T_set, ∀ T₂ ∈ T_set, T₁ ≠ T₂ → Disjoint T₁ T₂
  hItf_subA : I_tf ⊆ A
  hItf_disj : ∀ T ∈ T_set, Disjoint I_tf T
  hItf_ind : ∀ x ∈ I_tf, ∀ y ∈ I_tf, ¬ coParAdj par x y
  h3t_le : 3 * T_set.card ≤ s
  hBase_ineq : 5 * s + (s - 3 * T_set.card) ≤ 15 * (I_tf.card + T_set.card)
  hTE_disj : ∀ T₁ ∈ T_set, ∀ T₂ ∈ T_set, T₁ ≠ T₂ → Disjoint (dagTriEdges T₁) (dagTriEdges T₂)
  htargets_disj : ∀ e₁ ∈ T_set.biUnion dagTriEdges, ∀ e₂ ∈ T_set.biUnion dagTriEdges,
    e₁ ≠ e₂ → Disjoint (dagTargets par e₁) (dagTargets par e₂)
  hBadTE_le : BadTE.card ≤ 6 * (s - 3 * T_set.card)
  hGood_spec : ∀ e ∈ (T_set.biUnion dagTriEdges) \ BadTE,
    ∃ x : Fin s, dagTargets par e = {x} ∧ x ∈ T_set.biUnion id ∧
      (dagOutNbrs par x).card = 2 ∧ ∀ c ∈ dagOutNbrs par x, c ∈ T_set.biUnion id

/-- Steps 1–4: Build `DagTriDecomp par` for ANY max-in-degree-2 DAG `par`. -/
private lemma exists_dagTriDecomp {s : ℕ} (par : Fin s → Finset (Fin s))
    (h_deg : ∀ i : Fin s, (par i).card ≤ 2) :
    Nonempty (DagTriDecomp par) := by
  classical
  obtain ⟨A, hAdeg, hAedg⟩ := greedy_delete_deg_ge_three par h_deg
  let T_set : Finset (Finset (Fin s)) :=
    (A.powersetCard 3).filter fun T => ∀ u ∈ T, ∀ w ∈ T, u ≠ w → coParAdj par u w
  have hT_subA : ∀ T ∈ T_set, T ⊆ A := fun T hT => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
  have hT_card : ∀ T ∈ T_set, T.card = 3 := fun T hT => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
  have hT_clq : ∀ T ∈ T_set, ∀ u ∈ T, ∀ w ∈ T, u ≠ w → coParAdj par u w :=
    fun T hT => (Finset.mem_filter.mp hT).2
  have hT_isolated : ∀ T ∈ T_set, ∀ u ∈ T, ∀ w ∈ A, coParAdj par u w → w ∈ T := by
    intro T hT u huT w hwA huw
    have hsub : T.erase u ⊆ hNbrs par A u := fun z hz =>
      (mem_hNbrs_iff par A u z).mpr
        ⟨hT_subA T hT (Finset.mem_of_mem_erase hz), hT_clq T hT u huT z (Finset.mem_of_mem_erase hz)
          (Finset.mem_erase.mp hz).1.symm⟩
    have hcard_er : (T.erase u).card = 2 := by
      have h1 := Finset.card_erase_add_one huT; have h2 := hT_card T hT; omega
    have hEq : T.erase u = hNbrs par A u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er]; exact hAdeg u (hT_subA T hT huT))
    exact Finset.mem_of_mem_erase (by rw [hEq]; exact (mem_hNbrs_iff par A u w).mpr ⟨hwA, huw⟩)
  have hT_disj : ∀ T₁ ∈ T_set, ∀ T₂ ∈ T_set, T₁ ≠ T₂ → Disjoint T₁ T₂ := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Finset.disjoint_left]; intro u hu₁ hu₂
    apply hne; ext w
    constructor
    · intro hw₁; by_cases hwu : w = u
      · exact hwu ▸ hu₂
      · exact hT_isolated T₂ hT₂ u hu₂ w (hT_subA T₁ hT₁ hw₁) (hT_clq T₁ hT₁ u hu₁ w hw₁ (Ne.symm hwu))
    · intro hw₂; by_cases hwu : w = u
      · exact hwu ▸ hu₁
      · exact hT_isolated T₁ hT₁ u hu₁ w (hT_subA T₂ hT₂ hw₂) (hT_clq T₂ hT₂ u hu₂ w hw₂ (Ne.symm hwu))
  let A_tri : Finset (Fin s) := T_set.biUnion id
  let A_tf : Finset (Fin s) := A \ A_tri
  let B_out : Finset (Fin s) := Finset.univ \ A_tri
  set t₃ := T_set.card
  set δ₃ := B_out.card
  have hAtri_subA : A_tri ⊆ A := fun v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨T, hT, hvT⟩; exact hT_subA T hT hvT
  have hAtri_card : A_tri.card = 3 * t₃ := by
    change (T_set.biUnion fun T => T).card = 3 * t₃
    rw [Finset.card_biUnion (fun T₁ hT₁ T₂ hT₂ hne => hT_disj T₁ hT₁ T₂ hT₂ hne)]
    calc ∑ T ∈ T_set, T.card = ∑ _T ∈ T_set, 3 := Finset.sum_congr rfl fun T hT => hT_card T hT
      _ = 3 * t₃ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h3t_le : 3 * t₃ ≤ s := by
    rw [← hAtri_card]; exact le_trans (Finset.card_le_univ _) (by simp)
  have hδ₃_eq : δ₃ = s - 3 * t₃ := by
    change (Finset.univ \ A_tri).card = s - 3 * t₃
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hAtri_card]
  have hA_split : A.card = 3 * t₃ + A_tf.card := by
    have hsd : A_tf.card = A.card - A_tri.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAtri_subA]
    have hle : A_tri.card ≤ A.card := Finset.card_le_card hAtri_subA
    omega
  have hTE_eq : hEdges par A_tri = T_set.biUnion dagTriEdges := by
    ext p
    conv_lhs => rw [mem_hEdges_iff]
    conv_rhs => rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨hp1, hp2, hlt, hadj⟩
      rcases Finset.mem_biUnion.mp hp1 with ⟨T, hT, h1T⟩
      have h2T : p.2 ∈ T := hT_isolated T hT p.1 h1T p.2 (hAtri_subA hp2) hadj
      exact ⟨T, hT, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1T, h2T⟩, hlt⟩⟩
    · rintro ⟨T, hT, hpT⟩
      have h12 := Finset.mem_product.mp (Finset.mem_filter.mp hpT).1
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpT).2
      exact ⟨Finset.mem_biUnion.mpr ⟨T, hT, h12.1⟩, Finset.mem_biUnion.mpr ⟨T, hT, h12.2⟩,
        hlt, hT_clq T hT p.1 h12.1 p.2 h12.2 (ne_of_lt hlt)⟩
  have hTE_disj : ∀ T₁ ∈ T_set, ∀ T₂ ∈ T_set, T₁ ≠ T₂ → Disjoint (dagTriEdges T₁) (dagTriEdges T₂) := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    exact Finset.disjoint_left.mp (hT_disj T₁ hT₁ T₂ hT₂ hne)
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
  let TE := T_set.biUnion dagTriEdges
  have hTE_card : TE.card = 3 * t₃ := by
    change (T_set.biUnion dagTriEdges).card = 3 * t₃
    rw [Finset.card_biUnion hTE_disj]
    calc ∑ T ∈ T_set, (dagTriEdges T).card
        = ∑ _T ∈ T_set, 3 := Finset.sum_congr rfl fun T hT => card_lt_pairs_eq_three (hT_card T hT)
      _ = 3 * t₃ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hEA_eq : hEdges par A = hEdges par A_tri ∪ hEdges par A_tf := by
    ext p; rw [Finset.mem_union, mem_hEdges_iff, mem_hEdges_iff, mem_hEdges_iff]
    constructor
    · rintro ⟨h1A, h2A, hlt, hadj⟩
      by_cases h1 : p.1 ∈ A_tri
      · rcases Finset.mem_biUnion.mp h1 with ⟨T, hT, h1T⟩
        exact Or.inl ⟨h1, Finset.mem_biUnion.mpr ⟨T, hT, hT_isolated T hT p.1 h1T p.2 h2A hadj⟩, hlt, hadj⟩
      · have h2 : p.2 ∉ A_tri := fun h2 => by
          rcases Finset.mem_biUnion.mp h2 with ⟨T, hT, h2T⟩
          exact h1 (Finset.mem_biUnion.mpr ⟨T, hT, hT_isolated T hT p.2 h2T p.1 h1A (coParAdj_symm hadj)⟩)
        exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨h1A, h1⟩, Finset.mem_sdiff.mpr ⟨h2A, h2⟩, hlt, hadj⟩
    · rintro (⟨h1, h2, hlt, hadj⟩ | ⟨h1, h2, hlt, hadj⟩)
      · exact ⟨hAtri_subA h1, hAtri_subA h2, hlt, hadj⟩
      · exact ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1, hlt, hadj⟩
  have hEA_disj : Disjoint (hEdges par A_tri) (hEdges par A_tf) := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_sdiff.mp ((mem_hEdges_iff par A_tf p).mp h2).1).2 ((mem_hEdges_iff par A_tri p).mp h1).1
  have hEA_card : (hEdges par A).card = 3 * t₃ + (hEdges par A_tf).card := by
    rw [hEA_eq, Finset.card_union_of_disjoint hEA_disj, hTE_eq]; exact congrArg (· + _) hTE_card
  have hAtf_tf : ∀ x ∈ A_tf, ∀ y ∈ A_tf, ∀ z ∈ A_tf,
      coParAdj par x y → coParAdj par y z → ¬ coParAdj par x z := by
    intro x hx y hy z hz hxy hyz hxz
    let T : Finset (Fin s) := {x, y, z}
    have hT_mem : T ∈ T_set := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro u hu; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hx).1
        · exact (Finset.mem_sdiff.mp hy).1
        · exact (Finset.mem_sdiff.mp hz).1
      · simp only [T, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
          hxy.1, hxz.1, hyz.1, or_self, not_false_eq_true, Finset.card_singleton]
      · intro u hu w hw huw
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        all_goals first | exact absurd rfl huw | exact hxy | exact hyz | exact hxz |
          exact coParAdj_symm hxy | exact coParAdj_symm hyz | exact coParAdj_symm hxz
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨T, hT_mem, Finset.mem_insert_self _ _⟩)
  obtain ⟨I_tf, hItf_sub, hItf_ind, hItf_bnd⟩ :=
    triangleFree_maxDeg2_indep_bound par A_tf.card A_tf rfl
      (fun v hv => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
        (hAdeg v (Finset.mem_sdiff.mp hv).1))
      hAtf_tf
  have hBase_ineq : 5 * s + δ₃ ≤ 15 * (I_tf.card + t₃) := by
    have hA_le_s : A.card ≤ s := le_trans (Finset.card_le_univ A) (by simp)
    omega
  -- DAG edge-surplus & Bad1–Bad4 counting on `TE`:
  have hout_sum_le : ∑ v : Fin s, (dagOutNbrs par v).card ≤ 2 * s := by
    have hswap : ∑ v : Fin s, (dagOutNbrs par v).card = ∑ w : Fin s, (par w).card := by
      simp_rw [dagOutNbrs, Finset.card_filter, Finset.card_eq_sum_ones]
      have h1 : ∀ w : Fin s, (∑ _v ∈ par w, 1) = ∑ v : Fin s, if v ∈ par w then 1 else 0 := fun w => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [h1]; exact Finset.sum_comm
    rw [hswap]
    calc ∑ w : Fin s, (par w).card ≤ ∑ _w : Fin s, 2 := Finset.sum_le_sum fun w _ => h_deg w
      _ = 2 * s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hout_Atri_ge2 : ∀ v ∈ A_tri, 2 ≤ (dagOutNbrs par v).card := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨T, hT, hvT⟩
    dsimp only [id] at hvT
    have hT_er : (T.erase v).card = 2 := by
      have h1 := Finset.card_erase_add_one hvT; have h2 := hT_card T hT; omega
    obtain ⟨u₁, u₂, hu12, hEq⟩ := Finset.card_eq_two.mp hT_er
    have hu₁_er : u₁ ∈ T.erase v := by rw [hEq]; exact Finset.mem_insert_self _ _
    have hu₂_er : u₂ ∈ T.erase v := by rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨w₁, hvw₁, hu₁w₁⟩ := (hT_clq T hT v hvT u₁ (Finset.mem_of_mem_erase hu₁_er) (Finset.mem_erase.mp hu₁_er).1.symm).2
    obtain ⟨w₂, hvw₂, hu₂w₂⟩ := (hT_clq T hT v hvT u₂ (Finset.mem_of_mem_erase hu₂_er) (Finset.mem_erase.mp hu₂_er).1.symm).2
    have hw12 : w₁ ≠ w₂ := fun hEqw => by
      subst hEqw
      have hsub3 : ({v, u₁, u₂} : Finset (Fin s)) ⊆ par w₁ := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3 : ({v, u₁, u₂} : Finset (Fin s)).card = 3 := by
        simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
          (Finset.mem_erase.mp hu₁_er).1.symm, (Finset.mem_erase.mp hu₂_er).1.symm, hu12,
          or_self, not_false_eq_true, Finset.card_singleton]
      have hle := Finset.card_le_card hsub3; have h2 := h_deg w₁; omega
    exact Finset.one_lt_card.mpr
      ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw₁⟩,
       w₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw₂⟩, hw12⟩
  have hsurplus : ∑ v ∈ A_tri, ((dagOutNbrs par v).card - 2) ≤ 2 * δ₃ := by
    have h1 : (∑ v ∈ A_tri, ((dagOutNbrs par v).card - 2)) + 2 * A_tri.card = ∑ v ∈ A_tri, (dagOutNbrs par v).card := by
      have hsum2 : 2 * A_tri.card = ∑ _v ∈ A_tri, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hout_Atri_ge2 v hv)
    have h2 : ∑ v ∈ A_tri, (dagOutNbrs par v).card ≤ ∑ v : Fin s, (dagOutNbrs par v).card :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have htargets_pos : ∀ e ∈ TE, 1 ≤ (dagTargets par e).card := fun e he => by
    have he' : e ∈ hEdges par A_tri := by rw [hTE_eq]; exact he
    obtain ⟨v, h1, h2⟩ := ((mem_hEdges_iff par A_tri e).mp he').2.2.2.2
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1, h2⟩⟩
  have htargets_disj : ∀ e₁ ∈ TE, ∀ e₂ ∈ TE, e₁ ≠ e₂ → Disjoint (dagTargets par e₁) (dagTargets par e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    have he₁' : e₁ ∈ hEdges par A_tri := by rw [hTE_eq]; exact he₁
    have he₂' : e₂ ∈ hEdges par A_tri := by rw [hTE_eq]; exact he₂
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    have hlt₁ : e₁.1 < e₁.2 := ((mem_hEdges_iff par A_tri e₁).mp he₁').2.2.1
    have hlt₂ : e₂.1 < e₂.2 := ((mem_hEdges_iff par A_tri e₂).mp he₂').2.2.1
    have hpar₁ : ({e₁.1, e₁.2} : Finset (Fin s)) = par v :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h1.1
          · rw [Finset.mem_singleton.mp hx]; exact h1.2)
        (by rw [Finset.card_pair (ne_of_lt hlt₁)]; exact h_deg v)
    have hpar₂ : ({e₂.1, e₂.2} : Finset (Fin s)) = par v :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h2.1
          · rw [Finset.mem_singleton.mp hx]; exact h2.2)
        (by rw [Finset.card_pair (ne_of_lt hlt₂)]; exact h_deg v)
    have hset : ({e₁.1, e₁.2} : Finset (Fin s)) = {e₂.1, e₂.2} := hpar₁.trans hpar₂.symm
    have hm1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin s)) := hset ▸ Finset.mem_insert_self _ _
    have hm2 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin s)) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    apply hne
    rcases Finset.mem_insert.mp hm1 with h11 | h12 <;>
      rcases Finset.mem_insert.mp hm2 with h21 | h22
    · rw [h11, h21] at hlt₁; exact absurd hlt₁ (lt_irrefl _)
    · rw [Finset.mem_singleton] at h22; exact Prod.ext h11 h22
    · rw [Finset.mem_singleton] at h12
      rw [h12, h21] at hlt₁; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
    · rw [Finset.mem_singleton] at h12 h22
      rw [h12, h22] at hlt₁; exact absurd hlt₁ (lt_irrefl _)
  let Bad1 := TE.filter fun e => 2 ≤ (dagTargets par e).card
  let Bad2 := TE.filter fun e => ∃ v ∈ dagTargets par e, v ∈ B_out
  let Bad3 := TE.filter fun e => (dagTargets par e).card = 1 ∧ ∃ v ∈ dagTargets par e, v ∈ A_tri ∧ 3 ≤ (dagOutNbrs par v).card
  let Bad4 := TE.filter fun e => (dagTargets par e).card = 1 ∧ ∃ v ∈ dagTargets par e, v ∈ A_tri ∧ ∃ c ∈ B_out, v ∈ par c
  have hBad1_le : Bad1.card ≤ δ₃ := by
    have hsum : ∑ e ∈ TE, (dagTargets par e).card ≤ s := by
      rw [← Finset.card_biUnion htargets_disj]; exact le_trans (Finset.card_le_univ _) (by simp)
    have hsub1 : (∑ e ∈ TE, ((dagTargets par e).card - 1)) + TE.card = ∑ e ∈ TE, (dagTargets par e).card := by
      have h1 : TE.card = ∑ _e ∈ TE, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e he => Nat.sub_add_cancel (htargets_pos e he)
    have hle : Bad1.card ≤ ∑ e ∈ TE, ((dagTargets par e).card - 1) := by
      calc Bad1.card = ∑ _e ∈ Bad1, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ e ∈ Bad1, ((dagTargets par e).card - 1) :=
            Finset.sum_le_sum fun e he => by have := (Finset.mem_filter.mp he).2; omega
        _ ≤ ∑ e ∈ TE, ((dagTargets par e).card - 1) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ TE)
    omega
  have hBad2_le : Bad2.card ≤ δ₃ := by
    let pick2 : Fin s × Fin s → Fin s := fun e =>
      if h : ∃ v ∈ dagTargets par e, v ∈ B_out then h.choose else e.1
    exact Finset.card_le_card_of_injOn pick2
      (fun e he => by
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
        dsimp only [pick2]; rw [dif_pos h]; exact h.choose_spec.2)
      (fun e₁ he₁ e₂ he₂ hEq => by
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
        have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
        dsimp only [pick2] at hEq; rw [dif_pos h1.2, dif_pos h2.2] at hEq
        by_contra hne
        exact Finset.disjoint_left.mp (htargets_disj e₁ h1.1 e₂ h2.1 hne)
          h1.2.choose_spec.1 (hEq ▸ h2.2.choose_spec.1))
  have hBad3_le : Bad3.card ≤ 2 * δ₃ := by
    let pick3 : Fin s × Fin s → Fin s := fun e =>
      if h : ∃ v ∈ dagTargets par e, v ∈ A_tri ∧ 3 ≤ (dagOutNbrs par v).card then h.choose else e.1
    have hinj : Set.InjOn pick3 Bad3 := fun e₁ he₁ e₂ he₂ hEq => by
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
      dsimp only [pick3] at hEq; rw [dif_pos h1.2.2, dif_pos h2.2.2] at hEq
      by_contra hne
      exact Finset.disjoint_left.mp (htargets_disj e₁ h1.1 e₂ h2.1 hne)
        h1.2.2.choose_spec.1 (hEq ▸ h2.2.2.choose_spec.1)
    have himg : Bad3.image pick3 ⊆ A_tri := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
      have h := (Finset.mem_filter.mp he).2.2
      dsimp only [pick3]; rw [dif_pos h]; exact h.choose_spec.2.1
    calc Bad3.card = (Bad3.image pick3).card := (Finset.card_image_of_injOn hinj).symm
      _ = ∑ _v ∈ Bad3.image pick3, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ Bad3.image pick3, ((dagOutNbrs par v).card - 2) :=
          Finset.sum_le_sum fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
            have h := (Finset.mem_filter.mp he).2.2
            dsimp only [pick3]; rw [dif_pos h]; have := h.choose_spec.2.2; omega
      _ ≤ ∑ v ∈ A_tri, ((dagOutNbrs par v).card - 2) := Finset.sum_le_sum_of_subset himg
      _ ≤ 2 * δ₃ := hsurplus
  have hBad4_le : Bad4.card ≤ 2 * δ₃ := by
    let B4Pairs : Finset (Fin s × Fin s) := B_out.biUnion fun c => (par c).image fun v => (v, c)
    have hB4_card : B4Pairs.card ≤ 2 * δ₃ :=
      le_trans Finset.card_biUnion_le (by
        calc ∑ c ∈ B_out, ((par c).image fun v => (v, c)).card
            ≤ ∑ c ∈ B_out, (par c).card := Finset.sum_le_sum fun c _ => Finset.card_image_le
          _ ≤ ∑ _c ∈ B_out, 2 := Finset.sum_le_sum fun c _ => h_deg c
          _ = 2 * δ₃ := by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    let pick4 : Fin s × Fin s → Fin s × Fin s := fun e =>
      if h : ∃ v ∈ dagTargets par e, v ∈ A_tri ∧ ∃ c ∈ B_out, v ∈ par c then
        (h.choose, h.choose_spec.2.2.choose)
      else e
    exact le_trans (Finset.card_le_card_of_injOn pick4
      (fun e he => by
        have h := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2.2
        dsimp only [pick4]; rw [dif_pos h]
        exact Finset.mem_biUnion.mpr ⟨_, h.choose_spec.2.2.choose_spec.1,
          Finset.mem_image.mpr ⟨_, h.choose_spec.2.2.choose_spec.2, rfl⟩⟩)
      (fun e₁ he₁ e₂ he₂ hEq => by
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
        have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
        dsimp only [pick4] at hEq; rw [dif_pos h1.2.2, dif_pos h2.2.2] at hEq
        have hvEq : h1.2.2.choose = h2.2.2.choose := congrArg Prod.fst hEq
        by_contra hne
        exact Finset.disjoint_left.mp (htargets_disj e₁ h1.1 e₂ h2.1 hne)
          h1.2.2.choose_spec.1 (hvEq ▸ h2.2.2.choose_spec.1))) hB4_card
  set BadTE := ((Bad1 ∪ Bad2) ∪ Bad3) ∪ Bad4
  have hBadTE_le : BadTE.card ≤ 6 * (s - 3 * t₃) := by
    have h1 : BadTE.card ≤ ((Bad1 ∪ Bad2) ∪ Bad3).card + Bad4.card := Finset.card_union_le _ _
    have h2 := Finset.card_union_le (Bad1 ∪ Bad2) Bad3
    have h3 := Finset.card_union_le Bad1 Bad2
    omega
  refine ⟨⟨A, T_set, I_tf, BadTE, hT_subA, hT_card, hT_isolated, hT_disj,
    hItf_sub.trans Finset.sdiff_subset,
    fun T hT => Finset.disjoint_left.mpr fun v hvI hvT =>
      (Finset.mem_sdiff.mp (hItf_sub hvI)).2 (Finset.mem_biUnion.mpr ⟨T, hT, hvT⟩),
    hItf_ind, h3t_le, by rw [← hδ₃_eq]; exact hBase_ineq, hTE_disj, htargets_disj, hBadTE_le, ?_⟩⟩
  intro e he
  have heTE : e ∈ TE := (Finset.mem_sdiff.mp he).1
  have hnotBad : e ∉ BadTE := (Finset.mem_sdiff.mp he).2
  have hnot1 : e ∉ Bad1 := fun h => hnotBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hnot2 : e ∉ Bad2 := fun h => hnotBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hnot3 : e ∉ Bad3 := fun h => hnotBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnot4 : e ∉ Bad4 := fun h => hnotBad (Finset.mem_union_right _ h)
  have hcard1 : (dagTargets par e).card = 1 := by
    have hpos := htargets_pos e heTE
    have hlt2 : ¬ (2 ≤ (dagTargets par e).card) := fun h => hnot1 (Finset.mem_filter.mpr ⟨heTE, h⟩)
    omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
  have hx_mem : x ∈ dagTargets par e := by rw [hx_eq]; exact Finset.mem_singleton_self x
  have hx_Atri : x ∈ A_tri := by
    by_contra hnot
    exact hnot2 (Finset.mem_filter.mpr ⟨heTE, x, hx_mem, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩⟩)
  have hx_out2 : (dagOutNbrs par x).card = 2 := by
    have hge2 := hout_Atri_ge2 x hx_Atri
    have hlt3 : ¬ (3 ≤ (dagOutNbrs par x).card) := fun h =>
      hnot3 (Finset.mem_filter.mpr ⟨heTE, hcard1, x, hx_mem, hx_Atri, h⟩)
    omega
  have hx_ch_Atri : ∀ c ∈ dagOutNbrs par x, c ∈ A_tri := fun c hc => by
    by_contra hnot
    exact hnot4 (Finset.mem_filter.mpr ⟨heTE, hcard1, x, hx_mem, hx_Atri, c,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hnot⟩, (Finset.mem_filter.mp hc).2⟩)
  exact ⟨x, hx_eq, hx_Atri, hx_out2, hx_ch_Atri⟩

/-- Step 5: Disjoint 4-triangle block packing (`Δ_conflict ≤ 36`, `|S| ≥ |SC|/37`) producing
`F ⊆ A` with `37 * (|I_tf| + |T_set|) + |SC| ≤ 37 * |F|`, `D_2(G[F]) ≤ 1`, AND (when no chosen edge
targets inside its own triangle) `∀ i ∉ F, |par i ∩ F| ≤ 1`! -/
private lemma dagTriDecomp_block_pack {s : ℕ} {par : Fin s → Finset (Fin s)}
    (h_dag : ∀ i j : Fin s, j ∈ par i → j.val < i.val)
    (h_deg : ∀ i : Fin s, (par i).card ≤ 2)
    (z0 : Fin s) (D : DagTriDecomp par)
    (SC : Finset (Finset (Fin s))) (eChoice : Finset (Fin s) → Fin s × Fin s)
    (hSC_sub : SC ⊆ D.T_set)
    (hSC_good : ∀ T ∈ SC, eChoice T ∈ (D.T_set.biUnion dagTriEdges) \ D.BadTE ∧ eChoice T ∈ dagTriEdges T) :
    ∃ F : Finset (Fin s),
      37 * (D.I_tf.card + D.T_set.card) + SC.card ≤ 37 * F.card ∧
      (∀ i ∈ F, d2InSub par F i ≤ 1) ∧
      ((∀ T ∈ SC, ∀ x, dagTargets par (eChoice T) = {x} → x ∉ T) →
        ∀ i ∈ Finset.univ \ F, (par i ∩ F).card ≤ 1) := by
  classical
  let triOf : Fin s → Finset (Fin s) := fun v =>
    if h : ∃ T ∈ D.T_set, v ∈ T then h.choose else ∅
  have htriOf_mem : ∀ {v : Fin s}, v ∈ D.T_set.biUnion id → triOf v ∈ D.T_set ∧ v ∈ triOf v := by
    intro v hv
    have hex : ∃ T ∈ D.T_set, v ∈ T := Finset.mem_biUnion.mp hv
    dsimp only [triOf]; rw [dif_pos hex]; exact hex.choose_spec
  have htriOf_eq : ∀ {T : Finset (Fin s)} {v : Fin s}, T ∈ D.T_set → v ∈ T → triOf v = T := by
    intro T v hT hvT
    have h1 := htriOf_mem (Finset.mem_biUnion.mpr ⟨T, hT, hvT⟩)
    by_contra hne
    exact Finset.disjoint_left.mp (D.hT_disj _ h1.1 T hT hne) h1.2 hvT
  let xOf : Finset (Fin s) → Fin s := fun T =>
    if h : T ∈ SC then (D.hGood_spec _ (hSC_good T h).1).choose else z0
  have hxOf_spec : ∀ {T : Finset (Fin s)}, T ∈ SC →
      dagTargets par (eChoice T) = {xOf T} ∧ xOf T ∈ D.T_set.biUnion id ∧
      (dagOutNbrs par (xOf T)).card = 2 ∧ ∀ c ∈ dagOutNbrs par (xOf T), c ∈ D.T_set.biUnion id := by
    intro T hT; dsimp only [xOf]; rw [dif_pos hT]; exact (D.hGood_spec _ (hSC_good T hT).1).choose_spec
  have hxOf_inj : Set.InjOn xOf SC := fun T₁ hT₁ T₂ hT₂ hEq => by
    have h1 := Finset.mem_coe.mp hT₁; have h2 := Finset.mem_coe.mp hT₂
    by_contra hne
    have he_ne : eChoice T₁ ≠ eChoice T₂ := fun hEqE =>
      Finset.disjoint_left.mp (D.hTE_disj T₁ (hSC_sub h1) T₂ (hSC_sub h2) hne)
        (hSC_good T₁ h1).2 (hEqE ▸ (hSC_good T₂ h2).2)
    have hdisj := D.htargets_disj (eChoice T₁) (Finset.mem_sdiff.mp (hSC_good T₁ h1).1).1
      (eChoice T₂) (Finset.mem_sdiff.mp (hSC_good T₂ h2).1).1 he_ne
    have hx1 : xOf T₁ ∈ dagTargets par (eChoice T₁) := by rw [(hxOf_spec h1).1]; exact Finset.mem_singleton_self _
    have hx2 : xOf T₁ ∈ dagTargets par (eChoice T₂) := by rw [(hxOf_spec h2).1, hEq]; exact Finset.mem_singleton_self _
    exact Finset.disjoint_left.mp hdisj hx1 hx2
  let Block : Finset (Fin s) → Finset (Finset (Fin s)) := fun T =>
    insert T (insert (triOf (xOf T)) ((dagOutNbrs par (xOf T)).image triOf))
  have hBlock_sub : ∀ T ∈ SC, ∀ Q ∈ Block T, Q ∈ D.T_set := fun T hT Q hQ => by
    simp only [Block, Finset.mem_insert, Finset.mem_image] at hQ
    rcases hQ with rfl | rfl | ⟨c, hc, rfl⟩
    · exact hSC_sub hT
    · exact (htriOf_mem (hxOf_spec hT).2.1).1
    · exact (htriOf_mem ((hxOf_spec hT).2.2.2 c hc)).1
  have hBlock_card : ∀ T ∈ SC, (Block T).card ≤ 4 := fun T hT => by
    calc (Block T).card
        ≤ (insert (triOf (xOf T)) ((dagOutNbrs par (xOf T)).image triOf)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((dagOutNbrs par (xOf T)).image triOf).card + 2 := by
          have := Finset.card_insert_le (triOf (xOf T)) ((dagOutNbrs par (xOf T)).image triOf); omega
      _ ≤ (dagOutNbrs par (xOf T)).card + 2 := by
          have := Finset.card_image_le (f := triOf) (s := dagOutNbrs par (xOf T)); omega
      _ = 4 := by rw [(hxOf_spec hT).2.2.1]
  have hQ_inc : ∀ Q ∈ D.T_set, (SC.filter fun T' => Q ∈ Block T').card ≤ 10 := by
    intro Q hQ
    let S1 := SC.filter fun T' => T' = Q
    let S2 := SC.filter fun T' => xOf T' ∈ Q
    let S3 := SC.filter fun T' => xOf T' ∈ Q.biUnion par
    have hsub : (SC.filter fun T' => Q ∈ Block T') ⊆ (S1 ∪ S2) ∪ S3 := by
      intro T' hT'
      have hT'SC := (Finset.mem_filter.mp hT').1
      have hQB := (Finset.mem_filter.mp hT').2
      simp only [Block, Finset.mem_insert, Finset.mem_image] at hQB
      rcases hQB with h1 | h2 | ⟨c, hc, h3⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT'SC, h1.symm⟩))
      · have hxQ : xOf T' ∈ Q := h2 ▸ (htriOf_mem (hxOf_spec hT'SC).2.1).2
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT'SC, hxQ⟩))
      · have hcQ : c ∈ Q := h3 ▸ (htriOf_mem ((hxOf_spec hT'SC).2.2.2 c hc)).2
        have hx_par_c : xOf T' ∈ par c := (Finset.mem_filter.mp hc).2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT'SC, Finset.mem_biUnion.mpr ⟨c, hcQ, hx_par_c⟩⟩)
    have hS1_le : S1.card ≤ 1 := by
      have : S1 ⊆ {Q} := fun T' h => Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2
      exact le_trans (Finset.card_le_card this) (by simp)
    have hS2_le : S2.card ≤ 3 := by
      have hle : S2.card ≤ Q.card :=
        Finset.card_le_card_of_injOn xOf (fun T' h => (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2)
          (fun T₁ h₁ T₂ h₂ hEq => hxOf_inj (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
            (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1 hEq)
      rw [D.hT_card Q hQ] at hle; exact hle
    have hS3_le : S3.card ≤ 6 := by
      have hle : S3.card ≤ (Q.biUnion par).card :=
        Finset.card_le_card_of_injOn xOf (fun T' h => (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2)
          (fun T₁ h₁ T₂ h₂ hEq => hxOf_inj (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
            (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1 hEq)
      have hQpar : (Q.biUnion par).card ≤ 6 := le_trans Finset.card_biUnion_le (by
        calc ∑ c ∈ Q, (par c).card ≤ ∑ _c ∈ Q, 2 := Finset.sum_le_sum fun c _ => h_deg c
          _ = 2 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = 6 := by rw [D.hT_card Q hQ])
      exact le_trans hle hQpar
    have hu1 := Finset.card_union_le (S1 ∪ S2) S3
    have hu2 := Finset.card_union_le S1 S2
    have hle := Finset.card_le_card hsub; omega
  let conf : Finset (Fin s) → Finset (Fin s) → Prop := fun T₁ T₂ => ¬ Disjoint (Block T₁) (Block T₂)
  have hconf_deg : ∀ T ∈ SC, (SC.filter fun T' => T' ≠ T ∧ conf T T').card ≤ 36 := by
    intro T hT
    have hsub : (SC.filter fun T' => T' ≠ T ∧ conf T T') ⊆
        (Block T).biUnion fun Q => (SC.filter fun T' => Q ∈ Block T').erase T := by
      intro T' hT'
      have h1 := Finset.mem_filter.mp hT'
      have hnotd : ∃ Q, Q ∈ Block T ∧ Q ∈ Block T' := by
        by_contra hall; push Not at hall; exact h1.2.2 (Finset.disjoint_left.mpr hall)
      rcases hnotd with ⟨Q, hQT, hQT'⟩
      exact Finset.mem_biUnion.mpr ⟨Q, hQT, Finset.mem_erase.mpr ⟨h1.2.1, Finset.mem_filter.mpr ⟨h1.1, hQT'⟩⟩⟩
    calc (SC.filter fun T' => T' ≠ T ∧ conf T T').card
        ≤ ((Block T).biUnion fun Q => (SC.filter fun T' => Q ∈ Block T').erase T).card := Finset.card_le_card hsub
      _ ≤ ∑ Q ∈ Block T, ((SC.filter fun T' => Q ∈ Block T').erase T).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ Block T, 9 := Finset.sum_le_sum fun Q hQ => by
          have hT_in : T ∈ SC.filter fun T' => Q ∈ Block T' := Finset.mem_filter.mpr ⟨hT, hQ⟩
          have her := Finset.card_erase_add_one hT_in
          have h10 := hQ_inc Q (hBlock_sub T hT Q hQ); omega
      _ = (Block T).card * 9 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * 9 := Nat.mul_le_mul_right 9 (hBlock_card T hT)
      _ = 36 := by norm_num
  obtain ⟨S, hS_sub, hS_ind, hS_bnd⟩ :=
    greedy_indep_of_maxDeg conf (fun _ _ h hdisj => h hdisj.symm) 36 SC.card SC rfl hconf_deg
  -- Construct `F`:
  let pickOut : Finset (Fin s) → Finset (Fin s) → Fin s := fun Q excl =>
    if h : (Q \ excl).Nonempty then h.choose else z0
  have hpickOut_mem : ∀ {Q excl : Finset (Fin s)}, Q ∈ D.T_set → excl.card ≤ 2 →
      pickOut Q excl ∈ Q ∧ pickOut Q excl ∉ excl := fun {Q excl} hQ hexcl => by
    have hne : (Q \ excl).Nonempty := Finset.card_pos.mp (by
      have h1 : Q.card ≤ (Q \ excl).card + excl.card := by
        have hu : Q ⊆ (Q \ excl) ∪ excl := fun x hx => by
          by_cases hm : x ∈ excl
          · exact Finset.mem_union_right _ hm
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hm⟩)
        exact le_trans (Finset.card_le_card hu) (Finset.card_union_le _ _)
      have h3 := D.hT_card Q hQ; omega)
    dsimp only [pickOut]; rw [dif_pos hne]; exact Finset.mem_sdiff.mp hne.choose_spec
  let blockPick : Finset (Fin s) → Finset (Fin s) := fun T =>
    {(eChoice T).1, (eChoice T).2, xOf T} ∪
    ((Block T \ {T, triOf (xOf T)}).biUnion fun Q => {pickOut Q (dagOutNbrs par (xOf T))})
  let SBlocks : Finset (Finset (Fin s)) := S.biUnion Block
  let Uncov : Finset (Finset (Fin s)) := D.T_set \ SBlocks
  let F : Finset (Fin s) :=
    D.I_tf ∪ (S.biUnion blockPick) ∪ (Uncov.biUnion fun Q => {pickOut Q ∅})
  have hbp_in_B : ∀ T ∈ S, blockPick T ⊆ (Block T).biUnion id := by
    intro T hT v hv
    have hTSC := hS_sub hT
    rcases Finset.mem_union.mp hv with hv3 | hvO
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
      have heT := Finset.mem_product.mp (Finset.mem_filter.mp (hSC_good T hTSC).2).1
      rcases hv3 with rfl | rfl | rfl
      · exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_insert_self _ _, heT.1⟩
      · exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_insert_self _ _, heT.2⟩
      · exact Finset.mem_biUnion.mpr ⟨triOf (xOf T),
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), (htriOf_mem (hxOf_spec hTSC).2.1).2⟩
    · rcases Finset.mem_biUnion.mp hvO with ⟨Q, hQ, hvQ⟩
      rw [Finset.mem_singleton] at hvQ; subst hvQ
      have hQB : Q ∈ Block T := (Finset.mem_sdiff.mp hQ).1
      exact Finset.mem_biUnion.mpr ⟨Q, hQB,
        (hpickOut_mem (hBlock_sub T hTSC Q hQB) (le_of_eq (hxOf_spec hTSC).2.2.1)).1⟩
  have hbp_card : ∀ T ∈ S, (Block T).card + 1 ≤ (blockPick T).card := by
    intro T hT
    have hTSC := hS_sub hT
    have hlt_ab : (eChoice T).1 < (eChoice T).2 := (Finset.mem_filter.mp (hSC_good T hTSC).2).2
    have hx_in_tar : xOf T ∈ dagTargets par (eChoice T) := by rw [(hxOf_spec hTSC).1]; exact Finset.mem_singleton_self _
    have ha_lt_x : (eChoice T).1.val < (xOf T).val := h_dag _ _ (Finset.mem_filter.mp hx_in_tar).2.1
    have hb_lt_x : (eChoice T).2.val < (xOf T).val := h_dag _ _ (Finset.mem_filter.mp hx_in_tar).2.2
    have h3_card : ({(eChoice T).1, (eChoice T).2, xOf T} : Finset (Fin s)).card = 3 := by
      have hab : (eChoice T).1 ≠ (eChoice T).2 := ne_of_lt hlt_ab
      have hax : (eChoice T).1 ≠ xOf T := fun h => by rw [h] at ha_lt_x; exact lt_irrefl _ ha_lt_x
      have hbx : (eChoice T).2 ≠ xOf T := fun h => by rw [h] at hb_lt_x; exact lt_irrefl _ hb_lt_x
      simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        hab, hax, hbx, or_self, not_false_eq_true, Finset.card_singleton]
    have hdisj_part : Disjoint ({(eChoice T).1, (eChoice T).2, xOf T} : Finset (Fin s))
        ((Block T \ {T, triOf (xOf T)}).biUnion fun Q => {pickOut Q (dagOutNbrs par (xOf T))}) := by
      rw [Finset.disjoint_left]; intro v hv3 hvO
      rcases Finset.mem_biUnion.mp hvO with ⟨Q, hQ, hvQ⟩
      rw [Finset.mem_singleton] at hvQ; subst hvQ
      have hQB : Q ∈ Block T := (Finset.mem_sdiff.mp hQ).1
      have hQnot : Q ∉ ({T, triOf (xOf T)} : Finset (Finset (Fin s))) := (Finset.mem_sdiff.mp hQ).2
      have hQneT : Q ≠ T := fun h => hQnot (h ▸ Finset.mem_insert_self _ _)
      have hQneTx : Q ≠ triOf (xOf T) := fun h => hQnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hv_inQ : pickOut Q (dagOutNbrs par (xOf T)) ∈ Q :=
        (hpickOut_mem (hBlock_sub T hTSC Q hQB) (le_of_eq (hxOf_spec hTSC).2.2.1)).1
      have heT := Finset.mem_product.mp (Finset.mem_filter.mp (hSC_good T hTSC).2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
      rcases hv3 with hv3 | hv3 | hv3
      · exact Finset.disjoint_left.mp (D.hT_disj Q (hBlock_sub T hTSC Q hQB) T (hSC_sub hTSC) hQneT) hv_inQ (hv3 ▸ heT.1)
      · exact Finset.disjoint_left.mp (D.hT_disj Q (hBlock_sub T hTSC Q hQB) T (hSC_sub hTSC) hQneT) hv_inQ (hv3 ▸ heT.2)
      · exact Finset.disjoint_left.mp
          (D.hT_disj Q (hBlock_sub T hTSC Q hQB) (triOf (xOf T)) (htriOf_mem (hxOf_spec hTSC).2.1).1 hQneTx)
          (hv3 ▸ hv_inQ) (htriOf_mem (hxOf_spec hTSC).2.1).2
    have hO_card : ((Block T \ {T, triOf (xOf T)}).biUnion fun Q => {pickOut Q (dagOutNbrs par (xOf T))}).card =
        (Block T \ {T, triOf (xOf T)}).card := by
      rw [Finset.card_biUnion]
      · simp
      · intro Q₁ hQ₁ Q₂ hQ₂ hQ12
        change Disjoint {pickOut Q₁ (dagOutNbrs par (xOf T))} {pickOut Q₂ (dagOutNbrs par (xOf T))}
        rw [Finset.disjoint_singleton]; intro hEq
        have hQ₁B := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hQ₁)).1
        have hQ₂B := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hQ₂)).1
        have hm1 := (hpickOut_mem (hBlock_sub T hTSC Q₁ hQ₁B) (le_of_eq (hxOf_spec hTSC).2.2.1)).1
        have hm2 := (hpickOut_mem (hBlock_sub T hTSC Q₂ hQ₂B) (le_of_eq (hxOf_spec hTSC).2.2.1)).1
        exact Finset.disjoint_left.mp (D.hT_disj Q₁ (hBlock_sub T hTSC Q₁ hQ₁B) Q₂ (hBlock_sub T hTSC Q₂ hQ₂B) hQ12)
          hm1 (hEq ▸ hm2)
    have hpair_sub : ({T, triOf (xOf T)} : Finset (Finset (Fin s))) ⊆ Block T := fun Q hQ => by
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hQ]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hsd : (Block T \ {T, triOf (xOf T)}).card + ({T, triOf (xOf T)} : Finset (Finset (Fin s))).card =
        (Block T).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub]; have := Finset.card_le_card hpair_sub; omega
    have hpair_le2 : ({T, triOf (xOf T)} : Finset (Finset (Fin s))).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    dsimp only [blockPick]
    rw [Finset.card_union_of_disjoint hdisj_part, h3_card, hO_card]; omega
  have hSBlocks_disj : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ ≠ T₂ → Disjoint (Block T₁) (Block T₂) :=
    fun T₁ h₁ T₂ h₂ hne => Classical.not_not.mp (hS_ind T₁ h₁ T₂ h₂ hne)
  have hbp_disj : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ ≠ T₂ → Disjoint (blockPick T₁) (blockPick T₂) := by
    intro T₁ h₁ T₂ h₂ hne
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    rcases Finset.mem_biUnion.mp (hbp_in_B T₁ h₁ hv₁) with ⟨Q₁, hQ₁, hvQ₁⟩
    rcases Finset.mem_biUnion.mp (hbp_in_B T₂ h₂ hv₂) with ⟨Q₂, hQ₂, hvQ₂⟩
    have hQ12 : Q₁ ≠ Q₂ := fun hEq =>
      Finset.disjoint_left.mp (hSBlocks_disj T₁ h₁ T₂ h₂ hne) hQ₁ (hEq ▸ hQ₂)
    exact Finset.disjoint_left.mp
      (D.hT_disj Q₁ (hBlock_sub T₁ (hS_sub h₁) Q₁ hQ₁) Q₂ (hBlock_sub T₂ (hS_sub h₂) Q₂ hQ₂) hQ12) hvQ₁ hvQ₂
  have hF_subA : F ⊆ D.A := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv12 | hv3
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · exact D.hItf_subA hv1
      · rcases Finset.mem_biUnion.mp hv2 with ⟨T, hT, hvT⟩
        rcases Finset.mem_biUnion.mp (hbp_in_B T hT hvT) with ⟨Q, hQ, hvQ⟩
        exact D.hT_subA Q (hBlock_sub T (hS_sub hT) Q hQ) hvQ
    · rcases Finset.mem_biUnion.mp hv3 with ⟨Q, hQ, hvQ⟩
      rw [Finset.mem_singleton] at hvQ; subst hvQ
      exact D.hT_subA Q (Finset.mem_sdiff.mp hQ).1 (hpickOut_mem (Finset.mem_sdiff.mp hQ).1 (by simp)).1
  have hF_card_ge : D.I_tf.card + D.T_set.card + S.card ≤ F.card := by
    have hd_12 : Disjoint D.I_tf (S.biUnion blockPick) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_biUnion.mp hv2 with ⟨T, hT, hvT⟩
      rcases Finset.mem_biUnion.mp (hbp_in_B T hT hvT) with ⟨Q, hQ, hvQ⟩
      exact Finset.disjoint_left.mp (D.hItf_disj Q (hBlock_sub T (hS_sub hT) Q hQ)) hv1 hvQ
    have hd_12_3 : Disjoint (D.I_tf ∪ S.biUnion blockPick) (Uncov.biUnion fun Q => {pickOut Q ∅}) := by
      rw [Finset.disjoint_left]; intro v hv12 hv3
      rcases Finset.mem_biUnion.mp hv3 with ⟨Q, hQ, hvQ⟩
      rw [Finset.mem_singleton] at hvQ; subst hvQ
      have hQT : Q ∈ D.T_set := (Finset.mem_sdiff.mp hQ).1
      have hQnotS : Q ∉ SBlocks := (Finset.mem_sdiff.mp hQ).2
      have hv_inQ : pickOut Q ∅ ∈ Q := (hpickOut_mem hQT (by simp)).1
      rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · exact Finset.disjoint_left.mp (D.hItf_disj Q hQT) hv1 hv_inQ
      · rcases Finset.mem_biUnion.mp hv2 with ⟨T, hT, hvT⟩
        rcases Finset.mem_biUnion.mp (hbp_in_B T hT hvT) with ⟨Q', hQ', hvQ'⟩
        have hQne : Q ≠ Q' := fun hEq => hQnotS (hEq ▸ Finset.mem_biUnion.mpr ⟨T, hT, hQ'⟩)
        exact Finset.disjoint_left.mp (D.hT_disj Q hQT Q' (hBlock_sub T (hS_sub hT) Q' hQ') hQne) hv_inQ hvQ'
    have hUncov_card : (Uncov.biUnion fun Q => {pickOut Q ∅}).card = Uncov.card := by
      rw [Finset.card_biUnion]
      · simp
      · intro Q₁ h₁ Q₂ h₂ hne
        change Disjoint {pickOut Q₁ ∅} {pickOut Q₂ ∅}
        rw [Finset.disjoint_singleton]; intro hEq
        have hQ₁T := (Finset.mem_sdiff.mp (Finset.mem_coe.mp h₁)).1
        have hQ₂T := (Finset.mem_sdiff.mp (Finset.mem_coe.mp h₂)).1
        exact Finset.disjoint_left.mp (D.hT_disj Q₁ hQ₁T Q₂ hQ₂T hne)
          (hpickOut_mem hQ₁T (by simp)).1 (hEq ▸ (hpickOut_mem hQ₂T (by simp)).1)
    have hSBlocks_sub : SBlocks ⊆ D.T_set := fun Q hQ => by
      rcases Finset.mem_biUnion.mp hQ with ⟨T, hT, hQT⟩; exact hBlock_sub T (hS_sub hT) Q hQT
    have hSBlocks_card : SBlocks.card = ∑ T ∈ S, (Block T).card := Finset.card_biUnion hSBlocks_disj
    have hUncov_add : Uncov.card + SBlocks.card = D.T_set.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSBlocks_sub]; have := Finset.card_le_card hSBlocks_sub; omega
    have hSbp_ge : SBlocks.card + S.card ≤ (S.biUnion blockPick).card := by
      rw [Finset.card_biUnion hbp_disj, hSBlocks_card]
      calc (∑ T ∈ S, (Block T).card) + S.card
          = ∑ T ∈ S, ((Block T).card + 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ T ∈ S, (blockPick T).card := Finset.sum_le_sum fun T hT => hbp_card T hT
    have hF_eq : F.card = D.I_tf.card + (S.biUnion blockPick).card + Uncov.card := by
      change ((D.I_tf ∪ S.biUnion blockPick) ∪ (Uncov.biUnion fun Q => {pickOut Q ∅})).card = _
      rw [Finset.card_union_of_disjoint hd_12_3, Finset.card_union_of_disjoint hd_12, hUncov_card]
    omega
  have hch_notF : ∀ T ∈ S, ∀ c ∈ dagOutNbrs par (xOf T), c ∉ F := by
    intro T hT c hc hcF
    have hTSC := hS_sub hT
    have hc_Atri : c ∈ D.T_set.biUnion id := (hxOf_spec hTSC).2.2.2 c hc
    let Qc := triOf c
    have hQc_mem : Qc ∈ D.T_set ∧ c ∈ Qc := htriOf_mem hc_Atri
    have hQc_in_BT : Qc ∈ Block T :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hc, rfl⟩))
    rcases Finset.mem_union.mp hcF with hc12 | hc3
    · rcases Finset.mem_union.mp hc12 with hc1 | hc2
      · exact Finset.disjoint_left.mp (D.hItf_disj Qc hQc_mem.1) hc1 hQc_mem.2
      · rcases Finset.mem_biUnion.mp hc2 with ⟨T', hT', hcT'⟩
        have hT'eq : T' = T := by
          by_contra hne
          rcases Finset.mem_biUnion.mp (hbp_in_B T' hT' hcT') with ⟨Q', hQ', hcQ'⟩
          have hQne : Qc ≠ Q' := fun hEq =>
            Finset.disjoint_left.mp (hSBlocks_disj T hT T' hT' (Ne.symm hne)) hQc_in_BT (hEq ▸ hQ')
          exact Finset.disjoint_left.mp (D.hT_disj Qc hQc_mem.1 Q' (hBlock_sub T' (hS_sub hT') Q' hQ') hQne)
            hQc_mem.2 hcQ'
        subst T'
        rcases Finset.mem_union.mp hcT' with hc3 | hcO
        · have hx_lt_c : (xOf T).val < c.val := h_dag c (xOf T) (Finset.mem_filter.mp hc).2
          have hx_in_tar : xOf T ∈ dagTargets par (eChoice T) := by rw [(hxOf_spec hTSC).1]; exact Finset.mem_singleton_self _
          have ha_lt_x := h_dag _ _ (Finset.mem_filter.mp hx_in_tar).2.1
          have hb_lt_x := h_dag _ _ (Finset.mem_filter.mp hx_in_tar).2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc3
          rcases hc3 with h | h | h <;> rw [h] at hx_lt_c <;> omega
        · rcases Finset.mem_biUnion.mp hcO with ⟨Q, hQ, hcQ⟩
          rw [Finset.mem_singleton] at hcQ; subst hcQ
          exact (hpickOut_mem (hBlock_sub T hTSC Q (Finset.mem_sdiff.mp hQ).1)
            (le_of_eq (hxOf_spec hTSC).2.2.1)).2 hc
    · rcases Finset.mem_biUnion.mp hc3 with ⟨Q, hQ, hcQ⟩
      rw [Finset.mem_singleton] at hcQ; subst hcQ
      have hQT := (Finset.mem_sdiff.mp hQ).1
      have hQne : Qc ≠ Q := fun hEq => (Finset.mem_sdiff.mp hQ).2 (hEq ▸ Finset.mem_biUnion.mpr ⟨T, hT, hQc_in_BT⟩)
      exact Finset.disjoint_left.mp (D.hT_disj Qc hQc_mem.1 Q hQT hQne) hQc_mem.2 (hpickOut_mem hQT (by simp)).1
  have htwo_par : ∀ (v : Fin s), 2 ≤ (par v ∩ F).card →
      ∃ T ∈ S, v = xOf T ∨ (xOf T ∈ T ∧ v ∈ dagOutNbrs par (xOf T)) := by
    intro v hv2
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (par v ∩ F).card)
    have hp_par : p ∈ par v := (Finset.mem_inter.mp hp).1
    have hq_par : q ∈ par v := (Finset.mem_inter.mp hq).1
    have hpF : p ∈ F := (Finset.mem_inter.mp hp).2
    have hqF : q ∈ F := (Finset.mem_inter.mp hq).2
    have hadj : coParAdj par p q := ⟨hpq, v, hp_par, hq_par⟩
    have hmem_Itf_of_notAtri : ∀ x ∈ F, x ∉ D.T_set.biUnion id → x ∈ D.I_tf := fun x hxF hxnot => by
      rcases Finset.mem_union.mp hxF with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact h1
        · rcases Finset.mem_biUnion.mp h2 with ⟨T, hT, hxT⟩
          rcases Finset.mem_biUnion.mp (hbp_in_B T hT hxT) with ⟨Q, hQ, hxQ⟩
          exact absurd (Finset.mem_biUnion.mpr ⟨Q, hBlock_sub T (hS_sub hT) Q hQ, hxQ⟩) hxnot
      · rcases Finset.mem_biUnion.mp h3 with ⟨Q, hQ, hxQ⟩
        rw [Finset.mem_singleton] at hxQ; subst hxQ
        exact absurd (Finset.mem_biUnion.mpr ⟨Q, (Finset.mem_sdiff.mp hQ).1,
          (hpickOut_mem (Finset.mem_sdiff.mp hQ).1 (by simp)).1⟩) hxnot
    have hp_Atri : p ∈ D.T_set.biUnion id := by
      by_contra hnot
      have hp_Itf := hmem_Itf_of_notAtri p hpF hnot
      have hq_not : q ∉ D.T_set.biUnion id := fun hqA => by
        rcases Finset.mem_biUnion.mp hqA with ⟨Q, hQ, hqQ⟩
        exact hnot (Finset.mem_biUnion.mpr ⟨Q, hQ, D.hT_isolated Q hQ q hqQ p (hF_subA hpF) (coParAdj_symm hadj)⟩)
      exact D.hItf_ind p hp_Itf q (hmem_Itf_of_notAtri q hqF hq_not) hadj
    let Q := triOf p
    have hQ_mem : Q ∈ D.T_set ∧ p ∈ Q := htriOf_mem hp_Atri
    have hqQ : q ∈ Q := D.hT_isolated Q hQ_mem.1 p hQ_mem.2 q (hF_subA hqF) hadj
    have hmem_case : ∀ x ∈ Q, x ∈ F → (Q ∈ Uncov ∧ x = pickOut Q ∅) ∨ (∃ T ∈ S, Q ∈ Block T ∧ x ∈ blockPick T) := by
      intro x hxQ hxF
      rcases Finset.mem_union.mp hxF with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact absurd hxQ (Finset.disjoint_left.mp (D.hItf_disj Q hQ_mem.1) h1)
        · rcases Finset.mem_biUnion.mp h2 with ⟨T, hT, hxT⟩
          rcases Finset.mem_biUnion.mp (hbp_in_B T hT hxT) with ⟨Q', hQ', hxQ'⟩
          have hQQ' : Q = Q' := by
            by_contra hne
            exact Finset.disjoint_left.mp (D.hT_disj Q hQ_mem.1 Q' (hBlock_sub T (hS_sub hT) Q' hQ') hne) hxQ hxQ'
          exact Or.inr ⟨T, hT, hQQ' ▸ hQ', hxT⟩
      · rcases Finset.mem_biUnion.mp h3 with ⟨Q', hQ', hxQ'⟩
        rw [Finset.mem_singleton] at hxQ'; subst hxQ'
        have hQQ' : Q = Q' := by
          by_contra hne
          exact Finset.disjoint_left.mp (D.hT_disj Q hQ_mem.1 Q' (Finset.mem_sdiff.mp hQ').1 hne) hxQ
            (hpickOut_mem (Finset.mem_sdiff.mp hQ').1 (by simp)).1
        exact Or.inl ⟨hQQ' ▸ hQ', by rw [hQQ']⟩
    have hQ_S : ∃ T ∈ S, Q ∈ Block T ∧ p ∈ blockPick T ∧ q ∈ blockPick T := by
      rcases hmem_case p hQ_mem.2 hpF with ⟨hQU, hpEq⟩ | ⟨T, hT, hQB, hpT⟩
      · rcases hmem_case q hqQ hqF with ⟨_, hqEq⟩ | ⟨T, hT, hQB, _⟩
        · exact absurd (hpEq.trans hqEq.symm) hpq
        · exact absurd (Finset.mem_biUnion.mpr ⟨T, hT, hQB⟩) (Finset.mem_sdiff.mp hQU).2
      · rcases hmem_case q hqQ hqF with ⟨hQU, _⟩ | ⟨T', hT', hQB', hqT'⟩
        · exact absurd (Finset.mem_biUnion.mpr ⟨T, hT, hQB⟩) (Finset.mem_sdiff.mp hQU).2
        · have hTT' : T = T' := by
            by_contra hne; exact Finset.disjoint_left.mp (hSBlocks_disj T hT T' hT' hne) hQB hQB'
          exact ⟨T, hT, hQB, hpT, hTT' ▸ hqT'⟩
    rcases hQ_S with ⟨T, hT, _, hpT, hqT⟩
    have hTSC := hS_sub hT
    have hQ_eq : Q = T ∨ Q = triOf (xOf T) := by
      by_contra hneither; push Not at hneither
      have honly : ∀ x ∈ Q, x ∈ blockPick T → x = pickOut Q (dagOutNbrs par (xOf T)) := fun x hxQ hxB => by
        rcases Finset.mem_union.mp hxB with hx3 | hxO
        · have heT := Finset.mem_product.mp (Finset.mem_filter.mp (hSC_good T hTSC).2).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
          rcases hx3 with rfl | rfl | rfl
          · exact absurd (htriOf_eq (hSC_sub hTSC) heT.1 ▸ htriOf_eq hQ_mem.1 hxQ).symm hneither.1
          · exact absurd (htriOf_eq (hSC_sub hTSC) heT.2 ▸ htriOf_eq hQ_mem.1 hxQ).symm hneither.1
          · exact absurd (htriOf_eq hQ_mem.1 hxQ).symm hneither.2
        · rcases Finset.mem_biUnion.mp hxO with ⟨Q', hQ', hxQ'⟩
          rw [Finset.mem_singleton] at hxQ'; subst hxQ'
          have hQQ' : Q = Q' := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (D.hT_disj Q hQ_mem.1 Q' (hBlock_sub T hTSC Q' (Finset.mem_sdiff.mp hQ').1) hne) hxQ
              (hpickOut_mem (hBlock_sub T hTSC Q' (Finset.mem_sdiff.mp hQ').1) (le_of_eq (hxOf_spec hTSC).2.2.1)).1
          rw [hQQ']
      exact hpq ((honly p hQ_mem.2 hpT).trans (honly q hqQ hqT).symm)
    have hin3 : ∀ x ∈ Q, x ∈ blockPick T → x ∈ ({(eChoice T).1, (eChoice T).2, xOf T} : Finset (Fin s)) := by
      intro x hxQ hxB
      rcases Finset.mem_union.mp hxB with hx3 | hxO
      · exact hx3
      · rcases Finset.mem_biUnion.mp hxO with ⟨Q', hQ', hxQ'⟩
        rw [Finset.mem_singleton] at hxQ'; subst hxQ'
        have hQQ' : Q = Q' := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (D.hT_disj Q hQ_mem.1 Q' (hBlock_sub T hTSC Q' (Finset.mem_sdiff.mp hQ').1) hne) hxQ
            (hpickOut_mem (hBlock_sub T hTSC Q' (Finset.mem_sdiff.mp hQ').1) (le_of_eq (hxOf_spec hTSC).2.2.1)).1
        have hnot := (Finset.mem_sdiff.mp hQ').2
        rw [← hQQ'] at hnot
        rcases hQ_eq with h1 | h2
        · exact absurd (h1 ▸ Finset.mem_insert_self _ _) hnot
        · exact absurd (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hnot
    have hp3 := hin3 p hQ_mem.2 hpT
    have hq3 := hin3 q hqQ hqT
    refine ⟨T, hT, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3 hq3
    have heT := Finset.mem_product.mp (Finset.mem_filter.mp (hSC_good T hTSC).2).1
    have hQT_of_mem : ∀ z ∈ Q, z ∈ T → Q = T := fun z hzQ hzT => by
      by_contra hne; exact Finset.disjoint_left.mp (D.hT_disj Q hQ_mem.1 T (hSC_sub hTSC) hne) hzQ hzT
    have hv_of_ab : (eChoice T).1 ∈ par v → (eChoice T).2 ∈ par v → v = xOf T := fun h1 h2 => by
      have hv_tar : v ∈ dagTargets par (eChoice T) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1, h2⟩
      rw [(hxOf_spec hTSC).1, Finset.mem_singleton] at hv_tar; exact hv_tar
    rcases hp3 with hp1 | hp2 | hpx <;> rcases hq3 with hq1 | hq2 | hqx
    · exact absurd (hp1.trans hq1.symm) hpq
    · exact Or.inl (hv_of_ab (hp1 ▸ hp_par) (hq2 ▸ hq_par))
    · have hQT := hQT_of_mem p hQ_mem.2 (hp1 ▸ heT.1)
      have hxQ : xOf T ∈ Q := hqx ▸ hqQ
      exact Or.inr ⟨hQT ▸ hxQ, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hqx ▸ hq_par⟩⟩
    · exact Or.inl (hv_of_ab (hq1 ▸ hq_par) (hp2 ▸ hp_par))
    · exact absurd (hp2.trans hq2.symm) hpq
    · have hQT := hQT_of_mem p hQ_mem.2 (hp2 ▸ heT.2)
      have hxQ : xOf T ∈ Q := hqx ▸ hqQ
      exact Or.inr ⟨hQT ▸ hxQ, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hqx ▸ hq_par⟩⟩
    · have hQT := hQT_of_mem q hqQ (hq1 ▸ heT.1)
      have hxQ : xOf T ∈ Q := hpx ▸ hQ_mem.2
      exact Or.inr ⟨hQT ▸ hxQ, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpx ▸ hp_par⟩⟩
    · have hQT := hQT_of_mem q hqQ (hq2 ▸ heT.2)
      have hxQ : xOf T ∈ Q := hpx ▸ hQ_mem.2
      exact Or.inr ⟨hQT ▸ hxQ, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpx ▸ hp_par⟩⟩
    · exact absurd (hpx.trans hqx.symm) hpq
  refine ⟨F, by omega, ?_, ?_⟩
  · refine d2InSub_le_one_of_deg2_sinks par h_dag F fun u huF hu2 w hwF huw => ?_
    rcases htwo_par u hu2 with ⟨T, hT, rfl | ⟨_, hch⟩⟩
    · exact hch_notF T hT w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩) hwF
    · exact hch_notF T hT u hch huF
  · intro hnoInt i hiK
    by_contra hgt
    rcases htwo_par i (by omega) with ⟨T, hT, rfl | ⟨hxT, _⟩⟩
    · have hxF : xOf T ∈ F := Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩))
      exact (Finset.mem_sdiff.mp hiK).2 hxF
    · exact hnoInt T (hS_sub hT) (xOf T) (hxOf_spec (hS_sub hT)).1 hxT

/-- Core triangle-packing engine producing BOTH the `111 * |K| ≤ 73 * s` (`D_2 = 1`) cut
AND the strict-1-parent-in-`F` `50 * |K| ≤ 33 * s` cut cleanly via `exists_dagTriDecomp` +
`dagTriDecomp_block_pack`! -/
private theorem max_indeg2_dag_d2_one_core {s : ℕ} (par : Fin s → Finset (Fin s))
    (h_dag : ∀ i j : Fin s, j ∈ par i → j.val < i.val)
    (h_deg : ∀ i : Fin s, (par i).card ≤ 2) :
    (∃ K : Finset (Fin s),
      111 * K.card ≤ 73 * s ∧
      ∀ i ∈ Finset.univ \ K, d2InSub par (Finset.univ \ K) i ≤ 1) ∧
    (∃ K : Finset (Fin s),
      50 * K.card ≤ 33 * s ∧
      (∀ i ∈ Finset.univ \ K, d2InSub par (Finset.univ \ K) i ≤ 1) ∧
      (∀ i ∈ K, (par i ∩ (Finset.univ \ K)).card ≤ 1)) := by
  classical
  by_cases hs0 : s = 0
  · subst hs0
    exact ⟨⟨∅, by simp, fun i _ => i.elim0⟩, ⟨∅, by simp, fun i _ => i.elim0, fun i _ => i.elim0⟩⟩
  let z0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs0⟩
  obtain ⟨D⟩ := exists_dagTriDecomp par h_deg
  let TE := D.T_set.biUnion dagTriEdges
  let GoodTE := TE \ D.BadTE
  set t₃ := D.T_set.card
  set δ₃ := s - 3 * t₃
  have hBase := D.hBase_ineq
  have hBad := D.hBadTE_le
  have h3t := D.h3t_le
  -- Step 6A: `SC_T` (`3 * SC_T.card + 7 * δ₃ ≥ s`) → `111 * |K₁| ≤ 73 * s`!
  let SC_T := D.T_set.filter fun T => ∃ e ∈ dagTriEdges T, e ∈ GoodTE
  have hSCT_lb : s ≤ 3 * SC_T.card + 7 * δ₃ := by
    have hbad_ge : 3 * (D.T_set \ SC_T).card ≤ D.BadTE.card := by
      have hsub : ((D.T_set \ SC_T).biUnion dagTriEdges) ⊆ D.BadTE := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨T, hT, heT⟩
        have hTmem : T ∈ D.T_set := (Finset.mem_sdiff.mp hT).1
        have hTnot : T ∉ SC_T := (Finset.mem_sdiff.mp hT).2
        have heTE : e ∈ TE := Finset.mem_biUnion.mpr ⟨T, hTmem, heT⟩
        by_contra hnotBad
        exact hTnot (Finset.mem_filter.mpr ⟨hTmem, e, heT, Finset.mem_sdiff.mpr ⟨heTE, hnotBad⟩⟩)
      have hcard : ((D.T_set \ SC_T).biUnion dagTriEdges).card = 3 * (D.T_set \ SC_T).card := by
        rw [Finset.card_biUnion (fun T₁ h₁ T₂ h₂ hne =>
          D.hTE_disj T₁ (Finset.mem_sdiff.mp h₁).1 T₂ (Finset.mem_sdiff.mp h₂).1 hne)]
        calc ∑ T ∈ D.T_set \ SC_T, (dagTriEdges T).card
            = ∑ _T ∈ D.T_set \ SC_T, 3 := Finset.sum_congr rfl fun T hT => card_lt_pairs_eq_three (D.hT_card T (Finset.mem_sdiff.mp hT).1)
          _ = 3 * (D.T_set \ SC_T).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hle := Finset.card_le_card hsub; omega
    have hsd : (D.T_set \ SC_T).card + SC_T.card = t₃ :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ D.T_set)
    omega
  let eChoice1 : Finset (Fin s) → Fin s × Fin s := fun T =>
    if h : ∃ e ∈ dagTriEdges T, e ∈ GoodTE then h.choose else (z0, z0)
  obtain ⟨F₁, hF₁_bnd, hF₁_d2, _⟩ := dagTriDecomp_block_pack h_dag h_deg z0 D SC_T eChoice1
    (Finset.filter_subset _ D.T_set)
    (fun T hT => by
      have h := (Finset.mem_filter.mp hT).2
      dsimp only [eChoice1]; rw [dif_pos h]; exact ⟨h.choose_spec.2, h.choose_spec.1⟩)
  let K₁ := Finset.univ \ F₁
  have hF₁_eq : Finset.univ \ K₁ = F₁ := by
    ext x; simp only [K₁, Finset.mem_sdiff, Finset.mem_univ, true_and, Classical.not_not]
  have hK₁_card : K₁.card + F₁.card = s := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ F₁), Finset.card_univ, Fintype.card_fin]
    have hle : F₁.card ≤ s := by simpa using Finset.card_le_univ F₁
    omega
  -- Step 6B: `SC_T_ext` (excluding internal target `x ∈ T`: `3 * SC_T_ext.card + 10 * δ₃ ≥ s`) → `50 * |K₂| ≤ 33 * s`!
  let SC_T_ext := D.T_set.filter fun T => ∃ e ∈ dagTriEdges T, e ∈ GoodTE ∧ ∀ x ∈ dagTargets par e, x ∉ T
  have hSCT_ext_lb : s ≤ 3 * SC_T_ext.card + 10 * δ₃ := by
    have hbad_ge2 : ∀ T ∈ D.T_set \ SC_T_ext, 2 ≤ (dagTriEdges T ∩ D.BadTE).card := by
      intro T hT
      have hTmem : T ∈ D.T_set := (Finset.mem_sdiff.mp hT).1
      have hTnot : T ∉ SC_T_ext := (Finset.mem_sdiff.mp hT).2
      have htri3 : (dagTriEdges T).card = 3 := card_lt_pairs_eq_three (D.hT_card T hTmem)
      let G_T := dagTriEdges T \ D.BadTE
      have hGT_le1 : G_T.card ≤ 1 := by
        by_contra hgt
        obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < G_T.card)
        have he₁_tri : e₁ ∈ dagTriEdges T := (Finset.mem_sdiff.mp he₁).1
        have he₂_tri : e₂ ∈ dagTriEdges T := (Finset.mem_sdiff.mp he₂).1
        have he₁_good : e₁ ∈ GoodTE := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨T, hTmem, he₁_tri⟩, (Finset.mem_sdiff.mp he₁).2⟩
        have he₂_good : e₂ ∈ GoodTE := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨T, hTmem, he₂_tri⟩, (Finset.mem_sdiff.mp he₂).2⟩
        have hex₁ : ∃ x₁ ∈ dagTargets par e₁, x₁ ∈ T := by
          by_contra h; push Not at h; exact hTnot (Finset.mem_filter.mpr ⟨hTmem, e₁, he₁_tri, he₁_good, h⟩)
        have hex₂ : ∃ x₂ ∈ dagTargets par e₂, x₂ ∈ T := by
          by_contra h; push Not at h; exact hTnot (Finset.mem_filter.mpr ⟨hTmem, e₂, he₂_tri, he₂_good, h⟩)
        rcases hex₁ with ⟨x₁, hx₁_tar, hx₁T⟩; rcases hex₂ with ⟨x₂, hx₂_tar, hx₂T⟩
        have hx_max : ∀ (e : Fin s × Fin s), e ∈ dagTriEdges T → ∀ x ∈ dagTargets par e, x ∈ T →
            ∀ y ∈ T, y ≤ x := fun e heT x hx_tar hxT y hyT => by
          have h12 := Finset.mem_product.mp (Finset.mem_filter.mp heT).1
          have hlt : e.1 < e.2 := (Finset.mem_filter.mp heT).2
          have h1x : e.1.val < x.val := h_dag x e.1 (Finset.mem_filter.mp hx_tar).2.1
          have h2x : e.2.val < x.val := h_dag x e.2 (Finset.mem_filter.mp hx_tar).2.2
          have hTeq : ({e.1, e.2, x} : Finset (Fin s)) = T := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact h12.1
              · exact h12.2
              · exact hxT
            · have hne12 : e.1 ≠ e.2 := ne_of_lt hlt
              have hne1x : e.1 ≠ x := fun h => by rw [h] at h1x; exact lt_irrefl _ h1x
              have hne2x : e.2 ≠ x := fun h => by rw [h] at h2x; exact lt_irrefl _ h2x
              rw [D.hT_card T hTmem]
              simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
                hne12, hne1x, hne2x, or_self, not_false_eq_true, Finset.card_singleton, le_refl]
          rw [← hTeq] at hyT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
          rcases hyT with rfl | rfl | rfl
          · exact Fin.le_def.mpr (le_of_lt h1x)
          · exact Fin.le_def.mpr (le_of_lt h2x)
          · exact le_rfl
        have hxEq : x₁ = x₂ := le_antisymm (hx_max e₂ he₂_tri x₂ hx₂_tar hx₂T x₁ hx₁T)
          (hx_max e₁ he₁_tri x₁ hx₁_tar hx₁T x₂ hx₂T)
        exact Finset.disjoint_left.mp
          (D.htargets_disj e₁ (Finset.mem_sdiff.mp he₁_good).1 e₂ (Finset.mem_sdiff.mp he₂_good).1 hne)
          hx₁_tar (hxEq ▸ hx₂_tar)
      have hsplit : (dagTriEdges T ∩ D.BadTE).card + G_T.card = (dagTriEdges T).card := by
        change (dagTriEdges T ∩ D.BadTE).card + (dagTriEdges T \ D.BadTE).card = (dagTriEdges T).card
        rw [Finset.card_sdiff, Finset.inter_comm D.BadTE]
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := dagTriEdges T) (s₂ := D.BadTE)); omega
      omega
    have hbad_sum : 2 * (D.T_set \ SC_T_ext).card ≤ D.BadTE.card := by
      have hsub : ((D.T_set \ SC_T_ext).biUnion fun T => dagTriEdges T ∩ D.BadTE) ⊆ D.BadTE := fun e he => by
        rcases Finset.mem_biUnion.mp he with ⟨_, _, he'⟩; exact (Finset.mem_inter.mp he').2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_biUnion (fun T₁ h₁ T₂ h₂ hne =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (D.hTE_disj T₁ (Finset.mem_sdiff.mp h₁).1 T₂ (Finset.mem_sdiff.mp h₂).1 hne))] at hcard
      calc 2 * (D.T_set \ SC_T_ext).card
          = ∑ _T ∈ D.T_set \ SC_T_ext, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ T ∈ D.T_set \ SC_T_ext, (dagTriEdges T ∩ D.BadTE).card := Finset.sum_le_sum hbad_ge2
        _ ≤ D.BadTE.card := hcard
    have hsd : (D.T_set \ SC_T_ext).card + SC_T_ext.card = t₃ :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ D.T_set)
    omega
  let eChoice2 : Finset (Fin s) → Fin s × Fin s := fun T =>
    if h : ∃ e ∈ dagTriEdges T, e ∈ GoodTE ∧ ∀ x ∈ dagTargets par e, x ∉ T then h.choose else (z0, z0)
  obtain ⟨F₂, hF₂_bnd, hF₂_d2, hF₂_1par⟩ := dagTriDecomp_block_pack h_dag h_deg z0 D SC_T_ext eChoice2
    (Finset.filter_subset _ D.T_set)
    (fun T hT => by
      have h := (Finset.mem_filter.mp hT).2
      dsimp only [eChoice2]; rw [dif_pos h]; exact ⟨h.choose_spec.2.1, h.choose_spec.1⟩)
  let K₂ := Finset.univ \ F₂
  have hF₂_eq : Finset.univ \ K₂ = F₂ := by
    ext x; simp only [K₂, Finset.mem_sdiff, Finset.mem_univ, true_and, Classical.not_not]
  have hK₂_card : K₂.card + F₂.card = s := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ F₂), Finset.card_univ, Fintype.card_fin]
    have hle : F₂.card ≤ s := by simpa using Finset.card_le_univ F₂
    omega
  have hnoInt2 : ∀ T ∈ SC_T_ext, ∀ x, dagTargets par (eChoice2 T) = {x} → x ∉ T := fun T hT x hxEq => by
    have h := (Finset.mem_filter.mp hT).2
    dsimp only [eChoice2] at hxEq; rw [dif_pos h] at hxEq
    exact h.choose_spec.2.2 x (by rw [hxEq]; exact Finset.mem_singleton_self x)
  exact ⟨⟨K₁, by omega, by rw [hF₁_eq]; exact hF₁_d2⟩,
    ⟨K₂, by omega, by rw [hF₂_eq]; exact hF₂_d2, by rw [hF₂_eq]; exact hF₂_1par hnoInt2⟩⟩

/-- **THEOREM 4A (PURE GRAPH-THEORETIC `D_2 = 1` `73/111` CUT THEOREM — `max_indeg2_dag_d2_one_73_111_cut`):**
For EVERY DAG `par : Fin s → Finset (Fin s)` on `s` vertices with max in-degree `≤ 2`, there exists
a vertex cut `K ⊆ Fin s` of cardinality **`111 * K.card ≤ 73 * s`** (`|K| ≤ 0.65766 * s < (2/3) * s`)
such that the induced sub-DAG `G[V \ K]` has `D_2(G[V \ K]) ≤ 1` (at most ONE in-degree-2 vertex
along EVERY directed path inside `V \ K`)! -/
theorem max_indeg2_dag_d2_one_73_111_cut {s : ℕ} (par : Fin s → Finset (Fin s))
    (h_dag : ∀ i j : Fin s, j ∈ par i → j.val < i.val)
    (h_deg : ∀ i : Fin s, (par i).card ≤ 2) :
    ∃ K : Finset (Fin s),
      111 * K.card ≤ 73 * s ∧
      ∀ i ∈ Finset.univ \ K, d2InSub par (Finset.univ \ K) i ≤ 1 :=
  (max_indeg2_dag_d2_one_core par h_dag h_deg).1

/-- **THEOREM 4B (PURE GRAPH-THEORETIC `D_2 = 1` + STRICT-1-PARENT `33/50` CUT THEOREM):**
For EVERY DAG `par : Fin s → Finset (Fin s)` on `s` vertices with max in-degree `≤ 2`, there exists
a vertex cut `K ⊆ Fin s` of cardinality **`50 * K.card ≤ 33 * s`** (`|K| ≤ 0.66 * s < (2/3) * s`)
such that:
1. `D_2(G[V \ K]) ≤ 1` (`∀ i ∈ V \ K, d2InSub par (V \ K) i ≤ 1`), AND
2. **Every cut vertex `i ∈ K` has at most ONE parent in `V \ K`** (`∀ i ∈ K, (par i ∩ (V \ K)).card ≤ 1`),
   so sequential elimination of `K` never faces an unkilled 2-parent gate inside `K`! -/
theorem max_indeg2_dag_d2_one_strict1par_33_50_cut {s : ℕ} (par : Fin s → Finset (Fin s))
    (h_dag : ∀ i j : Fin s, j ∈ par i → j.val < i.val)
    (h_deg : ∀ i : Fin s, (par i).card ≤ 2) :
    ∃ K : Finset (Fin s),
      50 * K.card ≤ 33 * s ∧
      (∀ i ∈ Finset.univ \ K, d2InSub par (Finset.univ \ K) i ≤ 1) ∧
      (∀ i ∈ K, (par i ∩ (Finset.univ \ K)).card ≤ 1) :=
  (max_indeg2_dag_d2_one_core par h_dag h_deg).2

/-! ### D.3: Circuit Connection (`affDegCodim` & Unconditional `111/73 n` / `50/33 n` Lower Bounds) -/

/-- A cut `K ⊆ Fin s` in `C` is **cut-linearizable** if all gates in `K` become affine on an
affine subspace `a + W` of codimension `≤ K.card` (each cut gate costing `≤ 1` affine equation). -/
def HasCutLinearization {V : Type u} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {s : ℕ} (C : AndXorCircuit V s) (K : Finset (Fin s)) : Prop :=
  ∃ (a : V) (W : Submodule F2 V) (c : ℕ),
    Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
    c ≤ K.card ∧
    ∀ g ∈ K, ∃ (A : W →ₗ[F2] F2) (b : F2), ∀ w : W, C.evalGate (a + w.val) g = A w + b

/-- A circuit `C : AndXorCircuit V s` is **non-collapsing** if whenever all parents of a gate `i`
except at most one are affine on an affine subspace `a + W`, gate `i` does not hit an adversarial
`φ ≡ 1` alias collapse (i.e., `i` is either affine on `a + W` or killed to `0` by a single nonzero
affine equation on `W`). -/
def IsNonCollapsingStrictSparse11 {V : Type u} [AddCommGroup V] [Module F2 V]
    {s : ℕ} (C : AndXorCircuit V s) : Prop :=
  ∀ (i : Fin s) (a : V) (W : Submodule F2 V),
    (∃ p : Fin s, ∀ j ∈ parentSet C i, j ≠ p →
      ∃ (A : W →ₗ[F2] F2) (b : F2), ∀ w : W, C.evalGate (a + w.val) j = A w + b) →
    (∃ (A : W →ₗ[F2] F2) (b : F2), ∀ w : W, C.evalGate (a + w.val) i = A w + b) ∨
    (∃ (L : W →ₗ[F2] F2) (b : F2), L ≠ 0 ∧ ∀ w : W, L w + b = 0 → C.evalGate (a + w.val) i = 0)

/-- Every cut `K` with `∀ i ∈ K, |parentSet C i ∩ (univ \ K)| ≤ 1` in a non-collapsing circuit
automatically admits a cut linearization of codimension `≤ K.card`! -/
lemma isNonCollapsingStrictSparse11_hasCutLinearization {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s : ℕ} (C : AndXorCircuit V s)
    (hnc : IsNonCollapsingStrictSparse11 C) :
    ∀ (k : ℕ) (K : Finset (Fin s)), K.card = k →
      (∀ i ∈ K, (parentSet C i ∩ (Finset.univ \ K)).card ≤ 1) →
      HasCutLinearization C K := by
  classical
  intro k
  induction k with
  | zero =>
    intro K hK _
    have hemp : K = ∅ := Finset.card_eq_zero.mp hK
    subst hemp
    refine ⟨0, ⊤, 0, by simp, le_rfl, fun g hg => absurd hg (Finset.notMem_empty g)⟩
  | succ k ih =>
    intro K hK h1par
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    let i₀ : Fin s := K.max' hKne
    have hi₀K : i₀ ∈ K := Finset.max'_mem K hKne
    let K' := K.erase i₀
    have hK'_card : K'.card = k := by
      have h1 : K'.card + 1 = K.card := Finset.card_erase_add_one hi₀K; omega
    have hK'_1par : ∀ i ∈ K', (parentSet C i ∩ (Finset.univ \ K')).card ≤ 1 := fun i hi => by
      have hiK : i ∈ K := Finset.mem_of_mem_erase hi
      have hsub : parentSet C i ∩ (Finset.univ \ K') ⊆ parentSet C i ∩ (Finset.univ \ K) := by
        intro j hj
        have hj_par := (Finset.mem_inter.mp hj).1
        have hj_notK' := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).2).2
        have hj_ne_i0 : j ≠ i₀ := fun hEq => by
          have hlt := mem_parentSet_lt C hj_par
          have hle := Fin.le_def.mp (Finset.le_max' K i hiK)
          rw [hEq] at hlt; omega
        exact Finset.mem_inter.mpr ⟨hj_par, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
          fun hjK => hj_notK' (Finset.mem_erase.mpr ⟨hj_ne_i0, hjK⟩)⟩⟩
      exact le_trans (Finset.card_le_card hsub) (h1par i hiK)
    obtain ⟨a₁, W₁, c₁, hdim₁, hc₁, haff₁⟩ := ih K' hK'_card hK'_1par
    -- Show all parents of `i₀` except at most one are ALREADY affine on `a₁ + W₁`!
    have hpar_i0 : ∃ p : Fin s, ∀ j ∈ parentSet C i₀, j ≠ p →
        ∃ (A : W₁ →ₗ[F2] F2) (b : F2), ∀ w : W₁, C.evalGate (a₁ + w.val) j = A w + b := by
      let S := parentSet C i₀ ∩ (Finset.univ \ K)
      have hS1 : S.card ≤ 1 := h1par i₀ hi₀K
      by_cases hSne : S.Nonempty
      · let p := S.min' hSne
        have hpS : p ∈ S := Finset.min'_mem S hSne
        have hSing : S = {p} := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (le_antisymm hS1 (Finset.card_pos.mpr hSne))
          rw [hq] at hpS ⊢; rw [Finset.mem_singleton.mp hpS]
        refine ⟨p, fun j hj hjp => ?_⟩
        have hjK : j ∈ K := by
          by_contra hnotK
          have hjS : j ∈ S := Finset.mem_inter.mpr ⟨hj, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnotK⟩⟩
          rw [hSing, Finset.mem_singleton] at hjS; exact hjp hjS
        have hj_ne : j ≠ i₀ := fun h => by have := mem_parentSet_lt C hj; rw [h] at this; exact lt_irrefl _ this
        exact haff₁ j (Finset.mem_erase.mpr ⟨hj_ne, hjK⟩)
      · have hSemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        refine ⟨i₀, fun j hj _ => ?_⟩
        have hjK : j ∈ K := by
          by_contra hnotK
          have hjS : j ∈ S := Finset.mem_inter.mpr ⟨hj, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnotK⟩⟩
          rw [hSemp] at hjS; exact Finset.notMem_empty j hjS
        have hj_ne : j ≠ i₀ := fun h => by have := mem_parentSet_lt C hj; rw [h] at this; exact lt_irrefl _ this
        exact haff₁ j (Finset.mem_erase.mpr ⟨hj_ne, hjK⟩)
    rcases hnc i₀ a₁ W₁ hpar_i0 with ⟨Ai0, bi0, hAi0⟩ | ⟨L, b, hLne, hLkill⟩
    · refine ⟨a₁, W₁, c₁, hdim₁, by omega, fun g hg => ?_⟩
      by_cases hgi : g = i₀
      · subst hgi; exact ⟨Ai0, bi0, hAi0⟩
      · exact haff₁ g (Finset.mem_erase.mpr ⟨hgi, hg⟩)
    · obtain ⟨a₂, hdim₂, hvan₂⟩ := exists_aff_hyperplane_vanish L hLne b
      let W₂ : Submodule F2 W₁ := LinearMap.ker L
      obtain ⟨a₃, W₃, eqW, hdim₃, ha₃⟩ := subspace_compose_aff a₁ W₁ hdim₁ a₂ W₂ hdim₂
      refine ⟨a₃, W₃, c₁ + 1, hdim₃, by omega, fun g hg => ?_⟩
      by_cases hgi : g = i₀
      · subst hgi
        refine ⟨0, 0, fun w => ?_⟩
        rw [ha₃ w, hLkill _ (hvan₂ (eqW.symm w))]; simp
      · obtain ⟨Ag, bg, hAg⟩ := haff₁ g (Finset.mem_erase.mpr ⟨hgi, hg⟩)
        refine ⟨Ag.comp (W₂.subtype.comp eqW.symm.toLinearMap), Ag a₂ + bg, fun w => ?_⟩
        rw [ha₃ w, hAg (a₂ + (eqW.symm w).val)]
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, map_add]; ring

/-- **CUT-TO-`D_2 = 1` DEGREE-CODIMENSION BRIDGE (`d2_le_one_cut_degCodim`):**
For EVERY circuit `C : AndXorCircuit V s`, EVERY cut `K ⊆ Fin s` with `F := Finset.univ \ K`
satisfying `D_2(G[F]) ≤ 1` and `HasCutLinearization C K`, and EVERY `d ≥ 1`:
  **`affDegCodim C.eval (3 * (d + 1) + 1) ≤ K.card + (s - K.card) / (d + 1)`**
  (and `≤ K.card + s / (d + 1)`)! -/
theorem d2_le_one_cut_degCodim {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s d : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (K : Finset (Fin s))
    (hd2 : ∀ i ∈ Finset.univ \ K, d2InSub (parentSet C) (Finset.univ \ K) i ≤ 1)
    (hlin : HasCutLinearization C K) :
    affDegCodim C.eval (3 * (d + 1) + 1) ≤ K.card + (s - K.card) / (d + 1) := by
  classical
  obtain ⟨a₀, W₀, c₀, hdim₀, hc₀, haffK⟩ := hlin
  let F := Finset.univ \ K
  let C₀ := restrictAffCircuit a₀ W₀ C
  let Ag : Fin s → (W₀ →ₗ[F2] F2) := fun g => if h : g ∈ K then (haffK g h).choose else 0
  let bg : Fin s → F2 := fun g => if h : g ∈ K then (haffK g h).choose_spec.choose else 0
  have hAff : ∀ g ∈ K, ∀ w : W₀, C₀.evalGate w g = Ag g w + bg g := fun g hg w => by
    rw [restrictAffCircuit_evalGate]; dsimp only [Ag, bg]; rw [dif_pos hg, dif_pos hg]
    exact (haffK g hg).choose_spec.choose_spec w
  let e : Fin F.card ≃o F := F.orderIsoOfFin rfl
  let C_F : AndXorCircuit W₀ F.card :=
    { Lx := fun i => C₀.Lx (e i).val + ∑ g ∈ K, C₀.Lp (e i).val g • Ag g
      Lp := fun i j => C₀.Lp (e i).val (e j).val
      Lc := fun i => C₀.Lc (e i).val + ∑ g ∈ K, C₀.Lp (e i).val g * bg g
      Rx := fun i => C₀.Rx (e i).val + ∑ g ∈ K, C₀.Rp (e i).val g • Ag g
      Rp := fun i j => C₀.Rp (e i).val (e j).val
      Rc := fun i => C₀.Rc (e i).val + ∑ g ∈ K, C₀.Rp (e i).val g * bg g
      Ox := C₀.Ox + ∑ g ∈ K, C₀.Op g • Ag g
      Op := fun i => C₀.Op (e i).val
      Oc := C₀.Oc + ∑ g ∈ K, C₀.Op g * bg g
      hLp := fun i j hij => C₀.hLp _ _ (Fin.le_def.mp (e.le_iff_le.mpr hij))
      hRp := fun i j hij => C₀.hRp _ _ (Fin.le_def.mp (e.le_iff_le.mpr hij)) }
  have hgate_eq : ∀ (w : W₀) (k : ℕ) (hk : k < F.card),
      C_F.evalGate w ⟨k, hk⟩ = C₀.evalGate w (e ⟨k, hk⟩).val := by
    intro w k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let i : Fin F.card := ⟨k, hk⟩
      let v : Fin s := (e i).val
      change C_F.evalGate w i = C₀.evalGate w v
      rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq,
        AndXorCircuit.evalL, AndXorCircuit.evalL, AndXorCircuit.evalR, AndXorCircuit.evalR]
      have hsplit : ∀ (coef : Fin s → F2),
          (∀ q : Fin s, v.val ≤ q.val → coef q = 0) →
          (∑ g ∈ K, coef g * Ag g w) + (∑ g ∈ K, coef g * bg g) +
          (∑ j : Fin F.card, coef (e j).val * C_F.evalGate w j) =
          ∑ q : Fin s, coef q * C₀.evalGate w q := by
        intro coef hcoef
        have hKsum : (∑ g ∈ K, coef g * Ag g w) + (∑ g ∈ K, coef g * bg g) =
            ∑ g ∈ K, coef g * C₀.evalGate w g := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun g hg => by rw [hAff g hg w]; ring
        have hFsum : (∑ j : Fin F.card, coef (e j).val * C_F.evalGate w j) =
            ∑ q ∈ F, coef q * C₀.evalGate w q :=
          Finset.sum_bij (fun j _ => (e j).val) (fun j _ => (e j).2)
            (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
            (fun q hq => ⟨e.symm ⟨q, hq⟩, Finset.mem_univ _, by simp⟩) fun j _ => by
              by_cases hlt : j.val < k
              · rw [ih j.val hlt j.isLt]
              · have h0 : coef (e j).val = 0 := hcoef _ (Fin.le_def.mp (e.le_iff_le.mpr (Fin.le_def.mpr (by show k ≤ j.val; omega))))
                rw [h0, zero_mul, zero_mul]
        rw [hKsum, hFsum, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ K)]
      have hL := hsplit (C₀.Lp v) (C₀.hLp v)
      have hR := hsplit (C₀.Rp v) (C₀.hRp v)
      simp only [C_F, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have hLeq : C₀.Lx v w + (∑ g ∈ K, C₀.Lp v g * Ag g w) + (∑ j : Fin F.card, C₀.Lp v (e j).val * C_F.evalGate w j) +
          (C₀.Lc v + ∑ g ∈ K, C₀.Lp v g * bg g) =
          C₀.Lx v w + (∑ q : Fin s, C₀.Lp v q * C₀.evalGate w q) + C₀.Lc v := by linear_combination hL
      have hReq : C₀.Rx v w + (∑ g ∈ K, C₀.Rp v g * Ag g w) + (∑ j : Fin F.card, C₀.Rp v (e j).val * C_F.evalGate w j) +
          (C₀.Rc v + ∑ g ∈ K, C₀.Rp v g * bg g) =
          C₀.Rx v w + (∑ q : Fin s, C₀.Rp v q * C₀.evalGate w q) + C₀.Rc v := by linear_combination hR
      rw [hLeq, hReq]
  have heval_F : ∀ w : W₀, C_F.eval w = C.eval (a₀ + w.val) := fun w => by
    rw [← restrictAffCircuit_eval a₀ W₀ C w]
    change C_F.eval w = C₀.eval w
    unfold AndXorCircuit.eval
    have hKsum : (∑ g ∈ K, C₀.Op g * Ag g w) + (∑ g ∈ K, C₀.Op g * bg g) =
        ∑ g ∈ K, C₀.Op g * C₀.evalGate w g := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g hg => by rw [hAff g hg w]; ring
    have hFsum : (∑ j : Fin F.card, C_F.Op j * C_F.evalGate w j) =
        ∑ q ∈ F, C₀.Op q * C₀.evalGate w q :=
      Finset.sum_bij (fun j _ => (e j).val) (fun j _ => (e j).2)
        (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
        (fun q hq => ⟨e.symm ⟨q, hq⟩, Finset.mem_univ _, by simp⟩) fun j _ => by
          change C₀.Op (e j).val * C_F.evalGate w j = _; rw [hgate_eq w j.val j.isLt]
    have htot : (∑ q : Fin s, C₀.Op q * C₀.evalGate w q) =
        (∑ g ∈ K, C₀.Op g * C₀.evalGate w g) + (∑ q ∈ F, C₀.Op q * C₀.evalGate w q) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ K)]
    simp only [C_F, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hFsum' : (∑ j : Fin F.card, C₀.Op (e j).val * C_F.evalGate w j) =
        ∑ q ∈ F, C₀.Op q * C₀.evalGate w q := hFsum
    rw [hFsum', htot]; linear_combination hKsum
  -- Prove `multiParentDepth C_F i ≤ d2InSub (parentSet C) F (e i).val ≤ 1` for all `i : Fin F.card`!
  have hmpd_le : ∀ (k : ℕ) (hk : k < F.card),
      multiParentDepth C_F ⟨k, hk⟩ ≤ d2InSub (parentSet C) F (e ⟨k, hk⟩).val := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let i : Fin F.card := ⟨k, hk⟩
      change multiParentDepth C_F i ≤ d2InSub (parentSet C) F (e i).val
      rw [multiParentDepth_eq, d2InSub_eq (parentSet C) (fun u v h => mem_parentSet_lt C h) F (e i).val]
      have hpar_map : ∀ j ∈ parentSet C_F i, (e j).val ∈ parentSet C (e i).val ∩ F := fun j hj =>
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (e j).2⟩
      have hcard_le : (parentSet C_F i).card ≤ (parentSet C (e i).val ∩ F).card :=
        Finset.card_le_card_of_injOn (fun j => (e j).val) (fun j hj => hpar_map j (Finset.mem_coe.mp hj))
          (fun _ _ _ _ h => e.injective (Subtype.ext h))
      have hsup_le : (parentSet C_F i).sup (fun j => multiParentDepth C_F j) ≤
          (parentSet C (e i).val ∩ F).sup (fun u => d2InSub (parentSet C) F u) := by
        refine Finset.sup_le fun j hj => ?_
        have hlt : j.val < k := mem_parentSet_lt C_F hj
        exact le_trans (ih j.val hlt j.isLt)
          (Finset.le_sup (f := fun u => d2InSub (parentSet C) F u) (hpar_map j hj))
      split_ifs <;> omega
  have hL1 : ∀ i : Fin F.card, multiParentDepth C_F i ≤ 1 := fun i =>
    le_trans (hmpd_le i.val i.isLt) (hd2 (e i).val (e i).2)
  -- Apply Theorem 1C (`bounded_multiParentDepth_degCodim`) at `L = 1`!
  have hboundF := (bounded_multiParentDepth_degCodim (L := 1) hd C_F hL1).1
  have h3d : (2 ^ (1 + 1) - 1) * (d + 1) + 1 = 3 * (d + 1) + 1 := by ring
  rw [h3d] at hboundF
  have hsp_le_F : (singleParentGates C_F).card ≤ F.card := le_trans (Finset.card_le_univ _) (by simp)
  have hcodF : affDegCodim C_F.eval (3 * (d + 1) + 1) ≤ F.card / (d + 1) :=
    le_trans hboundF (Nat.div_le_div_right hsp_le_F)
  -- Unpack witness `(a₁, W₁)` of `affDegCodim C_F.eval` and compose with `(a₀, W₀)`!
  obtain ⟨a₁, W₁, hdim₁, hdeg₁⟩ := affDegCodim_spec C_F.eval (3 * (d + 1) + 1)
  obtain ⟨a₃, W₃, eqW, hdim₃, ha₃⟩ := subspace_compose_aff a₀ W₀ hdim₀ a₁ W₁ hdim₁
  have hdeg₃ : IsSumOfAffineProducts (3 * (d + 1)) (fun w : W₃ => C.eval (a₃ + w.val)) := by
    have hcomp := isSumOfAffineProducts_comp_aff hdeg₁ 0 eqW.symm.toLinearMap
    refine isSumOfAffineProducts_congr hcomp fun w => ?_
    rw [zero_add, LinearEquiv.coe_toLinearMap, heval_F, ← ha₃ w]
  have hF_card : F.card = s - K.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
  have hdivEq : F.card / (d + 1) = (s - K.card) / (d + 1) := congrArg (· / (d + 1)) hF_card
  have htot := affDegCodim_le_of_has (f := C.eval) (r := 3 * (d + 1) + 1) ⟨a₃, W₃, hdim₃, hdeg₃⟩
  omega

/-- **THEOREM 4C (`strictSparseDAG11_d2_one_73_111_degCodim`):**
Every `StrictSparseDAG(1, 1)` circuit `C : AndXorCircuit V s` possesses a `D_2 = 1` cut `K`
of size `111 * K.card ≤ 73 * s`; whenever `HasCutLinearization C K` holds, for every `d ≥ 1`:
  **`111 * affDegCodim C.eval (3 * (d + 1) + 1) ≤ 73 * s + 111 * (s / (d + 1))`**! -/
theorem strictSparseDAG11_d2_one_73_111_degCodim {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s : ℕ} (C : AndXorCircuit V s) (hss : IsStrictSparseDAG11 C) :
    ∃ K : Finset (Fin s),
      111 * K.card ≤ 73 * s ∧
      (∀ i ∈ Finset.univ \ K, d2InSub (parentSet C) (Finset.univ \ K) i ≤ 1) ∧
      (HasCutLinearization C K → ∀ d : ℕ, 1 ≤ d →
        111 * affDegCodim C.eval (3 * (d + 1) + 1) ≤ 73 * s + 111 * (s / (d + 1))) := by
  obtain ⟨K, hK_card, hK_d2⟩ := max_indeg2_dag_d2_one_73_111_cut (parentSet C)
    (fun i j h => mem_parentSet_lt C h) (fun i => hss.parentSet_card_le_two i)
  refine ⟨K, hK_card, hK_d2, fun hlin d hd => ?_⟩
  have h1 := d2_le_one_cut_degCodim hd C K hK_d2 hlin
  have hdiv : (s - K.card) / (d + 1) ≤ s / (d + 1) := Nat.div_le_div_right (Nat.sub_le s K.card)
  omega

/-- **THEOREM 4D (EXPLICIT `111/73 n > 1.5205 n` LOWER BOUND ON `Tr(x^{2^{√n+1}-1})`):**
For every prime `n ≥ 1024` and every `StrictSparseDAG(1, 1)` circuit `C` computing
`Tr(x^{2^{Nat.sqrt n + 1} - 1})` whose `73/111` `D_2 = 1` cut admits a cut linearization:
  **`111 * n ≤ 73 * s + 111 * k_n + 111 * (2 * n / ((Nat.sqrt n - 1) / 3))`**
(`s ≥ (111/73) n - O(n^{3/4}) > 1.5205 n`, even at `r_x = n, q_1 = 1, q_sink = 1`)! -/
theorem strictSparseDAG11_cut_linearizable_111_73_trace_lower_bound {n s : ℕ}
    (hn_prime : Nat.Prime n) (hn : 1024 ≤ n)
    (C : AndXorCircuit (GaloisField 2 n) s) (hss : IsStrictSparseDAG11 C)
    (hcomp : ∀ x : GaloisField 2 n,
      C.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1)))
    (hcut_lin : ∀ K : Finset (Fin s), 111 * K.card ≤ 73 * s →
      (∀ i ∈ Finset.univ \ K, d2InSub (parentSet C) (Finset.univ \ K) i ≤ 1) →
      HasCutLinearization C K) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    111 * n ≤ 73 * s + 111 * k_n + 111 * (2 * n / ((r - 1) / 3)) := by
  set r := Nat.sqrt n
  set w := 2 * r + 4
  set T := Nat.sqrt (n / w)
  set k_n := n / (T + 1) + T * w + r - 1
  obtain ⟨hk_ub, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn
  refine ⟨hk_ub, ?_⟩
  change 111 * n ≤ 73 * s + 111 * k_n + 111 * (2 * n / ((r - 1) / 3))
  by_cases hs : 2 * n ≤ s
  · omega
  · have hr32 : 32 ≤ r := Nat.le_sqrt.mpr (by omega)
    set d := (r - 1) / 3 - 1
    have hd1 : 1 ≤ d := by omega
    have hdeg_le : 3 * (d + 1) + 1 ≤ r := by omega
    have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
    have hcod_lb : n ≤ affDegCodim C.eval (3 * (d + 1) + 1) + k_n := by
      change IsDirectionalDegResistant
        (fun x : GaloisField 2 n => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1)))
        k_n (r - 1) at hres
      have h1 := finrank_le_affDegCodim_add_of_degResistant (r := 3 * (d + 1) + 1) (by omega) hres
      rw [hfin] at h1
      have hEq : affDegCodim C.eval (3 * (d + 1) + 1) =
          affDegCodim (fun x : GaloisField 2 n => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1)))
            (3 * (d + 1) + 1) := by rw [funext hcomp]
      rwa [hEq]
    obtain ⟨K, hK_card, hK_d2, hK_cod⟩ := strictSparseDAG11_d2_one_73_111_degCodim C hss
    have h111 := hK_cod (hcut_lin K hK_card hK_d2) d hd1
    have hd_eq : d + 1 = (r - 1) / 3 := by omega
    rw [hd_eq] at h111 hcod_lb
    have hdiv : s / ((r - 1) / 3) ≤ 2 * n / ((r - 1) / 3) := Nat.div_le_div_right (by omega)
    omega

/-- **THEOREM 4E (UNCONDITIONAL NON-COLLAPSING `StrictSparseDAG(1, 1)` `50/33 n > 1.5151 n` LOWER BOUND):**
Without ANY assumption on a cut `K`, EVERY `IsStrictSparseDAG11` AND `IsNonCollapsingStrictSparse11`
circuit `C` obeys:
1. `50 * affDegCodim C.eval (3 * (d + 1) + 1) ≤ 33 * s + 50 * (s / (d + 1))` for all `d ≥ 1`, AND
2. `50 * n ≤ 33 * s + 50 * k_n + 50 * (2 * n / ((Nat.sqrt n - 1) / 3))` on `Tr(x^{2^{√n+1}-1})`! -/
theorem strictSparseDAG11_nonCollapsing_50_33_degCodim {V : Type u} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] {s d : ℕ} (hd : 1 ≤ d)
    (C : AndXorCircuit V s) (hss : IsStrictSparseDAG11 C) (hnc : IsNonCollapsingStrictSparse11 C) :
    50 * affDegCodim C.eval (3 * (d + 1) + 1) ≤ 33 * s + 50 * (s / (d + 1)) := by
  obtain ⟨K, hK_card, hK_d2, hK_1par⟩ := max_indeg2_dag_d2_one_strict1par_33_50_cut (parentSet C)
    (fun i j h => mem_parentSet_lt C h) (fun i => hss.parentSet_card_le_two i)
  have hlin : HasCutLinearization C K :=
    isNonCollapsingStrictSparse11_hasCutLinearization C hnc K.card K rfl hK_1par
  have h1 := d2_le_one_cut_degCodim hd C K hK_d2 hlin
  have hdiv : (s - K.card) / (d + 1) ≤ s / (d + 1) := Nat.div_le_div_right (Nat.sub_le s K.card)
  omega

theorem strictSparseDAG11_nonCollapsing_50_33_trace_lower_bound {n s : ℕ}
    (hn_prime : Nat.Prime n) (hn : 1024 ≤ n)
    (C : AndXorCircuit (GaloisField 2 n) s) (hss : IsStrictSparseDAG11 C)
    (hnc : IsNonCollapsingStrictSparse11 C)
    (hcomp : ∀ x : GaloisField 2 n,
      C.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (Nat.sqrt n + 1) - 1))) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    50 * n ≤ 33 * s + 50 * k_n + 50 * (2 * n / ((r - 1) / 3)) := by
  set r := Nat.sqrt n
  set w := 2 * r + 4
  set T := Nat.sqrt (n / w)
  set k_n := n / (T + 1) + T * w + r - 1
  obtain ⟨hk_ub, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn
  refine ⟨hk_ub, ?_⟩
  change 50 * n ≤ 33 * s + 50 * k_n + 50 * (2 * n / ((r - 1) / 3))
  by_cases hs : 2 * n ≤ s
  · omega
  · have hr32 : 32 ≤ r := Nat.le_sqrt.mpr (by omega)
    set d := (r - 1) / 3 - 1
    have hd1 : 1 ≤ d := by omega
    have hdeg_le : 3 * (d + 1) + 1 ≤ r := by omega
    have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
    have hcod_lb : n ≤ affDegCodim C.eval (3 * (d + 1) + 1) + k_n := by
      change IsDirectionalDegResistant
        (fun x : GaloisField 2 n => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1)))
        k_n (r - 1) at hres
      have h1 := finrank_le_affDegCodim_add_of_degResistant (r := 3 * (d + 1) + 1) (by omega) hres
      rw [hfin] at h1
      have hEq : affDegCodim C.eval (3 * (d + 1) + 1) =
          affDegCodim (fun x : GaloisField 2 n => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1)))
            (3 * (d + 1) + 1) := by rw [funext hcomp]
      rwa [hEq]
    have h50 := strictSparseDAG11_nonCollapsing_50_33_degCodim hd1 C hss hnc
    have hd_eq : d + 1 = (r - 1) / 3 := by omega
    rw [hd_eq] at h50 hcod_lb
    have hdiv : s / ((r - 1) / 3) ≤ 2 * n / ((r - 1) / 3) := Nat.div_le_div_right (by omega)
    omega

end PartD_GraphTheoreticD2One73Over111CutAndCircuitBounds

end SparseDAGAndBoundedMultiParent
