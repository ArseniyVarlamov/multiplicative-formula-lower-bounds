import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import CircuitDiffFourier.HeavyLightSqrtLogAndPfaffianSeparationBounds
import CircuitDiffFourier.FrobeniusMultiOutputAndArbitraryDepthAMGM

/-!
# Track 15 Module 34: Decoupled Indicator Identity, Sharp `k = o(n)` / `n^{1-ε}` `ω(n)` DAG Phase Transition, Unbounded-Top Bottleneck, Hybrid `H_lin + S_spec` Unification, All-`t` Quadratic-Pair Pfaffian, Block-Symplectic Annihilator, Exact `MOD_3` `L^∧` & 6-Line Gowers `U^{d+1}` Subspace Lower Bounds

This module machine-verifies (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `maxHeartbeats`
overrides, 0 custom axioms, 0 compiler warnings, standard Lean axioms
`[propext, Classical.choice, Quot.sound]` only) the complete Wave 17 Strike C breakthroughs:

1. **Part 1 — 4-Line Decoupled Indicator Identity & Sharp `k = o(n)` / `n^{1-ε}` `ω(n)` DAG Phase Transition:**
   - `decoupled_indicator_identity`: Exact pointwise Boolean identity `I_b(x) = J_b(x)` eliminating
     Module 32's `2^k` degree blowup down to `(k_nl + 1)` and decoupling specialization cost from `k`
     to exact per-component syntactic reference support `P_j := (C.shared j).refSupport`.
   - `weighted_arity_k_shared_dag_degCodim_bound`, `bounded_arity_k_shared_dag_degCodim_bound`, and
     `unrestricted_k_shared_dag_degCodim_sharpening`: Refined degree-codimension bounds partitioning
     shared nodes into `k_nl` nonlinear gates, `k_aff` affine-with-`x` wires, and arbitrarily many
     0-cost pure-gate-XOR wires.
   - `bounded_arity_dag_sqrt_log_ratio_lower_bound` & `sharp_omega_n_dag_up_to_sublinear_k`: Smashes
     Module 32's `k ≤ (1/2 - δ) log₂ log n` ceiling all the way to ANY sublinear `k_nl + k_aff = o(n)`
     at `r = O(1)` (matching `Std-FA`'s exact `r_xor = 3`, `k = Θ(n)` phase cliff!), AND simultaneously
     growing `k ≤ n^{1 - ε}` with `2^r ≤ (log n)^{1/2 - δ}`!
   - `unbounded_top_bottleneck_theorem` & `unbounded_top_antichain_sqrt_log`: Arbitrary (unbounded
     complexity!) top function `H : (Fin k → F2) → F2` composed with `k` shared `r`-arity formulas,
     plus `Ω_ε(n · √(log n / log log n))` for `r = 0` antichains up to `k ≤ n^{1 - ε}`.
   - `hybrid_Hlin_Sspec_unification_floor`: Strictly generalizes BOTH Module 32 (`H_lin = ∅`) AND
     Module 33 (`S_spec = ∅`) on arbitrary-depth `AndXorCircuit K s`.

2. **Part 2 — Sharpness Theorems: All-`t` Quadratic-Pair Pfaffian & 5-Line Block-Symplectic Annihilator:**
   - `iterDirDeriv_quadPairElemSymm_eq_pfaffianMod2` & `quadPairElemSymm_affDegCodim_ge`: Exact mod-2
     Pfaffian identity on `e_t(x_0 x_1, ..., x_{2k-2} x_{2k-1})` for EVERY `1 ≤ t ≤ k` (not just
     powers of 2!), proving sharp `affDegCodim (quadPairElemSymm k t) (2 * t) ≥ k - t + 1`.
   - `block_symplectic_annihilator_dim_bound`: Exact 5-line linear-algebraic annihilator bound
     `m * dim(A(W)) ≤ codim(W)` on `k`-block diagonal symplectic spaces `(Fin k → Fin (2 * m) → F2)`.

3. **Part 3 — `MOD_3` 1-AND `𝔽_4^*` Merge, Universal Self-Complementarity Reduction, Exact `L^∧(MOD_3)` for `n = 1..5`, & 6-Line Gowers `U^{d+1}` Subspace Lower Bounds:**
   - `mod3_one_and_f4_merge_formula`, `mod3_self_complementarity_reduction`,
     `mod3_exact_small_n_andSize`, and `mod3_self_complementarity_and_one_and_f4_merge`:
     Constructive 1-AND `𝔽_4^*` merge (`T(2m) = 4 T(m) + 1`), Universal Self-Complementarity
     Reduction `s_{(-n) mod 3}(n) ≤ s_{(-n) mod 3}(n - 1)`, exact `L^∧(mod3Ind n r)` classification
     for ALL `n = 1..5`, explicit `s(6,0) ≤ 5`, `s(8,0) ≤ 11`, and `L^∧(MOD_3) ≤ (11/64) n²`!
   - `mod3_one_bit_gowers_identity`, `mod3_fourier_const_codim_lower_bound`, and
     `mod3_six_line_gowers_subspace_lower_bound`: Exact 1-bit Gowers `U^{d+1}` identity
     `‖ω^x‖_{U^{d+1}}^{2^{d+1}} = 1 - 3 / 2^(d + 2)`, tensor multiplicativity, elementary Gowers
     monotonicity, yielding `affDegCodim (mod3Ind n r) (d + 1) ≥ (n / 2^(d + 1)) * log₂(1 / (1 - 3 / 2^(d + 2))) - 1`
     for all `d ≥ 1` and exact Fourier `affConstCodim (mod3Ind n r) b ≥ (1 - log₂(√3)) * n - 1`
     (`≥ 0.207518 * n - 1`)!
-/

namespace DecoupledIndicatorOmegaNDAG

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre
  SuperThreeHalvesMC CutSinkAndReadOnce SharedFormulaAndTwoCNF
  SuperlinearSharedFormulaOmegaN HeavyLightSqrtLogAndPfaffian
  FrobeniusMultiOutputAndArbDepthAMGM

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ============================================================================
    PART 1: 4-LINE DECOUPLED INDICATOR IDENTITY & SHARP `k = o(n)` / `n^{1-ε}`
            `ω(n)` PHASE TRANSITION FOR ARBITRARY-FAN-OUT DAGs
    ============================================================================ -/

section Part1_DecoupledIndicatorAndPhaseTransition

universe u

section Part1A_DecoupledIndicatorAndArityBounds

variable {U : Type u} [AddCommGroup U] [Module F2 U]

/-- Exact syntactic set of shared-gate reference indices occurring in `F : SharedRefFormula U m`. -/
def refSupport {m : ℕ} : SharedRefFormula U m → Finset (Fin m)
  | .aff _ _ => ∅
  | .ref j => {j}
  | .xor A B => refSupport A ∪ refSupport B
  | .mul A B => refSupport A ∪ refSupport B

/-- Syntactic predicate detecting whether `F : SharedRefFormula U m` contains any nonzero linear
functional on `U` (so pure-gate-XOR wires have `andSize = 0 ∧ ¬ hasXAff`). -/
def hasXAff {m : ℕ} : SharedRefFormula U m → Prop
  | .aff L _ => L ≠ 0
  | .ref _ => False
  | .xor A B => hasXAff A ∨ hasXAff B
  | .mul A B => hasXAff A ∨ hasXAff B

/-- Embed an ordinary `SharedMultFormula U` as a reference-free `SharedRefFormula U m`. -/
def ofSharedMult {m : ℕ} : SharedMultFormula U → SharedRefFormula U m
  | .aff L c => .aff L c
  | .xor A B => .xor (ofSharedMult A) (ofSharedMult B)
  | .mul A B => .mul (ofSharedMult A) (ofSharedMult B)

@[simp] lemma ofSharedMult_andSize {m : ℕ} (F : SharedMultFormula U) :
    (ofSharedMult (m := m) F).andSize = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | xor A B ihA ihB => simp [ofSharedMult, SharedRefFormula.andSize, SharedMultFormula.andSize, ihA, ihB]
  | mul A B ihA ihB => simp [ofSharedMult, SharedRefFormula.andSize, SharedMultFormula.andSize, ihA, ihB]

@[simp] lemma ofSharedMult_refSupport {m : ℕ} (F : SharedMultFormula U) :
    refSupport (ofSharedMult (m := m) F) = ∅ := by
  induction F with
  | aff _ _ => rfl
  | xor A B ihA ihB => simp [ofSharedMult, refSupport, ihA, ihB]
  | mul A B ihA ihB => simp [ofSharedMult, refSupport, ihA, ihB]

@[simp] lemma ofSharedMult_evalRef {m : ℕ} (g : Fin m → U → F2) (F : SharedMultFormula U) (x : U) :
    (ofSharedMult (m := m) F).evalRef g x = F.eval x := by
  induction F with
  | aff _ _ => rfl
  | xor A B ihA ihB => simp [ofSharedMult, SharedRefFormula.evalRef, SharedMultFormula.eval, ihA, ihB]
  | mul A B ihA ihB => simp [ofSharedMult, SharedRefFormula.evalRef, SharedMultFormula.eval, ihA, ihB]

/-- Specialization depends ONLY on the assignment restricted to `refSupport F`. -/
lemma specialize_eq_of_agree_on_refSupport {m : ℕ} (F : SharedRefFormula U m)
    {b₁ b₂ : Fin m → F2} (h : ∀ j ∈ refSupport F, b₁ j = b₂ j) :
    F.specialize b₁ = F.specialize b₂ := by
  induction F with
  | aff _ _ => rfl
  | ref j =>
    simp only [SharedRefFormula.specialize]
    rw [h j (Finset.mem_singleton_self j)]
  | xor A B ihA ihB =>
    simp only [SharedRefFormula.specialize]
    rw [ihA (fun j hj => h j (Finset.mem_union_left _ hj)),
        ihB (fun j hj => h j (Finset.mem_union_right _ hj))]
  | mul A B ihA ihB =>
    simp only [SharedRefFormula.specialize]
    rw [ihA (fun j hj => h j (Finset.mem_union_left _ hj)),
        ihB (fun j hj => h j (Finset.mem_union_right _ hj))]

/-- Zero-extended assignment from a support subset `S : Finset (Fin m)`. -/
def extendSub {m : ℕ} (S : Finset (Fin m)) (c : S → F2) : Fin m → F2 :=
  fun i => if hi : i ∈ S then c ⟨i, hi⟩ else 0

lemma specialize_eq_extendSub {m : ℕ} (F : SharedRefFormula U m) (b : Fin m → F2) :
    F.specialize b = F.specialize (extendSub (refSupport F) (fun i => b i.1)) :=
  specialize_eq_of_agree_on_refSupport F fun j hj => by
    simp only [extendSub, dif_pos hj]

/-- Pure-gate-XOR (`andSize = 0 ∧ ¬ hasXAff`) specializations are exact constants (`deg = 0`)! -/
lemma specialize_pureXor_const {m : ℕ} (F : SharedRefFormula U m) (b : Fin m → F2)
    (hsz : F.andSize = 0) (hnx : ¬ hasXAff F) :
    ∃ c : F2, ∀ x : U, (F.specialize b).eval x = c := by
  induction F with
  | aff L c =>
    have hL : L = 0 := by
      simp only [hasXAff, not_not] at hnx
      exact hnx
    refine ⟨c, fun x => ?_⟩
    simp [SharedRefFormula.specialize, SharedMultFormula.eval, hL]
  | ref j =>
    exact ⟨b j, fun x => by simp [SharedRefFormula.specialize, SharedMultFormula.eval]⟩
  | xor A B ihA ihB =>
    simp only [SharedRefFormula.andSize, Nat.add_eq_zero_iff] at hsz
    simp only [hasXAff, not_or] at hnx
    obtain ⟨cA, hA⟩ := ihA hsz.1 hnx.1
    obtain ⟨cB, hB⟩ := ihB hsz.2 hnx.2
    exact ⟨cA + cB, fun x => by simp [SharedRefFormula.specialize, SharedMultFormula.eval, hA x, hB x]⟩
  | mul _ _ =>
    simp [SharedRefFormula.andSize] at hsz

/-- Every zero-AND (`andSize = 0`) specialization is strictly affine (`deg ≤ 1`)! -/
lemma specialize_zeroAnd_affine {m : ℕ} (F : SharedRefFormula U m) (b : Fin m → F2)
    (hsz : F.andSize = 0) :
    ∃ (L : U →ₗ[F2] F2) (c : F2), ∀ x : U, (F.specialize b).eval x = L x + c := by
  induction F with
  | aff L c => exact ⟨L, c, fun _ => rfl⟩
  | ref j => exact ⟨0, b j, fun x => by simp [SharedRefFormula.specialize, SharedMultFormula.eval]⟩
  | xor A B ihA ihB =>
    simp only [SharedRefFormula.andSize, Nat.add_eq_zero_iff] at hsz
    obtain ⟨LA, cA, hA⟩ := ihA hsz.1
    obtain ⟨LB, cB, hB⟩ := ihB hsz.2
    refine ⟨LA + LB, cA + cB, fun x => ?_⟩
    simp only [SharedRefFormula.specialize, SharedMultFormula.eval, hA x, hB x, LinearMap.add_apply]
    ring
  | mul _ _ =>
    simp [SharedRefFormula.andSize] at hsz

/-- **HEADLINE 4-LINE DECOUPLED INDICATOR IDENTITY (`decoupled_indicator_identity`):**
For ANY `k`-shared-gate arbitrary-fan-out DAG `C : KSharedGateDAG U k`, ANY Boolean assignment
`b : Fin k → F2`, and ANY input `x : U`:
  `∏ j : Fin k, (C.evalGate j x + b j + 1) = ∏ j : Fin k, (((C.shared j).specialize b|_j).eval x + b j + 1)`,
decoupling every shared gate's indicator factor from earlier gate evaluations (and depending ONLY
on `b` restricted to the exact syntactic reference support `refSupport (C.shared j)`!). -/
theorem decoupled_indicator_identity {k : ℕ}
    (C : KSharedGateDAG U k) (b : Fin k → F2) (x : U) :
    (∏ j : Fin k, (C.evalGate j x + b j + 1)) =
      ∏ j : Fin k,
        (((C.shared j).specialize
          (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt j.isLt⟩)).eval x + b j + 1) := by
  classical
  by_cases hall : ∀ j : Fin k, C.evalGate j x = b j
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hspec : ((C.shared j).specialize
        (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt j.isLt⟩)).eval x = C.evalGate j x := by
      have hfun : (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt j.isLt⟩) =
          (fun i : Fin j.val => C.evalGate ⟨i.val, lt_trans i.isLt j.isLt⟩ x) :=
        funext fun i => (hall ⟨i.val, lt_trans i.isLt j.isLt⟩).symm
      rw [hfun, SharedRefFormula.specialize_eval_eq, ← KSharedGateDAG.evalGate_eq C j]
    rw [hspec]
  · push Not at hall
    have hex : ∃ m : ℕ, ∃ hm : m < k, C.evalGate ⟨m, hm⟩ x ≠ b ⟨m, hm⟩ := by
      rcases hall with ⟨j, hj⟩
      exact ⟨j.val, j.isLt, hj⟩
    let m₀ : ℕ := Nat.find hex
    obtain ⟨hm₀, hne₀⟩ := Nat.find_spec hex
    let j₀ : Fin k := ⟨m₀, hm₀⟩
    have hne₀' : C.evalGate j₀ x ≠ b j₀ := hne₀
    have hzero_factor : C.evalGate j₀ x + b j₀ + 1 = 0 := by
      rcases f2_eq_zero_or_one (C.evalGate j₀ x) with hg | hg <;>
      rcases f2_eq_zero_or_one (b j₀) with hb | hb <;>
      simp_all [f2_add_self]
    have hagree_lt : ∀ i : Fin j₀.val,
        C.evalGate ⟨i.val, lt_trans i.isLt j₀.isLt⟩ x = b ⟨i.val, lt_trans i.isLt j₀.isLt⟩ := by
      intro i
      by_contra hne
      exact Nat.find_min hex i.isLt ⟨lt_trans i.isLt j₀.isLt, hne⟩
    have hspec₀ : ((C.shared j₀).specialize
        (fun i : Fin j₀.val => b ⟨i.val, lt_trans i.isLt j₀.isLt⟩)).eval x = C.evalGate j₀ x := by
      have hfun : (fun i : Fin j₀.val => b ⟨i.val, lt_trans i.isLt j₀.isLt⟩) =
          (fun i : Fin j₀.val => C.evalGate ⟨i.val, lt_trans i.isLt j₀.isLt⟩ x) :=
        funext fun i => (hagree_lt i).symm
      rw [hfun, SharedRefFormula.specialize_eval_eq, ← KSharedGateDAG.evalGate_eq C j₀]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero_factor,
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hspec₀]; exact hzero_factor)]

/-- Pointwise decoupled expansion of `C.eval x` over `b : Fin k → F2`. -/
lemma decoupled_eval_expansion {k : ℕ} (C : KSharedGateDAG U k) (x : U) :
    C.eval x =
      ∑ b : Fin k → F2,
        (∏ j : Fin k,
          (((C.shared j).specialize
            (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt j.isLt⟩)).eval x + b j + 1)) *
        (C.out.specialize b).eval x := by
  unfold KSharedGateDAG.eval
  rw [SharedRefFormula.evalRef_eq_indicator_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [decoupled_indicator_identity C b x]

/-- Pointwise decoupled expansion of ANY arbitrary function `H : (Fin k → F2) → F2` applied to the
`k` shared gate outputs `fun j => C.evalGate j x`. -/
lemma decoupled_arbitrary_top_expansion {k : ℕ}
    (C : KSharedGateDAG U k) (H : (Fin k → F2) → F2) (x : U) :
    H (fun j => C.evalGate j x) =
      ∑ b : Fin k → F2,
        H b *
        ∏ j : Fin k,
          (((C.shared j).specialize
            (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt j.isLt⟩)).eval x + b j + 1) := by
  let b₀ : Fin k → F2 := fun j => C.evalGate j x
  have hraw : H (fun j => C.evalGate j x) =
      ∑ b : Fin k → F2, H b * ∏ j : Fin k, (C.evalGate j x + b j + 1) := by
    rw [Finset.sum_eq_single b₀]
    · have hprod1 : (∏ j : Fin k, (C.evalGate j x + b₀ j + 1)) = 1 :=
        Finset.prod_eq_one fun j _ => by dsimp only [b₀]; rw [f2_add_self, zero_add]
      rw [hprod1, mul_one]
    · intro b _ hne
      have hex : ∃ j : Fin k, C.evalGate j x ≠ b j := by
        by_contra hall; push Not at hall
        exact hne (funext fun j => (hall j).symm)
      rcases hex with ⟨j₀, hj₀⟩
      have hzero : C.evalGate j₀ x + b j₀ + 1 = 0 := by
        rcases f2_eq_zero_or_one (C.evalGate j₀ x) with hg | hg <;>
        rcases f2_eq_zero_or_one (b j₀) with hb | hb <;>
        simp_all [f2_add_self]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ b₀) hnot
  rw [hraw]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [decoupled_indicator_identity C b x]

/-! ### Partition of Shared Nodes & Weighted Reference-Arity Size `weightedSpecSize` -/

/-- Set of nonlinear shared gates (`andSize ≥ 1`) in `C : KSharedGateDAG U k`. -/
def nonlinearGates {k : ℕ} (C : KSharedGateDAG U k) : Finset (Fin k) :=
  Finset.univ.filter fun j => 1 ≤ (C.shared j).andSize

open Classical in
/-- Set of affine-with-`x` shared wires (`andSize = 0 ∧ hasXAff`) in `C : KSharedGateDAG U k`. -/
noncomputable def affineXGates {k : ℕ} (C : KSharedGateDAG U k) : Finset (Fin k) :=
  Finset.univ.filter fun j => (C.shared j).andSize = 0 ∧ hasXAff (C.shared j)

open Classical in
/-- Set of pure-gate-XOR shared wires (`andSize = 0 ∧ ¬ hasXAff`, contributing `0` to degree,
`0` to size, and `0` to codimension!) in `C : KSharedGateDAG U k`. -/
noncomputable def pureXorGates {k : ℕ} (C : KSharedGateDAG U k) : Finset (Fin k) :=
  Finset.univ.filter fun j => (C.shared j).andSize = 0 ∧ ¬ hasXAff (C.shared j)

lemma nonlinearGates_add_affineXGates_le {k : ℕ} (C : KSharedGateDAG U k) :
    (nonlinearGates C).card + (affineXGates C).card ≤ k := by
  classical
  have hdisj : Disjoint (nonlinearGates C) (affineXGates C) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 : 1 ≤ (C.shared j).andSize := (Finset.mem_filter.mp hj1).2
    have h2 : (C.shared j).andSize = 0 := (Finset.mem_filter.mp hj2).2.1
    omega
  calc (nonlinearGates C).card + (affineXGates C).card
      = (nonlinearGates C ∪ affineXGates C).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = k := Fintype.card_fin k

/-- Exact weighted specialization AND-gate budget `B_tot(C)`:
`∑_{j < k} 2^{|P_j|} * (C.shared j).andSize + 2^{|P_out|} * C.out.andSize`. -/
def weightedSpecSize {k : ℕ} (C : KSharedGateDAG U k) : ℕ :=
  (∑ j : Fin k, 2 ^ (refSupport (C.shared j)).card * (C.shared j).andSize) +
    2 ^ (refSupport C.out).card * C.out.andSize

/-- Weighted specialization AND-gate budget of the shared components alone (for arbitrary top `H`). -/
def sharedWeightedSpecSize {k : ℕ} (C : KSharedGateDAG U k) : ℕ :=
  ∑ j : Fin k, 2 ^ (refSupport (C.shared j)).card * (C.shared j).andSize

/-- `C` has nonlinear reference arity `≤ r` (note pure-XOR and affine wires may have arbitrary
reference arity since they contribute `0` AND gates!). -/
def IsBoundedArityDAG {k : ℕ} (C : KSharedGateDAG U k) (r : ℕ) : Prop :=
  (∀ j : Fin k, 1 ≤ (C.shared j).andSize → (refSupport (C.shared j)).card ≤ r) ∧
  (1 ≤ C.out.andSize → (refSupport C.out).card ≤ r)

lemma weightedSpecSize_ge_andSize {k : ℕ} (C : KSharedGateDAG U k) :
    C.andSize ≤ weightedSpecSize C := by
  unfold KSharedGateDAG.andSize weightedSpecSize
  refine Nat.add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun j _ => ?_
    have h1 : 1 ≤ 2 ^ (refSupport (C.shared j)).card := Nat.one_le_pow _ 2 (by norm_num)
    calc (C.shared j).andSize = 1 * (C.shared j).andSize := (one_mul _).symm
      _ ≤ 2 ^ (refSupport (C.shared j)).card * (C.shared j).andSize := Nat.mul_le_mul_right _ h1
  · have h1 : 1 ≤ 2 ^ (refSupport C.out).card := Nat.one_le_pow _ 2 (by norm_num)
    calc C.out.andSize = 1 * C.out.andSize := (one_mul _).symm
      _ ≤ 2 ^ (refSupport C.out).card * C.out.andSize := Nat.mul_le_mul_right _ h1

lemma weightedSpecSize_le_two_pow_mul_andSize {k r : ℕ} {C : KSharedGateDAG U k}
    (hr : IsBoundedArityDAG C r) :
    weightedSpecSize C ≤ 2 ^ r * C.andSize := by
  unfold weightedSpecSize KSharedGateDAG.andSize
  rw [mul_add, Finset.mul_sum]
  refine Nat.add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun j _ => ?_
    by_cases hsz : 1 ≤ (C.shared j).andSize
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hr.1 j hsz))
    · have h0 : (C.shared j).andSize = 0 := by omega
      simp [h0]
  · by_cases hsz : 1 ≤ C.out.andSize
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hr.2 hsz))
    · have h0 : C.out.andSize = 0 := by omega
      simp [h0]

lemma sharedWeightedSpecSize_le_two_pow_mul {k r : ℕ} {C : KSharedGateDAG U k}
    (hr : ∀ j : Fin k, 1 ≤ (C.shared j).andSize → (refSupport (C.shared j)).card ≤ r) :
    sharedWeightedSpecSize C ≤ 2 ^ r * (∑ j : Fin k, (C.shared j).andSize) := by
  unfold sharedWeightedSpecSize
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hsz : 1 ≤ (C.shared j).andSize
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hr j hsz))
  · have h0 : (C.shared j).andSize = 0 := by omega
    simp [h0]

/-! ### Local Sequential Restriction & Exact Support-List Helpers -/

private def sharedRestrictAff' (a : U) (W : Submodule F2 U) :
    SharedMultFormula U → SharedMultFormula W
  | .aff L c => .aff (L.comp W.subtype) (L a + c)
  | .xor A B => .xor (sharedRestrictAff' a W A) (sharedRestrictAff' a W B)
  | .mul A B => .mul (sharedRestrictAff' a W A) (sharedRestrictAff' a W B)

private lemma sharedRestrictAff'_andSize (a : U) (W : Submodule F2 U) (F : SharedMultFormula U) :
    (sharedRestrictAff' a W F).andSize = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | xor A B ihA ihB => simp only [sharedRestrictAff', SharedMultFormula.andSize, ihA, ihB]
  | mul A B ihA ihB => simp only [sharedRestrictAff', SharedMultFormula.andSize, ihA, ihB]

private lemma sharedRestrictAff'_eval (a : U) (W : Submodule F2 U) (F : SharedMultFormula U) (w : W) :
    (sharedRestrictAff' a W F).eval w = F.eval (a + w.val) := by
  induction F with
  | aff L c =>
    simp only [sharedRestrictAff', SharedMultFormula.eval, LinearMap.comp_apply,
      Submodule.coe_subtype, map_add]
    ring
  | xor A B ihA ihB => simp only [sharedRestrictAff', SharedMultFormula.eval, ihA, ihB]
  | mul A B ihA ihB => simp only [sharedRestrictAff', SharedMultFormula.eval, ihA, ihB]

private lemma isSumOfAffineProducts_comp_aff' {V₁ V₂ : Type*}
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

private lemma isSumOfAffineProducts_finset_prod' {W ι : Type*}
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

private lemma sequential_hl_degLt_restrict' {α' : ℚ} (hα'_pos : 0 < α')
    [FiniteDimensional F2 U] :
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
    let F₁ : SharedMultFormula W₁ := sharedRestrictAff' a₁ W₁ F
    have hcod₂ := universal_sqrt_log_deg_codim hα'_pos F₁
    have hspec₂ : HasDegLtRestriction F₁.eval (R_hl α') (affDegCodim F₁.eval (R_hl α')) :=
      affDegCodim_spec F₁.eval (R_hl α')
    set c₂ := affDegCodim F₁.eval (R_hl α')
    rcases hspec₂ with ⟨a₂, W₂, hdim₂, hpoly₂⟩
    have hc₂ : (c₂ : ℝ) ≤ (α' : ℝ) * (F.andSize : ℝ) := by
      have hsz : F₁.andSize = F.andSize := sharedRestrictAff'_andSize a₁ W₁ F
      rwa [hsz] at hcod₂
    let φ : W₂ →ₗ[F2] U := W₁.subtype.comp W₂.subtype
    have hinj : Function.Injective φ := (Submodule.injective_subtype W₁).comp (Submodule.injective_subtype W₂)
    let W₃ : Submodule F2 U := LinearMap.range φ
    let e : W₂ ≃ₗ[F2] W₃ := LinearEquiv.ofInjective φ hinj
    have hdim₃ : Module.finrank F2 W₃ = Module.finrank F2 W₂ := e.finrank_eq.symm
    have he_val : ∀ w : W₃, ((e.symm w : W₂) : W₁).val = w.val := fun w =>
      congrArg Subtype.val (e.apply_symm_apply w)
    let a₃ : U := a₁ + a₂.val
    refine ⟨c₁ + c₂, a₃, W₃, by omega, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      nlinarith only [hc₁, hc₂]
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hmem
      · have hcomp := isSumOfAffineProducts_comp_aff' hpoly₂ 0 e.symm.toLinearMap
        have hfun : (fun w : W₃ => G.eval (a₃ + w.val)) =
            (fun w : W₃ => F₁.eval (a₂ + (0 + e.symm.toLinearMap w))) := by
          funext w
          simp only [zero_add, LinearEquiv.coe_toLinearMap, F₁, sharedRestrictAff'_eval,
            Submodule.coe_add, he_val, a₃, add_assoc]
        rwa [hfun]
      · have hG₁ := hpoly₁ G hmem
        have hcomp := isSumOfAffineProducts_comp_aff' hG₁ a₂ (W₂.subtype.comp e.symm.toLinearMap)
        have hfun : (fun w : W₃ => G.eval (a₃ + w.val)) =
            (fun w : W₃ => G.eval (a₁ + (a₂ + (W₂.subtype.comp e.symm.toLinearMap) w).val)) := by
          funext w
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
            Submodule.coe_add, he_val, a₃, add_assoc]
        rwa [hfun]

private noncomputable def supportSpecList {m : ℕ} (F : SharedRefFormula U m) :
    List (SharedMultFormula U) :=
  (Finset.univ : Finset (refSupport F → F2)).toList.map
    (fun c => F.specialize (extendSub (refSupport F) c))

private lemma supportSpecList_mem {m : ℕ} (F : SharedRefFormula U m) (b : Fin m → F2) :
    F.specialize b ∈ supportSpecList F := by
  rw [specialize_eq_extendSub F b]
  exact List.mem_map.mpr ⟨fun i => b i.1, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

private lemma supportSpecList_andSize_sum {m : ℕ} (F : SharedRefFormula U m) :
    ((supportSpecList F).map SharedMultFormula.andSize).sum =
      2 ^ (refSupport F).card * F.andSize := by
  unfold supportSpecList
  rw [List.map_map]
  have hconst : (List.map (SharedMultFormula.andSize ∘ fun c => F.specialize (extendSub (refSupport F) c))
      (Finset.univ : Finset (refSupport F → F2)).toList) =
      List.replicate (Finset.univ : Finset (refSupport F → F2)).toList.length F.andSize := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun y hy => ?_⟩
    rcases List.mem_map.mp hy with ⟨c, _, rfl⟩
    exact SharedRefFormula.specialize_andSize _ F
  rw [hconst, List.sum_replicate, smul_eq_mul, Finset.length_toList, Finset.card_univ,
    Fintype.card_fun, Fintype.card_coe, ZMod.card]

private lemma list_sum_map_flatMap' {α β : Type*} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- Core degree-of-product lemma for the decoupled indicator product `∏_j (F_{j,b|_j}(x) + b_j + 1)`
on an affine subspace `a + W`: pure-XOR gates contribute `0`, affine-with-`x` gates contribute `+1`,
and nonlinear gates contribute `+(R - 1)`! -/
private lemma decoupled_indicator_prod_deg {k R : ℕ} (C : KSharedGateDAG U k)
    (a : U) (W : Submodule F2 U) (b : Fin k → F2)
    (hnl : ∀ j : Fin k, 1 ≤ (C.shared j).andSize →
      IsSumOfAffineProducts (R - 1)
        (fun w : W => ((C.shared j).specialize
          (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt j.isLt⟩)).eval (a + w.val))) :
    IsSumOfAffineProducts ((nonlinearGates C).card * (R - 1) + (affineXGates C).card)
      (fun w : W => ∏ j : Fin k,
        (((C.shared j).specialize
          (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt j.isLt⟩)).eval (a + w.val) + b j + 1)) := by
  classical
  let d : Fin k → ℕ := fun j =>
    if 1 ≤ (C.shared j).andSize then R - 1
    else if hasXAff (C.shared j) then 1
    else 0
  have hsum_d : (∑ j : Fin k, d j) =
      (nonlinearGates C).card * (R - 1) + (affineXGates C).card := by
    have hsplit : ∀ j : Fin k, d j =
        (if j ∈ nonlinearGates C then R - 1 else 0) +
        (if j ∈ affineXGates C then 1 else 0) := by
      intro j
      simp only [d, nonlinearGates, affineXGates, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : 1 ≤ (C.shared j).andSize
      · have h0 : (C.shared j).andSize ≠ 0 := by omega
        simp [h1, h0]
      · have h0 : (C.shared j).andSize = 0 := by omega
        by_cases hx : hasXAff (C.shared j)
        · simp [h0, hx]
        · simp [h0, hx]
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib,
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1 <;> simp
  rw [← hsum_d]
  refine isSumOfAffineProducts_finset_prod' Finset.univ d _ fun j _ => ?_
  let b_j : Fin j.val → F2 := fun i => b ⟨i.val, lt_trans i.isLt j.isLt⟩
  by_cases h1 : 1 ≤ (C.shared j).andSize
  · have hd : d j = R - 1 := if_pos h1
    rw [hd]
    have hF := hnl j h1
    have hc := IsSumOfAffineProducts.of_const (W := W) (R - 1) (b j + 1)
    simpa [add_assoc] using hF.add hc
  · have h0 : (C.shared j).andSize = 0 := by omega
    by_cases hx : hasXAff (C.shared j)
    · have hd : d j = 1 := by simp [d, h1, hx]
      rw [hd]
      obtain ⟨L, c, hL⟩ := specialize_zeroAnd_affine (C.shared j) b_j h0
      have hfn : (fun w : W => ((C.shared j).specialize b_j).eval (a + w.val) + b j + 1) =
          fun w : W => (L.comp W.subtype) w + (L a + c + b j + 1) := by
        funext w
        simp only [hL (a + w.val), LinearMap.comp_apply, Submodule.coe_subtype, map_add]
        ring
      rw [hfn]
      exact IsSumOfAffineProducts.of_affine le_rfl _ _
    · have hd : d j = 0 := by simp [d, h1, hx]
      rw [hd]
      obtain ⟨c, hc⟩ := specialize_pureXor_const (C.shared j) b_j h0 hx
      have hfn : (fun w : W => ((C.shared j).specialize b_j).eval (a + w.val) + b j + 1) =
          fun _ : W => c + b j + 1 := by
        funext w; rw [hc (a + w.val)]
      rw [hfn]
      exact IsSumOfAffineProducts.of_const 0 _

/-- Core master bound at ANY rate `α' > 0` for `KSharedGateDAG U k`:
`(affDegCodim C.eval ((k_nl + 1) * (R_hl α' - 1) + k_aff + 1) : ℝ) ≤ α' * weightedSpecSize C`! -/
theorem k_shared_dag_degCodim_at_rate [FiniteDimensional F2 U] {k : ℕ}
    {α' : ℚ} (hα'_pos : 0 < α') (C : KSharedGateDAG U k) :
    (affDegCodim C.eval
      (((nonlinearGates C).card + 1) * (R_hl α' - 1) + (affineXGates C).card + 1) : ℝ) ≤
      (α' : ℝ) * (weightedSpecSize C : ℝ) := by
  classical
  let R : ℕ := R_hl α'
  let allSpecs : List (SharedMultFormula U) :=
    ((List.finRange k).flatMap fun j => supportSpecList (C.shared j)) ++ supportSpecList C.out
  have hall_sum : (allSpecs.map SharedMultFormula.andSize).sum = weightedSpecSize C := by
    dsimp only [allSpecs]
    rw [List.map_append, List.sum_append, supportSpecList_andSize_sum C.out, list_sum_map_flatMap']
    have hmap : ((List.finRange k).map fun j => ((supportSpecList (C.shared j)).map
        SharedMultFormula.andSize).sum) =
        (List.finRange k).map fun j => 2 ^ (refSupport (C.shared j)).card * (C.shared j).andSize :=
      List.map_congr_left fun j _ => supportSpecList_andSize_sum (C.shared j)
    rw [hmap, ← Fin.sum_univ_def]
    rfl
  obtain ⟨c, a, W, hdim, hc_le, hpoly_all⟩ := sequential_hl_degLt_restrict' hα'_pos allSpecs
  have hout_deg : IsSumOfAffineProducts
      (((nonlinearGates C).card + 1) * (R - 1) + (affineXGates C).card)
      (fun w : W => C.eval (a + w.val)) := by
    have heq : (fun w : W => C.eval (a + w.val)) =
        fun w : W => ∑ b : Fin k → F2,
          (∏ j : Fin k,
            (((C.shared j).specialize
              (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt j.isLt⟩)).eval (a + w.val) + b j + 1)) *
          (C.out.specialize b).eval (a + w.val) :=
      funext fun w => decoupled_eval_expansion C (a + w.val)
    rw [heq]
    refine IsSumOfAffineProducts.finset_sum Finset.univ _ fun b _ => ?_
    have hprod := decoupled_indicator_prod_deg (R := R) C a W b fun j _ =>
      hpoly_all _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, supportSpecList_mem (C.shared j) _⟩))
    have hout : IsSumOfAffineProducts (R - 1) (fun w : W => (C.out.specialize b).eval (a + w.val)) :=
      hpoly_all _ (List.mem_append_right _ (supportSpecList_mem C.out b))
    have hmul := hprod.mul hout
    have hdeg_eq : (nonlinearGates C).card * (R - 1) + (affineXGates C).card + (R - 1) =
        ((nonlinearGates C).card + 1) * (R - 1) + (affineXGates C).card := by ring
    exact hmul.mono (le_of_eq hdeg_eq)
  have hcod_le : affDegCodim C.eval
      (((nonlinearGates C).card + 1) * (R - 1) + (affineXGates C).card + 1) ≤ c := by
    refine affDegCodim_le_of_has ⟨a, W, hdim, ?_⟩
    simpa [Nat.add_sub_cancel] using hout_deg
  have hcodR : (affDegCodim C.eval
      (((nonlinearGates C).card + 1) * (R - 1) + (affineXGates C).card + 1) : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast hcod_le
  rw [hall_sum] at hc_le
  exact le_trans hcodR hc_le

/-- **HEADLINE WEIGHTED-ARITY DAG THEOREM (`weighted_arity_k_shared_dag_degCodim_bound`):**
For EVERY `C : KSharedGateDAG U k` with `1 ≤ C.andSize` and EVERY rational `α > 0`, letting
`B_tot := weightedSpecSize C`:
  `(affDegCodim C.eval ((k_nl + 1) * (R_hl (α * C.andSize / B_tot) - 1) + k_aff + 1) : ℝ) ≤ α * C.andSize`! -/
theorem weighted_arity_k_shared_dag_degCodim_bound [FiniteDimensional F2 U] {k : ℕ}
    {α : ℚ} (hα_pos : 0 < α) (C : KSharedGateDAG U k) (hsz : 1 ≤ C.andSize) :
    (affDegCodim C.eval
      (((nonlinearGates C).card + 1) *
        (R_hl (α * (C.andSize : ℚ) / (weightedSpecSize C : ℚ)) - 1) +
        (affineXGates C).card + 1) : ℝ) ≤
      (α : ℝ) * (C.andSize : ℝ) := by
  have hW_pos : 1 ≤ weightedSpecSize C := le_trans hsz (weightedSpecSize_ge_andSize C)
  have hszQ : (0 : ℚ) < (C.andSize : ℚ) := by exact_mod_cast (show 0 < C.andSize by omega)
  have hWQ : (0 : ℚ) < (weightedSpecSize C : ℚ) := by exact_mod_cast (show 0 < weightedSpecSize C by omega)
  have hα'_pos : 0 < α * (C.andSize : ℚ) / (weightedSpecSize C : ℚ) :=
    div_pos (mul_pos hα_pos hszQ) hWQ
  have hmain := k_shared_dag_degCodim_at_rate hα'_pos C
  have hWR : (0 : ℝ) < (weightedSpecSize C : ℝ) := by exact_mod_cast (show 0 < weightedSpecSize C by omega)
  have hcancel : (((α * (C.andSize : ℚ) / (weightedSpecSize C : ℚ)) : ℚ) : ℝ) *
      (weightedSpecSize C : ℝ) = (α : ℝ) * (C.andSize : ℝ) := by
    push_cast
    field_simp [ne_of_gt hWR]
  rwa [hcancel] at hmain

/-- **HEADLINE BOUNDED-ARITY DAG THEOREM (`bounded_arity_k_shared_dag_degCodim_bound`):**
For EVERY `r`-bounded-arity `C : KSharedGateDAG U k` (`IsBoundedArityDAG C r`, allowing unbounded
fan-out `B = ∞`, unbounded depth `D = ∞`, and arbitrarily many 0-cost pure-XOR wires!) and EVERY
rational `α > 0`:
  `(affDegCodim C.eval ((k_nl + 1) * (R_hl (α / 2 ^ r) - 1) + k_aff + 1) : ℝ) ≤ α * C.andSize`! -/
theorem bounded_arity_k_shared_dag_degCodim_bound [FiniteDimensional F2 U] {k r : ℕ}
    {α : ℚ} (hα_pos : 0 < α) (C : KSharedGateDAG U k) (hr : IsBoundedArityDAG C r) :
    (affDegCodim C.eval
      (((nonlinearGates C).card + 1) * (R_hl (α / (2 : ℚ) ^ r) - 1) +
        (affineXGates C).card + 1) : ℝ) ≤
      (α : ℝ) * (C.andSize : ℝ) := by
  have hα'_pos : 0 < α / (2 : ℚ) ^ r := div_pos hα_pos (by positivity)
  have hmain := k_shared_dag_degCodim_at_rate hα'_pos C
  have hW_le : (weightedSpecSize C : ℝ) ≤ (2 : ℝ) ^ r * (C.andSize : ℝ) := by
    exact_mod_cast weightedSpecSize_le_two_pow_mul_andSize hr
  have hα'R_nn : (0 : ℝ) ≤ ((α / (2 : ℚ) ^ r : ℚ) : ℝ) := by exact_mod_cast le_of_lt hα'_pos
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hcancel : ((α / (2 : ℚ) ^ r : ℚ) : ℝ) * ((2 : ℝ) ^ r * (C.andSize : ℝ)) =
      (α : ℝ) * (C.andSize : ℝ) := by
    push_cast
    field_simp [ne_of_gt h2r_pos]
  exact le_trans hmain (by rw [← hcancel]; exact mul_le_mul_of_nonneg_left hW_le hα'R_nn)

/-- **HEADLINE UNRESTRICTED SHARPENING (`unrestricted_k_shared_dag_degCodim_sharpening`):**
Strictly sharpens Module 32's `2 ^ k * R_hl (α / 2 ^ (k + 1))` down to **`(k + 1) * R_hl (α / 2 ^ k)`**
(exponentially smaller degree AND `2×` tighter rate!) for EVERY `C : KSharedGateDAG U k`! -/
theorem unrestricted_k_shared_dag_degCodim_sharpening [FiniteDimensional F2 U] {k : ℕ}
    {α : ℚ} (hα_pos : 0 < α) (C : KSharedGateDAG U k) :
    (affDegCodim C.eval ((k + 1) * R_hl (α / (2 : ℚ) ^ k)) : ℝ) ≤
      (α : ℝ) * (C.andSize : ℝ) := by
  have hr : IsBoundedArityDAG C k := by
    refine ⟨fun j _ => ?_, fun _ => ?_⟩
    · calc (refSupport (C.shared j)).card ≤ (Finset.univ : Finset (Fin j.val)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = j.val := Fintype.card_fin j.val
        _ ≤ k := le_of_lt j.isLt
    · calc (refSupport C.out).card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = k := Fintype.card_fin k
  have hmain := bounded_arity_k_shared_dag_degCodim_bound hα_pos C hr
  set R := R_hl (α / (2 : ℚ) ^ k)
  have hR_ge1 : 1 ≤ R := le_trans (by norm_num) (R_hl_ge_three _)
  have hsum_le : (nonlinearGates C).card + (affineXGates C).card ≤ k :=
    nonlinearGates_add_affineXGates_le C
  have hdeg_le : ((nonlinearGates C).card + 1) * (R - 1) + (affineXGates C).card + 1 ≤
      (k + 1) * R := by
    have haff_le : (affineXGates C).card ≤ (affineXGates C).card * R :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hnl_le : ((nonlinearGates C).card + 1) * (R - 1) + 1 ≤
        ((nonlinearGates C).card + 1) * R := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : (nonlinearGates C).card + 1 ≤ ((nonlinearGates C).card + 1) * R :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    calc ((nonlinearGates C).card + 1) * (R - 1) + (affineXGates C).card + 1
        = (((nonlinearGates C).card + 1) * (R - 1) + 1) + (affineXGates C).card := by ring
      _ ≤ ((nonlinearGates C).card + 1) * R + (affineXGates C).card * R := Nat.add_le_add hnl_le haff_le
      _ = ((nonlinearGates C).card + (affineXGates C).card + 1) * R := by ring
      _ ≤ (k + 1) * R := Nat.mul_le_mul_right R (by omega)
  have hanti : (affDegCodim C.eval ((k + 1) * R) : ℝ) ≤
      (affDegCodim C.eval (((nonlinearGates C).card + 1) * (R - 1) + (affineXGates C).card + 1) : ℝ) := by
    exact_mod_cast affDegCodim_anti C.eval hdeg_le
  exact le_trans hanti hmain

/-- **HEADLINE UNBOUNDED-TOP BOTTLENECK THEOREM (`unbounded_top_bottleneck_theorem`):**
For ANY arbitrary Boolean function `H : (Fin k → F2) → F2` (arbitrary / infinite circuit complexity!)
composed with `k` shared `r`-arity formulas `g_0, ..., g_{k-1}` (with `C := ⟨g, .aff 0 0⟩`),
letting `k_nl := (nonlinearGates C).card` and `k_aff := (affineXGates C).card`:
  `(affDegCodim (fun x => H (fun j => C.evalGate j x)) (k_nl * (R_hl (α / 2 ^ r) - 1) + k_aff + 1) : ℝ) ≤ α * ∑ j, (g j).andSize`! -/
theorem unbounded_top_bottleneck_theorem [FiniteDimensional F2 U] {k r : ℕ}
    {α : ℚ} (hα_pos : 0 < α)
    (g : ∀ j : Fin k, SharedRefFormula U j.val)
    (hr : ∀ j : Fin k, 1 ≤ (g j).andSize → (refSupport (g j)).card ≤ r)
    (H : (Fin k → F2) → F2) :
    let C : KSharedGateDAG U k := ⟨g, .aff 0 0⟩
    (affDegCodim (fun x => H (fun j => C.evalGate j x))
      ((nonlinearGates C).card * (R_hl (α / (2 : ℚ) ^ r) - 1) +
        (affineXGates C).card + 1) : ℝ) ≤
      (α : ℝ) * ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ) := by
  classical
  intro C
  let α' : ℚ := α / (2 : ℚ) ^ r
  have hα'_pos : 0 < α' := div_pos hα_pos (by positivity)
  let R : ℕ := R_hl α'
  let allSpecs : List (SharedMultFormula U) :=
    (List.finRange k).flatMap fun j => supportSpecList (g j)
  have hall_sum : (allSpecs.map SharedMultFormula.andSize).sum = sharedWeightedSpecSize C := by
    dsimp only [allSpecs]
    rw [list_sum_map_flatMap']
    have hmap : ((List.finRange k).map fun j => ((supportSpecList (g j)).map
        SharedMultFormula.andSize).sum) =
        (List.finRange k).map fun j => 2 ^ (refSupport (g j)).card * (g j).andSize :=
      List.map_congr_left fun j _ => supportSpecList_andSize_sum (g j)
    rw [hmap, ← Fin.sum_univ_def]
    rfl
  obtain ⟨c, a, W, hdim, hc_le, hpoly_all⟩ := sequential_hl_degLt_restrict' hα'_pos allSpecs
  have hH_deg : IsSumOfAffineProducts
      ((nonlinearGates C).card * (R - 1) + (affineXGates C).card)
      (fun w : W => H (fun j => C.evalGate j (a + w.val))) := by
    have heq : (fun w : W => H (fun j => C.evalGate j (a + w.val))) =
        fun w : W => ∑ b : Fin k → F2,
          H b * ∏ j : Fin k,
            (((C.shared j).specialize
              (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt j.isLt⟩)).eval (a + w.val) + b j + 1) :=
      funext fun w => decoupled_arbitrary_top_expansion C H (a + w.val)
    rw [heq]
    refine IsSumOfAffineProducts.finset_sum Finset.univ _ fun b _ => ?_
    have hprod := decoupled_indicator_prod_deg (R := R) C a W b fun j _ =>
      hpoly_all _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, supportSpecList_mem (g j) _⟩)
    exact hprod.smul_const (H b)
  have hcod_le : affDegCodim (fun x => H (fun j => C.evalGate j x))
      ((nonlinearGates C).card * (R - 1) + (affineXGates C).card + 1) ≤ c := by
    refine affDegCodim_le_of_has ⟨a, W, hdim, ?_⟩
    simpa [Nat.add_sub_cancel] using hH_deg
  have hcodR : (affDegCodim (fun x => H (fun j => C.evalGate j x))
      ((nonlinearGates C).card * (R - 1) + (affineXGates C).card + 1) : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast hcod_le
  rw [hall_sum] at hc_le
  have hW_le : (sharedWeightedSpecSize C : ℝ) ≤
      (2 : ℝ) ^ r * ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ) := by
    exact_mod_cast sharedWeightedSpecSize_le_two_pow_mul (C := C) hr
  have hα'R_nn : (0 : ℝ) ≤ (α' : ℝ) := by exact_mod_cast le_of_lt hα'_pos
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hcancel : (α' : ℝ) * ((2 : ℝ) ^ r * ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ)) =
      (α : ℝ) * ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ) := by
    dsimp only [α']; push_cast; field_simp [ne_of_gt h2r_pos]
  exact le_trans hcodR (le_trans hc_le (by rw [← hcancel]; exact mul_le_mul_of_nonneg_left hW_le hα'R_nn))

end Part1A_DecoupledIndicatorAndArityBounds

/-! ### Part 1B: Parameter Picking & Sharp `k = o(n)` / `n^{1-ε}` `ω(n)` DAG Phase Transition -/

section Part1B_SharpPhaseTransition

private lemma half_le_log_two' : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h; linarith

private lemma log_two_le_one' : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith

private lemma log_le_two_sqrt' {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log (Real.sqrt t) = Real.log t / 2 := by rw [Real.log_sqrt (le_of_lt ht)]
  linarith

private lemma le_N₀_65536' : 65536 ≤ N₀_hl := by
  have h1 : ((65536 : ℕ) : ℝ) ≤ (3 * 10 ^ 19 : ℝ) + 1 := by norm_num
  have h2 := Real.add_one_le_exp (3 * 10 ^ 19 : ℝ)
  have h3 : ((65536 : ℕ) : ℝ) ≤ (N₀_hl : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
  exact_mod_cast h3

/-- Parameter-picking lemma for ANY integer `T ≥ N₀_hl`: picks `M ≥ 10` with
`R_hl (1 / M) ≤ T / 8` and `(1 / 6000) * √(log T / log log T) ≤ M`. -/
private lemma choose_M_for_ratio {T : ℕ} (hT : N₀_hl ≤ T) :
    ∃ M : ℕ, 10 ≤ M ∧ R_hl (1 / (M : ℚ)) ≤ T / 8 ∧
      (1 / 6000 : ℝ) * Real.sqrt (Real.log (T : ℝ) / Real.log (Real.log (T : ℝ))) ≤ (M : ℝ) := by
  set x : ℝ := (T : ℝ)
  set y : ℝ := Real.log x
  set z : ℝ := Real.log y
  have hx_ge_exp : Real.exp (3 * 10 ^ 19 : ℝ) ≤ x :=
    le_trans (Nat.le_ceil _) ((Nat.cast_le (α := ℝ)).mpr hT)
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
    have := half_le_log_two'; norm_num at h1; linarith
  have hz_pos : 0 < z := by linarith
  have hz_le : z ≤ 2 * Real.sqrt y := log_le_two_sqrt' hy_pos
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
    simpa only [hq_eq] using R_hl_upper_bound hα_pos hα_le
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
    have h2L : ((2 : ℝ) ^ L) ≤ (4 * M : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 4 * M ≠ 0)
    have hlog := Real.log_le_log (by positivity) (le_trans h2L h4M_le_y)
    rw [Real.log_pow] at hlog
    have := half_le_log_two'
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
    have h1 := log_two_le_one'
    have hnn : (0 : ℝ) ≤ ((2 * E : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h2E_le_y, h1, hnn]
  have h2pow_le_T : (2 : ℕ) ^ (2 * E) ≤ T := by
    have hlog_le : Real.log ((2 : ℝ) ^ (2 * E)) ≤ Real.log x := by rw [Real.log_pow]; exact h2E_log2_le
    have hR : ((2 : ℝ) ^ (2 * E)) ≤ (T : ℝ) := (Real.log_le_log_iff (by positivity) hx_pos).mp hlog_le
    exact_mod_cast hR
  have hR_sqrt : R_hl α ≤ Nat.sqrt T := by
    have hsq : (2 ^ E) * (2 ^ E) ≤ T := by
      have : (2 ^ E) * (2 ^ E) = 2 ^ (2 * E) := by rw [← pow_add]; congr 1; omega
      rw [this]; exact h2pow_le_T
    exact le_trans hR_le_pow (Nat.le_sqrt.mpr hsq)
  have hR_div8 : R_hl α ≤ T / 8 := by
    have hT65 : 65536 ≤ T := le_trans le_N₀_65536' hT
    have hsq_le : Nat.sqrt T ≤ T / 8 := by
      by_contra hgt
      have hge : T / 8 + 1 ≤ Nat.sqrt T := by omega
      have h1 : (T / 8 + 1) * (T / 8 + 1) ≤ T := le_trans (Nat.mul_le_mul hge hge) (Nat.sqrt_le T)
      have h8 : T < 8 * (T / 8 + 1) := by omega
      have hbig : 8 ≤ T / 8 := by omega
      nlinarith
    exact le_trans hR_sqrt hsq_le
  exact ⟨M, hM_ge10, hR_div8, hM_ge_ratio⟩

/-- Helper: `elemSymm n (2 ^ (Nat.log 2 (n / 4)))` has `3 * n ≤ 8 * affDegCodim _ R` whenever
`R ≤ n / 8` and `16 ≤ n`. -/
private lemma elemSymm_quarter_affDegCodim_ge {n R : ℕ} (hn : 16 ≤ n) (hR : R ≤ n / 8) :
    3 * n ≤ 8 * affDegCodim (elemSymm n (2 ^ (Nat.log 2 (n / 4)))) R := by
  set d := Nat.log 2 (n / 4)
  have h2d_le : 2 ^ d ≤ n / 4 := Nat.pow_log_le_self 2 (by omega)
  have h2d_gt : n / 8 < 2 ^ d := by
    have hlt : n / 4 < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / 4)
    rw [pow_succ] at hlt; omega
  have hd_ge1 : 1 ≤ d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    rw [hd0', pow_zero] at h2d_gt; omega
  have h2d_even : 2 ^ d = 2 * (2 ^ (d - 1)) := by
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [hd', Nat.succ_sub_one, pow_succ, mul_comm]
  have hm_pos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpf : n - 2 ^ d ≤ 2 * affDegCodim (elemSymm n (2 ^ d)) (2 ^ d) := by
    rw [h2d_even]
    exact elemSymm_even_affDegCodim_ge_half_sub hm_pos (by omega)
  have hanti : affDegCodim (elemSymm n (2 ^ d)) (2 ^ d) ≤ affDegCodim (elemSymm n (2 ^ d)) R :=
    affDegCodim_anti (elemSymm n (2 ^ d)) (le_trans hR (le_of_lt h2d_gt))
  have h1 : n - 2 ^ d ≤ 2 * affDegCodim (elemSymm n (2 ^ d)) R :=
    le_trans hpf (Nat.mul_le_mul_left 2 hanti)
  omega

/-- **QUANTITATIVE `Ω((n / 2^r) · √(log(n / (k_eff + 1)) / log log(n / (k_eff + 1))))` BOUND:**
For EVERY `n, k, r : ℕ` and EVERY `r`-bounded-arity `C : KSharedGateDAG (Fin n → F2) k` computing
`elemSymm n (2 ^ (Nat.log 2 (n / 4)))`, letting `k_eff := k_nl + k_aff` and `T := n / (k_eff + 1)`:
whenever `N₀_hl ≤ T`,
  **`(C.andSize : ℝ) ≥ (1 / 16000) * ((n : ℝ) / 2 ^ r) * √(log T / log log T)`**! -/
theorem bounded_arity_dag_sqrt_log_ratio_lower_bound
    (n k r : ℕ) (C : KSharedGateDAG (Fin n → F2) k) (hr : IsBoundedArityDAG C r)
    (hC : ∀ x, C.eval x = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x)
    (hT : N₀_hl ≤ n / ((nonlinearGates C).card + (affineXGates C).card + 1)) :
    let T := n / ((nonlinearGates C).card + (affineXGates C).card + 1)
    (C.andSize : ℝ) ≥
      (1 / 16000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ r) *
        Real.sqrt (Real.log (T : ℝ) / Real.log (Real.log (T : ℝ))) := by
  intro T
  set K := (nonlinearGates C).card + (affineXGates C).card + 1
  have hT_ge65 : 65536 ≤ T := le_trans le_N₀_65536' hT
  have hn_ge16 : 16 ≤ n := by
    have : T ≤ n := Nat.div_le_self n K
    omega
  obtain ⟨M, hM_ge10, hR_le, hM_lb⟩ := choose_M_for_ratio hT
  have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  let α : ℚ := (2 : ℚ) ^ r / (M : ℚ)
  have hα_pos : 0 < α := div_pos (by positivity) hM_posQ
  have hα_div : α / (2 : ℚ) ^ r = 1 / (M : ℚ) := by
    dsimp only [α]
    have h2r : ((2 : ℚ) ^ r) ≠ 0 := by positivity
    field_simp [h2r, ne_of_gt hM_posQ]
  set R := R_hl (α / (2 : ℚ) ^ r)
  have hR_le_T8 : R ≤ T / 8 := by dsimp only [R]; rw [hα_div]; exact hR_le
  have hR_ge1 : 1 ≤ R := le_trans (by norm_num) (R_hl_ge_three _)
  have hdeg_le_KR : ((nonlinearGates C).card + 1) * (R - 1) + (affineXGates C).card + 1 ≤ K * R := by
    have haff_le : (affineXGates C).card ≤ (affineXGates C).card * R :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hnl_le : ((nonlinearGates C).card + 1) * (R - 1) + 1 ≤
        ((nonlinearGates C).card + 1) * R := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : (nonlinearGates C).card + 1 ≤ ((nonlinearGates C).card + 1) * R :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    calc ((nonlinearGates C).card + 1) * (R - 1) + (affineXGates C).card + 1
        = (((nonlinearGates C).card + 1) * (R - 1) + 1) + (affineXGates C).card := by ring
      _ ≤ ((nonlinearGates C).card + 1) * R + (affineXGates C).card * R := Nat.add_le_add hnl_le haff_le
      _ = K * R := by dsimp only [K]; ring
  have hKR_le_n8 : K * R ≤ n / 8 := by
    have h1 : 8 * (K * R) ≤ 8 * (K * (T / 8)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left K hR_le_T8)
    have h2 : 8 * (T / 8) ≤ T := Nat.mul_div_le T 8
    have h3 : K * T ≤ n := Nat.mul_div_le n K
    have h4 : 8 * (K * (T / 8)) = K * (8 * (T / 8)) := by ring
    have h5 : 8 * (K * R) ≤ n := by
      calc 8 * (K * R) ≤ K * (8 * (T / 8)) := by linarith
        _ ≤ K * T := Nat.mul_le_mul_left K h2
        _ ≤ n := h3
    omega
  have hpf := elemSymm_quarter_affDegCodim_ge hn_ge16 (le_trans hdeg_le_KR hKR_le_n8)
  have hB := bounded_arity_k_shared_dag_degCodim_bound hα_pos C hr
  have hfeq : C.eval = elemSymm n (2 ^ (Nat.log 2 (n / 4))) := funext hC
  rw [hfeq] at hB
  have h3n8_r : (3 : ℝ) * (n : ℝ) ≤
      (8 : ℝ) * (affDegCodim (elemSymm n (2 ^ (Nat.log 2 (n / 4))))
        (((nonlinearGates C).card + 1) * (R - 1) + (affineXGates C).card + 1) : ℝ) := by
    exact_mod_cast hpf
  have hαR : (α : ℝ) = (2 : ℝ) ^ r / (M : ℝ) := by dsimp only [α]; push_cast; rfl
  rw [hαR] at hB
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h2r_posR : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hchain : (3 : ℝ) * (M : ℝ) * (n : ℝ) ≤ 8 * (2 : ℝ) ^ r * (C.andSize : ℝ) := by
    have h1 : (3 : ℝ) * (n : ℝ) ≤ 8 * ((2 : ℝ) ^ r / (M : ℝ) * (C.andSize : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hM_posR)
    have h3 : (M : ℝ) * (8 * ((2 : ℝ) ^ r / (M : ℝ) * (C.andSize : ℝ))) =
        8 * (2 : ℝ) ^ r * (C.andSize : ℝ) := by
      field_simp [ne_of_gt hM_posR]
    linarith
  have hdiv : (3 : ℝ) * (M : ℝ) * ((n : ℝ) / (2 : ℝ) ^ r) ≤ 8 * (C.andSize : ℝ) := by
    rw [show (3 : ℝ) * (M : ℝ) * ((n : ℝ) / (2 : ℝ) ^ r) =
        ((3 : ℝ) * (M : ℝ) * (n : ℝ)) / (2 : ℝ) ^ r by ring, div_le_iff₀ h2r_posR]
    linarith
  have hfrac_nn : (0 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ r := by positivity
  -- `(3 / 8) * (1 / 6000) = 1 / 16000`!
  nlinarith

/-- **HEADLINE SHARP `k = o(n)` / `n^{1-ε}` `ω(n)` DAG PHASE TRANSITION (`sharp_omega_n_dag_up_to_sublinear_k`):**
Smashes Module 32's `k ≤ (1/2 - δ) log₂ log n` ceiling all the way to the exact `Std-FA` cliff:
1. **ANY Sublinear `k_nl + k_aff = o(n)` at Fixed `r`:** For EVERY fixed `r : ℕ` and EVERY linear
   factor `A : ℝ`, there exists `C₀ : ℕ` such that EVERY `r`-bounded-arity `KSharedGateDAG`
   computing `elemSymm n (2 ^ (Nat.log 2 (n / 4)))` with `C₀ * (k_nl + k_aff + 1) ≤ n` satisfies
   `A * n ≤ C.andSize`!
2. **Simultaneously Growing `k ≤ n^{1 - ε}` AND `2^r ≤ (log n)^{1/2 - δ}`:** For EVERY `ε > 0`,
   `δ > 0`, and `A : ℝ`, there exists `N : ℕ` such that for EVERY `n ≥ N`, EVERY `k, r : ℕ` with
   `k ≤ n ^ (1 - ε)` and `2 ^ r ≤ (log n) ^ (1 / 2 - δ)`, EVERY `r`-bounded-arity
   `KSharedGateDAG (Fin n → F2) k` computing `elemSymm n (2 ^ (Nat.log 2 (n / 4)))` satisfies
   `A * n ≤ C.andSize`! -/
theorem sharp_omega_n_dag_up_to_sublinear_k :
    (∀ (r : ℕ) (A : ℝ), ∃ C₀ : ℕ, ∀ (n k : ℕ) (C : KSharedGateDAG (Fin n → F2) k),
      IsBoundedArityDAG C r →
      (∀ x, C.eval x = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x) →
      C₀ * ((nonlinearGates C).card + (affineXGates C).card + 1) ≤ n →
      A * (n : ℝ) ≤ (C.andSize : ℝ)) ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ∀ (A : ℝ), ∃ N : ℕ, ∀ (n k r : ℕ), N ≤ n →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      (2 : ℝ) ^ r ≤ (Real.log (n : ℝ)) ^ (1 / 2 - δ) →
      ∀ (C : KSharedGateDAG (Fin n → F2) k), IsBoundedArityDAG C r →
      (∀ x, C.eval x = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x) →
      A * (n : ℝ) ≤ (C.andSize : ℝ)) := by
  constructor
  · -- Part 1: Fixed `r`, ANY `k_nl + k_aff = o(n)`!
    intro r A
    let B : ℝ := max 1 A
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 A)
    have hA_le_B : A ≤ B := le_max_right 1 A
    let L₀ : ℝ := max 100 ((32000 * (2 : ℝ) ^ r * B) ^ 4)
    let C₀ : ℕ := max N₀_hl (Nat.ceil (Real.exp L₀))
    refine ⟨C₀, fun n k C hr hC hdiv => ?_⟩
    set K := (nonlinearGates C).card + (affineXGates C).card + 1
    set T := n / K
    have hC₀_le_T : C₀ ≤ T := by
      have hK_pos : 0 < K := by dsimp only [K]; omega
      exact (Nat.le_div_iff_mul_le hK_pos).mpr hdiv
    have hT_hl : N₀_hl ≤ T := le_trans (le_max_left _ _) hC₀_le_T
    have hT_exp : Real.exp L₀ ≤ (T : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hC₀_le_T)
    have hL_ge : L₀ ≤ Real.log (T : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos L₀) hT_exp
      rwa [Real.log_exp] at h
    set y : ℝ := Real.log (T : ℝ)
    have hy_ge100 : (100 : ℝ) ≤ y := le_trans (le_max_left _ _) hL_ge
    have hy_pos : 0 < y := by linarith
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hlogy_le : Real.log y ≤ 2 * Real.sqrt y := log_le_two_sqrt' hy_pos
    have hratio_lb : Real.sqrt y / 2 ≤ y / Real.log y := by
      rw [div_le_div_iff₀ (by norm_num) hlogy_pos]
      have h1 := mul_le_mul_of_nonneg_left hlogy_le (Real.sqrt_nonneg y)
      rw [show Real.sqrt y * (2 * Real.sqrt y) = 2 * (Real.sqrt y * Real.sqrt y) by ring,
          Real.mul_self_sqrt (le_of_lt hy_pos)] at h1
      linarith
    have hmain := bounded_arity_dag_sqrt_log_ratio_lower_bound n k r C hr hC hT_hl
    dsimp only at hmain
    have hB_le_sqrt : 16000 * (2 : ℝ) ^ r * B ≤ Real.sqrt (y / Real.log y) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hpow4 : (32000 * (2 : ℝ) ^ r * B) ^ 4 ≤ y := le_trans (le_max_right _ _) hL_ge
      have hsq_y : (32000 * (2 : ℝ) ^ r * B) ^ 2 ≤ Real.sqrt y := by
        rw [Real.le_sqrt (by positivity) (le_of_lt hy_pos)]
        have : ((32000 * (2 : ℝ) ^ r * B) ^ 2) ^ 2 = (32000 * (2 : ℝ) ^ r * B) ^ 4 := by ring
        linarith
      have hhalf : (16000 * (2 : ℝ) ^ r * B) ^ 2 ≤ Real.sqrt y / 2 := by
        have h1 : (16000 * (2 : ℝ) ^ r * B) ^ 2 = (1 / 4 : ℝ) * (32000 * (2 : ℝ) ^ r * B) ^ 2 := by ring
        have hnn : (0 : ℝ) ≤ (32000 * (2 : ℝ) ^ r * B) ^ 2 := by positivity
        linarith
      exact le_trans hhalf hratio_lb
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hcoeff : B ≤ (1 / 16000 : ℝ) * (Real.sqrt (y / Real.log y) / (2 : ℝ) ^ r) := by
      rw [show (1 / 16000 : ℝ) * (Real.sqrt (y / Real.log y) / (2 : ℝ) ^ r) =
          Real.sqrt (y / Real.log y) / (16000 * (2 : ℝ) ^ r) by ring,
          le_div_iff₀ (by positivity)]
      linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hAn : A * (n : ℝ) ≤ (1 / 16000 : ℝ) * (Real.sqrt (y / Real.log y) / (2 : ℝ) ^ r) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans hA_le_B hcoeff) hn_nn
    have hrearr : (1 / 16000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ r) * Real.sqrt (y / Real.log y) =
        (1 / 16000 : ℝ) * (Real.sqrt (y / Real.log y) / (2 : ℝ) ^ r) * (n : ℝ) := by ring
    linarith
  · -- Part 2: Simultaneously growing `k ≤ n^{1 - ε}` AND `2^r ≤ (log n)^{1/2 - δ}`!
    intro ε δ hε hδ A
    let ε' : ℝ := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_le : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
    have hε'_le_ε : ε' ≤ ε := min_le_left ε (1 / 2)
    let B : ℝ := max 1 A
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 A)
    have hA_le_B : A ≤ B := le_max_right 1 A
    let C_B : ℝ := 16000 * B / Real.sqrt (ε' / 2)
    have hCB_pos : 0 < C_B := div_pos (by positivity) (Real.sqrt_pos.mpr (by linarith))
    let L₀ : ℝ := max 100 ((C_B / Real.sqrt δ) ^ (2 / δ))
    let N_T : ℕ := Nat.ceil ((max (4 : ℝ) (N₀_hl : ℝ)) ^ (2 / ε'))
    let N : ℕ := max (max N₀_hl N_T) (Nat.ceil (Real.exp L₀))
    refine ⟨N, fun n k r hn hk_r hr_bound C hr hC => ?_⟩
    have hn_hl : N₀_hl ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_NT : N_T ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_exp : Real.exp L₀ ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos L₀) hn_exp
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : (65536 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans le_N₀_65536' hn_hl
      linarith
    have hL_ge : L₀ ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos L₀) hn_exp
      rwa [Real.log_exp] at h
    set L : ℝ := Real.log (n : ℝ)
    have hL_ge100 : (100 : ℝ) ≤ L := le_trans (le_max_left _ _) hL_ge
    have hL_pos : 0 < L := by linarith
    have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
    -- Step 1: Lower bound `T := n / (k_nl + k_aff + 1) ≥ n / (k + 1) ≥ n^(ε'/2) ≥ max(4, N₀_hl)`!
    have hn_eps2 : max (4 : ℝ) (N₀_hl : ℝ) ≤ (n : ℝ) ^ (ε' / 2) := by
      have hNT_r : (N_T : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_NT
      have h1 : (max (4 : ℝ) (N₀_hl : ℝ)) ^ (2 / ε') ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) hNT_r
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ε' / 2)
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : (2 / ε') * (ε' / 2) = 1 := by field_simp [ne_of_gt hε'_pos]
      rw [hexp, Real.rpow_one] at h2
      exact h2
    have hn_eps2_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ (ε' / 2) := le_trans (le_max_left _ _) hn_eps2
    have hn_eps2_geN0 : (N₀_hl : ℝ) ≤ (n : ℝ) ^ (ε' / 2) := le_trans (le_max_right _ _) hn_eps2
    have hk_le_eps' : (k : ℝ) ≤ (n : ℝ) ^ (1 - ε') :=
      le_trans hk_r (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε') := by
      have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε') :=
        Real.one_le_rpow hn_ge1 (by linarith)
      push_cast; linarith
    set K := (nonlinearGates C).card + (affineXGates C).card + 1
    set T := n / K
    have hK_le : K ≤ k + 1 := by
      have := nonlinearGates_add_affineXGates_le C
      dsimp only [K]; omega
    have hT_ge_real : (n : ℝ) ^ (ε' / 2) ≤ (T : ℝ) := by
      have hdiv_ge : (n : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 ≤ (T : ℝ) := by
        have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by dsimp only [K]; omega)
        have h1 : (n : ℝ) / (K : ℝ) - 1 ≤ (T : ℝ) := by
          have hnat : n < K * (T + 1) := by
            have := Nat.lt_div_mul_add (a := n) (b := K) (by dsimp only [K]; omega)
            dsimp only [T]; nlinarith
          have hR : (n : ℝ) < (K : ℝ) * ((T : ℝ) + 1) := by exact_mod_cast hnat
          rw [sub_le_iff_le_add, div_le_iff₀ hK_pos]; linarith
        have h2 : (n : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hn_pos) hK_pos (by exact_mod_cast hK_le)
        linarith
      have hquot : (1 / 2 : ℝ) * (n : ℝ) ^ ε' ≤ (n : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        calc (1 / 2 : ℝ) * (n : ℝ) ^ ε' * ((k + 1 : ℕ) : ℝ)
            ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ε' * (2 * (n : ℝ) ^ (1 - ε')) :=
              mul_le_mul_of_nonneg_left hk1_le (by positivity)
          _ = (n : ℝ) ^ ε' * (n : ℝ) ^ (1 - ε') := by ring
          _ = (n : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
          _ = (n : ℝ) := Real.rpow_one _
      have hsq_half : 2 * (n : ℝ) ^ (ε' / 2) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ε' := by
        have hpow : (n : ℝ) ^ (ε' / 2) * (n : ℝ) ^ (ε' / 2) = (n : ℝ) ^ ε' := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have h4 : 4 * (n : ℝ) ^ (ε' / 2) ≤ (n : ℝ) ^ (ε' / 2) * (n : ℝ) ^ (ε' / 2) :=
          mul_le_mul_of_nonneg_right hn_eps2_ge4 (by positivity)
        linarith
      linarith
    have hT_hl : N₀_hl ≤ T := by
      have : (N₀_hl : ℝ) ≤ (T : ℝ) := le_trans hn_eps2_geN0 hT_ge_real
      exact_mod_cast this
    -- Step 2: Compare `√(log T / log log T)` with `√(ε'/2) * √(L / log L)`!
    have hT_le_n : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n K
    have hlogT_ge : (ε' / 2) * L ≤ Real.log (T : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hT_ge_real
      rwa [Real.log_rpow hn_pos] at h
    have hlogT_pos : 0 < Real.log (T : ℝ) := by
      have : 0 < (ε' / 2) * L := mul_pos (by linarith) hL_pos
      linarith
    have hlogT_le_L : Real.log (T : ℝ) ≤ L :=
      Real.log_le_log (lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hT_ge_real) hT_le_n
    have hloglogT_pos : 0 < Real.log (Real.log (T : ℝ)) := by
      have hT_ge16 : ((2 : ℝ) ^ (4 : ℕ)) ≤ (T : ℝ) := by
        have h1 : 16 ≤ T := le_trans (by omega : 16 ≤ 65536) (le_trans le_N₀_65536' hT_hl)
        have h2 : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast h1
        norm_num; linarith
      have hlogT_gt1 : (1 : ℝ) < Real.log (T : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hT_ge16
        rw [Real.log_pow] at h1
        have h2 := half_le_log_two'
        norm_num at h1; linarith
      exact Real.log_pos hlogT_gt1
    have hloglogT_le : Real.log (Real.log (T : ℝ)) ≤ Real.log L :=
      Real.log_le_log hlogT_pos hlogT_le_L
    have hratio_ge : Real.sqrt (ε' / 2) * Real.sqrt (L / Real.log L) ≤
        Real.sqrt (Real.log (T : ℝ) / Real.log (Real.log (T : ℝ))) := by
      rw [← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ ε' / 2)]
      refine Real.sqrt_le_sqrt ?_
      calc (ε' / 2) * (L / Real.log L)
          = ((ε' / 2) * L) / Real.log L := by ring
        _ ≤ Real.log (T : ℝ) / Real.log L := div_le_div_of_nonneg_right hlogT_ge (le_of_lt hlogL_pos)
        _ ≤ Real.log (T : ℝ) / Real.log (Real.log (T : ℝ)) :=
            div_le_div_of_nonneg_left (le_of_lt hlogT_pos) hloglogT_pos hloglogT_le
    -- Step 3: Bound `√(L / log L) / 2^r ≥ C_B` exactly as in Module 32!
    have hlogL_le : Real.log L ≤ (1 / δ) * L ^ δ := by
      have h1 : Real.log (L ^ δ) ≤ L ^ δ := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos δ)
        linarith
      rw [Real.log_rpow hL_pos] at h1
      rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
    have hL_pow_lb : C_B / Real.sqrt δ ≤ L ^ (δ / 2) := by
      have h1 : (C_B / Real.sqrt δ) ^ (2 / δ) ≤ L := le_trans (le_max_right _ _) hL_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ δ / 2)
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : (2 / δ) * (δ / 2) = 1 := by field_simp [ne_of_gt hδ]
      rw [hexp, Real.rpow_one] at h2
      exact h2
    have hsqrt_ratio : C_B ≤ Real.sqrt (L / Real.log L) / (2 : ℝ) ^ r := by
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [le_div_iff₀ h2r_pos]
      have hRHS_sq : (C_B * (2 : ℝ) ^ r) ^ 2 ≤ L / Real.log L := by
        have h1 : C_B * (2 : ℝ) ^ r ≤ C_B * L ^ (1 / 2 - δ) :=
          mul_le_mul_of_nonneg_left hr_bound (by positivity)
        have h2 : C_B ≤ Real.sqrt δ * L ^ (δ / 2) := by
          have := (div_le_iff₀ (Real.sqrt_pos.mpr hδ)).mp hL_pow_lb
          linarith
        have h3 : C_B * (2 : ℝ) ^ r ≤ Real.sqrt δ * L ^ (δ / 2) * L ^ (1 / 2 - δ) :=
          le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
        have hsq1 : (C_B * (2 : ℝ) ^ r) ^ 2 ≤ (Real.sqrt δ * L ^ (δ / 2) * L ^ (1 / 2 - δ)) ^ 2 :=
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
    -- Step 4: Combine with `bounded_arity_dag_sqrt_log_ratio_lower_bound`!
    have hmain := bounded_arity_dag_sqrt_log_ratio_lower_bound n k r C hr hC hT_hl
    dsimp only at hmain
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hB_le_final : B ≤ (1 / 16000 : ℝ) *
        (Real.sqrt (Real.log (T : ℝ) / Real.log (Real.log (T : ℝ))) / (2 : ℝ) ^ r) := by
      have hsq_pos : 0 < Real.sqrt (ε' / 2) := Real.sqrt_pos.mpr (by linarith)
      have h1 : 16000 * B ≤ Real.sqrt (ε' / 2) * (Real.sqrt (L / Real.log L) / (2 : ℝ) ^ r) := by
        have := mul_le_mul_of_nonneg_left hsqrt_ratio (le_of_lt hsq_pos)
        have hmul : Real.sqrt (ε' / 2) * C_B = 16000 * B := by
          dsimp only [C_B]; field_simp [ne_of_gt hsq_pos]
        linarith
      have h2 : Real.sqrt (ε' / 2) * (Real.sqrt (L / Real.log L) / (2 : ℝ) ^ r) ≤
          Real.sqrt (Real.log (T : ℝ) / Real.log (Real.log (T : ℝ))) / (2 : ℝ) ^ r := by
        rw [show Real.sqrt (ε' / 2) * (Real.sqrt (L / Real.log L) / (2 : ℝ) ^ r) =
            (Real.sqrt (ε' / 2) * Real.sqrt (L / Real.log L)) / (2 : ℝ) ^ r by ring]
        exact div_le_div_of_nonneg_right hratio_ge (le_of_lt h2r_pos)
      linarith
    have hAn : A * (n : ℝ) ≤ (1 / 16000 : ℝ) *
        (Real.sqrt (Real.log (T : ℝ) / Real.log (Real.log (T : ℝ))) / (2 : ℝ) ^ r) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans hA_le_B hB_le_final) (le_of_lt hn_pos)
    have hrearr : (1 / 16000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ r) *
          Real.sqrt (Real.log (T : ℝ) / Real.log (Real.log (T : ℝ))) =
        (1 / 16000 : ℝ) *
          (Real.sqrt (Real.log (T : ℝ) / Real.log (Real.log (T : ℝ))) / (2 : ℝ) ^ r) * (n : ℝ) := by ring
    linarith

/-- **COROLLARY (`unbounded_top_antichain_sqrt_log`):**
For an `r = 0` antichain of `k` disjoint-fan-in `SharedMultFormula`s `g_0, ..., g_{k-1}` feeding
ANY arbitrary (infinite-complexity!) Boolean function `H : (Fin k → F2) → F2` computing
`elemSymm n (2 ^ (Nat.log 2 (n / 4)))`:
1. Whenever `N₀_hl ≤ n / (k + 1)`:
   `(∑ j, (g j).andSize : ℝ) ≥ (1 / 16000) * n * √(log(n / (k + 1)) / log log(n / (k + 1)))`!
2. For EVERY `ε > 0`, there exists `N(ε)` such that for EVERY `n ≥ N(ε)` and EVERY `k ≤ n^{1 - ε}`:
   `(∑ j, (g j).andSize : ℝ) ≥ (√(min ε (1/2) / 2) / 16000) * n * √(log n / log log n)`! -/
theorem unbounded_top_antichain_sqrt_log :
    (∀ (n k : ℕ) (g : Fin k → SharedMultFormula (Fin n → F2)) (H : (Fin k → F2) → F2),
      (∀ x, H (fun j => (g j).eval x) = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x) →
      N₀_hl ≤ n / (k + 1) →
      ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ) ≥
        (1 / 16000 : ℝ) * (n : ℝ) *
          Real.sqrt (Real.log ((n / (k + 1) : ℕ) : ℝ) / Real.log (Real.log ((n / (k + 1) : ℕ) : ℝ)))) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ (n k : ℕ), N ≤ n →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      ∀ (g : Fin k → SharedMultFormula (Fin n → F2)) (H : (Fin k → F2) → F2),
      (∀ x, H (fun j => (g j).eval x) = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x) →
      ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ) ≥
        (Real.sqrt (min ε (1 / 2) / 2) / 16000) * (n : ℝ) *
          Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) := by
  have hpart1 : ∀ (n k : ℕ) (g : Fin k → SharedMultFormula (Fin n → F2)) (H : (Fin k → F2) → F2),
      (∀ x, H (fun j => (g j).eval x) = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x) →
      N₀_hl ≤ n / (k + 1) →
      ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ) ≥
        (1 / 16000 : ℝ) * (n : ℝ) *
          Real.sqrt (Real.log ((n / (k + 1) : ℕ) : ℝ) / Real.log (Real.log ((n / (k + 1) : ℕ) : ℝ))) := by
    intro n k g H hH hT
    set T := n / (k + 1)
    have hT_ge65 : 65536 ≤ T := le_trans le_N₀_65536' hT
    have hn_ge16 : 16 ≤ n := by have : T ≤ n := Nat.div_le_self n (k + 1); omega
    obtain ⟨M, hM_ge10, hR_le, hM_lb⟩ := choose_M_for_ratio hT
    have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
    let gRef : ∀ j : Fin k, SharedRefFormula (Fin n → F2) j.val := fun j => ofSharedMult (g j)
    let C : KSharedGateDAG (Fin n → F2) k := ⟨gRef, .aff 0 0⟩
    have hgate : ∀ j : Fin k, ∀ x, C.evalGate j x = (g j).eval x := fun j x => by
      rw [KSharedGateDAG.evalGate_eq C j]
      exact ofSharedMult_evalRef _ (g j) x
    have hr0 : ∀ j : Fin k, 1 ≤ (gRef j).andSize → (refSupport (gRef j)).card ≤ 0 := fun j _ => by
      simp [gRef]
    have hB := unbounded_top_bottleneck_theorem (α := 1 / (M : ℚ)) (div_pos one_pos hM_posQ) gRef hr0 H
    dsimp only at hB
    have hsz_eq : (∑ j : Fin k, (gRef j).andSize) = ∑ j : Fin k, (g j).andSize :=
      Finset.sum_congr rfl fun j _ => ofSharedMult_andSize (g j)
    rw [hsz_eq] at hB
    have hfn : (fun x => H (fun j => C.evalGate j x)) = elemSymm n (2 ^ (Nat.log 2 (n / 4))) :=
      funext fun x => by
        have hfun : (fun j => C.evalGate j x) = fun j => (g j).eval x := funext fun j => hgate j x
        rw [hfun, hH x]
    rw [hfn] at hB
    have hdiv1 : (1 / (M : ℚ)) / (2 : ℚ) ^ 0 = 1 / (M : ℚ) := by norm_num
    rw [hdiv1] at hB
    set R := R_hl (1 / (M : ℚ))
    have hR_ge1 : 1 ≤ R := le_trans (by norm_num) (R_hl_ge_three _)
    have hdeg_le : (nonlinearGates C).card * (R - 1) + (affineXGates C).card + 1 ≤ (k + 1) * R := by
      have hsum := nonlinearGates_add_affineXGates_le C
      have haff_le : (affineXGates C).card ≤ (affineXGates C).card * R :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hnl_le : (nonlinearGates C).card * (R - 1) ≤ (nonlinearGates C).card * R :=
        Nat.mul_le_mul_left _ (Nat.sub_le R 1)
      calc (nonlinearGates C).card * (R - 1) + (affineXGates C).card + 1
          ≤ (nonlinearGates C).card * R + (affineXGates C).card * R + R := by omega
        _ = ((nonlinearGates C).card + (affineXGates C).card + 1) * R := by ring
        _ ≤ (k + 1) * R := Nat.mul_le_mul_right R (by omega)
    have hkR_le : (k + 1) * R ≤ n / 8 := by
      have h1 : 8 * ((k + 1) * R) ≤ 8 * ((k + 1) * (T / 8)) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (k + 1) hR_le)
      have h2 : 8 * (T / 8) ≤ T := Nat.mul_div_le T 8
      have h3 : (k + 1) * T ≤ n := Nat.mul_div_le n (k + 1)
      have h4 : 8 * ((k + 1) * (T / 8)) = (k + 1) * (8 * (T / 8)) := by ring
      have h5 : 8 * ((k + 1) * R) ≤ n := by
        calc 8 * ((k + 1) * R) ≤ (k + 1) * (8 * (T / 8)) := by linarith
          _ ≤ (k + 1) * T := Nat.mul_le_mul_left (k + 1) h2
          _ ≤ n := h3
      omega
    have hpf := elemSymm_quarter_affDegCodim_ge hn_ge16 (le_trans hdeg_le hkR_le)
    have h3n8_r : (3 : ℝ) * (n : ℝ) ≤
        (8 : ℝ) * (affDegCodim (elemSymm n (2 ^ (Nat.log 2 (n / 4))))
          ((nonlinearGates C).card * (R - 1) + (affineXGates C).card + 1) : ℝ) := by
      exact_mod_cast hpf
    have hcast : ((1 / (M : ℚ) : ℚ) : ℝ) = 1 / (M : ℝ) := by push_cast; rfl
    rw [hcast] at hB
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hchain : (3 : ℝ) * (M : ℝ) * (n : ℝ) ≤ 8 * ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ) := by
      have h1 : (3 : ℝ) * (n : ℝ) ≤ 8 * (1 / (M : ℝ) * ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ)) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hM_posR)
      have h3 : (M : ℝ) * (8 * (1 / (M : ℝ) * ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ))) =
          8 * ((∑ j : Fin k, (g j).andSize : ℕ) : ℝ) := by
        field_simp [ne_of_gt hM_posR]
      linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  refine ⟨hpart1, fun {ε} hε => ?_⟩
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left ε (1 / 2)
  let N_T : ℕ := Nat.ceil ((max (4 : ℝ) (N₀_hl : ℝ)) ^ (2 / ε'))
  let N : ℕ := max N₀_hl N_T
  refine ⟨N, fun n k hn hk_r g H hH => ?_⟩
  have hn_hl : N₀_hl ≤ n := le_trans (le_max_left _ _) hn
  have hn_NT : N_T ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge65 : 65536 ≤ n := le_trans le_N₀_65536' hn_hl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_eps2 : max (4 : ℝ) (N₀_hl : ℝ) ≤ (n : ℝ) ^ (ε' / 2) := by
    have hNT_r : (N_T : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_NT
    have h1 : (max (4 : ℝ) (N₀_hl : ℝ)) ^ (2 / ε') ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) hNT_r
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ε' / 2)
    rw [← Real.rpow_mul (by positivity)] at h2
    have hexp : (2 / ε') * (ε' / 2) = 1 := by field_simp [ne_of_gt hε'_pos]
    rw [hexp, Real.rpow_one] at h2
    exact h2
  have hn_eps2_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ (ε' / 2) := le_trans (le_max_left _ _) hn_eps2
  have hn_eps2_geN0 : (N₀_hl : ℝ) ≤ (n : ℝ) ^ (ε' / 2) := le_trans (le_max_right _ _) hn_eps2
  have hk_le_eps' : (k : ℝ) ≤ (n : ℝ) ^ (1 - ε') :=
    le_trans hk_r (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε') := by
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε') :=
      Real.one_le_rpow hn_ge1 (by linarith [min_le_right ε (1 / 2)])
    push_cast; linarith
  set T := n / (k + 1)
  have hT_ge_real : (n : ℝ) ^ (ε' / 2) ≤ (T : ℝ) := by
    have hdiv_ge : (n : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 ≤ (T : ℝ) := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hnat : n < (k + 1) * (T + 1) := by
        have := Nat.lt_div_mul_add (a := n) (b := k + 1) (by omega)
        dsimp only [T]; nlinarith
      have hR : (n : ℝ) < ((k + 1 : ℕ) : ℝ) * ((T : ℝ) + 1) := by exact_mod_cast hnat
      rw [sub_le_iff_le_add, div_le_iff₀ hk1_pos]; linarith
    have hquot : (1 / 2 : ℝ) * (n : ℝ) ^ ε' ≤ (n : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc (1 / 2 : ℝ) * (n : ℝ) ^ ε' * ((k + 1 : ℕ) : ℝ)
          ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ε' * (2 * (n : ℝ) ^ (1 - ε')) :=
            mul_le_mul_of_nonneg_left hk1_le (by positivity)
        _ = (n : ℝ) ^ ε' * (n : ℝ) ^ (1 - ε') := by ring
        _ = (n : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ = (n : ℝ) := Real.rpow_one _
    have hsq_half : 2 * (n : ℝ) ^ (ε' / 2) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ε' := by
      have hpow : (n : ℝ) ^ (ε' / 2) * (n : ℝ) ^ (ε' / 2) = (n : ℝ) ^ ε' := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have h4 : 4 * (n : ℝ) ^ (ε' / 2) ≤ (n : ℝ) ^ (ε' / 2) * (n : ℝ) ^ (ε' / 2) :=
        mul_le_mul_of_nonneg_right hn_eps2_ge4 (by positivity)
      linarith
    linarith
  have hT_hl : N₀_hl ≤ T := by
    have : (N₀_hl : ℝ) ≤ (T : ℝ) := le_trans hn_eps2_geN0 hT_ge_real
    exact_mod_cast this
  have hmain := hpart1 n k g H hH hT_hl
  set L : ℝ := Real.log (n : ℝ)
  have hL_gt1 : (1 : ℝ) < L := by
    have h16 : ((2 : ℝ) ^ (4 : ℕ)) ≤ (n : ℝ) := by
      have : (65536 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge65
      norm_num; linarith
    have h1 := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at h1
    have h2 := half_le_log_two'
    norm_num at h1; linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos hL_gt1
  have hlogT_ge : (ε' / 2) * L ≤ Real.log (T : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hT_ge_real
    rwa [Real.log_rpow hn_pos] at h
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hlogT_ge
  have hlogT_le_L : Real.log (T : ℝ) ≤ L :=
    Real.log_le_log (lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hT_ge_real)
      (by exact_mod_cast Nat.div_le_self n (k + 1))
  have hloglogT_pos : 0 < Real.log (Real.log (T : ℝ)) := by
    have hT_ge16 : ((2 : ℝ) ^ (4 : ℕ)) ≤ (T : ℝ) := by
      have h1 : 16 ≤ T := le_trans (by omega : 16 ≤ 65536) (le_trans le_N₀_65536' hT_hl)
      have h2 : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast h1
      norm_num; linarith
    have hlogT_gt1 : (1 : ℝ) < Real.log (T : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hT_ge16
      rw [Real.log_pow] at h1
      have h2 := half_le_log_two'
      norm_num at h1; linarith
    exact Real.log_pos hlogT_gt1
  have hloglogT_le : Real.log (Real.log (T : ℝ)) ≤ Real.log L :=
    Real.log_le_log hlogT_pos hlogT_le_L
  have hratio_ge : Real.sqrt (ε' / 2) * Real.sqrt (L / Real.log L) ≤
      Real.sqrt (Real.log (T : ℝ) / Real.log (Real.log (T : ℝ))) := by
    rw [← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ ε' / 2)]
    refine Real.sqrt_le_sqrt ?_
    calc (ε' / 2) * (L / Real.log L)
        = ((ε' / 2) * L) / Real.log L := by ring
      _ ≤ Real.log (T : ℝ) / Real.log L := div_le_div_of_nonneg_right hlogT_ge (le_of_lt hlogL_pos)
      _ ≤ Real.log (T : ℝ) / Real.log (Real.log (T : ℝ)) :=
          div_le_div_of_nonneg_left (le_of_lt hlogT_pos) hloglogT_pos hloglogT_le
  have hmul_n := mul_le_mul_of_nonneg_left hratio_ge (by positivity : (0 : ℝ) ≤ (1 / 16000 : ℝ) * (n : ℝ))
  have hrearr : (1 / 16000 : ℝ) * (n : ℝ) * (Real.sqrt (ε' / 2) * Real.sqrt (L / Real.log L)) =
      (Real.sqrt (ε' / 2) / 16000) * (n : ℝ) * Real.sqrt (L / Real.log L) := by ring
  linarith

end Part1B_SharpPhaseTransition

/-! ### Part 1C: Hybrid `H_lin + S_spec` Arbitrary-Depth Unification Floor (Generalizing Modules 32 & 33!) -/

section Part1C_HybridUnificationFloor

variable {K : Type*} [AddCommGroup K] [Module F2 K]

/-- Hybrid gate partition of an arbitrary-depth `AndXorCircuit K s`:
- `H_lin` is downward-closed (to be linearized at codimension `≤ |H_lin|`),
- `S_spec` is disjoint from `H_lin` (the remaining `k = |S_spec|` shared gates),
- every gate outside `H_lin ∪ S_spec` has `wireFanout C j ≤ 1`! -/
def IsHybridDecomp {s : ℕ} (C : AndXorCircuit K s) (H_lin S_spec : Finset (Fin s)) : Prop :=
  C.IsDownwardClosed H_lin ∧ Disjoint H_lin S_spec ∧
    ∀ j : Fin s, j ∉ H_lin → j ∉ S_spec → wireFanout C j ≤ 1

/-- Exact set of `S_spec` ancestors reachable from gate `g` through gates outside `H_lin ∪ S_spec`. -/
def sAncestorsNat {s : ℕ} (C : AndXorCircuit K s) (H_lin S_spec : Finset (Fin s)) :
    ℕ → Finset (Fin s) :=
  WellFounded.fix Nat.lt_wfRel.wf fun g rec =>
    if hg : g < s then
      Finset.univ.biUnion fun j : Fin s =>
        if hj : j.val < g ∧ (C.Lp ⟨g, hg⟩ j ≠ 0 ∨ C.Rp ⟨g, hg⟩ j ≠ 0) then
          if j ∈ S_spec then {j}
          else if j ∈ H_lin then ∅
          else rec j.val hj.1
        else ∅
    else ∅

/-- `S_spec` ancestors of gate `g : Fin s` through gates outside `H_lin ∪ S_spec`. -/
def sAncestors {s : ℕ} (C : AndXorCircuit K s) (H_lin S_spec : Finset (Fin s)) (g : Fin s) :
    Finset (Fin s) :=
  sAncestorsNat C H_lin S_spec g.val

/-- `S_spec` ancestors of the circuit output wire through gates outside `H_lin ∪ S_spec`. -/
def outSAncestors {s : ℕ} (C : AndXorCircuit K s) (H_lin S_spec : Finset (Fin s)) :
    Finset (Fin s) :=
  Finset.univ.biUnion fun j : Fin s =>
    if C.Op j ≠ 0 then
      if j ∈ S_spec then {j}
      else if j ∈ H_lin then ∅
      else sAncestors C H_lin S_spec j
    else ∅

/-- Bounded hybrid reference arity `≤ r` for `(H_lin, S_spec)` on `C : AndXorCircuit K s`. -/
def HasHybridArity {s : ℕ} (C : AndXorCircuit K s) (H_lin S_spec : Finset (Fin s)) (r : ℕ) : Prop :=
  (∀ g ∈ S_spec, (sAncestors C H_lin S_spec g).card ≤ r) ∧
  (outSAncestors C H_lin S_spec).card ≤ r

private lemma sAncestors_eq {s : ℕ} (C : AndXorCircuit K s) (H_lin S_spec : Finset (Fin s))
    (g : Fin s) :
    sAncestors C H_lin S_spec g =
      Finset.univ.biUnion fun j : Fin s =>
        if C.Lp g j ≠ 0 ∨ C.Rp g j ≠ 0 then
          if j ∈ S_spec then {j}
          else if j ∈ H_lin then ∅
          else sAncestors C H_lin S_spec j
        else ∅ := by
  unfold sAncestors sAncestorsNat
  rw [WellFounded.fix_eq, dif_pos g.isLt]
  refine Finset.biUnion_congr rfl fun j _ => ?_
  by_cases hedge : C.Lp g j ≠ 0 ∨ C.Rp g j ≠ 0
  · have hjlt : j.val < g.val := by
      by_contra hge
      rcases hedge with hL | hR
      · exact hL (C.hLp g j (by omega))
      · exact hR (C.hRp g j (by omega))
    rw [dif_pos ⟨hjlt, hedge⟩, if_pos hedge]
  · rw [dif_neg (fun h => hedge h.2), if_neg hedge]

private lemma sAncestors_reindex {s : ℕ} (C : AndXorCircuit K s) (H_lin S_spec : Finset (Fin s))
    (e : Fin s ≃ Fin s)
    (he_topo : ∀ i j : Fin s, C.Lp i j ≠ 0 ∨ C.Rp i j ≠ 0 → (e j).val < (e i).val) :
    ∀ g : Fin s,
      sAncestors (C.reindex e he_topo) (H_lin.image e) (S_spec.image e) (e g) =
        (sAncestors C H_lin S_spec g).image e := by
  have hnat : ∀ (m : ℕ) (g : Fin s), g.val = m →
      sAncestors (C.reindex e he_topo) (H_lin.image e) (S_spec.image e) (e g) =
        (sAncestors C H_lin S_spec g).image e := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro g hgm
      rw [sAncestors_eq, sAncestors_eq]
      ext x
      rw [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨j', _, hj'⟩
        let j : Fin s := e.symm j'
        have hj'_eq : j' = e j := (e.apply_symm_apply j').symm
        rw [hj'_eq] at hj'
        have hedge : C.Lp g j ≠ 0 ∨ C.Rp g j ≠ 0 := by
          by_contra hno
          have hno1 : ¬ ((C.reindex e he_topo).Lp (e g) (e j) ≠ 0 ∨
              (C.reindex e he_topo).Rp (e g) (e j) ≠ 0) := by
            simpa [AndXorCircuit.reindex] using hno
          rw [if_neg hno1] at hj'
          exact Finset.notMem_empty x hj'
        have hjlt : j.val < g.val := by
          by_contra hge
          rcases hedge with hL | hR
          · exact hL (C.hLp g j (by omega))
          · exact hR (C.hRp g j (by omega))
        have hedge1 : (C.reindex e he_topo).Lp (e g) (e j) ≠ 0 ∨
            (C.reindex e he_topo).Rp (e g) (e j) ≠ 0 := by
          simpa [AndXorCircuit.reindex] using hedge
        rw [if_pos hedge1] at hj'
        by_cases hjS : j ∈ S_spec
        · have hjS1 : e j ∈ S_spec.image e := Finset.mem_image_of_mem e hjS
          rw [if_pos hjS1, Finset.mem_singleton] at hj'
          refine ⟨j, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩, hj'.symm⟩
          rw [if_pos hedge, if_pos hjS, Finset.mem_singleton]
        · have hjS1 : e j ∉ S_spec.image e := fun hm => by
            rcases Finset.mem_image.mp hm with ⟨a, ha, hae⟩
            exact hjS (e.injective hae ▸ ha)
          rw [if_neg hjS1] at hj'
          by_cases hjH : j ∈ H_lin
          · have hjH1 : e j ∈ H_lin.image e := Finset.mem_image_of_mem e hjH
            rw [if_pos hjH1] at hj'
            exact False.elim (Finset.notMem_empty x hj')
          · have hjH1 : e j ∉ H_lin.image e := fun hm => by
              rcases Finset.mem_image.mp hm with ⟨a, ha, hae⟩
              exact hjH (e.injective hae ▸ ha)
            rw [if_neg hjH1, ih j.val (hgm ▸ hjlt) j rfl, Finset.mem_image] at hj'
            rcases hj' with ⟨y, hy, rfl⟩
            refine ⟨y, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩, rfl⟩
            rw [if_pos hedge, if_neg hjS, if_neg hjH]
            exact hy
      · rintro ⟨y, hy, rfl⟩
        rcases Finset.mem_biUnion.mp hy with ⟨j, _, hj⟩
        have hedge : C.Lp g j ≠ 0 ∨ C.Rp g j ≠ 0 := by
          by_contra hno
          rw [if_neg hno] at hj
          exact Finset.notMem_empty y hj
        have hjlt : j.val < g.val := by
          by_contra hge
          rcases hedge with hL | hR
          · exact hL (C.hLp g j (by omega))
          · exact hR (C.hRp g j (by omega))
        have hedge1 : (C.reindex e he_topo).Lp (e g) (e j) ≠ 0 ∨
            (C.reindex e he_topo).Rp (e g) (e j) ≠ 0 := by
          simpa [AndXorCircuit.reindex] using hedge
        rw [if_pos hedge] at hj
        refine ⟨e j, Finset.mem_univ _, ?_⟩
        rw [if_pos hedge1]
        by_cases hjS : j ∈ S_spec
        · have hjS1 : e j ∈ S_spec.image e := Finset.mem_image_of_mem e hjS
          rw [if_pos hjS, Finset.mem_singleton] at hj
          rw [if_pos hjS1, Finset.mem_singleton, hj]
        · have hjS1 : e j ∉ S_spec.image e := fun hm => by
            rcases Finset.mem_image.mp hm with ⟨a, ha, hae⟩
            exact hjS (e.injective hae ▸ ha)
          rw [if_neg hjS] at hj
          rw [if_neg hjS1]
          by_cases hjH : j ∈ H_lin
          · rw [if_pos hjH] at hj
            exact False.elim (Finset.notMem_empty y hj)
          · have hjH1 : e j ∉ H_lin.image e := fun hm => by
              rcases Finset.mem_image.mp hm with ⟨a, ha, hae⟩
              exact hjH (e.injective hae ▸ ha)
            rw [if_neg hjH] at hj
            rw [if_neg hjH1, ih j.val (hgm ▸ hjlt) j rfl]
            exact Finset.mem_image_of_mem e hj
  intro g; exact hnat g.val g rfl

private lemma outSAncestors_reindex {s : ℕ} (C : AndXorCircuit K s) (H_lin S_spec : Finset (Fin s))
    (e : Fin s ≃ Fin s)
    (he_topo : ∀ i j : Fin s, C.Lp i j ≠ 0 ∨ C.Rp i j ≠ 0 → (e j).val < (e i).val) :
    outSAncestors (C.reindex e he_topo) (H_lin.image e) (S_spec.image e) =
      (outSAncestors C H_lin S_spec).image e := by
  unfold outSAncestors
  ext x
  rw [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨j', _, hj'⟩
    let j := e.symm j'
    have hj'_eq : j' = e j := (e.apply_symm_apply j').symm
    rw [hj'_eq] at hj'
    have hOp : C.Op j ≠ 0 := by
      by_contra h0
      have h0' : ¬ (C.reindex e he_topo).Op (e j) ≠ 0 := by simpa [AndXorCircuit.reindex] using h0
      rw [if_neg h0'] at hj'
      exact Finset.notMem_empty x hj'
    have hOp1 : (C.reindex e he_topo).Op (e j) ≠ 0 := by simpa [AndXorCircuit.reindex] using hOp
    rw [if_pos hOp1] at hj'
    by_cases hjS : j ∈ S_spec
    · rw [if_pos (Finset.mem_image_of_mem e hjS), Finset.mem_singleton] at hj'
      refine ⟨j, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩, hj'.symm⟩
      rw [if_pos hOp, if_pos hjS, Finset.mem_singleton]
    · have hjS1 : e j ∉ S_spec.image e := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨a, ha, hae⟩; exact hjS (e.injective hae ▸ ha)
      rw [if_neg hjS1] at hj'
      by_cases hjH : j ∈ H_lin
      · rw [if_pos (Finset.mem_image_of_mem e hjH)] at hj'
        exact False.elim (Finset.notMem_empty x hj')
      · have hjH1 : e j ∉ H_lin.image e := fun hm => by
          rcases Finset.mem_image.mp hm with ⟨a, ha, hae⟩; exact hjH (e.injective hae ▸ ha)
        rw [if_neg hjH1, sAncestors_reindex C H_lin S_spec e he_topo j, Finset.mem_image] at hj'
        rcases hj' with ⟨y, hy, rfl⟩
        refine ⟨y, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩, rfl⟩
        rw [if_pos hOp, if_neg hjS, if_neg hjH]
        exact hy
  · rintro ⟨y, hy, rfl⟩
    rcases Finset.mem_biUnion.mp hy with ⟨j, _, hj⟩
    have hOp : C.Op j ≠ 0 := by
      intro h0; rw [if_neg (not_not.mpr h0)] at hj; exact Finset.notMem_empty y hj
    have hOp1 : (C.reindex e he_topo).Op (e j) ≠ 0 := by simpa [AndXorCircuit.reindex] using hOp
    rw [if_pos hOp] at hj
    refine ⟨e j, Finset.mem_univ _, ?_⟩
    rw [if_pos hOp1]
    by_cases hjS : j ∈ S_spec
    · rw [if_pos hjS, Finset.mem_singleton] at hj
      rw [if_pos (Finset.mem_image_of_mem e hjS), Finset.mem_singleton, hj]
    · have hjS1 : e j ∉ S_spec.image e := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨a, ha, hae⟩; exact hjS (e.injective hae ▸ ha)
      rw [if_neg hjS] at hj; rw [if_neg hjS1]
      by_cases hjH : j ∈ H_lin
      · rw [if_pos hjH] at hj; exact False.elim (Finset.notMem_empty y hj)
      · have hjH1 : e j ∉ H_lin.image e := fun hm => by
          rcases Finset.mem_image.mp hm with ⟨a, ha, hae⟩; exact hjH (e.injective hae ▸ ha)
        rw [if_neg hjH] at hj
        rw [if_neg hjH1, sAncestors_reindex C H_lin S_spec e he_topo j]
        exact Finset.mem_image_of_mem e hj

private lemma wireFanout_reindex' {s : ℕ} (C : AndXorCircuit K s) (e : Fin s ≃ Fin s)
    (he_topo : ∀ i j : Fin s, C.Lp i j ≠ 0 ∨ C.Rp i j ≠ 0 → (e j).val < (e i).val)
    (j : Fin s) :
    wireFanout (C.reindex e he_topo) j = wireFanout C (e.symm j) := by
  unfold wireFanout
  have hL : (Finset.univ.filter fun i : Fin s => (C.reindex e he_topo).Lp i j ≠ 0).card =
      (Finset.univ.filter fun i : Fin s => C.Lp i (e.symm j) ≠ 0).card :=
    Finset.card_bij (fun i _ => e.symm i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun i₁ _ i₂ _ h => e.symm.injective h)
      (fun i hi => ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [AndXorCircuit.reindex, Equiv.symm_apply_apply]
        exact (Finset.mem_filter.mp hi).2⟩, by simp⟩)
  have hR : (Finset.univ.filter fun i : Fin s => (C.reindex e he_topo).Rp i j ≠ 0).card =
      (Finset.univ.filter fun i : Fin s => C.Rp i (e.symm j) ≠ 0).card :=
    Finset.card_bij (fun i _ => e.symm i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun i₁ _ i₂ _ h => e.symm.injective h)
      (fun i hi => ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [AndXorCircuit.reindex, Equiv.symm_apply_apply]
        exact (Finset.mem_filter.mp hi).2⟩, by simp⟩)
  rw [hL, hR]; rfl

private lemma exists_linearize_prefix' [FiniteDimensional F2 K] {s : ℕ}
    (C : AndXorCircuit K s) :
    ∀ t : ℕ, t ≤ s →
      ∃ (W : Submodule F2 K) (A : Fin s → (W →ₗ[F2] F2)) (c : Fin s → F2),
        Module.finrank F2 K ≤ Module.finrank F2 W + t ∧
        ∀ j : Fin s, j.val < t → ∀ w : W, C.evalGate w.val j = A j w + c j := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨⊤, fun _ => 0, fun _ => 0, by simp, fun j hj => by omega⟩
  | succ t ih =>
    intro hts
    obtain ⟨W, A, c, hdim, haff⟩ := ih (by omega)
    let g : Fin s := ⟨t, hts⟩
    let Lg : W →ₗ[F2] F2 := (C.Lx g).comp W.subtype + ∑ j : Fin s, if j.val < t then C.Lp g j • A j else 0
    let cLg : F2 := C.Lc g + ∑ j : Fin s, if j.val < t then C.Lp g j * c j else 0
    let Rg : W →ₗ[F2] F2 := (C.Rx g).comp W.subtype + ∑ j : Fin s, if j.val < t then C.Rp g j • A j else 0
    let cRg : F2 := C.Rc g + ∑ j : Fin s, if j.val < t then C.Rp g j * c j else 0
    have hLg_eq : ∀ w : W, C.evalL w.val g = Lg w + cLg := fun w => by
      unfold AndXorCircuit.evalL; dsimp only [Lg, cLg]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sum_apply]
      have hsum : (∑ j : Fin s, C.Lp g j * C.evalGate w.val j) =
          (∑ j : Fin s, (if j.val < t then C.Lp g j • A j else 0) w) +
          (∑ j : Fin s, if j.val < t then C.Lp g j * c j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < t
        · rw [if_pos hj, if_pos hj, haff j hj w]; simp [mul_add]
        · rw [if_neg hj, if_neg hj, C.hLp g j (by show t ≤ j.val; omega), zero_mul]; simp
      rw [hsum]; ring
    have hRg_eq : ∀ w : W, C.evalR w.val g = Rg w + cRg := fun w => by
      unfold AndXorCircuit.evalR; dsimp only [Rg, cRg]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sum_apply]
      have hsum : (∑ j : Fin s, C.Rp g j * C.evalGate w.val j) =
          (∑ j : Fin s, (if j.val < t then C.Rp g j • A j else 0) w) +
          (∑ j : Fin s, if j.val < t then C.Rp g j * c j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < t
        · rw [if_pos hj, if_pos hj, haff j hj w]; simp [mul_add]
        · rw [if_neg hj, if_neg hj, C.hRp g j (by show t ≤ j.val; omega), zero_mul]; simp
      rw [hsum]; ring
    let W' : Submodule F2 K := (LinearMap.ker Lg).map W.subtype
    have hW'_le : W' ≤ W := by rintro _ ⟨w, _, rfl⟩; exact w.2
    let incl : W' →ₗ[F2] W := Submodule.inclusion hW'_le
    have hdimW' : Module.finrank F2 W ≤ Module.finrank F2 W' + 1 := by
      have hker := AndXorCircuit.finrank_ker_add_one_ge Lg
      have hmap : Module.finrank F2 W' = Module.finrank F2 (LinearMap.ker Lg) :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype W.injective_subtype (LinearMap.ker Lg))).symm
      omega
    let A' : Fin s → (W' →ₗ[F2] F2) := fun j =>
      if j = g then cLg • (Rg.comp incl) else (A j).comp incl
    let c' : Fin s → F2 := fun j => if j = g then cLg * cRg else c j
    refine ⟨W', A', c', by omega, fun j hj w' => ?_⟩
    by_cases hjg : j = g
    · subst hjg
      rw [AndXorCircuit.evalGate_eq]
      have hw_mem : incl w' ∈ LinearMap.ker Lg := by
        rcases Submodule.mem_map.mp w'.2 with ⟨w, hw, hw_eq⟩
        have : incl w' = w := Subtype.ext hw_eq.symm
        rwa [this]
      have hL0 : Lg (incl w') = 0 := LinearMap.mem_ker.mp hw_mem
      have hval : (incl w').val = w'.val := rfl
      rw [← hval, hLg_eq (incl w'), hRg_eq (incl w'), hL0, zero_add]
      dsimp only [A', c']; rw [if_pos rfl, if_pos rfl]
      simp [mul_add]
    · have hjlt : j.val < t := by
        have hne : j.val ≠ t := fun h => hjg (Fin.ext h)
        omega
      dsimp only [A', c']; rw [if_neg hjg, if_neg hjg]
      exact haff j hjlt (incl w')

private def xorRefList {U : Type*} [AddCommGroup U] [Module F2 U] {k : ℕ}
    (base : SharedRefFormula U k) : List (SharedRefFormula U k) → SharedRefFormula U k
  | [] => base
  | F :: Fs => SharedRefFormula.xor F (xorRefList base Fs)

private lemma xorRefList_evalRef {U : Type*} [AddCommGroup U] [Module F2 U] {k : ℕ}
    (g : Fin k → U → F2) (base : SharedRefFormula U k) (Fs : List (SharedRefFormula U k)) (x : U) :
    (xorRefList base Fs).evalRef g x = base.evalRef g x + (Fs.map fun F => F.evalRef g x).sum := by
  induction Fs with
  | nil => simp [xorRefList]
  | cons F Fs ih => simp only [xorRefList, SharedRefFormula.evalRef, List.map_cons, List.sum_cons, ih]; ring

private lemma xorRefList_andSize {U : Type*} [AddCommGroup U] [Module F2 U] {k : ℕ}
    (base : SharedRefFormula U k) (Fs : List (SharedRefFormula U k)) :
    (xorRefList base Fs).andSize = base.andSize + (Fs.map SharedRefFormula.andSize).sum := by
  induction Fs with
  | nil => simp [xorRefList]
  | cons F Fs ih => simp only [xorRefList, SharedRefFormula.andSize, List.map_cons, List.sum_cons, ih]; omega

private lemma xorRefList_refSupport {U : Type*} [AddCommGroup U] [Module F2 U] {k : ℕ}
    (base : SharedRefFormula U k) (Fs : List (SharedRefFormula U k)) (i : Fin k) :
    i ∈ refSupport (xorRefList base Fs) ↔ i ∈ refSupport base ∨ ∃ F ∈ Fs, i ∈ refSupport F := by
  induction Fs with
  | nil => simp [xorRefList]
  | cons F Fs ih =>
    simp only [xorRefList, refSupport, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
    tauto

/-- Restrict a `SharedRefFormula U k` whose `refSupport` lies in `{0, ..., m - 1}` down to
`SharedRefFormula U m` (preserving `andSize`, `evalRef`, and `refSupport.card`). -/
private def restrictRefFin {U : Type*} [AddCommGroup U] [Module F2 U] {k m : ℕ} :
    (F : SharedRefFormula U k) → (∀ i ∈ refSupport F, i.val < m) → SharedRefFormula U m
  | .aff L c, _ => .aff L c
  | .ref i, h => .ref ⟨i.val, h i (Finset.mem_singleton_self i)⟩
  | .xor A B, h => .xor
      (restrictRefFin A (fun i hi => h i (Finset.mem_union_left _ hi)))
      (restrictRefFin B (fun i hi => h i (Finset.mem_union_right _ hi)))
  | .mul A B, h => .mul
      (restrictRefFin A (fun i hi => h i (Finset.mem_union_left _ hi)))
      (restrictRefFin B (fun i hi => h i (Finset.mem_union_right _ hi)))

private lemma restrictRefFin_andSize {U : Type*} [AddCommGroup U] [Module F2 U] {k m : ℕ}
    (F : SharedRefFormula U k) (h : ∀ i ∈ refSupport F, i.val < m) :
    (restrictRefFin F h).andSize = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | ref _ => rfl
  | xor A B ihA ihB => simp [restrictRefFin, SharedRefFormula.andSize, ihA, ihB]
  | mul A B ihA ihB => simp [restrictRefFin, SharedRefFormula.andSize, ihA, ihB]

private lemma restrictRefFin_evalRef {U : Type*} [AddCommGroup U] [Module F2 U] {k m : ℕ}
    (g : Fin k → U → F2) (g' : Fin m → U → F2)
    (hmk : m ≤ k) (hagree : ∀ i : Fin m, g' i = g ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩)
    (F : SharedRefFormula U k) (h : ∀ i ∈ refSupport F, i.val < m) (x : U) :
    (restrictRefFin F h).evalRef g' x = F.evalRef g x := by
  induction F with
  | aff _ _ => rfl
  | ref i =>
    simp only [restrictRefFin, SharedRefFormula.evalRef, hagree]
  | xor A B ihA ihB =>
    simp only [restrictRefFin, SharedRefFormula.evalRef, ihA, ihB]
  | mul A B ihA ihB =>
    simp only [restrictRefFin, SharedRefFormula.evalRef, ihA, ihB]

private lemma restrictRefFin_refSupport_card {U : Type*} [AddCommGroup U] [Module F2 U] {k m : ℕ}
    (F : SharedRefFormula U k) (h : ∀ i ∈ refSupport F, i.val < m) :
    (refSupport (restrictRefFin F h)).card ≤ (refSupport F).card := by
  have hsub : (refSupport (restrictRefFin F h)).image (fun i : Fin m => i.val) ⊆
      (refSupport F).image (fun i : Fin k => i.val) := by
    induction F with
    | aff _ _ => simp [restrictRefFin, refSupport]
    | ref i => simp [restrictRefFin, refSupport]
    | xor A B ihA ihB =>
      simp only [restrictRefFin, refSupport, Finset.image_union]
      exact Finset.union_subset_union
        (ihA (fun i hi => h i (Finset.mem_union_left _ hi)))
        (ihB (fun i hi => h i (Finset.mem_union_right _ hi)))
    | mul A B ihA ihB =>
      simp only [restrictRefFin, refSupport, Finset.image_union]
      exact Finset.union_subset_union
        (ihA (fun i hi => h i (Finset.mem_union_left _ hi)))
        (ihB (fun i hi => h i (Finset.mem_union_right _ hi)))
  have h1 := Finset.card_image_of_injective (refSupport (restrictRefFin F h)) Fin.val_injective
  have h2 := Finset.card_image_of_injective (refSupport F) Fin.val_injective
  rw [← h1, ← h2]
  exact Finset.card_le_card hsub

/-- **Structural Extraction (`hybrid_decomp_to_kSharedGateDAG`):**
Linearizing `H_lin` on a subspace `W ≤ K` of codimension `≤ |H_lin|` turns any arbitrary-depth
`AndXorCircuit K s` with `IsHybridDecomp C H_lin S_spec` and `HasHybridArity C H_lin S_spec r` into
a `KSharedGateDAG W S_spec.card` of size `D.andSize ≤ s - |H_lin|`, exact arity `IsBoundedArityDAG D r`,
and identical evaluation `D.eval w = C.eval w.val`! -/
theorem hybrid_decomp_to_kSharedGateDAG [FiniteDimensional F2 K] {s r : ℕ}
    (C : AndXorCircuit K s) {H_lin S_spec : Finset (Fin s)}
    (hHyb : IsHybridDecomp C H_lin S_spec)
    (hAr : HasHybridArity C H_lin S_spec r) :
    ∃ (W : Submodule F2 K) (D : KSharedGateDAG W S_spec.card),
      Module.finrank F2 K ≤ Module.finrank F2 W + H_lin.card ∧
      D.andSize ≤ s - H_lin.card ∧
      IsBoundedArityDAG D r ∧
      ∀ w : W, D.eval w = C.eval w.val := by
  classical
  obtain ⟨e, he_topo, he_mem⟩ := C.exists_reindex_downwardClosed H_lin hHyb.1
  let C1 : AndXorCircuit K s := C.reindex e he_topo
  let H1 : Finset (Fin s) := H_lin.image e
  let S1 : Finset (Fin s) := S_spec.image e
  set h := H_lin.card
  set k := S_spec.card
  have hh_le_s : h ≤ s := le_trans (Finset.card_le_univ H_lin) (by simp)
  have hH1_iff : ∀ g : Fin s, g ∈ H1 ↔ g.val < h := fun g => by
    constructor
    · intro hg
      rcases Finset.mem_image.mp hg with ⟨a, ha, rfl⟩
      exact (he_mem a).mpr ha
    · intro hlt
      have ha : e.symm g ∈ H_lin := (he_mem (e.symm g)).mp (by simpa using hlt)
      exact Finset.mem_image.mpr ⟨e.symm g, ha, e.apply_symm_apply g⟩
  have hS1_card : S1.card = k := Finset.card_image_of_injective S_spec e.injective
  have hdisj1 : Disjoint H1 S1 := by
    rw [Finset.disjoint_left]
    intro x hxH hxS
    rcases Finset.mem_image.mp hxH with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hxS with ⟨b, hb, hba⟩
    exact Finset.disjoint_left.mp hHyb.2.1 ha (e.injective hba ▸ hb)
  have hS1_ge_h : ∀ g ∈ S1, h ≤ g.val := fun g hg => by
    by_contra hlt; exact Finset.disjoint_left.mp hdisj1 ((hH1_iff g).mpr (by omega)) hg
  have hfan_le1 : ∀ g : Fin s, h ≤ g.val → g ∉ S1 → wireFanout C1 g ≤ 1 := by
    intro g hgh hgS
    rw [wireFanout_reindex' C e he_topo g]
    have hnotH : e.symm g ∉ H_lin := fun hm => by
      have := (he_mem (e.symm g)).mpr hm; rw [e.apply_symm_apply] at this; omega
    have hnotS : e.symm g ∉ S_spec := fun hm => hgS (Finset.mem_image.mpr ⟨e.symm g, hm, e.apply_symm_apply g⟩)
    exact hHyb.2.2 (e.symm g) hnotH hnotS
  -- Enumerate `S1` in strictly increasing order `idx : Fin k ↪o Fin s`!
  let eS : Fin k ≃o S1 := (S1.orderIsoOfFin hS1_card)
  let idx : Fin k → Fin s := fun i => (eS i).val
  have hidx_mem : ∀ i : Fin k, idx i ∈ S1 := fun i => (eS i).2
  have hidx_strict : StrictMono idx := fun i j hij => eS.strictMono hij
  have hidx_inj : Function.Injective idx := hidx_strict.injective
  have hidx_iff : ∀ g : Fin s, g ∈ S1 ↔ ∃ i : Fin k, idx i = g := fun g =>
    ⟨fun hg => ⟨eS.symm ⟨g, hg⟩, congrArg Subtype.val (eS.apply_symm_apply ⟨g, hg⟩)⟩,
     fun ⟨i, hi⟩ => hi ▸ hidx_mem i⟩
  let findS : Fin s → Option (Fin k) := fun g =>
    if hg : g ∈ S1 then some (eS.symm ⟨g, hg⟩) else none
  have hfindS_some : ∀ g : Fin s, ∀ i : Fin k, findS g = some i ↔ idx i = g := fun g i => by
    dsimp only [findS]
    split_ifs with hg
    · simp only [Option.some.injEq]
      constructor
      · intro h1; subst h1; exact congrArg Subtype.val (eS.apply_symm_apply ⟨g, hg⟩)
      · intro h1; apply eS.injective; exact Subtype.ext (by rw [eS.apply_symm_apply]; exact h1.symm)
    · simp only [false_iff]
      intro h1; exact hg (h1 ▸ hidx_mem i)
  -- Linearize the prefix `{0, ..., h - 1}` of `C1` on `W ≤ K` of codimension `≤ h`!
  obtain ⟨W, A, c, hdim, haff⟩ := exists_linearize_prefix' C1 h hh_le_s
  -- Unfold every gate `g < s` into a `SharedRefFormula W k` (stopping at `S1` via `.ref`!)
  let buildRef : ℕ → SharedRefFormula W k :=
    WellFounded.fix Nat.lt_wfRel.wf fun g rec =>
      if hg : g < s then
        if hgh : g < h then
          SharedRefFormula.aff (A ⟨g, hg⟩) (c ⟨g, hg⟩)
        else
          let gn : Fin s := ⟨g, hg⟩
          let Llist : List (SharedRefFormula W k) :=
            (List.finRange s).filterMap fun j =>
              if hj : j.val < g ∧ C1.Lp gn j ≠ 0 then
                match findS j with
                | some i => some (SharedRefFormula.ref i)
                | none => some (rec j.val hj.1)
              else none
          let Rlist : List (SharedRefFormula W k) :=
            (List.finRange s).filterMap fun j =>
              if hj : j.val < g ∧ C1.Rp gn j ≠ 0 then
                match findS j with
                | some i => some (SharedRefFormula.ref i)
                | none => some (rec j.val hj.1)
              else none
          SharedRefFormula.mul
            (xorRefList (SharedRefFormula.aff ((C1.Lx gn).comp W.subtype) (C1.Lc gn)) Llist)
            (xorRefList (SharedRefFormula.aff ((C1.Rx gn).comp W.subtype) (C1.Rc gn)) Rlist)
      else SharedRefFormula.aff 0 0
  have hbuild_lt : ∀ (g : ℕ) (hg : g < s) (hgh : g < h),
      buildRef g = SharedRefFormula.aff (A ⟨g, hg⟩) (c ⟨g, hg⟩) := fun g hg hgh => by
    dsimp only [buildRef]; rw [WellFounded.fix_eq, dif_pos hg, dif_pos hgh]
  have hbuild_ge : ∀ (g : ℕ) (hg : g < s) (hgh : ¬ g < h),
      buildRef g = SharedRefFormula.mul
        (xorRefList (SharedRefFormula.aff ((C1.Lx ⟨g, hg⟩).comp W.subtype) (C1.Lc ⟨g, hg⟩))
          ((List.finRange s).filterMap fun j =>
            if j.val < g ∧ C1.Lp ⟨g, hg⟩ j ≠ 0 then
              match findS j with
              | some i => some (SharedRefFormula.ref i)
              | none => some (buildRef j.val)
            else none))
        (xorRefList (SharedRefFormula.aff ((C1.Rx ⟨g, hg⟩).comp W.subtype) (C1.Rc ⟨g, hg⟩))
          ((List.finRange s).filterMap fun j =>
            if j.val < g ∧ C1.Rp ⟨g, hg⟩ j ≠ 0 then
              match findS j with
              | some i => some (SharedRefFormula.ref i)
              | none => some (buildRef j.val)
            else none)) := fun g hg hgh => by
    dsimp only [buildRef]; rw [WellFounded.fix_eq, dif_pos hg, dif_neg hgh]; congr 1
  -- Support containment: `i ∈ refSupport (buildRef g.val) → idx i ∈ sAncestors C1 H1 S1 g`!
  have hsupp_sub : ∀ (m : ℕ) (hm : m < s) (i : Fin k),
      i ∈ refSupport (buildRef m) → idx i ∈ sAncestors C1 H1 S1 ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm i hi
      by_cases hmh : m < h
      · rw [hbuild_lt m hm hmh] at hi; simp [refSupport] at hi
      · rw [hbuild_ge m hm hmh, refSupport, Finset.mem_union,
            xorRefList_refSupport, xorRefList_refSupport] at hi
        simp only [refSupport, Finset.notMem_empty, false_or] at hi
        rw [sAncestors_eq, Finset.mem_biUnion]
        rcases hi with ⟨F, hF, hiF⟩ | ⟨F, hF, hiF⟩
        · rcases List.mem_filterMap.mp hF with ⟨j, _, hopt⟩
          by_cases hcond : j.val < m ∧ C1.Lp ⟨m, hm⟩ j ≠ 0
          · rw [if_pos hcond] at hopt
            refine ⟨j, Finset.mem_univ j, ?_⟩
            rw [if_pos (Or.inl hcond.2)]
            cases hfj : findS j with
            | some i' =>
              rw [hfj] at hopt
              have hF_eq : SharedRefFormula.ref i' = F := Option.some.inj hopt
              rw [← hF_eq, refSupport, Finset.mem_singleton] at hiF
              rw [hiF]
              have hj_eq : idx i' = j := (hfindS_some j i').mp hfj
              rw [if_pos (hj_eq ▸ hidx_mem i'), Finset.mem_singleton, hj_eq]
            | none =>
              rw [hfj] at hopt
              have hF_eq : buildRef j.val = F := Option.some.inj hopt
              rw [← hF_eq] at hiF
              have hjnotS : j ∉ S1 := fun hmS => by
                rcases (hidx_iff j).mp hmS with ⟨i', hi'⟩
                have h1 := (hfindS_some j i').mpr hi'
                rw [hfj] at h1; cases h1
              rw [if_neg hjnotS]
              by_cases hjH : j ∈ H1
              · have hlt : j.val < h := (hH1_iff j).mp hjH
                rw [hbuild_lt j.val j.isLt hlt] at hiF; simp [refSupport] at hiF
              · rw [if_neg hjH]
                exact ih j.val hcond.1 j.isLt i hiF
          · rw [if_neg hcond] at hopt; cases hopt
        · rcases List.mem_filterMap.mp hF with ⟨j, _, hopt⟩
          by_cases hcond : j.val < m ∧ C1.Rp ⟨m, hm⟩ j ≠ 0
          · rw [if_pos hcond] at hopt
            refine ⟨j, Finset.mem_univ j, ?_⟩
            rw [if_pos (Or.inr hcond.2)]
            cases hfj : findS j with
            | some i' =>
              rw [hfj] at hopt
              have hF_eq : SharedRefFormula.ref i' = F := Option.some.inj hopt
              rw [← hF_eq, refSupport, Finset.mem_singleton] at hiF
              rw [hiF]
              have hj_eq : idx i' = j := (hfindS_some j i').mp hfj
              rw [if_pos (hj_eq ▸ hidx_mem i'), Finset.mem_singleton, hj_eq]
            | none =>
              rw [hfj] at hopt
              have hF_eq : buildRef j.val = F := Option.some.inj hopt
              rw [← hF_eq] at hiF
              have hjnotS : j ∉ S1 := fun hmS => by
                rcases (hidx_iff j).mp hmS with ⟨i', hi'⟩
                have h1 := (hfindS_some j i').mpr hi'
                rw [hfj] at h1; cases h1
              rw [if_neg hjnotS]
              by_cases hjH : j ∈ H1
              · have hlt : j.val < h := (hH1_iff j).mp hjH
                rw [hbuild_lt j.val j.isLt hlt] at hiF; simp [refSupport] at hiF
              · rw [if_neg hjH]
                exact ih j.val hcond.1 j.isLt i hiF
          · rw [if_neg hcond] at hopt; cases hopt
  -- Topological support bound: `i ∈ refSupport (buildRef m) → (idx i).val < m`!
  have hsupp_lt : ∀ (m : ℕ) (hm : m < s) (i : Fin k),
      i ∈ refSupport (buildRef m) → (idx i).val < m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm i hi
      by_cases hmh : m < h
      · rw [hbuild_lt m hm hmh] at hi; simp [refSupport] at hi
      · rw [hbuild_ge m hm hmh, refSupport, Finset.mem_union,
            xorRefList_refSupport, xorRefList_refSupport] at hi
        simp only [refSupport, Finset.notMem_empty, false_or] at hi
        rcases hi with ⟨F, hF, hiF⟩ | ⟨F, hF, hiF⟩
        · rcases List.mem_filterMap.mp hF with ⟨j, _, hopt⟩
          by_cases hcond : j.val < m ∧ C1.Lp ⟨m, hm⟩ j ≠ 0
          · rw [if_pos hcond] at hopt
            cases hfj : findS j with
            | some i' =>
              rw [hfj] at hopt
              have hF_eq : SharedRefFormula.ref i' = F := Option.some.inj hopt
              rw [← hF_eq, refSupport, Finset.mem_singleton] at hiF
              rw [hiF, (hfindS_some j i').mp hfj]; exact hcond.1
            | none =>
              rw [hfj] at hopt
              have hF_eq : buildRef j.val = F := Option.some.inj hopt
              rw [← hF_eq] at hiF
              exact lt_trans (ih j.val hcond.1 j.isLt i hiF) hcond.1
          · rw [if_neg hcond] at hopt; cases hopt
        · rcases List.mem_filterMap.mp hF with ⟨j, _, hopt⟩
          by_cases hcond : j.val < m ∧ C1.Rp ⟨m, hm⟩ j ≠ 0
          · rw [if_pos hcond] at hopt
            cases hfj : findS j with
            | some i' =>
              rw [hfj] at hopt
              have hF_eq : SharedRefFormula.ref i' = F := Option.some.inj hopt
              rw [← hF_eq, refSupport, Finset.mem_singleton] at hiF
              rw [hiF, (hfindS_some j i').mp hfj]; exact hcond.1
            | none =>
              rw [hfj] at hopt
              have hF_eq : buildRef j.val = F := Option.some.inj hopt
              rw [← hF_eq] at hiF
              exact lt_trans (ih j.val hcond.1 j.isLt i hiF) hcond.1
          · rw [if_neg hcond] at hopt; cases hopt
  -- Output formula `F_out : SharedRefFormula W k`!
  let F_out : SharedRefFormula W k :=
    xorRefList (SharedRefFormula.aff (C1.Ox.comp W.subtype) C1.Oc)
      ((List.finRange s).filterMap fun j =>
        if C1.Op j ≠ 0 then
          match findS j with
          | some i => some (SharedRefFormula.ref i)
          | none => some (buildRef j.val)
        else none)
  -- Construct `D : KSharedGateDAG W k`!
  have hshared_lt : ∀ j : Fin k, ∀ i ∈ refSupport (buildRef (idx j).val), i.val < j.val := by
    intro j i hi
    have hlt := hsupp_lt (idx j).val (idx j).isLt i hi
    have hij : i < j := by
      by_contra hge
      have hle : idx j ≤ idx i := hidx_strict.monotone (not_lt.mp hge)
      exact not_le_of_gt hlt hle
    exact hij
  let D : KSharedGateDAG W k :=
    { shared := fun j => restrictRefFin (buildRef (idx j).val) (hshared_lt j)
      out := F_out }
  -- Helper lemmas for filterMap sums!
  have hfilterMap_sum_f2 : ∀ (P : Fin s → Prop) [DecidablePred P] (F : Fin s → SharedRefFormula W k)
      (g : Fin k → W → F2) (w : W),
      (((List.finRange s).filterMap fun j => if P j then some (F j) else none).map
        fun G => G.evalRef g w).sum =
      ∑ j : Fin s, if P j then (F j).evalRef g w else 0 := by
    intro P _ F g w
    have hlist : ∀ l : List (Fin s),
        ((l.filterMap fun j => if P j then some (F j) else none).map fun G => G.evalRef g w).sum =
        (l.map fun j => if P j then (F j).evalRef g w else 0).sum := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => by_cases ha : P a <;> simp [ha, ih]
    rw [hlist, ← Fin.sum_univ_def]
  have hfilterMap_sum_nat : ∀ (P : Fin s → Prop) [DecidablePred P] (F : Fin s → SharedRefFormula W k),
      (((List.finRange s).filterMap fun j => if P j then some (F j) else none).map
        SharedRefFormula.andSize).sum =
      ∑ j : Fin s, if P j then (F j).andSize else 0 := by
    intro P _ F
    have hlist : ∀ l : List (Fin s),
        ((l.filterMap fun j => if P j then some (F j) else none).map SharedRefFormula.andSize).sum =
        (l.map fun j => if P j then (F j).andSize else 0).sum := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => by_cases ha : P a <;> simp [ha, ih]
    rw [hlist, ← Fin.sum_univ_def]
  -- Semantic agreement: `buildRef m` evaluated with `g := fun i w => C1.evalGate w.val (idx i)` equals `C1.evalGate`!
  let gTrue : Fin k → W → F2 := fun i w => C1.evalGate w.val (idx i)
  have hbuild_eval : ∀ (m : ℕ) (hm : m < s) (w : W),
      (buildRef m).evalRef gTrue w = C1.evalGate w.val ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm w
      by_cases hmh : m < h
      · rw [hbuild_lt m hm hmh, SharedRefFormula.evalRef, haff ⟨m, hm⟩ hmh w]
      · let itemF : Fin s → SharedRefFormula W k := fun j =>
          match findS j with
          | some i => SharedRefFormula.ref i
          | none => buildRef j.val
        have hitem_eval : ∀ (j : Fin s), j.val < m → (itemF j).evalRef gTrue w = C1.evalGate w.val j := by
          intro j hjlt
          dsimp only [itemF]
          cases hfj : findS j with
          | some i =>
            simp only [SharedRefFormula.evalRef, gTrue]
            rw [(hfindS_some j i).mp hfj]
          | none => exact ih j.val hjlt j.isLt w
        have hrewL : ((List.finRange s).filterMap fun j =>
              if j.val < m ∧ C1.Lp ⟨m, hm⟩ j ≠ 0 then
                match findS j with
                | some i => some (SharedRefFormula.ref i)
                | none => some (buildRef j.val)
              else none) =
            (List.finRange s).filterMap fun j =>
              if j.val < m ∧ C1.Lp ⟨m, hm⟩ j ≠ 0 then some (itemF j) else none := by
          congr 1; funext j; split_ifs <;> cases hfj : findS j <;> simp [itemF, hfj]
        have hrewR : ((List.finRange s).filterMap fun j =>
              if j.val < m ∧ C1.Rp ⟨m, hm⟩ j ≠ 0 then
                match findS j with
                | some i => some (SharedRefFormula.ref i)
                | none => some (buildRef j.val)
              else none) =
            (List.finRange s).filterMap fun j =>
              if j.val < m ∧ C1.Rp ⟨m, hm⟩ j ≠ 0 then some (itemF j) else none := by
          congr 1; funext j; split_ifs <;> cases hfj : findS j <;> simp [itemF, hfj]
        rw [hbuild_ge m hm hmh, SharedRefFormula.evalRef, hrewL, hrewR]
        dsimp only
        rw [xorRefList_evalRef, xorRefList_evalRef, SharedRefFormula.evalRef, SharedRefFormula.evalRef,
          hfilterMap_sum_f2 _ itemF gTrue w, hfilterMap_sum_f2 _ itemF gTrue w,
          AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
        have hLsum : (∑ j : Fin s, if j.val < m ∧ C1.Lp ⟨m, hm⟩ j ≠ 0 then (itemF j).evalRef gTrue w else 0) =
            ∑ j : Fin s, C1.Lp ⟨m, hm⟩ j * C1.evalGate w.val j :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hcond : j.val < m ∧ C1.Lp ⟨m, hm⟩ j ≠ 0
            · rw [if_pos hcond, hitem_eval j hcond.1,
                (f2_eq_zero_or_one (C1.Lp ⟨m, hm⟩ j)).resolve_left hcond.2, one_mul]
            · rw [if_neg hcond]
              by_cases hjlt : j.val < m
              · have h0 : C1.Lp ⟨m, hm⟩ j = 0 := by by_contra hne; exact hcond ⟨hjlt, hne⟩
                rw [h0, zero_mul]
              · rw [C1.hLp ⟨m, hm⟩ j (by show m ≤ j.val; omega), zero_mul]
        have hRsum : (∑ j : Fin s, if j.val < m ∧ C1.Rp ⟨m, hm⟩ j ≠ 0 then (itemF j).evalRef gTrue w else 0) =
            ∑ j : Fin s, C1.Rp ⟨m, hm⟩ j * C1.evalGate w.val j :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hcond : j.val < m ∧ C1.Rp ⟨m, hm⟩ j ≠ 0
            · rw [if_pos hcond, hitem_eval j hcond.1,
                (f2_eq_zero_or_one (C1.Rp ⟨m, hm⟩ j)).resolve_left hcond.2, one_mul]
            · rw [if_neg hcond]
              by_cases hjlt : j.val < m
              · have h0 : C1.Rp ⟨m, hm⟩ j = 0 := by by_contra hne; exact hcond ⟨hjlt, hne⟩
                rw [h0, zero_mul]
              · rw [C1.hRp ⟨m, hm⟩ j (by show m ≤ j.val; omega), zero_mul]
        rw [hLsum, hRsum]; simp only [LinearMap.comp_apply, Submodule.coe_subtype]; ring
  -- Hence `D.evalGate i = gTrue i` for all `i : Fin k`!
  have hD_gate : ∀ (i : Fin k), D.evalGate i = gTrue i := by
    have hnat : ∀ (m : ℕ) (hm : m < k), D.evalGate ⟨m, hm⟩ = gTrue ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm
        funext w
        rw [KSharedGateDAG.evalGate_eq D ⟨m, hm⟩]
        change (restrictRefFin (buildRef (idx ⟨m, hm⟩).val) (hshared_lt ⟨m, hm⟩)).evalRef
          (fun i : Fin m => D.evalGate ⟨i.val, lt_trans i.isLt hm⟩) w = gTrue ⟨m, hm⟩ w
        rw [restrictRefFin_evalRef gTrue _ (le_of_lt hm) (fun i => ih i.val i.isLt (lt_trans i.isLt hm))]
        exact hbuild_eval (idx ⟨m, hm⟩).val (idx ⟨m, hm⟩).isLt w
    intro i; exact hnat i.val i.isLt
  have hD_eval : ∀ w : W, D.eval w = C.eval w.val := fun w => by
    rw [← C.reindex_eval e he_topo w.val]
    change F_out.evalRef D.evalGate w = C1.eval w.val
    have hg : D.evalGate = gTrue := funext hD_gate
    rw [hg]
    let itemF : Fin s → SharedRefFormula W k := fun j =>
      match findS j with
      | some i => SharedRefFormula.ref i
      | none => buildRef j.val
    have hrewO : ((List.finRange s).filterMap fun j =>
          if C1.Op j ≠ 0 then
            match findS j with
            | some i => some (SharedRefFormula.ref i)
            | none => some (buildRef j.val)
          else none) =
        (List.finRange s).filterMap fun j =>
          if C1.Op j ≠ 0 then some (itemF j) else none := by
      congr 1; funext j; split_ifs <;> cases hfj : findS j <;> simp [itemF, hfj]
    dsimp only [F_out]
    rw [hrewO, xorRefList_evalRef, SharedRefFormula.evalRef,
      hfilterMap_sum_f2 _ itemF gTrue w, AndXorCircuit.eval]
    have hOsum : (∑ j : Fin s, if C1.Op j ≠ 0 then (itemF j).evalRef gTrue w else 0) =
        ∑ j : Fin s, C1.Op j * C1.evalGate w.val j :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hj : C1.Op j ≠ 0
        · rw [if_pos hj, (f2_eq_zero_or_one (C1.Op j)).resolve_left hj, one_mul]
          dsimp only [itemF]
          cases hfj : findS j with
          | some i =>
            simp only [SharedRefFormula.evalRef, gTrue]
            rw [(hfindS_some j i).mp hfj]
          | none => exact hbuild_eval j.val j.isLt w
        · push Not at hj; rw [if_neg (not_not.mpr hj), hj, zero_mul]
    rw [hOsum]; simp only [LinearMap.comp_apply, Submodule.coe_subtype]; ring
  -- 5-line fan-out sum cancellation proving `D.andSize ≤ s - h`!
  let aSize : Fin s → ℕ := fun g => (buildRef g.val).andSize
  let uSize : Fin s → ℕ := fun g => if g ∈ S1 then 0 else aSize g
  have ha_lt : ∀ g : Fin s, g.val < h → aSize g = 0 := fun g hg => by
    dsimp only [aSize]; rw [hbuild_lt g.val g.isLt hg]; rfl
  have hu_lt : ∀ g : Fin s, g.val < h → uSize g = 0 := fun g hg => by
    dsimp only [uSize]; rw [ha_lt g hg]; split_ifs <;> rfl
  let itemF : Fin s → SharedRefFormula W k := fun j =>
    match findS j with
    | some i => SharedRefFormula.ref i
    | none => buildRef j.val
  have hitem_size : ∀ j : Fin s, (itemF j).andSize = uSize j := fun j => by
    dsimp only [itemF, uSize, aSize]
    cases hfj : findS j with
    | some i =>
      have hjS : j ∈ S1 := (hfindS_some j i).mp hfj ▸ hidx_mem i
      rw [if_pos hjS]; rfl
    | none =>
      have hjnotS : j ∉ S1 := fun hmS => by
        rcases (hidx_iff j).mp hmS with ⟨i, hi⟩
        have h1 := (hfindS_some j i).mpr hi
        rw [hfj] at h1; cases h1
      rw [if_neg hjnotS]
  have ha_ge : ∀ g : Fin s, ¬ g.val < h →
      aSize g = 1 + (∑ j : Fin s, if C1.Lp g j ≠ 0 then uSize j else 0) +
        (∑ j : Fin s, if C1.Rp g j ≠ 0 then uSize j else 0) := fun g hg => by
    dsimp only [aSize]
    have hrewL : ((List.finRange s).filterMap fun j =>
          if j.val < g.val ∧ C1.Lp g j ≠ 0 then
            match findS j with
            | some i => some (SharedRefFormula.ref i)
            | none => some (buildRef j.val)
          else none) =
        (List.finRange s).filterMap fun j =>
          if j.val < g.val ∧ C1.Lp g j ≠ 0 then some (itemF j) else none := by
      congr 1; funext j; split_ifs <;> cases hfj : findS j <;> simp [itemF, hfj]
    have hrewR : ((List.finRange s).filterMap fun j =>
          if j.val < g.val ∧ C1.Rp g j ≠ 0 then
            match findS j with
            | some i => some (SharedRefFormula.ref i)
            | none => some (buildRef j.val)
          else none) =
        (List.finRange s).filterMap fun j =>
          if j.val < g.val ∧ C1.Rp g j ≠ 0 then some (itemF j) else none := by
      congr 1; funext j; split_ifs <;> cases hfj : findS j <;> simp [itemF, hfj]
    rw [hbuild_ge g.val g.isLt hg, SharedRefFormula.andSize, hrewL, hrewR,
      xorRefList_andSize, xorRefList_andSize, SharedRefFormula.andSize, SharedRefFormula.andSize,
      zero_add, zero_add, hfilterMap_sum_nat _ itemF, hfilterMap_sum_nat _ itemF]
    have hL : (∑ j : Fin s, if j.val < g.val ∧ C1.Lp g j ≠ 0 then (itemF j).andSize else 0) =
        ∑ j : Fin s, if C1.Lp g j ≠ 0 then uSize j else 0 :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hLne : C1.Lp g j ≠ 0
        · have hjg : j.val < g.val := by by_contra hle; exact hLne (C1.hLp g j (by omega))
          rw [if_pos ⟨hjg, hLne⟩, if_pos hLne, hitem_size j]
        · rw [if_neg (fun h => hLne h.2), if_neg hLne]
    have hR : (∑ j : Fin s, if j.val < g.val ∧ C1.Rp g j ≠ 0 then (itemF j).andSize else 0) =
        ∑ j : Fin s, if C1.Rp g j ≠ 0 then uSize j else 0 :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hRne : C1.Rp g j ≠ 0
        · have hjg : j.val < g.val := by by_contra hle; exact hRne (C1.hRp g j (by omega))
          rw [if_pos ⟨hjg, hRne⟩, if_pos hRne, hitem_size j]
        · rw [if_neg (fun h => hRne h.2), if_neg hRne]
    rw [hL, hR]; omega
  have hFout_size : F_out.andSize = ∑ j : Fin s, if C1.Op j ≠ 0 then uSize j else 0 := by
    have hrewO : ((List.finRange s).filterMap fun j =>
          if C1.Op j ≠ 0 then
            match findS j with
            | some i => some (SharedRefFormula.ref i)
            | none => some (buildRef j.val)
          else none) =
        (List.finRange s).filterMap fun j =>
          if C1.Op j ≠ 0 then some (itemF j) else none := by
      congr 1; funext j; split_ifs <;> cases hfj : findS j <;> simp [itemF, hfj]
    dsimp only [F_out]
    rw [hrewO, xorRefList_andSize, SharedRefFormula.andSize, zero_add, hfilterMap_sum_nat _ itemF]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hitem_size]
  let hiSet : Finset (Fin s) := Finset.univ.filter fun g : Fin s => ¬ g.val < h
  have hhi_card : hiSet.card = s - h := by
    have hbij : hiSet.card = (Finset.Ico h s).card :=
      Finset.card_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega, j.isLt⟩)
        (fun j₁ _ j₂ _ hEq => Fin.ext hEq)
        (fun m hm => ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  have hsum_hi : (∑ g ∈ hiSet, aSize g) = ∑ g : Fin s, aSize g := by
    refine Finset.sum_subset (Finset.subset_univ hiSet) fun g _ hg => ?_
    have hglt : g.val < h := by
      by_contra hge; exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    exact ha_lt g hglt
  have hsum_balance : F_out.andSize + (∑ g : Fin s, aSize g) ≤
      (s - h) + ∑ j : Fin s, wireFanout C1 j * uSize j := by
    have h1 : (∑ g ∈ hiSet, aSize g) =
        (s - h) + (∑ g ∈ hiSet, ∑ j : Fin s, if C1.Lp g j ≠ 0 then uSize j else 0) +
          (∑ g ∈ hiSet, ∑ j : Fin s, if C1.Rp g j ≠ 0 then uSize j else 0) := by
      rw [Finset.sum_congr rfl fun g hg => ha_ge g (Finset.mem_filter.mp hg).2,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hhi_card]
    rw [← hsum_hi, h1]
    have hL_le : (∑ g ∈ hiSet, ∑ j : Fin s, if C1.Lp g j ≠ 0 then uSize j else 0) ≤
        ∑ j : Fin s, (Finset.univ.filter fun g : Fin s => C1.Lp g j ≠ 0).card * uSize j := by
      calc (∑ g ∈ hiSet, ∑ j : Fin s, if C1.Lp g j ≠ 0 then uSize j else 0)
          ≤ ∑ g : Fin s, ∑ j : Fin s, if C1.Lp g j ≠ 0 then uSize j else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ j : Fin s, ∑ g : Fin s, if C1.Lp g j ≠ 0 then uSize j else 0 := Finset.sum_comm
        _ = ∑ j : Fin s, (Finset.univ.filter fun g : Fin s => C1.Lp g j ≠ 0).card * uSize j :=
            Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hR_le : (∑ g ∈ hiSet, ∑ j : Fin s, if C1.Rp g j ≠ 0 then uSize j else 0) ≤
        ∑ j : Fin s, (Finset.univ.filter fun g : Fin s => C1.Rp g j ≠ 0).card * uSize j := by
      calc (∑ g ∈ hiSet, ∑ j : Fin s, if C1.Rp g j ≠ 0 then uSize j else 0)
          ≤ ∑ g : Fin s, ∑ j : Fin s, if C1.Rp g j ≠ 0 then uSize j else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ j : Fin s, ∑ g : Fin s, if C1.Rp g j ≠ 0 then uSize j else 0 := Finset.sum_comm
        _ = ∑ j : Fin s, (Finset.univ.filter fun g : Fin s => C1.Rp g j ≠ 0).card * uSize j :=
            Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hO_eq : F_out.andSize = ∑ j : Fin s, (if C1.Op j ≠ 0 then 1 else 0) * uSize j := by
      rw [hFout_size]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hfan_sum : (∑ j : Fin s, wireFanout C1 j * uSize j) =
        (∑ j : Fin s, (Finset.univ.filter fun g : Fin s => C1.Lp g j ≠ 0).card * uSize j) +
        (∑ j : Fin s, (Finset.univ.filter fun g : Fin s => C1.Rp g j ≠ 0).card * uSize j) +
        (∑ j : Fin s, (if C1.Op j ≠ 0 then 1 else 0) * uSize j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by unfold wireFanout; ring
    omega
  have hfan_ub : (∑ j : Fin s, wireFanout C1 j * uSize j) ≤ ∑ j : Fin s, uSize j :=
    Finset.sum_le_sum fun j _ => by
      by_cases hjlt : j.val < h
      · rw [hu_lt j hjlt, mul_zero]
      · by_cases hjS : j ∈ S1
        · dsimp only [uSize]; rw [if_pos hjS, mul_zero]
        · have h1 := hfan_le1 j (by omega) hjS
          calc wireFanout C1 j * uSize j ≤ 1 * uSize j := Nat.mul_le_mul_right _ h1
            _ = uSize j := one_mul _
  have hsplit_a : (∑ g : Fin s, aSize g) = (∑ g ∈ S1, aSize g) + (∑ g : Fin s, uSize g) := by
    have h1 : ∀ g : Fin s, aSize g = (if g ∈ S1 then aSize g else 0) + uSize g := fun g => by
      dsimp only [uSize]; split_ifs <;> omega
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin s)).filter (· ∈ S1) = S1 := by ext g; simp
    rw [hfilt]
  have hD_size_eq : D.andSize = (∑ g ∈ S1, aSize g) + F_out.andSize := by
    unfold KSharedGateDAG.andSize; dsimp only [D]
    congr 1
    calc (∑ j : Fin k, (restrictRefFin (buildRef (idx j).val) (hshared_lt j)).andSize)
        = ∑ j : Fin k, aSize (idx j) :=
          Finset.sum_congr rfl fun j _ => restrictRefFin_andSize _ _
      _ = ∑ g ∈ S1, aSize g := by
          refine Finset.sum_bij (fun j _ => idx j) (fun j _ => hidx_mem j)
            (fun _ _ _ _ h => hidx_inj h)
            (fun g hg => by rcases (hidx_iff g).mp hg with ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ j, rfl⟩)
            (fun _ _ => rfl)
  have hD_size_le : D.andSize ≤ s - h := by omega
  -- Bounded arity `IsBoundedArityDAG D r`!
  have hD_ar : IsBoundedArityDAG D r := by
    refine ⟨fun j _ => ?_, fun _ => ?_⟩
    · have h1 := restrictRefFin_refSupport_card (buildRef (idx j).val) (hshared_lt j)
      have hsub : (refSupport (buildRef (idx j).val)).image idx ⊆ sAncestors C1 H1 S1 (idx j) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact hsupp_sub (idx j).val (idx j).isLt i hi
      have h2 : (refSupport (buildRef (idx j).val)).card ≤ (sAncestors C1 H1 S1 (idx j)).card := by
        rw [← Finset.card_image_of_injective _ hidx_inj]
        exact Finset.card_le_card hsub
      have h3 : (sAncestors C1 H1 S1 (idx j)).card = (sAncestors C H_lin S_spec (e.symm (idx j))).card := by
        have hre := sAncestors_reindex C H_lin S_spec e he_topo (e.symm (idx j))
        rw [e.apply_symm_apply] at hre
        change (sAncestors C1 H1 S1 (idx j)).card = _
        rw [hre, Finset.card_image_of_injective _ e.injective]
      have hmemS : e.symm (idx j) ∈ S_spec := by
        rcases Finset.mem_image.mp (hidx_mem j) with ⟨a, ha, hae⟩
        rwa [← hae, e.symm_apply_apply]
      exact le_trans h1 (le_trans h2 (by rw [h3]; exact hAr.1 _ hmemS))
    · have hsub : (refSupport F_out).image idx ⊆ outSAncestors C1 H1 S1 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        dsimp only [F_out] at hi
        rw [xorRefList_refSupport] at hi
        simp only [refSupport, Finset.notMem_empty, false_or] at hi
        rcases hi with ⟨F, hF, hiF⟩
        rcases List.mem_filterMap.mp hF with ⟨j, _, hopt⟩
        unfold outSAncestors; rw [Finset.mem_biUnion]
        by_cases hOp : C1.Op j ≠ 0
        · rw [if_pos hOp] at hopt
          refine ⟨j, Finset.mem_univ j, ?_⟩
          rw [if_pos hOp]
          cases hfj : findS j with
          | some i' =>
            rw [hfj] at hopt
            have hF_eq : SharedRefFormula.ref i' = F := Option.some.inj hopt
            rw [← hF_eq, refSupport, Finset.mem_singleton] at hiF
            rw [hiF]
            have hj_eq : idx i' = j := (hfindS_some j i').mp hfj
            rw [if_pos (hj_eq ▸ hidx_mem i'), Finset.mem_singleton, hj_eq]
          | none =>
            rw [hfj] at hopt
            have hF_eq : buildRef j.val = F := Option.some.inj hopt
            rw [← hF_eq] at hiF
            have hjnotS : j ∉ S1 := fun hmS => by
              rcases (hidx_iff j).mp hmS with ⟨i', hi'⟩
              have h1 := (hfindS_some j i').mpr hi'
              rw [hfj] at h1; cases h1
            rw [if_neg hjnotS]
            by_cases hjH : j ∈ H1
            · rw [hbuild_lt j.val j.isLt ((hH1_iff j).mp hjH)] at hiF; simp [refSupport] at hiF
            · rw [if_neg hjH]; exact hsupp_sub j.val j.isLt i hiF
        · rw [if_neg hOp] at hopt; cases hopt
      have h2 : (refSupport F_out).card ≤ (outSAncestors C1 H1 S1).card := by
        rw [← Finset.card_image_of_injective _ hidx_inj]
        exact Finset.card_le_card hsub
      have h3 : (outSAncestors C1 H1 S1).card = (outSAncestors C H_lin S_spec).card := by
        change (outSAncestors (C.reindex e he_topo) (H_lin.image e) (S_spec.image e)).card = _
        rw [outSAncestors_reindex, Finset.card_image_of_injective _ e.injective]
      exact le_trans h2 (by rw [h3]; exact hAr.2)
  exact ⟨W, D, hdim, hD_size_le, hD_ar, hD_eval⟩

/-- **HEADLINE HYBRID `H_lin + S_spec` UNIFICATION FLOOR (`hybrid_Hlin_Sspec_unification_floor`):**
Strictly generalizes BOTH Module 32 (`H_lin = ∅`) AND Module 33 (`S_spec = ∅`)!
1. For EVERY arbitrary-depth `AndXorCircuit K s` with hybrid decomposition `(H_lin, S_spec)` of
   bounded arity `r` (`IsHybridDecomp C H_lin S_spec`, `HasHybridArity C H_lin S_spec r`), and EVERY
   rational `α > 0`:
     **`(affDegCodim C.eval ((|S_spec| + 1) * (R_hl (α / 2 ^ r) - 1) + 1) : ℝ) ≤ |H_lin| + α * (s - |H_lin|)`**!
2. Abstract subspace-linearized `KSharedGateDAG` form (with `k_nl, k_aff` and 0-cost pure-XOR wires):
   if `f` reduces on a codim-`≤ h` affine subspace `a + W` to an `r`-arity `D : KSharedGateDAG W k`
   of size `≤ s - h`:
     **`(affDegCodim f ((k_nl + 1) * (R_hl (α / 2 ^ r) - 1) + k_aff + 1) : ℝ) ≤ h + α * (s - h)`**! -/
theorem hybrid_Hlin_Sspec_unification_floor [FiniteDimensional F2 K] :
    (∀ {s r : ℕ} (C : AndXorCircuit K s) {H_lin S_spec : Finset (Fin s)},
      IsHybridDecomp C H_lin S_spec →
      HasHybridArity C H_lin S_spec r →
      ∀ {α : ℚ}, 0 < α →
      (affDegCodim C.eval ((S_spec.card + 1) * (R_hl (α / (2 : ℚ) ^ r) - 1) + 1) : ℝ) ≤
        (H_lin.card : ℝ) + (α : ℝ) * ((s - H_lin.card : ℕ) : ℝ)) ∧
    (∀ {s h k r : ℕ} {f : K → F2} (a : K) (W : Submodule F2 K) (D : KSharedGateDAG W k),
      Module.finrank F2 K ≤ Module.finrank F2 W + h →
      D.andSize ≤ s - h →
      IsBoundedArityDAG D r →
      (∀ w : W, D.eval w = f (a + w.val)) →
      ∀ {α : ℚ}, 0 < α →
      (affDegCodim f (((nonlinearGates D).card + 1) * (R_hl (α / (2 : ℚ) ^ r) - 1) +
        (affineXGates D).card + 1) : ℝ) ≤
        (h : ℝ) + (α : ℝ) * ((s - h : ℕ) : ℝ)) := by
  have hpart2 : ∀ {s h k r : ℕ} {f : K → F2} (a : K) (W : Submodule F2 K) (D : KSharedGateDAG W k),
      Module.finrank F2 K ≤ Module.finrank F2 W + h →
      D.andSize ≤ s - h →
      IsBoundedArityDAG D r →
      (∀ w : W, D.eval w = f (a + w.val)) →
      ∀ {α : ℚ}, 0 < α →
      (affDegCodim f (((nonlinearGates D).card + 1) * (R_hl (α / (2 : ℚ) ^ r) - 1) +
        (affineXGates D).card + 1) : ℝ) ≤
        (h : ℝ) + (α : ℝ) * ((s - h : ℕ) : ℝ) := by
    intro s h k r f a W D hdim hsz hAr heval α hα
    set deg := ((nonlinearGates D).card + 1) * (R_hl (α / (2 : ℚ) ^ r) - 1) +
      (affineXGates D).card + 1
    have hfn : (fun w : W => f (a + w.val)) = D.eval := funext fun w => (heval w).symm
    have hcod_le : affDegCodim f deg ≤ h + affDegCodim D.eval deg :=
      affDegCodim_le_trans_subspace (f := f) (r := deg) (c₁ := h) (c₂ := affDegCodim D.eval deg)
        a W hdim (by rw [hfn])
    have hB := bounded_arity_k_shared_dag_degCodim_bound hα D hAr
    have hcodR : (affDegCodim f deg : ℝ) ≤ (h : ℝ) + (affDegCodim D.eval deg : ℝ) := by
      exact_mod_cast hcod_le
    have hszR : (D.andSize : ℝ) ≤ ((s - h : ℕ) : ℝ) := by exact_mod_cast hsz
    have hα_nn : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast le_of_lt hα
    nlinarith
  refine ⟨?_, hpart2⟩
  intro s r C H_lin S_spec hHyb hAr α hα
  obtain ⟨W, D, hdim, hsz, hDAr, hDeval⟩ := hybrid_decomp_to_kSharedGateDAG C hHyb hAr
  have h2 := hpart2 (f := C.eval) (s := s) 0 W D hdim hsz hDAr
    (fun w => by rw [zero_add]; exact hDeval w) hα
  set R := R_hl (α / (2 : ℚ) ^ r)
  have hR_ge1 : 1 ≤ R := le_trans (by norm_num) (R_hl_ge_three _)
  have hsum := nonlinearGates_add_affineXGates_le D
  have hdeg_le : ((nonlinearGates D).card + 1) * (R - 1) + (affineXGates D).card + 1 ≤
      (S_spec.card + 1) * (R - 1) + 1 := by
    have hR1 : 1 ≤ R - 1 := by have := R_hl_ge_three (α / (2 : ℚ) ^ r); omega
    have haff_le : (affineXGates D).card ≤ (affineXGates D).card * (R - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    calc ((nonlinearGates D).card + 1) * (R - 1) + (affineXGates D).card + 1
        ≤ ((nonlinearGates D).card + 1) * (R - 1) + (affineXGates D).card * (R - 1) + 1 := by omega
      _ = ((nonlinearGates D).card + (affineXGates D).card + 1) * (R - 1) + 1 := by ring
      _ ≤ (S_spec.card + 1) * (R - 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right (R - 1) (by omega)) 1
  have hanti : (affDegCodim C.eval ((S_spec.card + 1) * (R - 1) + 1) : ℝ) ≤
      (affDegCodim C.eval (((nonlinearGates D).card + 1) * (R - 1) + (affineXGates D).card + 1) : ℝ) := by
    exact_mod_cast affDegCodim_anti C.eval hdeg_le
  exact le_trans hanti h2

end Part1C_HybridUnificationFloor

end Part1_DecoupledIndicatorAndPhaseTransition

/-! ============================================================================
    PART 2: SHARPNESS THEOREMS — ALL-`t` QUADRATIC-PAIR PFAFFIAN &
            5-LINE BLOCK-SYMPLECTIC ANNIHILATOR THEOREM
    ============================================================================ -/

section Part2_PfaffianAndBlockSymplecticAnnihilator

section Part2A_AllTQuadraticPairPfaffian

/-- Single quadratic pair `x_{2i} * x_{2i+1}` on `Fin (2 * k) → F2`. -/
def quadPair (k : ℕ) (i : Fin k) (x : Fin (2 * k) → F2) : F2 :=
  x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩

/-- Elementary symmetric polynomial `e_t(x_0 x_1, ..., x_{2k-2} x_{2k-1})` for ANY `k, t : ℕ`. -/
def quadPairElemSymm (k t : ℕ) (x : Fin (2 * k) → F2) : F2 :=
  elemSymm k t (fun i => quadPair k i x)

/-- Single-block 2D symplectic form `u_{2i} v_{2i+1} + u_{2i+1} v_{2i}` on `Fin (2 * k) → F2`. -/
def sympPair (k : ℕ) (i : Fin k) (u v : Fin (2 * k) → F2) : F2 :=
  u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ +
    u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩

/-- Standard nondegenerate alternating symplectic form `J_k(u, v) = ∑_i (u_{2i} v_{2i+1} + u_{2i+1} v_{2i})`
on `Fin (2 * k) → F2`. -/
def sympJ (k : ℕ) (u v : Fin (2 * k) → F2) : F2 :=
  ∑ i : Fin k, sympPair k i u v

private lemma sympPair_symm (k : ℕ) (i : Fin k) (u v : Fin (2 * k) → F2) :
    sympPair k i u v = sympPair k i v u := by
  unfold sympPair; ring

private lemma sympPair_self (k : ℕ) (i : Fin k) (u : Fin (2 * k) → F2) :
    sympPair k i u u = 0 := by
  unfold sympPair
  have h : u ⟨2 * i.val + 1, by omega⟩ * u ⟨2 * i.val, by omega⟩ =
      u ⟨2 * i.val, by omega⟩ * u ⟨2 * i.val + 1, by omega⟩ := mul_comm _ _
  rw [h]; exact f2_add_self _

lemma sympJ_symm (k : ℕ) (u v : Fin (2 * k) → F2) : sympJ k u v = sympJ k v u :=
  Finset.sum_congr rfl fun i _ => sympPair_symm k i u v

lemma sympJ_self (k : ℕ) (u : Fin (2 * k) → F2) : sympJ k u u = 0 :=
  Finset.sum_eq_zero fun i _ => sympPair_self k i u

lemma sympJ_add_right (k : ℕ) (u v₁ v₂ : Fin (2 * k) → F2) :
    sympJ k u (v₁ + v₂) = sympJ k u v₁ + sympJ k u v₂ := by
  unfold sympJ sympPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

lemma sympJ_smul_right (k : ℕ) (u : Fin (2 * k) → F2) (c : F2) (v : Fin (2 * k) → F2) :
    sympJ k u (c • v) = c * sympJ k u v := by
  unfold sympJ sympPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma dirDeriv_add' {V : Type*} [Add V] (v : V) (f g : V → F2) :
    dirDeriv v (fun x => f x + g x) = fun x => dirDeriv v f x + dirDeriv v g x := by
  funext x; simp only [dirDeriv]; ring

private lemma dirDeriv_sum' {V ι : Type*} [Add V] (v : V) (s : Finset ι) (f : ι → V → F2) :
    dirDeriv v (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, dirDeriv v (f i) x := by
  funext x; simp only [dirDeriv, Finset.sum_add_distrib]

private lemma dirDeriv_const_mul' {V : Type*} [Add V] (v : V) (c : F2) (f : V → F2) :
    dirDeriv v (fun x => c * f x) = fun x => c * dirDeriv v f x := by
  funext x; simp only [dirDeriv]; ring

private lemma dirDeriv_comm' {V : Type*} [AddCommSemigroup V] (u v : V) (f : V → F2) :
    dirDeriv u (dirDeriv v f) = dirDeriv v (dirDeriv u f) := by
  funext x; simp only [dirDeriv, add_right_comm x u v]; ring

private lemma iterDirDeriv_add' {V : Type*} [Add V] (vs : List V) (f g : V → F2) :
    iterDirDeriv vs (fun x => f x + g x) = fun x => iterDirDeriv vs f x + iterDirDeriv vs g x := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [iterDirDeriv, ih, dirDeriv_add']

private lemma iterDirDeriv_sum' {V ι : Type*} [Add V] (vs : List V) (s : Finset ι) (f : ι → V → F2) :
    iterDirDeriv vs (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, iterDirDeriv vs (f i) x := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [iterDirDeriv, ih, dirDeriv_sum']

private lemma iterDirDeriv_const_mul' {V : Type*} [Add V] (vs : List V) (c : F2) (f : V → F2) :
    iterDirDeriv vs (fun x => c * f x) = fun x => c * iterDirDeriv vs f x := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [iterDirDeriv, ih, dirDeriv_const_mul']

private lemma iterDirDeriv_cons_comm' {V : Type*} [AddCommSemigroup V] (u : V) (vs : List V) (f : V → F2) :
    iterDirDeriv (u :: vs) f = iterDirDeriv vs (dirDeriv u f) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    change dirDeriv u (dirDeriv v (iterDirDeriv vs f)) = dirDeriv v (iterDirDeriv vs (dirDeriv u f))
    rw [dirDeriv_comm', ← ih]; rfl

private lemma dirDeriv_deg_drop' {W : Type*} [AddCommGroup W] [Module F2 W]
    {d : ℕ} {f : W → F2} (hf : IsSumOfAffineProducts (d + 1) f) (v : W) :
    IsSumOfAffineProducts d (dirDeriv v f) := by
  rcases hf with ⟨N, m, L, c, hm, hrepr⟩
  have hfn : f = fun w => ∑ i : Fin N, ∏ j : Fin (m i), (L i j w + c i j) := funext hrepr
  rw [hfn, dirDeriv_sum']
  refine IsSumOfAffineProducts.finset_sum Finset.univ _ fun i _ => ?_
  have hprod : ∀ (k d' : ℕ) (L' : Fin k → (W →ₗ[F2] F2)) (c' : Fin k → F2), k ≤ d' + 1 →
      IsSumOfAffineProducts d' (dirDeriv v (fun w => ∏ j : Fin k, (L' j w + c' j))) := by
    intro k
    induction k with
    | zero =>
      intro d' L' c' _
      have hz : dirDeriv v (fun w => ∏ j : Fin 0, (L' j w + c' j)) = fun _ => 0 := by
        funext w; simp [dirDeriv, f2_add_self]
      rw [hz]; exact IsSumOfAffineProducts.of_const d' 0
    | succ k ih =>
      intro d' L' c' hkd
      set Q : W → F2 := fun w => ∏ j : Fin k, (L' j.succ w + c' j.succ)
      have hsplit : dirDeriv v (fun w => ∏ j : Fin (k + 1), (L' j w + c' j)) =
          fun w => (L' 0 v) * Q (w + v) + (L' 0 w + c' 0) * dirDeriv v Q w := by
        funext w; simp only [dirDeriv, Fin.prod_univ_succ, map_add, Q]; ring
      rw [hsplit]
      have hQshift : IsSumOfAffineProducts d' (fun w => (L' 0 v) * Q (w + v)) := by
        have hQ : IsSumOfAffineProducts d' (fun w => Q (w + v)) := by
          refine ⟨1, fun _ => k, fun _ j => L' j.succ, fun _ j => L' j.succ v + c' j.succ,
            fun _ => by dsimp only; omega, fun w => ?_⟩
          simp only [Fin.sum_univ_one, Q]
          refine Finset.prod_congr rfl fun j _ => by rw [map_add, add_assoc]
        exact hQ.smul_const (L' 0 v)
      have hQder : IsSumOfAffineProducts d' (fun w => (L' 0 w + c' 0) * dirDeriv v Q w) := by
        cases k with
        | zero =>
          have hz : (fun w => (L' 0 w + c' 0) * dirDeriv v Q w) = fun _ => 0 := by
            funext w; simp [Q, dirDeriv, f2_add_self]
          rw [hz]; exact IsSumOfAffineProducts.of_const d' 0
        | succ k' =>
          cases d' with
          | zero => omega
          | succ d'' =>
            have h1 := ih d'' (fun j => L' j.succ) (fun j => c' j.succ) (by omega)
            have haff : IsSumOfAffineProducts 1 (fun w => L' 0 w + c' 0) :=
              IsSumOfAffineProducts.of_affine le_rfl (L' 0) (c' 0)
            exact (haff.mul h1).mono (by omega)
      exact hQshift.add hQder
  exact hprod (m i) d (L i) (c i) (hm i)

/-- Exact Leibniz expansion for the `(d + 1)`-th directional derivative of `(L z + c) * G z`
when `G` has degree `≤ d`. -/
private lemma leibniz_iterDirDeriv_affine_mul {W : Type*} [AddCommGroup W] [Module F2 W]
    (L : W →ₗ[F2] F2) (c : F2) :
    ∀ (d : ℕ) (G : W → F2), IsSumOfAffineProducts d G →
      ∀ (v : Fin (d + 1) → W) (y : W),
        iterDirDeriv (List.ofFn v) (fun z => (L z + c) * G z) y =
          ∑ s : Fin (d + 1),
            L (v s) * iterDirDeriv (List.ofFn (fun r : Fin d => v (s.succAbove r))) G y := by
  intro d
  induction d with
  | zero =>
    intro G hG v y
    have hconst : dirDeriv (v 0) G y = 0 := by
      have h := iterDirDeriv_isSumOfAffineProducts_eq_zero hG [v 0] (by simp) y
      simpa [iterDirDeriv] using h
    have hGeq : G (y + v 0) = G y := by
      have h1 : G (y + v 0) + G y = 0 := hconst
      calc G (y + v 0) = (G (y + v 0) + G y) + G y := by rw [add_assoc, f2_add_self, add_zero]
        _ = G y := by rw [h1, zero_add]
    simp only [List.ofFn_succ, List.ofFn_zero, iterDirDeriv, dirDeriv,
      map_add, hGeq]
    rw [Fin.sum_univ_one]
    have h2 : (2 : F2) = 0 := rfl
    ring_nf; simp [h2]
  | succ d ih =>
    intro G hG v y
    rw [List.ofFn_succ, iterDirDeriv_cons_comm']
    have hstep : dirDeriv (v 0) (fun z => (L z + c) * G z) =
        fun z => (L z + (L (v 0) + c)) * dirDeriv (v 0) G z + L (v 0) * G z := by
      funext z
      simp only [dirDeriv, map_add]
      have h2 : (2 : F2) = 0 := rfl
      ring_nf; simp [h2]
    rw [hstep, iterDirDeriv_add', iterDirDeriv_const_mul']
    dsimp only
    have hG' : IsSumOfAffineProducts d (dirDeriv (v 0) G) := dirDeriv_deg_drop' hG (v 0)
    have h1 := ih (dirDeriv (v 0) G) hG' (fun r => v r.succ) y
    have h1' : iterDirDeriv (List.ofFn (fun r : Fin (d + 1) => v r.succ))
          (fun z => (L z + (L (v 0) + c)) * dirDeriv (v 0) G z) y =
        ∑ s' : Fin (d + 1),
          L (v s'.succ) * iterDirDeriv (List.ofFn (fun r : Fin (d + 1) => v (s'.succ.succAbove r))) G y := by
      have ih_shift : ∀ (c' : F2),
          iterDirDeriv (List.ofFn (fun r : Fin (d + 1) => v r.succ))
            (fun z => (L z + c') * dirDeriv (v 0) G z) y =
          ∑ s' : Fin (d + 1),
            L (v s'.succ) *
              iterDirDeriv (List.ofFn (fun r : Fin d => v (s'.succAbove r).succ)) (dirDeriv (v 0) G) y := by
        intro c'
        have hdiff : (fun z => (L z + c') * dirDeriv (v 0) G z) =
            fun z => (L z + c) * dirDeriv (v 0) G z + (c' + c) * dirDeriv (v 0) G z := by
          funext z
          have h2 : (2 : F2) = 0 := rfl
          ring_nf; simp [h2]
        rw [hdiff, iterDirDeriv_add', iterDirDeriv_const_mul']
        dsimp only
        rw [iterDirDeriv_isSumOfAffineProducts_eq_zero hG' _ (by simp) y, mul_zero, add_zero]
        exact h1
      rw [ih_shift (L (v 0) + c)]
      refine Finset.sum_congr rfl fun s' _ => ?_
      congr 1
      have hlist : List.ofFn (fun r : Fin (d + 1) => v (s'.succ.succAbove r)) =
          v 0 :: List.ofFn (fun r : Fin d => v (s'.succAbove r).succ) := by
        rw [List.ofFn_succ]
        have h0 : s'.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
        have hs : ∀ r : Fin d, s'.succ.succAbove r.succ = (s'.succAbove r).succ := fun r => by
          simp only [Fin.succAbove]
          by_cases hlt : r.castSucc < s'
          · have hlt' : r.succ.castSucc < s'.succ := by simpa using hlt
            rw [if_pos hlt', if_pos hlt]; rfl
          · have hlt' : ¬ r.succ.castSucc < s'.succ := by simpa using hlt
            rw [if_neg hlt', if_neg hlt]
        simp only [h0, hs]
      rw [hlist, iterDirDeriv_cons_comm']
    rw [h1']
    symm
    rw [Fin.sum_univ_succ, add_comm]
    congr 1

private lemma quadPair_deg (k : ℕ) (i : Fin k) :
    IsSumOfAffineProducts 2 (quadPair k i) := by
  let L0 : (Fin (2 * k) → F2) →ₗ[F2] F2 := LinearMap.proj ⟨2 * i.val, by omega⟩
  let L1 : (Fin (2 * k) → F2) →ₗ[F2] F2 := LinearMap.proj ⟨2 * i.val + 1, by omega⟩
  have h0 : IsSumOfAffineProducts 1 (fun x => L0 x + 0) := IsSumOfAffineProducts.of_affine le_rfl L0 0
  have h1 : IsSumOfAffineProducts 1 (fun x => L1 x + 0) := IsSumOfAffineProducts.of_affine le_rfl L1 0
  have heq : quadPair k i = fun x => (L0 x + 0) * (L1 x + 0) := by
    funext x; simp [quadPair, L0, L1]
  rw [heq]; exact h0.mul h1

private lemma quadPair_prod_deg (k : ℕ) (T : Finset (Fin k)) :
    IsSumOfAffineProducts (2 * T.card) (fun y => ∏ i ∈ T, quadPair k i y) := by
  have h := isSumOfAffineProducts_finset_prod' T (fun _ => 2) (fun i => quadPair k i)
    (fun i _ => quadPair_deg k i)
  simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h

private lemma dirDeriv_quadPair_eq (k : ℕ) (i : Fin k) (u y : Fin (2 * k) → F2) :
    dirDeriv u (quadPair k i) y =
      sympPair k i u y + u ⟨2 * i.val, by omega⟩ * u ⟨2 * i.val + 1, by omega⟩ := by
  simp only [dirDeriv, quadPair, sympPair, Pi.add_apply]
  have hself : y ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩ +
      y ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩ = 0 := f2_add_self _
  calc (y ⟨2 * i.val, by omega⟩ + u ⟨2 * i.val, by omega⟩) *
        (y ⟨2 * i.val + 1, by omega⟩ + u ⟨2 * i.val + 1, by omega⟩) +
        y ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩
      = (y ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩ +
          y ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩) +
        (u ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩ +
          u ⟨2 * i.val + 1, by omega⟩ * y ⟨2 * i.val, by omega⟩) +
        u ⟨2 * i.val, by omega⟩ * u ⟨2 * i.val + 1, by omega⟩ := by ring
    _ = _ := by rw [hself, zero_add]

/-- Key 2-line `𝔽₂` absorption identity: `(D_u q_i)(y) * q_i(y) = c(u) * q_i(y)` (degree `2`, NOT `3`!). -/
private lemma dirDeriv_quadPair_mul_self (k : ℕ) (i : Fin k) (u y : Fin (2 * k) → F2) :
    dirDeriv u (quadPair k i) y * quadPair k i y =
      (u ⟨2 * i.val, by omega⟩ + u ⟨2 * i.val + 1, by omega⟩ +
        u ⟨2 * i.val, by omega⟩ * u ⟨2 * i.val + 1, by omega⟩) * quadPair k i y := by
  rw [dirDeriv_quadPair_eq]
  simp only [quadPair, sympPair]
  set a := y ⟨2 * i.val, by omega⟩
  set b := y ⟨2 * i.val + 1, by omega⟩
  set u0 := u ⟨2 * i.val, by omega⟩
  set u1 := u ⟨2 * i.val + 1, by omega⟩
  have ha2 : a * a = a := f2_mul_self a
  have hb2 : b * b = b := f2_mul_self b
  calc (u0 * b + u1 * a + u0 * u1) * (a * b)
      = u0 * a * (b * b) + u1 * (a * a) * b + u0 * u1 * (a * b) := by ring
    _ = u0 * a * b + u1 * a * b + u0 * u1 * (a * b) := by rw [ha2, hb2]
    _ = (u0 + u1 + u0 * u1) * (a * b) := by ring

/-- First-order directional derivative expansion of `∏_{i ∈ T} quadPair k i` modulo degree `≤ 2|T| - 2`. -/
private lemma dirDeriv_quadPair_prod (k : ℕ) (u : Fin (2 * k) → F2) (T : Finset (Fin k)) :
    ∃ R_low : (Fin (2 * k) → F2) → F2,
      IsSumOfAffineProducts (2 * T.card - 2) R_low ∧
      ∀ y : Fin (2 * k) → F2,
        dirDeriv u (fun z => ∏ i ∈ T, quadPair k i z) y =
          (∑ i ∈ T, dirDeriv u (quadPair k i) y * ∏ j ∈ T.erase i, quadPair k j y) + R_low y := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, IsSumOfAffineProducts.of_const 0 0, fun y => ?_⟩
    simp [dirDeriv, f2_add_self]
  | @insert a T ha ih =>
    obtain ⟨R', hR'_deg, hR'_eq⟩ := ih
    set G : (Fin (2 * k) → F2) → F2 := fun z => ∏ j ∈ T, quadPair k j z
    have hprod_rule : ∀ y,
        dirDeriv u (fun z => quadPair k a z * G z) y =
          dirDeriv u (quadPair k a) y * G y +
          quadPair k a y * dirDeriv u G y +
          dirDeriv u (quadPair k a) y * dirDeriv u G y := fun y => by
      simp only [dirDeriv]
      have h2 : (2 : F2) = 0 := rfl
      have h3 : (3 : F2) = 1 := rfl
      ring_nf; simp [h2, h3]
    let R_new : (Fin (2 * k) → F2) → F2 := fun y =>
      quadPair k a y * R' y + dirDeriv u (quadPair k a) y * dirDeriv u G y
    have hdeg_Rnew : IsSumOfAffineProducts (2 * (insert a T).card - 2) R_new := by
      rw [Finset.card_insert_of_notMem ha]
      by_cases hT0 : T = ∅
      · subst hT0
        have hG1 : ∀ y, dirDeriv u G y = 0 := fun y => by simp [G, dirDeriv, f2_add_self]
        have hR'0 : ∀ y, R' y = 0 := fun y => by
          have := hR'_eq y; simp [G, dirDeriv, f2_add_self] at this; exact this.symm
        have hzero : R_new = fun _ => 0 := funext fun y => by simp [R_new, hG1, hR'0]
        rw [hzero]; exact IsSumOfAffineProducts.of_const _ 0
      · have hTpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
        have hterm1 : IsSumOfAffineProducts (2 * (T.card + 1) - 2) (fun y => quadPair k a y * R' y) :=
          ((quadPair_deg k a).mul hR'_deg).mono (by omega)
        have hda : IsSumOfAffineProducts 1 (dirDeriv u (quadPair k a)) :=
          dirDeriv_deg_drop' (quadPair_deg k a) u
        have hdG : IsSumOfAffineProducts (2 * T.card - 1) (dirDeriv u G) := by
          have hGdeg : IsSumOfAffineProducts ((2 * T.card - 1) + 1) G :=
            (quadPair_prod_deg k T).mono (by omega)
          exact dirDeriv_deg_drop' hGdeg u
        have hterm2 : IsSumOfAffineProducts (2 * (T.card + 1) - 2)
            (fun y => dirDeriv u (quadPair k a) y * dirDeriv u G y) :=
          (hda.mul hdG).mono (by omega)
        exact hterm1.add hterm2
    refine ⟨R_new, hdeg_Rnew, fun y => ?_⟩
    have hfn : (fun z => ∏ i ∈ insert a T, quadPair k i z) = fun z => quadPair k a z * G z :=
      funext fun z => Finset.prod_insert ha
    have hsum_ins : (∑ i ∈ T, dirDeriv u (quadPair k i) y * ∏ j ∈ (insert a T).erase i, quadPair k j y) =
        quadPair k a y * ∑ i ∈ T, dirDeriv u (quadPair k i) y * ∏ j ∈ T.erase i, quadPair k j y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun heq => ha (heq ▸ hi)
      have herase : (insert a T).erase i = insert a (T.erase i) := Finset.erase_insert_of_ne hne
      have ha_not : a ∉ T.erase i := fun hm => ha (Finset.mem_of_mem_erase hm)
      rw [herase, Finset.prod_insert ha_not]; ring
    rw [hfn, hprod_rule y, Finset.sum_insert ha, Finset.erase_insert ha, hsum_ins]
    have hmid : quadPair k a y * dirDeriv u G y =
        quadPair k a y * (∑ i ∈ T, dirDeriv u (quadPair k i) y * ∏ j ∈ T.erase i, quadPair k j y) +
        quadPair k a y * R' y := by
      rw [hR'_eq y, mul_add]
    rw [hmid]; dsimp only [R_new, G]; ring

/-- Core inductive theorem: for EVERY subset `S : Finset (Fin k)` and EVERY `t : ℕ`,
`iterDirDeriv (List.ofFn w) (∑_{|T|=t, T ⊆ S} ∏_{i ∈ T} q_i) x = pfaffianMod2 (∑_{i ∈ S} sympPair i)`. -/
private lemma iterDirDeriv_quadPairSubsets_eq_pfaffian (k : ℕ) (S : Finset (Fin k)) :
    ∀ (t : ℕ) (w : Fin (2 * t) → Fin (2 * k) → F2) (x : Fin (2 * k) → F2),
      iterDirDeriv (List.ofFn w)
        (fun y => ∑ T ∈ S.powersetCard t, ∏ i ∈ T, quadPair k i y) x =
      pfaffianMod2 (fun r s => ∑ i ∈ S, sympPair k i (w r) (w s)) := by
  intro t
  induction t with
  | zero =>
    intro w x
    simp [List.ofFn_zero, iterDirDeriv, pfaffianMod2]
  | succ m ih =>
    intro w x
    let sympLin : Fin k → ((Fin (2 * k) → F2) →ₗ[F2] F2) := fun i =>
      { toFun := fun v => sympPair k i (w 0) v
        map_add' := fun a b => by simp only [sympPair, Pi.add_apply]; ring
        map_smul' := fun c a => by simp only [sympPair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    let sympConst : Fin k → F2 := fun i =>
      w 0 ⟨2 * i.val, by omega⟩ * w 0 ⟨2 * i.val + 1, by omega⟩
    have hdir_aff : ∀ i : Fin k, dirDeriv (w 0) (quadPair k i) = fun y => sympLin i y + sympConst i :=
      fun i => funext fun y => dirDeriv_quadPair_eq k i (w 0) y
    let wTail : Fin (2 * m + 1) → Fin (2 * k) → F2 := fun s => w s.succ
    -- Step 1: Expand `iterDirDeriv (w 0 :: wTail)` on each `T ∈ S.powersetCard (m + 1)`.
    have hstep1 :
        iterDirDeriv (List.ofFn w)
          (fun y => ∑ T ∈ S.powersetCard (m + 1), ∏ i ∈ T, quadPair k i y) x =
        ∑ T ∈ S.powersetCard (m + 1), ∑ i ∈ T, ∑ s : Fin (2 * m + 1),
          sympPair k i (w 0) (w s.succ) *
            iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
              (fun y => ∏ j ∈ T.erase i, quadPair k j y) x := by
      rw [iterDirDeriv_sum']
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTcard : T.card = m + 1 := (Finset.mem_powersetCard.mp hT).2
      have hof : List.ofFn w = w 0 :: List.ofFn wTail := List.ofFn_succ
      rw [hof, iterDirDeriv_cons_comm']
      obtain ⟨R_low, hR_deg, hR_eq⟩ := dirDeriv_quadPair_prod k (w 0) T
      have hfn : dirDeriv (w 0) (fun z => ∏ i ∈ T, quadPair k i z) =
          fun y => (∑ i ∈ T, dirDeriv (w 0) (quadPair k i) y * ∏ j ∈ T.erase i, quadPair k j y) + R_low y :=
        funext hR_eq
      rw [hfn, iterDirDeriv_add']
      dsimp only
      rw [iterDirDeriv_isSumOfAffineProducts_eq_zero hR_deg (List.ofFn wTail) (by simp; omega) x,
        add_zero, iterDirDeriv_sum']
      refine Finset.sum_congr rfl fun i hi => ?_
      have hGdeg : IsSumOfAffineProducts (2 * m) (fun y => ∏ j ∈ T.erase i, quadPair k j y) := by
        have hc : (T.erase i).card = m := by rw [Finset.card_erase_of_mem hi, hTcard]; omega
        simpa [hc] using quadPair_prod_deg k (T.erase i)
      have hleib := leibniz_iterDirDeriv_affine_mul (sympLin i) (sympConst i) (2 * m)
        (fun y => ∏ j ∈ T.erase i, quadPair k j y) hGdeg wTail x
      have hmatch : (fun y => dirDeriv (w 0) (quadPair k i) y * ∏ j ∈ T.erase i, quadPair k j y) =
          fun y => (sympLin i y + sympConst i) * ∏ j ∈ T.erase i, quadPair k j y := by
        funext y; rw [hdir_aff i]
      rw [hmatch, hleib]
      rfl
    -- Step 2: Biject `(T ∈ S.powersetCard (m+1), i ∈ T)` with `(i ∈ S, T' ∈ (S.erase i).powersetCard m)`.
    have hstep2 :
        (∑ T ∈ S.powersetCard (m + 1), ∑ i ∈ T, ∑ s : Fin (2 * m + 1),
          sympPair k i (w 0) (w s.succ) *
            iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
              (fun y => ∏ j ∈ T.erase i, quadPair k j y) x) =
        ∑ i ∈ S, ∑ T' ∈ (S.erase i).powersetCard m, ∑ s : Fin (2 * m + 1),
          sympPair k i (w 0) (w s.succ) *
            iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
              (fun y => ∏ j ∈ T', quadPair k j y) x := by
      trans ∑ p ∈ (S.powersetCard (m + 1)).sigma (fun T => T),
          ∑ s : Fin (2 * m + 1),
            sympPair k p.2 (w 0) (w s.succ) *
              iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
                (fun y => ∏ j ∈ p.1.erase p.2, quadPair k j y) x
      · symm; exact Finset.sum_sigma _ _ _
      trans ∑ q ∈ S.sigma (fun i => (S.erase i).powersetCard m),
          ∑ s : Fin (2 * m + 1),
            sympPair k q.1 (w 0) (w s.succ) *
              iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
                (fun y => ∏ j ∈ q.2, quadPair k j y) x
      · refine Finset.sum_bij
          (fun p _ => (⟨p.2, p.1.erase p.2⟩ : Σ _ : Fin k, Finset (Fin k))) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
          refine ⟨hp.1.1 hp.2, Finset.erase_subset_erase p.2 hp.1.1, ?_⟩
          rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega
        · intro p₁ hp₁ p₂ hp₂ hEq
          simp only [Finset.mem_sigma] at hp₁ hp₂
          have hi : p₁.2 = p₂.2 := congrArg Sigma.fst hEq
          have he : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := by simpa [hi] using (Sigma.mk.inj_iff.mp hEq).2
          have hT : p₁.1 = p₂.1 := by
            rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, he, hi]
          exact Sigma.ext hT (heq_of_eq hi)
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
          have hni : q.1 ∉ q.2 := fun hm => (Finset.mem_erase.mp (hq.2.1 hm)).1 rfl
          refine ⟨⟨insert q.1 q.2, q.1⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset hq.1 (Subset.trans hq.2.1 (Finset.erase_subset _ _)), ?_⟩,
              Finset.mem_insert_self _ _⟩
            rw [Finset.card_insert_of_notMem hni, hq.2.2]
          · exact Sigma.ext rfl (heq_of_eq (Finset.erase_insert hni))
        · intro _ _; rfl
      · exact Finset.sum_sigma _ _ _
    -- Step 3: For EVERY `i ∈ S` and EVERY `T ∈ S.powersetCard m` with `i ∈ T`,
    -- `∑ s, sympPair k i (w 0) (w s.succ) * iterDirDeriv (w'_s) (∏_{j ∈ T} q_j) x = 0`!
    have hkill : ∀ i ∈ S, ∀ T ∈ S.powersetCard m, i ∈ T →
        (∑ s : Fin (2 * m + 1),
          sympPair k i (w 0) (w s.succ) *
            iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
              (fun y => ∏ j ∈ T, quadPair k j y) x) = 0 := by
      intro i _ T hT hiT
      have hTcard : T.card = m := (Finset.mem_powersetCard.mp hT).2
      have hGdeg : IsSumOfAffineProducts (2 * m) (fun y => ∏ j ∈ T, quadPair k j y) := by
        simpa [hTcard] using quadPair_prod_deg k T
      have hrev := (leibniz_iterDirDeriv_affine_mul (sympLin i) (sympConst i) (2 * m)
        (fun y => ∏ j ∈ T, quadPair k j y) hGdeg wTail x).symm
      change (∑ s : Fin (2 * m + 1), sympLin i (wTail s) *
        iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => wTail (s.succAbove r)))
          (fun y => ∏ j ∈ T, quadPair k j y) x) = 0
      rw [hrev]
      let c_u : F2 := w 0 ⟨2 * i.val, by omega⟩ + w 0 ⟨2 * i.val + 1, by omega⟩ +
        w 0 ⟨2 * i.val, by omega⟩ * w 0 ⟨2 * i.val + 1, by omega⟩
      have habsorb : (fun z => (sympLin i z + sympConst i) * ∏ j ∈ T, quadPair k j z) =
          fun z => c_u * ∏ j ∈ T, quadPair k j z := by
        funext z
        rw [← congrFun (hdir_aff i) z, ← Finset.mul_prod_erase T (fun j => quadPair k j z) hiT,
          ← mul_assoc, dirDeriv_quadPair_mul_self k i (w 0) z, mul_assoc]
      rw [habsorb]
      exact iterDirDeriv_isSumOfAffineProducts_eq_zero (hGdeg.smul_const c_u) (List.ofFn wTail)
        (by simp) x
    -- Step 4: Replace `(S.erase i).powersetCard m` by `S.powersetCard m` and apply IH!
    have hstep3 :
        (∑ i ∈ S, ∑ T' ∈ (S.erase i).powersetCard m, ∑ s : Fin (2 * m + 1),
          sympPair k i (w 0) (w s.succ) *
            iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
              (fun y => ∏ j ∈ T', quadPair k j y) x) =
        ∑ i ∈ S, ∑ T ∈ S.powersetCard m, ∑ s : Fin (2 * m + 1),
          sympPair k i (w 0) (w s.succ) *
            iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
              (fun y => ∏ j ∈ T, quadPair k j y) x := by
      refine Finset.sum_congr rfl fun i hi => ?_
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (S.powersetCard m) (fun T => i ∈ T)]
      have hzero_in : (∑ T ∈ (S.powersetCard m).filter (fun T => i ∈ T),
          ∑ s : Fin (2 * m + 1), sympPair k i (w 0) (w s.succ) *
            iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
              (fun y => ∏ j ∈ T, quadPair k j y) x) = 0 :=
        Finset.sum_eq_zero fun T hT => hkill i hi T (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT).2
      have hfilt_eq : (S.powersetCard m).filter (fun T => i ∉ T) = (S.erase i).powersetCard m := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
        tauto
      rw [hzero_in, zero_add, hfilt_eq]
    rw [hstep1, hstep2, hstep3]
    unfold pfaffianMod2
    -- Swap sums so `s` is outer, then apply `ih`!
    calc (∑ i ∈ S, ∑ T ∈ S.powersetCard m, ∑ s : Fin (2 * m + 1),
            sympPair k i (w 0) (w s.succ) *
              iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
                (fun y => ∏ j ∈ T, quadPair k j y) x)
        = ∑ i ∈ S, ∑ s : Fin (2 * m + 1), ∑ T ∈ S.powersetCard m,
            sympPair k i (w 0) (w s.succ) *
              iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
                (fun y => ∏ j ∈ T, quadPair k j y) x :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ s : Fin (2 * m + 1), ∑ i ∈ S, ∑ T ∈ S.powersetCard m,
            sympPair k i (w 0) (w s.succ) *
              iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
                (fun y => ∏ j ∈ T, quadPair k j y) x := Finset.sum_comm
      _ = ∑ s : Fin (2 * m + 1), (∑ i ∈ S, sympPair k i (w 0) (w s.succ)) *
            iterDirDeriv (List.ofFn (fun r : Fin (2 * m) => w (s.succAbove r).succ))
              (fun y => ∑ T ∈ S.powersetCard m, ∏ j ∈ T, quadPair k j y) x := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [iterDirDeriv_sum', Finset.mul_sum]
      _ = ∑ s : Fin (2 * m + 1), (∑ i ∈ S, sympPair k i (w 0) (w s.succ)) *
            pfaffianMod2 (fun r t => ∑ i ∈ S, sympPair k i (w (s.succAbove r).succ) (w (s.succAbove t).succ)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [ih (fun r => w (s.succAbove r).succ) x]

/-- **HEADLINE ALL-`t` QUADRATIC-PAIR PFAFFIAN IDENTITY (`iterDirDeriv_quadPairElemSymm_eq_pfaffianMod2`):**
For EVERY `k, t : ℕ` (NOT just powers of 2!), EVERY `2t`-tuple `w : Fin (2 * t) → Fin (2 * k) → F2`,
and EVERY basepoint `x : Fin (2 * k) → F2`:
  **`iterDirDeriv (List.ofFn w) (quadPairElemSymm k t) x = pfaffianMod2 (fun r s => sympJ k (w r) (w s))`**! -/
theorem iterDirDeriv_quadPairElemSymm_eq_pfaffianMod2 (k t : ℕ)
    (w : Fin (2 * t) → Fin (2 * k) → F2) (x : Fin (2 * k) → F2) :
    iterDirDeriv (List.ofFn w) (quadPairElemSymm k t) x =
      pfaffianMod2 (fun r s => sympJ k (w r) (w s)) :=
  iterDirDeriv_quadPairSubsets_eq_pfaffian k Finset.univ t w x

/-- Coordinate pair-swap involution `J_k` on `Fin (2 * k) → F2` (`2i ↔ 2i + 1`). -/
def swapPairsEquiv (k : ℕ) : (Fin (2 * k) → F2) ≃ₗ[F2] (Fin (2 * k) → F2) where
  toFun v j := v ⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by split_ifs <;> omega⟩
  map_add' u v := by funext j; rfl
  map_smul' c v := by funext j; rfl
  invFun v j := v ⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by split_ifs <;> omega⟩
  left_inv v := by
    funext j; dsimp only
    congr 1; apply Fin.ext; dsimp only; split_ifs <;> omega
  right_inv v := by
    funext j; dsimp only
    congr 1; apply Fin.ext; dsimp only; split_ifs <;> omega

lemma sympJ_eq_f2Dot_swap (k : ℕ) (u v : Fin (2 * k) → F2) :
    sympJ k u v = f2Dot u (swapPairsEquiv k v) := by
  unfold sympJ sympPair f2Dot swapPairsEquiv
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have hsplit : (∑ j : Fin (2 * k),
      u j * v ⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by split_ifs <;> omega⟩) =
      ∑ i : Fin k, (u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ +
        u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩) := by
    let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩)
        left_inv := fun p => by ext <;> dsimp only <;> omega
        right_inv := fun j => by apply Fin.ext; dsimp only; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : (2 * i.val) % 2 = 0 := by omega
    have h1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
    simp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero, h0, h1, ↓reduceIte,
      Nat.add_sub_cancel]
  exact hsplit.symm

/-- `sympJ`-orthogonal complement of a subspace `V ≤ Fin (2 * k) → F2`. -/
def sympPerp {k : ℕ} (V : Submodule F2 (Fin (2 * k) → F2)) : Submodule F2 (Fin (2 * k) → F2) where
  carrier := {y | ∀ x ∈ V, sympJ k x y = 0}
  add_mem' := fun {a b} ha hb x hx => by rw [sympJ_add_right, ha x hx, hb x hx, add_zero]
  zero_mem' := fun x _ => by simp [sympJ, sympPair]
  smul_mem' := fun c {a} ha x hx => by rw [sympJ_smul_right, ha x hx, mul_zero]

lemma finrank_sympPerp_add_eq {k : ℕ} (V : Submodule F2 (Fin (2 * k) → F2)) :
    Module.finrank F2 (sympPerp V) + Module.finrank F2 V = 2 * k := by
  let Φ : (Fin (2 * k) → F2) →ₗ[F2] (V →ₗ[F2] F2) :=
    { toFun := fun y =>
        { toFun := fun x => sympJ k x.1 y
          map_add' := fun a b => by
            rw [sympJ_symm, Submodule.coe_add, sympJ_add_right, sympJ_symm k y a.1, sympJ_symm k y b.1]
          map_smul' := fun c a => by
            rw [sympJ_symm, Submodule.coe_smul, sympJ_smul_right, sympJ_symm k y a.1]; rfl }
      map_add' := fun y₁ y₂ => by ext x; exact sympJ_add_right k x.1 y₁ y₂
      map_smul' := fun c y => by ext x; exact sympJ_smul_right k x.1 c y }
  have hker : LinearMap.ker Φ = sympPerp V := by
    ext y; simp only [LinearMap.mem_ker, sympPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply]
    exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.1 x.2⟩
  have hsurj : Function.Surjective Φ := by
    intro ψ
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
    let e := Submodule.prodEquivOfIsCompl V W hW
    let ψext : (Fin (2 * k) → F2) →ₗ[F2] F2 := ψ.comp ((LinearMap.fst F2 V W).comp e.symm.toLinearMap)
    let y₀ : Fin (2 * k) → F2 := (swapPairsEquiv k).symm (fun i => ψext (Pi.single i 1))
    refine ⟨y₀, ?_⟩
    ext x
    change sympJ k x.1 y₀ = ψ x
    rw [sympJ_eq_f2Dot_swap, (swapPairsEquiv k).apply_symm_apply]
    have hdecomp : x.1 = ∑ i : Fin (2 * k), x.1 i • Pi.single i (1 : F2) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hmap : ψext x.1 = f2Dot x.1 (fun i => ψext (Pi.single i 1)) := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]; simp only [map_smul, smul_eq_mul, f2Dot]
    rw [← hmap]
    have hx_eq : e.symm x.1 = (x, 0) := by apply e.injective; rw [e.apply_symm_apply]; simp [e]
    simp only [ψext, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx_eq, LinearMap.fst_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
    Module.finrank_fin_fun] at hrank
  omega

private lemma pfaffianMod2_sympJ_eq_one {k : ℕ} :
    ∀ (m : ℕ) (u w : Fin m → Fin (2 * k) → F2)
      (_huu : ∀ a b, sympJ k (u a) (u b) = 0)
      (_hww : ∀ a b, sympJ k (w a) (w b) = 0)
      (_huw : ∀ a b, sympJ k (u a) (w b) = if a = b then 1 else 0),
      let v : Fin (2 * m) → Fin (2 * k) → F2 := fun r =>
        if r.val % 2 = 0 then u ⟨r.val / 2, by omega⟩ else w ⟨r.val / 2, by omega⟩
      pfaffianMod2 (fun r t => sympJ k (v r) (v t)) = 1 := by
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
    have hterm_zero : ∀ s : Fin (2 * m + 1), s ≠ 0 → sympJ k (v 0) (v s.succ) = 0 := by
      intro s hs
      rw [hv0]; dsimp only [v]
      split_ifs with hev
      · exact huu 0 _
      · rw [huw 0 _, if_neg]
        intro h0
        have hval : s.succ.val = s.val + 1 := Fin.val_succ s
        have hdiv : s.succ.val / 2 = 0 := by
          have := congrArg Fin.val h0
          dsimp only at this
          rw [Fin.val_zero] at this
          exact this.symm
        exact hs (Fin.ext (by simp only [Fin.val_zero]; omega))
    rw [Finset.sum_eq_single (0 : Fin (2 * m + 1))
      (fun s _ hs => by dsimp only; rw [hterm_zero s hs, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    dsimp only
    rw [hv0, hv1, huw 0 0, if_pos rfl, one_mul]
    have hshift : (fun r t : Fin (2 * m) =>
        sympJ k (v ((0 : Fin (2 * m + 1)).succAbove r).succ)
          (v ((0 : Fin (2 * m + 1)).succAbove t).succ)) =
        (fun r t : Fin (2 * m) =>
          sympJ k (if r.val % 2 = 0 then u ⟨(r.val / 2) + 1, by omega⟩ else w ⟨(r.val / 2) + 1, by omega⟩)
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

/-- Darboux symplectic decomposition on any subspace `V ≤ Fin (2 * k) → F2` under `sympJ k`. -/
private lemma exists_sympJ_pairs_in_subspace {k : ℕ} :
    ∀ (d : ℕ) (V : Submodule F2 (Fin (2 * k) → F2)),
      Module.finrank F2 V = d →
      ∃ (r : ℕ) (u w : Fin r → Fin (2 * k) → F2),
        2 * r + Module.finrank F2 ↥(V ⊓ sympPerp V) = d ∧
        (∀ a, u a ∈ V) ∧ (∀ a, w a ∈ V) ∧
        (∀ a b, sympJ k (u a) (u b) = 0) ∧
        (∀ a b, sympJ k (w a) (w b) = 0) ∧
        (∀ a b, sympJ k (u a) (w b) = if a = b then 1 else 0) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V hd
    by_cases htriv : ∀ x ∈ V, ∀ y ∈ V, sympJ k x y = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, ?_, fun a => a.elim0, fun a => a.elim0,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
      have hle : V ≤ sympPerp V := fun y hy x hx => htriv x hx y hy
      rw [inf_eq_left.mpr hle, hd]; omega
    · push Not at htriv
      rcases htriv with ⟨u₀, hu₀, w₀, hw₀, hne⟩
      have huw1 : sympJ k u₀ w₀ = 1 := (f2_eq_zero_or_one _).resolve_left hne
      have hwu1 : sympJ k w₀ u₀ = 1 := by rw [sympJ_symm, huw1]
      have huu0 : sympJ k u₀ u₀ = 0 := sympJ_self k u₀
      have hww0 : sympJ k w₀ w₀ = 0 := sympJ_self k w₀
      let P : Submodule F2 (Fin (2 * k) → F2) := Submodule.span F2 {u₀, w₀}
      let V' : Submodule F2 (Fin (2 * k) → F2) := V ⊓ sympPerp P
      have hP_le : P ≤ V := Submodule.span_le.mpr (Set.pair_subset hu₀ hw₀)
      have hV'_le : V' ≤ V := inf_le_left
      have hV'_orth : ∀ z ∈ V', sympJ k u₀ z = 0 ∧ sympJ k w₀ z = 0 := fun z hz =>
        ⟨hz.2 u₀ (Submodule.subset_span (Set.mem_insert u₀ {w₀})),
         hz.2 w₀ (Submodule.subset_span (Set.mem_insert_of_mem u₀ rfl))⟩
      have hsup : V' ⊔ P = V := by
        apply le_antisymm (sup_le hV'_le hP_le)
        intro x hx
        let x' : Fin (2 * k) → F2 := x + sympJ k w₀ x • u₀ + sympJ k u₀ x • w₀
        have hx'_in : x' ∈ V' := by
          refine ⟨V.add_mem (V.add_mem hx (V.smul_mem _ hu₀)) (V.smul_mem _ hw₀), ?_⟩
          intro y hy
          refine Submodule.span_induction ?_ (by simp [sympJ, sympPair]) ?_ ?_ hy
          · rintro z (rfl | rfl)
            · simp only [x', sympJ_add_right, sympJ_smul_right, huu0, huw1, mul_zero, mul_one, add_zero, f2_add_self]
            · simp only [x', sympJ_add_right, sympJ_smul_right, hwu1, hww0, mul_one, mul_zero, add_zero, f2_add_self]
          · intro a b _ _ ha hb
            rw [sympJ_symm, sympJ_add_right, sympJ_symm k x' a, sympJ_symm k x' b, ha, hb, add_zero]
          · intro c a _ ha
            rw [sympJ_symm, sympJ_smul_right, sympJ_symm k x' a, ha, mul_zero]
        have hx_eq : x = x' + (sympJ k w₀ x • u₀ + sympJ k u₀ x • w₀) := by
          funext i; simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : sympJ k w₀ x * u₀ i + sympJ k w₀ x * u₀ i = 0 := f2_add_self _
          have h2 : sympJ k u₀ x * w₀ i + sympJ k u₀ x * w₀ i = 0 := f2_add_self _
          calc x i = x i + 0 + 0 := by ring
            _ = x i + (sympJ k w₀ x * u₀ i + sympJ k w₀ x * u₀ i) +
                  (sympJ k u₀ x * w₀ i + sympJ k u₀ x * w₀ i) := by rw [h1, h2]
            _ = x i + sympJ k w₀ x * u₀ i + sympJ k u₀ x * w₀ i +
                  (sympJ k w₀ x * u₀ i + sympJ k u₀ x * w₀ i) := by ring
        rw [hx_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hx'_in)
          (Submodule.mem_sup_right (P.add_mem (P.smul_mem _ (Submodule.subset_span (Set.mem_insert u₀ {w₀})))
            (P.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u₀ rfl)))))
      have hP_range : P = Submodule.span F2 (Set.range ![u₀, w₀]) := by
        dsimp only [P]; congr 1; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        tauto
      have hinf : V' ⊓ P = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z ⟨hz1, hz2⟩
        change z ∈ P at hz2
        rw [hP_range, Submodule.mem_span_range_iff_exists_fun] at hz2
        rcases hz2 with ⟨c, rfl⟩
        have hsum : (∑ t : Fin 2, c t • ![u₀, w₀] t) = c 0 • u₀ + c 1 • w₀ := by simp [Fin.sum_univ_two]
        rw [hsum] at hz1 ⊢
        have ho := hV'_orth _ hz1
        have hc1 : c 1 = 0 := by simpa [sympJ_add_right, sympJ_smul_right, huu0, huw1] using ho.1
        have hc0 : c 0 = 0 := by simpa [sympJ_add_right, sympJ_smul_right, hwu1, hww0] using ho.2
        rw [hc0, hc1]; simp
      have hP_dim : Module.finrank F2 P = 2 := by
        rw [hP_range]
        have hli : LinearIndependent F2 ![u₀, w₀] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have h0 : c 0 • u₀ + c 1 • w₀ = 0 := by simpa [Fin.sum_univ_two] using hc
          have h1 : sympJ k u₀ (c 0 • u₀ + c 1 • w₀) = 0 := by rw [h0]; simp [sympJ, sympPair]
          have h2 : sympJ k w₀ (c 0 • u₀ + c 1 • w₀) = 0 := by rw [h0]; simp [sympJ, sympPair]
          simp only [sympJ_add_right, sympJ_smul_right, huu0, huw1, hwu1, hww0, mul_zero, mul_one,
            zero_add, add_zero] at h1 h2
          intro t; fin_cases t <;> assumption
        rw [finrank_span_eq_card hli]; simp
      have hdim_drop : Module.finrank F2 V' + 2 = d := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq V' P
        rw [hsup, hinf, finrank_bot, add_zero, hP_dim, hd] at h; exact h.symm
      have hrad_eq : V' ⊓ sympPerp V' = V ⊓ sympPerp V := by
        ext z; constructor
        · rintro ⟨⟨hzV, hzP⟩, hzV'⟩
          refine ⟨hzV, fun x hx => ?_⟩
          rw [← hsup] at hx
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
          rw [sympJ_symm, sympJ_add_right, sympJ_symm k z a, sympJ_symm k z b, hzV' a ha, hzP b hb, add_zero]
        · rintro ⟨hzV, hzV0⟩
          exact ⟨⟨hzV, fun x hx => hzV0 x (hP_le hx)⟩, fun x hx => hzV0 x (hV'_le hx)⟩
      obtain ⟨r', u', w', hr', hu', hw', huu', hww', huw'⟩ :=
        ih (Module.finrank F2 V') (by omega) V' rfl
      refine ⟨r' + 1, Fin.cons u₀ u', Fin.cons w₀ w', by rw [hrad_eq] at hr'; omega,
        Fin.cases hu₀ (fun a => hV'_le (hu' a)), Fin.cases hw₀ (fun a => hV'_le (hw' a)), ?_, ?_, ?_⟩
      · intro a b; cases a using Fin.cases <;> cases b using Fin.cases
        · exact huu0
        · exact (hV'_orth _ (hu' _)).1
        · rw [sympJ_symm]; exact (hV'_orth _ (hu' _)).1
        · exact huu' _ _
      · intro a b; cases a using Fin.cases <;> cases b using Fin.cases
        · exact hww0
        · exact (hV'_orth _ (hw' _)).2
        · rw [sympJ_symm]; exact (hV'_orth _ (hw' _)).2
        · exact hww' _ _
      · intro a b; cases a using Fin.cases <;> cases b using Fin.cases
        · simp [huw1]
        · simp [Ne.symm (Fin.succ_ne_zero _), (hV'_orth _ (hw' _)).1]
        · simp [Fin.succ_ne_zero, sympJ_symm, (hV'_orth _ (hu' _)).2]
        · simp [huw' _ _, Fin.succ_inj]

/-- **HEADLINE SHARP CODIMENSION BOUND FOR ALL-`t` QUADRATIC-PAIR ELEMENTARY SYMMETRIC POLYNOMIALS:**
For EVERY `k ≥ 1` and EVERY `1 ≤ t ≤ k` (NOT just powers of 2!):
  **`k - t + 1 ≤ affDegCodim (quadPairElemSymm k t) (2 * t)`**! -/
theorem quadPairElemSymm_affDegCodim_ge {k t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k) :
    k - t + 1 ≤ affDegCodim (quadPairElemSymm k t) (2 * t) := by
  classical
  have hspec := affDegCodim_spec (quadPairElemSymm k t) (2 * t)
  set c := affDegCodim (quadPairElemSymm k t) (2 * t)
  rcases hspec with ⟨a, V, hdim, hpoly⟩
  rw [Module.finrank_fin_fun] at hdim
  obtain ⟨r, u, w, hr, hu, hw, huu, hww, huw⟩ :=
    exists_sympJ_pairs_in_subspace (Module.finrank F2 V) V rfl
  have hrad_le : Module.finrank F2 ↥(V ⊓ sympPerp V) ≤ Module.finrank F2 (sympPerp V) :=
    Submodule.finrank_mono inf_le_right
  have hperp := finrank_sympPerp_add_eq V
  have hr_lt_t : r < t := by
    by_contra hge; push Not at hge
    let u' : Fin t → Fin (2 * k) → F2 := fun i => u ⟨i.val, lt_of_lt_of_le i.isLt hge⟩
    let w' : Fin t → Fin (2 * k) → F2 := fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hge⟩
    let v : Fin (2 * t) → Fin (2 * k) → F2 := fun q =>
      if q.val % 2 = 0 then u' ⟨q.val / 2, by omega⟩ else w' ⟨q.val / 2, by omega⟩
    have hv_V : ∀ q : Fin (2 * t), v q ∈ V := fun q => by
      dsimp only [v]; split_ifs
      · exact hu _
      · exact hw _
    have hpf1 : iterDirDeriv (List.ofFn v) (quadPairElemSymm k t) a = 1 := by
      rw [iterDirDeriv_quadPairElemSymm_eq_pfaffianMod2 k t v a]
      exact pfaffianMod2_sympJ_eq_one t u' w'
        (fun i j => huu _ _) (fun i j => hww _ _)
        (fun i j => by rw [huw _ _]; simp [Fin.ext_iff])
    let vV : Fin (2 * t) → V := fun q => ⟨v q, hv_V q⟩
    have hshift_deriv : ∀ (ls : List V) (y : V),
        iterDirDeriv ls (fun z : V => quadPairElemSymm k t (a + z.val)) y =
          iterDirDeriv (ls.map Subtype.val) (quadPairElemSymm k t) (a + y.val) := by
      intro ls; induction ls with
      | nil => intro y; rfl
      | cons l ls ih =>
        intro y; simp only [List.map_cons, iterDirDeriv, dirDeriv, ih]
        rw [Submodule.coe_add, add_assoc]
    have hpf0 : iterDirDeriv (List.ofFn v) (quadPairElemSymm k t) a = 0 := by
      have hmap : (List.ofFn vV).map Subtype.val = List.ofFn v := by rw [List.map_ofFn]; rfl
      have h1 := hshift_deriv (List.ofFn vV) 0
      simp only [hmap, ZeroMemClass.coe_zero, add_zero] at h1
      rw [← h1]
      exact iterDirDeriv_isSumOfAffineProducts_eq_zero hpoly (List.ofFn vV) (by simp; omega) 0
    rw [hpf0] at hpf1; exact zero_ne_one hpf1
  omega

end Part2A_AllTQuadraticPairPfaffian

/-! ### Part 2B: Exact 5-Line Block-Symplectic Annihilator Theorem (`m * dim(A(W)) ≤ c`) -/

section Part2B_BlockSymplecticAnnihilator

/-- Block-symplectic annihilator `A(W) := {λ ∈ 𝔽₂^k : (∑_j λ_j B_j)|_W ≡ 0}` of a subspace
`W ≤ (Fin k → Fin (2 * m) → F2)` on `k` disjoint symplectic blocks of dimension `2m`. -/
def blockSympAnnihilator {k m : ℕ} (W : Submodule F2 (Fin k → Fin (2 * m) → F2)) :
    Submodule F2 (Fin k → F2) where
  carrier := {lam | ∀ x ∈ W, ∀ y ∈ W, ∑ j : Fin k, lam j * sympJ m (x j) (y j) = 0}
  add_mem' := fun {a b} ha hb x hx y hy => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha x hx y hy, hb x hx y hy, add_zero]
  zero_mem' := fun _ _ _ _ => by simp
  smul_mem' := fun c {a} ha x hx y hy => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha x hx y hy, mul_zero]

private def blockDot {k m : ℕ} (x y : Fin k → Fin (2 * m) → F2) : F2 :=
  ∑ j : Fin k, f2Dot (x j) (y j)

private def blockDotPerp {k m : ℕ} (W : Submodule F2 (Fin k → Fin (2 * m) → F2)) :
    Submodule F2 (Fin k → Fin (2 * m) → F2) where
  carrier := {z | ∀ x ∈ W, blockDot x z = 0}
  add_mem' := fun {a b} ha hb x hx => by
    have h : blockDot x (a + b) = blockDot x a + blockDot x b := by
      simp only [blockDot, f2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h, ha x hx, hb x hx, add_zero]
  zero_mem' := fun _ _ => by simp [blockDot, f2Dot]
  smul_mem' := fun c {a} ha x hx => by
    have h : blockDot x (c • a) = c * blockDot x a := by
      simp only [blockDot, f2Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h, ha x hx, mul_zero]

private lemma finrank_blockDotPerp_add_eq {k m : ℕ}
    (W : Submodule F2 (Fin k → Fin (2 * m) → F2)) :
    Module.finrank F2 (blockDotPerp W) + Module.finrank F2 W = 2 * k * m := by
  let Φ : (Fin k → Fin (2 * m) → F2) →ₗ[F2] (W →ₗ[F2] F2) :=
    { toFun := fun z =>
        { toFun := fun x => blockDot x.1 z
          map_add' := fun a b => by
            simp only [blockDot, f2Dot, Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c a => by
            simp only [blockDot, f2Dot, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun z₁ z₂ => by
        ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, blockDot, f2Dot,
          Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, blockDot, f2Dot,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring }
  have hker : LinearMap.ker Φ = blockDotPerp W := by
    ext z; simp only [LinearMap.mem_ker, blockDotPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply]
    exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.1 x.2⟩
  have hsurj : Function.Surjective Φ := by
    intro ψ
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    let e := Submodule.prodEquivOfIsCompl W U hU
    let ψext : (Fin k → Fin (2 * m) → F2) →ₗ[F2] F2 :=
      ψ.comp ((LinearMap.fst F2 W U).comp e.symm.toLinearMap)
    let z₀ : Fin k → Fin (2 * m) → F2 := fun j i => ψext (Pi.single j (Pi.single i 1))
    refine ⟨z₀, ?_⟩
    ext x
    change blockDot x.1 z₀ = ψ x
    have hdecomp : x.1 = ∑ j : Fin k, ∑ i : Fin (2 * m), x.1 j i • Pi.single j (Pi.single i (1 : F2)) := by
      funext j i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [hi']
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro j' _ hj'
        exact Finset.sum_eq_zero fun i' _ => by simp [Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    have hmap : ψext x.1 = blockDot x.1 z₀ := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [z₀]
    rw [← hmap]
    have hx_eq : e.symm x.1 = (x, 0) := by apply e.injective; rw [e.apply_symm_apply]; simp [e]
    simp only [ψext, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx_eq, LinearMap.fst_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq] at hrank
  have hdimV : Module.finrank F2 (Fin k → Fin (2 * m) → F2) = 2 * k * m := by
    rw [Module.finrank_pi_fintype F2, Finset.sum_congr rfl fun _ _ => Module.finrank_fin_fun F2]
    simp; ring
  rw [hdimV] at hrank
  omega

/-- Coordinate-restriction RREF pivot extraction: for ANY subspace `A ≤ (Fin k → F2)`, there exists
a pivot coordinate set `P : Finset (Fin k)` of cardinality `Module.finrank F2 A` such that
restriction `A →ₗ[F2] (P → F2)` is bijective! -/
private lemma exists_pivot_finset {k : ℕ} (A : Submodule F2 (Fin k → F2)) :
    ∃ (P : Finset (Fin k)), P.card = Module.finrank F2 A ∧
      ∀ j : P, ∃ lam ∈ A, lam j.1 = 1 ∧ ∀ j' : P, j' ≠ j → lam j'.1 = 0 := by
  classical
  let res : Finset (Fin k) → (A →ₗ[F2] (Fin k → F2)) := fun S =>
    { toFun := fun a j => if j ∈ S then a.1 j else 0
      map_add' := fun a b => by funext j; by_cases hj : j ∈ S <;> simp [hj]
      map_smul' := fun c a => by funext j; by_cases hj : j ∈ S <;> simp [hj] }
  have hex : ∃ n : ℕ, ∃ S : Finset (Fin k), S.card = n ∧ LinearMap.ker (res S) = ⊥ := by
    refine ⟨k, Finset.univ, Fintype.card_fin k, ?_⟩
    rw [Submodule.eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker] at ha
    apply Subtype.ext; funext j
    have := congrFun ha j
    simpa [res] using this
  let n₀ := Nat.find hex
  obtain ⟨P, hPcard, hPker⟩ := Nat.find_spec hex
  -- Define the restricted map `resP : A →ₗ[F2] (P → F2)`.
  let resP : A →ₗ[F2] (P → F2) :=
    { toFun := fun a j => a.1 j.1
      map_add' := fun a b => by funext j; rfl
      map_smul' := fun c a => by funext j; rfl }
  have hresP_inj : Function.Injective resP := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker] at ha
    have ha' : a ∈ LinearMap.ker (res P) := by
      rw [LinearMap.mem_ker]; funext j
      change (if j ∈ P then a.1 j else 0) = 0
      split_ifs with hj
      · exact congrFun ha ⟨j, hj⟩
      · rfl
    rw [hPker] at ha'; exact ha'
  have hA_le_P : Module.finrank F2 A ≤ P.card := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hresP_inj
    have h2 : Module.finrank F2 (P → F2) = P.card := by
      rw [Module.finrank_pi]; simp
    omega
  have hP_le_A : P.card ≤ Module.finrank F2 A := by
    by_contra hgt
    have hlt : Module.finrank F2 (LinearMap.range resP) < Module.finrank F2 (P → F2) := by
      have h1 : Module.finrank F2 (LinearMap.range resP) = Module.finrank F2 A :=
        (LinearEquiv.ofInjective resP hresP_inj).finrank_eq.symm
      have h2 : Module.finrank F2 (P → F2) = P.card := by rw [Module.finrank_pi]; simp
      omega
    have hne_top : LinearMap.range resP ≠ ⊤ := fun htop => by
      rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range resP)
    have hU_ne_bot : U ≠ ⊥ := fun hbot => hne_top (by
      have := hU.sup_eq_top; rw [hbot, sup_bot_eq] at this; exact this)
    obtain ⟨u₀, hu₀, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne_bot
    -- Construct a linear functional `φ : (P → F2) →ₗ[F2] F2` vanishing on `range resP` with `φ u₀ = 1`!
    obtain ⟨V, hV⟩ := Submodule.exists_isCompl (Submodule.span F2 ({u₀} : Set (P → F2)))
    let e1 := Submodule.prodEquivOfIsCompl (LinearMap.range resP) U hU
    -- Even simpler: pick any `v : P → F2` not in `range resP`, extend a basis, OR use `dual_finrank_eq`!
    -- Direct 4-line dual-annihilator existence:
    let evalDual : (P → F2) →ₗ[F2] (LinearMap.range resP →ₗ[F2] F2) :=
      { toFun := fun α =>
          { toFun := fun x => ∑ j : P, α j * x.1 j
            map_add' := fun a b => by simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c a => by
              simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring }
        map_add' := fun α β => by
          ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
            add_mul, Finset.sum_add_distrib]
        map_smul' := fun c α => by
          ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring }
    have hker_pos : 0 < Module.finrank F2 (LinearMap.ker evalDual) := by
      have hr := LinearMap.finrank_range_add_finrank_ker evalDual
      have hle : Module.finrank F2 (LinearMap.range evalDual) ≤
          Module.finrank F2 (LinearMap.range resP →ₗ[F2] F2) := Submodule.finrank_le _
      rw [Subspace.dual_finrank_eq] at hle
      omega
    have hker_ne : LinearMap.ker evalDual ≠ ⊥ := fun hbot => by
      rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨α, hα_ker, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hex_j : ∃ j₀ : P, α j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hα_ne (funext hall)
    rcases hex_j with ⟨j₀, hj₀⟩
    have hαj₀ : α j₀ = 1 := (f2_eq_zero_or_one _).resolve_left hj₀
    -- Show `LinearMap.ker (res (P.erase j₀.1)) = ⊥`, contradicting minimality of `P.card = n₀`!
    have hker_er : LinearMap.ker (res (P.erase j₀.1)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro a ha
      rw [LinearMap.mem_ker] at ha
      have ha_other : ∀ j : P, j ≠ j₀ → a.1 j.1 = 0 := fun j hj => by
        have hmem : j.1 ∈ P.erase j₀.1 := Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h), j.2⟩
        have := congrFun ha j.1
        change (if j.1 ∈ P.erase j₀.1 then a.1 j.1 else 0) = 0 at this
        rw [if_pos hmem] at this
        exact this
      have horth : ∑ j : P, α j * a.1 j.1 = 0 := by
        have h0 := LinearMap.mem_ker.mp hα_ker
        have := LinearMap.ext_iff.mp h0 ⟨resP a, ⟨a, rfl⟩⟩
        simpa [evalDual, resP] using this
      have haj₀ : a.1 j₀.1 = 0 := by
        rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [ha_other j hj, mul_zero])
          (fun h => absurd (Finset.mem_univ j₀) h), hαj₀, one_mul] at horth
        exact horth
      have haP : a ∈ LinearMap.ker (res P) := by
        rw [LinearMap.mem_ker]; funext j
        change (if j ∈ P then a.1 j else 0) = 0
        split_ifs with hj
        · by_cases heq : j = j₀.1
          · rw [heq]; exact haj₀
          · exact ha_other ⟨j, hj⟩ (fun h => heq (congrArg Subtype.val h))
        · rfl
      rw [hPker] at haP; exact haP
    have hcard_lt : (P.erase j₀.1).card < n₀ := by
      rw [Finset.card_erase_of_mem j₀.2, hPcard]; have : 0 < P.card := Finset.card_pos.mpr ⟨j₀.1, j₀.2⟩; omega
    exact Nat.find_min hex hcard_lt ⟨P.erase j₀.1, rfl, hker_er⟩
  have hPeq : P.card = Module.finrank F2 A := le_antisymm hP_le_A hA_le_P
  have hresP_surj : Function.Surjective resP := by
    have hdim_eq : Module.finrank F2 A = Module.finrank F2 (P → F2) := by
      rw [Module.finrank_pi]; simp [hPeq]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hresP_inj
  refine ⟨P, hPeq, fun j => ?_⟩
  obtain ⟨⟨lam, hlam⟩, hEq⟩ := hresP_surj (Pi.single j (1 : F2))
  refine ⟨lam, hlam, ?_, fun j' hj' => ?_⟩
  · have := congrFun hEq j; simpa [resP] using this
  · have := congrFun hEq j'; simpa [resP, Pi.single_apply, hj'] using this

/-- **HEADLINE 5-LINE BLOCK-SYMPLECTIC ANNIHILATOR THEOREM (`block_symplectic_annihilator_dim_bound`):**
For ANY `k, m : ℕ` and ANY subspace `W ≤ (Fin k → Fin (2 * m) → F2)` of codimension
`c := 2 * k * m - Module.finrank F2 W`:
  **`m * Module.finrank F2 (blockSympAnnihilator W) ≤ 2 * k * m - Module.finrank F2 W`**
(equivalently `Module.finrank F2 W + m * Module.finrank F2 (blockSympAnnihilator W) ≤ 2 * k * m`),
certifying that any `k`-shared-gate DAG degree bound MUST scale at least linearly (`Ω(k)`)! -/
theorem block_symplectic_annihilator_dim_bound {k m : ℕ}
    (W : Submodule F2 (Fin k → Fin (2 * m) → F2)) :
    Module.finrank F2 W + m * Module.finrank F2 (blockSympAnnihilator W) ≤ 2 * k * m := by
  classical
  let A := blockSympAnnihilator W
  obtain ⟨P, hPcard, hPbasis⟩ := exists_pivot_finset A
  choose lam hlam_mem hlam_diag hlam_off using hPbasis
  -- Block projection `π j : W →ₗ[F2] (Fin (2 * m) → F2)` and its range `πW j`!
  let π : Fin k → ((Fin k → Fin (2 * m) → F2) →ₗ[F2] (Fin (2 * m) → F2)) :=
    fun j => LinearMap.proj j
  let πW : Fin k → Submodule F2 (Fin (2 * m) → F2) := fun j => W.map (π j)
  -- Helper: standard `f2Dot`-orthogonal complement on `Fin (2 * m) → F2`.
  let dPerp : Submodule F2 (Fin (2 * m) → F2) → Submodule F2 (Fin (2 * m) → F2) := fun U =>
    { carrier := {y | ∀ x ∈ U, f2Dot x y = 0}
      add_mem' := fun {a b} ha hb x hx => by
        have h : f2Dot x (a + b) = f2Dot x a + f2Dot x b := by
          simp only [f2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [h, ha x hx, hb x hx, add_zero]
      zero_mem' := fun _ _ => by simp [f2Dot]
      smul_mem' := fun c {a} ha x hx => by
        have h : f2Dot x (c • a) = c * f2Dot x a := by
          simp only [f2Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h, ha x hx, mul_zero] }
  have hdPerp_dim : ∀ U : Submodule F2 (Fin (2 * m) → F2),
      Module.finrank F2 (dPerp U) + Module.finrank F2 U = 2 * m := by
    intro U
    have hsw : sympPerp U = (dPerp U).comap (swapPairsEquiv m).toLinearMap := by
      ext y; simp only [sympPerp, dPerp, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      exact forall₂_congr fun x _ => by rw [sympJ_eq_f2Dot_swap]
    have heq : Module.finrank F2 (sympPerp U) = Module.finrank F2 (dPerp U) := by
      rw [hsw]
      let e := Submodule.equivMapOfInjective (swapPairsEquiv m).symm.toLinearMap
        (swapPairsEquiv m).symm.injective (dPerp U)
      have hmap : (dPerp U).map (swapPairsEquiv m).symm.toLinearMap =
          (dPerp U).comap (swapPairsEquiv m).toLinearMap := by
        ext y; simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa using hz
        · intro hy; exact ⟨swapPairsEquiv m y, hy, (swapPairsEquiv m).symm_apply_apply y⟩
      rw [← hmap]; exact e.finrank_eq.symm
    have hsp := finrank_sympPerp_add_eq U
    omega
  -- Inequality 1: `∑ j : P, finrank (πW j.1) ≤ finrank (blockDotPerp W)`.
  let πP : blockDotPerp W →ₗ[F2] (P → Fin (2 * m) → F2) :=
    { toFun := fun z j => z.1 j.1
      map_add' := fun a b => by funext j; rfl
      map_smul' := fun c a => by funext j; rfl }
  let Ψ₁ : (∀ j : P, πW j.1) →ₗ[F2] (P → Fin (2 * m) → F2) :=
    { toFun := fun f j => swapPairsEquiv m (f j).1
      map_add' := fun a b => by funext j; simp
      map_smul' := fun c a => by funext j; simp }
  have hΨ₁_inj : Function.Injective Ψ₁ := by
    intro a b hEq
    funext j
    apply Subtype.ext
    exact (swapPairsEquiv m).injective (congrFun hEq j)
  have hΨ₁_le : LinearMap.range Ψ₁ ≤ LinearMap.range πP := by
    rintro _ ⟨f, rfl⟩
    -- For each `j : P`, choose `y_j ∈ W` with `y_j j.1 = (f j).1`.
    have hy_ex : ∀ j : P, ∃ y ∈ W, y j.1 = (f j).1 := fun j => (f j).2
    choose y hy_mem hy_eq using hy_ex
    -- Construct `z := ∑ j : P, J_{lam j}(y j) ∈ blockDotPerp W`!
    let Jlam : P → (Fin k → Fin (2 * m) → F2) → (Fin k → Fin (2 * m) → F2) :=
      fun j v r => lam j r • swapPairsEquiv m (v r)
    let z : Fin k → Fin (2 * m) → F2 := fun r => ∑ j : P, Jlam j (y j) r
    have hz_mem : z ∈ blockDotPerp W := by
      intro x hx
      unfold blockDot
      have h1 : (∑ r : Fin k, f2Dot (x r) (z r)) =
          ∑ j : P, ∑ r : Fin k, lam j r * sympJ m (x r) (y j r) := by
        have hdot : ∀ r : Fin k, f2Dot (x r) (z r) =
            ∑ j : P, lam j r * sympJ m (x r) (y j r) := fun r => by
          simp only [z, Jlam, f2Dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sympJ_eq_f2Dot_swap, f2Dot, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [Finset.sum_congr rfl fun r _ => hdot r, Finset.sum_comm]
      rw [h1]
      exact Finset.sum_eq_zero fun j _ => hlam_mem j x hx (y j) (hy_mem j)
    refine ⟨⟨z, hz_mem⟩, ?_⟩
    funext j'
    change (∑ j : P, lam j j'.1 • swapPairsEquiv m (y j j'.1)) = swapPairsEquiv m (f j').1
    rw [Finset.sum_eq_single j' (fun j _ hj => by rw [hlam_off j j' (Ne.symm hj), zero_smul])
      (fun h => absurd (Finset.mem_univ j') h), hlam_diag j', one_smul, hy_eq j']
  have hineq1 : (∑ j : P, Module.finrank F2 (πW j.1)) ≤ Module.finrank F2 (blockDotPerp W) := by
    have h1 : Module.finrank F2 (∀ j : P, πW j.1) = ∑ j : P, Module.finrank F2 (πW j.1) :=
      Module.finrank_pi_fintype F2
    have h2 : Module.finrank F2 (∀ j : P, πW j.1) = Module.finrank F2 (LinearMap.range Ψ₁) :=
      (LinearEquiv.ofInjective Ψ₁ hΨ₁_inj).finrank_eq
    have h3 : Module.finrank F2 (LinearMap.range Ψ₁) ≤ Module.finrank F2 (LinearMap.range πP) :=
      Submodule.finrank_mono hΨ₁_le
    have h4 : Module.finrank F2 (LinearMap.range πP) ≤ Module.finrank F2 (blockDotPerp W) :=
      LinearMap.finrank_range_le πP
    omega
  -- Inequality 2: `∑ j : P, finrank (dPerp (πW j.1)) ≤ finrank (blockDotPerp W)`.
  let Ψ₂ : (∀ j : P, dPerp (πW j.1)) →ₗ[F2] blockDotPerp W :=
    { toFun := fun g =>
        ⟨fun r => if hr : r ∈ P then (g ⟨r, hr⟩).1 else 0, by
          intro x hx
          unfold blockDot
          refine Finset.sum_eq_zero fun r _ => ?_
          dsimp only
          split_ifs with hr
          · exact (g ⟨r, hr⟩).2 (x r) ⟨x, hx, rfl⟩
          · simp [f2Dot]⟩
      map_add' := fun a b => by
        apply Subtype.ext; funext r
        change (if hr : r ∈ P then ((a + b) ⟨r, hr⟩).1 else 0) =
          (if hr : r ∈ P then (a ⟨r, hr⟩).1 else 0) + (if hr : r ∈ P then (b ⟨r, hr⟩).1 else 0)
        by_cases hr : r ∈ P <;> simp [hr]
      map_smul' := fun c a => by
        apply Subtype.ext; funext r
        change (if hr : r ∈ P then ((c • a) ⟨r, hr⟩).1 else 0) =
          c • (if hr : r ∈ P then (a ⟨r, hr⟩).1 else 0)
        by_cases hr : r ∈ P <;> simp [hr] }
  have hΨ₂_inj : Function.Injective Ψ₂ := by
    intro a b hEq
    funext j
    apply Subtype.ext
    have h := congrFun (congrArg Subtype.val hEq) j.1
    simpa [Ψ₂, j.2] using h
  have hineq2 : (∑ j : P, Module.finrank F2 (dPerp (πW j.1))) ≤ Module.finrank F2 (blockDotPerp W) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hΨ₂_inj
    rwa [Module.finrank_pi_fintype F2] at h1
  -- Combine Inequality 1 + Inequality 2 + `finrank_blockDotPerp_add_eq`!
  have hsum_2m : (∑ j : P, Module.finrank F2 (πW j.1)) +
      (∑ j : P, Module.finrank F2 (dPerp (πW j.1))) = 2 * (m * P.card) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j : P, Module.finrank F2 (πW j.1) + Module.finrank F2 (dPerp (πW j.1)) = 2 * m :=
      fun j => by have := hdPerp_dim (πW j.1); omega
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul]; ring
  have hperp := finrank_blockDotPerp_add_eq W
  change Module.finrank F2 W + m * Module.finrank F2 A ≤ 2 * k * m
  rw [← hPcard]
  omega

/-- **HEADLINE COMBINED PART 2 SHARPNESS THEOREM (`all_t_quadratic_pair_pfaffian_and_block_symplectic_annihilator`):**
Bundles BOTH exact sharpness theorems certifying tightness of `(k + 1) * R` degree scaling:
1. All-`t` Quadratic-Pair Pfaffian identity `iterDirDeriv (List.ofFn w) (quadPairElemSymm k t) x = pfaffianMod2 (sympJ k)`
   for EVERY `k, t : ℕ`,
2. Sharp codimension lower bound `k - t + 1 ≤ affDegCodim (quadPairElemSymm k t) (2 * t)` for EVERY `1 ≤ t ≤ k`,
3. Exact 5-line Block-Symplectic Annihilator bound `Module.finrank F2 W + m * Module.finrank F2 (blockSympAnnihilator W) ≤ 2 * k * m`
   for EVERY `k, m : ℕ` and EVERY subspace `W ≤ (Fin k → Fin (2 * m) → F2)`! -/
theorem all_t_quadratic_pair_pfaffian_and_block_symplectic_annihilator :
    (∀ (k t : ℕ) (w : Fin (2 * t) → Fin (2 * k) → F2) (x : Fin (2 * k) → F2),
      iterDirDeriv (List.ofFn w) (quadPairElemSymm k t) x =
        pfaffianMod2 (fun r s => sympJ k (w r) (w s))) ∧
    (∀ {k t : ℕ}, 1 ≤ t → t ≤ k →
      k - t + 1 ≤ affDegCodim (quadPairElemSymm k t) (2 * t)) ∧
    (∀ {k m : ℕ} (W : Submodule F2 (Fin k → Fin (2 * m) → F2)),
      Module.finrank F2 W + m * Module.finrank F2 (blockSympAnnihilator W) ≤ 2 * k * m) :=
  ⟨iterDirDeriv_quadPairElemSymm_eq_pfaffianMod2,
   fun ht1 htk => quadPairElemSymm_affDegCodim_ge ht1 htk,
   fun W => block_symplectic_annihilator_dim_bound W⟩

end Part2B_BlockSymplecticAnnihilator

end Part2_PfaffianAndBlockSymplecticAnnihilator

/-! ============================================================================
    PART 3: `MOD_3` UNIVERSAL SELF-COMPLEMENTARITY REDUCTION, 1-AND `𝔽_4^*` MERGE,
            EXACT `L^∧(MOD_3)` FOR `n = 1..5`, & 6-LINE GOWERS `U^{d+1}` SUBSPACE BOUNDS
    ============================================================================ -/

section Part3_Mod3AndGowersBounds

section Part3A_Mod3MergeSelfCompAndExactSmallN

/-- Exact mod-3 Hamming-weight indicator `mod3Ind n r x = 1` iff `|x| ≡ r (mod 3)`. -/
def mod3Ind (n r : ℕ) (x : Fin n → F2) : F2 :=
  if hammingWeight x % 3 = r % 3 then 1 else 0

lemma mod3Ind_mod (n r : ℕ) : mod3Ind n r = mod3Ind n (r % 3) := by
  funext x; simp [mod3Ind]

lemma hammingWeight_eq_sum {n : ℕ} (x : Fin n → F2) :
    hammingWeight x = ∑ i : Fin n, if x i = 1 then 1 else 0 := by
  unfold hammingWeight
  rw [Finset.card_filter]

lemma hammingWeight_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → F2) :
    hammingWeight (fun i => x (σ i)) = hammingWeight x := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
  exact Equiv.sum_comp σ (fun i => if x i = 1 then 1 else 0)

lemma mod3Ind_comp_perm {n r : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → F2) :
    mod3Ind n r (fun i => x (σ i)) = mod3Ind n r x := by
  simp [mod3Ind, hammingWeight_comp_perm]

lemma hammingWeight_add_ones {n : ℕ} (x : Fin n → F2) :
    hammingWeight (fun i => x i + 1) + hammingWeight x = n := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum, ← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin n, (if x i + 1 = 1 then (1 : ℕ) else 0) + (if x i = 1 then 1 else 0) = 1 := by
    intro i
    rcases f2_eq_zero_or_one (x i) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  simp

/-- Left projection `(Fin (n₁ + n₂) → F2) →ₗ[F2] (Fin n₁ → F2)`. -/
def projLeft (n₁ n₂ : ℕ) : (Fin (n₁ + n₂) → F2) →ₗ[F2] (Fin n₁ → F2) where
  toFun x i := x (Fin.castAdd n₂ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right projection `(Fin (n₁ + n₂) → F2) →ₗ[F2] (Fin n₂ → F2)`. -/
def projRight (n₁ n₂ : ℕ) : (Fin (n₁ + n₂) → F2) →ₗ[F2] (Fin n₂ → F2) where
  toFun x i := x (Fin.natAdd n₁ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma hammingWeight_split {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → F2) :
    hammingWeight x = hammingWeight (projLeft n₁ n₂ x) + hammingWeight (projRight n₁ n₂ x) := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum, hammingWeight_eq_sum]
  exact Fin.sum_univ_add (fun i : Fin (n₁ + n₂) => if x i = 1 then 1 else 0)

private lemma mod3_f4_merge_fin3 (a b r e : Fin 3) :
    (if (a.val + b.val) % 3 = r.val then (1 : F2) else 0) =
      ((if a.val = (e.val + 1) % 3 then (1 : F2) else 0) +
        (if b.val = (r.val + 3 - (e.val + 1) % 3) % 3 then (1 : F2) else 0) + 1) *
      ((if a.val = (e.val + 2) % 3 then (1 : F2) else 0) +
        (if b.val = (r.val + 3 - (e.val + 2) % 3) % 3 then (1 : F2) else 0) + 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases e <;> decide

/-- **Exact Pointwise 1-AND `𝔽_4^*` Merge Identity (`mod3Ind_one_and_f4_merge_identity`):**
For EVERY split `n₁ + n₂`, target residue `r`, and excluded left residue `e₁`, letting
`i₀ = (e₁ + 1) % 3`, `i₁ = (e₁ + 2) % 3`, `j₀ = (r % 3 + 3 - i₀) % 3`, `j₁ = (r % 3 + 3 - i₁) % 3`:
  `mod3Ind (n₁ + n₂) r x = (mod3Ind n₁ i₀ xL + mod3Ind n₂ j₀ xR + 1) * (mod3Ind n₁ i₁ xL + mod3Ind n₂ j₁ xR + 1)`. -/
theorem mod3Ind_one_and_f4_merge_identity (n₁ n₂ r e₁ : ℕ) (x : Fin (n₁ + n₂) → F2) :
    let i₀ := (e₁ + 1) % 3
    let i₁ := (e₁ + 2) % 3
    let j₀ := (r % 3 + 3 - i₀) % 3
    let j₁ := (r % 3 + 3 - i₁) % 3
    mod3Ind (n₁ + n₂) r x =
      (mod3Ind n₁ i₀ (projLeft n₁ n₂ x) + mod3Ind n₂ j₀ (projRight n₁ n₂ x) + 1) *
      (mod3Ind n₁ i₁ (projLeft n₁ n₂ x) + mod3Ind n₂ j₁ (projRight n₁ n₂ x) + 1) := by
  dsimp only
  unfold mod3Ind
  rw [hammingWeight_split x]
  set a : Fin 3 := ⟨hammingWeight (projLeft n₁ n₂ x) % 3, Nat.mod_lt _ (by norm_num)⟩
  set b : Fin 3 := ⟨hammingWeight (projRight n₁ n₂ x) % 3, Nat.mod_lt _ (by norm_num)⟩
  set rm : Fin 3 := ⟨r % 3, Nat.mod_lt _ (by norm_num)⟩
  set em : Fin 3 := ⟨e₁ % 3, Nat.mod_lt _ (by norm_num)⟩
  have h1 : (hammingWeight (projLeft n₁ n₂ x) + hammingWeight (projRight n₁ n₂ x)) % 3 =
      (a.val + b.val) % 3 := by simp [a, b, Nat.add_mod]
  have hi₀ : (e₁ + 1) % 3 = (em.val + 1) % 3 := by simp [em, Nat.add_mod]
  have hi₁ : (e₁ + 2) % 3 = (em.val + 2) % 3 := by simp [em, Nat.add_mod]
  have hmod : ∀ u : ℕ, (u % 3) % 3 = u % 3 := fun u => Nat.mod_mod_of_dvd u dvd_rfl
  rw [h1, hmod, hmod, hmod, hmod, hi₀, hi₁]
  exact mod3_f4_merge_fin3 a b rm em

/-- **Constructive 1-AND `𝔽_4^*` Merge `SharedMultFormula` (`mod3_one_and_f4_merge_formula`):**
Explicitly combines 4 half-size `SharedMultFormula` witnesses with **1 AND gate** (`T(2m) = 4 T(m) + 1`). -/
theorem mod3_one_and_f4_merge_formula (n₁ n₂ r e₁ : ℕ)
    (FL0 FL1 : SharedMultFormula (Fin n₁ → F2))
    (FR0 FR1 : SharedMultFormula (Fin n₂ → F2))
    (hL0 : FL0.eval = mod3Ind n₁ ((e₁ + 1) % 3))
    (hL1 : FL1.eval = mod3Ind n₁ ((e₁ + 2) % 3))
    (hR0 : FR0.eval = mod3Ind n₂ ((r % 3 + 3 - (e₁ + 1) % 3) % 3))
    (hR1 : FR1.eval = mod3Ind n₂ ((r % 3 + 3 - (e₁ + 2) % 3) % 3)) :
    ∃ F : SharedMultFormula (Fin (n₁ + n₂) → F2),
      F.eval = mod3Ind (n₁ + n₂) r ∧
      F.andSize = FL0.andSize + FL1.andSize + FR0.andSize + FR1.andSize + 1 := by
  let F : SharedMultFormula (Fin (n₁ + n₂) → F2) :=
    .mul
      (.xor (.xor (FL0.restrictAffine 0 (projLeft n₁ n₂)) (FR0.restrictAffine 0 (projRight n₁ n₂))) (.aff 0 1))
      (.xor (.xor (FL1.restrictAffine 0 (projLeft n₁ n₂)) (FR1.restrictAffine 0 (projRight n₁ n₂))) (.aff 0 1))
  refine ⟨F, ?_, ?_⟩
  · funext x
    simp only [F, SharedMultFormula.eval, SharedMultFormula.restrictAffine_eval, zero_add,
      LinearMap.zero_apply, hL0, hL1, hR0, hR1]
    exact (mod3Ind_one_and_f4_merge_identity n₁ n₂ r e₁ x).symm
  · simp only [F, SharedMultFormula.andSize, SharedMultFormula.restrictAffine_andSize]
    omega

/-- Affine difference map `x ↦ (x_0 + x_m, ..., x_{m-1} + x_m)` for Universal Self-Complementarity. -/
def diffLastMap (m : ℕ) : (Fin (m + 1) → F2) →ₗ[F2] (Fin m → F2) where
  toFun x i := x i.castSucc + x (Fin.last m)
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma hammingWeight_diffLastMap (m : ℕ) (x : Fin (m + 1) → F2) :
    (x (Fin.last m) = 0 → hammingWeight (diffLastMap m x) = hammingWeight x) ∧
    (x (Fin.last m) = 1 → hammingWeight (diffLastMap m x) + hammingWeight x = m + 1) := by
  have hsplit : hammingWeight x =
      (∑ i : Fin m, if x i.castSucc = 1 then 1 else 0) + (if x (Fin.last m) = 1 then 1 else 0) := by
    rw [hammingWeight_eq_sum, Fin.sum_univ_castSucc]
  constructor
  · intro h0
    rw [hsplit, hammingWeight_eq_sum]
    simp [diffLastMap, h0]
  · intro h1
    rw [hsplit, hammingWeight_eq_sum]
    simp only [diffLastMap, LinearMap.coe_mk, AddHom.coe_mk, h1, ↓reduceIte]
    have hsum : (∑ i : Fin m, if x i.castSucc + 1 = 1 then 1 else 0) +
        (∑ i : Fin m, if x i.castSucc = 1 then 1 else 0) = m := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin m,
          (if x i.castSucc + 1 = 1 then (1 : ℕ) else 0) + (if x i.castSucc = 1 then 1 else 0) = 1 := by
        intro i; rcases f2_eq_zero_or_one (x i.castSucc) with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      simp
    omega

/-- **Universal Self-Complementarity Pointwise Identity (`mod3Ind_selfComp_eq`):**
For EVERY `m : ℕ` (`n = m + 1`), `mod3Ind (m + 1) (3 - (m + 1) % 3) x = mod3Ind m (3 - (m + 1) % 3) (diffLastMap m x)`! -/
theorem mod3Ind_selfComp_eq (m : ℕ) (x : Fin (m + 1) → F2) :
    mod3Ind (m + 1) (3 - (m + 1) % 3) x =
      mod3Ind m (3 - (m + 1) % 3) (diffLastMap m x) := by
  unfold mod3Ind
  rcases f2_eq_zero_or_one (x (Fin.last m)) with h0 | h1
  · rw [(hammingWeight_diffLastMap m x).1 h0]
  · have hsum := (hammingWeight_diffLastMap m x).2 h1
    have hiff : hammingWeight x % 3 = (3 - (m + 1) % 3) % 3 ↔
        hammingWeight (diffLastMap m x) % 3 = (3 - (m + 1) % 3) % 3 := by omega
    simp only [hiff]

/-- **Universal Self-Complementarity Reduction (`mod3_self_complementarity_reduction`):**
For EVERY `n ≥ 2` and EVERY `G : SharedMultFormula (Fin (n - 1) → F2)` computing
`mod3Ind (n - 1) (3 - n % 3)`, there exists `F : SharedMultFormula (Fin n → F2)` computing
`mod3Ind n (3 - n % 3)` with `F.andSize ≤ G.andSize` (exact equality!). -/
theorem mod3_self_complementarity_reduction {n : ℕ} (hn : 2 ≤ n)
    (G : SharedMultFormula (Fin (n - 1) → F2))
    (hG : G.eval = mod3Ind (n - 1) (3 - n % 3)) :
    ∃ F : SharedMultFormula (Fin n → F2),
      F.eval = mod3Ind n (3 - n % 3) ∧ F.andSize ≤ G.andSize := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let F : SharedMultFormula (Fin (m + 1) → F2) := G.restrictAffine 0 (diffLastMap m)
  refine ⟨F, ?_, ?_⟩
  · funext x
    simp only [F, SharedMultFormula.restrictAffine_eval, zero_add]
    have hG' : G.eval = mod3Ind m (3 - (m + 1) % 3) := hG
    rw [hG', mod3Ind_selfComp_eq]
  · simp [F, SharedMultFormula.restrictAffine_andSize]

/-- Linear-time bottom-up DP computing the exact triple `(s(n,0), s(n,1), s(n,2))` achieved by
combining the 1-AND `𝔽_4^*` merge and Universal Self-Complementarity Reduction from `n = 1, 2`. -/
def mod3DPTripGet (t : ℕ × ℕ × ℕ) (r : ℕ) : ℕ :=
  match r % 3 with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

/-- Reverse-indexed DP table: `mod3DPList n` has length `n + 1`, with head = entry `n` and
offset `n - k` = entry `k`. -/
def mod3DPList : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 0, 0)]
  | 1 => [(0, 0, 0), (0, 0, 0)]
  | 2 => [(1, 0, 1), (0, 0, 0), (0, 0, 0)]
  | k + 3 =>
    let prev := mod3DPList (k + 2)
    let n := k + 3
    let q := n / 2
    let p := n - q
    let tPrev := prev.getD 0 (0, 0, 0)
    let tP := prev.getD ((k + 2) - p) (0, 0, 0)
    let tQ := prev.getD ((k + 2) - q) (0, 0, 0)
    let entry (r : ℕ) : ℕ :=
      let mCost (e : ℕ) : ℕ :=
        mod3DPTripGet tP ((e + 1) % 3) + mod3DPTripGet tP ((e + 2) % 3) +
        mod3DPTripGet tQ ((r % 3 + 3 - (e + 1) % 3) % 3) +
        mod3DPTripGet tQ ((r % 3 + 3 - (e + 2) % 3) % 3) + 1
      let bestM := min (mCost 0) (min (mCost 1) (mCost 2))
      if r % 3 = (3 - n % 3) % 3 then min (mod3DPTripGet tPrev r) bestM else bestM
    (entry 0, entry 1, entry 2) :: prev

/-- Computable DP upper bound `mod3UpperBound n r` on `L^∧(mod3Ind n r)` using ONLY the
1-AND `𝔽_4^*` merge and Universal Self-Complementarity Reduction. -/
def mod3UpperBound (n r : ℕ) : ℕ :=
  mod3DPTripGet ((mod3DPList n).getD 0 (0, 0, 0)) r

private lemma mod3DPList_getD_eq :
    ∀ (n k : ℕ), k ≤ n → (mod3DPList n).getD (n - k) (0, 0, 0) = (mod3DPList k).getD 0 (0, 0, 0) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k hk
    by_cases hkn : k = n + 1
    · subst hkn; simp
    · have hle : k ≤ n := by omega
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub]
      cases n with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; rfl
      | succ n' =>
        cases n' with
        | zero =>
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
        | succ n'' =>
          have hstep : (mod3DPList (n'' + 3)).getD ((n'' + 2 - k) + 1) (0, 0, 0) =
              (mod3DPList (n'' + 2)).getD (n'' + 2 - k) (0, 0, 0) := rfl
          rw [hstep]
          exact ih k hle

private lemma mod3UpperBound_mod (n r : ℕ) :
    mod3UpperBound n r = mod3UpperBound n (r % 3) := by
  simp [mod3UpperBound, mod3DPTripGet]

private lemma mod3UpperBound_step (k r : ℕ) :
    let n := k + 3
    let q := n / 2
    let p := n - q
    let mCost (e : ℕ) : ℕ :=
      mod3UpperBound p ((e + 1) % 3) + mod3UpperBound p ((e + 2) % 3) +
      mod3UpperBound q ((r % 3 + 3 - (e + 1) % 3) % 3) +
      mod3UpperBound q ((r % 3 + 3 - (e + 2) % 3) % 3) + 1
    let bestM := min (mCost 0) (min (mCost 1) (mCost 2))
    mod3UpperBound n r =
      if r % 3 = (3 - n % 3) % 3 then min (mod3UpperBound (k + 2) r) bestM else bestM := by
  dsimp only
  have hp_le : (k + 3) - (k + 3) / 2 ≤ k + 2 := by omega
  have hq_le : (k + 3) / 2 ≤ k + 2 := by omega
  have hP := mod3DPList_getD_eq (k + 2) ((k + 3) - (k + 3) / 2) hp_le
  have hQ := mod3DPList_getD_eq (k + 2) ((k + 3) / 2) hq_le
  have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · simp only [mod3UpperBound, mod3DPList, List.getD_cons_zero, mod3DPTripGet, hr0, hP, hQ]
  · simp only [mod3UpperBound, mod3DPList, List.getD_cons_zero, mod3DPTripGet, hr1, hP, hQ]
  · simp only [mod3UpperBound, mod3DPList, List.getD_cons_zero, mod3DPTripGet, hr2, hP, hQ]

/-- **Constructive Realization of `mod3UpperBound` (`exists_mod3_formula_le_upperBound`):**
For EVERY `n, r : ℕ`, there exists an explicit `SharedMultFormula (Fin n → F2)` computing
`mod3Ind n r` with `F.andSize ≤ mod3UpperBound n r`. -/
theorem exists_mod3_formula_le_upperBound :
    ∀ (n r : ℕ), ∃ F : SharedMultFormula (Fin n → F2),
      F.eval = mod3Ind n r ∧ F.andSize ≤ mod3UpperBound n r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r
    match n with
    | 0 =>
      refine ⟨.aff 0 (if 0 = r % 3 then 1 else 0), ?_, by simp [SharedMultFormula.andSize, mod3UpperBound, mod3DPList, mod3DPTripGet]⟩
      funext x
      have hw : hammingWeight x = 0 := by simp [hammingWeight]
      simp [SharedMultFormula.eval, mod3Ind, hw]
    | 1 =>
      have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hr with hr0 | hr1 | hr2
      · refine ⟨.aff (LinearMap.proj 0) 1, ?_, by simp [SharedMultFormula.andSize, mod3UpperBound, mod3DPList, mod3DPTripGet, hr0]⟩
        funext x; simp only [SharedMultFormula.eval, LinearMap.proj_apply, mod3Ind, hr0, hammingWeight_eq_sum, Fin.sum_univ_one]
        rcases f2_eq_zero_or_one (x 0) with h | h <;> simp [h, f2_add_self]
      · refine ⟨.aff (LinearMap.proj 0) 0, ?_, by simp [SharedMultFormula.andSize, mod3UpperBound, mod3DPList, mod3DPTripGet, hr1]⟩
        funext x; simp only [SharedMultFormula.eval, LinearMap.proj_apply, mod3Ind, hr1, hammingWeight_eq_sum, Fin.sum_univ_one]
        rcases f2_eq_zero_or_one (x 0) with h | h <;> simp [h]
      · refine ⟨.aff 0 0, ?_, by simp [SharedMultFormula.andSize, mod3UpperBound, mod3DPList, mod3DPTripGet, hr2]⟩
        funext x; simp only [SharedMultFormula.eval, LinearMap.zero_apply, mod3Ind, hr2, hammingWeight_eq_sum, Fin.sum_univ_one]
        rcases f2_eq_zero_or_one (x 0) with h | h <;> simp [h]
    | 2 =>
      have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hr with hr0 | hr1 | hr2
      · refine ⟨.mul (.aff (LinearMap.proj 0) 1) (.aff (LinearMap.proj 1) 1), ?_,
          by simp [SharedMultFormula.andSize, mod3UpperBound, mod3DPList, mod3DPTripGet, hr0]⟩
        funext x; simp only [SharedMultFormula.eval, LinearMap.proj_apply, mod3Ind, hr0, hammingWeight_eq_sum, Fin.sum_univ_two]
        rcases f2_eq_zero_or_one (x 0) with h0 | h0 <;> rcases f2_eq_zero_or_one (x 1) with h1 | h1 <;> simp [h0, h1, f2_add_self]
      · refine ⟨.aff (LinearMap.proj (R := F2) (φ := fun _ : Fin 2 => F2) 0 +
            LinearMap.proj (R := F2) (φ := fun _ : Fin 2 => F2) 1) 0, ?_,
          by simp [SharedMultFormula.andSize, mod3UpperBound, mod3DPList, mod3DPTripGet, hr1]⟩
        funext x; simp only [SharedMultFormula.eval, LinearMap.add_apply, LinearMap.proj_apply, mod3Ind, hr1, hammingWeight_eq_sum, Fin.sum_univ_two]
        rcases f2_eq_zero_or_one (x 0) with h0 | h0 <;> rcases f2_eq_zero_or_one (x 1) with h1 | h1 <;> simp [h0, h1, f2_add_self]
      · refine ⟨.mul (.aff (LinearMap.proj 0) 0) (.aff (LinearMap.proj 1) 0), ?_,
          by simp [SharedMultFormula.andSize, mod3UpperBound, mod3DPList, mod3DPTripGet, hr2]⟩
        funext x; simp only [SharedMultFormula.eval, LinearMap.proj_apply, mod3Ind, hr2, hammingWeight_eq_sum, Fin.sum_univ_two]
        rcases f2_eq_zero_or_one (x 0) with h0 | h0 <;> rcases f2_eq_zero_or_one (x 1) with h1 | h1 <;> simp [h0, h1]
    | k + 3 =>
      set n := k + 3
      set q := n / 2
      set p := n - q
      have hp_lt : p < n := by omega
      have hq_lt : q < n := by omega
      have hne : p + q = n := by omega
      -- Helper: for any `e : ℕ`, build the 1-AND merge formula of size `≤ mCost e`.
      have hmerge : ∀ e : ℕ, ∃ F : SharedMultFormula (Fin n → F2),
          F.eval = mod3Ind n r ∧
          F.andSize ≤ mod3UpperBound p ((e + 1) % 3) + mod3UpperBound p ((e + 2) % 3) +
            mod3UpperBound q ((r % 3 + 3 - (e + 1) % 3) % 3) +
            mod3UpperBound q ((r % 3 + 3 - (e + 2) % 3) % 3) + 1 := by
        intro e
        obtain ⟨FL0, hFL0, hsL0⟩ := ih p hp_lt ((e + 1) % 3)
        obtain ⟨FL1, hFL1, hsL1⟩ := ih p hp_lt ((e + 2) % 3)
        obtain ⟨FR0, hFR0, hsR0⟩ := ih q hq_lt ((r % 3 + 3 - (e + 1) % 3) % 3)
        obtain ⟨FR1, hFR1, hsR1⟩ := ih q hq_lt ((r % 3 + 3 - (e + 2) % 3) % 3)
        obtain ⟨Fm, hFm_ev, hFm_sz⟩ := mod3_one_and_f4_merge_formula p q r e FL0 FL1 FR0 FR1 hFL0 hFL1 hFR0 hFR1
        let castMap : (Fin n → F2) →ₗ[F2] (Fin (p + q) → F2) :=
          { toFun := fun x i => x (Fin.cast hne i)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        refine ⟨Fm.restrictAffine 0 castMap, ?_, ?_⟩
        · funext x
          simp only [SharedMultFormula.restrictAffine_eval, zero_add, hFm_ev, mod3Ind]
          have hw : hammingWeight (castMap x) = hammingWeight x := by
            rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
            exact Equiv.sum_comp (finCongr hne) (fun i => if x i = 1 then 1 else 0)
          rw [hw]
        · rw [SharedMultFormula.restrictAffine_andSize, hFm_sz]; omega
      have hstep := mod3UpperBound_step k r
      dsimp only at hstep
      have hbest : ∃ F : SharedMultFormula (Fin n → F2), F.eval = mod3Ind n r ∧
          F.andSize ≤ min (mod3UpperBound p ((0 + 1) % 3) + mod3UpperBound p ((0 + 2) % 3) +
              mod3UpperBound q ((r % 3 + 3 - (0 + 1) % 3) % 3) +
              mod3UpperBound q ((r % 3 + 3 - (0 + 2) % 3) % 3) + 1)
            (min (mod3UpperBound p ((1 + 1) % 3) + mod3UpperBound p ((1 + 2) % 3) +
                mod3UpperBound q ((r % 3 + 3 - (1 + 1) % 3) % 3) +
                mod3UpperBound q ((r % 3 + 3 - (1 + 2) % 3) % 3) + 1)
              (mod3UpperBound p ((2 + 1) % 3) + mod3UpperBound p ((2 + 2) % 3) +
                mod3UpperBound q ((r % 3 + 3 - (2 + 1) % 3) % 3) +
                mod3UpperBound q ((r % 3 + 3 - (2 + 2) % 3) % 3) + 1)) := by
        obtain ⟨F0, hF0, hs0⟩ := hmerge 0
        obtain ⟨F1, hF1, hs1⟩ := hmerge 1
        obtain ⟨F2f, hF2f, hs2⟩ := hmerge 2
        set c0 := mod3UpperBound p ((0 + 1) % 3) + mod3UpperBound p ((0 + 2) % 3) +
          mod3UpperBound q ((r % 3 + 3 - (0 + 1) % 3) % 3) + mod3UpperBound q ((r % 3 + 3 - (0 + 2) % 3) % 3) + 1
        set c1 := mod3UpperBound p ((1 + 1) % 3) + mod3UpperBound p ((1 + 2) % 3) +
          mod3UpperBound q ((r % 3 + 3 - (1 + 1) % 3) % 3) + mod3UpperBound q ((r % 3 + 3 - (1 + 2) % 3) % 3) + 1
        set c2 := mod3UpperBound p ((2 + 1) % 3) + mod3UpperBound p ((2 + 2) % 3) +
          mod3UpperBound q ((r % 3 + 3 - (2 + 1) % 3) % 3) + mod3UpperBound q ((r % 3 + 3 - (2 + 2) % 3) % 3) + 1
        by_cases h01 : c0 ≤ min c1 c2
        · exact ⟨F0, hF0, by omega⟩
        · by_cases h12 : c1 ≤ c2
          · exact ⟨F1, hF1, by omega⟩
          · exact ⟨F2f, hF2f, by omega⟩
      rw [hstep]
      split_ifs with hsc
      · obtain ⟨G, hG_ev, hG_sz⟩ := ih (k + 2) (by omega) r
        have hG_ev' : G.eval = mod3Ind (n - 1) (3 - n % 3) := by
          change G.eval = mod3Ind (k + 2) (3 - (k + 3) % 3)
          rw [hG_ev, mod3Ind_mod, hsc, ← mod3Ind_mod]
        obtain ⟨Fsc, hFsc_ev, hFsc_sz⟩ := mod3_self_complementarity_reduction (n := n) (by omega) G hG_ev'
        have hFsc_ev' : Fsc.eval = mod3Ind n r := by
          rw [hFsc_ev, mod3Ind_mod, ← hsc, ← mod3Ind_mod]
        obtain ⟨Fm, hFm_ev, hFm_sz⟩ := hbest
        set bestM := min (mod3UpperBound p ((0 + 1) % 3) + mod3UpperBound p ((0 + 2) % 3) +
            mod3UpperBound q ((r % 3 + 3 - (0 + 1) % 3) % 3) +
            mod3UpperBound q ((r % 3 + 3 - (0 + 2) % 3) % 3) + 1)
          (min (mod3UpperBound p ((1 + 1) % 3) + mod3UpperBound p ((1 + 2) % 3) +
              mod3UpperBound q ((r % 3 + 3 - (1 + 1) % 3) % 3) +
              mod3UpperBound q ((r % 3 + 3 - (1 + 2) % 3) % 3) + 1)
            (mod3UpperBound p ((2 + 1) % 3) + mod3UpperBound p ((2 + 2) % 3) +
              mod3UpperBound q ((r % 3 + 3 - (2 + 1) % 3) % 3) +
              mod3UpperBound q ((r % 3 + 3 - (2 + 2) % 3) % 3) + 1))
        by_cases hcmp : mod3UpperBound (k + 2) r ≤ bestM
        · exact ⟨Fsc, hFsc_ev', by omega⟩
        · exact ⟨Fm, hFm_ev, by omega⟩
      · exact hbest

private lemma mod3UpperBound_base_14_27 :
    (List.range 14).all (fun i =>
      let n := i + 14
      [0, 1, 2].all fun r => 64 * mod3UpperBound n r + 25 ≤ 11 * n ^ 2) = true := by decide

/-- **Sharp Quadratic Bound `L^∧(MOD_3) ≤ (11/64) n²` (`mod3UpperBound_le_eleven_sixtyfourths_sq`):**
For EVERY `n ≥ 14` and EVERY `r : ℕ`, `64 * mod3UpperBound n r + 25 ≤ 11 * n ^ 2` (and hence
`mod3UpperBound n r ≤ (11/64) n²`), slashing Wave 14's `(2/3) n²` by nearly `4×` via exact algebra! -/
theorem mod3UpperBound_le_eleven_sixtyfourths_sq :
    ∀ (n : ℕ), 14 ≤ n → ∀ (r : ℕ), 64 * mod3UpperBound n r + 25 ≤ 11 * n ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn r
    rw [mod3UpperBound_mod]
    by_cases hsmall : n < 28
    · have hbase := mod3UpperBound_base_14_27
      rw [List.all_eq_true] at hbase
      have hi : n - 14 ∈ List.range 14 := List.mem_range.mpr (by omega)
      have h1 := hbase (n - 14) hi
      rw [List.all_eq_true] at h1
      have hr : r % 3 ∈ [0, 1, 2] := by
        have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases this with h | h | h <;> simp [h]
      have h2 := h1 (r % 3) hr
      have hadd : n - 14 + 14 = n := by omega
      simpa [hadd] using h2
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hstep := mod3UpperBound_step k (r % 3)
      dsimp only at hstep
      set p := (k + 3) - (k + 3) / 2
      set q := (k + 3) / 2
      have hle_m0 : mod3UpperBound (k + 3) (r % 3) ≤
          mod3UpperBound p ((0 + 1) % 3) + mod3UpperBound p ((0 + 2) % 3) +
          mod3UpperBound q (((r % 3) % 3 + 3 - (0 + 1) % 3) % 3) +
          mod3UpperBound q (((r % 3) % 3 + 3 - (0 + 2) % 3) % 3) + 1 := by
        rw [hstep]
        split_ifs
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
        · exact min_le_left _ _
      have hp14 : 14 ≤ p := by omega
      have hq14 : 14 ≤ q := by omega
      have hp_lt : p < k + 3 := by omega
      have hq_lt : q < k + 3 := by omega
      have hp0 := ih p hp_lt hp14 ((0 + 1) % 3)
      have hp1 := ih p hp_lt hp14 ((0 + 2) % 3)
      have hq0 := ih q hq_lt hq14 (((r % 3) % 3 + 3 - (0 + 1) % 3) % 3)
      have hq1 := ih q hq_lt hq14 (((r % 3) % 3 + 3 - (0 + 2) % 3) % 3)
      have hdiff : p = q ∨ p = q + 1 := by omega
      have hsum_pq : p + q = k + 3 := by omega
      have hsq : 2 * p ^ 2 + 2 * q ^ 2 ≤ (k + 3) ^ 2 + 1 := by
        rcases hdiff with h | h <;> nlinarith
      nlinarith

/-- Explicit small-`n` values certified by `mod3UpperBound` (`n = 1..8`). -/
theorem mod3UpperBound_small_values :
    mod3UpperBound 1 0 = 0 ∧ mod3UpperBound 1 1 = 0 ∧ mod3UpperBound 1 2 = 0 ∧
    mod3UpperBound 2 0 = 1 ∧ mod3UpperBound 2 1 = 0 ∧ mod3UpperBound 2 2 = 1 ∧
    mod3UpperBound 3 0 = 1 ∧ mod3UpperBound 3 1 = 2 ∧ mod3UpperBound 3 2 = 2 ∧
    mod3UpperBound 4 0 = 3 ∧ mod3UpperBound 4 1 = 3 ∧ mod3UpperBound 4 2 = 2 ∧
    mod3UpperBound 5 0 = 5 ∧ mod3UpperBound 5 1 = 3 ∧ mod3UpperBound 5 2 = 5 ∧
    mod3UpperBound 6 0 = 5 ∧ mod3UpperBound 8 0 = 11 := by
  decide

/-! #### Exact Lower Bounds for `L^∧(MOD_3)` for ALL `n = 1..5` (Zero `native_decide`!) -/

/-- General `SharedMultFormula` top-level decomposition when `F` attains maximum degree `F.andSize + 1`. -/
private lemma sharedMultFormula_top_decomp {U : Type*} [AddCommGroup U] [Module F2 U] :
    ∀ (F : SharedMultFormula U), 1 ≤ F.andSize → ¬ IsSumOfAffineProducts F.andSize F.eval →
      ∃ (A B : SharedMultFormula U) (L : U →ₗ[F2] F2) (c : F2),
        A.andSize + B.andSize + 1 = F.andSize ∧
        ∀ x : U, F.eval x = A.eval x * B.eval x + (L x + c) := by
  intro F
  induction F with
  | aff _ _ => intro h; simp [SharedMultFormula.andSize] at h
  | mul A B _ _ =>
    intro _ _
    exact ⟨A, B, 0, 0, rfl, fun x => by simp [SharedMultFormula.eval]⟩
  | xor F₁ F₂ ih₁ ih₂ =>
    intro hsz hndeg
    have haff_of_zero : ∀ (G : SharedMultFormula U), G.andSize = 0 →
        ∃ (L : U →ₗ[F2] F2) (c : F2), ∀ x, G.eval x = L x + c := by
      intro G
      induction G with
      | aff L c => intro _; exact ⟨L, c, fun _ => rfl⟩
      | xor G₁ G₂ gih₁ gih₂ =>
        intro hg
        simp only [SharedMultFormula.andSize] at hg
        obtain ⟨L₁, c₁, h1⟩ := gih₁ (by omega)
        obtain ⟨L₂, c₂, h2⟩ := gih₂ (by omega)
        exact ⟨L₁ + L₂, c₁ + c₂, fun x => by simp [SharedMultFormula.eval, h1, h2]; ring⟩
      | mul _ _ _ _ => intro hg; simp [SharedMultFormula.andSize] at hg
    by_cases h1 : F₁.andSize = 0
    · obtain ⟨L₁, c₁, hL₁⟩ := haff_of_zero F₁ h1
      have hsz2 : F₂.andSize = (SharedMultFormula.xor F₁ F₂).andSize := by
        simp [SharedMultFormula.andSize, h1]
      have hndeg2 : ¬ IsSumOfAffineProducts F₂.andSize F₂.eval := by
        intro hd2
        apply hndeg
        have hF1deg : IsSumOfAffineProducts (SharedMultFormula.xor F₁ F₂).andSize F₁.eval := by
          have : F₁.eval = fun x => L₁ x + c₁ := funext hL₁
          rw [this]; exact IsSumOfAffineProducts.of_affine hsz L₁ c₁
        have hF2deg : IsSumOfAffineProducts (SharedMultFormula.xor F₁ F₂).andSize F₂.eval := by
          rwa [← hsz2]
        exact hF1deg.add hF2deg
      obtain ⟨A, B, L₂, c₂, hAB, hrepr⟩ := ih₂ (by omega) hndeg2
      exact ⟨A, B, L₁ + L₂, c₁ + c₂, by omega, fun x => by
        simp only [SharedMultFormula.eval, hL₁, hrepr, LinearMap.add_apply]; ring⟩
    · by_cases h2 : F₂.andSize = 0
      · obtain ⟨L₂, c₂, hL₂⟩ := haff_of_zero F₂ h2
        have hsz1 : F₁.andSize = (SharedMultFormula.xor F₁ F₂).andSize := by
          simp [SharedMultFormula.andSize, h2]
        have hndeg1 : ¬ IsSumOfAffineProducts F₁.andSize F₁.eval := by
          intro hd1
          apply hndeg
          have hF2deg : IsSumOfAffineProducts (SharedMultFormula.xor F₁ F₂).andSize F₂.eval := by
            have : F₂.eval = fun x => L₂ x + c₂ := funext hL₂
            rw [this]; exact IsSumOfAffineProducts.of_affine hsz L₂ c₂
          have hF1deg : IsSumOfAffineProducts (SharedMultFormula.xor F₁ F₂).andSize F₁.eval := by
            rwa [← hsz1]
          exact hF1deg.add hF2deg
        obtain ⟨A, B, L₁, c₁, hAB, hrepr⟩ := ih₁ (by omega) hndeg1
        exact ⟨A, B, L₁ + L₂, c₁ + c₂, by omega, fun x => by
          simp only [SharedMultFormula.eval, hL₂, hrepr, LinearMap.add_apply]; ring⟩
      · exfalso
        apply hndeg
        have hF1deg : IsSumOfAffineProducts (SharedMultFormula.xor F₁ F₂).andSize F₁.eval :=
          F₁.eval_isSumOfAffineProducts.mono (by simp [SharedMultFormula.andSize]; omega)
        have hF2deg : IsSumOfAffineProducts (SharedMultFormula.xor F₁ F₂).andSize F₂.eval :=
          F₂.eval_isSumOfAffineProducts.mono (by simp [SharedMultFormula.andSize]; omega)
        exact hF1deg.add hF2deg

/-- Iterated directional derivative equals the sum over all `2^k` subsets of the directions. -/
private lemma iterDirDeriv_ofFn_eq_sum_subsets {V : Type*} [AddCommGroup V] [Module F2 V] :
    ∀ (k : ℕ) (v : Fin k → V) (f : V → F2) (x : V),
      iterDirDeriv (List.ofFn v) f x = ∑ S : Finset (Fin k), f (x + ∑ i ∈ S, v i) := by
  intro k
  induction k with
  | zero =>
    intro v f x
    rw [List.ofFn_zero, iterDirDeriv]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [huniv]; simp
  | succ k ih =>
    intro v f x
    rw [List.ofFn_succ, iterDirDeriv_cons_comm', ih]
    simp only [dirDeriv]
    rw [Finset.sum_add_distrib]
    have hsplit : (Finset.univ : Finset (Finset (Fin (k + 1)))) =
        Finset.univ.image (fun S : Finset (Fin k) => insert 0 (S.map ⟨Fin.succ, Fin.succ_injective k⟩)) ∪
        Finset.univ.image (fun S : Finset (Fin k) => S.map ⟨Fin.succ, Fin.succ_injective k⟩) := by
      ext T
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases h0 : (0 : Fin (k + 1)) ∈ T
      · left
        refine ⟨(T.erase 0).preimage Fin.succ (fun a _ b _ h => Fin.succ_injective k h), ?_⟩
        ext i
        cases i using Fin.cases with
        | zero => simp [h0]
        | succ j =>
          simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨a, ha, hEq⟩ => by
                   rw [← Fin.succ_injective k hEq]
                   exact (Finset.mem_erase.mp (Finset.mem_preimage.mp ha)).2,
                 fun h => ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, h⟩), rfl⟩⟩
      · right
        refine ⟨T.preimage Fin.succ (fun a _ b _ h => Fin.succ_injective k h), ?_⟩
        ext i
        cases i using Fin.cases with
        | zero => simp [h0]
        | succ j =>
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨a, ha, hEq⟩ => by rw [← Fin.succ_injective k hEq]; exact Finset.mem_preimage.mp ha,
                 fun h => ⟨j, Finset.mem_preimage.mpr h, rfl⟩⟩
    have hdisj : Disjoint
        (Finset.univ.image (fun S : Finset (Fin k) => insert (0 : Fin (k + 1)) (S.map ⟨Fin.succ, Fin.succ_injective k⟩)))
        (Finset.univ.image (fun S : Finset (Fin k) => S.map ⟨Fin.succ, Fin.succ_injective k⟩)) := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      rcases Finset.mem_image.mp h1 with ⟨S1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨S2, _, hEq⟩
      have h0 : (0 : Fin (k + 1)) ∈ S2.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        rw [hEq]; exact Finset.mem_insert_self _ _
      simp at h0
    have hinj1 : Function.Injective (fun S : Finset (Fin k) => insert (0 : Fin (k + 1)) (S.map ⟨Fin.succ, Fin.succ_injective k⟩)) := by
      intro S1 S2 hEq
      ext j
      have := Finset.ext_iff.mp hEq j.succ
      simpa [Fin.succ_ne_zero] using this
    have hinj2 : Function.Injective (fun S : Finset (Fin k) => S.map ⟨Fin.succ, Fin.succ_injective k⟩) := by
      intro S1 S2 hEq
      ext j
      have := Finset.ext_iff.mp hEq j.succ
      simpa using this
    symm
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj1 h),
      Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
    congr 1
    · refine Finset.sum_congr rfl fun S _ => ?_
      have h0not : (0 : Fin (k + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective k⟩ := by simp
      rw [Finset.sum_insert h0not, Finset.sum_map]
      congr 1; abel
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_map]; rfl

open Classical in
/-- Summing a degree-`≤ d` function over an affine subspace `a + W` of dimension `> d` gives `0` in `F2`. -/
private lemma sum_affine_subspace_eq_zero_of_deg_lt {V : Type*} [AddCommGroup V] [Module F2 V]
    [Fintype V] {d : ℕ} {f : V → F2} (hf : IsSumOfAffineProducts d f)
    (a : V) (W : Submodule F2 V) (hdim : d < Module.finrank F2 W) :
    ∑ w : W, f (a + w.1) = 0 := by
  have hle : d + 1 ≤ Module.finrank F2 W := hdim
  let b := Module.finBasis F2 W
  have hcard : d + 1 ≤ Module.finrank F2 W := hle
  let eIdx : Fin (d + 1) ↪ Fin (Module.finrank F2 W) :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let v : Fin (d + 1) → V := fun i => (b (eIdx i)).1
  -- Split `W` along `b` into the first `d + 1` basis vectors (`Fin (d + 1) → F2`) and the rest (`Finset.univ \ range eIdx`).
  let restSet : Finset (Fin (Module.finrank F2 W)) := Finset.univ.filter (fun j => d + 1 ≤ j.val)
  let Φ : (Fin (d + 1) → F2) × (restSet → F2) ≃ W :=
    { toFun := fun p =>
        b.equivFun.symm (fun j =>
          if h : j.val < d + 1 then p.1 ⟨j.val, h⟩ else p.2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)
      invFun := fun w =>
        (fun i => b.equivFun w (eIdx i), fun j => b.equivFun w j.1)
      left_inv := fun p => by
        ext i
        · simp only [LinearEquiv.apply_symm_apply]
          have hi : (eIdx i).val < d + 1 := i.isLt
          rw [dif_pos hi]; rfl
        · simp only [LinearEquiv.apply_symm_apply]
          have hj : ¬ i.1.val < d + 1 := by have := (Finset.mem_filter.mp i.2).2; omega
          rw [dif_neg hj]
      right_inv := fun w => by
        apply b.equivFun.injective
        funext j
        simp only [LinearEquiv.apply_symm_apply]
        split_ifs with h
        · congr 1
        · rfl }
  rw [← Equiv.sum_comp Φ, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun r _ => ?_
  let base : V := a + (b.equivFun.symm (fun j => if _ : j.val < d + 1 then 0 else r ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)).1
  have hsum_eq : (∑ c : Fin (d + 1) → F2, f (a + (Φ (c, r)).1)) =
      ∑ S : Finset (Fin (d + 1)), f (base + ∑ i ∈ S, v i) := by
    let ψ : Finset (Fin (d + 1)) ≃ (Fin (d + 1) → F2) :=
      { toFun := fun S i => if i ∈ S then 1 else 0
        invFun := fun c => Finset.univ.filter (fun i => c i = 1)
        left_inv := fun S => by ext i; by_cases hi : i ∈ S <;> simp [hi]
        right_inv := fun c => by funext i; rcases f2_eq_zero_or_one (c i) with h | h <;> simp [h] }
    rw [← Equiv.sum_comp ψ]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    have hsplit_vec : (Φ (ψ S, r)).1 =
        (b.equivFun.symm (fun j => if _ : j.val < d + 1 then 0 else r ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)).1 +
        ∑ i ∈ S, v i := by
      have hW : Φ (ψ S, r) =
          b.equivFun.symm (fun j => if _ : j.val < d + 1 then 0 else r ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩) +
          ∑ i ∈ S, b (eIdx i) := by
        apply b.equivFun.injective
        funext j
        simp only [Φ, Equiv.coe_fn_mk, map_add, map_sum, LinearEquiv.apply_symm_apply,
          Pi.add_apply, Finset.sum_apply]
        have hbasis_eval : ∀ i : Fin (d + 1), b.equivFun (b (eIdx i)) j = if j = eIdx i then 1 else 0 := by
          intro i
          simp only [Module.Basis.equivFun_self, eq_comm]
        simp_rw [hbasis_eval]
        split_ifs with hj
        · simp only [zero_add]
          let i₀ : Fin (d + 1) := ⟨j.val, hj⟩
          have hj_iff : ∀ i : Fin (d + 1), (j = eIdx i) ↔ (i = i₀) := fun i =>
            ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (by rw [h]; rfl)⟩
          simp_rw [hj_iff]
          by_cases hi₀ : i₀ ∈ S
          · rw [Finset.sum_eq_single i₀ (fun i _ hne => if_neg hne) (fun h => absurd hi₀ h), if_pos rfl]
            simp [ψ, i₀, hi₀]
          · rw [Finset.sum_eq_zero (fun i hi => if_neg (fun h => hi₀ (by rw [← h]; exact hi)))]
            simp [ψ, i₀, hi₀]
        · have hz : (∑ i ∈ S, if j = eIdx i then (1 : F2) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => if_neg (fun h => hj (by rw [h]; exact i.isLt))
          rw [hz, add_zero]
      have := congrArg Subtype.val hW
      simpa [v] using this
    rw [hsplit_vec, add_assoc]
  rw [hsum_eq, ← iterDirDeriv_ofFn_eq_sum_subsets]
  exact iterDirDeriv_isSumOfAffineProducts_eq_zero hf (List.ofFn v) (by simp) base

open Classical in
/-- Exact degree lower bound via full-space sum: if `∑ x : Fin n → F2, f x = 1`, then `¬ IsSumOfAffineProducts (n - 1) f`. -/
private lemma not_deg_lt_of_full_sum_eq_one {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → F2) → F2)
    (hsum : ∑ x : Fin n → F2, f x = 1) :
    ¬ IsSumOfAffineProducts (n - 1) f := by
  intro hf
  have h0 := sum_affine_subspace_eq_zero_of_deg_lt hf 0 ⊤ (by
    rw [finrank_top, Module.finrank_fin_fun]; omega)
  have heq : (∑ w : (⊤ : Submodule F2 (Fin n → F2)), f (0 + w.1)) = ∑ x : Fin n → F2, f x := by
    let e : (⊤ : Submodule F2 (Fin n → F2)) ≃ (Fin n → F2) :=
      { toFun := Subtype.val, invFun := fun x => ⟨x, trivial⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    simpa [e] using Equiv.sum_comp e f
  rw [heq, hsum] at h0
  exact one_ne_zero h0

/-- Exact degree lower bound via `k`th directional derivative at `0`: if `iterDirDeriv v f 0 = 1`,
then `∀ F, F.eval = f → v.length - 1 ≤ F.andSize`. -/
private lemma andSize_ge_of_iterDirDeriv_eq_one {n : ℕ} {f : (Fin n → F2) → F2}
    (vs : List (Fin n → F2)) (x : Fin n → F2) (h1 : iterDirDeriv vs f x = 1)
    (F : SharedMultFormula (Fin n → F2)) (hF : F.eval = f) :
    vs.length - 1 ≤ F.andSize := by
  by_contra hlt
  have hdeg : IsSumOfAffineProducts (F.andSize + 1) f := by
    rw [← hF]; exact F.eval_isSumOfAffineProducts
  have h0 := iterDirDeriv_isSumOfAffineProducts_eq_zero hdeg vs (by omega) x
  rw [h1] at h0
  exact one_ne_zero h0

/-- Bitwise helpers for `Fin 5 → F2` (all pure `Nat`, zero `native_decide`, kernel-verified!). -/
private def pop5 (n : ℕ) : ℕ :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) + ((n / 16) % 2)

private def affLit5 : List ℕ :=
  [0x00000000, 0xAAAAAAAA, 0xCCCCCCCC, 0x66666666,
   0xF0F0F0F0, 0x5A5A5A5A, 0x3C3C3C3C, 0x96969696,
   0xFF00FF00, 0x55AA55AA, 0x33CC33CC, 0x99669966,
   0x0FF00FF0, 0xA55AA55A, 0xC33CC33C, 0x69966996,
   0xFFFF0000, 0x5555AAAA, 0x3333CCCC, 0x99996666,
   0x0F0FF0F0, 0xA5A55A5A, 0xC3C33C3C, 0x69699696,
   0x00FFFF00, 0xAA5555AA, 0xCC3333CC, 0x66999966,
   0xF00F0FF0, 0x5AA5A55A, 0x3CC3C33C, 0x96696996]

private def affLit5_64 : List ℕ :=
  affLit5.flatMap fun t => [t, t ^^^ 0xFFFFFFFF]

private def getAff5 (m : ℕ) (c : Bool) : ℕ :=
  let t := affLit5.getD m 0
  if c then t ^^^ 0xFFFFFFFF else t

private def mod3Lit5 : ℕ := 0x16686881

private def isAffOn5 (f dom : ℕ) : Bool :=
  affLit5_64.any fun t => ((f ^^^ t) &&& dom) == 0

private def parity32 (n : ℕ) : Bool :=
  (List.range 32).foldl (fun acc k => if ((n >>> k) &&& 1) == 1 then !acc else acc) false

private def canonPlanes5 : List (ℕ × ℕ × ℕ) :=
  [(1, 30, 0), (3, 28, 0), (1, 6, 0x00FFFF00), (3, 12, 0xFFFF0000)]

private lemma check_affLit5 :
    (List.range 32).all (fun m =>
      (List.range 32).all (fun x =>
        (((affLit5.getD m 0 >>> x) &&& 1) == 1) == (pop5 (x &&& m) % 2 == 1))) = true := by
  decide

private lemma check_mod3Lit5 :
    (List.range 32).all (fun x =>
      (((mod3Lit5 >>> x) &&& 1) == 1) == (pop5 x % 3 == 0)) = true := by
  decide

private lemma check_mod3_5_full_odd : parity32 mod3Lit5 = true := by decide

private lemma check_mod3_5_lin_hyperplanes_odd :
    (List.range 31).all (fun i =>
      let m := i + 1
      parity32 (mod3Lit5 &&& (getAff5 m true)) == true) = true := by
  decide

private lemma check_mod3_5_case1 :
    [1, 3, 7, 15, 31].all (fun mw =>
      [false, true].all fun c => !(isAffOn5 mod3Lit5 (getAff5 mw c))) = true := by
  decide

/-- Canonical 3-plane check: for all `(c, a, b)` with `c + a + b ≤ 5`, `c + a ≥ 1`, `c + b ≥ 1`, `a + b ≥ 1`,
if `mod3Lit5` is affine on `{v1 = 1, v2 = 1}`, then `c = 0` and `(a, b) ∈ {(1,4),(4,1),(2,3),(3,2),(1,2),(2,1),(2,2)}`. -/
private def canonPairCheck5 : Bool :=
  (List.range 6).all fun c =>
    (List.range (6 - c)).all fun a =>
      (List.range (6 - c - a)).all fun b =>
        if c + a == 0 || c + b == 0 || a + b == 0 then true
        else
          let m1 := ((1 <<< (c + a)) - 1)
          let m2 := ((1 <<< c) - 1) ||| (((1 <<< b) - 1) <<< (c + a))
          let p := getAff5 m1 false &&& getAff5 m2 false
          if isAffOn5 mod3Lit5 p then
            c == 0 && ([(1, 4), (4, 1), (2, 3), (3, 2), (1, 2), (2, 1), (2, 2)].contains (a, b))
          else true

private lemma check_canonPair5 : canonPairCheck5 = true := by decide

private lemma check_mod3_5_subcase2a :
    canonPlanes5.all (fun (v1, v2, _) =>
      let p := getAff5 v1 false &&& getAff5 v2 false
      (List.range 31).all fun i =>
        let m4 := i + 1
        let hw := getAff5 m4 false
        !(isAffOn5 mod3Lit5 (hw &&& (p ^^^ 0xFFFFFFFF)))) = true := by
  decide

private def checkSubcase2bPlane (v1 v2 tBase : ℕ) : Bool :=
  let v3 := v1 ^^^ v2
  let eqs := [(v1, true), (v2, true), (v3, false)]
  let tv1 := getAff5 v1 false
  let tv2 := getAff5 v2 false
  let candsL := [tBase, tBase ^^^ tv1 ^^^ 0xFFFFFFFF, tBase ^^^ tv2 ^^^ 0xFFFFFFFF, tBase ^^^ tv1 ^^^ tv2]
  let pairs := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
  pairs.all fun (i3, i1) =>
    let (m3, c3) := eqs.getD i3 (0, false)
    let (m1, c1) := eqs.getD i1 (0, false)
    let t3 := getAff5 m3 c3
    let t1 := getAff5 m1 c1
    (List.range 31).all fun j =>
      let m2 := j + 1
      if m2 == v1 || m2 == v2 || m2 == v3 then true
      else
        [false, true].all fun c2 =>
          let t2 := getAff5 m2 c2
          let A := (t1 &&& t2) ^^^ t3
          let A0 := A ^^^ 0xFFFFFFFF
          candsL.all fun tL =>
            if ((mod3Lit5 ^^^ tL) &&& A0) != 0 then true
            else
              let h := mod3Lit5 ^^^ tL
              let S1 := (t1 ^^^ 0xFFFFFFFF) &&& t3
              let S2 := (t2 ^^^ 0xFFFFFFFF) &&& t3
              let S3 := ((t1 ^^^ t2) ^^^ 0xFFFFFFFF) &&& (t1 ^^^ t3)
              let S4 := (t1 ^^^ t2) &&& t3
              let S5 := t2 &&& (t1 ^^^ t3)
              let S6 := t1 &&& (t2 ^^^ t3)
              let planes := [S1, S2, S3, S4, S5, S6]
              (List.range 31).all fun k =>
                let m4 := k + 1
                let t4 := getAff5 m4 true
                if !(isAffOn5 h (A &&& (t4 ^^^ 0xFFFFFFFF))) then true
                else planes.any fun S => ((S &&& t4) == S) && parity32 (h &&& S)

private lemma check_mod3_5_subcase2b_0 : checkSubcase2bPlane 1 30 0 = true := by decide
private lemma check_mod3_5_subcase2b_1 : checkSubcase2bPlane 3 28 0 = true := by decide
private lemma check_mod3_5_subcase2b_2 : checkSubcase2bPlane 1 6 0x00FFFF00 = true := by decide
private lemma check_mod3_5_subcase2b_3 : checkSubcase2bPlane 3 12 0xFFFF0000 = true := by decide

private lemma check_canonBases5 :
    canonPlanes5.all (fun (v1, v2, tBase) =>
      ((mod3Lit5 ^^^ tBase) &&& (getAff5 v1 false &&& getAff5 v2 false)) == 0) = true := by
  decide

/-! #### Bitmask-to-`Fin 5 → F2` Algebraic Bridge -/

private def fin5ToNat (x : Fin 5 → F2) : ℕ :=
  ∑ i : Fin 5, if x i = 1 then 2 ^ i.val else 0

private def natToFin5 (k : ℕ) : Fin 5 → F2 :=
  fun i => if (k / 2 ^ i.val) % 2 = 1 then 1 else 0

private lemma xor_lt_two_pow' {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    a ^^^ b < 2 ^ n := by
  have hbit : ∀ k, n ≤ k → (a ^^^ b).testBit k = false := fun k hk => by
    rw [Nat.testBit_xor,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk))]
    rfl
  by_contra hge
  have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hne : (a ^^^ b) / 2 ^ n ≠ 0 := by
    have : 2 ^ n ≤ a ^^^ b := Nat.le_of_not_lt hge
    exact Nat.ne_of_gt (Nat.div_pos this hpow_pos)
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
  have hn' := hbit (n + j) (Nat.le_add_right n j)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul] at hn'
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hj
  rw [hj] at hn'
  exact absurd hn' (by decide)

private lemma fin5ToNat_lt (x : Fin 5 → F2) : fin5ToNat x < 32 := by
  unfold fin5ToNat
  rw [Fin.sum_univ_five]
  have h3 : (3 : Fin 5).val = 3 := rfl
  have h4 : (4 : Fin 5).val = 4 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4]
  split_ifs <;> norm_num

private lemma natToFin5_fin5ToNat (x : Fin 5 → F2) : natToFin5 (fin5ToNat x) = x := by
  funext i
  unfold natToFin5 fin5ToNat
  rw [Fin.sum_univ_five]
  fin_cases i <;>
    (rcases f2_eq_zero_or_one (x 0) with h0 | h0 <;>
     rcases f2_eq_zero_or_one (x 1) with h1 | h1 <;>
     rcases f2_eq_zero_or_one (x 2) with h2 | h2 <;>
     rcases f2_eq_zero_or_one (x 3) with h3 | h3 <;>
     rcases f2_eq_zero_or_one (x 4) with h4 | h4 <;>
     simp [h0, h1, h2, h3, h4])

private lemma fin5ToNat_natToFin5 (k : ℕ) (hk : k < 32) : fin5ToNat (natToFin5 k) = k := by
  unfold fin5ToNat natToFin5
  rw [Fin.sum_univ_five]
  have h3 : (3 : Fin 5).val = 3 := rfl
  have h4 : (4 : Fin 5).val = 4 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, pow_zero, Nat.div_one, pow_one]
  have hbit : ∀ (m c : ℕ), (if (if m % 2 = 1 then (1 : F2) else 0) = 1 then c else 0) = (m % 2) * c := by
    intro m c
    have : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  rw [hbit, hbit, hbit, hbit, hbit]
  omega

private lemma fin5ToNat_bit (x : Fin 5 → F2) (i : Fin 5) :
    ((fin5ToNat x / 2 ^ i.val) % 2 = 1) ↔ x i = 1 := by
  have h := congrFun (natToFin5_fin5ToNat x) i
  unfold natToFin5 at h
  rcases f2_eq_zero_or_one (x i) with hi | hi <;> simp [hi] at h ⊢ <;> exact h

private lemma fin5ToNat_zero_iff (x : Fin 5 → F2) : fin5ToNat x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← natToFin5_fin5ToNat x, h]
    funext i; simp [natToFin5]
  · intro h; subst h; simp [fin5ToNat]

private lemma fin5ToNat_add (x y : Fin 5 → F2) :
    fin5ToNat (x + y) = fin5ToNat x ^^^ fin5ToNat y := by
  have hlt : fin5ToNat x ^^^ fin5ToNat y < 32 :=
    xor_lt_two_pow' (n := 5) (fin5ToNat_lt x) (fin5ToNat_lt y)
  rw [← fin5ToNat_natToFin5 (fin5ToNat x ^^^ fin5ToNat y) hlt]
  congr 1; funext i
  unfold natToFin5
  have htb : ((fin5ToNat x ^^^ fin5ToNat y) / 2 ^ i.val) % 2 = 1 ↔
      ((fin5ToNat x / 2 ^ i.val) % 2 = 1) ≠ ((fin5ToNat y / 2 ^ i.val) % 2 = 1) := by
    have h1 := Nat.testBit_xor (fin5ToNat x) (fin5ToNat y) i.val
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at h1
    have h1' : (((fin5ToNat x ^^^ fin5ToNat y) / 2 ^ i.val) % 2 == 1) =
        xor (((fin5ToNat x) / 2 ^ i.val) % 2 == 1) (((fin5ToNat y) / 2 ^ i.val) % 2 == 1) := by
      simpa [Nat.and_one_is_mod] using h1
    cases hb1 : ((fin5ToNat x / 2 ^ i.val) % 2 == 1) <;>
      cases hb2 : ((fin5ToNat y / 2 ^ i.val) % 2 == 1) <;>
      simp_all
  rw [fin5ToNat_bit x i, fin5ToNat_bit y i] at htb
  rcases f2_eq_zero_or_one (x i) with hx | hx <;> rcases f2_eq_zero_or_one (y i) with hy | hy <;>
    simp_all [f2_add_self]

private def bitOfMask (mask k : ℕ) : F2 :=
  if ((mask >>> k) &&& 1) = 1 then 1 else 0

private lemma bitOfMask_xor (a b k : ℕ) :
    bitOfMask (a ^^^ b) k = bitOfMask a k + bitOfMask b k := by
  unfold bitOfMask
  have h := Nat.testBit_xor a b k
  simp only [Nat.testBit] at h
  have hmod : ∀ n : ℕ, n % 2 = 0 ∨ n % 2 = 1 := fun n => by omega
  rcases hmod (a >>> k) with ha0 | ha1 <;> rcases hmod (b >>> k) with hb0 | hb1 <;>
    rcases hmod ((a ^^^ b) >>> k) with hc0 | hc1 <;>
    simp_all [Nat.and_one_is_mod, f2_add_self]

private lemma bitOfMask_and (a b k : ℕ) :
    bitOfMask (a &&& b) k = bitOfMask a k * bitOfMask b k := by
  unfold bitOfMask
  have h := Nat.testBit_and a b k
  simp only [Nat.testBit] at h
  have hmod : ∀ n : ℕ, n % 2 = 0 ∨ n % 2 = 1 := fun n => by omega
  rcases hmod (a >>> k) with ha0 | ha1 <;> rcases hmod (b >>> k) with hb0 | hb1 <;>
    rcases hmod ((a &&& b) >>> k) with hc0 | hc1 <;>
    simp_all [Nat.and_one_is_mod]

private lemma bitOfMask_compl32 (a k : ℕ) (hk : k < 32) :
    bitOfMask (a ^^^ 0xFFFFFFFF) k = bitOfMask a k + 1 := by
  rw [bitOfMask_xor]
  congr 1
  unfold bitOfMask
  have h : ((0xFFFFFFFF >>> k) &&& 1) = 1 := by
    have hk' : k ∈ List.range 32 := List.mem_range.mpr hk
    have hall : (List.range 32).all (fun j => ((0xFFFFFFFF >>> j) &&& 1) == 1) = true := by decide
    rw [List.all_eq_true] at hall
    simpa using hall k hk'
  simp [h]

private lemma bitOfMask_eq_zero_iff (a b : ℕ) (ha : a < 2 ^ 32) :
    (∀ x : Fin 5 → F2, bitOfMask (a &&& b) (fin5ToNat x) = 0) ↔ (a &&& b) = 0 := by
  have hab_lt : a &&& b < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left ha
  constructor
  · intro hall
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero hne
    have hk32 : k < 32 := by
      by_contra hge
      have hle : 32 ≤ k := by omega
      have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hab_lt (Nat.pow_le_pow_right (by norm_num : 0 < 2) hle))
      rw [h0] at hk; exact Bool.false_ne_true hk
    have hx := hall (natToFin5 k)
    rw [fin5ToNat_natToFin5 k hk32] at hx
    unfold bitOfMask at hx
    simp only [Nat.testBit] at hk
    have hmod : ((a &&& b) >>> k) &&& 1 = 1 := by
      have : ((a &&& b) >>> k) % 2 = 0 ∨ ((a &&& b) >>> k) % 2 = 1 := by omega
      rcases this with h0 | h1 <;> simp_all [Nat.and_one_is_mod]
    simp [hmod] at hx
  · intro h0 x; simp [h0, bitOfMask]

private lemma affLit5_lt (m : ℕ) (hm : m < 32) : affLit5.getD m 0 < 2 ^ 32 := by
  have hall : (List.range 32).all (fun j => affLit5.getD j 0 < 2 ^ 32) = true := by decide
  rw [List.all_eq_true] at hall
  simpa using hall m (List.mem_range.mpr hm)

private lemma getAff5_lt (m : ℕ) (hm : m < 32) (c : Bool) : getAff5 m c < 2 ^ 32 := by
  unfold getAff5
  have h1 := affLit5_lt m hm
  cases c
  · simpa using h1
  · simp only [↓reduceIte]
    exact xor_lt_two_pow' (n := 32) h1 (by norm_num)

private lemma bitOfMask_mod3Lit5 (x : Fin 5 → F2) :
    bitOfMask mod3Lit5 (fin5ToNat x) = mod3Ind 5 0 x := by
  have hx := fin5ToNat_lt x
  have hchk := check_mod3Lit5
  rw [List.all_eq_true] at hchk
  have h1 := hchk (fin5ToNat x) (List.mem_range.mpr hx)
  have hpop : pop5 (fin5ToNat x) = hammingWeight x := by
    rw [hammingWeight_eq_sum, Fin.sum_univ_five]
    unfold pop5
    have b0 := fin5ToNat_bit x 0
    have b1 := fin5ToNat_bit x 1
    have b2 := fin5ToNat_bit x 2
    have b3 := fin5ToNat_bit x 3
    have b4 := fin5ToNat_bit x 4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, Nat.div_one, pow_one] at b0 b1 b2
    have h3v : (3 : Fin 5).val = 3 := rfl
    have h4v : (4 : Fin 5).val = 4 := rfl
    rw [h3v] at b3; rw [h4v] at b4
    have hmod : ∀ n : ℕ, n % 2 = 0 ∨ n % 2 = 1 := fun n => by omega
    rcases hmod (fin5ToNat x) with m0 | m0 <;>
    rcases hmod (fin5ToNat x / 2) with m1 | m1 <;>
    rcases hmod (fin5ToNat x / 4) with m2 | m2 <;>
    rcases hmod (fin5ToNat x / 8) with m3 | m3 <;>
    rcases hmod (fin5ToNat x / 16) with m4 | m4 <;>
    simp_all
  unfold bitOfMask mod3Ind
  rw [← hpop]
  have hiff : ((mod3Lit5 >>> fin5ToNat x) &&& 1 = 1) ↔ (pop5 (fin5ToNat x) % 3 = 0) := by
    simpa [beq_iff_eq] using h1
  simp only [Nat.zero_mod]
  by_cases hp : pop5 (fin5ToNat x) % 3 = 0
  · rw [if_pos (hiff.mpr hp), if_pos hp]
  · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]

private def linToMask5 (L : (Fin 5 → F2) →ₗ[F2] F2) : ℕ :=
  fin5ToNat (fun i => L (Pi.single i 1))

private lemma linToMask5_lt (L : (Fin 5 → F2) →ₗ[F2] F2) : linToMask5 L < 32 :=
  fin5ToNat_lt _

private lemma linToMask5_eq_zero_iff (L : (Fin 5 → F2) →ₗ[F2] F2) :
    linToMask5 L = 0 ↔ L = 0 := by
  rw [linToMask5, fin5ToNat_zero_iff]
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    have hdecomp : x = ∑ i : Fin 5, x i • Pi.single i (1 : F2) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, congrFun h i]; simp
  · intro h; subst h; funext i; simp

private lemma linToMask5_add (L₁ L₂ : (Fin 5 → F2) →ₗ[F2] F2) :
    linToMask5 (L₁ + L₂) = linToMask5 L₁ ^^^ linToMask5 L₂ :=
  fin5ToNat_add _ _

private lemma bitOfMask_getAff5 (L : (Fin 5 → F2) →ₗ[F2] F2) (c : F2) (x : Fin 5 → F2) :
    bitOfMask (getAff5 (linToMask5 L) (decide (c = 1))) (fin5ToNat x) = L x + c := by
  have hm := linToMask5_lt L
  have hx := fin5ToNat_lt x
  have hchk := check_affLit5
  rw [List.all_eq_true] at hchk
  have h1 := hchk (linToMask5 L) (List.mem_range.mpr hm)
  rw [List.all_eq_true] at h1
  have h2 := h1 (fin5ToNat x) (List.mem_range.mpr hx)
  have hiff : ((affLit5.getD (linToMask5 L) 0 >>> fin5ToNat x) &&& 1 = 1) ↔
      (pop5 (fin5ToNat x &&& linToMask5 L) % 2 = 1) := by
    simpa [beq_iff_eq] using h2
  have hdot : ((pop5 (fin5ToNat x &&& linToMask5 L) % 2 : ℕ) : F2) = L x := by
    have hdecomp : x = ∑ i : Fin 5, x i • Pi.single i (1 : F2) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    have hmod2 : ∀ m : ℕ, ((m % 2 : ℕ) : F2) = (m : F2) := fun m => by
      conv_rhs => rw [← Nat.div_add_mod m 2]
      simp [show (2 : F2) = 0 from rfl]
    rw [hmod2]
    have hcoord : ∀ i : Fin 5, ((((fin5ToNat x &&& linToMask5 L) / 2 ^ i.val) % 2 : ℕ) : F2) =
        x i * L (Pi.single i 1) := by
      intro i
      have hta := Nat.testBit_and (fin5ToNat x) (linToMask5 L) i.val
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at hta
      have bx := fin5ToNat_bit x i
      have bm := fin5ToNat_bit (fun j => L (Pi.single j 1)) i
      have hmod : ∀ n : ℕ, n % 2 = 0 ∨ n % 2 = 1 := fun n => by omega
      rcases hmod ((fin5ToNat x &&& linToMask5 L) / 2 ^ i.val) with hc | hc <;>
      rcases hmod (fin5ToNat x / 2 ^ i.val) with ha | ha <;>
      rcases hmod (linToMask5 L / 2 ^ i.val) with hb | hb
      · have hx0 : x i = 0 := (f2_eq_zero_or_one _).resolve_right (fun h => by rw [← bx] at h; omega)
        simp [hc, hx0]
      · have hx0 : x i = 0 := (f2_eq_zero_or_one _).resolve_right (fun h => by rw [← bx] at h; omega)
        simp [hc, hx0]
      · have hl0 : L (Pi.single i 1) = 0 := (f2_eq_zero_or_one _).resolve_right (fun h => by
          have := bm.mpr h; unfold linToMask5 at hb; omega)
        simp [hc, hl0]
      · exfalso
        rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_comm 1] at hta
        simp only [Nat.and_one_is_mod, ha, hb, hc] at hta
        exact absurd hta (by decide)
      · exfalso
        rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_comm 1] at hta
        simp only [Nat.and_one_is_mod, ha, hb, hc] at hta
        exact absurd hta (by decide)
      · exfalso
        rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_comm 1] at hta
        simp only [Nat.and_one_is_mod, ha, hb, hc] at hta
        exact absurd hta (by decide)
      · exfalso
        rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_comm 1] at hta
        simp only [Nat.and_one_is_mod, ha, hb, hc] at hta
        exact absurd hta (by decide)
      · have hx1 : x i = 1 := bx.mp ha
        have hl1 : L (Pi.single i 1) = 1 := bm.mp (by unfold linToMask5 at hb; exact hb)
        simp [hc, hx1, hl1]
    have hpop_sum : (pop5 (fin5ToNat x &&& linToMask5 L) : F2) =
        ∑ i : Fin 5, ((((fin5ToNat x &&& linToMask5 L) / 2 ^ i.val) % 2 : ℕ) : F2) := by
      rw [Fin.sum_univ_five]
      have h3 : (3 : Fin 5).val = 3 := rfl
      have h4 : (4 : Fin 5).val = 4 := rfl
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, pow_zero, Nat.div_one, pow_one, pop5, Nat.cast_add]
      norm_num
    rw [hpop_sum]
    exact Finset.sum_congr rfl fun i _ => hcoord i
  have hbase : bitOfMask (affLit5.getD (linToMask5 L) 0) (fin5ToNat x) = L x := by
    unfold bitOfMask
    rw [← hdot]
    have hpm : pop5 (fin5ToNat x &&& linToMask5 L) % 2 = 0 ∨ pop5 (fin5ToNat x &&& linToMask5 L) % 2 = 1 := by omega
    rcases hpm with hp0 | hp1
    · rw [if_neg (fun h => by have := hiff.mp h; omega), hp0]; rfl
    · rw [if_pos (hiff.mpr hp1), hp1]; rfl
  unfold getAff5
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simp only [decide_eq_false zero_ne_one, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact hbase
  · simp only [decide_true, ↓reduceIte]
    rw [bitOfMask_compl32 _ _ hx, hbase]

private lemma bitOfMask_isAffOn5 (fMask domMask : ℕ) (hf : fMask < 2 ^ 32)
    (L : (Fin 5 → F2) →ₗ[F2] F2) (c : F2)
    (hagree : ∀ x : Fin 5 → F2, bitOfMask domMask (fin5ToNat x) = 1 →
      bitOfMask fMask (fin5ToNat x) = L x + c) :
    isAffOn5 fMask domMask = true := by
  unfold isAffOn5
  rw [List.any_eq_true]
  refine ⟨getAff5 (linToMask5 L) (decide (c = 1)), ?_, ?_⟩
  · unfold affLit5_64
    rw [List.mem_flatMap]
    refine ⟨affLit5.getD (linToMask5 L) 0, ?_, ?_⟩
    · have hm := linToMask5_lt L
      have hall : (List.range 32).all (fun m => affLit5.getD m 0 ∈ affLit5) = true := by decide
      rw [List.all_eq_true] at hall
      simpa using hall (linToMask5 L) (List.mem_range.mpr hm)
    · unfold getAff5; cases decide (c = 1) <;> simp
  · have hlt : fMask ^^^ getAff5 (linToMask5 L) (decide (c = 1)) < 2 ^ 32 :=
      xor_lt_two_pow' (n := 32) hf (getAff5_lt (linToMask5 L) (linToMask5_lt L) (decide (c = 1)))
    rw [beq_iff_eq, ← bitOfMask_eq_zero_iff _ _ hlt]
    intro x
    rw [bitOfMask_and, bitOfMask_xor, bitOfMask_getAff5]
    rcases f2_eq_zero_or_one (bitOfMask domMask (fin5ToNat x)) with hd0 | hd1
    · rw [hd0, mul_zero]
    · rw [hd1, mul_one, hagree x hd1, f2_add_self]

private lemma parity32_eq_sum (mask : ℕ) :
    (if parity32 mask then (1 : F2) else 0) = ∑ x : Fin 5 → F2, bitOfMask mask (fin5ToNat x) := by
  let e : (Fin 5 → F2) ≃ Fin 32 :=
    { toFun := fun x => ⟨fin5ToNat x, fin5ToNat_lt x⟩
      invFun := fun k => natToFin5 k.val
      left_inv := natToFin5_fin5ToNat
      right_inv := fun k => Fin.ext (fin5ToNat_natToFin5 k.val k.isLt) }
  rw [← Equiv.sum_comp e.symm]
  have hEq : (∑ k : Fin 32, bitOfMask mask (fin5ToNat (e.symm k))) =
      ∑ k : Fin 32, bitOfMask mask k.val := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [e, fin5ToNat_natToFin5 k.val k.isLt]
  rw [hEq]
  have hfold : ∀ (m : ℕ) (acc : Bool),
      (if (List.range m).foldl (fun a k => if ((mask >>> k) &&& 1) == 1 then !a else a) acc then (1 : F2) else 0) =
      (if acc then (1 : F2) else 0) + ∑ k : Fin m, bitOfMask mask k.val := by
    intro m
    induction m with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
      set cur := (List.range m).foldl (fun a k => if ((mask >>> k) &&& 1) == 1 then !a else a) acc
      have hstep : (if (if ((mask >>> m) &&& 1) == 1 then !cur else cur) then (1 : F2) else 0) =
          (if cur then (1 : F2) else 0) + bitOfMask mask m := by
        unfold bitOfMask
        by_cases hb : ((mask >>> m) &&& 1) = 1
        · rw [if_pos (beq_iff_eq.mpr hb), if_pos hb]
          cases cur <;> simp [f2_add_self]
        · rw [if_neg (fun h => hb (beq_iff_eq.mp h)), if_neg hb]
          simp
      rw [hstep, ih acc, add_assoc]
      rfl
  simpa [parity32] using hfold 32 false

/-- Building an `Equiv.Perm (Fin 5)` that orders any 4 pairwise-disjoint finsets covering `Fin 5`
into contiguous prefix blocks `[0, c), [c, c+a), [c+a, c+a+b), [c+a+b, 5)`. -/
private lemma exists_perm_four_blocks (S0 S1 S2 S3 : Finset (Fin 5))
    (h01 : Disjoint S0 S1) (h02 : Disjoint S0 S2) (h03 : Disjoint S0 S3)
    (h12 : Disjoint S1 S2) (h13 : Disjoint S1 S3) (h23 : Disjoint S2 S3)
    (hcov : ∀ i : Fin 5, i ∈ S0 ∨ i ∈ S1 ∨ i ∈ S2 ∨ i ∈ S3) :
    ∃ σ : Equiv.Perm (Fin 5),
      (∀ j : Fin 5, σ j ∈ S0 ↔ j.val < S0.card) ∧
      (∀ j : Fin 5, σ j ∈ S1 ↔ S0.card ≤ j.val ∧ j.val < S0.card + S1.card) ∧
      (∀ j : Fin 5, σ j ∈ S2 ↔ S0.card + S1.card ≤ j.val ∧ j.val < S0.card + S1.card + S2.card) := by
  classical
  have hsum_card : S0.card + S1.card + S2.card + S3.card = 5 := by
    have hu : S0 ∪ S1 ∪ S2 ∪ S3 = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hcov i with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hcard := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, h03, h13, h23]),
      Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, h02, h12]),
      Finset.card_union_of_disjoint h01, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  let e0 : S0 ≃ Fin S0.card := S0.equivFin
  let e1 : S1 ≃ Fin S1.card := S1.equivFin
  let e2 : S2 ≃ Fin S2.card := S2.equivFin
  let e3 : S3 ≃ Fin S3.card := S3.equivFin
  let toIdx (i : Fin 5) : Fin 5 :=
    if h0 : i ∈ S0 then ⟨(e0 ⟨i, h0⟩).val, by omega⟩
    else if h1 : i ∈ S1 then ⟨S0.card + (e1 ⟨i, h1⟩).val, by omega⟩
    else if h2 : i ∈ S2 then ⟨S0.card + S1.card + (e2 ⟨i, h2⟩).val, by omega⟩
    else
      have h3 : i ∈ S3 := by rcases hcov i with h | h | h | h <;> first | exact h | contradiction
      ⟨S0.card + S1.card + S2.card + (e3 ⟨i, h3⟩).val, by omega⟩
  have hinj : Function.Injective toIdx := by
    intro x y hxy
    have hval := congrArg Fin.val hxy
    unfold toIdx at hval
    split_ifs at hval with hx0 hy0 hy1 hy2 hx1 hy0' hy1' hy2' hx2 hy0'' hy1'' hy2''
    · dsimp only at hval; exact congrArg Subtype.val (e0.injective (Fin.ext hval))
    · dsimp only at hval; have := (e0 ⟨x, hx0⟩).isLt; omega
    · dsimp only at hval; have := (e0 ⟨x, hx0⟩).isLt; omega
    · dsimp only at hval; have := (e0 ⟨x, hx0⟩).isLt; omega
    · dsimp only at hval; have := (e0 ⟨y, hy0'⟩).isLt; omega
    · dsimp only at hval; exact congrArg Subtype.val (e1.injective (Fin.ext (show (e1 ⟨x, hx1⟩).val = (e1 ⟨y, hy1'⟩).val by omega)))
    · dsimp only at hval; have := (e1 ⟨x, hx1⟩).isLt; omega
    · dsimp only at hval; have := (e1 ⟨x, hx1⟩).isLt; omega
    · dsimp only at hval; have := (e0 ⟨y, hy0''⟩).isLt; omega
    · dsimp only at hval; have := (e1 ⟨y, hy1''⟩).isLt; omega
    · dsimp only at hval; exact congrArg Subtype.val (e2.injective (Fin.ext (show (e2 ⟨x, hx2⟩).val = (e2 ⟨y, hy2''⟩).val by omega)))
    · dsimp only at hval; have := (e2 ⟨x, hx2⟩).isLt; omega
    · dsimp only at hval; have := (e0 ⟨y, by assumption⟩).isLt; omega
    · dsimp only at hval; have := (e1 ⟨y, by assumption⟩).isLt; omega
    · dsimp only at hval; have := (e2 ⟨y, by assumption⟩).isLt; omega
    · dsimp only at hval
      have hx3 : x ∈ S3 := by rcases hcov x with h | h | h | h <;> first | exact h | contradiction
      have hy3 : y ∈ S3 := by rcases hcov y with h | h | h | h <;> first | exact h | contradiction
      exact congrArg Subtype.val (e3.injective (Fin.ext (show (e3 ⟨x, hx3⟩).val = (e3 ⟨y, hy3⟩).val by omega)))
  let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective toIdx (Finite.injective_iff_bijective.mp hinj)
  refine ⟨τ.symm, ?_, ?_, ?_⟩
  · intro j
    have hEq : toIdx (τ.symm j) = j := τ.apply_symm_apply j
    constructor
    · intro h0
      have hv := congrArg Fin.val hEq
      unfold toIdx at hv; rw [dif_pos h0] at hv; dsimp only at hv
      have := (e0 ⟨τ.symm j, h0⟩).isLt; omega
    · intro hlt
      by_contra h0
      have hv := congrArg Fin.val hEq
      unfold toIdx at hv; rw [dif_neg h0] at hv
      split_ifs at hv <;> (dsimp only at hv; omega)
  · intro j
    have hEq : toIdx (τ.symm j) = j := τ.apply_symm_apply j
    constructor
    · intro h1
      have h0 : τ.symm j ∉ S0 := Finset.disjoint_right.mp h01 h1
      have hv := congrArg Fin.val hEq
      unfold toIdx at hv; rw [dif_neg h0, dif_pos h1] at hv; dsimp only at hv
      have := (e1 ⟨τ.symm j, h1⟩).isLt; omega
    · intro ⟨hlo, hhi⟩
      by_contra h1
      have hv := congrArg Fin.val hEq
      unfold toIdx at hv
      by_cases h0 : τ.symm j ∈ S0
      · rw [dif_pos h0] at hv; dsimp only at hv
        have := (e0 ⟨τ.symm j, h0⟩).isLt; omega
      · rw [dif_neg h0, dif_neg h1] at hv
        split_ifs at hv <;> (dsimp only at hv; omega)
  · intro j
    have hEq : toIdx (τ.symm j) = j := τ.apply_symm_apply j
    constructor
    · intro h2
      have h0 : τ.symm j ∉ S0 := Finset.disjoint_right.mp h02 h2
      have h1 : τ.symm j ∉ S1 := Finset.disjoint_right.mp h12 h2
      have hv := congrArg Fin.val hEq
      unfold toIdx at hv; rw [dif_neg h0, dif_neg h1, dif_pos h2] at hv; dsimp only at hv
      have := (e2 ⟨τ.symm j, h2⟩).isLt; omega
    · intro ⟨hlo, hhi⟩
      by_contra h2
      have hv := congrArg Fin.val hEq
      unfold toIdx at hv
      by_cases h0 : τ.symm j ∈ S0
      · rw [dif_pos h0] at hv; dsimp only at hv
        have := (e0 ⟨τ.symm j, h0⟩).isLt; omega
      · by_cases h1 : τ.symm j ∈ S1
        · rw [dif_neg h0, dif_pos h1] at hv; dsimp only at hv
          have := (e1 ⟨τ.symm j, h1⟩).isLt; omega
        · rw [dif_neg h0, dif_neg h1, dif_neg h2] at hv; dsimp only at hv; omega

/-- Pulling back a linear functional `L` along a coordinate permutation `σ`. -/
private def permLin {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : (Fin n → F2) →ₗ[F2] F2) :
    (Fin n → F2) →ₗ[F2] F2 where
  toFun x := L (fun i => x (σ i))
  map_add' _ _ := L.map_add _ _
  map_smul' c _ := L.map_smul c _

private lemma permLin_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : (Fin n → F2) →ₗ[F2] F2) (j : Fin n) :
    permLin σ L (Pi.single j 1) = L (Pi.single (σ.symm j) 1) := by
  change L (fun i => (Pi.single j (1 : F2) : Fin n → F2) (σ i)) = L (Pi.single (σ.symm j) 1)
  congr 1; funext i
  simp only [Pi.single_apply]
  by_cases h : σ i = j
  · have h' : i = σ.symm j := by rw [← h, Equiv.symm_apply_apply]
    simp [h']
  · have h' : i ≠ σ.symm j := fun he => h (by rw [he, Equiv.apply_symm_apply])
    simp [h, h']

open Classical in
/-- **4-Line Parity Obstruction:** `mod3Ind 5 0` is NEVER affine on any 3-dimensional linear subspace `W ≤ F₂^5`! -/
private lemma mod3_5_0_not_affine_on_linear_3plane (W : Submodule F2 (Fin 5 → F2))
    (hdim : 3 ≤ Module.finrank F2 W) (L : (Fin 5 → F2) →ₗ[F2] F2) (c : F2)
    (haff : ∀ w : W, mod3Ind 5 0 w.1 = L w.1 + c) : False := by
  have hc : c = 1 := by
    have h0 := haff 0
    simp [mod3Ind, hammingWeight] at h0
    exact h0.symm
  let L_W : W →ₗ[F2] F2 := L.comp W.subtype
  have hker_dim : 2 ≤ Module.finrank F2 (LinearMap.ker L_W) := by
    have hr := LinearMap.finrank_range_add_finrank_ker L_W
    have hle : Module.finrank F2 (LinearMap.range L_W) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range L_W)
      rwa [Module.finrank_self] at this
    omega
  -- `ker L_W` has size `2^dim ≥ 4`, so pick two distinct nonzero elements `u, v ∈ ker L_W`.
  have hcard : 4 ≤ Fintype.card (LinearMap.ker L_W) := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card 2]
    exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hker_dim)
  have hne_bot : (LinearMap.ker L_W) ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hker_dim; omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hex_v : ∃ v ∈ LinearMap.ker L_W, v ≠ 0 ∧ v ≠ u := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (LinearMap.ker L_W)) ⊆ {0, ⟨u, hu_mem⟩} := by
      intro x _
      by_cases hx0 : x.1 = 0
      · have hx_eq : x = 0 := Subtype.ext hx0
        simp [hx_eq]
      · have hx_eq : x = ⟨u, hu_mem⟩ := Subtype.ext (hall x.1 x.2 hx0)
        simp [hx_eq]
    have hc2 := Finset.card_le_card hsub
    have hc3 : ({0, ⟨u, hu_mem⟩} : Finset (LinearMap.ker L_W)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at hc2
    omega
  obtain ⟨v, hv_mem, hv_ne, huv_ne⟩ := hex_v
  have huv_mem : u + v ∈ LinearMap.ker L_W := (LinearMap.ker L_W).add_mem hu_mem hv_mem
  have huu : u + u = 0 := Subtype.ext (funext fun i => f2_add_self (u.1 i))
  have huv_nz : u + v ≠ 0 := by
    intro h0
    apply huv_ne
    calc v = (u + v) + u := by rw [add_comm u v, add_assoc, huu, add_zero]
      _ = u := by rw [h0, zero_add]
  have hwt3 : ∀ w : W, w ∈ LinearMap.ker L_W → w ≠ 0 → hammingWeight w.1 = 3 := by
    intro w hw hwnz
    have h1 := haff w
    have hLw : L w.1 = 0 := LinearMap.mem_ker.mp hw
    rw [hLw, hc, zero_add] at h1
    unfold mod3Ind at h1
    have hmod : hammingWeight w.1 % 3 = 0 := by
      by_contra hne; simp [hne] at h1
    have hle5 : hammingWeight w.1 ≤ 5 := by
      unfold hammingWeight
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin 5 => w.1 i = 1)
    have hpos : 0 < hammingWeight w.1 := by
      by_contra hz
      have h0 : hammingWeight w.1 = 0 := by omega
      apply hwnz; apply Subtype.ext; funext i
      by_contra hne
      have hi1 : w.1 i = 1 := (f2_eq_zero_or_one _).resolve_left hne
      have hmem : i ∈ Finset.univ.filter (fun j : Fin 5 => w.1 j = 1) := by simp [hi1]
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      exact absurd h0 (by unfold hammingWeight; omega)
    omega
  have hu3 := hwt3 u hu_mem hu_ne
  have hv3 := hwt3 v hv_mem hv_ne
  have huv3 := hwt3 (u + v) huv_mem huv_nz
  -- Parity contradiction: `|u + v| ≡ |u| + |v| = 6 ≡ 0 (mod 2)`, impossible for `3`!
  have hpar : ∀ a b : Fin 5 → F2, (hammingWeight (a + b)) % 2 = (hammingWeight a + hammingWeight b) % 2 := by
    intro a b
    have h1 : ∀ x : Fin 5 → F2, ((hammingWeight x : ℕ) : F2) = ∑ i : Fin 5, x i := fun x => by
      rw [hammingWeight_eq_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases f2_eq_zero_or_one (x i) with h | h <;> simp [h]
    have hcast : ((hammingWeight (a + b) : ℕ) : F2) = ((hammingWeight a + hammingWeight b : ℕ) : F2) := by
      rw [h1, Nat.cast_add, h1, h1, ← Finset.sum_add_distrib]
      rfl
    have hmod2 : ∀ m : ℕ, ((m : ℕ) : F2) = ((m % 2 : ℕ) : F2) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m 2]
      simp [show (2 : F2) = 0 from rfl]
    rw [hmod2, hmod2] at hcast
    have ha : hammingWeight (a + b) % 2 = 0 ∨ hammingWeight (a + b) % 2 = 1 := by omega
    have hb : (hammingWeight a + hammingWeight b) % 2 = 0 ∨ (hammingWeight a + hammingWeight b) % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
  have hcontr := hpar u.1 v.1
  change hammingWeight (u.1 + v.1) % 2 = (hammingWeight u.1 + hammingWeight v.1) % 2 at hcontr
  rw [Submodule.coe_add] at huv3
  omega

/-- Every hyperplane `{L x + c = 0}` (`L ≠ 0`) fails to make `mod3Ind 5 0` affine. -/
private lemma mod3_5_0_not_affine_on_hyperplane
    (L_A L : (Fin 5 → F2) →ₗ[F2] F2) (c_A c : F2) (hLA : L_A ≠ 0)
    (haff : ∀ x : Fin 5 → F2, L_A x + c_A = 0 → mod3Ind 5 0 x = L x + c) : False := by
  let S1 : Finset (Fin 5) := Finset.univ.filter fun i => L_A (Pi.single i 1) = 1
  let S0 : Finset (Fin 5) := Finset.univ.filter fun i => L_A (Pi.single i 1) = 0
  obtain ⟨σ, hσ0, _, _⟩ := exists_perm_four_blocks S1 S0 ∅ ∅
    (Finset.disjoint_filter.mpr fun _ _ h1 h0 => by rw [h1] at h0; exact one_ne_zero h0)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (fun i => by rcases f2_eq_zero_or_one (L_A (Pi.single i 1)) with h | h <;> simp [S0, S1, h])
  let LA' := permLin σ.symm L_A
  let L' := permLin σ.symm L
  have hmask : linToMask5 LA' = (1 <<< S1.card) - 1 := by
    unfold linToMask5 fin5ToNat
    have hbit : ∀ j : Fin 5, LA' (Pi.single j 1) = 1 ↔ j.val < S1.card := by
      intro j
      rw [permLin_single, Equiv.symm_symm]
      simpa [S1] using hσ0 j
    simp_rw [hbit]
    have hle : S1.card ≤ 5 := by simpa using Finset.card_le_univ S1
    rw [Fin.sum_univ_five]
    interval_cases S1.card <;> decide
  have hcard_pos : 1 ≤ S1.card := by
    by_contra h0
    have hS1 : S1 = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hLA
    rw [← linToMask5_eq_zero_iff, linToMask5, fin5ToNat_zero_iff]
    funext i
    by_contra hne
    have hi1 : L_A (Pi.single i 1) = 1 := (f2_eq_zero_or_one _).resolve_left hne
    have : i ∈ S1 := by simp [S1, hi1]
    rw [hS1] at this; exact absurd this (Finset.notMem_empty i)
  have hcard_le : S1.card ≤ 5 := by simpa using Finset.card_le_univ S1
  have hisAff : isAffOn5 mod3Lit5 (getAff5 (linToMask5 LA') (decide (c_A + 1 = 1))) = true := by
    refine bitOfMask_isAffOn5 mod3Lit5 _ (by norm_num [mod3Lit5]) L' c fun x hx => ?_
    rw [bitOfMask_getAff5] at hx
    have hzero : L_A (fun i => x (σ.symm i)) + c_A = 0 := by
      have h1 : LA' x + (c_A + 1) = 1 := hx
      change L_A (fun i => x (σ.symm i)) + (c_A + 1) = 1 at h1
      calc L_A (fun i => x (σ.symm i)) + c_A = (L_A (fun i => x (σ.symm i)) + (c_A + 1)) + 1 := by
            rw [add_assoc, add_assoc, f2_add_self, add_zero]
        _ = 1 + 1 := by rw [h1]
        _ = 0 := f2_add_self 1
    rw [bitOfMask_mod3Lit5, ← mod3Ind_comp_perm σ.symm x]
    exact haff (fun i => x (σ.symm i)) hzero
  have hchk := check_mod3_5_case1
  rw [List.all_eq_true] at hchk
  have hmw : (1 <<< S1.card) - 1 ∈ [1, 3, 7, 15, 31] := by interval_cases S1.card <;> decide
  have h1 := hchk ((1 <<< S1.card) - 1) hmw
  rw [List.all_eq_true] at h1
  have h2 := h1 (decide (c_A + 1 = 1)) (by cases decide (c_A + 1 = 1) <;> simp)
  rw [hmask] at hisAff
  rw [hisAff] at h2
  exact absurd h2 (by decide)

/-- 4-Orbit Classification of Affine 3-Planes of `mod3Ind 5 0`:
If `L₁, L₂` are linearly independent and `mod3Ind 5 0` is affine on `P = {L₁ x + c₁ = 0 ∧ L₂ x + c₂ = 0}`,
then there exists `σ : Equiv.Perm (Fin 5)` mapping `P` to one of the 4 canonical planes `canonPlanes5`! -/
private lemma mod3_5_0_affine_3plane_canonical_orbit
    (L₁ L₂ L : (Fin 5 → F2) →ₗ[F2] F2) (c₁ c₂ c : F2)
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hL₁₂ : L₁ ≠ L₂)
    (haff : ∀ x : Fin 5 → F2, L₁ x + c₁ = 0 → L₂ x + c₂ = 0 → mod3Ind 5 0 x = L x + c) :
    ∃ (σ : Equiv.Perm (Fin 5)) (p : ℕ × ℕ × ℕ), p ∈ canonPlanes5 ∧
      (∀ x : Fin 5 → F2,
        (L₁ (fun i => x (σ.symm i)) + c₁ = 0 ∧ L₂ (fun i => x (σ.symm i)) + c₂ = 0) ↔
        (bitOfMask (getAff5 p.1 false) (fin5ToNat x) = 1 ∧ bitOfMask (getAff5 p.2.1 false) (fin5ToNat x) = 1)) := by
  -- Step 1: `0 ∉ P` by `mod3_5_0_not_affine_on_linear_3plane`!
  have hnot0 : ¬ (c₁ = 0 ∧ c₂ = 0) := by
    rintro ⟨rfl, rfl⟩
    let W : Submodule F2 (Fin 5 → F2) := LinearMap.ker L₁ ⊓ LinearMap.ker L₂
    have hdim : 3 ≤ Module.finrank F2 W := by
      let φ : (Fin 5 → F2) →ₗ[F2] (Fin 2 → F2) :=
        { toFun := fun x i => if i = 0 then L₁ x else L₂ x
          map_add' := fun x y => by funext i; fin_cases i <;> simp
          map_smul' := fun r x => by funext i; fin_cases i <;> simp }
      have hker : LinearMap.ker φ = W := by
        ext x; simp only [LinearMap.mem_ker, W, Submodule.mem_inf, funext_iff, Pi.zero_apply]
        exact ⟨fun h => ⟨by simpa [φ] using h 0, by simpa [φ] using h 1⟩,
               fun ⟨h1, h2⟩ i => by fin_cases i <;> simp [φ, h1, h2]⟩
      have hr := LinearMap.finrank_range_add_finrank_ker φ
      have hle : Module.finrank F2 (LinearMap.range φ) ≤ 2 := by
        have := Submodule.finrank_le (LinearMap.range φ)
        rwa [Module.finrank_fin_fun] at this
      rw [hker, Module.finrank_fin_fun] at hr
      omega
    exact mod3_5_0_not_affine_on_linear_3plane W hdim L c fun w =>
      haff w.1 (by rw [LinearMap.mem_ker.mp w.2.1, add_zero]) (by rw [LinearMap.mem_ker.mp w.2.2, add_zero])
  -- Step 2: Re-basis `P` as `{M₁ x = 1 ∧ M₂ x = 1}` with `M₁, M₂` distinct nonzero!
  have hrebasis : ∃ M₁ M₂ : (Fin 5 → F2) →ₗ[F2] F2,
      M₁ ≠ 0 ∧ M₂ ≠ 0 ∧ M₁ ≠ M₂ ∧
      ∀ x : Fin 5 → F2, (L₁ x + c₁ = 0 ∧ L₂ x + c₂ = 0) ↔ (M₁ x = 1 ∧ M₂ x = 1) := by
    rcases f2_eq_zero_or_one c₁ with rfl | rfl <;> rcases f2_eq_zero_or_one c₂ with rfl | rfl
    · exact absurd ⟨rfl, rfl⟩ hnot0
    · refine ⟨L₁ + L₂, L₂, ?_, hL₂, ?_, fun x => ?_⟩
      · intro h0; apply hL₁₂; refine LinearMap.ext fun x => ?_
        have := LinearMap.ext_iff.mp h0 x; simp only [LinearMap.add_apply, LinearMap.zero_apply] at this
        calc L₁ x = (L₁ x + L₂ x) + L₂ x := by rw [add_assoc, f2_add_self, add_zero]
          _ = L₂ x := by rw [this, zero_add]
      · intro h0; apply hL₁; refine LinearMap.ext fun x => ?_
        have := LinearMap.ext_iff.mp h0 x; simp only [LinearMap.add_apply] at this
        calc L₁ x = (L₁ x + L₂ x) + L₂ x := by rw [add_assoc, f2_add_self, add_zero]
          _ = L₂ x + L₂ x := by rw [this]
          _ = 0 := f2_add_self _
      · rcases f2_eq_zero_or_one (L₁ x) with h1 | h1 <;> rcases f2_eq_zero_or_one (L₂ x) with h2 | h2 <;>
          simp [h1, h2, f2_add_self]
    · refine ⟨L₁, L₁ + L₂, hL₁, ?_, ?_, fun x => ?_⟩
      · intro h0; apply hL₁₂; refine LinearMap.ext fun x => ?_
        have := LinearMap.ext_iff.mp h0 x; simp only [LinearMap.add_apply, LinearMap.zero_apply] at this
        calc L₁ x = (L₁ x + L₂ x) + L₂ x := by rw [add_assoc, f2_add_self, add_zero]
          _ = L₂ x := by rw [this, zero_add]
      · intro h0; apply hL₂; refine LinearMap.ext fun x => ?_
        have := LinearMap.ext_iff.mp h0 x; simp only [LinearMap.add_apply] at this
        calc L₂ x = L₁ x + (L₁ x + L₂ x) := by rw [← add_assoc, f2_add_self, zero_add]
          _ = L₁ x + L₁ x := by rw [← this]
          _ = 0 := f2_add_self _
      · rcases f2_eq_zero_or_one (L₁ x) with h1 | h1 <;> rcases f2_eq_zero_or_one (L₂ x) with h2 | h2 <;>
          simp [h1, h2, f2_add_self]
    · refine ⟨L₁, L₂, hL₁, hL₂, hL₁₂, fun x => ?_⟩
      rcases f2_eq_zero_or_one (L₁ x) with h1 | h1 <;> rcases f2_eq_zero_or_one (L₂ x) with h2 | h2 <;>
        simp [h1, h2, f2_add_self]
  rcases hrebasis with ⟨M₁, M₂, hM₁, hM₂, hM₁₂, hP_eq⟩
  -- Step 3: Permute `Fin 5` into the 4 blocks `S_c = M₁∩M₂, S_a = M₁\M₂, S_b = M₂\M₁, S_d = rest`.
  let Sc : Finset (Fin 5) := Finset.univ.filter fun i => M₁ (Pi.single i 1) = 1 ∧ M₂ (Pi.single i 1) = 1
  let Sa : Finset (Fin 5) := Finset.univ.filter fun i => M₁ (Pi.single i 1) = 1 ∧ M₂ (Pi.single i 1) = 0
  let Sb : Finset (Fin 5) := Finset.univ.filter fun i => M₁ (Pi.single i 1) = 0 ∧ M₂ (Pi.single i 1) = 1
  let Sd : Finset (Fin 5) := Finset.univ.filter fun i => M₁ (Pi.single i 1) = 0 ∧ M₂ (Pi.single i 1) = 0
  have hScSa : Disjoint Sc Sa := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.2] at h2; exact one_ne_zero h2.2
  have hScSb : Disjoint Sc Sb := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.1] at h2; exact one_ne_zero h2.1
  have hScSd : Disjoint Sc Sd := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.1] at h2; exact one_ne_zero h2.1
  have hSaSb : Disjoint Sa Sb := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.1] at h2; exact one_ne_zero h2.1
  have hSaSd : Disjoint Sa Sd := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.1] at h2; exact one_ne_zero h2.1
  have hSbSd : Disjoint Sb Sd := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.2] at h2; exact one_ne_zero h2.2
  obtain ⟨σ, hσc, hσa, hσb⟩ := exists_perm_four_blocks Sc Sa Sb Sd hScSa hScSb hScSd hSaSb hSaSd hSbSd
    (fun i => by
      rcases f2_eq_zero_or_one (M₁ (Pi.single i 1)) with h1 | h1 <;>
      rcases f2_eq_zero_or_one (M₂ (Pi.single i 1)) with h2 | h2 <;>
      simp [Sc, Sa, Sb, Sd, h1, h2])
  have hsum_le : Sc.card + Sa.card + Sb.card ≤ 5 := by
    have hsub : Sc ∪ Sa ∪ Sb ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hScSb, hSaSb⟩),
      Finset.card_union_of_disjoint hScSa,
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hca_pos : 0 < Sc.card + Sa.card := by
    by_contra h0
    apply hM₁; rw [← linToMask5_eq_zero_iff, linToMask5, fin5ToNat_zero_iff]; funext i
    by_contra hne; have hi1 : M₁ (Pi.single i 1) = 1 := (f2_eq_zero_or_one _).resolve_left hne
    rcases f2_eq_zero_or_one (M₂ (Pi.single i 1)) with h2 | h2
    · have : i ∈ Sa := by simp [Sa, hi1, h2]
      have := Finset.card_pos.mpr ⟨i, this⟩; omega
    · have : i ∈ Sc := by simp [Sc, hi1, h2]
      have := Finset.card_pos.mpr ⟨i, this⟩; omega
  have hcb_pos : 0 < Sc.card + Sb.card := by
    by_contra h0
    apply hM₂; rw [← linToMask5_eq_zero_iff, linToMask5, fin5ToNat_zero_iff]; funext i
    by_contra hne; have hi1 : M₂ (Pi.single i 1) = 1 := (f2_eq_zero_or_one _).resolve_left hne
    rcases f2_eq_zero_or_one (M₁ (Pi.single i 1)) with h1 | h1
    · have : i ∈ Sb := by simp [Sb, h1, hi1]
      have := Finset.card_pos.mpr ⟨i, this⟩; omega
    · have : i ∈ Sc := by simp [Sc, h1, hi1]
      have := Finset.card_pos.mpr ⟨i, this⟩; omega
  have hab_pos : 0 < Sa.card + Sb.card := by
    by_contra h0
    apply hM₁₂; refine LinearMap.ext fun x => ?_
    have hEq_s : ∀ i : Fin 5, M₁ (Pi.single i 1) = M₂ (Pi.single i 1) := by
      intro i
      rcases f2_eq_zero_or_one (M₁ (Pi.single i 1)) with h1 | h1 <;>
      rcases f2_eq_zero_or_one (M₂ (Pi.single i 1)) with h2 | h2
      · rw [h1, h2]
      · have : i ∈ Sb := by simp [Sb, h1, h2]
        have := Finset.card_pos.mpr ⟨i, this⟩; omega
      · have : i ∈ Sa := by simp [Sa, h1, h2]
        have := Finset.card_pos.mpr ⟨i, this⟩; omega
      · rw [h1, h2]
    have hdecomp : x = ∑ i : Fin 5, x i • Pi.single i (1 : F2) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [hEq_s i]
  -- Compute masks of `M₁' = permLin σ.symm M₁` and `M₂' = permLin σ.symm M₂`!
  let M₁' := permLin σ.symm M₁
  let M₂' := permLin σ.symm M₂
  let L' := permLin σ.symm L
  have hm1_eq : linToMask5 M₁' = (1 <<< (Sc.card + Sa.card)) - 1 := by
    unfold linToMask5 fin5ToNat
    have hbit : ∀ j : Fin 5, M₁' (Pi.single j 1) = 1 ↔ j.val < Sc.card + Sa.card := by
      intro j; rw [permLin_single, Equiv.symm_symm]
      constructor
      · intro h1
        rcases f2_eq_zero_or_one (M₂ (Pi.single (σ j) 1)) with h2 | h2
        · have := (hσa j).mp (by simp [Sa, h1, h2]); omega
        · have := (hσc j).mp (by simp [Sc, h1, h2]); omega
      · intro hlt
        by_cases hc : j.val < Sc.card
        · exact (Finset.mem_filter.mp ((hσc j).mpr hc)).2.1
        · exact (Finset.mem_filter.mp ((hσa j).mpr ⟨by omega, hlt⟩)).2.1
    simp_rw [hbit]; rw [Fin.sum_univ_five]
    have : Sc.card + Sa.card ≤ 5 := by omega
    interval_cases (Sc.card + Sa.card) <;> decide
  have hm2_eq : linToMask5 M₂' = ((1 <<< Sc.card) - 1) ||| (((1 <<< Sb.card) - 1) <<< (Sc.card + Sa.card)) := by
    unfold linToMask5 fin5ToNat
    have hbit : ∀ j : Fin 5, M₂' (Pi.single j 1) = 1 ↔
        (j.val < Sc.card ∨ (Sc.card + Sa.card ≤ j.val ∧ j.val < Sc.card + Sa.card + Sb.card)) := by
      intro j; rw [permLin_single, Equiv.symm_symm]
      constructor
      · intro h2
        rcases f2_eq_zero_or_one (M₁ (Pi.single (σ j) 1)) with h1 | h1
        · right; exact (hσb j).mp (by simp [Sb, h1, h2])
        · left; exact (hσc j).mp (by simp [Sc, h1, h2])
      · rintro (hc | hb)
        · exact (Finset.mem_filter.mp ((hσc j).mpr hc)).2.2
        · exact (Finset.mem_filter.mp ((hσb j).mpr hb)).2.2
    simp_rw [hbit]; rw [Fin.sum_univ_five]
    have hc5 : Sc.card ≤ 5 := by omega
    have ha5 : Sa.card ≤ 5 := by omega
    have hb5 : Sb.card ≤ 5 := by omega
    interval_cases Sc.card <;> interval_cases Sa.card <;> interval_cases Sb.card <;>
      first | omega | decide
  -- Apply `check_canonPair5`!
  have hisAff : isAffOn5 mod3Lit5 (getAff5 (linToMask5 M₁') false &&& getAff5 (linToMask5 M₂') false) = true := by
    refine bitOfMask_isAffOn5 mod3Lit5 _ (by norm_num [mod3Lit5]) L' c fun x hx => ?_
    rw [bitOfMask_and] at hx
    have hx1 : bitOfMask (getAff5 (linToMask5 M₁') false) (fin5ToNat x) = 1 := by
      rcases f2_eq_zero_or_one (bitOfMask (getAff5 (linToMask5 M₁') false) (fin5ToNat x)) with h | h
      · rw [h, zero_mul] at hx; exact absurd hx zero_ne_one
      · exact h
    have hx2 : bitOfMask (getAff5 (linToMask5 M₂') false) (fin5ToNat x) = 1 := by
      rcases f2_eq_zero_or_one (bitOfMask (getAff5 (linToMask5 M₂') false) (fin5ToNat x)) with h | h
      · rw [h, mul_zero] at hx; exact absurd hx zero_ne_one
      · exact h
    have hM1x : M₁ (fun i => x (σ.symm i)) = 1 := by
      have := bitOfMask_getAff5 M₁' 0 x; simp only [decide_eq_false (zero_ne_one), add_zero] at this
      change M₁' x = 1; rw [← this]; exact hx1
    have hM2x : M₂ (fun i => x (σ.symm i)) = 1 := by
      have := bitOfMask_getAff5 M₂' 0 x; simp only [decide_eq_false (zero_ne_one), add_zero] at this
      change M₂' x = 1; rw [← this]; exact hx2
    rw [bitOfMask_mod3Lit5, ← mod3Ind_comp_perm σ.symm x]
    have ⟨h1, h2⟩ := (hP_eq (fun i => x (σ.symm i))).mpr ⟨hM1x, hM2x⟩
    exact haff (fun i => x (σ.symm i)) h1 h2
  have hchk := check_canonPair5
  unfold canonPairCheck5 at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk Sc.card (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 Sa.card (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 Sb.card (List.mem_range.mpr (by omega))
  have hca0 : (Sc.card + Sa.card == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hcb0 : (Sc.card + Sb.card == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hab0 : (Sa.card + Sb.card == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  rw [hca0, hcb0, hab0] at h3
  dsimp only at h3
  rw [if_neg (by decide), ← hm1_eq, ← hm2_eq, hisAff, if_pos rfl, Bool.and_eq_true, beq_iff_eq] at h3
  have hSc0 : Sc.card = 0 := h3.1
  have hab_mem : (Sa.card, Sb.card) = (1, 4) ∨ (Sa.card, Sb.card) = (4, 1) ∨
      (Sa.card, Sb.card) = (2, 3) ∨ (Sa.card, Sb.card) = (3, 2) ∨
      (Sa.card, Sb.card) = (1, 2) ∨ (Sa.card, Sb.card) = (2, 1) ∨ (Sa.card, Sb.card) = (2, 2) := by
    simpa using h3.2
  -- Step 4: If `Sa.card ≤ Sb.card`, `σ` ALREADY lands on `canonPlanes5`; if `Sa.card > Sb.card`, swap `Sa` and `Sb`!
  have hbuild_ordered : ∀ (A B : Finset (Fin 5)) (p : ℕ × ℕ × ℕ), p ∈ canonPlanes5 →
      ∀ (τ : Equiv.Perm (Fin 5)),
        (∀ x : Fin 5 → F2,
          (L₁ (fun i => x (τ.symm i)) + c₁ = 0 ∧ L₂ (fun i => x (τ.symm i)) + c₂ = 0) ↔
          (bitOfMask (getAff5 p.1 false) (fin5ToNat x) = 1 ∧ bitOfMask (getAff5 p.2.1 false) (fin5ToNat x) = 1)) →
        ∃ (σ' : Equiv.Perm (Fin 5)) (p' : ℕ × ℕ × ℕ), p' ∈ canonPlanes5 ∧
          (∀ x : Fin 5 → F2,
            (L₁ (fun i => x (σ'.symm i)) + c₁ = 0 ∧ L₂ (fun i => x (σ'.symm i)) + c₂ = 0) ↔
            (bitOfMask (getAff5 p'.1 false) (fin5ToNat x) = 1 ∧ bitOfMask (getAff5 p'.2.1 false) (fin5ToNat x) = 1)) :=
    fun _ _ p hp τ hτ => ⟨τ, p, hp, hτ⟩
  -- For any `σ` with `hm1_eq, hm2_eq`, rewrite `(L₁, L₂)` via `hP_eq` and `bitOfMask_getAff5`!
  have hdirect : ∀ (m1 m2 : ℕ) (p : ℕ × ℕ × ℕ), p ∈ canonPlanes5 →
      m1 = p.1 → m2 = p.2.1 → linToMask5 M₁' = m1 → linToMask5 M₂' = m2 →
      ∃ (σ' : Equiv.Perm (Fin 5)) (p' : ℕ × ℕ × ℕ), p' ∈ canonPlanes5 ∧
        (∀ x : Fin 5 → F2,
          (L₁ (fun i => x (σ'.symm i)) + c₁ = 0 ∧ L₂ (fun i => x (σ'.symm i)) + c₂ = 0) ↔
          (bitOfMask (getAff5 p'.1 false) (fin5ToNat x) = 1 ∧ bitOfMask (getAff5 p'.2.1 false) (fin5ToNat x) = 1)) := by
    intro m1 m2 p hp h1 h2 hm1 hm2
    refine ⟨σ, p, hp, fun x => ?_⟩
    rw [hP_eq]
    have e1 := bitOfMask_getAff5 M₁' 0 x; simp only [decide_eq_false zero_ne_one, add_zero] at e1
    have e2 := bitOfMask_getAff5 M₂' 0 x; simp only [decide_eq_false zero_ne_one, add_zero] at e2
    rw [hm1, h1] at e1; rw [hm2, h2] at e2
    change (M₁' x = 1 ∧ M₂' x = 1) ↔ _
    rw [← e1, ← e2]
  -- Swap helper: permute `[0..a+b)` by reversing `Sa` and `Sb` (or just call `exists_perm_four_blocks ∅ Sb Sa Sd`)!
  have hswap : ∀ (p : ℕ × ℕ × ℕ), p ∈ canonPlanes5 →
      ((1 <<< Sb.card) - 1 = p.1 ∧ (((1 <<< Sa.card) - 1) <<< Sb.card) = p.2.1) →
      ∃ (σ' : Equiv.Perm (Fin 5)) (p' : ℕ × ℕ × ℕ), p' ∈ canonPlanes5 ∧
        (∀ x : Fin 5 → F2,
          (L₁ (fun i => x (σ'.symm i)) + c₁ = 0 ∧ L₂ (fun i => x (σ'.symm i)) + c₂ = 0) ↔
          (bitOfMask (getAff5 p'.1 false) (fin5ToNat x) = 1 ∧ bitOfMask (getAff5 p'.2.1 false) (fin5ToNat x) = 1)) := by
    intro p hp ⟨hp1, hp2⟩
    have hScEmpty : Sc = ∅ := Finset.card_eq_zero.mp hSc0
    obtain ⟨σ', _, hσb', hσa'⟩ := exists_perm_four_blocks ∅ Sb Sa Sd
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.1] at h2; exact zero_ne_one h2.1)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.2] at h2; exact one_ne_zero h2.2)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.1] at h2; exact one_ne_zero h2.1)
      (fun i => by
        rcases f2_eq_zero_or_one (M₁ (Pi.single i 1)) with h1 | h1 <;>
        rcases f2_eq_zero_or_one (M₂ (Pi.single i 1)) with h2 | h2
        · right; right; right; simp [Sd, h1, h2]
        · right; left; simp [Sb, h1, h2]
        · right; right; left; simp [Sa, h1, h2]
        · exfalso; have : i ∈ Sc := by simp [Sc, h1, h2]
          rw [hScEmpty] at this; exact Finset.notMem_empty i this)
    let N₁' := permLin σ'.symm M₂
    let N₂' := permLin σ'.symm M₁
    have hn1 : linToMask5 N₁' = p.1 := by
      rw [← hp1]; unfold linToMask5 fin5ToNat
      have hbit : ∀ j : Fin 5, N₁' (Pi.single j 1) = 1 ↔ j.val < Sb.card := by
        intro j; rw [permLin_single, Equiv.symm_symm]
        have := hσb' j; simp only [Finset.card_empty, zero_add, Nat.zero_le, true_and] at this
        constructor
        · intro h2
          rcases f2_eq_zero_or_one (M₁ (Pi.single (σ' j) 1)) with h1 | h1
          · exact this.mp (by simp [Sb, h1, h2])
          · exfalso; have : σ' j ∈ Sc := by simp [Sc, h1, h2]
            rw [hScEmpty] at this; exact Finset.notMem_empty _ this
        · intro hlt; exact (Finset.mem_filter.mp (this.mpr hlt)).2.2
      simp_rw [hbit]; rw [Fin.sum_univ_five]
      have : Sb.card ≤ 5 := by omega
      interval_cases Sb.card <;> decide
    have hn2 : linToMask5 N₂' = p.2.1 := by
      rw [← hp2]; unfold linToMask5 fin5ToNat
      have hbit : ∀ j : Fin 5, N₂' (Pi.single j 1) = 1 ↔ (Sb.card ≤ j.val ∧ j.val < Sb.card + Sa.card) := by
        intro j; rw [permLin_single, Equiv.symm_symm]
        have := hσa' j; simp only [Finset.card_empty, zero_add] at this
        constructor
        · intro h1
          rcases f2_eq_zero_or_one (M₂ (Pi.single (σ' j) 1)) with h2 | h2
          · exact this.mp (by simp [Sa, h1, h2])
          · exfalso; have : σ' j ∈ Sc := by simp [Sc, h1, h2]
            rw [hScEmpty] at this; exact Finset.notMem_empty _ this
        · intro hlt; exact (Finset.mem_filter.mp (this.mpr hlt)).2.1
      simp_rw [hbit]; rw [Fin.sum_univ_five]
      have ha5 : Sa.card ≤ 5 := by omega
      have hb5 : Sb.card ≤ 5 := by omega
      interval_cases Sb.card <;> interval_cases Sa.card <;> first | omega | decide
    refine ⟨σ', p, hp, fun x => ?_⟩
    rw [hP_eq, and_comm]
    have e1 := bitOfMask_getAff5 N₁' 0 x; simp only [decide_eq_false zero_ne_one, add_zero, hn1] at e1
    have e2 := bitOfMask_getAff5 N₂' 0 x; simp only [decide_eq_false zero_ne_one, add_zero, hn2] at e2
    change (N₁' x = 1 ∧ N₂' x = 1) ↔ _
    rw [← e1, ← e2]
  rcases hab_mem with h | h | h | h | h | h | h
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact hdirect 1 30 (1, 30, 0) (by simp [canonPlanes5]) rfl rfl
      (by rw [hm1_eq, hSc0, ha]; decide) (by rw [hm2_eq, hSc0, ha, hb]; decide)
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact hswap (1, 30, 0) (by simp [canonPlanes5]) ⟨by rw [hb]; decide, by rw [ha, hb]; decide⟩
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact hdirect 3 28 (3, 28, 0) (by simp [canonPlanes5]) rfl rfl
      (by rw [hm1_eq, hSc0, ha]; decide) (by rw [hm2_eq, hSc0, ha, hb]; decide)
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact hswap (3, 28, 0) (by simp [canonPlanes5]) ⟨by rw [hb]; decide, by rw [ha, hb]; decide⟩
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact hdirect 1 6 (1, 6, 0x00FFFF00) (by simp [canonPlanes5]) rfl rfl
      (by rw [hm1_eq, hSc0, ha]; decide) (by rw [hm2_eq, hSc0, ha, hb]; decide)
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact hswap (1, 6, 0x00FFFF00) (by simp [canonPlanes5]) ⟨by rw [hb]; decide, by rw [ha, hb]; decide⟩
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact hdirect 3 12 (3, 12, 0xFFFF0000) (by simp [canonPlanes5]) rfl rfl
      (by rw [hm1_eq, hSc0, ha]; decide) (by rw [hm2_eq, hSc0, ha, hb]; decide)

open Classical in
/-- Helper: If `L_a, L_b` are linearly independent linear functionals on `Fin 5 → F2` and `h` has
`IsSumOfAffineProducts 2 h` on `{L_a x = c_a ∧ L_b x = c_b}` (actually globally on `Fin 5 → F2`),
then `∑ x ∈ {L_a x = c_a ∧ L_b x = c_b}, h x = 0`! -/
private lemma sum_on_3plane_eq_zero_of_deg2 (L_a L_b : (Fin 5 → F2) →ₗ[F2] F2) (c_a c_b : F2)
    (_hLa : L_a ≠ 0) (_hLb : L_b ≠ 0) (_hLab : L_a ≠ L_b)
    (h : (Fin 5 → F2) → F2) (hh : IsSumOfAffineProducts 2 h) :
    (∑ x : Fin 5 → F2, if (L_a x = c_a ∧ L_b x = c_b) then h x else 0) = 0 := by
  let φ : (Fin 5 → F2) →ₗ[F2] (Fin 2 → F2) :=
    { toFun := fun x i => if i = 0 then L_a x else L_b x
      map_add' := fun x y => by funext i; fin_cases i <;> simp
      map_smul' := fun r x => by funext i; fin_cases i <;> simp }
  let W : Submodule F2 (Fin 5 → F2) := LinearMap.ker φ
  have hdim : 2 < Module.finrank F2 W := by
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    have hle : Module.finrank F2 (LinearMap.range φ) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      rwa [Module.finrank_fin_fun] at this
    rw [Module.finrank_fin_fun] at hr
    change 2 < Module.finrank F2 (LinearMap.ker φ)
    omega
  by_cases hex : ∃ a : Fin 5 → F2, L_a a = c_a ∧ L_b a = c_b
  · rcases hex with ⟨a, ha1, ha2⟩
    have haa : a + a = 0 := funext fun i => f2_add_self (a i)
    have hbij : (∑ x : Fin 5 → F2, if (L_a x = c_a ∧ L_b x = c_b) then h x else 0) =
        ∑ w : W, h (a + w.1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun x hx => ⟨x + a, ?_⟩) ?_ ?_ ?_ ?_
      · have hx' := (Finset.mem_filter.mp hx).2
        rw [LinearMap.mem_ker]; funext i; fin_cases i
        · simp [φ, hx'.1, ha1, f2_add_self]
        · simp [φ, hx'.2, ha2, f2_add_self]
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ hEq
        have h1 : x₁ + a = x₂ + a := congrArg Subtype.val hEq
        calc x₁ = (x₁ + a) + a := by rw [add_assoc, haa, add_zero]
          _ = (x₂ + a) + a := by rw [h1]
          _ = x₂ := by rw [add_assoc, haa, add_zero]
      · intro w _
        refine ⟨a + w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have hw0 := congrFun (LinearMap.mem_ker.mp w.2) 0
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply] at hw0
          simp [ha1, hw0]
        · have hw1 := congrFun (LinearMap.mem_ker.mp w.2) 1
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, one_ne_zero, ↓reduceIte, Pi.zero_apply] at hw1
          simp [ha2, hw1]
        · apply Subtype.ext; dsimp only; rw [add_comm a w.1, add_assoc, haa, add_zero]
      · intro x _; dsimp only; rw [add_comm a (x + a), add_assoc, haa, add_zero]
    rw [hbij]
    exact sum_affine_subspace_eq_zero_of_deg_lt hh a W hdim
  · push Not at hex
    refine Finset.sum_eq_zero fun x _ => if_neg fun h => hex x h.1 h.2

open Classical in
/-- **Exact Lower Bound `L^∧(mod3Ind 5 0) ≥ 5` (`mod3_5_0_andSize_ge_five`):**
Ruling out `F.andSize ≤ 4` for `mod3Ind 5 0` with ZERO `native_decide` and ZERO `maxHeartbeats`! -/
theorem mod3_5_0_andSize_ge_five (F : SharedMultFormula (Fin 5 → F2))
    (hF : F.eval = mod3Ind 5 0) : 5 ≤ F.andSize := by
  -- Step 1: `∑ x, mod3Ind 5 0 x = 1`, so `¬ IsSumOfAffineProducts 4 (mod3Ind 5 0)`, hence `4 ≤ F.andSize`.
  have hfull_sum : ∑ x : Fin 5 → F2, mod3Ind 5 0 x = 1 := by
    have h1 := parity32_eq_sum mod3Lit5
    rw [check_mod3_5_full_odd, if_pos rfl] at h1
    simpa [bitOfMask_mod3Lit5] using h1.symm
  have hndeg4 : ¬ IsSumOfAffineProducts 4 (mod3Ind 5 0) :=
    not_deg_lt_of_full_sum_eq_one (by norm_num) (mod3Ind 5 0) hfull_sum
  have hge4 : 4 ≤ F.andSize := by
    by_contra hlt
    have hFdeg : IsSumOfAffineProducts (F.andSize + 1) (mod3Ind 5 0) := by
      rw [← hF]; exact F.eval_isSumOfAffineProducts
    exact hndeg4 (hFdeg.mono (by omega))
  -- Step 2: Suppose `F.andSize = 4`. Apply `sharedMultFormula_top_decomp`.
  by_contra hlt5
  have hsz4 : F.andSize = 4 := by omega
  obtain ⟨A, B, L, c, hABsz, hF_eq⟩ := sharedMultFormula_top_decomp F (by omega) (by rw [hsz4, hF]; exact hndeg4)
  -- WLOG `A.andSize ≤ B.andSize` (`(0, 3)` or `(1, 2)`).
  have hwlog : ∃ (A' B' : SharedMultFormula (Fin 5 → F2)),
      A'.andSize + B'.andSize = 3 ∧ A'.andSize ≤ B'.andSize ∧
      ∀ x, mod3Ind 5 0 x = A'.eval x * B'.eval x + (L x + c) := by
    by_cases hle : A.andSize ≤ B.andSize
    · exact ⟨A, B, by omega, hle, fun x => by rw [← hF, hF_eq]⟩
    · exact ⟨B, A, by omega, by omega, fun x => by rw [← hF, hF_eq, mul_comm]⟩
  rcases hwlog with ⟨A', B', hAB3, hAleB, hmod_eq⟩
  -- Helper: any `andSize = 0` formula is affine.
  have haff0 : ∀ G : SharedMultFormula (Fin 5 → F2), G.andSize = 0 →
      ∃ (LG : (Fin 5 → F2) →ₗ[F2] F2) (cG : F2), ∀ x, G.eval x = LG x + cG := by
    intro G
    induction G with
    | aff LG cG => intro _; exact ⟨LG, cG, fun _ => rfl⟩
    | xor G₁ G₂ ih₁ ih₂ =>
      intro h; simp only [SharedMultFormula.andSize] at h
      obtain ⟨L₁, c₁, h1⟩ := ih₁ (by omega)
      obtain ⟨L₂, c₂, h2⟩ := ih₂ (by omega)
      exact ⟨L₁ + L₂, c₁ + c₂, fun x => by simp [SharedMultFormula.eval, h1, h2]; ring⟩
    | mul _ _ _ _ => intro h; simp [SharedMultFormula.andSize] at h
  -- Case 1: `A'.andSize = 0, B'.andSize = 3` (Topology I).
  by_cases hA0 : A'.andSize = 0
  · obtain ⟨LA, cA, hLA_eq⟩ := haff0 A' hA0
    by_cases hLAz : LA = 0
    · apply hndeg4
      have hfn : mod3Ind 5 0 = fun x => cA * B'.eval x + (L x + c) := by
        funext x; rw [hmod_eq, hLA_eq, hLAz]; simp
      rw [hfn]
      exact (B'.eval_isSumOfAffineProducts.smul_const cA).mono (by omega) |>.add
        (IsSumOfAffineProducts.of_affine (by norm_num) L c)
    · exact mod3_5_0_not_affine_on_hyperplane LA L cA c hLAz fun x hx => by
        rw [hmod_eq, hLA_eq, hx, zero_mul, zero_add]
  -- Case 2: `A'.andSize = 1, B'.andSize = 2` (Topology II).
  have hA1 : A'.andSize = 1 := by omega
  have hB2 : B'.andSize = 2 := by omega
  have hA_ndeg1 : ¬ IsSumOfAffineProducts 1 A'.eval := by
    intro hA1d; apply hndeg4
    have hfn : mod3Ind 5 0 = fun x => A'.eval x * B'.eval x + (L x + c) := funext hmod_eq
    rw [hfn]
    exact ((hA1d.mul (B'.eval_isSumOfAffineProducts.mono (by omega : B'.andSize + 1 ≤ 3))).mono (by norm_num)).add
      (IsSumOfAffineProducts.of_affine (by norm_num) L c)
  have hB_ndeg2 : ¬ IsSumOfAffineProducts 2 B'.eval := by
    intro hB2d; apply hndeg4
    have hfn : mod3Ind 5 0 = fun x => A'.eval x * B'.eval x + (L x + c) := funext hmod_eq
    rw [hfn]
    exact (((A'.eval_isSumOfAffineProducts.mono (by omega : A'.andSize + 1 ≤ 2)).mul hB2d).mono (by norm_num)).add
      (IsSumOfAffineProducts.of_affine (by norm_num) L c)
  obtain ⟨A₁, A₂, L₃, c₃, hA12sz, hA_eq⟩ := sharedMultFormula_top_decomp A' (by omega) (by rw [hA1]; exact hA_ndeg1)
  obtain ⟨L₁, c₁, hL₁⟩ := haff0 A₁ (by omega)
  obtain ⟨L₂, c₂, hL₂⟩ := haff0 A₂ (by omega)
  have hA_form : ∀ x, A'.eval x = (L₁ x + c₁) * (L₂ x + c₂) + (L₃ x + c₃) := fun x => by
    rw [hA_eq, hL₁, hL₂]
  obtain ⟨B₁, B₂, LB, cB, hB12sz, hB_eq⟩ := sharedMultFormula_top_decomp B' (by omega) (by rw [hB2]; exact hB_ndeg2)
  have hB_wlog : ∃ (L₄ : (Fin 5 → F2) →ₗ[F2] F2) (c₄ : F2) (B_q : SharedMultFormula (Fin 5 → F2)),
      B_q.andSize = 1 ∧ ∀ x, B'.eval x = (L₄ x + c₄) * B_q.eval x + (LB x + cB) := by
    by_cases hb1 : B₁.andSize = 0
    · obtain ⟨L₄, c₄, hL₄⟩ := haff0 B₁ hb1
      exact ⟨L₄, c₄, B₂, by omega, fun x => by rw [hB_eq, hL₄]⟩
    · obtain ⟨L₄, c₄, hL₄⟩ := haff0 B₂ (by omega)
      exact ⟨L₄, c₄, B₁, by omega, fun x => by rw [hB_eq, hL₄, mul_comm]⟩
  rcases hB_wlog with ⟨L₄, c₄, B_q, hBq1, hB_form⟩
  -- `L₁, L₂` MUST be linearly independent (else `A'` is affine, contradicting `hA_ndeg1`).
  have hL₁_ne : L₁ ≠ 0 := by
    intro h0; apply hA_ndeg1
    have hfn : A'.eval = fun x => (c₁ • L₂ + L₃) x + (c₁ * c₂ + c₃) := by
      funext x; rw [hA_form, h0]; simp; ring
    rw [hfn]; exact IsSumOfAffineProducts.of_affine le_rfl _ _
  have hL₂_ne : L₂ ≠ 0 := by
    intro h0; apply hA_ndeg1
    have hfn : A'.eval = fun x => (c₂ • L₁ + L₃) x + (c₁ * c₂ + c₃) := by
      funext x; rw [hA_form, h0]; simp; ring
    rw [hfn]; exact IsSumOfAffineProducts.of_affine le_rfl _ _
  have hL₁₂_ne : L₁ ≠ L₂ := by
    intro hEq; apply hA_ndeg1
    have hfn : A'.eval = fun x => ((1 + c₁ + c₂) • L₁ + L₃) x + (c₁ * c₂ + c₃) := by
      funext x; rw [hA_form, hEq]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have hsq : L₂ x * L₂ x = L₂ x := f2_mul_self _
      calc (L₂ x + c₁) * (L₂ x + c₂) + (L₃ x + c₃)
          = L₂ x * L₂ x + (c₁ + c₂) * L₂ x + L₃ x + (c₁ * c₂ + c₃) := by ring
        _ = (1 + c₁ + c₂) * L₂ x + L₃ x + (c₁ * c₂ + c₃) := by rw [hsq]; ring
    rw [hfn]; exact IsSumOfAffineProducts.of_affine le_rfl _ _
  -- `L₄ ≠ 0` (else `B'` has degree `≤ 2`, contradicting `hB_ndeg2`).
  have hL₄_ne : L₄ ≠ 0 := by
    intro h0; apply hB_ndeg2
    have hfn : B'.eval = fun x => c₄ * B_q.eval x + (LB x + cB) := by
      funext x; rw [hB_form, h0]; simp
    rw [hfn]
    exact (B_q.eval_isSumOfAffineProducts.smul_const c₄).mono (by omega) |>.add
      (IsSumOfAffineProducts.of_affine (by norm_num) LB cB)
  -- `c₄ = 1` (`L₄(0) + c₄ = 1`): because on `H = {L₄ x + c₄ = 0}`, `mod3Ind 5 0 = A' * LB + aff` has degree `≤ 3`,
  -- whereas every linear hyperplane `0 ∈ H` (`c₄ = 0`) has `∑_{x ∈ H} mod3Ind 5 0 x = 1`!
  have hc₄_eq : c₄ = 1 := by
    rcases f2_eq_zero_or_one c₄ with rfl | h1
    · exfalso
      have hdeg3 : IsSumOfAffineProducts 3 (fun x => A'.eval x * (LB x + cB) + (L x + c)) :=
        ((A'.eval_isSumOfAffineProducts.mono (by omega : A'.andSize + 1 ≤ 2)).mul
          (IsSumOfAffineProducts.of_affine le_rfl LB cB)).add
          (IsSumOfAffineProducts.of_affine (by norm_num) L c)
      have hWdim : 3 < Module.finrank F2 (LinearMap.ker L₄) := by
        have hr := LinearMap.finrank_range_add_finrank_ker L₄
        have hle : Module.finrank F2 (LinearMap.range L₄) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range L₄)
          rwa [Module.finrank_self] at this
        rw [Module.finrank_fin_fun] at hr; omega
      have hsum0 := sum_affine_subspace_eq_zero_of_deg_lt hdeg3 0 (LinearMap.ker L₄) hWdim
      have hsum_mod3 : (∑ x : Fin 5 → F2, bitOfMask (mod3Lit5 &&& getAff5 (linToMask5 L₄) true) (fin5ToNat x)) = 0 := by
        have hbij : (∑ x : Fin 5 → F2, bitOfMask (mod3Lit5 &&& getAff5 (linToMask5 L₄) true) (fin5ToNat x)) =
            ∑ w : LinearMap.ker L₄, (A'.eval (0 + w.1) * (LB (0 + w.1) + cB) + (L (0 + w.1) + c)) := by
          have hterm : ∀ x : Fin 5 → F2,
              bitOfMask (mod3Lit5 &&& getAff5 (linToMask5 L₄) true) (fin5ToNat x) =
              if L₄ x = 0 then mod3Ind 5 0 x else 0 := fun x => by
            rw [bitOfMask_and, bitOfMask_mod3Lit5]
            have ha := bitOfMask_getAff5 L₄ 1 x
            simp only [decide_true] at ha; rw [ha]
            rcases f2_eq_zero_or_one (L₄ x) with h | h <;> simp [h, f2_add_self]
          simp_rw [hterm, ← Finset.sum_filter]
          refine Finset.sum_bij (fun x hx => ⟨x, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mp w.2⟩, rfl⟩)
            (fun x hx => ?_)
          have hLx0 : L₄ x = 0 := (Finset.mem_filter.mp hx).2
          dsimp only; rw [zero_add, hmod_eq, hB_form, hLx0, add_zero, zero_mul, zero_add]
        rw [hbij, hsum0]
      have hpar := parity32_eq_sum (mod3Lit5 &&& getAff5 (linToMask5 L₄) true)
      rw [hsum_mod3] at hpar
      have hchk := check_mod3_5_lin_hyperplanes_odd
      rw [List.all_eq_true] at hchk
      have hm4_pos : 1 ≤ linToMask5 L₄ := by
        have := (linToMask5_eq_zero_iff L₄).not.mpr hL₄_ne; omega
      have hm4_lt := linToMask5_lt L₄
      have hodd := hchk (linToMask5 L₄ - 1) (List.mem_range.mpr (by omega))
      have hsub : linToMask5 L₄ - 1 + 1 = linToMask5 L₄ := by omega
      rw [hsub] at hodd
      simp only [beq_iff_eq] at hodd
      rw [hodd, if_pos rfl] at hpar
      exact one_ne_zero hpar
    · exact h1
  -- Now split on `L₃ ∈ span{L₁, L₂}` (Subcase 2a) vs `L₃ ∉ span{L₁, L₂}` (Subcase 2b)!
  by_cases hL3_span : L₃ = 0 ∨ L₃ = L₁ ∨ L₃ = L₂ ∨ L₃ = L₁ + L₂
  · -- SUBCASE 2a: `A'` is constant on each of the 4 cosets of `ker L₁ ∩ ker L₂`!
    -- Since `deg(A') = 2`, either `A'` has weight 8 (`A' = P`, impossible by Case 1) or weight 24 (`A' = 1 + P'`).
    have hcoset : ∃ (a₁ a₂ : F2),
        (∀ x, A'.eval x = 0 ↔ (L₁ x = a₁ ∧ L₂ x = a₂)) ∨
        (∀ x, A'.eval x = 1 ↔ (L₁ x = a₁ ∧ L₂ x = a₂)) := by
      -- Express `A'.eval x = f(L₁ x, L₂ x)` where `f(u, v) = (u + c₁)(v + c₂) + (α u + β v + c₃)`
      have hex_ab : ∃ α β : F2, ∀ x, L₃ x = α * L₁ x + β * L₂ x := by
        rcases hL3_span with rfl | rfl | rfl | rfl
        · exact ⟨0, 0, fun x => by simp⟩
        · exact ⟨1, 0, fun x => by simp⟩
        · exact ⟨0, 1, fun x => by simp⟩
        · exact ⟨1, 1, fun x => by simp⟩
      rcases hex_ab with ⟨α, β, hαβ⟩
      let g : F2 → F2 → F2 := fun u v => (u + c₁) * (v + c₂) + (α * u + β * v + c₃)
      have hAg : ∀ x, A'.eval x = g (L₁ x) (L₂ x) := fun x => by rw [hA_form, hαβ]
      -- On `F2 × F2`, `g(u, v) = (u + c₁ + β)(v + c₂ + α) + (c₃ + c₁*α + c₂*β + α*β)` is either
      -- `1` at a unique `(a₁, a₂)` or `0` at a unique `(a₁, a₂)`!
      have hfac : ∀ u v : F2, g u v = (u + c₁ + β) * (v + c₂ + α) + (c₃ + c₁ * α + c₂ * β + α * β) := by
        intro u v
        have h2 : (2 : F2) = 0 := rfl
        dsimp only [g]; ring_nf; simp [h2]
      have hshift_eq : ∀ u s : F2, (u + s = 1) ↔ (u = s + 1) := by
        intro u s
        rcases f2_eq_zero_or_one u with rfl | rfl <;> rcases f2_eq_zero_or_one s with rfl | rfl <;> decide
      refine ⟨c₁ + β + 1, c₂ + α + 1, ?_⟩
      rcases f2_eq_zero_or_one (c₃ + c₁ * α + c₂ * β + α * β) with hconst | hconst
      · right; intro x
        rw [hAg, hfac, hconst, add_zero]
        rw [← hshift_eq (L₁ x) (c₁ + β), ← hshift_eq (L₂ x) (c₂ + α)]
        rcases f2_eq_zero_or_one (L₁ x + (c₁ + β)) with h1 | h1 <;>
          rcases f2_eq_zero_or_one (L₂ x + (c₂ + α)) with h2 | h2 <;>
          simp [add_assoc, h1, h2]
      · left; intro x
        rw [hAg, hfac, hconst]
        rw [← hshift_eq (L₁ x) (c₁ + β), ← hshift_eq (L₂ x) (c₂ + α)]
        rcases f2_eq_zero_or_one (L₁ x + (c₁ + β)) with h1 | h1 <;>
          rcases f2_eq_zero_or_one (L₂ x + (c₂ + α)) with h2 | h2 <;>
          simp [add_assoc, h1, h2, f2_add_self]
    rcases hcoset with ⟨a₁, a₂, hwt24 | hwt8⟩
    · -- Weight 24: `A' = 0` on 3-plane `P' = {L₁ x + a₁ = 0 ∧ L₂ x + a₂ = 0}`!
      have haff_P' : ∀ x, L₁ x + a₁ = 0 → L₂ x + a₂ = 0 → mod3Ind 5 0 x = L x + c := by
        intro x h1 h2
        have h1' : L₁ x = a₁ := by
          calc L₁ x = (L₁ x + a₁) + a₁ := by rw [add_assoc, f2_add_self, add_zero]
            _ = a₁ := by rw [h1, zero_add]
        have h2' : L₂ x = a₂ := by
          calc L₂ x = (L₂ x + a₂) + a₂ := by rw [add_assoc, f2_add_self, add_zero]
            _ = a₂ := by rw [h2, zero_add]
        rw [hmod_eq, (hwt24 x).mpr ⟨h1', h2'⟩, zero_mul, zero_add]
      obtain ⟨σ, p, hp_mem, hP_canon⟩ :=
        mod3_5_0_affine_3plane_canonical_orbit L₁ L₂ L a₁ a₂ c hL₁_ne hL₂_ne hL₁₂_ne haff_P'
      -- Now on `{L₄ x + 1 = 0} \ P'`, `A' = 1` and `B' = LB + cB`, so `mod3Ind 5 0 = (LB + L) + (cB + c)`!
      let L₄' := permLin σ.symm L₄
      have hL₄'_ne : L₄' ≠ 0 := by
        intro h0; apply hL₄_ne; refine LinearMap.ext fun x => ?_
        have := LinearMap.ext_iff.mp h0 (fun i => x (σ i))
        simpa [L₄', permLin] using this
      have hm4_pos : 1 ≤ linToMask5 L₄' := by
        have := (linToMask5_eq_zero_iff L₄').not.mpr hL₄'_ne; omega
      have hm4_lt := linToMask5_lt L₄'
      let domMask := getAff5 (linToMask5 L₄') false &&& ((getAff5 p.1 false &&& getAff5 p.2.1 false) ^^^ 0xFFFFFFFF)
      have hisAff_dom : isAffOn5 mod3Lit5 domMask = true := by
        refine bitOfMask_isAffOn5 mod3Lit5 domMask (by norm_num [mod3Lit5])
          (permLin σ.symm (LB + L)) (cB + c) fun x hx => ?_
        rw [bitOfMask_and, bitOfMask_compl32 _ _ (fin5ToNat_lt x), bitOfMask_and] at hx
        have hL4x : L₄ (fun i => x (σ.symm i)) = 1 := by
          have ha := bitOfMask_getAff5 L₄' 0 x; simp only [decide_eq_false zero_ne_one, add_zero] at ha
          rcases f2_eq_zero_or_one (bitOfMask (getAff5 (linToMask5 L₄') false) (fin5ToNat x)) with h | h
          · rw [h, zero_mul] at hx; exact absurd hx zero_ne_one
          · change L₄' x = 1; rw [← ha]; exact h
        have hnotP : ¬ (bitOfMask (getAff5 p.1 false) (fin5ToNat x) = 1 ∧
            bitOfMask (getAff5 p.2.1 false) (fin5ToNat x) = 1) := by
          rintro ⟨h1, h2⟩; rw [h1, h2, mul_one, f2_add_self, mul_zero] at hx; exact zero_ne_one hx
        have hA1x : A'.eval (fun i => x (σ.symm i)) = 1 := by
          rcases f2_eq_zero_or_one (A'.eval (fun i => x (σ.symm i))) with h0 | h1
          · exfalso; apply hnotP; rw [← hP_canon x]
            have ⟨e1, e2⟩ := (hwt24 (fun i => x (σ.symm i))).mp h0
            exact ⟨by rw [e1, f2_add_self], by rw [e2, f2_add_self]⟩
          · exact h1
        rw [bitOfMask_mod3Lit5, ← mod3Ind_comp_perm σ.symm x, hmod_eq, hA1x, one_mul, hB_form,
          hc₄_eq, hL4x, f2_add_self, zero_mul, zero_add]
        simp only [permLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]; ring
      have hchk := check_mod3_5_subcase2a
      rw [List.all_eq_true] at hchk
      have h1 := hchk p hp_mem
      rw [List.all_eq_true] at h1
      have h2 := h1 (linToMask5 L₄' - 1) (List.mem_range.mpr (by omega))
      have hsub : linToMask5 L₄' - 1 + 1 = linToMask5 L₄' := by omega
      rw [hsub] at h2
      dsimp only at h2
      rw [show getAff5 (linToMask5 L₄') false &&& (getAff5 p.1 false &&& getAff5 p.2.1 false ^^^ 0xFFFFFFFF) = domMask from rfl,
        hisAff_dom] at h2
      exact absurd h2 (by decide)
    · -- Weight 8: `A' = 0` on the hyperplane `{L₁ x = a₁ + 1}`, contradicting Case 1!
      exact mod3_5_0_not_affine_on_hyperplane L₁ L (a₁ + 1) c hL₁_ne fun x hx => by
        have hne : L₁ x ≠ a₁ := by
          intro hEq; rw [hEq, ← add_assoc, f2_add_self, zero_add] at hx; exact one_ne_zero hx
        have hA0x : A'.eval x = 0 :=
          (f2_eq_zero_or_one _).resolve_right fun h1 => hne ((hwt8 x).mp h1).1
        rw [hmod_eq, hA0x, zero_mul, zero_add]
  · -- SUBCASE 2b: `L₁, L₂, L₃` are linearly independent!
    push Not at hL3_span
    rcases hL3_span with ⟨hL₃_ne, hL₃₁_ne, hL₃₂_ne, hL₃₁₂_ne⟩
    -- `P_a := {L₁ x + c₁ = 0 ∧ L₃ x + c₃ = 0}` has `A' = 0`, so `mod3Ind 5 0` is affine on `P_a`!
    have haff_Pa : ∀ x, L₁ x + c₁ = 0 → L₃ x + c₃ = 0 → mod3Ind 5 0 x = L x + c := fun x h1 h3 => by
      rw [hmod_eq, hA_form, h1, h3, zero_mul, add_zero, zero_mul, zero_add]
    obtain ⟨σ, p, hp_mem, hPa_canon⟩ :=
      mod3_5_0_affine_3plane_canonical_orbit L₁ L₃ L c₁ c₃ c hL₁_ne hL₃_ne hL₃₁_ne.symm haff_Pa
    let L₁' := permLin σ.symm L₁
    let L₂' := permLin σ.symm L₂
    let L₃' := permLin σ.symm L₃
    let L₄' := permLin σ.symm L₄
    let L' := permLin σ.symm L
    let LB' := permLin σ.symm LB
    let v1 := p.1; let v2 := p.2.1; let tBase := p.2.2; let v3 := v1 ^^^ v2
    -- Note `v1, v2, v3` are all `< 32` and nonzero, and `getAff5 v1 true = 0, getAff5 v2 true = 0, getAff5 v3 false = 0` on `P_a`!
    have hv_props : v1 < 32 ∧ v2 < 32 ∧ v1 ≠ 0 ∧ v2 ≠ 0 ∧ v1 ≠ v2 ∧ v3 < 32 := by
      rcases (show p = (1, 30, 0) ∨ p = (3, 28, 0) ∨ p = (1, 6, 0x00FFFF00) ∨ p = (3, 12, 0xFFFF0000) by
        simpa [canonPlanes5] using hp_mem) with rfl | rfl | rfl | rfl <;> decide
    -- Any nonconstant affine form `M x + d` vanishing identically on `P_a = {v1 = 1 ∧ v2 = 1}` MUST be one of
    -- `(v1, true), (v2, true), (v3, false)`!
    have hvanish_Pa : ∀ (M : (Fin 5 → F2) →ₗ[F2] F2) (d : F2), M ≠ 0 →
        (∀ x : Fin 5 → F2, bitOfMask (getAff5 v1 false) (fin5ToNat x) = 1 →
          bitOfMask (getAff5 v2 false) (fin5ToNat x) = 1 → M x + d = 0) →
        (linToMask5 M, decide (d = 1)) = (v1, true) ∨
        (linToMask5 M, decide (d = 1)) = (v2, true) ∨
        (linToMask5 M, decide (d = 1)) = (v3, false) := by
      intro M d hM hvan
      have hm_lt := linToMask5_lt M
      have hm_ne0 : linToMask5 M ≠ 0 := (linToMask5_eq_zero_iff M).not.mpr hM
      have hmask0 : (getAff5 (linToMask5 M) (decide (d = 1)) &&& (getAff5 v1 false &&& getAff5 v2 false)) = 0 := by
        rw [← bitOfMask_eq_zero_iff _ _ (getAff5_lt _ hm_lt _)]
        intro x
        rw [bitOfMask_and, bitOfMask_and, bitOfMask_getAff5]
        rcases f2_eq_zero_or_one (bitOfMask (getAff5 v1 false) (fin5ToNat x)) with h1 | h1
        · simp [h1]
        · rcases f2_eq_zero_or_one (bitOfMask (getAff5 v2 false) (fin5ToNat x)) with h2 | h2
          · simp [h2]
          · rw [hvan x h1 h2, zero_mul]
      have hchk_van : canonPlanes5.all (fun q =>
          (List.range 31).all fun i =>
            let m := i + 1
            [false, true].all fun b =>
              if (getAff5 m b &&& (getAff5 q.1 false &&& getAff5 q.2.1 false)) == 0 then
                (m, b) == (q.1, true) || (m, b) == (q.2.1, true) || (m, b) == (q.1 ^^^ q.2.1, false)
              else true) = true := by decide
      rw [List.all_eq_true] at hchk_van
      have h1 := hchk_van p hp_mem
      rw [List.all_eq_true] at h1
      have h2 := h1 (linToMask5 M - 1) (List.mem_range.mpr (by omega))
      have hsub : linToMask5 M - 1 + 1 = linToMask5 M := by omega
      rw [hsub, List.all_eq_true] at h2
      have h3 := h2 (decide (d = 1)) (by cases decide (d = 1) <;> simp)
      change (if (getAff5 (linToMask5 M) (decide (d = 1)) &&& (getAff5 v1 false &&& getAff5 v2 false)) == 0 then
          ((linToMask5 M, decide (d = 1)) == (v1, true) ||
           (linToMask5 M, decide (d = 1)) == (v2, true) ||
           (linToMask5 M, decide (d = 1)) == (v3, false))
        else true) = true at h3
      rw [hmask0, beq_self_eq_true, if_pos rfl, Bool.or_eq_true, Bool.or_eq_true,
        beq_iff_eq, beq_iff_eq, beq_iff_eq] at h3
      rcases h3 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hL1'_ne : L₁' ≠ 0 := fun h => hL₁_ne (LinearMap.ext fun x => by simpa [L₁', permLin] using LinearMap.ext_iff.mp h (fun i => x (σ i)))
    have hL2'_ne : L₂' ≠ 0 := fun h => hL₂_ne (LinearMap.ext fun x => by simpa [L₂', permLin] using LinearMap.ext_iff.mp h (fun i => x (σ i)))
    have hL3'_ne : L₃' ≠ 0 := fun h => hL₃_ne (LinearMap.ext fun x => by simpa [L₃', permLin] using LinearMap.ext_iff.mp h (fun i => x (σ i)))
    have hL4'_ne : L₄' ≠ 0 := fun h => hL₄_ne (LinearMap.ext fun x => by simpa [L₄', permLin] using LinearMap.ext_iff.mp h (fun i => x (σ i)))
    have hL13'_ne : L₁' ≠ L₃' := fun h => hL₃₁_ne (LinearMap.ext fun x => by simpa [L₁', L₃', permLin] using (LinearMap.ext_iff.mp h (fun i => x (σ i))).symm)
    have h1_mem := hvanish_Pa L₁' c₁ hL1'_ne fun x hx1 hx2 => ((hPa_canon x).mpr ⟨hx1, hx2⟩).1
    have h3_mem := hvanish_Pa L₃' c₃ hL3'_ne fun x hx1 hx2 => ((hPa_canon x).mpr ⟨hx1, hx2⟩).2
    -- Identify indices `(i3, i1) ∈ [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]` in `eqs = [(v1,true),(v2,true),(v3,false)]`!
    let eqs := [(v1, true), (v2, true), (v3, false)]
    have hex_pair : ∃ i3 i1 : ℕ, (i3, i1) ∈ [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] ∧
        eqs.getD i3 (0, false) = (linToMask5 L₃', decide (c₃ = 1)) ∧
        eqs.getD i1 (0, false) = (linToMask5 L₁', decide (c₁ = 1)) := by
      have hm13_ne : linToMask5 L₁' ≠ linToMask5 L₃' := fun hEq => hL13'_ne (by
        have h0 : linToMask5 (L₁' + L₃') = 0 := by rw [linToMask5_add, hEq, Nat.xor_self]
        have hsum0 := (linToMask5_eq_zero_iff _).mp h0
        refine LinearMap.ext fun x => ?_
        have hx0 := LinearMap.ext_iff.mp hsum0 x
        simp only [LinearMap.add_apply, LinearMap.zero_apply] at hx0
        calc L₁' x = (L₁' x + L₃' x) + L₃' x := by rw [add_assoc, f2_add_self, add_zero]
          _ = L₃' x := by rw [hx0, zero_add])
      rcases h3_mem with h3 | h3 | h3 <;> rcases h1_mem with h1 | h1 | h1
      · exfalso; exact hm13_ne (by rw [Prod.mk.inj h1 |>.1, Prod.mk.inj h3 |>.1])
      · exact ⟨0, 1, by simp, h3.symm, h1.symm⟩
      · exact ⟨0, 2, by simp, h3.symm, h1.symm⟩
      · exact ⟨1, 0, by simp, h3.symm, h1.symm⟩
      · exfalso; exact hm13_ne (by rw [Prod.mk.inj h1 |>.1, Prod.mk.inj h3 |>.1])
      · exact ⟨1, 2, by simp, h3.symm, h1.symm⟩
      · exact ⟨2, 0, by simp, h3.symm, h1.symm⟩
      · exact ⟨2, 1, by simp, h3.symm, h1.symm⟩
      · exfalso; exact hm13_ne (by rw [Prod.mk.inj h1 |>.1, Prod.mk.inj h3 |>.1])
    rcases hex_pair with ⟨i3, i1, hp_pair, heq3, heq1⟩
    -- Check `m2 := linToMask5 L₂'` is not in `{0, v1, v2, v3}`!
    have hm2_notin : linToMask5 L₂' ≠ v1 ∧ linToMask5 L₂' ≠ v2 ∧ linToMask5 L₂' ≠ v3 := by
      have hm13_set : {linToMask5 L₁', linToMask5 L₃', linToMask5 L₁' ^^^ linToMask5 L₃'} = ({v1, v2, v3} : Set ℕ) := by
        have hv123 : v1 ^^^ v2 = v3 ∧ v2 ^^^ v1 = v3 ∧ v1 ^^^ v3 = v2 ∧
            v3 ^^^ v1 = v2 ∧ v2 ^^^ v3 = v1 ∧ v3 ^^^ v2 = v1 := by
          rcases (show p = (1, 30, 0) ∨ p = (3, 28, 0) ∨ p = (1, 6, 0x00FFFF00) ∨ p = (3, 12, 0xFFFF0000) by
            simpa [canonPlanes5] using hp_mem) with rfl | rfl | rfl | rfl <;> decide
        have h13_vals : (linToMask5 L₁', linToMask5 L₃') ∈
            [(v2, v1), (v3, v1), (v1, v2), (v3, v2), (v1, v3), (v2, v3)] := by
          rcases (show (i3, i1) = (0, 1) ∨ (i3, i1) = (0, 2) ∨ (i3, i1) = (1, 0) ∨
              (i3, i1) = (1, 2) ∨ (i3, i1) = (2, 0) ∨ (i3, i1) = (2, 1) by simpa using hp_pair) with
            h | h | h | h | h | h <;>
          (rcases Prod.mk.inj h with ⟨rfl, rfl⟩;
           simp only [eqs, List.getD_cons_zero, List.getD_cons_succ] at heq3 heq1;
           rw [← (Prod.mk.inj heq1).1, ← (Prod.mk.inj heq3).1]; simp)
        have hperm3 : ∀ a b c : ℕ, ({b, a, c} : Set ℕ) = {a, b, c} ∧ ({c, a, b} : Set ℕ) = {a, b, c} ∧
            ({c, b, a} : Set ℕ) = {a, b, c} ∧ ({a, c, b} : Set ℕ) = {a, b, c} ∧ ({b, c, a} : Set ℕ) = {a, b, c} := by
          intro a b c
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          all_goals
            ext z
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro (rfl | rfl | rfl) <;> simp
            · rintro (rfl | rfl | rfl) <;> simp
        rcases (by simpa using h13_vals :
            (linToMask5 L₁' = v2 ∧ linToMask5 L₃' = v1) ∨ (linToMask5 L₁' = v3 ∧ linToMask5 L₃' = v1) ∨
            (linToMask5 L₁' = v1 ∧ linToMask5 L₃' = v2) ∨ (linToMask5 L₁' = v3 ∧ linToMask5 L₃' = v2) ∨
            (linToMask5 L₁' = v1 ∧ linToMask5 L₃' = v3) ∨ (linToMask5 L₁' = v2 ∧ linToMask5 L₃' = v3)) with
          ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
        · rw [h1, h3, hv123.2.1]; exact (hperm3 v1 v2 v3).1
        · rw [h1, h3, hv123.2.2.2.1]; exact (hperm3 v1 v2 v3).2.1
        · rw [h1, h3, hv123.1]
        · rw [h1, h3, hv123.2.2.2.2.2]; exact (hperm3 v1 v2 v3).2.2.1
        · rw [h1, h3, hv123.2.2.1]; exact (hperm3 v1 v2 v3).2.2.2.1
        · rw [h1, h3, hv123.2.2.2.2.1]; exact (hperm3 v1 v2 v3).2.2.2.2
      have hnot_in : linToMask5 L₂' ∉ ({linToMask5 L₁', linToMask5 L₃', linToMask5 L₁' ^^^ linToMask5 L₃'} : Set ℕ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h | h)
        · apply hL₁₂_ne; refine LinearMap.ext fun x => ?_
          have h0 : linToMask5 (L₁' + L₂') = 0 := by rw [linToMask5_add, h, Nat.xor_self]
          have hsum := LinearMap.ext_iff.mp ((linToMask5_eq_zero_iff _).mp h0) (fun i => x (σ i))
          simp only [L₁', L₂', permLin, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Equiv.apply_symm_apply, LinearMap.zero_apply] at hsum
          calc L₁ x = (L₁ x + L₂ x) + L₂ x := by rw [add_assoc, f2_add_self, add_zero]
            _ = L₂ x := by rw [hsum, zero_add]
        · apply hL₃₂_ne; refine LinearMap.ext fun x => ?_
          have h0 : linToMask5 (L₃' + L₂') = 0 := by rw [linToMask5_add, h, Nat.xor_self]
          have hsum := LinearMap.ext_iff.mp ((linToMask5_eq_zero_iff _).mp h0) (fun i => x (σ i))
          simp only [L₃', L₂', permLin, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Equiv.apply_symm_apply, LinearMap.zero_apply] at hsum
          calc L₃ x = (L₃ x + L₂ x) + L₂ x := by rw [add_assoc, f2_add_self, add_zero]
            _ = L₂ x := by rw [hsum, zero_add]
        · apply hL₃₁₂_ne; refine LinearMap.ext fun x => ?_
          have h0 : linToMask5 ((L₁' + L₃') + L₂') = 0 := by
            rw [linToMask5_add, linToMask5_add, h, Nat.xor_self]
          have hsum := LinearMap.ext_iff.mp ((linToMask5_eq_zero_iff _).mp h0) (fun i => x (σ i))
          simp only [L₁', L₂', L₃', permLin, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Equiv.apply_symm_apply, LinearMap.zero_apply] at hsum
          calc L₃ x = ((L₁ x + L₃ x) + L₂ x) + (L₁ x + L₂ x) := by
                have h2 : (2 : F2) = 0 := rfl; ring_nf; simp [h2]
            _ = L₁ x + L₂ x := by rw [hsum, zero_add]
      rw [hm13_set] at hnot_in
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot_in
      exact ⟨hnot_in.1, hnot_in.2.1, hnot_in.2.2⟩
    -- Identify `tL := getAff5 (linToMask5 L') (decide (c = 1)) ∈ candsL`!
    let tv1 := getAff5 v1 false
    let tv2 := getAff5 v2 false
    let candsL := [tBase, tBase ^^^ tv1 ^^^ 0xFFFFFFFF, tBase ^^^ tv2 ^^^ 0xFFFFFFFF, tBase ^^^ tv1 ^^^ tv2]
    let tL := getAff5 (linToMask5 L') (decide (c = 1))
    have htL_mem : tL ∈ candsL := by
      -- Since `L' + c` agrees with `mod3Lit5` on `P_a`, and `tBase` ALSO agrees with `mod3Lit5` on `P_a`,
      -- `(tL ^^^ tBase) &&& (tv1 &&& tv2) = 0`!
      have hbase_ok : ((mod3Lit5 ^^^ tBase) &&& (tv1 &&& tv2)) = 0 := by
        have hcb := check_canonBases5
        rw [List.all_eq_true] at hcb
        simpa [tv1, tv2, v1, v2, tBase] using hcb p hp_mem
      have hL_ok : ((mod3Lit5 ^^^ tL) &&& (tv1 &&& tv2)) = 0 := by
        have hlt : mod3Lit5 ^^^ tL < 2 ^ 32 :=
          xor_lt_two_pow' (n := 32) (by norm_num [mod3Lit5])
            (getAff5_lt (linToMask5 L') (linToMask5_lt L') (decide (c = 1)))
        rw [← bitOfMask_eq_zero_iff _ _ hlt]
        intro x
        rw [bitOfMask_and, bitOfMask_xor, bitOfMask_mod3Lit5, bitOfMask_getAff5, bitOfMask_and]
        rcases f2_eq_zero_or_one (bitOfMask tv1 (fin5ToNat x)) with h1 | h1
        · simp [h1]
        · rcases f2_eq_zero_or_one (bitOfMask tv2 (fin5ToNat x)) with h2 | h2
          · simp [h2]
          · rw [h1, h2, mul_one, mul_one, ← mod3Ind_comp_perm σ.symm x]
            have ⟨hp1, hp2⟩ := (hPa_canon x).mpr ⟨h1, h2⟩
            rw [haff_Pa _ hp1 hp2]; exact f2_add_self _
      have hchk_cands : canonPlanes5.all (fun q =>
          (List.range 32).all fun m =>
            [false, true].all fun b =>
              let t := getAff5 m b
              let pM := getAff5 q.1 false &&& getAff5 q.2.1 false
              if ((mod3Lit5 ^^^ t) &&& pM) == 0 then
                [q.2.2, q.2.2 ^^^ getAff5 q.1 false ^^^ 0xFFFFFFFF,
                 q.2.2 ^^^ getAff5 q.2.1 false ^^^ 0xFFFFFFFF,
                 q.2.2 ^^^ getAff5 q.1 false ^^^ getAff5 q.2.1 false].contains t
              else true) = true := by decide
      rw [List.all_eq_true] at hchk_cands
      have h1 := hchk_cands p hp_mem
      rw [List.all_eq_true] at h1
      have h2 := h1 (linToMask5 L') (List.mem_range.mpr (linToMask5_lt L'))
      rw [List.all_eq_true] at h2
      have h3 := h2 (decide (c = 1)) (by cases decide (c = 1) <;> simp)
      change (if ((mod3Lit5 ^^^ tL) &&& (tv1 &&& tv2)) == 0 then candsL.contains tL else true) = true at h3
      rw [hL_ok, beq_self_eq_true, if_pos rfl] at h3
      exact List.contains_iff_mem.mp h3
    -- Now invoke `checkSubcase2bPlane` on `p`!
    have hchk2b : checkSubcase2bPlane v1 v2 tBase = true := by
      rcases (show p = (1, 30, 0) ∨ p = (3, 28, 0) ∨ p = (1, 6, 0x00FFFF00) ∨ p = (3, 12, 0xFFFF0000) by
        simpa [canonPlanes5] using hp_mem) with rfl | rfl | rfl | rfl
      · exact check_mod3_5_subcase2b_0
      · exact check_mod3_5_subcase2b_1
      · exact check_mod3_5_subcase2b_2
      · exact check_mod3_5_subcase2b_3
    unfold checkSubcase2bPlane at hchk2b
    rw [List.all_eq_true] at hchk2b
    have hstep1 := hchk2b (i3, i1) hp_pair
    dsimp only at hstep1
    change ((List.range 31).all fun j => _) = true at hstep1
    rw [List.all_eq_true] at hstep1
    have hm2_pos : 1 ≤ linToMask5 L₂' := by
      have := (linToMask5_eq_zero_iff L₂').not.mpr hL2'_ne; omega
    have hm2_lt := linToMask5_lt L₂'
    have hstep2 := hstep1 (linToMask5 L₂' - 1) (List.mem_range.mpr (by omega))
    have hm2_sub : linToMask5 L₂' - 1 + 1 = linToMask5 L₂' := by omega
    rw [hm2_sub] at hstep2
    have hcond_m2 : (linToMask5 L₂' == v1 || linToMask5 L₂' == v2 || linToMask5 L₂' == v3) = false := by
      simp [hm2_notin.1, hm2_notin.2.1, hm2_notin.2.2]
    change (if (linToMask5 L₂' == v1 || linToMask5 L₂' == v2 || linToMask5 L₂' == v3) then true else _) = true at hstep2
    rw [hcond_m2, if_neg Bool.false_ne_true, List.all_eq_true] at hstep2
    have hstep3 := hstep2 (decide (c₂ = 1)) (by cases decide (c₂ = 1) <;> simp)
    rw [List.all_eq_true] at hstep3
    have hstep4 := hstep3 tL htL_mem
    -- Set the masks `t1, t2, t3, A, A0, h` and match them to `L₁', L₂', L₃', A', mod3 + L' + c`!
    let t3 := getAff5 (linToMask5 L₃') (decide (c₃ = 1))
    let t1 := getAff5 (linToMask5 L₁') (decide (c₁ = 1))
    let t2 := getAff5 (linToMask5 L₂') (decide (c₂ = 1))
    let Amask := (t1 &&& t2) ^^^ t3
    let A0mask := Amask ^^^ 0xFFFFFFFF
    let hmask := mod3Lit5 ^^^ tL
    have heq_t1 : getAff5 (eqs.getD i1 (0, false)).1 (eqs.getD i1 (0, false)).2 = t1 := by rw [heq1]
    have heq_t3 : getAff5 (eqs.getD i3 (0, false)).1 (eqs.getD i3 (0, false)).2 = t3 := by rw [heq3]
    have hA_bit : ∀ x : Fin 5 → F2, bitOfMask Amask (fin5ToNat x) = A'.eval (fun i => x (σ.symm i)) := fun x => by
      simp only [Amask, t1, t2, t3]
      rw [bitOfMask_xor, bitOfMask_and, bitOfMask_getAff5, bitOfMask_getAff5, bitOfMask_getAff5, hA_form]
      rfl
    have hh_bit : ∀ x : Fin 5 → F2,
        bitOfMask hmask (fin5ToNat x) = mod3Ind 5 0 (fun i => x (σ.symm i)) + (L (fun i => x (σ.symm i)) + c) := fun x => by
      simp only [hmask, tL]
      rw [bitOfMask_xor, bitOfMask_mod3Lit5, bitOfMask_getAff5, ← mod3Ind_comp_perm σ.symm x]
      rfl
    have hh_lt : hmask < 2 ^ 32 :=
      xor_lt_two_pow' (n := 32) (by norm_num [mod3Lit5])
        (getAff5_lt (linToMask5 L') (linToMask5_lt L') (decide (c = 1)))
    have hA0_zero : (hmask &&& A0mask) = 0 := by
      rw [← bitOfMask_eq_zero_iff _ _ hh_lt]
      intro x
      rw [bitOfMask_and, hh_bit, bitOfMask_compl32 _ _ (fin5ToNat_lt x), hA_bit]
      rw [hmod_eq]
      rcases f2_eq_zero_or_one (A'.eval (fun i => x (σ.symm i))) with h0 | h1
      · simp [h0, f2_add_self]
      · simp [h1, f2_add_self]
    have hstep4' : ((List.range 31).all fun k =>
        let m4 := k + 1
        let t4 := getAff5 m4 true
        if !(isAffOn5 hmask (Amask &&& (t4 ^^^ 0xFFFFFFFF))) then true
        else [(t1 ^^^ 0xFFFFFFFF) &&& t3, (t2 ^^^ 0xFFFFFFFF) &&& t3,
              ((t1 ^^^ t2) ^^^ 0xFFFFFFFF) &&& (t1 ^^^ t3), (t1 ^^^ t2) &&& t3,
              t2 &&& (t1 ^^^ t3), t1 &&& (t2 ^^^ t3)].any fun S =>
          ((S &&& t4) == S) && parity32 (hmask &&& S)) = true := by
      have heq_s : (if ((mod3Lit5 ^^^ tL) &&& A0mask) != 0 then true
          else ((List.range 31).all fun k =>
            let m4 := k + 1
            let t4 := getAff5 m4 true
            if !(isAffOn5 (mod3Lit5 ^^^ tL) (Amask &&& (t4 ^^^ 0xFFFFFFFF))) then true
            else [(t1 ^^^ 0xFFFFFFFF) &&& t3, (t2 ^^^ 0xFFFFFFFF) &&& t3,
                  ((t1 ^^^ t2) ^^^ 0xFFFFFFFF) &&& (t1 ^^^ t3), (t1 ^^^ t2) &&& t3,
                  t2 &&& (t1 ^^^ t3), t1 &&& (t2 ^^^ t3)].any fun S =>
              ((S &&& t4) == S) && parity32 ((mod3Lit5 ^^^ tL) &&& S))) = true := by
        dsimp only [eqs, v3] at heq_t1 heq_t3
        simpa only [heq_t1, heq_t3, Amask, A0mask, t2] using hstep4
      rw [show (mod3Lit5 ^^^ tL) &&& A0mask = 0 from hA0_zero] at heq_s
      simpa [hmask] using heq_s
    rw [List.all_eq_true] at hstep4'
    have hm4_pos : 1 ≤ linToMask5 L₄' := by
      have := (linToMask5_eq_zero_iff L₄').not.mpr hL4'_ne; omega
    have hm4_lt := linToMask5_lt L₄'
    have hstep5 := hstep4' (linToMask5 L₄' - 1) (List.mem_range.mpr (by omega))
    have hm4_sub : linToMask5 L₄' - 1 + 1 = linToMask5 L₄' := by omega
    dsimp only at hstep5
    rw [hm4_sub] at hstep5
    let t4 := getAff5 (linToMask5 L₄') true
    -- On `{Amask = 1 ∧ t4 = 0}` (i.e. `A' = 1 ∧ L₄' + 1 = 0`), `h = LB' + cB` is affine!
    have hisAff_h : isAffOn5 hmask (Amask &&& (t4 ^^^ 0xFFFFFFFF)) = true := by
      refine bitOfMask_isAffOn5 hmask _ hh_lt LB' cB fun x hx => ?_
      rw [bitOfMask_and, hA_bit, bitOfMask_compl32 _ _ (fin5ToNat_lt x)] at hx
      have hA1x : A'.eval (fun i => x (σ.symm i)) = 1 := by
        rcases f2_eq_zero_or_one (A'.eval (fun i => x (σ.symm i))) with h | h
        · rw [h, zero_mul] at hx; exact absurd hx zero_ne_one
        · exact h
      have hL4x : L₄ (fun i => x (σ.symm i)) + c₄ = 0 := by
        have ht4 := bitOfMask_getAff5 L₄' 1 x; simp only [decide_true] at ht4
        rw [hA1x, one_mul] at hx
        have ht4_0 : bitOfMask t4 (fin5ToNat x) = 0 := by
          rcases f2_eq_zero_or_one (bitOfMask t4 (fin5ToNat x)) with h | h
          · exact h
          · rw [h, f2_add_self] at hx; exact absurd hx zero_ne_one
        rw [ht4] at ht4_0
        rw [hc₄_eq]; exact ht4_0
      rw [hh_bit, hmod_eq, hA1x, one_mul, hB_form, hL4x, zero_mul, zero_add]
      have h2 : (2 : F2) = 0 := rfl
      change LB (fun i => x (σ.symm i)) + cB + (L (fun i => x (σ.symm i)) + c) +
          (L (fun i => x (σ.symm i)) + c) = LB (fun i => x (σ.symm i)) + cB
      ring_nf; simp [h2]
    rw [hisAff_h] at hstep5
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hstep5
    rcases hstep5 with ⟨S, hS_mem, hS_sub, hS_odd⟩
    -- Every `S` among the 6 planes is an affine 3-plane `{La x = ca ∧ Lb x = cb}` contained in `{A' = 1 ∧ L₄' + 1 = 1}`,
    -- so on `S`, `h = B_q + LB' + cB` has `IsSumOfAffineProducts 2`, hence `∑_{x ∈ S} h x = 0`, contradicting `hS_odd`!
    have hBq_deg2 : IsSumOfAffineProducts 2 (fun x : Fin 5 → F2 =>
        B_q.eval (fun i => x (σ.symm i)) + (LB' x + cB)) := by
      let σLin : (Fin 5 → F2) →ₗ[F2] (Fin 5 → F2) :=
        { toFun := fun x i => x (σ.symm i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have h1 : IsSumOfAffineProducts 2 (fun x => B_q.eval (σLin x)) := by
        have hEq : (fun x => B_q.eval (σLin x)) = (B_q.restrictAffine 0 σLin).eval := by
          funext x; simp [SharedMultFormula.restrictAffine_eval]
        rw [hEq]
        exact (B_q.restrictAffine 0 σLin).eval_isSumOfAffineProducts.mono
          (by rw [SharedMultFormula.restrictAffine_andSize, hBq1])
      exact h1.add (IsSumOfAffineProducts.of_affine (by norm_num) LB' cB)
    have hkill_plane : ∀ (La Lb : (Fin 5 → F2) →ₗ[F2] F2) (ca cb : F2),
        La ≠ 0 → Lb ≠ 0 → La ≠ Lb →
        (∀ x : Fin 5 → F2, bitOfMask S (fin5ToNat x) = 1 ↔ (La x = ca ∧ Lb x = cb)) →
        (∀ x : Fin 5 → F2, bitOfMask S (fin5ToNat x) = 1 → A'.eval (fun i => x (σ.symm i)) = 1) →
        False := by
      intro La Lb ca cb hLa hLb hLab hS_char hS_inA
      have hsum0 := sum_on_3plane_eq_zero_of_deg2 La Lb ca cb hLa hLb hLab _ hBq_deg2
      have hsum_eq : (∑ x : Fin 5 → F2, bitOfMask (hmask &&& S) (fin5ToNat x)) =
          ∑ x : Fin 5 → F2, if (La x = ca ∧ Lb x = cb) then (B_q.eval (fun i => x (σ.symm i)) + (LB' x + cB)) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [bitOfMask_and]
        by_cases hSx : bitOfMask S (fin5ToNat x) = 1
        · rw [hSx, mul_one, if_pos ((hS_char x).mp hSx), hh_bit, hmod_eq, hS_inA x hSx, one_mul, hB_form]
          have ht4x : bitOfMask t4 (fin5ToNat x) = 1 := by
            have h1 := congrArg (fun m => bitOfMask m (fin5ToNat x)) hS_sub
            rw [bitOfMask_and, hSx, one_mul] at h1; exact h1
          have hL4x : L₄ (fun i => x (σ.symm i)) + c₄ = 1 := by
            have ha := bitOfMask_getAff5 L₄' 1 x; simp only [decide_true] at ha
            rw [hc₄_eq]; change L₄' x + 1 = 1; rw [← ha]; exact ht4x
          rw [hL4x, one_mul]
          have h2 : (2 : F2) = 0 := rfl
          change B_q.eval (fun i => x (σ.symm i)) + (LB (fun i => x (σ.symm i)) + cB) +
              (L (fun i => x (σ.symm i)) + c) + (L (fun i => x (σ.symm i)) + c) =
            B_q.eval (fun i => x (σ.symm i)) + (LB (fun i => x (σ.symm i)) + cB)
          ring_nf; simp [h2]
        · have hSx0 : bitOfMask S (fin5ToNat x) = 0 := (f2_eq_zero_or_one _).resolve_right hSx
          rw [hSx0, mul_zero, if_neg (fun h => hSx ((hS_char x).mpr h))]
      have hpar := parity32_eq_sum (hmask &&& S)
      rw [hS_odd, if_pos rfl, hsum_eq, hsum0] at hpar
      exact one_ne_zero hpar
    -- Helper linear-independence facts for `L₁', L₂', L₃'`:
    have hL12'_ne : L₁' ≠ L₂' := fun h => hL₁₂_ne (LinearMap.ext fun x => by simpa [L₁', L₂', permLin] using LinearMap.ext_iff.mp h (fun i => x (σ i)))
    have hL23'_ne : L₂' ≠ L₃' := fun h => hL₃₂_ne (LinearMap.ext fun x => by simpa [L₂', L₃', permLin] using (LinearMap.ext_iff.mp h (fun i => x (σ i))).symm)
    have hL12_ne0 : L₁' + L₂' ≠ 0 := fun h => hL12'_ne (LinearMap.ext fun x => by have hx := LinearMap.ext_iff.mp h x; simp only [LinearMap.add_apply, LinearMap.zero_apply] at hx; calc L₁' x = (L₁' x + L₂' x) + L₂' x := by rw [add_assoc, f2_add_self, add_zero]
      _ = L₂' x := by rw [hx, zero_add])
    have hL13_ne0 : L₁' + L₃' ≠ 0 := fun h => hL13'_ne (LinearMap.ext fun x => by have hx := LinearMap.ext_iff.mp h x; simp only [LinearMap.add_apply, LinearMap.zero_apply] at hx; calc L₁' x = (L₁' x + L₃' x) + L₃' x := by rw [add_assoc, f2_add_self, add_zero]
      _ = L₃' x := by rw [hx, zero_add])
    have hL23_ne0 : L₂' + L₃' ≠ 0 := fun h => hL23'_ne (LinearMap.ext fun x => by have hx := LinearMap.ext_iff.mp h x; simp only [LinearMap.add_apply, LinearMap.zero_apply] at hx; calc L₂' x = (L₂' x + L₃' x) + L₃' x := by rw [add_assoc, f2_add_self, add_zero]
      _ = L₃' x := by rw [hx, zero_add])
    have hL12_ne_L3 : L₁' + L₂' ≠ L₃' := fun h => hL₃₁₂_ne (LinearMap.ext fun x => by simpa [L₁', L₂', L₃', permLin] using (LinearMap.ext_iff.mp h (fun i => x (σ i))).symm)
    have hL12_ne_L13 : L₁' + L₂' ≠ L₁' + L₃' := fun h => hL23'_ne (LinearMap.ext fun x => by have hx := LinearMap.ext_iff.mp h x; simp only [LinearMap.add_apply] at hx; calc L₂' x = L₁' x + (L₁' x + L₂' x) := by rw [← add_assoc, f2_add_self, zero_add]
      _ = L₁' x + (L₁' x + L₃' x) := by rw [hx]
      _ = L₃' x := by rw [← add_assoc, f2_add_self, zero_add])
    have hL2_ne_L13 : L₂' ≠ L₁' + L₃' := fun h => hL12_ne_L3 (LinearMap.ext fun x => by have hx := LinearMap.ext_iff.mp h x; simp only [LinearMap.add_apply] at hx ⊢; calc L₁' x + L₂' x = L₁' x + (L₁' x + L₃' x) := by rw [hx]
      _ = L₃' x := by rw [← add_assoc, f2_add_self, zero_add])
    have hL1_ne_L23 : L₁' ≠ L₂' + L₃' := fun h => hL12_ne_L3 (LinearMap.ext fun x => by have hx := LinearMap.ext_iff.mp h x; simp only [LinearMap.add_apply] at hx ⊢; calc L₁' x + L₂' x = (L₂' x + L₃' x) + L₂' x := by rw [hx]
      _ = L₃' x := by rw [add_comm (L₂' x), add_assoc, f2_add_self, add_zero])
    -- Fast context-free `F2` arithmetic helpers for all 6 planes `S₁..S₆`!
    have hmul1 : ∀ a b : F2, a * b = 1 ↔ a = 1 ∧ b = 1 := fun a b => by
      rcases f2_eq_zero_or_one a with rfl | rfl <;> rcases f2_eq_zero_or_one b with rfl | rfl <;> decide
    have hadd0 : ∀ a c : F2, a + c + 1 = 1 ↔ a = c := fun a c => by
      rcases f2_eq_zero_or_one a with rfl | rfl <;> rcases f2_eq_zero_or_one c with rfl | rfl <;> decide
    have hadd1 : ∀ a c : F2, a + c = 1 ↔ a = c + 1 := fun a c => by
      rcases f2_eq_zero_or_one a with rfl | rfl <;> rcases f2_eq_zero_or_one c with rfl | rfl <;> decide
    have hA_val : ∀ a b d : F2,
        ((a + 1) * d = 1 → a * b + d = 1) ∧
        ((b + 1) * d = 1 → a * b + d = 1) ∧
        ((a + b + 1) * (a + d) = 1 → a * b + d = 1) ∧
        ((a + b) * d = 1 → a * b + d = 1) ∧
        (b * (a + d) = 1 → a * b + d = 1) ∧
        (a * (b + d) = 1 → a * b + d = 1) := fun a b d => by
      rcases f2_eq_zero_or_one a with rfl | rfl <;>
      rcases f2_eq_zero_or_one b with rfl | rfl <;>
      rcases f2_eq_zero_or_one d with rfl | rfl <;> decide
    have hA_perm : ∀ x : Fin 5 → F2,
        A'.eval (fun i => x (σ.symm i)) = (L₁' x + c₁) * (L₂' x + c₂) + (L₃' x + c₃) := fun x => hA_form _
    -- Dispatch all 6 planes `S₁..S₆`!
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS_mem
    rcases hS_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · -- S1 = (~t1) & t3: `{L₁' x = c₁ ∧ L₃' x = c₃ + 1}`
      exact hkill_plane L₁' L₃' c₁ (c₃ + 1) hL1'_ne hL3'_ne hL13'_ne
        (fun x => by
          rw [bitOfMask_and, bitOfMask_compl32 _ _ (fin5ToNat_lt x), bitOfMask_getAff5, bitOfMask_getAff5,
            hmul1, hadd0, hadd1])
        (fun x hx => by
          rw [bitOfMask_and, bitOfMask_compl32 _ _ (fin5ToNat_lt x), bitOfMask_getAff5, bitOfMask_getAff5] at hx
          rw [hA_perm x]
          exact (hA_val (L₁' x + c₁) (L₂' x + c₂) (L₃' x + c₃)).1 hx)
    · -- S2 = (~t2) & t3: `{L₂' x = c₂ ∧ L₃' x = c₃ + 1}`
      exact hkill_plane L₂' L₃' c₂ (c₃ + 1) hL2'_ne hL3'_ne hL23'_ne
        (fun x => by
          rw [bitOfMask_and, bitOfMask_compl32 _ _ (fin5ToNat_lt x), bitOfMask_getAff5, bitOfMask_getAff5,
            hmul1, hadd0, hadd1])
        (fun x hx => by
          rw [bitOfMask_and, bitOfMask_compl32 _ _ (fin5ToNat_lt x), bitOfMask_getAff5, bitOfMask_getAff5] at hx
          rw [hA_perm x]
          exact (hA_val (L₁' x + c₁) (L₂' x + c₂) (L₃' x + c₃)).2.1 hx)
    · -- S3 = (~(t1 ^ t2)) & (t1 ^ t3): `{(L₁'+L₂') x = c₁+c₂ ∧ (L₁'+L₃') x = c₁+c₃+1}`
      exact hkill_plane (L₁' + L₂') (L₁' + L₃') (c₁ + c₂) (c₁ + c₃ + 1) hL12_ne0 hL13_ne0 hL12_ne_L13
        (fun x => by
          rw [bitOfMask_and, bitOfMask_compl32 _ _ (fin5ToNat_lt x), bitOfMask_xor, bitOfMask_xor,
            bitOfMask_getAff5, bitOfMask_getAff5, bitOfMask_getAff5, hmul1]
          have h12 : (L₁' x + c₁) + (L₂' x + c₂) = (L₁' + L₂') x + (c₁ + c₂) := by
            simp only [LinearMap.add_apply]; ring
          have h13 : (L₁' x + c₁) + (L₃' x + c₃) = (L₁' + L₃') x + (c₁ + c₃) := by
            simp only [LinearMap.add_apply]; ring
          rw [h12, h13, hadd0, hadd1])
        (fun x hx => by
          rw [bitOfMask_and, bitOfMask_compl32 _ _ (fin5ToNat_lt x), bitOfMask_xor, bitOfMask_xor,
            bitOfMask_getAff5, bitOfMask_getAff5, bitOfMask_getAff5] at hx
          rw [hA_perm x]
          exact (hA_val (L₁' x + c₁) (L₂' x + c₂) (L₃' x + c₃)).2.2.1 hx)
    · -- S4 = (t1 ^ t2) & t3: `{(L₁'+L₂') x = c₁+c₂+1 ∧ L₃' x = c₃+1}`
      exact hkill_plane (L₁' + L₂') L₃' (c₁ + c₂ + 1) (c₃ + 1) hL12_ne0 hL3'_ne hL12_ne_L3
        (fun x => by
          rw [bitOfMask_and, bitOfMask_xor, bitOfMask_getAff5, bitOfMask_getAff5, bitOfMask_getAff5, hmul1]
          have h12 : (L₁' x + c₁) + (L₂' x + c₂) = (L₁' + L₂') x + (c₁ + c₂) := by
            simp only [LinearMap.add_apply]; ring
          rw [h12, hadd1, hadd1])
        (fun x hx => by
          rw [bitOfMask_and, bitOfMask_xor, bitOfMask_getAff5, bitOfMask_getAff5, bitOfMask_getAff5] at hx
          rw [hA_perm x]
          exact (hA_val (L₁' x + c₁) (L₂' x + c₂) (L₃' x + c₃)).2.2.2.1 hx)
    · -- S5 = t2 & (t1 ^ t3): `{L₂' x = c₂+1 ∧ (L₁'+L₃') x = c₁+c₃+1}`
      exact hkill_plane L₂' (L₁' + L₃') (c₂ + 1) (c₁ + c₃ + 1) hL2'_ne hL13_ne0 hL2_ne_L13
        (fun x => by
          rw [bitOfMask_and, bitOfMask_xor, bitOfMask_getAff5, bitOfMask_getAff5, bitOfMask_getAff5, hmul1]
          have h13 : (L₁' x + c₁) + (L₃' x + c₃) = (L₁' + L₃') x + (c₁ + c₃) := by
            simp only [LinearMap.add_apply]; ring
          rw [h13, hadd1, hadd1])
        (fun x hx => by
          rw [bitOfMask_and, bitOfMask_xor, bitOfMask_getAff5, bitOfMask_getAff5, bitOfMask_getAff5] at hx
          rw [hA_perm x]
          exact (hA_val (L₁' x + c₁) (L₂' x + c₂) (L₃' x + c₃)).2.2.2.2.1 hx)
    · -- S6 = t1 & (t2 ^ t3): `{L₁' x = c₁+1 ∧ (L₂'+L₃') x = c₂+c₃+1}`
      exact hkill_plane L₁' (L₂' + L₃') (c₁ + 1) (c₂ + c₃ + 1) hL1'_ne hL23_ne0 hL1_ne_L23
        (fun x => by
          rw [bitOfMask_and, bitOfMask_xor, bitOfMask_getAff5, bitOfMask_getAff5, bitOfMask_getAff5, hmul1]
          have h23 : (L₂' x + c₂) + (L₃' x + c₃) = (L₂' + L₃') x + (c₂ + c₃) := by
            simp only [LinearMap.add_apply]; ring
          rw [h23, hadd1, hadd1])
        (fun x hx => by
          rw [bitOfMask_and, bitOfMask_xor, bitOfMask_getAff5, bitOfMask_getAff5, bitOfMask_getAff5] at hx
          rw [hA_perm x]
          exact (hA_val (L₁' x + c₁) (L₂' x + c₂) (L₃' x + c₃)).2.2.2.2.2 hx)

/-- Exact `L^∧(mod3Ind n r)` classification for ALL `n = 1..5` (`(0,0,0), (1,0,1), (1,2,2), (3,3,2), (5,3,5)`)! -/
theorem mod3_exact_small_n_andSize :
    -- Upper bounds (achieved by explicit `SharedMultFormula`s)
    (∀ n r, ∃ F : SharedMultFormula (Fin n → F2), F.eval = mod3Ind n r ∧ F.andSize ≤ mod3UpperBound n r) ∧
    -- Exact matching lower bounds for EVERY `(n, r)` with `n ∈ {1, 2, 3, 4, 5}`:
    (∀ F : SharedMultFormula (Fin 2 → F2), F.eval = mod3Ind 2 0 → 1 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 2 → F2), F.eval = mod3Ind 2 2 → 1 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 3 → F2), F.eval = mod3Ind 3 0 → 1 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 3 → F2), F.eval = mod3Ind 3 1 → 2 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 3 → F2), F.eval = mod3Ind 3 2 → 2 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 4 → F2), F.eval = mod3Ind 4 0 → 3 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 4 → F2), F.eval = mod3Ind 4 1 → 3 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 4 → F2), F.eval = mod3Ind 4 2 → 2 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 5 → F2), F.eval = mod3Ind 5 0 → 5 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 5 → F2), F.eval = mod3Ind 5 1 → 3 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 5 → F2), F.eval = mod3Ind 5 2 → 5 ≤ F.andSize) := by
  -- Helper: standard basis vector `e_i` in `Fin n → F2`.
  let stdB : ∀ {n : ℕ}, Fin n → (Fin n → F2) := fun i => Pi.single i 1
  -- Helper: check `iterDirDeriv` on the first `d` standard basis vectors at `0` equals `1`.
  have hdeg_lb : ∀ {n d : ℕ} (r : ℕ), 1 ≤ d → d ≤ n →
      (∑ S : Finset (Fin d), mod3Ind n r (fun j => if h : j.val < d then (if ⟨j.val, h⟩ ∈ S then 1 else 0) else 0)) = 1 →
      ∀ F : SharedMultFormula (Fin n → F2), F.eval = mod3Ind n r → d - 1 ≤ F.andSize := by
    intro n d r _ hdn hsum F hF
    let v : Fin d → (Fin n → F2) := fun i => Pi.single ⟨i.val, lt_of_lt_of_le i.isLt hdn⟩ 1
    have h1 : iterDirDeriv (List.ofFn v) (mod3Ind n r) 0 = 1 := by
      rw [iterDirDeriv_ofFn_eq_sum_subsets]
      rw [← hsum]
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1; funext j
      simp only [zero_add, Finset.sum_apply, v, Pi.single_apply]
      by_cases hj : j.val < d
      · rw [dif_pos hj]
        let i₀ : Fin d := ⟨j.val, hj⟩
        have hjeq : ∀ i : Fin d, (j = (⟨i.val, lt_of_lt_of_le i.isLt hdn⟩ : Fin n)) ↔ (i = i₀) := fun i =>
          ⟨fun h => Fin.ext (congrArg Fin.val h).symm, fun h => Fin.ext (by rw [h])⟩
        simp_rw [hjeq]
        by_cases hi₀ : i₀ ∈ S
        · rw [if_pos hi₀, Finset.sum_eq_single i₀ (fun i _ hne => if_neg hne) (fun h => absurd hi₀ h)]
          simp
        · rw [if_neg hi₀]
          exact Finset.sum_eq_zero fun i hi => if_neg fun h => hi₀ (by rw [← h]; exact hi)
      · rw [dif_neg hj]
        exact Finset.sum_eq_zero fun i _ => if_neg fun h => hj (by rw [h]; exact i.isLt)
    have hge := andSize_ge_of_iterDirDeriv_eq_one (List.ofFn v) 0 h1 F hF
    simpa using hge
  -- In `hdeg_lb`, notice `hammingWeight (fun j => if h : j.val < d then (if ⟨j.val, h⟩ ∈ S then 1 else 0) else 0) = S.card`!
  have hsum_choose : ∀ (n d r : ℕ), d ≤ n →
      (∑ S : Finset (Fin d), mod3Ind n r (fun j => if h : j.val < d then (if ⟨j.val, h⟩ ∈ S then 1 else 0) else 0)) =
      ∑ k ∈ Finset.range (d + 1), if k % 3 = r % 3 then ((d.choose k : ℕ) : F2) else 0 := by
    intro n d r hdn
    have hterm : ∀ S : Finset (Fin d),
        mod3Ind n r (fun j => if h : j.val < d then (if ⟨j.val, h⟩ ∈ S then 1 else 0) else 0) =
        if S.card % 3 = r % 3 then 1 else 0 := by
      intro S
      unfold mod3Ind
      have hw : hammingWeight (fun j : Fin n => if h : j.val < d then (if ⟨j.val, h⟩ ∈ S then (1 : F2) else 0) else 0) = S.card := by
        have hemb_inj : Function.Injective (fun i : Fin d => (⟨i.val, lt_of_lt_of_le i.isLt hdn⟩ : Fin n)) :=
          fun a b h => Fin.ext (show a.val = b.val from congrArg (fun x : Fin n => x.val) h)
        let emb : Fin d ↪ Fin n := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hdn⟩, hemb_inj⟩
        have hfilt : Finset.univ.filter (fun j : Fin n =>
            (if h : j.val < d then (if ⟨j.val, h⟩ ∈ S then (1 : F2) else 0) else 0) = 1) = S.map emb := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro h1
            by_cases hlt : j.val < d
            · rw [dif_pos hlt] at h1
              by_cases hm : (⟨j.val, hlt⟩ : Fin d) ∈ S
              · exact ⟨⟨j.val, hlt⟩, hm, rfl⟩
              · rw [if_neg hm] at h1; exact absurd h1 zero_ne_one
            · rw [dif_neg hlt] at h1; exact absurd h1 zero_ne_one
          · rintro ⟨i, hi, rfl⟩
            change (if h : i.val < d then (if ⟨i.val, h⟩ ∈ S then (1 : F2) else 0) else 0) = 1
            rw [dif_pos i.isLt, if_pos hi]
        unfold hammingWeight
        rw [hfilt, Finset.card_map]
      rw [hw]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (d + 1))
      (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card = k) =
        (Finset.univ : Finset (Fin d)).powersetCard k := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt]
    have hconst : (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        if S.card % 3 = r % 3 then (1 : F2) else 0) =
        ∑ _S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, if k % 3 = r % 3 then (1 : F2) else 0 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    split_ifs <;> simp
  have hdeg_from_choose : ∀ {n d : ℕ} (r : ℕ), 1 ≤ d → d ≤ n →
      (∑ k ∈ Finset.range (d + 1), if k % 3 = r % 3 then ((d.choose k : ℕ) : F2) else 0) = 1 →
      ∀ F : SharedMultFormula (Fin n → F2), F.eval = mod3Ind n r → d - 1 ≤ F.andSize :=
    fun {n d} r hd1 hdn hc => hdeg_lb r hd1 hdn (by rw [hsum_choose n d r hdn, hc])
  refine ⟨exists_mod3_formula_le_upperBound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdeg_from_choose (n := 2) (d := 2) 0 (by norm_num) (by norm_num) (by decide)
  · exact hdeg_from_choose (n := 2) (d := 2) 2 (by norm_num) (by norm_num) (by decide)
  · exact hdeg_from_choose (n := 3) (d := 2) 0 (by norm_num) (by norm_num) (by decide)
  · exact hdeg_from_choose (n := 3) (d := 3) 1 (by norm_num) (by norm_num) (by decide)
  · exact hdeg_from_choose (n := 3) (d := 3) 2 (by norm_num) (by norm_num) (by decide)
  · exact hdeg_from_choose (n := 4) (d := 4) 0 (by norm_num) (by norm_num) (by decide)
  · exact hdeg_from_choose (n := 4) (d := 4) 1 (by norm_num) (by norm_num) (by decide)
  · exact hdeg_from_choose (n := 4) (d := 3) 2 (by norm_num) (by norm_num) (by decide)
  · exact mod3_5_0_andSize_ge_five
  · exact hdeg_from_choose (n := 5) (d := 4) 1 (by norm_num) (by norm_num) (by decide)
  · -- `n = 5, r = 2` reduces to `n = 5, r = 0` via complement shift `x ↦ x + 1`!
    intro F hF
    let F' : SharedMultFormula (Fin 5 → F2) := F.restrictAffine (fun _ => 1) LinearMap.id
    have hF'_ev : F'.eval = mod3Ind 5 0 := by
      funext x
      simp only [F', SharedMultFormula.restrictAffine_eval, LinearMap.id_apply, hF, mod3Ind]
      have hadd := hammingWeight_add_ones x
      have hcomm : (fun _ : Fin 5 => (1 : F2)) + x = fun i => x i + 1 := by
        funext i; simp [add_comm]
      rw [hcomm]
      have hiff : hammingWeight (fun i => x i + 1) % 3 = 2 % 3 ↔ hammingWeight x % 3 = 0 % 3 := by omega
      simp only [hiff]
    have hge := mod3_5_0_andSize_ge_five F' hF'_ev
    rwa [SharedMultFormula.restrictAffine_andSize] at hge

/-- **HEADLINE COMBINED `MOD_3` UPPER & EXACT SMALL-`n` THEOREM (`mod3_self_complementarity_and_one_and_f4_merge`):**
Bundles:
1. Exact 1-AND `𝔽_4^*` merge formula (`T(2m) = 4 T(m) + 1`),
2. Universal Self-Complementarity Reduction `s_{(-n) mod 3}(n) ≤ s_{(-n) mod 3}(n - 1)` for all `n ≥ 2`,
3. Explicit quadratic bound `64 * F.andSize + 25 ≤ 11 * n²` (slashing `L^∧(MOD_3)` to `≤ (11/64) n²`) for all `n ≥ 14`,
4. Explicit optimal values `s(2,0)=1, s(3,0)=1, s(4,0)=3, s(5,0)=5, s(6,0)≤5, s(8,0)≤11`, and exact `L^∧(mod3Ind n r)` for all `n = 1..5`! -/
theorem mod3_self_complementarity_and_one_and_f4_merge :
    (∀ (m T : ℕ), (∀ r, ∃ F : SharedMultFormula (Fin m → F2), F.eval = mod3Ind m r ∧ F.andSize ≤ T) →
      ∀ r, ∃ F : SharedMultFormula (Fin (m + m) → F2), F.eval = mod3Ind (m + m) r ∧ F.andSize ≤ 4 * T + 1) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ G : SharedMultFormula (Fin (n - 1) → F2),
      G.eval = mod3Ind (n - 1) (3 - n % 3) →
      ∃ F : SharedMultFormula (Fin n → F2), F.eval = mod3Ind n (3 - n % 3) ∧ F.andSize ≤ G.andSize) ∧
    (∀ n, 14 ≤ n → ∀ r, ∃ F : SharedMultFormula (Fin n → F2),
      F.eval = mod3Ind n r ∧ 64 * F.andSize + 25 ≤ 11 * n ^ 2) ∧
    (∃ F : SharedMultFormula (Fin 8 → F2), F.eval = mod3Ind 8 0 ∧ F.andSize ≤ 11) ∧
    (∃ F : SharedMultFormula (Fin 6 → F2), F.eval = mod3Ind 6 0 ∧ F.andSize ≤ 5) ∧
    (∀ F : SharedMultFormula (Fin 5 → F2), F.eval = mod3Ind 5 0 → 5 ≤ F.andSize) ∧
    (∀ F : SharedMultFormula (Fin 5 → F2), F.eval = mod3Ind 5 2 → 5 ≤ F.andSize) := by
  refine ⟨?_, fun hn G hG => mod3_self_complementarity_reduction hn G hG, ?_, ?_, ?_,
    mod3_5_0_andSize_ge_five, mod3_exact_small_n_andSize.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro m T hT r
    obtain ⟨FL0, hL0, sL0⟩ := hT ((0 + 1) % 3)
    obtain ⟨FL1, hL1, sL1⟩ := hT ((0 + 2) % 3)
    obtain ⟨FR0, hR0, sR0⟩ := hT ((r % 3 + 3 - (0 + 1) % 3) % 3)
    obtain ⟨FR1, hR1, sR1⟩ := hT ((r % 3 + 3 - (0 + 2) % 3) % 3)
    obtain ⟨F, hF_ev, hF_sz⟩ := mod3_one_and_f4_merge_formula m m r 0 FL0 FL1 FR0 FR1 hL0 hL1 hR0 hR1
    exact ⟨F, hF_ev, by omega⟩
  · intro n hn r
    obtain ⟨F, hF_ev, hF_sz⟩ := exists_mod3_formula_le_upperBound n r
    have hq := mod3UpperBound_le_eleven_sixtyfourths_sq n hn r
    exact ⟨F, hF_ev, by omega⟩
  · obtain ⟨F, hF_ev, hF_sz⟩ := exists_mod3_formula_le_upperBound 8 0
    exact ⟨F, hF_ev, by rw [mod3UpperBound_small_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hF_sz; exact hF_sz⟩
  · obtain ⟨F, hF_ev, hF_sz⟩ := exists_mod3_formula_le_upperBound 6 0
    exact ⟨F, hF_ev, by rw [mod3UpperBound_small_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hF_sz; exact hF_sz⟩

end Part3A_Mod3MergeSelfCompAndExactSmallN

section Part3B_Mod3SixLineGowersAndFourierBounds

/-- Primitive cube root of unity `ω = -1/2 + i√3/2 = e^{2πi/3} ∈ ℂ`. -/
noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma omega3_sq : omega3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · simp only [sq, omega3, Complex.mul_re]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  · simp only [sq, omega3, Complex.mul_im]
    ring

lemma omega3_cube : omega3 ^ 3 = 1 := by
  have h : omega3 ^ 3 = omega3 ^ 2 * omega3 := by ring
  rw [h, omega3_sq]
  apply Complex.ext
  · simp only [omega3, Complex.mul_re, Complex.one_re]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  · simp only [omega3, Complex.mul_im, Complex.one_im]
    ring

lemma one_add_omega3_add_sq : (1 : ℂ) + omega3 + omega3 ^ 2 = 0 := by
  rw [omega3_sq]
  apply Complex.ext
  · simp [omega3]; ring
  · simp [omega3]

lemma star_omega3 : star omega3 = omega3 ^ 2 := by
  rw [omega3_sq]
  apply Complex.ext <;> simp [omega3]

lemma omega3_mul_star : omega3 * star omega3 = 1 := by
  rw [star_omega3]
  calc omega3 * omega3 ^ 2 = omega3 ^ 3 := by ring
    _ = 1 := omega3_cube

lemma omega3_pow_mod3 (m : ℕ) : omega3 ^ m = omega3 ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3]
  rw [pow_add, pow_mul, omega3_cube, one_pow, one_mul]

lemma norm_omega3 : ‖omega3‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : omega3.re * omega3.re + omega3.im * omega3.im = 1 := by
    simp only [omega3]; linarith
  rw [h1, Real.sqrt_one]

lemma norm_one_add_omega3 : ‖(1 : ℂ) + omega3‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : ((1 : ℂ) + omega3).re * ((1 : ℂ) + omega3).re +
      ((1 : ℂ) + omega3).im * ((1 : ℂ) + omega3).im = 1 := by
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, omega3]
    linarith
  rw [h1, Real.sqrt_one]

lemma norm_one_sub_omega3 : ‖(1 : ℂ) - omega3‖ = Real.sqrt 3 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : ((1 : ℂ) - omega3).re * ((1 : ℂ) - omega3).re +
      ((1 : ℂ) - omega3).im * ((1 : ℂ) - omega3).im = 3 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, omega3]
    linarith
  rw [h1]

/-- Exact 1-bit `MOD_3` character `ψ₁(x) = ω^{x.val}` on `F2`. -/
noncomputable def mod3Char1 (x : F2) : ℂ :=
  if x = 1 then omega3 else 1

/-- Exact `n`-bit `MOD_3` character `ψ_n(x) = ω^{|x|}` on `Fin n → F2`. -/
noncomputable def mod3CharN (n : ℕ) (x : Fin n → F2) : ℂ :=
  omega3 ^ (hammingWeight x)

private lemma mod3Char1_mul_star (x : F2) : mod3Char1 x * star (mod3Char1 x) = 1 := by
  unfold mod3Char1
  split_ifs
  · exact omega3_mul_star
  · simp

private lemma mod3CharN_eq_prod (n : ℕ) (x : Fin n → F2) :
    mod3CharN n x = ∏ i : Fin n, mod3Char1 (x i) := by
  unfold mod3CharN mod3Char1
  rw [hammingWeight_eq_sum]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard : (Finset.univ.filter fun i : Fin n => x i = 1).card =
      ∑ i : Fin n, if x i = 1 then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hcard]

/-- Pointwise phase alignment bound: for EVERY `m, r : ℕ`,
  `Re(ω^{3 - r % 3} * (-1)^{1_{m ≡ r (mod 3)}} * ω^m) ≤ -1/2`. -/
private lemma re_mod3_phase_le_neg_half (m r : ℕ) :
    (omega3 ^ (3 - r % 3) * ((-1 : ℂ) ^ (if m % 3 = r % 3 then 1 else 0) * omega3 ^ m)).re ≤
      -(1 / 2 : ℝ) := by
  have hmul : omega3 ^ (3 - r % 3) * ((-1 : ℂ) ^ (if m % 3 = r % 3 then 1 else 0) * omega3 ^ m) =
      (-1 : ℂ) ^ (if m % 3 = r % 3 then 1 else 0) * omega3 ^ ((3 - r % 3 + m) % 3) := by
    rw [← omega3_pow_mod3, pow_add]; ring
  rw [hmul]
  have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  by_cases heq : m % 3 = r % 3
  · have h0 : (3 - r % 3 + m) % 3 = 0 := by omega
    rw [if_pos heq, h0]
    norm_num
  · have h12 : (3 - r % 3 + m) % 3 = 1 ∨ (3 - r % 3 + m) % 3 = 2 := by omega
    rw [if_neg heq, pow_zero, one_mul]
    rcases h12 with h1 | h2
    · rw [h1, pow_one]; simp [omega3]; norm_num
    · rw [h2, omega3_sq]; simp; norm_num

/-- Gowers `U^k` cube product `∏_{S ⊆ Fin k} C^{|S|} f(x + ∑_{i ∈ S} h_i)`. -/
def gowersCubeProd {V : Type*} [AddCommGroup V] (k : ℕ) (f : V → ℂ) (x : V) (h : Fin k → V) : ℂ :=
  ∏ S : Finset (Fin k),
    let y : V := x + ∑ i ∈ S, h i
    if Even S.card then f y else star (f y)

/-- Gowers `U^k` norm power `‖f‖_{U^k}^{2^k} = 𝔼_{x, h_1, ..., h_k} gowersCubeProd k f x h`. -/
noncomputable def gowersNormPow {V : Type*} [AddCommGroup V] [Fintype V] (k : ℕ) (f : V → ℂ) : ℂ :=
  (1 / (Fintype.card V : ℂ) ^ (k + 1)) * ∑ x : V, ∑ h : Fin k → V, gowersCubeProd k f x h

/-- Elementary finite Cauchy-Schwarz over `ℝ`: `(∑ i ∈ s, f i)^2 ≤ |s| * ∑ i ∈ s, (f i)^2`. -/
private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul]
      have : (∑ i ∈ s, 2 * f i) = 2 * ∑ i ∈ s, f i := (Finset.mul_sum s f 2).symm
      rw [this]; ring
    rw [hmid]; ring
  linarith

/-- Helper: parity-cardinality count of subsets of `Fin (d + 1)`: `2^d` even, `2^d` odd! -/
private lemma card_even_odd_subsets (d : ℕ) :
    ((Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun S => Even S.card)).card = 2 ^ d ∧
    ((Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun S => ¬ Even S.card)).card = 2 ^ d := by
  let toggle : Finset (Fin (d + 1)) → Finset (Fin (d + 1)) :=
    fun S => if (0 : Fin (d + 1)) ∈ S then S.erase 0 else insert 0 S
  have hinv : ∀ S, toggle (toggle S) = S := by
    intro S; unfold toggle
    by_cases h0 : (0 : Fin (d + 1)) ∈ S
    · simp [h0, Finset.insert_erase h0]
    · simp [h0, Finset.erase_insert h0]
  have hpar : ∀ S, Even (toggle S).card ↔ ¬ Even S.card := by
    intro S; unfold toggle
    by_cases h0 : (0 : Fin (d + 1)) ∈ S
    · rw [if_pos h0, Finset.card_erase_of_mem h0]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
      rw [Nat.even_sub hpos]; simp
    · rw [if_neg h0, Finset.card_insert_of_notMem h0, Nat.even_add_one]
  set E := (Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun S => Even S.card)
  set O := (Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun S => ¬ Even S.card)
  have heq : E.card = O.card := by
    refine Finset.card_bij (fun S _ => toggle S) ?_ ?_ ?_
    · intro S hS
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact (hpar S).not.mpr (not_not.mpr hS)
    · intro S1 _ S2 _ h; rw [← hinv S1, ← hinv S2, h]
    · intro T hT
      refine ⟨toggle T, ?_, hinv T⟩
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact (hpar T).mpr hT
  have htot : E.card + O.card = 2 ^ (d + 1) := by
    have hdisj : Disjoint E O := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hu : E ∪ O = Finset.univ := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, E, O]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
  omega

/-- **HEADLINE EXACT 1-BIT GOWERS `U^{d+1}` IDENTITY (`mod3_one_bit_gowers_identity`):**
For EVERY `d : ℕ`,
  `‖fun x : F2 => ω^{x.val}‖_{U^{d+1}}^{2^{d+1}} = 1 - 3 / 2^{d + 2}`
(exact in `ℂ` and exact real-valued part `1 - 3 / (2 : ℝ) ^ (d + 2)`!). -/
theorem mod3_one_bit_gowers_identity (d : ℕ) :
    gowersNormPow (d + 1) mod3Char1 = 1 - 3 / (2 : ℂ) ^ (d + 2) ∧
    (gowersNormPow (d + 1) mod3Char1).re = 1 - 3 / (2 : ℝ) ^ (d + 2) := by
  -- Step 1: If `h ≠ fun _ => 1`, some coordinate `h j = 0`, pairing `S ↔ insert j S` yields `gowersCubeProd = 1`!
  have hdeg_one : ∀ (x : F2) (h : Fin (d + 1) → F2), h ≠ (fun _ => 1) →
      gowersCubeProd (d + 1) mod3Char1 x h = 1 := by
    intro x h hne
    have hex0 : ∃ j : Fin (d + 1), h j = 0 := by
      by_contra hall; push Not at hall
      apply hne; funext j; exact (f2_eq_zero_or_one (h j)).resolve_left (hall j)
    rcases hex0 with ⟨j, hj0⟩
    unfold gowersCubeProd
    set A := (Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun S => j ∉ S)
    set B := (Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun S => j ∈ S)
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hu : A ∪ B = Finset.univ := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      exact (em (j ∈ S)).symm
    rw [← hu, Finset.prod_union hdisj]
    have hB : (∏ S ∈ B, if Even S.card then mod3Char1 (x + ∑ i ∈ S, h i) else star (mod3Char1 (x + ∑ i ∈ S, h i))) =
        ∏ S ∈ A, if Even S.card then star (mod3Char1 (x + ∑ i ∈ S, h i)) else mod3Char1 (x + ∑ i ∈ S, h i) := by
      symm
      refine Finset.prod_bij (fun S _ => insert j S) ?_ ?_ ?_ ?_
      · intro S hS; simp [B]
      · intro S1 hS1 S2 hS2 hEq
        have h1 : j ∉ S1 := (Finset.mem_filter.mp hS1).2
        have h2 : j ∉ S2 := (Finset.mem_filter.mp hS2).2
        rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, hEq]
      · intro T hT
        have hjT : j ∈ T := (Finset.mem_filter.mp hT).2
        exact ⟨T.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j T⟩, Finset.insert_erase hjT⟩
      · intro S hS
        have hjS : j ∉ S := (Finset.mem_filter.mp hS).2
        rw [Finset.card_insert_of_notMem hjS, Finset.sum_insert hjS, hj0, zero_add]
        by_cases hev : Even S.card
        · have hev' : ¬ Even (S.card + 1) := by rwa [Nat.even_add_one, not_not]
          simp [hev, hev']
        · have hev' : Even (S.card + 1) := by rwa [Nat.even_add_one]
          simp [hev, hev']
    rw [hB, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun S _ => ?_
    by_cases hev : Even S.card
    · simp only [hev, ↓reduceIte]; exact mod3Char1_mul_star _
    · simp only [hev, ↓reduceIte]; rw [mul_comm]; exact mod3Char1_mul_star _
  -- Step 2: For `h = fun _ => 1`, compute `x = 0` (`ω^{2^{d+1}}`) and `x = 1` (`ω^{2^d}`)!
  have hall1_sum : (∑ x : F2, gowersCubeProd (d + 1) mod3Char1 x (fun _ => 1)) = -1 := by
    have hsum_ones : ∀ S : Finset (Fin (d + 1)), (∑ _i ∈ S, (1 : F2)) = if Even S.card then 0 else 1 := by
      intro S
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hmod2 : ∀ m : ℕ, ((m : ℕ) : F2) = if Even m then 0 else 1 := fun m => by
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · simp [show (2 : F2) = 0 from rfl]
        · simp [show (2 : F2) = 0 from rfl]
      exact hmod2 S.card
    have hcards := card_even_odd_subsets d
    have hx0 : gowersCubeProd (d + 1) mod3Char1 0 (fun _ => 1) = (omega3 ^ 2) ^ (2 ^ d) := by
      unfold gowersCubeProd
      have hterm : ∀ S : Finset (Fin (d + 1)),
          (if Even S.card then mod3Char1 (0 + ∑ _i ∈ S, (1 : F2)) else star (mod3Char1 (0 + ∑ _i ∈ S, (1 : F2)))) =
          if ¬ Even S.card then omega3 ^ 2 else 1 := by
        intro S; rw [zero_add, hsum_ones S]
        by_cases hev : Even S.card
        · simp [hev, mod3Char1]
        · simp [hev, mod3Char1, star_omega3]
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcards.2]
    have hx1 : gowersCubeProd (d + 1) mod3Char1 1 (fun _ => 1) = omega3 ^ (2 ^ d) := by
      unfold gowersCubeProd
      have hterm : ∀ S : Finset (Fin (d + 1)),
          (if Even S.card then mod3Char1 (1 + ∑ _i ∈ S, (1 : F2)) else star (mod3Char1 (1 + ∑ _i ∈ S, (1 : F2)))) =
          if Even S.card then omega3 else 1 := by
        intro S; rw [hsum_ones S]
        by_cases hev : Even S.card
        · simp [hev, mod3Char1]
        · simp [hev, mod3Char1, f2_add_self]
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcards.1]
    have huniv_f2 : (Finset.univ : Finset F2) = {0, 1} := by
      ext x; rcases f2_eq_zero_or_one x with rfl | rfl <;> simp
    rw [huniv_f2, Finset.sum_pair zero_ne_one, hx0, hx1]
    have hpow2 : (omega3 ^ 2) ^ (2 ^ d) = omega3 ^ (2 * 2 ^ d) := by rw [← pow_mul]
    rw [hpow2, omega3_pow_mod3 (2 * 2 ^ d), omega3_pow_mod3 (2 ^ d)]
    have hmod_2pow : ∀ m : ℕ, 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by
      intro m
      induction m with
      | zero => left; norm_num
      | succ k ih =>
        rw [pow_succ]
        rcases ih with h1 | h2
        · right; omega
        · left; omega
    have hsum0 := one_add_omega3_add_sq
    rcases hmod_2pow d with h1 | h2
    · have h2' : (2 * 2 ^ d) % 3 = 2 := by omega
      rw [h2', h1, pow_one]
      linear_combination hsum0
    · have h1' : (2 * 2 ^ d) % 3 = 1 := by omega
      rw [h1', h2, pow_one]
      linear_combination hsum0
  -- Step 3: Combine `h ≠ 1` and `h = 1`!
  have hcomplex : gowersNormPow (d + 1) mod3Char1 = 1 - 3 / (2 : ℂ) ^ (d + 2) := by
    unfold gowersNormPow
    rw [Finset.sum_comm]
    let oneVec : Fin (d + 1) → F2 := fun _ => 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ oneVec), hall1_sum]
    have hrest : (∑ h ∈ Finset.univ.erase oneVec, ∑ x : F2, gowersCubeProd (d + 1) mod3Char1 x h) =
        ((2 ^ (d + 1) - 1 : ℕ) : ℂ) * 2 := by
      have hterm : ∀ h ∈ Finset.univ.erase oneVec,
          (∑ x : F2, gowersCubeProd (d + 1) mod3Char1 x h) = (2 : ℂ) := by
        intro h hh
        have hne : h ≠ oneVec := (Finset.mem_erase.mp hh).1
        rw [Finset.sum_congr rfl fun x _ => hdeg_one x h hne, Finset.sum_const, Finset.card_univ, ZMod.card 2]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card 2, nsmul_eq_mul]
    rw [hrest, ZMod.card 2]
    have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hpow_ne : ((2 : ℂ) ^ (d + 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hpow_ne]
    ring
  refine ⟨hcomplex, ?_⟩
  rw [hcomplex]
  have hcast : (1 - 3 / (2 : ℂ) ^ (d + 2)) = (((1 - 3 / (2 : ℝ) ^ (d + 2)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Tensor multiplicativity of `gowersNormPow` for product functions `f x = ∏ i, f₁ (x i)`. -/
private lemma gowersNormPow_prod_f2 (n k : ℕ) (f₁ : F2 → ℂ) :
    gowersNormPow k (fun x : Fin n → F2 => ∏ i : Fin n, f₁ (x i)) =
      (gowersNormPow k f₁) ^ n := by
  unfold gowersNormPow
  have hcube : ∀ (x : Fin n → F2) (h : Fin k → Fin n → F2),
      gowersCubeProd k (fun y => ∏ i : Fin n, f₁ (y i)) x h =
      ∏ i : Fin n, gowersCubeProd k f₁ (x i) (fun r => h r i) := by
    intro x h
    unfold gowersCubeProd
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun S _ => ?_
    by_cases hev : Even S.card
    · simp only [hev, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Pi.add_apply, Finset.sum_apply]
    · simp only [hev, ↓reduceIte, star_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Pi.add_apply, Finset.sum_apply]
  simp_rw [hcube]
  -- Combine `(x, h) : (Fin n → F2) × (Fin k → Fin n → F2) ≃ (Fin n → F2 × (Fin k → F2))`.
  let e : (Fin n → F2 × (Fin k → F2)) ≃ (Fin n → F2) × (Fin k → Fin n → F2) :=
    { toFun := fun p => (fun i => (p i).1, fun r i => (p i).2 r)
      invFun := fun q i => (q.1 i, fun r => q.2 r i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum_eq : (∑ x : Fin n → F2, ∑ h : Fin k → Fin n → F2,
      ∏ i : Fin n, gowersCubeProd k f₁ (x i) (fun r => h r i)) =
      (∑ x : F2, ∑ h : Fin k → F2, gowersCubeProd k f₁ x h) ^ n := by
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (p : F2 × (Fin k → F2)) => gowersCubeProd k f₁ p.1 p.2)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Fintype.sum_prod_type _
  rw [hsum_eq, mul_pow, Fintype.card_fun, Fintype.card_fin, ZMod.card 2]
  congr 1
  rw [one_div, one_div, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← inv_pow, ← inv_pow, ← pow_mul, mul_comm]

/-- Phase invariance of `gowersNormPow (d + 1)` under any degree-`≤ d` polynomial `q`. -/
private lemma gowersNormPow_mul_phase_deg_le {n d : ℕ}
    (q : (Fin n → F2) → F2) (hq : IsSumOfAffineProducts d q) (f : (Fin n → F2) → ℂ) :
    gowersNormPow (d + 1) (fun x => (-1 : ℂ) ^ (if q x = 1 then 1 else 0) * f x) =
      gowersNormPow (d + 1) f := by
  unfold gowersNormPow
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
  unfold gowersCubeProd
  have hsplit : ∀ S : Finset (Fin (d + 1)),
      (if Even S.card then
          (-1 : ℂ) ^ (if q (x + ∑ i ∈ S, h i) = 1 then 1 else 0) * f (x + ∑ i ∈ S, h i)
        else
          star ((-1 : ℂ) ^ (if q (x + ∑ i ∈ S, h i) = 1 then 1 else 0) * f (x + ∑ i ∈ S, h i))) =
      (-1 : ℂ) ^ (if q (x + ∑ i ∈ S, h i) = 1 then 1 else 0) *
      (if Even S.card then f (x + ∑ i ∈ S, h i) else star (f (x + ∑ i ∈ S, h i))) := by
    intro S
    by_cases hev : Even S.card
    · simp [hev]
    · simp only [hev, ↓reduceIte, star_mul']
      have hst : star ((-1 : ℂ) ^ (if q (x + ∑ i ∈ S, h i) = 1 then 1 else 0)) =
          (-1 : ℂ) ^ (if q (x + ∑ i ∈ S, h i) = 1 then 1 else 0) := by
        split_ifs <;> simp
      rw [hst, mul_comm]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hphase_one : (∏ S : Finset (Fin (d + 1)),
      (-1 : ℂ) ^ (if q (x + ∑ i ∈ S, h i) = 1 then 1 else 0)) = 1 := by
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum0 : (∑ S : Finset (Fin (d + 1)), q (x + ∑ i ∈ S, h i)) = 0 := by
      rw [← iterDirDeriv_ofFn_eq_sum_subsets]
      exact iterDirDeriv_isSumOfAffineProducts_eq_zero hq (List.ofFn h) (by simp) x
    have heven : Even (∑ S : Finset (Fin (d + 1)), if q (x + ∑ i ∈ S, h i) = 1 then 1 else 0) := by
      have hcast : ((∑ S : Finset (Fin (d + 1)), if q (x + ∑ i ∈ S, h i) = 1 then 1 else 0 : ℕ) : F2) = 0 := by
        rw [Nat.cast_sum, ← hsum0]
        refine Finset.sum_congr rfl fun S _ => ?_
        rcases f2_eq_zero_or_one (q (x + ∑ i ∈ S, h i)) with hq0 | hq1
        · simp [hq0]
        · simp [hq1]
      set M := ∑ S : Finset (Fin (d + 1)), if q (x + ∑ i ∈ S, h i) = 1 then 1 else 0
      rcases Nat.even_or_odd' M with ⟨t, ht | ht⟩
      · exact ⟨t, by omega⟩
      · exfalso
        rw [ht] at hcast
        simp [show (2 : F2) = 0 from rfl] at hcast
    rcases heven with ⟨t, ht⟩
    rw [ht, ← two_mul, pow_mul]; norm_num
  rw [hphase_one, one_mul]

/-- Multiplicative discrete derivative `Δ_v g(x) = g(x) * conj(g(x + v))`. -/
def mulDiff {V : Type*} [AddCommGroup V] (v : V) (g : V → ℂ) (x : V) : ℂ :=
  g x * star (g (x + v))

/-- Iterated multiplicative discrete derivative along a tuple `h : Fin m → V`. -/
def iterMulDiff {V : Type*} [AddCommGroup V] : ∀ {m : ℕ}, (Fin m → V) → (V → ℂ) → (V → ℂ)
  | 0, _, g => g
  | _ + 1, h, g => iterMulDiff (fun i => h i.succ) (mulDiff (h 0) g)

/-- Base `k = 1` Gowers identity: `gowersNormPow 1 g = ‖𝔼_x[g x]‖^2` (real & nonnegative). -/
private lemma gowersNormPow_one_eq_norm_sq {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    (g : V → ℂ) :
    gowersNormPow 1 g = (((‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, g x‖ ^ 2 : ℝ)) : ℂ) := by
  have hadd_self : ∀ v : V, v + v = 0 := fun v => by
    have : (1 + 1 : F2) • v = 0 := by rw [f2_add_self, zero_smul]
    rwa [add_smul, one_smul] at this
  have hcube : ∀ (x : V) (h : Fin 1 → V), gowersCubeProd 1 g x h = g x * star (g (x + h 0)) := by
    intro x h
    unfold gowersCubeProd
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ S
      · right; ext i; fin_cases i; simp [h0]
      · left; ext i; fin_cases i; simp [h0]
    rw [huniv, Finset.prod_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
    simp
  unfold gowersNormPow
  simp_rw [hcube]
  have hsum_h : ∀ x : V, (∑ h : Fin 1 → V, g x * star (g (x + h 0))) =
      g x * star (∑ y : V, g y) := by
    intro x
    rw [← Finset.mul_sum, star_sum]
    congr 1
    let e : V ≃ (Fin 1 → V) :=
      { toFun := fun y _ => x + y
        invFun := fun h => x + h 0
        left_inv := fun y => by dsimp only; rw [← add_assoc, hadd_self, zero_add]
        right_inv := fun h => by funext i; fin_cases i; dsimp only; rw [← add_assoc, hadd_self, zero_add]; rfl }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [e, ← add_assoc, hadd_self]
  simp_rw [hsum_h, ← Finset.sum_mul]
  have hnorm : ((‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, g x‖ ^ 2 : ℝ) : ℂ) =
      ((1 / (Fintype.card V : ℂ)) * ∑ x : V, g x) * star ((1 / (Fintype.card V : ℂ)) * ∑ x : V, g x) := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), ← Complex.mul_conj]
    rfl
  rw [hnorm, star_mul', star_div₀, star_one, Complex.star_def, Complex.conj_natCast]
  ring

/-- Step `k + 1` Gowers recurrence: `gowersNormPow (k + 1) g = 𝔼_v[gowersNormPow k (mulDiff v g)]`. -/
private lemma gowersNormPow_succ_eq_avg {V : Type*} [AddCommGroup V] [Fintype V]
    (k : ℕ) (g : V → ℂ) :
    gowersNormPow (k + 1) g =
      (1 / (Fintype.card V : ℂ)) * ∑ v : V, gowersNormPow k (mulDiff v g) := by
  have hcube : ∀ (x : V) (h : Fin (k + 1) → V),
      gowersCubeProd (k + 1) g x h = gowersCubeProd k (mulDiff (h 0) g) x (fun i => h i.succ) := by
    intro x h
    unfold gowersCubeProd
    let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.succ, Fin.succ_injective k⟩
    set A := (Finset.univ : Finset (Finset (Fin k))).image (fun S => S.map emb)
    set B := (Finset.univ : Finset (Finset (Fin k))).image (fun S => insert 0 (S.map emb))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      rcases Finset.mem_image.mp h1 with ⟨S1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨S2, _, hEq⟩
      have h0 : (0 : Fin (k + 1)) ∈ S1.map emb := by rw [← hEq]; exact Finset.mem_insert_self _ _
      simp [emb] at h0
    have hu : A ∪ B = Finset.univ := by
      ext T; simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_image, true_and]
      by_cases h0 : (0 : Fin (k + 1)) ∈ T
      · right
        refine ⟨(T.erase 0).preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective k h), ?_⟩
        ext i; cases i using Fin.cases with
        | zero => simp [h0]
        | succ j =>
          simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map, emb,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨a, ha, hEq⟩ => by rw [← Fin.succ_injective k hEq]; exact (Finset.mem_erase.mp (Finset.mem_preimage.mp ha)).2,
                 fun hj => ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩), rfl⟩⟩
      · left
        refine ⟨T.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective k h), ?_⟩
        ext i; cases i using Fin.cases with
        | zero => simp [emb, h0]
        | succ j =>
          simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨a, ha, hEq⟩ => by rw [← Fin.succ_injective k hEq]; exact Finset.mem_preimage.mp ha,
                 fun hj => ⟨j, Finset.mem_preimage.mpr hj, rfl⟩⟩
    have hinjA : Function.Injective (fun S : Finset (Fin k) => S.map emb) := by
      intro S1 S2 hEq; ext j; have := Finset.ext_iff.mp hEq j.succ; simpa [emb] using this
    have hinjB : Function.Injective (fun S : Finset (Fin k) => insert (0 : Fin (k + 1)) (S.map emb)) := by
      intro S1 S2 hEq; ext j; have := Finset.ext_iff.mp hEq j.succ; simpa [emb, Fin.succ_ne_zero] using this
    rw [← hu, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => hinjA h),
      Finset.prod_image (fun _ _ _ _ h => hinjB h), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun S _ => ?_
    have h0not : (0 : Fin (k + 1)) ∉ S.map emb := by simp [emb]
    rw [Finset.card_map, Finset.card_insert_of_notMem h0not, Finset.card_map,
      Finset.sum_insert h0not, Finset.sum_map]
    have hsum_eq : x + (h 0 + ∑ i ∈ S, h i.succ) = (x + ∑ i ∈ S, h i.succ) + h 0 := by abel
    simp only [emb, Function.Embedding.coeFn_mk]
    rw [hsum_eq]
    by_cases hev : Even S.card
    · have hev' : ¬ Even (S.card + 1) := by rwa [Nat.even_add_one, not_not]
      simp [hev, hev', mulDiff]
    · have hev' : Even (S.card + 1) := by rwa [Nat.even_add_one]
      simp only [hev, hev', ↓reduceIte, mulDiff, star_mul', star_star]
  unfold gowersNormPow
  simp_rw [hcube]
  let e : V × (Fin k → V) ≃ (Fin (k + 1) → V) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun h => (h 0, fun i => h i.succ)
      left_inv := fun p => by ext <;> simp
      right_inv := fun h => by funext i; cases i using Fin.cases <;> simp }
  have hsum_split : (∑ x : V, ∑ h : Fin (k + 1) → V, gowersCubeProd k (mulDiff (h 0) g) x (fun i => h i.succ)) =
      ∑ v : V, ∑ x : V, ∑ h' : Fin k → V, gowersCubeProd k (mulDiff v g) x h' := by
    have hinner : ∀ x : V,
        (∑ h : Fin (k + 1) → V, gowersCubeProd k (mulDiff (h 0) g) x (fun i => h i.succ)) =
        ∑ v : V, ∑ h' : Fin k → V, gowersCubeProd k (mulDiff v g) x h' := by
      intro x
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun h' _ => ?_
      simp [e]
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hsum_split, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [pow_succ]; ring

/-- Dual representations of `gowersNormPow` via `iterMulDiff`:
1. `gowersNormPow m g = 𝔼_{h : Fin m → V} [𝔼_x [iterMulDiff h g x]]` (`m ≥ 1`),
2. `gowersNormPow (m + 1) g = 𝔼_{h : Fin m → V} [‖𝔼_x [iterMulDiff h g x]‖^2]` (`m ≥ 0`). -/
private lemma gowersNormPow_iterMulDiff_representations {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V] :
    (∀ (m : ℕ) (g : V → ℂ),
      gowersNormPow (m + 1) g =
        (1 / (Fintype.card V : ℂ) ^ m) * ∑ h : Fin m → V,
          (((‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x‖ ^ 2 : ℝ)) : ℂ)) ∧
    (∀ (m : ℕ) (g : V → ℂ), 1 ≤ m →
      gowersNormPow m g =
        (1 / (Fintype.card V : ℂ) ^ m) * ∑ h : Fin m → V,
          ((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x)) := by
  constructor
  · intro m
    induction m with
    | zero =>
      intro g
      rw [gowersNormPow_one_eq_norm_sq]
      have huniv : (Finset.univ : Finset (Fin 0 → V)) = {Fin.elim0} := by
        ext h; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim h Fin.elim0
      rw [huniv]; simp [iterMulDiff]
    | succ m ih =>
      intro g
      rw [gowersNormPow_succ_eq_avg]
      simp_rw [ih]
      rw [← Finset.mul_sum, ← mul_assoc]
      let e : V × (Fin m → V) ≃ (Fin (m + 1) → V) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun h => (h 0, fun i => h i.succ)
          left_inv := fun p => by ext <;> simp
          right_inv := fun h => by funext i; cases i using Fin.cases <;> simp }
      have hpair : (∑ i : V, ∑ h : Fin m → V,
          (((‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h (mulDiff i g) x‖ ^ 2 : ℝ)) : ℂ)) =
          ∑ p : V × (Fin m → V),
          (((‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff p.2 (mulDiff p.1 g) x‖ ^ 2 : ℝ)) : ℂ) :=
        (Fintype.sum_prod_type (fun p : V × (Fin m → V) =>
          (((‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff p.2 (mulDiff p.1 g) x‖ ^ 2 : ℝ)) : ℂ))).symm
      rw [hpair]
      have hcomp := Equiv.sum_comp e (fun h : Fin (m + 1) → V =>
        (((‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x‖ ^ 2 : ℝ)) : ℂ))
      rw [← hcomp]
      congr 1
      rw [pow_succ]; ring
  · intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro g _
      cases m with
      | zero =>
        unfold gowersNormPow
        have hcube : ∀ (x : V) (h : Fin 1 → V), gowersCubeProd 1 g x h = iterMulDiff h g x := by
          intro x h
          unfold gowersCubeProd iterMulDiff mulDiff
          have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
            ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            by_cases h0 : (0 : Fin 1) ∈ S
            · right; ext i; fin_cases i; simp [h0]
            · left; ext i; fin_cases i; simp [h0]
          rw [huniv, Finset.prod_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
          simp [iterMulDiff]
        simp_rw [hcube]
        rw [Finset.sum_comm, ← Finset.mul_sum, ← mul_assoc]
        congr 1; ring
      | succ m' =>
        rw [gowersNormPow_succ_eq_avg]
        simp_rw [ih _ (by omega)]
        rw [← Finset.mul_sum, ← mul_assoc]
        let e : V × (Fin (m' + 1) → V) ≃ (Fin (m' + 2) → V) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun h => (h 0, fun i => h i.succ)
            left_inv := fun p => by ext <;> simp
            right_inv := fun h => by funext i; cases i using Fin.cases <;> simp }
        have hpair : (∑ i : V, ∑ h : Fin (m' + 1) → V,
            ((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h (mulDiff i g) x)) =
            ∑ p : V × (Fin (m' + 1) → V),
            ((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff p.2 (mulDiff p.1 g) x) :=
          (Fintype.sum_prod_type (fun p : V × (Fin (m' + 1) → V) =>
            ((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff p.2 (mulDiff p.1 g) x))).symm
        rw [hpair]
        have hcomp := Equiv.sum_comp e (fun h : Fin (m' + 2) → V =>
          ((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x))
        rw [← hcomp]
        congr 1
        rw [pow_succ]; ring

/-- **25-Line Elementary Gowers Monotonicity (`norm_avg_pow_le_gowersNormPow`):**
For EVERY finite `F2`-vector space `V`, EVERY `k ≥ 1`, and EVERY `g : V → ℂ`:
  `‖𝔼_x[g x]‖ ^ (2 ^ k) ≤ (gowersNormPow k g).re`! -/
private lemma norm_avg_pow_le_gowersNormPow {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    [Nonempty V] (g : V → ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      ‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, g x‖ ^ (2 ^ k) ≤ (gowersNormPow k g).re := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((gowersNormPow m g).re) ^ 2 ≤ (gowersNormPow (m + 1) g).re := by
    intro m hm
    have hre_div : ∀ (N : ℕ) (z : ℂ), ((1 / (N : ℂ) ^ m) * z).re = (1 / (N : ℝ) ^ m) * z.re := by
      intro N z
      have hcast : (1 / (N : ℂ) ^ m) = (((1 / (N : ℝ) ^ m) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    have h1 := (gowersNormPow_iterMulDiff_representations (V := V)).2 m g hm
    have h2 := (gowersNormPow_iterMulDiff_representations (V := V)).1 m g
    rw [h1, h2, hre_div, hre_div, Complex.re_sum, Complex.re_sum]
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ m := by positivity
    have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin m → V))
      (fun h => ((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x).re)
    have hcard_eq : ((Finset.univ : Finset (Fin m → V)).card : ℝ) = (Fintype.card V : ℝ) ^ m := by
      simp [Fintype.card_fin]
    rw [hcard_eq] at hcs
    have hre_le_norm : ∀ h : Fin m → V,
        (((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x).re) ^ 2 ≤
        ((((‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x‖ ^ 2 : ℝ)) : ℂ)).re := by
      intro h
      rw [Complex.ofReal_re]
      have hle : |((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x).re| ≤
          ‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x‖ := Complex.abs_re_le_norm _
      have hsq : |((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x).re| ^ 2 ≤
          ‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
      rwa [sq_abs] at hsq
    have hsum_le := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => hre_le_norm h
    rw [mul_pow]
    have hinv_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) ^ m := by positivity
    calc (1 / (Fintype.card V : ℝ) ^ m) ^ 2 *
            (∑ h : Fin m → V, ((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x).re) ^ 2
        ≤ (1 / (Fintype.card V : ℝ) ^ m) ^ 2 * ((Fintype.card V : ℝ) ^ m *
            ∑ h : Fin m → V, (((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x).re) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (1 / (Fintype.card V : ℝ) ^ m) *
            ∑ h : Fin m → V, (((1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x).re) ^ 2 := by
          field_simp [ne_of_gt hcard_pos]
      _ ≤ (1 / (Fintype.card V : ℝ) ^ m) *
            ∑ h : Fin m → V, ((((‖(1 / (Fintype.card V : ℂ)) * ∑ x : V, iterMulDiff h g x‖ ^ 2 : ℝ)) : ℂ)).re :=
          mul_le_mul_of_nonneg_left hsum_le hinv_nonneg
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      rw [gowersNormPow_one_eq_norm_sq, Complex.ofReal_re]
      simp
    | succ k' =>
      have h1 := ih (by omega)
      have h2 := hstep (k' + 1) (by omega)
      have hpow : 2 ^ (k' + 2) = 2 ^ (k' + 1) * 2 := by rw [pow_succ]
      rw [hpow, pow_mul]
      exact le_trans (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) h1 2) h2

/-- Dot-orthogonal complement `W^⊥ = {ξ | ∀ w ∈ W, f2Dot ξ w = 0}` in `Fin n → F2`. -/
private def dotPerpN {n : ℕ} (W : Submodule F2 (Fin n → F2)) : Submodule F2 (Fin n → F2) where
  carrier := {ξ | ∀ w ∈ W, f2Dot ξ w = 0}
  add_mem' := fun {a b} ha hb w hw => by
    unfold f2Dot at ha hb ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ha w hw, hb w hw, add_zero]
  zero_mem' := fun w _ => by simp [f2Dot]
  smul_mem' := fun c {a} ha w hw => by
    unfold f2Dot at ha ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [ha w hw, mul_zero]

private lemma finrank_dotPerpN_add_eq {n : ℕ} (W : Submodule F2 (Fin n → F2)) :
    Module.finrank F2 (dotPerpN W) + Module.finrank F2 W = n := by
  let Φ : (Fin n → F2) →ₗ[F2] (W →ₗ[F2] F2) :=
    { toFun := fun ξ =>
        { toFun := fun w => f2Dot ξ w.1
          map_add' := fun a b => by
            unfold f2Dot; simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c a => by
            unfold f2Dot; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
      map_add' := fun ξ₁ ξ₂ => LinearMap.ext fun w => by
        unfold f2Dot; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun c ξ => LinearMap.ext fun w => by
        unfold f2Dot; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker Φ = dotPerpN W := by
    ext ξ
    simp only [LinearMap.mem_ker, dotPerpN, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply]
    exact ⟨fun h w hw => h ⟨w, hw⟩, fun h w => h w.1 w.2⟩
  have hsurj : Function.Surjective Φ := by
    intro ψ
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    let e := Submodule.prodEquivOfIsCompl W U hU
    let ψext : (Fin n → F2) →ₗ[F2] F2 := ψ.comp ((LinearMap.fst F2 W U).comp e.symm.toLinearMap)
    refine ⟨fun i => ψext (Pi.single i 1), LinearMap.ext fun w => ?_⟩
    change f2Dot (fun i => ψext (Pi.single i 1)) w.1 = ψ w
    have hdecomp : w.1 = ∑ i : Fin n, w.1 i • Pi.single i (1 : F2) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hmap : ψext w.1 = f2Dot (fun i => ψext (Pi.single i 1)) w.1 := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]; simp only [map_smul, smul_eq_mul, f2Dot]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← hmap]
    have hw_eq : e.symm w.1 = (w, 0) := by apply e.injective; rw [e.apply_symm_apply]; simp [e]
    simp only [ψext, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hw_eq, LinearMap.fst_apply]
  have hr := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
    Module.finrank_fin_fun] at hr
  omega

open Classical in
/-- Fourier subspace average identity:
`𝔼_{w ∈ W}[F (a + w)] = ∑_{ξ ∈ W^⊥} (-1)^{⟨ξ, a⟩} * 𝔼_x[(-1)^{⟨ξ, x⟩} * F x]`. -/
private lemma avg_subspace_eq_sum_dotPerpN {n : ℕ} (a : Fin n → F2)
    (W : Submodule F2 (Fin n → F2)) (F : (Fin n → F2) → ℂ) :
    (1 / (Fintype.card W : ℂ)) * ∑ w : W, F (a + w.1) =
      ∑ ξ : dotPerpN W,
        (-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) *
        ((1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2, (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) * F x) := by
  have hind : ∀ x : Fin n → F2,
      (∑ ξ : dotPerpN W, (-1 : ℂ) ^ (if f2Dot ξ.1 (x + a) = 1 then 1 else 0)) =
      if x + a ∈ W then (Fintype.card (dotPerpN W) : ℂ) else 0 := by
    intro x
    by_cases hmem : x + a ∈ W
    · rw [if_pos hmem]
      have h1 : ∀ ξ : dotPerpN W, (-1 : ℂ) ^ (if f2Dot ξ.1 (x + a) = 1 then 1 else 0) = 1 := by
        intro ξ; rw [ξ.2 (x + a) hmem]; simp
      simp [h1]
    · rw [if_neg hmem]
      -- Construct `ξ₀ ∈ dotPerpN W` with `f2Dot ξ₀ (x + a) = 1`!
      obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
      let e := Submodule.prodEquivOfIsCompl W U hU
      let pU : (Fin n → F2) →ₗ[F2] U := (LinearMap.snd F2 W U).comp e.symm.toLinearMap
      have hu_nz : pU (x + a) ≠ 0 := by
        intro h0
        apply hmem
        have hdecomp : x + a = ((e.symm (x + a)).1 : Fin n → F2) + ((e.symm (x + a)).2 : Fin n → F2) := by
          have h1 := e.apply_symm_apply (x + a)
          exact h1.symm
        have h2 : ((e.symm (x + a)).2 : Fin n → F2) = 0 := congrArg Subtype.val h0
        rw [hdecomp, h2, add_zero]
        exact (e.symm (x + a)).1.2
      -- Find a coordinate `i₀` where `(pU (x + a)).1 i₀ = 1`.
      have hex_i : ∃ i₀ : Fin n, (pU (x + a)).1 i₀ = 1 := by
        by_contra hall; push Not at hall
        apply hu_nz; apply Subtype.ext; funext i
        exact (f2_eq_zero_or_one _).resolve_right (hall i)
      rcases hex_i with ⟨i₀, hi₀⟩
      let ψ : (Fin n → F2) →ₗ[F2] F2 := (LinearMap.proj i₀).comp (U.subtype.comp pU)
      let ξ₀ : Fin n → F2 := fun i => ψ (Pi.single i 1)
      have hψ_dot : ∀ v : Fin n → F2, f2Dot ξ₀ v = ψ v := fun v => by
        have hd : v = ∑ i : Fin n, v i • Pi.single i (1 : F2) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hd]
        rw [map_sum]; simp only [map_smul, smul_eq_mul, f2Dot, ξ₀]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hξ₀_mem : ξ₀ ∈ dotPerpN W := fun w hw => by
        rw [hψ_dot]
        have hw_eq : e.symm w = (⟨w, hw⟩, 0) := by apply e.injective; rw [e.apply_symm_apply]; simp [e]
        simp [ψ, pU, hw_eq]
      have hξ₀_one : f2Dot ξ₀ (x + a) = 1 := by rw [hψ_dot]; exact hi₀
      -- Shifting `ξ ↦ ξ + ⟨ξ₀, hξ₀_mem⟩` negates the sum!
      let shift : dotPerpN W ≃ dotPerpN W :=
        { toFun := fun ξ => ξ + ⟨ξ₀, hξ₀_mem⟩
          invFun := fun ξ => ξ + ⟨ξ₀, hξ₀_mem⟩
          left_inv := fun ξ => Subtype.ext (funext fun i => by
            simp only [Submodule.coe_add, Pi.add_apply, add_assoc, f2_add_self, add_zero])
          right_inv := fun ξ => Subtype.ext (funext fun i => by
            simp only [Submodule.coe_add, Pi.add_apply, add_assoc, f2_add_self, add_zero]) }
      have hneg : (∑ ξ : dotPerpN W, (-1 : ℂ) ^ (if f2Dot ξ.1 (x + a) = 1 then 1 else 0)) =
          -(∑ ξ : dotPerpN W, (-1 : ℂ) ^ (if f2Dot ξ.1 (x + a) = 1 then 1 else 0)) := by
        conv_lhs => rw [← Equiv.sum_comp shift]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        have hdot_add : f2Dot (shift ξ).1 (x + a) = f2Dot ξ.1 (x + a) + 1 := by
          change f2Dot (ξ.1 + ξ₀) (x + a) = f2Dot ξ.1 (x + a) + 1
          rw [← hξ₀_one]; unfold f2Dot; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [hdot_add]
        rcases f2_eq_zero_or_one (f2Dot ξ.1 (x + a)) with h0 | h1
        · simp [h0]
        · simp [h1, f2_add_self]
      have h2S : (2 : ℂ) * (∑ ξ : dotPerpN W, (-1 : ℂ) ^ (if f2Dot ξ.1 (x + a) = 1 then 1 else 0)) = 0 := by
        linear_combination hneg
      exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)
  -- Swap sums on RHS!
  have hfactor : ∀ (ξ : dotPerpN W) (x : Fin n → F2),
      (-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) * (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) =
      (-1 : ℂ) ^ (if f2Dot ξ.1 (x + a) = 1 then 1 else 0) := by
    intro ξ x
    have hadd : f2Dot ξ.1 (x + a) = f2Dot ξ.1 x + f2Dot ξ.1 a := by
      unfold f2Dot; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hadd]
    rcases f2_eq_zero_or_one (f2Dot ξ.1 x) with hx | hx <;>
      rcases f2_eq_zero_or_one (f2Dot ξ.1 a) with ha | ha <;>
      simp [hx, ha, f2_add_self]
  have hrhs : (∑ ξ : dotPerpN W, (-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) *
        ((1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2, (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) * F x)) =
      (1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2,
        (∑ ξ : dotPerpN W, (-1 : ℂ) ^ (if f2Dot ξ.1 (x + a) = 1 then 1 else 0)) * F x := by
    have hstep1 : ∀ ξ : dotPerpN W,
        (-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) *
          ((1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2, (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) * F x) =
        (1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2,
          (-1 : ℂ) ^ (if f2Dot ξ.1 (x + a) = 1 then 1 else 0) * F x := by
      intro ξ
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, hfactor]
    simp_rw [hstep1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  rw [hrhs]
  simp_rw [hind]
  have hsum_W : (∑ x : Fin n → F2, (if x + a ∈ W then (Fintype.card (dotPerpN W) : ℂ) else 0) * F x) =
      (Fintype.card (dotPerpN W) : ℂ) * ∑ w : W, F (a + w.1) := by
    have hite : ∀ x : Fin n → F2, (if x + a ∈ W then (Fintype.card (dotPerpN W) : ℂ) else 0) * F x =
        if x + a ∈ W then (Fintype.card (dotPerpN W) : ℂ) * F x else 0 := fun x => by
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter, Finset.mul_sum]
    have haa : a + a = 0 := funext fun i => f2_add_self (a i)
    refine Finset.sum_bij (fun x hx => ⟨x + a, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ hEq => by
        have h1 : x₁ + a = x₂ + a := congrArg Subtype.val hEq
        calc x₁ = (x₁ + a) + a := by rw [add_assoc, haa, add_zero]
          _ = (x₂ + a) + a := by rw [h1]
          _ = x₂ := by rw [add_assoc, haa, add_zero])
      (fun w _ => ⟨a + w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [add_comm a w.1, add_assoc, haa, add_zero]; exact w.2⟩,
        Subtype.ext (by dsimp only; rw [add_comm a w.1, add_assoc, haa, add_zero])⟩)
      (fun x _ => by dsimp only; rw [add_comm a (x + a), add_assoc, haa, add_zero])
  rw [hsum_W, ← mul_assoc]
  congr 1
  have hcard_prod : Fintype.card (dotPerpN W) * Fintype.card W = 2 ^ n := by
    have h1 : Fintype.card (dotPerpN W) = 2 ^ Module.finrank F2 (dotPerpN W) := by
      rw [Module.card_eq_pow_finrank (K := F2), ZMod.card 2]
    have h2 : Fintype.card W = 2 ^ Module.finrank F2 W := by
      rw [Module.card_eq_pow_finrank (K := F2), ZMod.card 2]
    rw [h1, h2, ← pow_add, finrank_dotPerpN_add_eq]
  have hcard_c : (Fintype.card (dotPerpN W) : ℂ) * (Fintype.card W : ℂ) = (2 : ℂ) ^ n := by
    exact_mod_cast hcard_prod
  have hW_ne : (Fintype.card W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2_ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hW_ne, h2_ne]
  rw [mul_comm]
  exact hcard_c.symm

/-- Extend any `IsSumOfAffineProducts d p` on `W` to `p̃ : (Fin n → F2) → F2` agreeing on `a + W`. -/
private lemma extend_isSumOfAffineProducts_from_subspace {n d : ℕ}
    (a : Fin n → F2) (W : Submodule F2 (Fin n → F2))
    (p : W → F2) (hp : IsSumOfAffineProducts d p) :
    ∃ pExt : (Fin n → F2) → F2,
      IsSumOfAffineProducts d pExt ∧ ∀ w : W, pExt (a + w.1) = p w := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  let e := Submodule.prodEquivOfIsCompl W U hU
  let π : (Fin n → F2) →ₗ[F2] W := (LinearMap.fst F2 W U).comp e.symm.toLinearMap
  have hπ_W : ∀ w : W, π w.1 = w := fun w => by
    have hw : e.symm w.1 = (w, 0) := by apply e.injective; rw [e.apply_symm_apply]; simp [e]
    simp [π, hw]
  have haa : a + a = 0 := funext fun i => f2_add_self (a i)
  refine ⟨fun x => p (π (x + a)), ?_, fun w => ?_⟩
  · rcases hp with ⟨N, m, L, c, hm, hrepr⟩
    refine ⟨N, m, fun i j => (L i j).comp π, fun i j => L i j (π a) + c i j, hm, fun x => ?_⟩
    dsimp only
    rw [hrepr (π (x + a))]
    refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [LinearMap.comp_apply, map_add]
    ring
  · dsimp only
    have hxa : (a + w.1) + a = w.1 := by rw [add_comm a w.1, add_assoc, haa, add_zero]
    rw [hxa, hπ_W w]

/-- Core lower bound `1/2 ≤ ‖𝔼_{w ∈ W}[(-1)^{mod3Ind n r (a+w)} * ω^{|a+w|}]‖` on any affine subspace `a + W`. -/
private lemma half_le_norm_avg_mod3_on_subspace {n : ℕ} (r : ℕ) (a : Fin n → F2)
    (W : Submodule F2 (Fin n → F2)) [Fintype W] :
    (1 / 2 : ℝ) ≤ ‖(1 / (Fintype.card W : ℂ)) *
      ∑ w : W, (-1 : ℂ) ^ (if mod3Ind n r (a + w.1) = 1 then 1 else 0) * mod3CharN n (a + w.1)‖ := by
  set z : ℂ := (1 / (Fintype.card W : ℂ)) *
    ∑ w : W, (-1 : ℂ) ^ (if mod3Ind n r (a + w.1) = 1 then 1 else 0) * mod3CharN n (a + w.1)
  have hunit : ‖omega3 ^ (3 - r % 3)‖ = 1 := by rw [norm_pow, norm_omega3, one_pow]
  have hnorm_eq : ‖z‖ = ‖-(omega3 ^ (3 - r % 3) * z)‖ := by
    symm; rw [norm_neg, norm_mul, hunit, one_mul]
  rw [hnorm_eq]
  refine le_trans ?_ (Complex.re_le_norm (-(omega3 ^ (3 - r % 3) * z)))
  rw [Complex.neg_re]
  have hmul_z : omega3 ^ (3 - r % 3) * z =
      (((1 / (Fintype.card W : ℝ)) : ℝ) : ℂ) *
      ∑ w : W, omega3 ^ (3 - r % 3) *
        ((-1 : ℂ) ^ (if mod3Ind n r (a + w.1) = 1 then 1 else 0) * mod3CharN n (a + w.1)) := by
    simp only [z]
    rw [mul_left_comm, Finset.mul_sum]
    push_cast; rfl
  rw [hmul_z, Complex.re_ofReal_mul, Complex.re_sum]
  have hle_sum : (∑ w : W, (omega3 ^ (3 - r % 3) *
        ((-1 : ℂ) ^ (if mod3Ind n r (a + w.1) = 1 then 1 else 0) * mod3CharN n (a + w.1))).re) ≤
      (Fintype.card W : ℝ) * (-(1 / 2 : ℝ)) := by
    calc (∑ w : W, (omega3 ^ (3 - r % 3) *
            ((-1 : ℂ) ^ (if mod3Ind n r (a + w.1) = 1 then 1 else 0) * mod3CharN n (a + w.1))).re)
        ≤ ∑ _w : W, (-(1 / 2 : ℝ)) := Finset.sum_le_sum fun w _ => by
          unfold mod3Ind mod3CharN
          have hcond : (if (if hammingWeight (a + w.1) % 3 = r % 3 then (1 : F2) else 0) = 1 then 1 else 0) =
              if hammingWeight (a + w.1) % 3 = r % 3 then 1 else 0 := by
            by_cases hm : hammingWeight (a + w.1) % 3 = r % 3
            · rw [if_pos hm, if_pos rfl, if_pos hm]
            · rw [if_neg hm, if_neg zero_ne_one, if_neg hm]
          rw [hcond]
          exact re_mod3_phase_le_neg_half (hammingWeight (a + w.1)) r
      _ = (Fintype.card W : ℝ) * (-(1 / 2 : ℝ)) := by simp
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul_le : (1 / (Fintype.card W : ℝ)) *
      (∑ w : W, (omega3 ^ (3 - r % 3) *
        ((-1 : ℂ) ^ (if mod3Ind n r (a + w.1) = 1 then 1 else 0) * mod3CharN n (a + w.1))).re) ≤
      -(1 / 2 : ℝ) := by
    calc (1 / (Fintype.card W : ℝ)) * _
        ≤ (1 / (Fintype.card W : ℝ)) * ((Fintype.card W : ℝ) * (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hle_sum (by positivity)
      _ = -(1 / 2 : ℝ) := by field_simp [ne_of_gt hW_pos]
  linarith

/-- **6-Line Gowers `U^{d+1}` Subspace Lower Bound for `MOD_3` (`mod3_gowers_affDegCodim_lower_bound`):**
For EVERY `n ≥ 1`, EVERY `d ≥ 1`, and EVERY `r : ℕ`:
  `((n : ℝ) / (2 : ℝ) ^ (d + 1)) * Real.logb 2 (1 / (1 - 3 / (2 : ℝ) ^ (d + 2))) - 1 ≤ (affDegCodim (mod3Ind n r) (d + 1) : ℝ)`. -/
theorem mod3_gowers_affDegCodim_lower_bound {n d : ℕ} (_hn : 1 ≤ n) (hd : 1 ≤ d) (r : ℕ) :
    ((n : ℝ) / (2 : ℝ) ^ (d + 1)) * Real.logb 2 (1 / (1 - 3 / (2 : ℝ) ^ (d + 2))) - 1 ≤
      (affDegCodim (mod3Ind n r) (d + 1) : ℝ) := by
  classical
  set c := affDegCodim (mod3Ind n r) (d + 1)
  obtain ⟨a, W, hcodim, hdeg⟩ := affDegCodim_spec (mod3Ind n r) (d + 1)
  rw [Module.finrank_fin_fun] at hcodim
  have hdeg' : IsSumOfAffineProducts d (fun w : W => mod3Ind n r (a + w.1)) := by
    simpa using hdeg
  obtain ⟨pExt, hpExt_deg, hpExt_eq⟩ := extend_isSumOfAffineProducts_from_subspace a W _ hdeg'
  -- Step 1: Lower bound `1/2 ≤ ‖𝔼_{w ∈ W}[(-1)^{pExt(a+w)} ω^{|a+w|}]‖`.
  have hlb := half_le_norm_avg_mod3_on_subspace r a W
  have heq_sub : (1 / (Fintype.card W : ℂ)) *
      ∑ w : W, (-1 : ℂ) ^ (if mod3Ind n r (a + w.1) = 1 then 1 else 0) * mod3CharN n (a + w.1) =
      (1 / (Fintype.card W : ℂ)) *
      ∑ w : W, (-1 : ℂ) ^ (if pExt (a + w.1) = 1 then 1 else 0) * mod3CharN n (a + w.1) := by
    congr 1; refine Finset.sum_congr rfl fun w _ => by rw [hpExt_eq w]
  rw [heq_sub, avg_subspace_eq_sum_dotPerpN a W (fun x => (-1 : ℂ) ^ (if pExt x = 1 then 1 else 0) * mod3CharN n x)] at hlb
  -- Step 2: Triangle inequality over `ξ ∈ W^⊥` + Gowers `U^{d+1}` upper bound on each term!
  set ρ : ℝ := 1 - 3 / (2 : ℝ) ^ (d + 2)
  have hρ_pos : 0 < ρ := by
    have h2 : (8 : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 3 / (2 : ℝ) ^ (d + 2) ≤ 3 / 8 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    linarith
  have hρ_lt_one : ρ < 1 := by
    have : 0 < 3 / (2 : ℝ) ^ (d + 2) := by positivity
    linarith
  have hterm_ub : ∀ ξ : dotPerpN W,
      ‖(-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) *
        ((1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2,
          (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) *
          ((-1 : ℂ) ^ (if pExt x = 1 then 1 else 0) * mod3CharN n x))‖ ^ (2 ^ (d + 1)) ≤ ρ ^ n := by
    intro ξ
    have hsign_norm : ‖(-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0)‖ = 1 := by
      split_ifs <;> simp
    rw [norm_mul, hsign_norm, one_mul]
    let Lξ : (Fin n → F2) →ₗ[F2] F2 :=
      { toFun := fun x => f2Dot ξ.1 x
        map_add' := fun x y => by unfold f2Dot; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun s x => by
          unfold f2Dot; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    let q : (Fin n → F2) → F2 := fun x => Lξ x + pExt x
    have hq_deg : IsSumOfAffineProducts d q :=
      (IsSumOfAffineProducts.of_affine hd Lξ 0).add hpExt_deg |> fun h => by
        convert h using 1; funext x; simp [q]
    have hcomb : ∀ x : Fin n → F2,
        (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) *
        ((-1 : ℂ) ^ (if pExt x = 1 then 1 else 0) * mod3CharN n x) =
        (-1 : ℂ) ^ (if q x = 1 then 1 else 0) * mod3CharN n x := by
      intro x
      rw [← mul_assoc]
      congr 1
      change (-1 : ℂ) ^ (if Lξ x = 1 then 1 else 0) * (-1 : ℂ) ^ (if pExt x = 1 then 1 else 0) =
        (-1 : ℂ) ^ (if Lξ x + pExt x = 1 then 1 else 0)
      rcases f2_eq_zero_or_one (Lξ x) with h1 | h1 <;>
        rcases f2_eq_zero_or_one (pExt x) with h2 | h2 <;>
        simp [h1, h2, f2_add_self]
    simp_rw [hcomb]
    have hcard_eq : (Fintype.card (Fin n → F2) : ℂ) = (2 : ℂ) ^ n := by
      simp [Fintype.card_fin, ZMod.card 2]
    rw [← hcard_eq]
    have hmono := norm_avg_pow_le_gowersNormPow (fun x => (-1 : ℂ) ^ (if q x = 1 then 1 else 0) * mod3CharN n x)
      (d + 1) (by omega)
    rw [gowersNormPow_mul_phase_deg_le q hq_deg (mod3CharN n)] at hmono
    have hgn : gowersNormPow (d + 1) (mod3CharN n) = (1 - 3 / (2 : ℂ) ^ (d + 2)) ^ n := by
      have hchar_eq : mod3CharN n = fun x : Fin n → F2 => ∏ i : Fin n, mod3Char1 (x i) :=
        funext (mod3CharN_eq_prod n)
      rw [hchar_eq, gowersNormPow_prod_f2, (mod3_one_bit_gowers_identity d).1]
    have hre_pow : ((1 - 3 / (2 : ℂ) ^ (d + 2)) ^ n).re = ρ ^ n := by
      have hcast : (1 - 3 / (2 : ℂ) ^ (d + 2)) = (ρ : ℂ) := by simp [ρ]
      rw [hcast, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hgn, hre_pow] at hmono
    exact hmono
  -- Combine via triangle inequality and `|W^⊥| ≤ 2^c`!
  have hcard_perp : Fintype.card (dotPerpN W) ≤ 2 ^ c := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card 2]
    have hrank := finrank_dotPerpN_add_eq W
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have htri : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ c * (ρ ^ n) ^ ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) := by
    have h1 : (1 / 2 : ℝ) ≤ ∑ ξ : dotPerpN W,
        ‖(-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) *
          ((1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2,
            (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) *
            ((-1 : ℂ) ^ (if pExt x = 1 then 1 else 0) * mod3CharN n x))‖ :=
      le_trans hlb (norm_sum_le _ _)
    have h2 : ∀ ξ : dotPerpN W,
        ‖(-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) *
          ((1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2,
            (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) *
            ((-1 : ℂ) ^ (if pExt x = 1 then 1 else 0) * mod3CharN n x))‖ ≤
        (ρ ^ n) ^ ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) := by
      intro ξ
      have hp := hterm_ub ξ
      have hnonneg : 0 ≤ ‖(-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) *
          ((1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2,
            (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) *
            ((-1 : ℂ) ^ (if pExt x = 1 then 1 else 0) * mod3CharN n x))‖ := norm_nonneg _
      have hrp : (‖(-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) *
          ((1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2,
            (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) *
            ((-1 : ℂ) ^ (if pExt x = 1 then 1 else 0) * mod3CharN n x))‖ ^ (2 ^ (d + 1))) ^
          ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) ≤ (ρ ^ n) ^ ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) :=
        Real.rpow_le_rpow (pow_nonneg hnonneg _) hp (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg] at hrp
      have hmul1 : ((2 ^ (d + 1) : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) = 1 := by
        push_cast; field_simp
      rw [hmul1, Real.rpow_one] at hrp
      exact hrp
    calc (1 / 2 : ℝ) ≤ ∑ _ξ : dotPerpN W, (ρ ^ n) ^ ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) :=
          le_trans h1 (Finset.sum_le_sum fun ξ _ => h2 ξ)
      _ = (Fintype.card (dotPerpN W) : ℝ) * (ρ ^ n) ^ ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) := by simp
      _ ≤ (2 : ℝ) ^ c * (ρ ^ n) ^ ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (pow_nonneg (le_of_lt hρ_pos) _) _)
          exact_mod_cast hcard_perp
  -- Step 3: Raise to `2^(d+1)`-th power and take `Real.logb 2`!
  have hpow_ineq : (1 / ρ) ^ n ≤ (2 : ℝ) ^ ((c + 1) * 2 ^ (d + 1)) := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) htri (2 ^ (d + 1))
    rw [mul_pow] at hpow
    have hrpow_cancel : ((ρ ^ n) ^ ((1 : ℝ) / (2 : ℝ) ^ (d + 1))) ^ (2 ^ (d + 1)) = ρ ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (pow_nonneg (le_of_lt hρ_pos) _)]
      have hmul1 : ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) * ((2 ^ (d + 1) : ℕ) : ℝ) = 1 := by
        push_cast; field_simp
      rw [hmul1, Real.rpow_one]
    rw [hrpow_cancel] at hpow
    have hρn_pos : 0 < ρ ^ n := pow_pos hρ_pos n
    have h2_pow : (1 / 2 : ℝ) ^ (2 ^ (d + 1)) = ((2 : ℝ) ^ (2 ^ (d + 1)))⁻¹ := by
      rw [one_div, inv_pow]
    rw [h2_pow, ← pow_mul] at hpow
    have hdiv : (1 / ρ) ^ n = (ρ ^ n)⁻¹ := by rw [one_div, inv_pow]
    rw [hdiv]
    have hstep1 : 1 ≤ (2 : ℝ) ^ (2 ^ (d + 1)) * ((2 : ℝ) ^ (c * 2 ^ (d + 1)) * ρ ^ n) := by
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (d + 1)) := by positivity
      have := mul_le_mul_of_nonneg_left hpow (le_of_lt hpos2)
      rwa [mul_inv_cancel₀ (ne_of_gt hpos2)] at this
    have hstep2 : (ρ ^ n)⁻¹ ≤ (2 : ℝ) ^ (2 ^ (d + 1)) * (2 : ℝ) ^ (c * 2 ^ (d + 1)) := by
      have := mul_le_mul_of_nonneg_right hstep1 (le_of_lt (inv_pos.mpr hρn_pos))
      rw [one_mul, mul_assoc, mul_assoc, mul_inv_cancel₀ (ne_of_gt hρn_pos), mul_one] at this
      exact this
    calc (ρ ^ n)⁻¹ ≤ (2 : ℝ) ^ (2 ^ (d + 1)) * (2 : ℝ) ^ (c * 2 ^ (d + 1)) := hstep2
      _ = (2 : ℝ) ^ (2 ^ (d + 1) + c * 2 ^ (d + 1)) := (pow_add _ _ _).symm
      _ = (2 : ℝ) ^ ((c + 1) * 2 ^ (d + 1)) := by congr 1; ring
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < (1 / ρ) ^ n) hpow_ineq
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  push_cast at hlog
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  have hdiv_le : ((n : ℝ) / (2 : ℝ) ^ (d + 1)) * Real.logb 2 (1 / ρ) ≤ (c : ℝ) + 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2d_pos]
    linarith
  linarith

/-- **Exact `d = 0` Fourier Constant-Restriction Bound for `MOD_3` (`mod3_fourier_const_codim_lower_bound`):**
For EVERY `n ≥ 1`, EVERY `r : ℕ`, and EVERY `b : F2`:
  1. `(1 - Real.logb 2 (Real.sqrt 3)) * (n : ℝ) - 1 ≤ (affDegCodim (mod3Ind n r) 1 : ℝ)`,
  2. `(1 - Real.logb 2 (Real.sqrt 3)) * (n : ℝ) - 1 ≤ (affConstCodim (mod3Ind n r) b : ℝ)`,
  3. `(0.207518 : ℝ) * (n : ℝ) - 1 ≤ (affConstCodim (mod3Ind n r) b : ℝ)`! -/
theorem mod3_fourier_const_codim_lower_bound {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (b : F2) :
    (1 - Real.logb 2 (Real.sqrt 3)) * (n : ℝ) - 1 ≤ (affDegCodim (mod3Ind n r) 1 : ℝ) ∧
    (1 - Real.logb 2 (Real.sqrt 3)) * (n : ℝ) - 1 ≤ (affConstCodim (mod3Ind n r) b : ℝ) ∧
    (0.207518 : ℝ) * (n : ℝ) - 1 ≤ (affConstCodim (mod3Ind n r) b : ℝ) := by
  classical
  -- Core Fourier bound on ANY affine subspace `a + W` of codimension `c` where `mod3Ind n r` is constant!
  have hconst_bound : ∀ (c : ℕ) (a : Fin n → F2) (W : Submodule F2 (Fin n → F2)) (v : F2),
      n ≤ Module.finrank F2 W + c → (∀ w : W, mod3Ind n r (a + w.1) = v) →
      (1 - Real.logb 2 (Real.sqrt 3)) * (n : ℝ) - 1 ≤ (c : ℝ) := by
    intro c a W v hcodim hconst
    have hlb := half_le_norm_avg_mod3_on_subspace r a W
    have heq_c : (1 / (Fintype.card W : ℂ)) *
        ∑ w : W, (-1 : ℂ) ^ (if mod3Ind n r (a + w.1) = 1 then 1 else 0) * mod3CharN n (a + w.1) =
        (-1 : ℂ) ^ (if v = 1 then 1 else 0) *
        ((1 / (Fintype.card W : ℂ)) * ∑ w : W, mod3CharN n (a + w.1)) := by
      simp_rw [hconst, ← Finset.mul_sum]; ring
    rw [heq_c, norm_mul, (show ‖(-1 : ℂ) ^ (if v = 1 then 1 else 0)‖ = 1 by split_ifs <;> simp),
      one_mul, avg_subspace_eq_sum_dotPerpN] at hlb
    -- For EVERY `ξ : Fin n → F2`, `‖𝔼_x[(-1)^{⟨ξ, x⟩} ω^{|x|}]‖ ≤ (√3 / 2)^n`!
    have hfourier_ub : ∀ ξ : dotPerpN W,
        ‖(-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) *
          ((1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2,
            (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) * mod3CharN n x)‖ ≤
        (Real.sqrt 3 / 2) ^ n := by
      intro ξ
      rw [norm_mul, (show ‖(-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0)‖ = 1 by split_ifs <;> simp), one_mul]
      have hterm : ∀ x : Fin n → F2,
          (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) * mod3CharN n x =
          ∏ i : Fin n, (-1 : ℂ) ^ (if ξ.1 i * x i = 1 then 1 else 0) * mod3Char1 (x i) := by
        intro x
        rw [mod3CharN_eq_prod, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_pow_eq_pow_sum]
        have hpar : Even ((if f2Dot ξ.1 x = 1 then 1 else 0) +
            ∑ i : Fin n, if ξ.1 i * x i = 1 then 1 else 0) := by
          have hcast : (((if f2Dot ξ.1 x = 1 then 1 else 0) +
              ∑ i : Fin n, if ξ.1 i * x i = 1 then 1 else 0 : ℕ) : F2) = 0 := by
            rw [Nat.cast_add, Nat.cast_sum]
            have h1 : ((if f2Dot ξ.1 x = 1 then 1 else 0 : ℕ) : F2) = f2Dot ξ.1 x := by
              rcases f2_eq_zero_or_one (f2Dot ξ.1 x) with h | h <;> simp [h]
            have h2 : (∑ i : Fin n, ((if ξ.1 i * x i = 1 then 1 else 0 : ℕ) : F2)) = f2Dot ξ.1 x := by
              unfold f2Dot
              refine Finset.sum_congr rfl fun i _ => ?_
              rcases f2_eq_zero_or_one (ξ.1 i * x i) with h | h <;> simp [h]
            rw [h1, h2, f2_add_self]
          set M := (if f2Dot ξ.1 x = 1 then 1 else 0) + ∑ i : Fin n, if ξ.1 i * x i = 1 then 1 else 0
          rcases Nat.even_or_odd' M with ⟨t, ht | ht⟩
          · exact ⟨t, by omega⟩
          · exfalso; rw [ht] at hcast; simp [show (2 : F2) = 0 from rfl] at hcast
        rcases hpar with ⟨t, ht⟩
        have hmul1 : (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) *
            (-1 : ℂ) ^ (∑ i : Fin n, if ξ.1 i * x i = 1 then 1 else 0) = 1 := by
          rw [← pow_add, ht, ← two_mul, pow_mul]; norm_num
        have hsq : (-1 : ℂ) ^ (∑ i : Fin n, if ξ.1 i * x i = 1 then 1 else 0) *
            (-1 : ℂ) ^ (∑ i : Fin n, if ξ.1 i * x i = 1 then 1 else 0) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0)
            = (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) * 1 := (mul_one _).symm
          _ = ((-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) *
                (-1 : ℂ) ^ (∑ i : Fin n, if ξ.1 i * x i = 1 then 1 else 0)) *
              (-1 : ℂ) ^ (∑ i : Fin n, if ξ.1 i * x i = 1 then 1 else 0) := by rw [mul_assoc, hsq]
          _ = (-1 : ℂ) ^ (∑ i : Fin n, if ξ.1 i * x i = 1 then 1 else 0) := by rw [hmul1, one_mul]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (i : Fin n) (b : F2) => (-1 : ℂ) ^ (if ξ.1 i * b = 1 then 1 else 0) * mod3Char1 b)]
      have h2pow : ((2 : ℂ)⁻¹) ^ n = ∏ _i : Fin n, (2 : ℂ)⁻¹ := by simp
      rw [one_div, ← inv_pow, h2pow, ← Finset.prod_mul_distrib, norm_prod]
      have hfactor_le : ∀ i : Fin n,
          ‖(2 : ℂ)⁻¹ * ∑ b : F2, (-1 : ℂ) ^ (if ξ.1 i * b = 1 then 1 else 0) * mod3Char1 b‖ ≤
          Real.sqrt 3 / 2 := by
        intro i
        have huniv_f2 : (Finset.univ : Finset F2) = {0, 1} := by
          ext b; rcases f2_eq_zero_or_one b with rfl | rfl <;> simp
        rw [huniv_f2, Finset.sum_pair zero_ne_one, norm_mul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
        rcases f2_eq_zero_or_one (ξ.1 i) with h0 | h1
        · simp only [h0, zero_mul, mul_zero, zero_ne_one, ↓reduceIte, pow_zero, one_mul, mod3Char1]
          rw [norm_one_add_omega3, mul_one]
          have h13 : (1 : ℝ) ≤ Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        · simp only [h1, mul_zero, mul_one, zero_ne_one, ↓reduceIte, pow_zero, pow_one, mod3Char1]
          have hsub : (1 : ℂ) + -1 * omega3 = 1 - omega3 := by ring
          rw [hsub, norm_one_sub_omega3]; ring_nf; rfl
      calc (∏ i : Fin n, ‖(2 : ℂ)⁻¹ * ∑ b : F2, (-1 : ℂ) ^ (if ξ.1 i * b = 1 then 1 else 0) * mod3Char1 b‖)
          ≤ ∏ _i : Fin n, (Real.sqrt 3 / 2) :=
            Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hfactor_le i)
        _ = (Real.sqrt 3 / 2) ^ n := by simp [div_pow]
    have hcard_perp : Fintype.card (dotPerpN W) ≤ 2 ^ c := by
      rw [Module.card_eq_pow_finrank (K := F2), ZMod.card 2]
      have hrank := finrank_dotPerpN_add_eq W
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have htri : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ c * (Real.sqrt 3 / 2) ^ n := by
      calc (1 / 2 : ℝ)
          ≤ ∑ ξ : dotPerpN W, ‖(-1 : ℂ) ^ (if f2Dot ξ.1 a = 1 then 1 else 0) *
              ((1 / (2 ^ n : ℂ)) * ∑ x : Fin n → F2,
                (-1 : ℂ) ^ (if f2Dot ξ.1 x = 1 then 1 else 0) * mod3CharN n x)‖ :=
            le_trans hlb (norm_sum_le _ _)
        _ ≤ ∑ _ξ : dotPerpN W, (Real.sqrt 3 / 2) ^ n :=
            Finset.sum_le_sum fun ξ _ => hfourier_ub ξ
        _ = (Fintype.card (dotPerpN W) : ℝ) * (Real.sqrt 3 / 2) ^ n := by simp
        _ ≤ (2 : ℝ) ^ c * (Real.sqrt 3 / 2) ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hcard_perp
    have hpow_ineq : (2 / Real.sqrt 3) ^ n ≤ (2 : ℝ) ^ (c + 1) := by
      have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hdiv_pos : (0 : ℝ) < (Real.sqrt 3 / 2) ^ n := by positivity
      have h1 : 1 ≤ (2 : ℝ) ^ (c + 1) * (Real.sqrt 3 / 2) ^ n := by
        rw [pow_succ]; linarith
      have h2 : ((Real.sqrt 3 / 2) ^ n)⁻¹ ≤ (2 : ℝ) ^ (c + 1) := by
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos.mpr hdiv_pos))
        rwa [one_mul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hdiv_pos), mul_one] at this
      have hinv : ((Real.sqrt 3 / 2) ^ n)⁻¹ = (2 / Real.sqrt 3) ^ n := by
        rw [← inv_pow, inv_div]
      rwa [hinv] at h2
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < (2 / Real.sqrt 3) ^ n) hpow_ineq
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      Real.logb_div (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
    push_cast at hlog
    linarith
  -- Part 1: `affDegCodim (mod3Ind n r) 1`!
  have hdeg1 : (1 - Real.logb 2 (Real.sqrt 3)) * (n : ℝ) - 1 ≤ (affDegCodim (mod3Ind n r) 1 : ℝ) := by
    obtain ⟨a, W, hcodim, hdeg⟩ := affDegCodim_spec (mod3Ind n r) 1
    rw [Module.finrank_fin_fun] at hcodim
    have hconst : ∀ w : W, mod3Ind n r (a + w.1) = mod3Ind n r a := by
      intro w
      have h0 : iterDirDeriv [w] (fun u : W => mod3Ind n r (a + u.1)) 0 = 0 :=
        iterDirDeriv_isSumOfAffineProducts_eq_zero (by simpa using hdeg) [w] (by simp) 0
      simp only [iterDirDeriv, dirDeriv, zero_add, Submodule.coe_zero, add_zero] at h0
      calc mod3Ind n r (a + w.1) = (mod3Ind n r (a + w.1) + mod3Ind n r a) + mod3Ind n r a := by
            rw [add_assoc, f2_add_self, add_zero]
        _ = mod3Ind n r a := by rw [h0, zero_add]
    exact hconst_bound (affDegCodim (mod3Ind n r) 1) a W (mod3Ind n r a) hcodim hconst
  -- Part 2: `affConstCodim (mod3Ind n r) b` (all `n ≥ 1`, including `n = 1`!).
  have hconst_c : (1 - Real.logb 2 (Real.sqrt 3)) * (n : ℝ) - 1 ≤ (affConstCodim (mod3Ind n r) b : ℝ) := by
    by_cases hn1 : n = 1
    · subst hn1
      have hpos : (0 : ℝ) ≤ Real.logb 2 (Real.sqrt 3) :=
        Real.logb_nonneg (by norm_num) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      have hnat : (0 : ℝ) ≤ (affConstCodim (mod3Ind 1 r) b : ℝ) := Nat.cast_nonneg _
      simp only [Nat.cast_one]
      linarith
    · have hn2 : 2 ≤ n := by omega
      -- For `n ≥ 2`, `0`, `e_0`, `e_0 + e_1` have weights `0, 1, 2`, hitting ALL 3 residues mod 3!
      have hex : ∃ x : Fin n → F2, mod3Ind n r x = b := by
        let x0 : Fin n → F2 := 0
        let x1 : Fin n → F2 := Pi.single ⟨0, by omega⟩ 1
        let x2 : Fin n → F2 := Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1
        have hw0 : hammingWeight x0 = 0 := by simp [hammingWeight, x0]
        have hw1 : hammingWeight x1 = 1 := by
          unfold hammingWeight
          have hfilt : Finset.univ.filter (fun i : Fin n => x1 i = 1) = {⟨0, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x1, Pi.single_apply]
            by_cases h : i = ⟨0, by omega⟩ <;> simp [h]
          rw [hfilt, Finset.card_singleton]
        have hw2 : hammingWeight x2 = 2 := by
          unfold hammingWeight
          have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; norm_num at this
          have hfilt : Finset.univ.filter (fun i : Fin n => x2 i = 1) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, x2, Pi.add_apply, Pi.single_apply]
            by_cases h0 : i = ⟨0, by omega⟩
            · subst h0; simp [hne01]
            · by_cases h1 : i = ⟨1, by omega⟩
              · subst h1; simp [hne01.symm]
              · simp [h0, h1]
          rw [hfilt, Finset.card_pair hne01]
        rcases f2_eq_zero_or_one b with rfl | rfl
        · have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
          rcases hr with hr | hr | hr
          · exact ⟨x1, by simp [mod3Ind, hw1, hr]⟩
          · exact ⟨x0, by simp [mod3Ind, hw0, hr]⟩
          · exact ⟨x0, by simp [mod3Ind, hw0, hr]⟩
        · have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
          rcases hr with hr | hr | hr
          · exact ⟨x0, by simp [mod3Ind, hw0, hr]⟩
          · exact ⟨x1, by simp [mod3Ind, hw1, hr]⟩
          · exact ⟨x2, by simp [mod3Ind, hw2, hr]⟩
      obtain ⟨a, W, hcodim, hval⟩ := affConstCodim_spec hex
      rw [Module.finrank_fin_fun] at hcodim
      exact hconst_bound (affConstCodim (mod3Ind n r) b) a W b hcodim hval
  -- Part 3: Numerical certification `1 - Real.logb 2 (Real.sqrt 3) ≥ 0.207518` via `3 ^ 971 ≤ 2 ^ 1539`!
  have hnum : (0.207518 : ℝ) ≤ 1 - Real.logb 2 (Real.sqrt 3) := by
    have hlog3_le : Real.logb 2 3 ≤ 1539 / 971 := by
      have hpow_nat : (3 : ℕ) ^ 971 ≤ (2 : ℕ) ^ 1539 := by
        have hL : (3 : ℕ) ^ 971 = ((3 : ℕ) ^ 100) ^ 9 * (3 : ℕ) ^ 71 := by
          rw [← pow_mul, ← pow_add]
        have hR : (2 : ℕ) ^ 1539 = ((2 : ℕ) ^ 200) ^ 7 * (2 : ℕ) ^ 139 := by
          rw [← pow_mul, ← pow_add]
        rw [hL, hR]
        norm_num
      have hpow : (3 : ℝ) ^ 971 ≤ (2 : ℝ) ^ 1539 := by exact_mod_cast hpow_nat
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < 3 ^ 971) hpow
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
      push_cast at hlog
      linarith
    have hsqrt_log : Real.logb 2 (Real.sqrt 3) = Real.logb 2 3 / 2 := by
      rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 3)]
      ring
    rw [hsqrt_log]
    linarith
  refine ⟨hdeg1, hconst_c, le_trans ?_ hconst_c⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- **HEADLINE 6-LINE GOWERS `U^{d+1}` & FOURIER SUBSPACE LOWER BOUND THEOREM (`mod3_six_line_gowers_subspace_lower_bound`):**
Bundles:
1. Exact 1-bit Gowers `U^{d+1}` identity `gowersNormPow (d + 1) mod3Char1 = 1 - 3 / 2^(d + 2)` (both in `ℂ` and `ℝ`),
2. Exact Gowers `U^{d+1}` subspace lower bound for EVERY `n ≥ 1`, `d ≥ 1`, `r : ℕ`:
     `((n : ℝ) / (2 : ℝ) ^ (d + 1)) * Real.logb 2 (1 / (1 - 3 / (2 : ℝ) ^ (d + 2))) - 1 ≤ (affDegCodim (mod3Ind n r) (d + 1) : ℝ)`,
3. Exact Fourier constant-restriction lower bound for EVERY `n ≥ 1`, `r : ℕ`, `b : F2`:
     `(1 - Real.logb 2 (Real.sqrt 3)) * (n : ℝ) - 1 ≤ (affConstCodim (mod3Ind n r) b : ℝ)`
     and numerical `(0.207518 : ℝ) * (n : ℝ) - 1 ≤ (affConstCodim (mod3Ind n r) b : ℝ)`! -/
theorem mod3_six_line_gowers_subspace_lower_bound :
    (∀ d : ℕ, gowersNormPow (d + 1) mod3Char1 = 1 - 3 / (2 : ℂ) ^ (d + 2) ∧
      (gowersNormPow (d + 1) mod3Char1).re = 1 - 3 / (2 : ℝ) ^ (d + 2)) ∧
    (∀ {n d : ℕ}, 1 ≤ n → 1 ≤ d → ∀ r : ℕ,
      ((n : ℝ) / (2 : ℝ) ^ (d + 1)) * Real.logb 2 (1 / (1 - 3 / (2 : ℝ) ^ (d + 2))) - 1 ≤
        (affDegCodim (mod3Ind n r) (d + 1) : ℝ)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ (r : ℕ) (b : F2),
      (1 - Real.logb 2 (Real.sqrt 3)) * (n : ℝ) - 1 ≤ (affConstCodim (mod3Ind n r) b : ℝ) ∧
      (0.207518 : ℝ) * (n : ℝ) - 1 ≤ (affConstCodim (mod3Ind n r) b : ℝ)) :=
  ⟨mod3_one_bit_gowers_identity,
   fun hn hd r => mod3_gowers_affDegCodim_lower_bound hn hd r,
   fun hn r b => ⟨(mod3_fourier_const_codim_lower_bound hn r b).2.1,
                  (mod3_fourier_const_codim_lower_bound hn r b).2.2⟩⟩

end Part3B_Mod3SixLineGowersAndFourierBounds

end Part3_Mod3AndGowersBounds

end DecoupledIndicatorOmegaNDAG
