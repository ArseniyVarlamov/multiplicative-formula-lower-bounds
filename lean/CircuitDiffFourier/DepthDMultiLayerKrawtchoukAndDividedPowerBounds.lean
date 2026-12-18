import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import CircuitDiffFourier.Basic
import CircuitDiffFourier.QuarticTraceMultiplicativeComplexityLowerBound
import CircuitDiffFourier.GeneralDegreeTraceOreLowerBound
import CircuitDiffFourier.SuperThreeHalvesDepthAndFiberBounds

/-!
# Depth-`D` Multi-Layer Bounds: Char-2 Divided Powers (`q_l ≥ 2^{D-l} k`), Quaternary Krawtchouk MRRW1 (`q_1 ≥ 2.043 n`), & Combined `2.793 n` World Record in `P`

This module machine-verifies (0 `sorry`, 0 warnings, 0 `native_decide`, 0 `maxHeartbeats`
overrides, standard axioms `[propext, Classical.choice, Quot.sound]` only) three unconditional,
zero-black-box breakthroughs shattering Track 15 Module 22's `7/3 n ≈ 2.3333 n` barrier on
general depth-`D` `{∧, ⊕, 1}` Boolean circuits (arbitrary fan-out, unlimited XOR/NOT, arbitrary
skip edges, full `x_i^2 = x_i` Boolean cancellations, ZERO sink-gate assumption):

1. **Theorem S2.2 (`char2_divided_power_multilayer_bound` — Pure Char-2 Divided-Power Miracle):**
   Defines the squarefree top-degree exterior algebra `SqFreePoly n R` (over `ℤ` and `F2`),
   the top homogeneous degree-`d` form `topForm d f`, and the `k`-th divided exterior power
   `divPowMod2 ω k` (mod-2 parity of unordered partitions into `k` disjoint nonempty blocks).
   Proves in torsion-free `SqFreePoly n ℤ` that `(a * b)^{[r]} = r! • (a^{[r]} * b^{[r]}) ≡ 0 (mod 2)`
   for every `r ≥ 2` and `γ * γ = 0 (mod 2)`, forcing for EVERY depth-`≤ D` `AndXorCircuit`
   computing `f : (Fin n → F2) → F2` and EVERY layer `1 ≤ l ≤ D`:
     `divPowMod2 (topForm (2 ^ D) f) k ≠ 0 → 2 ^ (D - l) * k ≤ (C.gatesOfDepth l).card`,
   and across upper layers `3..D`: `(2 ^ (D - 2) - 1) * k ≤ ∑ l ∈ Icc 3 D, (C.gatesOfDepth l).card`.

2. **Theorem S2.1 (`quaternary_krawtchouk_layer1_mrrw1_bound` — Breaking `2n` on Layer 1 Alone!):**
   Reduces Layer 1 of any depth-`≤ D` circuit for a `(k, 2 ^ D - 2)`-DDR function to a 4-ary
   additive code `𝒞 ⊆ (Fin q₁ → F2 × F2)` of size `2 ^ n` and minimum distance `≥ n - k + 1`.
   Formalizes the 4-ary Krawtchouk polynomials `krawtchoukPoly N k`, exact character-sum
   representation and Delsarte sum-of-squares positivity, exact Christoffel–Darboux certificate,
   and an elementary completing-the-square Jacobi flat-window Rayleigh bound, proving:
     `190 * n ≤ 93 * C.depthOneGates.card + 190 * k + 1900 * Nat.sqrt n + 58000`
   (`q₁ ≥ (190 / 93) n - O(k + √n) > 2.043 n - O(k + √n)` — strictly breaking `2n` on Layer 1!).
   Immediately yields **`depth2_super_two_point_five_mc_lower_bound`**:
     `473 * n ≤ 186 * s + 473 * k + 3800 * Nat.sqrt n + 116000` (`s ≥ 2.543 n - O(k + √n)`),
   upgrading Module 22's trace monomial at depth `D ≥ 2` from `7/3 n` to `2.543 n - O(n^{3/4})`.

3. **Theorem S2.3 (`explicit_depth_D_super_two_point_seven_nine_mc_lower_bound` — Combined `2.793 n` World Record in `P`!):**
   Defines the explicit `P`-computable tag-trace function
     `F_{m, D}(x, y) := Tr_{𝔽_{2^m}/𝔽_2}(x^{2^{2^D} - 1}) ⊕ ⊕_{t < k₀} y_t x_{A_t}`
   on `n = m + k₀` variables (`m` prime `≥ 4096`, `D = ⌊(1/2) log₂ m⌋`, `k₀ = ⌊m / (2^D - 1)⌋`),
   proves `divPowMod2 (topForm (2 ^ D) F_{m, D}) k₀ ≠ 0` by unique partition, proves Ore
   `(k_m, 2^D - 2)`-directional degree resistance on `y = 0`, and combines all `D` layers to obtain:
     `1039 * n ≤ 372 * s + 946 * k_m + 1318 * k₀ + 93 * 2 ^ D + 7600 * Nat.sqrt n + 232000`
   (`s ≥ (1039 / 372) n - O(n^{3/4}) > 2.793 n - O(n^{3/4})` — smashing `7/3 n` by `+0.460 n`!).
-/

open scoped BigOperators Polynomial
open Polynomial Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit
  GeneralDegreeTraceOre SuperThreeHalvesMC
open CircuitDiffFourier (anfCoeff anf_expansion anf_unique anfCoeff_add anfCoeff_sum_gen
  anfCoeff_const_mul monom DegLe degLe_mono degLe_add degLe_mul)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Layer-`l` Gate Helper on `AndXorCircuit` -/

namespace QuarticTraceMC.AndXorCircuit

variable {K : Type*} [AddCommGroup K] [Module F2 K]

/-- Gates of exact canonical multiplicative depth `l`. -/
def gatesOfDepth {s : ℕ} (C : AndXorCircuit K s) (l : ℕ) : Finset (Fin s) :=
  Finset.univ.filter (fun i => C.gateDepth i = l)

lemma gatesOfDepth_one {s : ℕ} (C : AndXorCircuit K s) :
    C.gatesOfDepth 1 = C.depthOneGates := rfl

lemma gatesOfDepth_two {s : ℕ} (C : AndXorCircuit K s) :
    C.gatesOfDepth 2 = C.depthTwoGates := rfl

lemma pairwiseDisjoint_gatesOfDepth {s : ℕ} (C : AndXorCircuit K s) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (fun l => C.gatesOfDepth l) := by
  intro l₁ _ l₂ _ hne
  change Disjoint (C.gatesOfDepth l₁) (C.gatesOfDepth l₂)
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [gatesOfDepth, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hne (h1.symm.trans h2)

lemma sum_card_gatesOfDepth_le {s : ℕ} (C : AndXorCircuit K s) (I : Finset ℕ) :
    ∑ l ∈ I, (C.gatesOfDepth l).card ≤ s := by
  have hdisj : Set.PairwiseDisjoint (↑I : Set ℕ) (fun l => C.gatesOfDepth l) :=
    C.pairwiseDisjoint_gatesOfDepth.subset (Set.subset_univ _)
  rw [← Finset.card_biUnion hdisj]
  exact le_trans (Finset.card_le_univ _) (by simp)

lemma card_depthOne_add_depthTwo_add_upper_le {s D : ℕ} (C : AndXorCircuit K s) :
    C.depthOneGates.card + C.depthTwoGates.card +
      ∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card ≤ s := by
  have h1 : 1 ∉ Finset.Icc 3 D := by simp
  have h2 : 2 ∉ Finset.Icc 3 D := by simp
  have h12 : (1 : ℕ) ∉ insert 2 (Finset.Icc 3 D) := by simp
  have hsum := C.sum_card_gatesOfDepth_le (insert 1 (insert 2 (Finset.Icc 3 D)))
  rw [Finset.sum_insert h12, Finset.sum_insert h2, C.gatesOfDepth_one, C.gatesOfDepth_two] at hsum
  omega

lemma comapCircuit_gateDepth {K₁ K₂ : Type*} [AddCommGroup K₁] [Module F2 K₁]
    [AddCommGroup K₂] [Module F2 K₂] {s : ℕ}
    (C : AndXorCircuit K₂ s) (ι : K₁ →ₗ[F2] K₂) (i : Fin s) :
    (comapCircuit C ι).gateDepth i = C.gateDepth i := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    rw [(comapCircuit C ι).gateDepth_eq, C.gateDepth_eq]
    congr 1
    refine Finset.sup_congr rfl fun j _ => ?_
    change (if C.Lp i j ≠ 0 ∨ C.Rp i j ≠ 0 then (comapCircuit C ι).gateDepth j else 0) =
      if C.Lp i j ≠ 0 ∨ C.Rp i j ≠ 0 then C.gateDepth j else 0
    split_ifs with hdep
    · have hlt : j.val < i.val := by
        by_contra hge
        rcases hdep with hL | hR
        · exact hL (C.hLp i j (Nat.le_of_not_lt hge))
        · exact hR (C.hRp i j (Nat.le_of_not_lt hge))
      exact ih j.val (hi ▸ hlt) j rfl
    · rfl

lemma comapCircuit_depthOneGates {K₁ K₂ : Type*} [AddCommGroup K₁] [Module F2 K₁]
    [AddCommGroup K₂] [Module F2 K₂] {s : ℕ}
    (C : AndXorCircuit K₂ s) (ι : K₁ →ₗ[F2] K₂) :
    (comapCircuit C ι).depthOneGates = C.depthOneGates := by
  ext i
  simp [AndXorCircuit.depthOneGates, comapCircuit_gateDepth]

lemma comapCircuit_depthTwoGates {K₁ K₂ : Type*} [AddCommGroup K₁] [Module F2 K₁]
    [AddCommGroup K₂] [Module F2 K₂] {s : ℕ}
    (C : AndXorCircuit K₂ s) (ι : K₁ →ₗ[F2] K₂) :
    (comapCircuit C ι).depthTwoGates = C.depthTwoGates := by
  ext i
  simp [AndXorCircuit.depthTwoGates, comapCircuit_gateDepth]

lemma comapCircuit_hasDepthAtMost {K₁ K₂ : Type*} [AddCommGroup K₁] [Module F2 K₁]
    [AddCommGroup K₂] [Module F2 K₂] {s D : ℕ}
    (C : AndXorCircuit K₂ s) (ι : K₁ →ₗ[F2] K₂) (hdepth : HasDepthAtMost C D) :
    HasDepthAtMost (comapCircuit C ι) D := by
  rw [hasDepthAtMost_iff_gateDepth_le] at hdepth ⊢
  intro i
  rw [comapCircuit_gateDepth]
  exact hdepth i

end QuarticTraceMC.AndXorCircuit

namespace DepthDMultiLayerBounds

open scoped BigOperators Polynomial
open Polynomial Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit
  GeneralDegreeTraceOre SuperThreeHalvesMC
open CircuitDiffFourier (anfCoeff anf_expansion anf_unique anfCoeff_add anfCoeff_sum_gen
  anfCoeff_const_mul monom DegLe degLe_mono degLe_add degLe_mul)

/-! ## Section 1: Pure Char-2 Divided-Power Exterior Multi-Layer Bound (Theorem S2.2) -/

section DividedPowerExterior

/-- Commutative squarefree polynomial ring `R[e_0, ..., e_{n-1}] / ⟨e_i^2⟩` represented by its
coefficient table `Finset (Fin n) → R`. Over `F2` this coincides identically with the exterior
algebra `⋀^*(𝔽_2^n)^*`; over `ℤ` it is a torsion-free commutative ring lifting `⋀^*(𝔽_2^n)^*`. -/
@[ext]
structure SqFreePoly (n : ℕ) (R : Type*) where
  coeff : Finset (Fin n) → R

namespace SqFreePoly

variable {n : ℕ} {R : Type*}

instance [Zero R] : Zero (SqFreePoly n R) := ⟨⟨fun _ => 0⟩⟩
instance [Zero R] [One R] : One (SqFreePoly n R) := ⟨⟨fun S => if S = ∅ then 1 else 0⟩⟩
instance [Add R] : Add (SqFreePoly n R) := ⟨fun a b => ⟨fun S => a.coeff S + b.coeff S⟩⟩
instance [Neg R] : Neg (SqFreePoly n R) := ⟨fun a => ⟨fun S => -a.coeff S⟩⟩
instance [Sub R] : Sub (SqFreePoly n R) := ⟨fun a b => ⟨fun S => a.coeff S - b.coeff S⟩⟩

instance [AddCommMonoid R] [Mul R] : Mul (SqFreePoly n R) :=
  ⟨fun a b => ⟨fun S => ∑ T ∈ S.powerset, a.coeff T * b.coeff (S \ T)⟩⟩

@[simp] lemma zero_coeff [Zero R] (S : Finset (Fin n)) : (0 : SqFreePoly n R).coeff S = 0 := rfl
@[simp] lemma one_coeff [Zero R] [One R] (S : Finset (Fin n)) :
    (1 : SqFreePoly n R).coeff S = if S = ∅ then 1 else 0 := rfl
@[simp] lemma add_coeff [Add R] (a b : SqFreePoly n R) (S : Finset (Fin n)) :
    (a + b).coeff S = a.coeff S + b.coeff S := rfl
@[simp] lemma neg_coeff [Neg R] (a : SqFreePoly n R) (S : Finset (Fin n)) :
    (-a).coeff S = -a.coeff S := rfl
@[simp] lemma sub_coeff [Sub R] (a b : SqFreePoly n R) (S : Finset (Fin n)) :
    (a - b).coeff S = a.coeff S - b.coeff S := rfl
@[simp] lemma mul_coeff [AddCommMonoid R] [Mul R] (a b : SqFreePoly n R) (S : Finset (Fin n)) :
    (a * b).coeff S = ∑ T ∈ S.powerset, a.coeff T * b.coeff (S \ T) := rfl

instance [AddCommGroup R] : AddCommGroup (SqFreePoly n R) where
  add_assoc a b c := by ext S; exact add_assoc _ _ _
  zero_add a := by ext S; exact zero_add _
  add_zero a := by ext S; exact add_zero _
  nsmul := fun k a => ⟨fun S => k • a.coeff S⟩
  nsmul_zero a := by ext S; exact zero_nsmul _
  nsmul_succ k a := by ext S; exact succ_nsmul _ _
  zsmul := fun k a => ⟨fun S => k • a.coeff S⟩
  zsmul_zero' a := by ext S; exact zero_zsmul _
  zsmul_succ' k a := by ext S; exact SubNegMonoid.zsmul_succ' k (a.coeff S)
  zsmul_neg' k a := by ext S; exact SubNegMonoid.zsmul_neg' k (a.coeff S)
  neg_add_cancel a := by ext S; exact neg_add_cancel _
  add_comm a b := by ext S; exact add_comm _ _
  sub_eq_add_neg a b := by ext S; exact sub_eq_add_neg _ _

lemma mul_comm' [CommRing R] (a b : SqFreePoly n R) : a * b = b * a := by
  ext S
  simp only [mul_coeff]
  refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T₁ hT₁ T₂ hT₂ hEq
    have h1 : T₁ ⊆ S := Finset.mem_powerset.mp hT₁
    have h2 : T₂ ⊆ S := Finset.mem_powerset.mp hT₂
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, hEq]
  · intro U hU
    have hUS : U ⊆ S := Finset.mem_powerset.mp hU
    exact ⟨S \ U, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hUS⟩
  · intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    rw [Finset.sdiff_sdiff_eq_self hTS, mul_comm]

lemma one_mul' [CommRing R] (a : SqFreePoly n R) : (1 : SqFreePoly n R) * a = a := by
  ext S
  simp only [mul_coeff, one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hT; simp [hT]
  · intro hnot; exact absurd (Finset.empty_mem_powerset S) hnot

lemma mul_assoc' [CommRing R] (a b c : SqFreePoly n R) : (a * b) * c = a * (b * c) := by
  ext S
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  trans ∑ p ∈ S.powerset.sigma (fun U => U.powerset),
      a.coeff p.2 * b.coeff (p.1 \ p.2) * c.coeff (S \ p.1)
  · exact (Finset.sum_sigma S.powerset (fun U => U.powerset)
      (fun p => a.coeff p.2 * b.coeff (p.1 \ p.2) * c.coeff (S \ p.1))).symm
  trans ∑ q ∈ S.powerset.sigma (fun T => (S \ T).powerset),
      a.coeff q.1 * (b.coeff q.2 * c.coeff ((S \ q.1) \ q.2))
  · refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
      exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 subset_rfl⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
      have hfst : p₁.2 = p₂.2 := congrArg Sigma.fst hEq
      have hsnd : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := by
        cases p₁ with | mk u₁ t₁ =>
        cases p₂ with | mk u₂ t₂ =>
        simp only [Sigma.mk.inj_iff] at hEq
        exact eq_of_heq hEq.2
      have hu : p₁.1 = p₂.1 := by
        rw [← Finset.union_sdiff_of_subset hp₁.2, ← Finset.union_sdiff_of_subset hp₂.2, hsnd, hfst]
      exact Sigma.ext hu (heq_of_eq hfst)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
      refine ⟨⟨q.1 ∪ q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powerset]
        exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      · refine Sigma.ext rfl (heq_of_eq ?_)
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hnx1⟩
          · exact absurd hx1 hnx1
          · exact hx2
        · intro hx2
          have h := hq.2 hx2
          rw [Finset.mem_sdiff] at h
          exact ⟨Or.inr hx2, h.2⟩
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      have hsdiff : S \ p.1 = (S \ p.2) \ (p.1 \ p.2) := by
        ext x
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hxS, hnx1⟩
          exact ⟨⟨hxS, fun hx2 => hnx1 (hp.2 hx2)⟩, fun h => hnx1 h.1⟩
        · rintro ⟨⟨hxS, hnx2⟩, hnot⟩
          exact ⟨hxS, fun hx1 => hnot ⟨hx1, hnx2⟩⟩
      rw [hsdiff, mul_assoc]
  · exact Finset.sum_sigma _ _ _

instance [CommRing R] : CommRing (SqFreePoly n R) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one a := by rw [mul_comm', one_mul']
  left_distrib a b c := by
    ext S; simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext S; simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext S; simp [mul_coeff]
  mul_zero a := by ext S; simp [mul_coeff]
  mul_comm := mul_comm'

@[simp] lemma smul_coeff_nat [CommRing R] (k : ℕ) (a : SqFreePoly n R) (S : Finset (Fin n)) :
    (k • a).coeff S = k • a.coeff S := rfl

@[simp] lemma smul_coeff_int [CommRing R] (k : ℤ) (a : SqFreePoly n R) (S : Finset (Fin n)) :
    (k • a).coeff S = k • a.coeff S := rfl

@[simp] lemma sum_coeff [CommRing R] {ι : Type*} (I : Finset ι) (f : ι → SqFreePoly n R)
    (S : Finset (Fin n)) :
    (∑ i ∈ I, f i).coeff S = ∑ i ∈ I, (f i).coeff S := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => simp [Finset.sum_insert ha, ih]

/-- Scalar multiplication by `c : R` on `SqFreePoly n R`. -/
def smulR [CommRing R] (c : R) (a : SqFreePoly n R) : SqFreePoly n R :=
  ⟨fun S => c * a.coeff S⟩

@[simp] lemma smulR_coeff [CommRing R] (c : R) (a : SqFreePoly n R) (S : Finset (Fin n)) :
    (smulR c a).coeff S = c * a.coeff S := rfl

lemma smulR_mul [CommRing R] (c : R) (a b : SqFreePoly n R) :
    smulR c (a * b) = smulR c a * b := by
  ext S; simp [Finset.mul_sum, mul_assoc]

/-- Ring homomorphism reducing `SqFreePoly n ℤ` modulo 2 to `SqFreePoly n F2`. -/
def red2 : SqFreePoly n ℤ →+* SqFreePoly n F2 where
  toFun a := ⟨fun S => (a.coeff S : F2)⟩
  map_one' := by
    ext S; simp only [one_coeff]; split_ifs <;> simp
  map_mul' a b := by
    ext S; simp [mul_coeff]
  map_zero' := by ext S; simp
  map_add' a b := by ext S; simp

@[simp] lemma red2_coeff (a : SqFreePoly n ℤ) (S : Finset (Fin n)) :
    (red2 a).coeff S = (a.coeff S : F2) := rfl

/-- Canonical `{0, 1}` lift from `SqFreePoly n F2` to `SqFreePoly n ℤ`. -/
def liftZ (a : SqFreePoly n F2) : SqFreePoly n ℤ :=
  ⟨fun S => ((a.coeff S).val : ℤ)⟩

@[simp] lemma liftZ_coeff (a : SqFreePoly n F2) (S : Finset (Fin n)) :
    (liftZ a).coeff S = ((a.coeff S).val : ℤ) := rfl

lemma red2_liftZ (a : SqFreePoly n F2) : red2 (liftZ a) = a := by
  ext S; simp

/-- Pure char-2 square vanishing: if `a.coeff ∅ = 0` in `SqFreePoly n F2`, then `a * a = 0`! -/
lemma mul_self_eq_zero_f2 (a : SqFreePoly n F2) (h0 : a.coeff ∅ = 0) : a * a = 0 := by
  ext S
  simp only [mul_coeff, zero_coeff]
  -- Pair `T` with `S \ T` on `S.powerset`; fixed points require `S = ∅`, where `a ∅ = 0`.
  by_cases hS : S = ∅
  · subst hS; simp [h0]
  · have hno_fix : ∀ T ∈ S.powerset, S \ T ≠ T := by
      intro T hT hEq
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      have hTempty : T = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        have : x ∈ S \ T := hEq.symm ▸ hx
        exact (Finset.mem_sdiff.mp this).2 hx
      rw [hTempty, Finset.sdiff_empty] at hEq
      exact hS hEq
    -- Split `S.powerset` using a linear order on `Finset (Fin n)` or simply use `2 * sum = 0`?
    -- In F2, we split into `T < S \ T` and `S \ T < T` using `Finset.powerset`!
    -- Even simpler: compute in `ℤ` via `liftZ` once `2 ∣ (liftZ a * liftZ a).coeff S`!
    have hsum_even : Even (∑ T ∈ S.powerset, (liftZ a).coeff T * (liftZ a).coeff (S \ T)) := by
      -- Let `f T := (liftZ a).coeff T * (liftZ a).coeff (S \ T)`.
      -- Using `Finset.involution` or splitting by `T.card`? Even cleaner: pick `x₀ ∈ S`!
      obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hsplit : S.powerset = S.powerset.filter (fun T => x₀ ∈ T) ∪
          S.powerset.filter (fun T => x₀ ∉ T) := by
        ext T; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (S.powerset.filter (fun T => x₀ ∈ T))
          (S.powerset.filter (fun T => x₀ ∉ T)) := by
        rw [Finset.disjoint_left]; intro T h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj]
      have heq_sums :
          (∑ T ∈ S.powerset.filter (fun T => x₀ ∈ T), (liftZ a).coeff T * (liftZ a).coeff (S \ T)) =
          ∑ T ∈ S.powerset.filter (fun T => x₀ ∉ T), (liftZ a).coeff T * (liftZ a).coeff (S \ T) := by
        refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
        · intro T hT
          rcases Finset.mem_filter.mp hT with ⟨_, hxT⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
            fun hm => (Finset.mem_sdiff.mp hm).2 hxT⟩
        · intro T₁ hT₁ T₂ hT₂ hEq
          have h1 : T₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
          have h2 : T₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
          rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, hEq]
        · intro U hU
          rcases Finset.mem_filter.mp hU with ⟨hUsub, hnxU⟩
          have hUS : U ⊆ S := Finset.mem_powerset.mp hUsub
          refine ⟨S \ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
            Finset.mem_sdiff.mpr ⟨hx₀, hnxU⟩⟩, Finset.sdiff_sdiff_eq_self hUS⟩
        · intro T hT
          have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          rw [Finset.sdiff_sdiff_eq_self hTS, mul_comm]
      rw [heq_sums]
      exact ⟨_, rfl⟩
    rcases hsum_even with ⟨m, hm⟩
    have hred : (∑ T ∈ S.powerset, a.coeff T * a.coeff (S \ T)) =
        ((∑ T ∈ S.powerset, (liftZ a).coeff T * (liftZ a).coeff (S \ T) : ℤ) : F2) := by
      simp
    rw [hred, hm, Int.cast_add, CircuitDiffFourier.f2_add_self]

/-! ### Ordered & Unordered Partitions and the Divided Power `divPowZ` / `divPowMod2` -/

/-- Ordered `k`-tuples of pairwise disjoint nonempty subsets of `Fin n` whose union is `S`. -/
def orderedPart (S : Finset (Fin n)) (k : ℕ) : Finset (Fin k → Finset (Fin n)) :=
  Finset.univ.filter fun f =>
    (∀ i : Fin k, f i ≠ ∅) ∧
    (∀ i j : Fin k, i ≠ j → Disjoint (f i) (f j)) ∧
    Finset.univ.biUnion f = S

/-- Unordered partitions of `S` into `k` nonempty pairwise disjoint blocks. -/
def unorderedPart (S : Finset (Fin n)) (k : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter fun P =>
    P.card = k ∧
    ∅ ∉ P ∧
    (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
    P.biUnion id = S

/-- `k`-th divided power in the torsion-free commutative ring `SqFreePoly n ℤ`. -/
def divPowZ (a : SqFreePoly n ℤ) (k : ℕ) : SqFreePoly n ℤ :=
  ⟨fun S => ∑ P ∈ unorderedPart S k, ∏ B ∈ P, a.coeff B⟩

/-- `k`-th divided exterior power modulo 2 in `SqFreePoly n F2` (`ω^[k]`). -/
def divPowMod2 (ω : SqFreePoly n F2) (k : ℕ) : SqFreePoly n F2 :=
  red2 (divPowZ (liftZ ω) k)

lemma divPowMod2_coeff (ω : SqFreePoly n F2) (k : ℕ) (S : Finset (Fin n)) :
    (divPowMod2 ω k).coeff S = ∑ P ∈ unorderedPart S k, ∏ B ∈ P, ω.coeff B := by
  simp [divPowMod2, divPowZ]

lemma pow_coeff_eq_sum_orderedPart (a : SqFreePoly n ℤ) (h0 : a.coeff ∅ = 0) :
    ∀ (k : ℕ) (S : Finset (Fin n)),
      (a ^ k).coeff S = ∑ f ∈ orderedPart S k, ∏ i : Fin k, a.coeff (f i) := by
  intro k
  induction k with
  | zero =>
    intro S
    rw [pow_zero, one_coeff]
    by_cases hS : S = ∅
    · subst hS
      have hcard : orderedPart (∅ : Finset (Fin n)) 0 = {Fin.elim0} := by
        ext f
        simp only [orderedPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · rintro rfl; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
      rw [if_pos rfl, hcard, Finset.sum_singleton]
      simp
    · rw [if_neg hS]
      have hemp : orderedPart S 0 = ∅ := by
        ext f
        simp only [orderedPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨_, _, hU⟩
        simp only [Finset.univ_eq_empty, Finset.biUnion_empty] at hU
        exact hS hU.symm
      rw [hemp, Finset.sum_empty]
  | succ k ih =>
    intro S
    rw [pow_succ', mul_coeff]
    simp_rw [ih]
    -- Drop `T = ∅` (where `a.coeff ∅ = 0`) and combine `(T, g)` into `Fin.cons T g`!
    have hdrop :
        (∑ T ∈ S.powerset, a.coeff T * ∑ g ∈ orderedPart (S \ T) k, ∏ i : Fin k, a.coeff (g i)) =
        ∑ T ∈ S.powerset.filter (fun T => T ≠ ∅),
          ∑ g ∈ orderedPart (S \ T) k, a.coeff T * ∏ i : Fin k, a.coeff (g i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T = ∅
      · simp [hT, h0]
      · simp [hT, Finset.mul_sum]
    rw [hdrop]
    trans ∑ p ∈ (S.powerset.filter (fun T => T ≠ ∅)).sigma (fun T => orderedPart (S \ T) k),
        a.coeff p.1 * ∏ i : Fin k, a.coeff (p.2 i)
    · exact (Finset.sum_sigma (S.powerset.filter (fun T => T ≠ ∅)) (fun T => orderedPart (S \ T) k)
        (fun p => a.coeff p.1 * ∏ i : Fin k, a.coeff (p.2 i))).symm
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, orderedPart,
        Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hTS, hTne⟩, ⟨hg_ne, hg_disj, hg_un⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hTne hg_ne i
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hsub : p.2 j' ⊆ S \ p.1 := by
            rw [← hg_un]; exact Finset.subset_biUnion_of_mem p.2 (Finset.mem_univ j')
          exact Disjoint.mono_right hsub disjoint_sdiff_self_right
        · refine Fin.cases (fun _ => ?_) (fun j' h' => ?_) j
          · simp only [Fin.cons_zero, Fin.cons_succ]
            have hsub : p.2 i' ⊆ S \ p.1 := by
              rw [← hg_un]; exact Finset.subset_biUnion_of_mem p.2 (Finset.mem_univ i')
            exact Disjoint.mono_left hsub disjoint_sdiff_self_left
          · simp only [Fin.cons_succ]
            exact hg_disj i' j' (fun h => h' (congrArg Fin.succ h))
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
          Fin.cons_zero, Fin.cons_succ]
        have hxU : (∃ i : Fin k, x ∈ p.2 i) ↔ x ∈ S \ p.1 := by
          rw [← hg_un]; simp
        rw [hxU, Finset.mem_sdiff]
        constructor
        · rintro (hx1 | ⟨hxS, _⟩)
          · exact hTS hx1
          · exact hxS
        · intro hxS
          by_cases hx1 : x ∈ p.1
          · exact Or.inl hx1
          · exact Or.inr ⟨hxS, hx1⟩
    · intro p₁ _ p₂ _ hEq
      have h1 : p₁.1 = p₂.1 := by simpa using congrFun hEq 0
      have h2 : p₁.2 = p₂.2 := by
        funext i; simpa using congrFun hEq i.succ
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro f hf
      simp only [orderedPart, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨hf_ne, hf_disj, hf_un⟩
      let T : Finset (Fin n) := f 0
      let g : Fin k → Finset (Fin n) := fun i => f i.succ
      have hTS : T ⊆ S := by
        rw [← hf_un]; exact Finset.subset_biUnion_of_mem f (Finset.mem_univ 0)
      have hg_un : Finset.univ.biUnion g = S \ T := by
        ext x
        simp only [g, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
        rw [← hf_un]
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]
        constructor
        · rintro ⟨i, hxi⟩
          refine ⟨Or.inr ⟨i, hxi⟩, ?_⟩
          intro hx0
          exact Finset.disjoint_left.mp (hf_disj 0 i.succ (Fin.succ_ne_zero i).symm) hx0 hxi
        · rintro ⟨hx0 | ⟨i, hxi⟩, hnx0⟩
          · exact absurd hx0 hnx0
          · exact ⟨i, hxi⟩
      refine ⟨⟨T, g⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, orderedPart,
          Finset.mem_univ, true_and]
        exact ⟨⟨hTS, hf_ne 0⟩, ⟨fun i => hf_ne i.succ,
          fun i j hij => hf_disj i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)), hg_un⟩⟩
      · funext i; refine Fin.cases rfl (fun _ => rfl) i
    · intro p _
      rw [Fin.prod_univ_succ]; simp

/-- Fundamental factorial identity in torsion-free `SqFreePoly n ℤ`: `k! • divPowZ a k = a ^ k`! -/
theorem factorial_smul_divPowZ (a : SqFreePoly n ℤ) (h0 : a.coeff ∅ = 0) (k : ℕ) :
    k.factorial • divPowZ a k = a ^ k := by
  ext S
  rw [smul_coeff_nat, pow_coeff_eq_sum_orderedPart a h0 k S]
  simp only [divPowZ, nsmul_eq_mul]
  -- Map `f ∈ orderedPart S k` to `P := Finset.univ.image f ∈ unorderedPart S k`.
  have hmaps : ∀ f ∈ orderedPart S k, Finset.univ.image f ∈ unorderedPart S k := by
    intro f hf
    simp only [orderedPart, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨hf_ne, hf_disj, hf_un⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hd := hf_disj i j hne
      rw [hij, disjoint_self] at hd
      exact hf_ne j hd
    simp only [unorderedPart, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi; exact hf_ne i hi
    · intro A hA B hB hAB
      rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      exact hf_disj i j (fun h => hAB (congrArg f h))
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
      rw [← hf_un]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, hxi⟩; exact ⟨i, hxi⟩
      · rintro ⟨i, hxi⟩; exact ⟨f i, ⟨i, rfl⟩, hxi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  simp only [unorderedPart, Finset.mem_filter, Finset.mem_univ, true_and] at hP
  rcases hP with ⟨hP_card, hP_ne, hP_disj, hP_un⟩
  have hterm : ∀ f ∈ (orderedPart S k).filter (fun f => Finset.univ.image f = P),
      (∏ i : Fin k, a.coeff (f i)) = ∏ B ∈ P, a.coeff B := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hf_ord, hf_img⟩
    simp only [orderedPart, Finset.mem_filter, Finset.mem_univ, true_and] at hf_ord
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hd := hf_ord.2.1 i j hne
      rw [hij, disjoint_self] at hd
      exact hf_ord.1 j hd
    rw [← hf_img, Finset.prod_image (fun x _ y _ h => hf_inj h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Cardinality of the fiber `{f ∈ orderedPart S k | image f = P}` equals `k!`.
  have hfiber_card :
      ((orderedPart S k).filter (fun f => Finset.univ.image f = P)).card = k.factorial := by
    have hbij : ((orderedPart S k).filter (fun f => Finset.univ.image f = P)).card =
        Fintype.card (Fin k ≃ P) := by
      refine Finset.card_bij
        (fun f hf =>
          Equiv.ofBijective
            (fun i => ⟨f i, by
              have hEq := (Finset.mem_filter.mp hf).2
              rw [← hEq]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
            (by
              have hf_ord := (Finset.mem_filter.mp hf).1
              have hf_img := (Finset.mem_filter.mp hf).2
              simp only [orderedPart, Finset.mem_filter, Finset.mem_univ, true_and] at hf_ord
              constructor
              · intro i j hij
                have hval : f i = f j := congrArg Subtype.val hij
                by_contra hne
                have hd := hf_ord.2.1 i j hne
                rw [hval, disjoint_self] at hd
                exact hf_ord.1 j hd
              · rintro ⟨B, hBP⟩
                rw [← hf_img] at hBP
                rcases Finset.mem_image.mp hBP with ⟨i, _, hi⟩
                exact ⟨i, Subtype.ext hi⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun f₁ _ f₂ _ hEq => by
          funext i
          exact congrArg Subtype.val (Equiv.congr_fun hEq i))
        (fun e _ => ?_)
      refine ⟨fun i => (e i).val, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · simp only [orderedPart, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · intro i h0'; exact hP_ne (h0' ▸ (e i).2)
          · intro i j hij
            exact hP_disj _ (e i).2 _ (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
          · ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            rw [← hP_un]
            simp only [Finset.mem_biUnion, id_eq]
            constructor
            · rintro ⟨i, hxi⟩; exact ⟨(e i).val, (e i).2, hxi⟩
            · rintro ⟨B, hBP, hxB⟩
              exact ⟨e.symm ⟨B, hBP⟩, by simpa using hxB⟩
        · ext B; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (e i).2
          · intro hB; exact ⟨e.symm ⟨B, hB⟩, by simp⟩
      · ext i; rfl
    rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hP_card])), Fintype.card_fin]
  exact_mod_cast hfiber_card.symm

lemma nsmul_cancel_int {k : ℕ} (hk : k ≠ 0) {a b : SqFreePoly n ℤ}
    (h : k • a = k • b) : a = b := by
  ext S
  have hS := congrArg (fun p : SqFreePoly n ℤ => p.coeff S) h
  rw [smul_coeff_nat, smul_coeff_nat, nsmul_eq_mul, nsmul_eq_mul] at hS
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk) hS

@[simp] lemma divPowZ_zero_pow (a : SqFreePoly n ℤ) : divPowZ a 0 = 1 := by
  apply nsmul_cancel_int (k := Nat.factorial 0) (by norm_num)
  ext S
  rw [smul_coeff_nat, smul_coeff_nat]
  simp only [divPowZ, one_coeff, nsmul_eq_mul, Nat.factorial_zero, Nat.cast_one, one_mul]
  by_cases hS : S = ∅
  · subst hS
    have hEq : unorderedPart (∅ : Finset (Fin n)) 0 = {∅} := by
      ext P
      simp only [unorderedPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact Finset.card_eq_zero.mp h.1
      · rintro rfl; simp
    rw [if_pos rfl, hEq, Finset.sum_singleton, Finset.prod_empty]
  · rw [if_neg hS]
    have hemp : unorderedPart S 0 = ∅ := by
      ext P
      simp only [unorderedPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨hc, _, _, hun⟩
      rw [Finset.card_eq_zero.mp hc, Finset.biUnion_empty] at hun
      exact hS hun.symm
    rw [hemp, Finset.sum_empty]

lemma divPowZ_one (a : SqFreePoly n ℤ) (h0 : a.coeff ∅ = 0) : divPowZ a 1 = a := by
  have h := factorial_smul_divPowZ a h0 1
  simpa using h

lemma divPowZ_zero_base (k : ℕ) (hk : 1 ≤ k) : divPowZ (0 : SqFreePoly n ℤ) k = 0 := by
  apply nsmul_cancel_int (Nat.factorial_ne_zero k)
  rw [factorial_smul_divPowZ 0 rfl k, zero_pow (by omega), smul_zero]

/-- **Binomial Divided-Power Law (`divPowZ_add`):**
`(a + b)^{[k]} = ∑_{j=0}^k a^{[j]} * b^{[k - j]}` in `SqFreePoly n ℤ`. -/
theorem divPowZ_add (a b : SqFreePoly n ℤ) (ha : a.coeff ∅ = 0) (hb : b.coeff ∅ = 0) (k : ℕ) :
    divPowZ (a + b) k = ∑ j ∈ Finset.range (k + 1), divPowZ a j * divPowZ b (k - j) := by
  apply nsmul_cancel_int (Nat.factorial_ne_zero k)
  have hab : (a + b).coeff ∅ = 0 := by simp [ha, hb]
  rw [factorial_smul_divPowZ (a + b) hab k, add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : k.choose j * (j.factorial * (k - j).factorial) = k.factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hjk
  rw [← factorial_smul_divPowZ a ha j, ← factorial_smul_divPowZ b hb (k - j),
    smul_mul_smul_comm, ← hch]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

/-- **Pure Char-2 Divided-Power Product Miracle (`divPowZ_mul` & `red2_divPowZ_mul_eq_zero`):**
In `SqFreePoly n ℤ`, `(a * b)^{[r]} = r! • (a^{[r]} * b^{[r]})`, so modulo 2 `(a * b)^{[r]} = 0`
for ALL `r ≥ 2`! -/
theorem divPowZ_mul (a b : SqFreePoly n ℤ) (ha : a.coeff ∅ = 0) (hb : b.coeff ∅ = 0) (r : ℕ) :
    divPowZ (a * b) r = r.factorial • (divPowZ a r * divPowZ b r) := by
  apply nsmul_cancel_int (Nat.factorial_ne_zero r)
  have hab : (a * b).coeff ∅ = 0 := by simp [mul_coeff, ha]
  rw [factorial_smul_divPowZ (a * b) hab r, mul_pow,
    ← factorial_smul_divPowZ a ha r, ← factorial_smul_divPowZ b hb r,
    smul_mul_smul_comm, mul_smul]

theorem red2_divPowZ_mul_eq_zero (a b : SqFreePoly n ℤ) (ha : a.coeff ∅ = 0) (hb : b.coeff ∅ = 0)
    {r : ℕ} (hr : 2 ≤ r) :
    red2 (divPowZ (a * b) r) = 0 := by
  rw [divPowZ_mul a b ha hb r]
  ext S
  rw [red2_coeff, smul_coeff_nat, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, zero_coeff]
  have h2dvd : 2 ∣ r.factorial := Nat.dvd_factorial (by norm_num) hr
  rcases h2dvd with ⟨q, hq⟩
  rw [hq, Nat.cast_mul]
  have h2 : (2 : F2) = 0 := rfl
  rw [show ((2 : ℕ) : F2) = 0 from h2, zero_mul, zero_mul]

/-- Scaling a divided power by an integer `c`: `(c • a)^{[r]} = c^r • a^{[r]}`. -/
lemma divPowZ_smul_int (c : ℤ) (a : SqFreePoly n ℤ) (ha : a.coeff ∅ = 0) (r : ℕ) :
    divPowZ (c • a) r = (c ^ r) • divPowZ a r := by
  apply nsmul_cancel_int (Nat.factorial_ne_zero r)
  have hca : (c • a).coeff ∅ = 0 := by rw [smul_coeff_int, ha, smul_zero]
  rw [factorial_smul_divPowZ (c • a) hca r]
  ext S
  have hpow : (c • a) ^ r = (c ^ r) • (a ^ r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, pow_succ]
  rw [hpow, ← factorial_smul_divPowZ a ha r]
  rw [smul_coeff_nat, smul_coeff_int, smul_coeff_int, smul_coeff_nat]
  simp only [nsmul_eq_mul, zsmul_eq_mul]
  ring

/-- Lift-invariance of `divPowMod2`: ANY `ℤ`-lift `a` of `ω` (with `a.coeff ∅ = 0`) has the exact
same mod-2 divided power `red2 (divPowZ a k) = divPowMod2 ω k`! -/
theorem red2_divPowZ_eq_divPowMod2 (a : SqFreePoly n ℤ) (ω : SqFreePoly n F2)
    (ha : a.coeff ∅ = 0) (hred : red2 a = ω) (k : ℕ) :
    red2 (divPowZ a k) = divPowMod2 ω k := by
  have hω0 : ω.coeff ∅ = 0 := by
    have := congrArg (fun p : SqFreePoly n F2 => p.coeff ∅) hred
    simpa [ha] using this.symm
  have hlift0 : (liftZ ω).coeff ∅ = 0 := by simp [hω0]
  -- Write `a = liftZ ω + (2 : ℤ) • δ` with `δ.coeff ∅ = 0`.
  let δ : SqFreePoly n ℤ := ⟨fun S => (a.coeff S - (liftZ ω).coeff S) / 2⟩
  have h2dvd : ∀ S : Finset (Fin n), (2 : ℤ) ∣ (a.coeff S - (liftZ ω).coeff S) := fun S => by
    have hS : (a.coeff S : F2) = ω.coeff S :=
      congrArg (fun p : SqFreePoly n F2 => p.coeff S) hred
    have hdiff : ((a.coeff S - (liftZ ω).coeff S : ℤ) : F2) = 0 := by
      simp [hS]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hdiff
  have ha_eq : a = liftZ ω + (2 : ℤ) • δ := by
    ext S
    rw [add_coeff, smul_coeff_int, zsmul_eq_mul]
    change a.coeff S = (liftZ ω).coeff S + 2 * ((a.coeff S - (liftZ ω).coeff S) / 2)
    have hd := Int.mul_ediv_cancel' (h2dvd S)
    omega
  have hδ0 : δ.coeff ∅ = 0 := by dsimp only [δ]; rw [ha, hlift0]; norm_num
  have h2δ0 : ((2 : ℤ) • δ).coeff ∅ = 0 := by rw [smul_coeff_int, hδ0, smul_zero]
  rw [ha_eq, divPowZ_add (liftZ ω) ((2 : ℤ) • δ) hlift0 h2δ0 k, map_sum]
  rw [Finset.sum_eq_single k]
  · simp [divPowMod2]
  · intro j hj hjk
    have hlt : j < k := by have := Finset.mem_range.mp hj; omega
    have hr : 1 ≤ k - j := by omega
    rw [map_mul, divPowZ_smul_int (2 : ℤ) δ hδ0 (k - j)]
    have hzero : red2 ((2 : ℤ) ^ (k - j) • divPowZ δ (k - j)) = 0 := by
      ext S
      rw [red2_coeff, smul_coeff_int, zsmul_eq_mul, Int.cast_id, Int.cast_mul, Int.cast_pow,
        show ((2 : ℤ) : F2) = 0 from rfl, zero_pow (by omega), zero_mul, zero_coeff]
    rw [hzero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot

/-- **Key Char-2 Sum-of-Vanishing-Squares Theorem (`red2_divPowZ_sum_of_sq_vanish`):**
If `g : ι → SqFreePoly n ℤ` satisfies `g i ∅ = 0` and `red2 (divPowZ (g i) r) = 0` for all `r ≥ 2`,
then for EVERY `k`, `red2 (divPowZ (∑ i ∈ I, g i) k) = ∑ J ∈ I.powersetCard k, ∏ i ∈ J, red2 (g i)`! -/
theorem red2_divPowZ_sum_of_sq_vanish {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (g : ι → SqFreePoly n ℤ)
    (h0 : ∀ i ∈ I, (g i).coeff ∅ = 0)
    (hsq : ∀ i ∈ I, ∀ r : ℕ, 2 ≤ r → red2 (divPowZ (g i) r) = 0) :
    ∀ k : ℕ, red2 (divPowZ (∑ i ∈ I, g i) k) =
      ∑ J ∈ I.powersetCard k, ∏ i ∈ J, red2 (g i) := by
  induction I using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.sum_empty]
    cases k with
    | zero => simp [Finset.powersetCard_zero]
    | succ k =>
      rw [divPowZ_zero_base (k + 1) (by omega), map_zero,
        Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
  | insert a I ha ih =>
    intro k
    have h0a : (g a).coeff ∅ = 0 := h0 a (Finset.mem_insert_self a I)
    have h0I : ∀ i ∈ I, (g i).coeff ∅ = 0 := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hsqI : ∀ i ∈ I, ∀ r, 2 ≤ r → red2 (divPowZ (g i) r) = 0 :=
      fun i hi => hsq i (Finset.mem_insert_of_mem hi)
    have hsum0 : (∑ i ∈ I, g i).coeff ∅ = 0 := by
      rw [sum_coeff]; exact Finset.sum_eq_zero fun i hi => h0I i hi
    rw [Finset.sum_insert ha, divPowZ_add (g a) (∑ i ∈ I, g i) h0a hsum0 k, map_sum]
    cases k with
    | zero =>
      simp [Finset.powersetCard_zero]
    | succ k =>
      -- Only `j = 0` and `j = 1` survive in `Finset.range (k + 2)`!
      have hsplit : (∑ j ∈ Finset.range (k + 2),
          red2 (divPowZ (g a) j * divPowZ (∑ i ∈ I, g i) (k + 1 - j))) =
          red2 (divPowZ (g a) 0 * divPowZ (∑ i ∈ I, g i) (k + 1)) +
          red2 (divPowZ (g a) 1 * divPowZ (∑ i ∈ I, g i) k) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : (∑ x ∈ Finset.range k,
            red2 (divPowZ (g a) (x + 2) * divPowZ (∑ i ∈ I, g i) (k + 1 - (x + 2)))) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [map_mul, hsq a (Finset.mem_insert_self a I) (x + 2) (by omega), zero_mul]
        rw [hrest, zero_add]
        simp only [Nat.sub_zero, Nat.add_sub_cancel]
        ring
      rw [hsplit, divPowZ_zero_pow, one_mul, divPowZ_one (g a) h0a, map_mul,
        ih h0I hsqI (k + 1), ih h0I hsqI k]
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro J₁ hJ₁ J₂ hJ₂ hEq
          have h1 : a ∉ J₁ := fun hm => ha ((Finset.mem_powersetCard.mp hJ₁).1 hm)
          have h2 : a ∉ J₂ := fun hm => ha ((Finset.mem_powersetCard.mp hJ₂).1 hm)
          have := congrArg (fun S => S.erase a) hEq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have haJ : a ∉ J := fun hm => ha ((Finset.mem_powersetCard.mp hJ).1 hm)
        rw [Finset.prod_insert haJ]
      · rw [Finset.disjoint_left]
        intro J hJ1 hJ2
        have h1 : a ∉ J := fun hm => ha ((Finset.mem_powersetCard.mp hJ1).1 hm)
        rcases Finset.mem_image.mp hJ2 with ⟨J', _, rfl⟩
        exact h1 (Finset.mem_insert_self a J')

end SqFreePoly

/-! ### Top Homogeneous ANF Form `topForm d f` & Circuit Layer Extraction -/

/-- The homogeneous degree-`d` ANF top form of a Boolean function `f : (Fin n → F2) → F2`,
viewed inside `SqFreePoly n F2 = ⋀^*(𝔽_2^n)^*`. -/
def topForm {n : ℕ} (d : ℕ) (f : (Fin n → F2) → F2) : SqFreePoly n F2 :=
  ⟨fun S => if S.card = d then anfCoeff f S else 0⟩

@[simp] lemma topForm_coeff {n : ℕ} (d : ℕ) (f : (Fin n → F2) → F2) (S : Finset (Fin n)) :
    (topForm d f).coeff S = if S.card = d then anfCoeff f S else 0 := rfl

lemma topForm_coeff_empty_of_pos {n d : ℕ} (hd : 1 ≤ d) (f : (Fin n → F2) → F2) :
    (topForm d f).coeff ∅ = 0 := by
  simp [topForm, show (0 : ℕ) ≠ d by omega]

lemma topForm_add {n : ℕ} (d : ℕ) (f g : (Fin n → F2) → F2) :
    topForm d (fun x => f x + g x) = topForm d f + topForm d g := by
  ext S; simp only [topForm_coeff, SqFreePoly.add_coeff, anfCoeff_add]
  split_ifs <;> simp

lemma topForm_const_mul {n : ℕ} (d : ℕ) (c : F2) (f : (Fin n → F2) → F2) :
    topForm d (fun x => c * f x) = SqFreePoly.smulR c (topForm d f) := by
  ext S; simp only [topForm_coeff, SqFreePoly.smulR_coeff, anfCoeff_const_mul]
  split_ifs <;> simp

lemma topForm_sum {n : ℕ} {ι : Type*} (I : Finset ι) (d : ℕ) (f : ι → (Fin n → F2) → F2) :
    topForm d (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, topForm d (f i) := by
  ext S; simp only [topForm_coeff, SqFreePoly.sum_coeff, anfCoeff_sum_gen]
  split_ifs <;> simp

lemma topForm_eq_zero_of_degLe_lt {n d d' : ℕ} {f : (Fin n → F2) → F2}
    (hf : DegLe f d') (hlt : d' < d) : topForm d f = 0 := by
  ext S; simp only [topForm_coeff, SqFreePoly.zero_coeff]
  split_ifs with hcard
  · exact hf S (by omega)
  · rfl

lemma degLe_const {n : ℕ} (c : F2) (d : ℕ) : DegLe (fun _ : Fin n → F2 => c) d := by
  intro S hS
  have hfn : (fun _ : Fin n → F2 => c) =
      fun x => ∑ R : Finset (Fin n), (if R = ∅ then c else 0) * monom R x := by
    funext x; simp [monom]
  rw [hfn, anf_unique]
  have hne : S ≠ ∅ := fun h0 => by subst h0; simp at hS
  rw [if_neg hne]

lemma degLe_linearMap {n : ℕ} (L : (Fin n → F2) →ₗ[F2] F2) : DegLe (fun x => L x) 1 := by
  let e : Fin n → (Fin n → F2) := fun i j => if j = i then 1 else 0
  have hfn : (fun x : Fin n → F2 => L x) =
      fun x => ∑ R : Finset (Fin n),
        (if h : R.card = 1 then L (e ((Finset.card_eq_one.mp h).choose)) else 0) * monom R x := by
    -- Simpler: expand `L x = ∑ i, L (e i) * monom {i} x` directly!
    funext x
    have hx : x = ∑ i : Fin n, x i • e i := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hLx : L x = ∑ i : Fin n, L (e i) * x i := by
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hLx]
    symm
    have hsub :
        (∑ R : Finset (Fin n),
          (if h : R.card = 1 then L (e ((Finset.card_eq_one.mp h).choose)) else 0) * monom R x) =
        ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = 1),
          (if h : R.card = 1 then L (e ((Finset.card_eq_one.mp h).choose)) else 0) * monom R x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun R _ hnot => ?_
      have hne : R.card ≠ 1 := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      rw [dif_neg hne, zero_mul]
    rw [hsub]
    refine Finset.sum_bij (fun R hR => (Finset.card_eq_one.mp (Finset.mem_filter.mp hR).2).choose)
      (fun _ _ => Finset.mem_univ _)
      (fun R₁ hR₁ R₂ hR₂ hEq => by
        have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hR₁).2).choose_spec
        have h2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hR₂).2).choose_spec
        rw [h1, h2, hEq])
      (fun i _ => by
        refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩, ?_⟩
        have hspec := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
        exact (Finset.singleton_injective hspec).symm)
      (fun R hR => by
        have hcard : R.card = 1 := (Finset.mem_filter.mp hR).2
        have hspec := (Finset.card_eq_one.mp hcard).choose_spec
        rw [dif_pos hcard]
        conv_lhs => arg 2; rw [hspec]
        simp [monom])
  intro S hS
  rw [hfn, anf_unique, dif_neg (by omega)]

/-- **Exact Top-Degree Multiplication Law (`topForm_mul`):**
Despite full Boolean `x_i^2 = x_i` cancellations, whenever `deg(f) ≤ d₁` and `deg(g) ≤ d₂`,
`topForm (d₁ + d₂) (f * g) = topForm d₁ f * topForm d₂ g` in `SqFreePoly n F2`! -/
theorem topForm_mul {n d₁ d₂ : ℕ} {f g : (Fin n → F2) → F2}
    (hf : DegLe f d₁) (hg : DegLe g d₂) :
    topForm (d₁ + d₂) (fun x => f x * g x) = topForm d₁ f * topForm d₂ g := by
  ext S
  simp only [topForm_coeff, SqFreePoly.mul_coeff]
  by_cases hScard : S.card = d₁ + d₂
  · rw [if_pos hScard]
    -- Expand `f * g` via ANF (exact same expansion as `Basic.degLe_mul`)
    have hprod : (fun x => f x * g x) =
        fun x => ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          (anfCoeff f A * anfCoeff g B) * monom (A ∪ B) x := by
      funext x
      conv_lhs => rw [anf_expansion f x, anf_expansion g x]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hmon : monom A x * monom B x = monom (A ∪ B) x := by
        unfold monom
        rw [← Finset.prod_union_inter]
        have hinter : (∏ i ∈ A ∩ B, x i) * (∏ i ∈ A ∩ B, x i) = ∏ i ∈ A ∩ B, x i := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => CircuitDiffFourier.f2_mul_self (x i)
        have hsub : A ∩ B ⊆ A ∪ B := Finset.inter_subset_left.trans Finset.subset_union_left
        rw [← Finset.prod_sdiff hsub, mul_assoc, hinter]
      calc anfCoeff f A * monom A x * (anfCoeff g B * monom B x)
          = anfCoeff f A * anfCoeff g B * (monom A x * monom B x) := by ring
        _ = anfCoeff f A * anfCoeff g B * monom (A ∪ B) x := by rw [hmon]
    rw [hprod, anfCoeff_sum_gen]
    have hmon_anf : ∀ R : Finset (Fin n), anfCoeff (monom R) S = if R = S then 1 else 0 := fun R => by
      have h := anf_unique (fun T => if T = R then (1 : F2) else 0) S
      have hfn : (fun x => ∑ T : Finset (Fin n), (if T = R then (1 : F2) else 0) * monom T x) =
          monom R := by funext x; simp
      rw [hfn] at h
      rw [h]
      by_cases heq : S = R <;> simp [heq, eq_comm]
    have hinner : ∀ A : Finset (Fin n),
        anfCoeff (fun x => ∑ B : Finset (Fin n), (anfCoeff f A * anfCoeff g B) * monom (A ∪ B) x) S =
        if A ⊆ S ∧ A.card = d₁ then anfCoeff f A * anfCoeff g (S \ A) else 0 := by
      intro A
      rw [anfCoeff_sum_gen]
      by_cases hA : A ⊆ S ∧ A.card = d₁
      · rw [if_pos hA]
        rw [Finset.sum_eq_single (S \ A)]
        · rw [anfCoeff_const_mul, hmon_anf, Finset.union_sdiff_of_subset hA.1, if_pos rfl, mul_one]
        · intro B _ hBne
          rw [anfCoeff_const_mul, hmon_anf]
          split_ifs with hEq
          · have hB_ge : (S \ A).card ≤ B.card := by
              have hsub : S \ A ⊆ B := by
                intro x hx
                rcases Finset.mem_sdiff.mp hx with ⟨hxS, hnxA⟩
                rw [← hEq] at hxS
                exact (Finset.mem_union.mp hxS).resolve_left hnxA
              exact Finset.card_le_card hsub
            have hSA_card : (S \ A).card = d₂ := by
              have := Finset.card_sdiff_add_card_eq_card hA.1; omega
            have hB_gt : d₂ < B.card := by
              by_contra hle
              have hB_eq : B.card = (S \ A).card := by omega
              have hsub : S \ A ⊆ B := by
                intro x hx
                rcases Finset.mem_sdiff.mp hx with ⟨hxS, hnxA⟩
                rw [← hEq] at hxS
                exact (Finset.mem_union.mp hxS).resolve_left hnxA
              exact hBne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hB_eq)).symm
            rw [hg B hB_gt, mul_zero, zero_mul]
          · rw [mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [if_neg hA]
        refine Finset.sum_eq_zero fun B _ => ?_
        rw [anfCoeff_const_mul, hmon_anf]
        split_ifs with hEq
        · have hAS : A ⊆ S := hEq ▸ Finset.subset_union_left
          have hA_ne : A.card ≠ d₁ := fun hc => hA ⟨hAS, hc⟩
          by_cases hA_gt : d₁ < A.card
          · rw [hf A hA_gt, zero_mul, zero_mul]
          · have hA_lt : A.card < d₁ := by omega
            have hcard_le : S.card ≤ A.card + B.card := hEq ▸ Finset.card_union_le A B
            have hB_gt : d₂ < B.card := by omega
            rw [hg B hB_gt, mul_zero, zero_mul]
        · rw [mul_zero]
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    symm
    have hfilt_eq :
        (∑ A ∈ S.powerset,
          (if A.card = d₁ then anfCoeff f A else 0) *
          (if (S \ A).card = d₂ then anfCoeff g (S \ A) else 0)) =
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A ⊆ S ∧ A.card = d₁),
          anfCoeff f A * anfCoeff g (S \ A) := by
      have hsub : (Finset.univ.filter (fun A : Finset (Fin n) => A ⊆ S ∧ A.card = d₁)) ⊆ S.powerset := by
        intro A hA
        exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hA).2.1
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun A hA => ?_
        rcases (Finset.mem_filter.mp hA).2 with ⟨hAS, hAc⟩
        have hSA : (S \ A).card = d₂ := by
          have := Finset.card_sdiff_add_card_eq_card hAS; omega
        rw [if_pos hAc, if_pos hSA]
      · intro A hA hnot
        have hAS : A ⊆ S := Finset.mem_powerset.mp hA
        have hAc : A.card ≠ d₁ := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAS, hc⟩)
        rw [if_neg hAc, zero_mul]
    exact hfilt_eq
  · rw [if_neg hScard]
    symm
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    split_ifs with h1 h2
    · exfalso
      have := Finset.card_sdiff_add_card_eq_card hTS
      omega
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

/-- Every gate `i` of canonical depth `≤ d` (`1 ≤ d`) has Boolean ANF degree `≤ 2 ^ d`. -/
lemma circuit_evalGate_degLe_two_pow {n s : ℕ} (C : AndXorCircuit (Fin n → F2) s) :
    ∀ d : ℕ, 1 ≤ d → ∀ i : Fin s, C.gateDepth i ≤ d →
      DegLe (fun x => C.evalGate x i) (2 ^ d) := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d' ih =>
    intro _ i hdi
    have heq : (fun x => C.evalGate x i) = fun x => C.evalL x i * C.evalR x i :=
      funext fun x => C.evalGate_eq x i
    rw [heq, show 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' by rw [pow_succ]; omega]
    have h1 : 1 ≤ 2 ^ d' := Nat.one_le_pow d' 2 (by norm_num)
    have hdeg_sum : ∀ (w : Fin s → F2),
        (∀ j : Fin s, w j ≠ 0 → C.gateDepth j ≤ d') →
        DegLe (fun x => ∑ j : Fin s, w j * C.evalGate x j) (2 ^ d') := fun w hw => by
      intro S hS
      rw [anfCoeff_sum_gen]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [anfCoeff_const_mul]
      by_cases hwj : w j = 0
      · rw [hwj, zero_mul]
      · have hdj := hw j hwj
        have hdj_pos := C.gateDepth_pos j
        rw [ih (by omega) j hdj S hS, mul_zero]
    have hL : DegLe (fun x => C.evalL x i) (2 ^ d') := by
      have hfn : (fun x => C.evalL x i) =
          fun x => (C.Lx i x + ∑ j : Fin s, C.Lp i j * C.evalGate x j) + C.Lc i := rfl
      rw [hfn]
      refine degLe_add (degLe_add (degLe_mono (degLe_linearMap (C.Lx i)) h1) ?_) (degLe_const _ _)
      exact hdeg_sum (C.Lp i) fun j hlp => by have := C.gateDepth_lt_of_dep (Or.inl hlp); omega
    have hR : DegLe (fun x => C.evalR x i) (2 ^ d') := by
      have hfn : (fun x => C.evalR x i) =
          fun x => (C.Rx i x + ∑ j : Fin s, C.Rp i j * C.evalGate x j) + C.Rc i := rfl
      rw [hfn]
      refine degLe_add (degLe_add (degLe_mono (degLe_linearMap (C.Rx i)) h1) ?_) (degLe_const _ _)
      exact hdeg_sum (C.Rp i) fun j hrp => by have := C.gateDepth_lt_of_dep (Or.inr hrp); omega
    exact degLe_mul hL hR

/-- Every gate `g` of exact canonical depth `m` (`l ≤ m`) has its degree-`2^m` top form in the
`F2`-linear span of products `∏ i ∈ T, γ_i` of `2^(m - l)` distinct Layer-`l` gate top forms
(all skip edges from layers `< m - 1` vanish automatically!). -/
lemma topForm_evalGate_layer_span {n s l : ℕ} (C : AndXorCircuit (Fin n → F2) s) (hl : 1 ≤ l) :
    let γ : Fin s → SqFreePoly n F2 := fun i => topForm (2 ^ l) (fun x => C.evalGate x i)
    ∀ m : ℕ, l ≤ m → ∀ g : Fin s, C.gateDepth g = m →
      ∃ c : Finset (Fin s) → F2,
        topForm (2 ^ m) (fun x => C.evalGate x g) =
          ∑ T ∈ (C.gatesOfDepth l).powersetCard (2 ^ (m - l)),
            SqFreePoly.smulR (c T) (∏ i ∈ T, γ i) := by
  intro γ m hlm
  induction m, hlm using Nat.le_induction with
  | base =>
    intro g hg
    refine ⟨fun T => if T = {g} then 1 else 0, ?_⟩
    have hg_mem : {g} ∈ (C.gatesOfDepth l).powersetCard (2 ^ (l - l)) := by
      rw [Nat.sub_self, pow_zero, Finset.mem_powersetCard]
      exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩),
        Finset.card_singleton g⟩
    rw [Finset.sum_eq_single {g}]
    · ext S; simp [γ]
    · intro T _ hT; ext S; simp [hT]
    · intro hnot; exact absurd hg_mem hnot
  | succ m hlm ih =>
    intro g hg
    have hm1 : 1 ≤ m := le_trans hl hlm
    have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    have h1_lt : 1 < 2 ^ m := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
      omega
    -- Express `topForm (2^m) (evalL · g)` and `topForm (2^m) (evalR · g)` in layer `m`!
    have hside : ∀ (Lmap : (Fin n → F2) →ₗ[F2] F2) (w : Fin s → F2) (c0 : F2),
        (∀ j : Fin s, w j ≠ 0 → C.gateDepth j ≤ m) →
        DegLe (fun x => Lmap x + (∑ j : Fin s, w j * C.evalGate x j) + c0) (2 ^ m) ∧
        ∃ d : Finset (Fin s) → F2,
          topForm (2 ^ m) (fun x => Lmap x + (∑ j : Fin s, w j * C.evalGate x j) + c0) =
            ∑ T ∈ (C.gatesOfDepth l).powersetCard (2 ^ (m - l)),
              SqFreePoly.smulR (d T) (∏ i ∈ T, γ i) := by
      intro Lmap w c0 hw
      have hdeg : DegLe (fun x => Lmap x + (∑ j : Fin s, w j * C.evalGate x j) + c0) (2 ^ m) := by
        refine degLe_add (degLe_add (degLe_mono (degLe_linearMap Lmap) (by omega)) ?_)
          (degLe_const _ _)
        intro S hS
        rw [anfCoeff_sum_gen]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [anfCoeff_const_mul]
        by_cases hwj : w j = 0
        · rw [hwj, zero_mul]
        · rw [circuit_evalGate_degLe_two_pow C m hm1 j (hw j hwj) S hS, mul_zero]
      refine ⟨hdeg, ?_⟩
      -- Every gate of depth `< m` has `deg ≤ 2^(m-1) < 2^m`, so its `topForm (2^m)` is `0`!
      have htop_eq :
          topForm (2 ^ m) (fun x => Lmap x + (∑ j : Fin s, w j * C.evalGate x j) + c0) =
          ∑ j ∈ C.gatesOfDepth m,
            SqFreePoly.smulR (w j) (topForm (2 ^ m) (fun x => C.evalGate x j)) := by
        rw [topForm_add, topForm_add,
          topForm_eq_zero_of_degLe_lt (degLe_linearMap Lmap) h1_lt,
          topForm_eq_zero_of_degLe_lt (degLe_const c0 0) (by omega), zero_add, add_zero,
          topForm_sum]
        simp_rw [topForm_const_mul]
        symm
        refine Finset.sum_subset (Finset.subset_univ (C.gatesOfDepth m)) fun j _ hnot => ?_
        by_cases hwj : w j = 0
        · ext S; simp [hwj]
        · have hle := hw j hwj
          have hne : C.gateDepth j ≠ m := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hlt_j : C.gateDepth j < m := by omega
          have hpos_j := C.gateDepth_pos j
          have hdeg_j := circuit_evalGate_degLe_two_pow C (m - 1) (by omega) j (by omega)
          have hpow_lt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
          rw [topForm_eq_zero_of_degLe_lt hdeg_j hpow_lt]
          ext S; simp
      -- Replace each `j ∈ gatesOfDepth m` by its IH expansion and swap sums!
      have hex : ∀ j : Fin s, ∃ cj : Finset (Fin s) → F2,
          j ∈ C.gatesOfDepth m →
            topForm (2 ^ m) (fun x => C.evalGate x j) =
              ∑ T ∈ (C.gatesOfDepth l).powersetCard (2 ^ (m - l)),
                SqFreePoly.smulR (cj T) (∏ i ∈ T, γ i) := fun j => by
        by_cases hj : j ∈ C.gatesOfDepth m
        · obtain ⟨cj, hcj⟩ := ih j (Finset.mem_filter.mp hj).2
          exact ⟨cj, fun _ => hcj⟩
        · exact ⟨fun _ => 0, fun h => absurd h hj⟩
      choose cj hcj using hex
      refine ⟨fun T => ∑ j ∈ C.gatesOfDepth m, w j * cj j T, ?_⟩
      rw [htop_eq]
      ext S
      simp only [SqFreePoly.sum_coeff, SqFreePoly.smulR_coeff]
      have hcongr : ∀ j ∈ C.gatesOfDepth m,
          w j * (topForm (2 ^ m) (fun x => C.evalGate x j)).coeff S =
          ∑ T ∈ (C.gatesOfDepth l).powersetCard (2 ^ (m - l)),
            (w j * cj j T) * (∏ i ∈ T, γ i).coeff S := fun j hj => by
        rw [hcj j hj, SqFreePoly.sum_coeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by simp [mul_assoc]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => by rw [Finset.sum_mul]
    obtain ⟨hdegL, dL, hL⟩ := hside (C.Lx g) (C.Lp g) (C.Lc g) fun j hlp => by
      have := C.gateDepth_lt_of_dep (Or.inl hlp); omega
    obtain ⟨hdegR, dR, hR⟩ := hside (C.Rx g) (C.Rp g) (C.Rc g) fun j hrp => by
      have := C.gateDepth_lt_of_dep (Or.inr hrp); omega
    have htop_g : topForm (2 ^ (m + 1)) (fun x => C.evalGate x g) =
        topForm (2 ^ m) (fun x => C.evalL x g) * topForm (2 ^ m) (fun x => C.evalR x g) := by
      have heq : (fun x => C.evalGate x g) = fun x => C.evalL x g * C.evalR x g :=
        funext fun x => C.evalGate_eq x g
      rw [heq, hpow2]
      exact topForm_mul hdegL hdegR
    rw [htop_g]
    dsimp only [AndXorCircuit.evalL, AndXorCircuit.evalR]
    rw [hL, hR]
    -- Multiply the two sums: overlapping `(T₁, T₂)` vanish since `γ u * γ u = 0`!
    set Pset := (C.gatesOfDepth l).powersetCard (2 ^ (m - l))
    set Qset := (C.gatesOfDepth l).powersetCard (2 ^ (m + 1 - l))
    have hpow_sub : 2 ^ (m + 1 - l) = 2 ^ (m - l) + 2 ^ (m - l) := by
      have : m + 1 - l = (m - l) + 1 := by omega
      rw [this, pow_succ]; omega
    have hγ0 : ∀ i : Fin s, (γ i).coeff ∅ = 0 := fun i =>
      topForm_coeff_empty_of_pos (Nat.one_le_pow l 2 (by norm_num)) _
    have hprod_mul : ∀ T₁ T₂ : Finset (Fin s),
        (∏ i ∈ T₁, γ i) * (∏ i ∈ T₂, γ i) =
          if Disjoint T₁ T₂ then ∏ i ∈ T₁ ∪ T₂, γ i else 0 := by
      intro T₁ T₂
      by_cases hd : Disjoint T₁ T₂
      · rw [if_pos hd, Finset.prod_union hd]
      · rw [if_neg hd]
        rw [Finset.not_disjoint_iff] at hd
        rcases hd with ⟨u, hu1, hu2⟩
        rw [← Finset.mul_prod_erase T₁ γ hu1, ← Finset.mul_prod_erase T₂ γ hu2]
        have hsq : γ u * γ u = 0 := SqFreePoly.mul_self_eq_zero_f2 (γ u) (hγ0 u)
        calc (γ u * ∏ x ∈ T₁.erase u, γ x) * (γ u * ∏ x ∈ T₂.erase u, γ x)
            = (γ u * γ u) * ((∏ x ∈ T₁.erase u, γ x) * (∏ x ∈ T₂.erase u, γ x)) := by ring
          _ = 0 := by rw [hsq, zero_mul]
    refine ⟨fun U => ∑ T₁ ∈ Pset, ∑ T₂ ∈ Pset, if Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = U then dL T₁ * dR T₂ else 0, ?_⟩
    rw [Finset.sum_mul]
    have hexpand :
        (∑ T₁ ∈ Pset, SqFreePoly.smulR (dL T₁) (∏ i ∈ T₁, γ i) *
          ∑ T₂ ∈ Pset, SqFreePoly.smulR (dR T₂) (∏ i ∈ T₂, γ i)) =
        ∑ T₁ ∈ Pset, ∑ T₂ ∈ Pset,
          if Disjoint T₁ T₂ then SqFreePoly.smulR (dL T₁ * dR T₂) (∏ i ∈ T₁ ∪ T₂, γ i) else 0 := by
      refine Finset.sum_congr rfl fun T₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ _ => ?_
      have hsm : SqFreePoly.smulR (dL T₁) (∏ i ∈ T₁, γ i) *
          SqFreePoly.smulR (dR T₂) (∏ i ∈ T₂, γ i) =
          SqFreePoly.smulR (dL T₁ * dR T₂) ((∏ i ∈ T₁, γ i) * (∏ i ∈ T₂, γ i)) := by
        ext S; simp [SqFreePoly.mul_coeff, Finset.mul_sum, mul_assoc, mul_left_comm]
      rw [hsm, hprod_mul T₁ T₂]
      split_ifs
      · rfl
      · ext S; simp
    rw [hexpand]
    ext S
    simp only [SqFreePoly.sum_coeff, SqFreePoly.smulR_coeff, Finset.sum_mul]
    trans ∑ T₁ ∈ Pset, ∑ T₂ ∈ Pset,
        ∑ U ∈ Qset, (if Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = U then dL T₁ * dR T₂ else 0) * (∏ i ∈ U, γ i).coeff S
    · refine Finset.sum_congr rfl fun T₁ hT₁ => Finset.sum_congr rfl fun T₂ hT₂ => ?_
      by_cases hd : Disjoint T₁ T₂
      · rw [if_pos hd]
        have hU_mem : T₁ ∪ T₂ ∈ Qset := by
          rw [Finset.mem_powersetCard]
          have h1 := Finset.mem_powersetCard.mp hT₁
          have h2 := Finset.mem_powersetCard.mp hT₂
          exact ⟨Finset.union_subset h1.1 h2.1, by rw [Finset.card_union_of_disjoint hd, h1.2, h2.2, hpow_sub]⟩
        rw [Finset.sum_eq_single (T₁ ∪ T₂)]
        · simp [hd]
        · intro U _ hUne; simp [hUne.symm]
        · intro hnot; exact absurd hU_mem hnot
      · rw [if_neg hd, SqFreePoly.zero_coeff]
        symm; exact Finset.sum_eq_zero fun U _ => by simp [hd]
    · trans ∑ T₁ ∈ Pset, ∑ U ∈ Qset, ∑ T₂ ∈ Pset,
          (if Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = U then dL T₁ * dR T₂ else 0) * (∏ i ∈ U, γ i).coeff S
      · refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]

/-- **Theorem S2.2 (`char2_divided_power_multilayer_bound` — Pure Char-2 Divided-Power Miracle):**
For ANY depth-`≤ D` (`1 ≤ D`) `{∧, ⊕, 1}` Boolean circuit `C : AndXorCircuit (Fin n → F2) s`
(arbitrary fan-out, arbitrary skip edges, full `x_i^2 = x_i` Boolean cancellations, ZERO sink-gate
assumption) computing `f : (Fin n → F2) → F2`, EVERY `k : ℕ`, and EVERY layer `1 ≤ l ≤ D`:

  `SqFreePoly.divPowMod2 (topForm (2 ^ D) f) k ≠ 0 → 2 ^ (D - l) * k ≤ (C.gatesOfDepth l).card`! -/
theorem char2_divided_power_multilayer_bound {n s D k l : ℕ}
    (C : AndXorCircuit (Fin n → F2) s) {f : (Fin n → F2) → F2}
    (hD : 1 ≤ D) (hl1 : 1 ≤ l) (hlD : l ≤ D)
    (hdepth : HasDepthAtMost C D) (hcomp : ∀ x : Fin n → F2, C.eval x = f x)
    (hne : SqFreePoly.divPowMod2 (topForm (2 ^ D) f) k ≠ 0) :
    2 ^ (D - l) * k ≤ (C.gatesOfDepth l).card := by
  classical
  have hdepth_le := C.hasDepthAtMost_iff_gateDepth_le.mp hdepth
  have h1_lt : 1 < 2 ^ D := by
    have : 2 ^ 1 ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
    omega
  -- Express `topForm (2 ^ D) f` solely through depth-`D` gates (`gatesOfDepth D`)!
  have htop_f : topForm (2 ^ D) f =
      ∑ g ∈ C.gatesOfDepth D,
        SqFreePoly.smulR (C.Op g) (topForm (2 ^ D) (fun x => C.evalGate x g)) := by
    have hf_eq : f = fun x => (C.Ox x + ∑ i : Fin s, C.Op i * C.evalGate x i) + C.Oc :=
      funext fun x => (hcomp x).symm
    rw [hf_eq, topForm_add, topForm_add,
      topForm_eq_zero_of_degLe_lt (degLe_linearMap C.Ox) h1_lt,
      topForm_eq_zero_of_degLe_lt (degLe_const C.Oc 0) (by omega), zero_add, add_zero,
      topForm_sum]
    simp_rw [topForm_const_mul]
    symm
    refine Finset.sum_subset (Finset.subset_univ (C.gatesOfDepth D)) fun i _ hnot => ?_
    have hle := hdepth_le i
    have hneD : C.gateDepth i ≠ D := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hlt_i : C.gateDepth i < D := by omega
    have hpos_i := C.gateDepth_pos i
    have hdeg_i := circuit_evalGate_degLe_two_pow C (D - 1) (by omega) i (by omega)
    have hpow_lt : 2 ^ (D - 1) < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [topForm_eq_zero_of_degLe_lt hdeg_i hpow_lt]
    ext S; simp
  -- Split into `l = D` (each depth-`D` gate is a product `α_g * β_g`) vs `l < D` (`M = 2^(D-l) ≥ 2`).
  by_cases hlEq : l = D
  · subst l
    rw [Nat.sub_self, pow_zero, one_mul]
    by_contra hlt
    push Not at hlt
    -- For each `g ∈ gatesOfDepth D`, `topForm (2^D) (evalGate · g) = α_g * β_g` with `α_g ∅ = β_g ∅ = 0`.
    have hfac : ∀ g : Fin s, ∃ (α β : SqFreePoly n ℤ),
        α.coeff ∅ = 0 ∧ β.coeff ∅ = 0 ∧
        (g ∈ C.gatesOfDepth D →
          SqFreePoly.red2 (α * β) =
            SqFreePoly.smulR (C.Op g) (topForm (2 ^ D) (fun x => C.evalGate x g))) := by
      intro g
      by_cases hg : g ∈ C.gatesOfDepth D
      · have hgD : C.gateDepth g = D := (Finset.mem_filter.mp hg).2
        have hpow2 : 2 ^ D = 2 ^ (D - 1) + 2 ^ (D - 1) := by
          have : D = (D - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          omega
        have h1_le : 1 ≤ 2 ^ (D - 1) := Nat.one_le_pow (D - 1) 2 (by norm_num)
        have hside_deg : ∀ (Lmap : (Fin n → F2) →ₗ[F2] F2) (w : Fin s → F2) (c0 : F2),
            (∀ j : Fin s, w j ≠ 0 → C.gateDepth j ≤ D - 1) →
            DegLe (fun x => Lmap x + (∑ j : Fin s, w j * C.evalGate x j) + c0) (2 ^ (D - 1)) := by
          intro Lmap w c0 hw
          refine degLe_add (degLe_add (degLe_mono (degLe_linearMap Lmap) h1_le) ?_) (degLe_const _ _)
          intro S hS
          rw [anfCoeff_sum_gen]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [anfCoeff_const_mul]
          by_cases hwj : w j = 0
          · rw [hwj, zero_mul]
          · have hdj := hw j hwj
            have hdj_pos := C.gateDepth_pos j
            rw [circuit_evalGate_degLe_two_pow C (D - 1) (by omega) j hdj S hS, mul_zero]
        have hdegL : DegLe (fun x => C.evalL x g) (2 ^ (D - 1)) :=
          hside_deg (C.Lx g) (C.Lp g) (C.Lc g) fun j hlp => by
            have := C.gateDepth_lt_of_dep (Or.inl hlp); omega
        have hdegR : DegLe (fun x => C.evalR x g) (2 ^ (D - 1)) :=
          hside_deg (C.Rx g) (C.Rp g) (C.Rc g) fun j hrp => by
            have := C.gateDepth_lt_of_dep (Or.inr hrp); omega
        have htop_g : topForm (2 ^ D) (fun x => C.evalGate x g) =
            topForm (2 ^ (D - 1)) (fun x => C.evalL x g) *
            topForm (2 ^ (D - 1)) (fun x => C.evalR x g) := by
          have heq : (fun x => C.evalGate x g) = fun x => C.evalL x g * C.evalR x g :=
            funext fun x => C.evalGate_eq x g
          rw [heq, hpow2]; exact topForm_mul hdegL hdegR
        let αF : SqFreePoly n F2 :=
          SqFreePoly.smulR (C.Op g) (topForm (2 ^ (D - 1)) (fun x => C.evalL x g))
        let βF : SqFreePoly n F2 := topForm (2 ^ (D - 1)) (fun x => C.evalR x g)
        refine ⟨SqFreePoly.liftZ αF, SqFreePoly.liftZ βF, ?_, ?_, fun _ => ?_⟩
        · rw [SqFreePoly.liftZ_coeff, SqFreePoly.smulR_coeff, topForm_coeff_empty_of_pos h1_le]; simp
        · rw [SqFreePoly.liftZ_coeff, topForm_coeff_empty_of_pos h1_le]; simp
        · rw [map_mul, SqFreePoly.red2_liftZ, SqFreePoly.red2_liftZ, htop_g]
          exact (SqFreePoly.smulR_mul _ _ _).symm
      · exact ⟨0, 0, rfl, rfl, fun h => absurd h hg⟩
    choose α β hα0 hβ0 hred_ab using hfac
    let A : SqFreePoly n ℤ := ∑ g ∈ C.gatesOfDepth D, α g * β g
    have hA0 : A.coeff ∅ = 0 := by
      rw [SqFreePoly.sum_coeff]
      exact Finset.sum_eq_zero fun g _ => by simp [SqFreePoly.mul_coeff, hα0 g]
    have hAred : SqFreePoly.red2 A = topForm (2 ^ D) f := by
      rw [htop_f, map_sum]
      exact Finset.sum_congr rfl fun g hg => hred_ab g hg
    have hdp_zero : SqFreePoly.divPowMod2 (topForm (2 ^ D) f) k = 0 := by
      rw [← SqFreePoly.red2_divPowZ_eq_divPowMod2 A (topForm (2 ^ D) f) hA0 hAred k]
      rw [SqFreePoly.red2_divPowZ_sum_of_sq_vanish (C.gatesOfDepth D) (fun g => α g * β g)
        (fun g _ => by simp [SqFreePoly.mul_coeff, hα0 g])
        (fun g _ r hr => SqFreePoly.red2_divPowZ_mul_eq_zero (α g) (β g) (hα0 g) (hβ0 g) hr) k]
      rw [Finset.powersetCard_eq_empty.mpr hlt, Finset.sum_empty]
    exact hne hdp_zero
  · -- Case `1 ≤ l < D`: `M := 2 ^ (D - l) ≥ 2`!
    have hl_lt : l < D := by omega
    set M := 2 ^ (D - l)
    have hM2 : 2 ≤ M := by
      have : 2 ^ 1 ≤ 2 ^ (D - l) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    let γ : Fin s → SqFreePoly n F2 := fun i => topForm (2 ^ l) (fun x => C.evalGate x i)
    have hγ0 : ∀ i : Fin s, (γ i).coeff ∅ = 0 := fun i =>
      topForm_coeff_empty_of_pos (Nat.one_le_pow l 2 (by norm_num)) _
    -- Express `topForm (2 ^ D) f` in the `M`-fold product span of Layer-`l` top forms!
    have hex_g : ∀ g : Fin s, ∃ cg : Finset (Fin s) → F2,
        g ∈ C.gatesOfDepth D →
          topForm (2 ^ D) (fun x => C.evalGate x g) =
            ∑ T ∈ (C.gatesOfDepth l).powersetCard M,
              SqFreePoly.smulR (cg T) (∏ i ∈ T, γ i) := fun g => by
      by_cases hg : g ∈ C.gatesOfDepth D
      · obtain ⟨cg, hcg⟩ := topForm_evalGate_layer_span C hl1 D hlD g (Finset.mem_filter.mp hg).2
        exact ⟨cg, fun _ => hcg⟩
      · exact ⟨fun _ => 0, fun h => absurd h hg⟩
    choose cg hcg using hex_g
    let coeffT : Finset (Fin s) → F2 := fun T => ∑ g ∈ C.gatesOfDepth D, C.Op g * cg g T
    have htop_span : topForm (2 ^ D) f =
        ∑ T ∈ (C.gatesOfDepth l).powersetCard M,
          SqFreePoly.smulR (coeffT T) (∏ i ∈ T, γ i) := by
      rw [htop_f]
      ext S
      simp only [SqFreePoly.sum_coeff, SqFreePoly.smulR_coeff]
      have hcongr : ∀ g ∈ C.gatesOfDepth D,
          C.Op g * (topForm (2 ^ D) (fun x => C.evalGate x g)).coeff S =
          ∑ T ∈ (C.gatesOfDepth l).powersetCard M,
            (C.Op g * cg g T) * (∏ i ∈ T, γ i).coeff S := fun g hg => by
        rw [hcg g hg, SqFreePoly.sum_coeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by simp [mul_assoc]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => by rw [Finset.sum_mul]
    -- Lift each term `T ∈ powersetCard M` to `SqFreePoly n ℤ` as a product of `M ≥ 2` zero-const factors!
    let γZ : Fin s → SqFreePoly n ℤ := fun i => SqFreePoly.liftZ (γ i)
    have hγZ0 : ∀ i : Fin s, (γZ i).coeff ∅ = 0 := fun i => by simp [γZ, hγ0 i]
    have hprod_empty : ∀ (U : Finset (Fin s)), U.Nonempty → (∏ i ∈ U, γZ i).coeff ∅ = 0 := by
      intro U hU
      obtain ⟨i₀, hi₀⟩ := hU
      rw [← Finset.mul_prod_erase U γZ hi₀]
      simp [SqFreePoly.mul_coeff, hγZ0 i₀]
    let termZ : Finset (Fin s) → SqFreePoly n ℤ := fun T =>
      SqFreePoly.smulR ((coeffT T).val : ℤ) (∏ i ∈ T, γZ i)
    have htermZ0 : ∀ T ∈ (C.gatesOfDepth l).powersetCard M, (termZ T).coeff ∅ = 0 := by
      intro T hT
      have hcard : T.card = M := (Finset.mem_powersetCard.mp hT).2
      have hneT : T.Nonempty := Finset.card_pos.mp (by omega)
      simp [termZ, hprod_empty T hneT]
    have htermZ_sq : ∀ T ∈ (C.gatesOfDepth l).powersetCard M, ∀ r : ℕ, 2 ≤ r →
        SqFreePoly.red2 (SqFreePoly.divPowZ (termZ T) r) = 0 := by
      intro T hT r hr
      have hcard : T.card = M := (Finset.mem_powersetCard.mp hT).2
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hne_er : (T.erase i₀).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₀]; omega)
      have hfacT : termZ T =
          (SqFreePoly.smulR ((coeffT T).val : ℤ) (γZ i₀)) * (∏ i ∈ T.erase i₀, γZ i) := by
        dsimp only [termZ]
        rw [← Finset.mul_prod_erase T γZ hi₀, SqFreePoly.smulR_mul]
      rw [hfacT]
      exact SqFreePoly.red2_divPowZ_mul_eq_zero _ _ (by simp [hγZ0 i₀]) (hprod_empty _ hne_er) hr
    have htermZ_red : ∀ T : Finset (Fin s),
        SqFreePoly.red2 (termZ T) = SqFreePoly.smulR (coeffT T) (∏ i ∈ T, γ i) := fun T => by
      have hsm : ∀ (c : F2) (p : SqFreePoly n ℤ),
          SqFreePoly.red2 (SqFreePoly.smulR (c.val : ℤ) p) = SqFreePoly.smulR c (SqFreePoly.red2 p) := by
        intro c p; ext S; simp
      rw [hsm, map_prod]
      congr 1
      exact Finset.prod_congr rfl fun i _ => SqFreePoly.red2_liftZ (γ i)
    let A : SqFreePoly n ℤ := ∑ T ∈ (C.gatesOfDepth l).powersetCard M, termZ T
    have hA0 : A.coeff ∅ = 0 := by
      rw [SqFreePoly.sum_coeff]
      exact Finset.sum_eq_zero fun T hT => htermZ0 T hT
    have hAred : SqFreePoly.red2 A = topForm (2 ^ D) f := by
      rw [htop_span, map_sum]
      exact Finset.sum_congr rfl fun T _ => htermZ_red T
    -- Expand `divPowMod2 (topForm (2 ^ D) f) k` via `red2_divPowZ_sum_of_sq_vanish`!
    have hdp_eq : SqFreePoly.divPowMod2 (topForm (2 ^ D) f) k =
        ∑ 𝒜 ∈ ((C.gatesOfDepth l).powersetCard M).powersetCard k,
          ∏ T ∈ 𝒜, SqFreePoly.smulR (coeffT T) (∏ i ∈ T, γ i) := by
      rw [← SqFreePoly.red2_divPowZ_eq_divPowMod2 A (topForm (2 ^ D) f) hA0 hAred k]
      rw [SqFreePoly.red2_divPowZ_sum_of_sq_vanish _ termZ htermZ0 htermZ_sq k]
      refine Finset.sum_congr rfl fun 𝒜 _ => Finset.prod_congr rfl fun T _ => htermZ_red T
    -- Since the sum is nonzero, some `𝒜` of cardinality `k` has a nonzero product!
    by_contra hlt
    push Not at hlt
    apply hne
    rw [hdp_eq]
    refine Finset.sum_eq_zero fun 𝒜 h𝒜 => ?_
    rcases Finset.mem_powersetCard.mp h𝒜 with ⟨h𝒜_sub, h𝒜_card⟩
    -- If all `T ∈ 𝒜` were pairwise disjoint, `𝒜.biUnion id ⊆ gatesOfDepth l` would have card `k * M`!
    have hoverlap : ∃ T₁ ∈ 𝒜, ∃ T₂ ∈ 𝒜, T₁ ≠ T₂ ∧ ¬ Disjoint T₁ T₂ := by
      by_contra hdisj_all
      push Not at hdisj_all
      have hpw : Set.PairwiseDisjoint (↑𝒜 : Set (Finset (Fin s))) id := fun T₁ h1 T₂ h2 hne12 =>
        hdisj_all T₁ h1 T₂ h2 hne12
      have hcard_un : (𝒜.biUnion id).card = k * M := by
        rw [Finset.card_biUnion hpw]
        calc ∑ T ∈ 𝒜, T.card = ∑ _T ∈ 𝒜, M :=
              Finset.sum_congr rfl fun T hT => (Finset.mem_powersetCard.mp (h𝒜_sub hT)).2
          _ = 𝒜.card * M := by rw [Finset.sum_const, smul_eq_mul]
          _ = k * M := by rw [h𝒜_card]
      have hsub_L : 𝒜.biUnion id ⊆ C.gatesOfDepth l := by
        intro i hi
        rcases Finset.mem_biUnion.mp hi with ⟨T, hT𝒜, hiT⟩
        exact (Finset.mem_powersetCard.mp (h𝒜_sub hT𝒜)).1 hiT
      have hle_L : k * M ≤ (C.gatesOfDepth l).card := by
        rw [← hcard_un]; exact Finset.card_le_card hsub_L
      rw [mul_comm] at hle_L
      omega
    rcases hoverlap with ⟨T₁, hT₁, T₂, hT₂, hne12, hnotd⟩
    rw [Finset.not_disjoint_iff] at hnotd
    rcases hnotd with ⟨u, hu1, hu2⟩
    have hT₂_er : T₂ ∈ 𝒜.erase T₁ := Finset.mem_erase.mpr ⟨hne12.symm, hT₂⟩
    rw [← Finset.mul_prod_erase 𝒜 _ hT₁, ← Finset.mul_prod_erase (𝒜.erase T₁) _ hT₂_er]
    have hpair_zero :
        SqFreePoly.smulR (coeffT T₁) (∏ i ∈ T₁, γ i) *
        SqFreePoly.smulR (coeffT T₂) (∏ i ∈ T₂, γ i) = 0 := by
      rw [← Finset.mul_prod_erase T₁ γ hu1, ← Finset.mul_prod_erase T₂ γ hu2]
      have hsm : ∀ (c₁ c₂ : F2) (p₁ p₂ : SqFreePoly n F2),
          SqFreePoly.smulR c₁ p₁ * SqFreePoly.smulR c₂ p₂ = SqFreePoly.smulR (c₁ * c₂) (p₁ * p₂) := by
        intro c₁ c₂ p₁ p₂; ext S; simp [SqFreePoly.mul_coeff, Finset.mul_sum, mul_assoc, mul_left_comm]
      rw [hsm]
      have hsq : γ u * γ u = 0 := SqFreePoly.mul_self_eq_zero_f2 (γ u) (hγ0 u)
      have hmul0 : (γ u * ∏ i ∈ T₁.erase u, γ i) * (γ u * ∏ i ∈ T₂.erase u, γ i) = 0 := by
        calc (γ u * ∏ i ∈ T₁.erase u, γ i) * (γ u * ∏ i ∈ T₂.erase u, γ i)
            = (γ u * γ u) * ((∏ i ∈ T₁.erase u, γ i) * (∏ i ∈ T₂.erase u, γ i)) := by ring
          _ = 0 := by rw [hsq, zero_mul]
      rw [hmul0]; ext S; simp
    calc SqFreePoly.smulR (coeffT T₁) (∏ i ∈ T₁, γ i) *
          (SqFreePoly.smulR (coeffT T₂) (∏ i ∈ T₂, γ i) *
            ∏ x ∈ (𝒜.erase T₁).erase T₂, SqFreePoly.smulR (coeffT x) (∏ i ∈ x, γ i))
        = (SqFreePoly.smulR (coeffT T₁) (∏ i ∈ T₁, γ i) *
            SqFreePoly.smulR (coeffT T₂) (∏ i ∈ T₂, γ i)) *
          ∏ x ∈ (𝒜.erase T₁).erase T₂, SqFreePoly.smulR (coeffT x) (∏ i ∈ x, γ i) := by ring
      _ = 0 := by rw [hpair_zero, zero_mul]

/-- Geometric sum helper: `∑ l ∈ Icc 3 D, 2 ^ (D - l) = 2 ^ (D - 2) - 1` for all `D ≥ 2`. -/
lemma sum_two_pow_upper_layers {D : ℕ} (hD : 2 ≤ D) :
    ∑ l ∈ Finset.Icc 3 D, 2 ^ (D - l) = 2 ^ (D - 2) - 1 := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have hsplit : Finset.Icc 3 (d + 1) = insert (d + 1) (Finset.Icc 3 d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : d + 1 ∉ Finset.Icc 3 d := by simp
    rw [hsplit, Finset.sum_insert hnot, Nat.sub_self, pow_zero]
    have hshift : ∑ l ∈ Finset.Icc 3 d, 2 ^ (d + 1 - l) =
        2 * ∑ l ∈ Finset.Icc 3 d, 2 ^ (d - l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hld : l ≤ d := (Finset.mem_Icc.mp hl).2
      have hsub : d + 1 - l = (d - l) + 1 := by omega
      rw [hsub, pow_succ, mul_comm]
    rw [hshift, ih]
    have hsub2 : d + 1 - 2 = (d - 2) + 1 := by omega
    have hpow_pos : 1 ≤ 2 ^ (d - 2) := Nat.one_le_pow _ 2 (by norm_num)
    rw [hsub2, pow_succ]; omega

/-- **Upper-Layers Sum Corollary (`char2_divided_power_upper_layers_sum_bound`):**
For ANY depth-`≤ D` (`2 ≤ D`) circuit `C` computing `f : (Fin n → F2) → F2`:

  `SqFreePoly.divPowMod2 (topForm (2 ^ D) f) k ≠ 0 → (2 ^ (D - 2) - 1) * k ≤ ∑ l ∈ Icc 3 D, (C.gatesOfDepth l).card`! -/
theorem char2_divided_power_upper_layers_sum_bound {n s D k : ℕ}
    (C : AndXorCircuit (Fin n → F2) s) {f : (Fin n → F2) → F2}
    (hD : 2 ≤ D) (hdepth : HasDepthAtMost C D) (hcomp : ∀ x : Fin n → F2, C.eval x = f x)
    (hne : SqFreePoly.divPowMod2 (topForm (2 ^ D) f) k ≠ 0) :
    (2 ^ (D - 2) - 1) * k ≤ ∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card := by
  calc (2 ^ (D - 2) - 1) * k
      = (∑ l ∈ Finset.Icc 3 D, 2 ^ (D - l)) * k := by rw [sum_two_pow_upper_layers hD]
    _ = ∑ l ∈ Finset.Icc 3 D, 2 ^ (D - l) * k := Finset.sum_mul _ _ _
    _ ≤ ∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card := by
        refine Finset.sum_le_sum fun l hl => ?_
        rcases Finset.mem_Icc.mp hl with ⟨hl3, hlD⟩
        exact char2_divided_power_multilayer_bound C (by omega) (by omega) hlD hdepth hcomp hne

end DividedPowerExterior

/-! ## Section 2: Quaternary Krawtchouk Polynomials, Christoffel–Darboux Certificate, & Layer-1 `2.043 n` Breakthrough (Theorem S2.1) -/

section QuaternaryKrawtchouk

/-- Quaternary alphabet `𝔽_2 × 𝔽_2` (`|QuatSym| = 4`). -/
abbrev QuatSym := F2 × F2

/-- Quaternary Hamming weight on `Fin N → F2 × F2`. -/
def quatWt {N : ℕ} (u : Fin N → QuatSym) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => u j ≠ (0, 0))).card

/-- Quaternary Hamming distance on `Fin N → F2 × F2`. -/
def quatDist {N : ℕ} (u v : Fin N → QuatSym) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => u j ≠ v j)).card

lemma quatSym_add_self (a : QuatSym) : a + a = (0, 0) := by
  rcases a with ⟨x, y⟩
  exact Prod.ext (QuarticTraceMC.f2_add_self x) (QuarticTraceMC.f2_add_self y)

lemma quatSym_add_eq_zero_iff (a b : QuatSym) : a + b = (0, 0) ↔ a = b := by
  rcases a with ⟨x₁, y₁⟩; rcases b with ⟨x₂, y₂⟩
  fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> decide

lemma quatDist_eq_quatWt_add {N : ℕ} (u v : Fin N → QuatSym) :
    quatDist u v = quatWt (u + v) := by
  unfold quatDist quatWt
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, ne_eq,
    quatSym_add_eq_zero_iff]

lemma quatDist_self {N : ℕ} (u : Fin N → QuatSym) : quatDist u u = 0 := by
  simp [quatDist]

lemma quatWt_le {N : ℕ} (u : Fin N → QuatSym) : quatWt u ≤ N := by
  exact le_trans (Finset.card_le_univ _) (by simp)

lemma quatSym_zero_eq : (0 : QuatSym) = (0, 0) := rfl

lemma quatWt_zero {N : ℕ} : quatWt (0 : Fin N → QuatSym) = 0 := by
  simp [quatWt, quatSym_zero_eq]

lemma quatWt_eq_zero_iff {N : ℕ} (u : Fin N → QuatSym) : quatWt u = 0 ↔ u = 0 := by
  unfold quatWt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext j; by_contra hne; exact h (Finset.mem_univ j) hne
  · rintro rfl j _; simp [quatSym_zero_eq]

/-- Real sign character `(-1)^x` on `F2`. -/
def f2Sign (x : F2) : ℝ := if x = 0 then 1 else -1

lemma f2Sign_zero : f2Sign 0 = 1 := rfl

lemma f2Sign_one : f2Sign 1 = -1 := by
  unfold f2Sign; rw [if_neg (by decide)]

lemma f2Sign_add (a b : F2) : f2Sign (a + b) = f2Sign a * f2Sign b := by
  have h11 : (1 : F2) + 1 = 0 := rfl
  rcases QuarticTraceMC.f2_eq_zero_or_one a with rfl | rfl <;>
    rcases QuarticTraceMC.f2_eq_zero_or_one b with rfl | rfl
  · rw [add_zero, f2Sign_zero, mul_one]
  · rw [zero_add, f2Sign_zero, f2Sign_one, one_mul]
  · rw [add_zero, f2Sign_zero, f2Sign_one, mul_one]
  · rw [h11, f2Sign_zero, f2Sign_one]; norm_num

/-- Single-coordinate inner product and real character `χ₁ : (F2 × F2)^2 → {±1}`. -/
def quatDot1 (a b : QuatSym) : F2 := a.1 * b.1 + a.2 * b.2

def quatChi1 (a b : QuatSym) : ℝ := f2Sign (quatDot1 a b)

lemma quatChi1_add_left (a₁ a₂ b : QuatSym) :
    quatChi1 (a₁ + a₂) b = quatChi1 a₁ b * quatChi1 a₂ b := by
  unfold quatChi1 quatDot1
  have h : (a₁ + a₂).1 * b.1 + (a₁ + a₂).2 * b.2 =
      (a₁.1 * b.1 + a₁.2 * b.2) + (a₂.1 * b.1 + a₂.2 * b.2) := by
    simp only [Prod.fst_add, Prod.snd_add]; ring
  rw [h, f2Sign_add]

lemma quatChi1_add_right (a b₁ b₂ : QuatSym) :
    quatChi1 a (b₁ + b₂) = quatChi1 a b₁ * quatChi1 a b₂ := by
  unfold quatChi1 quatDot1
  have h : a.1 * (b₁ + b₂).1 + a.2 * (b₁ + b₂).2 =
      (a.1 * b₁.1 + a.2 * b₁.2) + (a.1 * b₂.1 + a.2 * b₂.2) := by
    simp only [Prod.fst_add, Prod.snd_add]; ring
  rw [h, f2Sign_add]

lemma quatChi1_zero_right (a : QuatSym) : quatChi1 a (0, 0) = 1 := by
  simp [quatChi1, quatDot1, f2Sign]

lemma sum_quatChi1_ne_zero (a : QuatSym) :
    (∑ b ∈ Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0)), quatChi1 a b) =
      if a = (0, 0) then 3 else -1 := by
  have hsum_all :
      (∑ b : QuatSym, if b ≠ (0, 0) then quatChi1 a b else 0) =
      quatChi1 a (0, 1) + quatChi1 a (1, 0) + quatChi1 a (1, 1) := by
    rw [Fintype.sum_prod_type]
    have hF2 : ∀ g : F2 → ℝ, (∑ x : F2, g x) = g 0 + g 1 := fun g => by
      have : (Finset.univ : Finset F2) = {0, 1} := by decide
      rw [this, Finset.sum_pair (by decide : (0 : F2) ≠ 1)]
    rw [hF2, hF2, hF2]
    have h01 : ((0 : F2), (1 : F2)) ≠ (0, 0) := by decide
    have h10 : ((1 : F2), (0 : F2)) ≠ (0, 0) := by decide
    have h11 : ((1 : F2), (1 : F2)) ≠ (0, 0) := by decide
    rw [if_neg (not_not.mpr rfl), if_pos h01, if_pos h10, if_pos h11, zero_add]
    ring
  rw [Finset.sum_filter, hsum_all]
  rcases a with ⟨x, y⟩
  rcases QuarticTraceMC.f2_eq_zero_or_one x with rfl | rfl <;>
    rcases QuarticTraceMC.f2_eq_zero_or_one y with rfl | rfl
  · rw [if_pos rfl]
    change f2Sign 0 + f2Sign 0 + f2Sign 0 = 3
    rw [f2Sign_zero]; norm_num
  · rw [if_neg (by decide : ((0 : F2), (1 : F2)) ≠ (0, 0))]
    change f2Sign 1 + f2Sign 0 + f2Sign 1 = -1
    rw [f2Sign_zero, f2Sign_one]; norm_num
  · rw [if_neg (by decide : ((1 : F2), (0 : F2)) ≠ (0, 0))]
    change f2Sign 0 + f2Sign 1 + f2Sign 1 = -1
    rw [f2Sign_zero, f2Sign_one]; norm_num
  · rw [if_neg (by decide : ((1 : F2), (1 : F2)) ≠ (0, 0))]
    change f2Sign 1 + f2Sign 1 + f2Sign 0 = -1
    rw [f2Sign_zero, f2Sign_one]; norm_num

/-- Real character `χ(u, v) = ∏_j χ₁(u j, v j)` on `(Fin N → F2 × F2)`. -/
def quatChi {N : ℕ} (u v : Fin N → QuatSym) : ℝ :=
  ∏ j : Fin N, quatChi1 (u j) (v j)

lemma quatChi_add_left {N : ℕ} (u₁ u₂ v : Fin N → QuatSym) :
    quatChi (u₁ + u₂) v = quatChi u₁ v * quatChi u₂ v := by
  unfold quatChi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => quatChi1_add_left (u₁ j) (u₂ j) (v j)

lemma quatChi_add_right {N : ℕ} (u v₁ v₂ : Fin N → QuatSym) :
    quatChi u (v₁ + v₂) = quatChi u v₁ * quatChi u v₂ := by
  unfold quatChi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => quatChi1_add_right (u j) (v₁ j) (v₂ j)

lemma quatChi_zero_right {N : ℕ} (u : Fin N → QuatSym) : quatChi u 0 = 1 := by
  unfold quatChi
  exact Finset.prod_eq_one fun j _ => quatChi1_zero_right (u j)

/-- Weight-`k` Hamming shell in `(Fin N → F2 × F2)`. -/
def weightShell (N k : ℕ) : Finset (Fin N → QuatSym) :=
  Finset.univ.filter (fun v => quatWt v = k)

/-- Character sum `S_k(u) = ∑_{wt₄(v) = k} χ(u, v)`. -/
def charSum (N k : ℕ) (u : Fin N → QuatSym) : ℝ :=
  ∑ v ∈ weightShell N k, quatChi u v

/-- Weight-1 basis vector `single i b` on `Fin N → QuatSym`. -/
def quatSingle {N : ℕ} (i : Fin N) (b : QuatSym) : Fin N → QuatSym :=
  fun j => if j = i then b else (0, 0)

lemma quatWt_single {N : ℕ} (i : Fin N) {b : QuatSym} (hb : b ≠ (0, 0)) :
    quatWt (quatSingle i b) = 1 := by
  unfold quatWt quatSingle
  have hfilt : Finset.univ.filter (fun j : Fin N => (if j = i then b else (0, 0)) ≠ (0, 0)) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    split_ifs with hji
    · exact ⟨fun _ => hji, fun _ => hb⟩
    · exact ⟨fun h => absurd rfl h, fun h => absurd h hji⟩
  rw [hfilt, Finset.card_singleton]

lemma quatChi_single {N : ℕ} (u : Fin N → QuatSym) (i : Fin N) (b : QuatSym) :
    quatChi u (quatSingle i b) = quatChi1 (u i) b := by
  unfold quatChi quatSingle
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji, quatChi1_zero_right]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

lemma weightShell_one_eq_image {N : ℕ} :
    weightShell N 1 =
      ((Finset.univ : Finset (Fin N)) ×ˢ
        (Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0)))).image
        (fun p => quatSingle p.1 p.2) := by
  ext e
  simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_product]
  constructor
  · intro hwt
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hwt
    have hei : e i ≠ (0, 0) := by
      have hm : i ∈ Finset.univ.filter (fun j : Fin N => e j ≠ (0, 0)) := by rw [hi]; simp
      exact (Finset.mem_filter.mp hm).2
    refine ⟨(i, e i), hei, ?_⟩
    funext j
    unfold quatSingle
    by_cases hji : j = i
    · subst hji; simp
    · simp only [hji, ↓reduceIte]
      by_contra hne
      have hm : j ∈ Finset.univ.filter (fun k : Fin N => e k ≠ (0, 0)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
      rw [hi, Finset.mem_singleton] at hm
      exact hji hm
  · rintro ⟨⟨i, b⟩, hb, rfl⟩
    exact quatWt_single i hb

lemma quatSingle_injOn {N : ℕ} :
    Set.InjOn (fun p : Fin N × QuatSym => quatSingle p.1 p.2)
      ↑((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0)))) := by
  rintro ⟨i₁, b₁⟩ h1 ⟨i₂, b₂⟩ h2 hEq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at h1 h2
  have hev1 := congrFun hEq i₁
  simp only [quatSingle, ↓reduceIte] at hev1
  have hi : i₁ = i₂ := by
    by_contra hne
    rw [if_neg hne] at hev1
    exact h1 hev1
  subst hi
  simp only [↓reduceIte] at hev1
  exact Prod.ext rfl hev1

lemma charSum_zero (N : ℕ) (u : Fin N → QuatSym) : charSum N 0 u = 1 := by
  unfold charSum weightShell
  have h0 : Finset.univ.filter (fun v : Fin N → QuatSym => quatWt v = 0) = {0} := by
    ext v; simp [quatWt_eq_zero_iff]
  rw [h0, Finset.sum_singleton, quatChi_zero_right]

lemma charSum_one (N : ℕ) (u : Fin N → QuatSym) :
    charSum N 1 u = 3 * (N : ℝ) - 4 * (quatWt u : ℝ) := by
  unfold charSum
  rw [weightShell_one_eq_image, Finset.sum_image (by
    intro p₁ hp₁ p₂ hp₂ hEq; exact quatSingle_injOn hp₁ hp₂ hEq)]
  rw [Finset.sum_product]
  have hinner : ∀ i : Fin N,
      (∑ b ∈ Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0)), quatChi u (quatSingle i b)) =
      if u i = (0, 0) then (3 : ℝ) else -1 := fun i => by
    simp_rw [quatChi_single]
    exact sum_quatChi1_ne_zero (u i)
  simp_rw [hinner]
  have hrewrite :
      (∑ i : Fin N, if u i = (0, 0) then (3 : ℝ) else -1) =
      ∑ i : Fin N, (3 - if u i ≠ (0, 0) then (4 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : u i = (0, 0)
    · simp [h]
    · simp [h]; norm_num
  rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (N : ℝ) * 3 - (quatWt u : ℝ) * 4 = 3 * (N : ℝ) - 4 * (quatWt u : ℝ)
  ring

/-- Weight change under adding a single weight-1 vector `quatSingle i b` (`b ≠ 0`). -/
lemma quatWt_add_single {N : ℕ} (w : Fin N → QuatSym) (i : Fin N) {b : QuatSym} (hb : b ≠ (0, 0)) :
    quatWt (w + quatSingle i b) =
      if w i = (0, 0) then quatWt w + 1
      else if b = w i then quatWt w - 1
      else quatWt w := by
  let S := Finset.univ.filter (fun j : Fin N => w j ≠ (0, 0))
  let T := Finset.univ.filter (fun j : Fin N => (w + quatSingle i b) j ≠ (0, 0))
  change T.card = if w i = (0, 0) then S.card + 1 else if b = w i then S.card - 1 else S.card
  have hother : ∀ j : Fin N, j ≠ i → ((w + quatSingle i b) j ≠ (0, 0) ↔ w j ≠ (0, 0)) := by
    intro j hji; simp [quatSingle, hji, quatSym_zero_eq]
  by_cases hwi : w i = (0, 0)
  · rw [if_pos hwi]
    have hTeq : T = insert i S := by
      ext j
      simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [quatSingle, hwi, hb, quatSym_zero_eq]
      · simp only [hji, false_or]; exact hother j hji
    have hiS : i ∉ S := by simp [S, hwi]
    rw [hTeq, Finset.card_insert_of_notMem hiS]
  · rw [if_neg hwi]
    by_cases hbw : b = w i
    · rw [if_pos hbw]
      have hTeq : T = S.erase i := by
        ext j
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp [quatSingle, hbw, quatSym_add_self]
        · exact ⟨fun h => ⟨hji, (hother j hji).mp h⟩, fun h => (hother j hji).mpr h.2⟩
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
      rw [hTeq, Finset.card_erase_of_mem hiS]
    · rw [if_neg hbw]
      have hTeq : T = S := by
        ext j
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hji : j = i
        · subst hji
          simp only [Pi.add_apply, quatSingle, ↓reduceIte, ne_eq, quatSym_add_eq_zero_iff]
          exact ⟨fun _ => hwi, fun _ h => hbw h.symm⟩
        · exact hother j hji
      rw [hTeq]

/-- **Exact Combinatorial 3-Term Recurrence for Quaternary Character Sums (`charSum_recurrence`):**
For every `1 ≤ k ≤ N` and `u : Fin N → QuatSym`:
  `(k + 1) S_{k+1}(u) = (3 N - 2 k - 4 wt₄(u)) S_k(u) - 3 (N - k + 1) S_{k-1}(u)`! -/
theorem charSum_recurrence (N k : ℕ) (hk1 : 1 ≤ k) (_hkN : k ≤ N) (u : Fin N → QuatSym) :
    ((k + 1 : ℕ) : ℝ) * charSum N (k + 1) u =
      (3 * (N : ℝ) - 2 * (k : ℝ) - 4 * (quatWt u : ℝ)) * charSum N k u -
      3 * ((N : ℝ) - (k : ℝ) + 1) * charSum N (k - 1) u := by
  -- Expand `S_1(u) * S_k(u) = ∑_{(e, v) ∈ W_1 × W_k} χ(u, e + v)` grouped by `w := e + v`!
  have hprod : charSum N 1 u * charSum N k u =
      ∑ w : Fin N → QuatSym,
        (((weightShell N 1).filter (fun e => quatWt (w + e) = k)).card : ℝ) * quatChi u w := by
    unfold charSum
    rw [Finset.sum_mul]
    have h1 : (∑ e ∈ weightShell N 1, quatChi u e * ∑ v ∈ weightShell N k, quatChi u v) =
        ∑ p ∈ weightShell N 1 ×ˢ weightShell N k, quatChi u (p.1 + p.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => (quatChi_add_right u e v).symm
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : (Fin N → QuatSym) × (Fin N → QuatSym) => p.1 + p.2)
      (t := (Finset.univ : Finset (Fin N → QuatSym))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hterm : ∀ p ∈ (weightShell N 1 ×ˢ weightShell N k).filter (fun p => p.1 + p.2 = w),
        quatChi u (p.1 + p.2) = quatChi u w := fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    congr 1
    norm_cast
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod_mem, hsum⟩
      rcases Finset.mem_product.mp hprod_mem with ⟨he1, hvk⟩
      refine Finset.mem_filter.mpr ⟨he1, ?_⟩
      have hwe : w + p.1 = p.2 := by
        funext j; rw [← hsum]; simp only [Pi.add_apply]
        have := quatSym_add_self (p.1 j)
        calc p.1 j + p.2 j + p.1 j = (p.1 j + p.1 j) + p.2 j := by abel
          _ = (0, 0) + p.2 j := by rw [this]
          _ = p.2 j := zero_add _
      rw [hwe]; exact (Finset.mem_filter.mp hvk).2
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hs1 := (Finset.mem_filter.mp hp₁).2
      have hs2 := (Finset.mem_filter.mp hp₂).2
      have hp2_eq : p₁.2 = p₂.2 := by
        funext j
        have h1j := congrFun hs1 j; have h2j := congrFun hs2 j
        simp only [Pi.add_apply] at h1j h2j
        rw [hEq] at h1j
        have hc : p₂.1 j + p₂.1 j = 0 := quatSym_add_self (p₂.1 j)
        calc p₁.2 j = (p₂.1 j + p₂.1 j) + p₁.2 j := by rw [hc, zero_add]
          _ = p₂.1 j + (p₂.1 j + p₁.2 j) := by abel
          _ = p₂.1 j + (p₂.1 j + p₂.2 j) := by rw [h1j, ← h2j]
          _ = (p₂.1 j + p₂.1 j) + p₂.2 j := by abel
          _ = p₂.2 j := by rw [hc, zero_add]
      exact Prod.ext hEq hp2_eq
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he1, hwt⟩
      refine ⟨(e, w + e), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩, ?_⟩, rfl⟩
      funext j; simp only [Pi.add_apply]
      have hc : e j + e j = 0 := quatSym_add_self (e j)
      calc e j + (w j + e j) = (e j + e j) + w j := by abel
        _ = w j := by rw [hc, zero_add]
  -- Count the fiber cardinality `((weightShell N 1).filter (fun e => quatWt (w + e) = k)).card`!
  have hfiber : ∀ w : Fin N → QuatSym,
      (((weightShell N 1).filter (fun e => quatWt (w + e) = k)).card : ℝ) =
      (if quatWt w = k + 1 then ((k + 1 : ℕ) : ℝ) else 0) +
      (if quatWt w = k then 2 * (k : ℝ) else 0) +
      (if quatWt w = k - 1 then 3 * ((N : ℝ) - (k : ℝ) + 1) else 0) := by
    intro w
    let P1 : Finset (Fin N × QuatSym) :=
      (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0)))
    have hcard_bij :
        ((weightShell N 1).filter (fun e => quatWt (w + e) = k)).card =
        (P1.filter (fun p => quatWt (w + quatSingle p.1 p.2) = k)).card := by
      rw [weightShell_one_eq_image, Finset.filter_image]
      exact Finset.card_image_of_injOn (quatSingle_injOn.mono (Finset.filter_subset _ _))
    rw [hcard_bij]
    have hcard_nz : (Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0))).card = 3 := by decide
    have hcard_other : ∀ a : QuatSym, a ≠ (0, 0) →
        (Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0) ∧ b ≠ a)).card = 2 := by
      rintro ⟨x, y⟩ hne; fin_cases x <;> fin_cases y <;> first | exact absurd rfl hne | decide
    let Z := Finset.univ.filter (fun i : Fin N => w i = (0, 0))
    let NZ := Finset.univ.filter (fun i : Fin N => w i ≠ (0, 0))
    have hZ_NZ : Z.card + NZ.card = N := by
      have := card_filter_add_card_filter_not (Finset.univ : Finset (Fin N)) (fun i => w i = (0, 0))
      simpa [Z, NZ] using this
    have hNZ_eq : NZ.card = quatWt w := rfl
    have hZ_eq : Z.card = N - quatWt w := by omega
    by_cases hw1 : quatWt w = k + 1
    · have hset : P1.filter (fun p => quatWt (w + quatSingle p.1 p.2) = k) =
          NZ.image (fun i => (i, w i)) := by
        ext ⟨i, b⟩
        simp only [P1, NZ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨hb, hwt⟩
          rw [quatWt_add_single w i hb] at hwt
          by_cases hwi : w i = (0, 0)
          · rw [if_pos hwi] at hwt; omega
          · rw [if_neg hwi] at hwt
            by_cases hbw : b = w i
            · exact ⟨i, hwi, Prod.ext rfl hbw.symm⟩
            · rw [if_neg hbw] at hwt; omega
        · rintro ⟨i', hi', hEq⟩
          have hi : i' = i := congrArg Prod.fst hEq
          have hb : w i' = b := congrArg Prod.snd hEq
          subst hi; subst hb
          refine ⟨hi', ?_⟩
          rw [quatWt_add_single w i' hi', if_neg hi', if_pos rfl]; omega
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hNZ_eq, hw1]
      simp [show k + 1 ≠ k - 1 by omega]
    · by_cases hw0 : quatWt w = k
      · have hset : (P1.filter (fun p => quatWt (w + quatSingle p.1 p.2) = k)).card =
            ∑ i ∈ NZ, (Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0) ∧ b ≠ w i)).card := by
          trans (NZ.sigma (fun i => Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0) ∧ b ≠ w i))).card
          · refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp1, hwt⟩
              have hb : p.2 ≠ (0, 0) := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).2).2
              rw [quatWt_add_single w p.1 hb] at hwt
              by_cases hwi : w p.1 = (0, 0)
              · rw [if_pos hwi] at hwt; omega
              · rw [if_neg hwi] at hwt
                by_cases hbw : p.2 = w p.1
                · rw [if_pos hbw] at hwt; omega
                · simp only [Finset.mem_sigma, NZ, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨hwi, hb, hbw⟩
            · intro p₁ _ p₂ _ hEq
              exact Prod.ext (congrArg Sigma.fst hEq) (by
                cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at hEq; exact eq_of_heq hEq.2)
            · intro q hq
              simp only [Finset.mem_sigma, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              refine ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1⟩⟩, ?_⟩, rfl⟩
              rw [quatWt_add_single w q.1 hq.2.1, if_neg hq.1, if_neg hq.2.2, hw0]
          · rw [Finset.card_sigma]
        rw [hset]
        have hsum2 : (∑ i ∈ NZ, (Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0) ∧ b ≠ w i)).card) =
            2 * k := by
          calc ∑ i ∈ NZ, (Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0) ∧ b ≠ w i)).card
              = ∑ _i ∈ NZ, 2 := Finset.sum_congr rfl fun i hi =>
                  hcard_other (w i) (Finset.mem_filter.mp hi).2
            _ = NZ.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
            _ = 2 * k := by rw [hNZ_eq, hw0]; ring
        rw [hsum2, hw0]
        simp [show k ≠ k - 1 by omega]
      · by_cases hwm1 : quatWt w = k - 1
        · have hset : P1.filter (fun p => quatWt (w + quatSingle p.1 p.2) = k) =
              Z ×ˢ (Finset.univ.filter (fun b : QuatSym => b ≠ (0, 0))) := by
            ext ⟨i, b⟩
            simp only [P1, Z, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hb, hwt⟩
              rw [quatWt_add_single w i hb] at hwt
              by_cases hwi : w i = (0, 0)
              · exact ⟨hwi, hb⟩
              · rw [if_neg hwi] at hwt
                by_cases hbw : b = w i
                · rw [if_pos hbw] at hwt; omega
                · rw [if_neg hbw] at hwt; omega
            · rintro ⟨hwi, hb⟩
              refine ⟨hb, ?_⟩
              rw [quatWt_add_single w i hb, if_pos hwi]; omega
          rw [hset, Finset.card_product, hZ_eq, hcard_nz, hwm1]
          simp only [show k - 1 ≠ k + 1 by omega, show k - 1 ≠ k by omega, ↓reduceIte, zero_add]
          have hsub : ((N - (k - 1) : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) + 1 := by
            have hk_le : k - 1 ≤ N := by omega
            have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub hk1, Nat.cast_one]
            rw [Nat.cast_sub hk_le, hk_sub]; ring
          push_cast; rw [hsub]; ring
        · have hemp : P1.filter (fun p => quatWt (w + quatSingle p.1 p.2) = k) = ∅ := by
            ext ⟨i, b⟩
            simp only [P1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            rintro ⟨hb, hwt⟩
            rw [quatWt_add_single w i hb] at hwt
            split_ifs at hwt <;> omega
          rw [hemp, Finset.card_empty]
          simp [hw1, hw0, hwm1]
  -- Substitute `hfiber` and `charSum_one` into `hprod`!
  rw [charSum_one] at hprod
  simp_rw [hfiber, add_mul, Finset.sum_add_distrib] at hprod
  have hS : ∀ (r : ℕ) (c : ℝ),
      (∑ w : Fin N → QuatSym, (if quatWt w = r then c else 0) * quatChi u w) =
      c * charSum N r u := fun r c => by
    have hite : ∀ w : Fin N → QuatSym,
        (if quatWt w = r then c else 0) * quatChi u w =
        if quatWt w = r then c * quatChi u w else 0 := fun w => by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    unfold charSum weightShell
    rw [Finset.mul_sum]
  rw [hS (k + 1) ((k + 1 : ℕ) : ℝ), hS k (2 * (k : ℝ)),
    hS (k - 1) (3 * ((N : ℝ) - (k : ℝ) + 1))] at hprod
  linarith

/-! ### Quaternary Krawtchouk Polynomials `krawPoly`, Exact Identities, & Christoffel–Darboux -/

/-- Exact quaternary (`q = 4`) Krawtchouk weight `w_k = K_k(0; N, 4) = 3^k * C(N, k)`. -/
def krawW (N k : ℕ) : ℝ := (3 : ℝ) ^ k * (N.choose k : ℝ)

lemma krawW_pos {N k : ℕ} (hk : k ≤ N) : 0 < krawW N k :=
  mul_pos (pow_pos (by norm_num) k) (Nat.cast_pos.mpr (Nat.choose_pos hk))

lemma krawW_ne_zero {N k : ℕ} (hk : k ≤ N) : krawW N k ≠ 0 := ne_of_gt (krawW_pos hk)

lemma krawW_succ {N k : ℕ} (hk : k < N) :
    ((k + 1 : ℕ) : ℝ) * krawW N (k + 1) = 3 * ((N : ℝ) - (k : ℝ)) * krawW N k := by
  unfold krawW
  have hch : N.choose (k + 1) * (k + 1) = N.choose k * (N - k) := by
    have := Nat.choose_succ_right_eq N k
    linarith
  have hchR : (N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (N.choose k : ℝ) * ((N : ℝ) - (k : ℝ)) := by
    have h1 : ((N.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((N.choose k * (N - k) : ℕ) : ℝ) := by
      exact_mod_cast hch
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hk)] at h1
    exact h1
  rw [pow_succ]
  calc ((k + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ k * 3 * (N.choose (k + 1) : ℝ))
      = 3 * (3 : ℝ) ^ k * ((N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
    _ = 3 * (3 : ℝ) ^ k * ((N.choose k : ℝ) * ((N : ℝ) - (k : ℝ))) := by rw [hchR]
    _ = 3 * ((N : ℝ) - (k : ℝ)) * ((3 : ℝ) ^ k * (N.choose k : ℝ)) := by ring

lemma krawW_mono {N r m : ℕ} (hrm : r ≤ m) (hm : 2 * m ≤ N) : krawW N r ≤ krawW N m := by
  induction m, hrm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hkr ih =>
    have hkN : k < N := by omega
    have hstep : krawW N k ≤ krawW N (k + 1) := by
      have hs := krawW_succ hkN
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h3 : ((k + 1 : ℕ) : ℝ) ≤ 3 * ((N : ℝ) - (k : ℝ)) := by
        have : k + 1 ≤ 3 * (N - k) := by omega
        have hR : ((k + 1 : ℕ) : ℝ) ≤ ((3 * (N - k) : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (le_of_lt hkN)] at hR
        exact hR
      have hwpos : 0 < krawW N k := krawW_pos (by omega)
      nlinarith
    exact le_trans (ih (by omega)) hstep

/-- Quaternary (`q = 4`) Krawtchouk polynomial `K_k(X; N, 4) ∈ ℝ[X]` defined by its exact 3-term
recurrence. -/
noncomputable def krawPoly (N : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (3 * (N : ℝ)) - C 4 * X
  | k + 2 =>
      C (((k + 2 : ℕ) : ℝ)⁻¹) *
        ((C (3 * (N : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) - C 4 * X) * krawPoly N (k + 1) -
         C (3 * ((N : ℝ) - (k : ℝ))) * krawPoly N k)

/-- Value of the `k`-th quaternary Krawtchouk polynomial at `x : ℝ`. -/
noncomputable def krawVal (N k : ℕ) (x : ℝ) : ℝ := (krawPoly N k).eval x

lemma continuous_krawVal (N k : ℕ) : Continuous (krawVal N k) :=
  (krawPoly N k).continuous

lemma krawVal_zero_idx (N : ℕ) (x : ℝ) : krawVal N 0 x = 1 := by
  simp [krawVal, krawPoly]

lemma krawVal_one_idx (N : ℕ) (x : ℝ) : krawVal N 1 x = 3 * (N : ℝ) - 4 * x := by
  simp [krawVal, krawPoly]

lemma krawVal_rec (N k : ℕ) (x : ℝ) :
    ((k + 2 : ℕ) : ℝ) * krawVal N (k + 2) x =
      (3 * (N : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) - 4 * x) * krawVal N (k + 1) x -
      3 * ((N : ℝ) - (k : ℝ)) * krawVal N k x := by
  unfold krawVal
  rw [krawPoly]
  simp only [eval_mul, eval_sub, eval_C, eval_X]
  have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

lemma krawVal_at_zero (N : ℕ) : ∀ k ≤ N, krawVal N k 0 = krawW N k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => simp [krawVal_zero_idx, krawW]
    | 1 =>
      rw [krawVal_one_idx, mul_zero, sub_zero, krawW, pow_one, Nat.choose_one_right]
    | k' + 2 =>
      have hrec := krawVal_rec N k' 0
      rw [ih (k' + 1) (by omega) (by omega), ih k' (by omega) (by omega), mul_zero, sub_zero] at hrec
      have hsucc1 := krawW_succ (N := N) (k := k') (by omega)
      have hsucc2 := krawW_succ (N := N) (k := k' + 1) (by omega)
      have hne : ((k' + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ hne
      rw [hrec, hsucc2]
      push_cast at hsucc1 ⊢
      linarith

lemma krawVal_eq_charSum (N : ℕ) (u : Fin N → QuatSym) :
    ∀ k ≤ N, krawVal N k (quatWt u : ℝ) = charSum N k u := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => rw [krawVal_zero_idx, charSum_zero]
    | 1 => rw [krawVal_one_idx, charSum_one]
    | k' + 2 =>
      have hrec := krawVal_rec N k' (quatWt u : ℝ)
      have hcrec := charSum_recurrence N (k' + 1) (by omega) (by omega) u
      rw [ih (k' + 1) (by omega) (by omega), ih k' (by omega) (by omega)] at hrec
      have hne : ((k' + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ hne
      rw [hrec, hcrec]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

lemma card_weightShell_eq_krawW (N k : ℕ) (hk : k ≤ N) :
    ((weightShell N k).card : ℝ) = krawW N k := by
  have h := krawVal_eq_charSum N 0 k hk
  rw [quatWt_zero, Nat.cast_zero, krawVal_at_zero N k hk] at h
  rw [h]
  unfold charSum
  have hchi : ∀ v : Fin N → QuatSym, quatChi (0 : Fin N → QuatSym) v = 1 := fun v => by
    unfold quatChi
    exact Finset.prod_eq_one fun j _ => by simp [quatChi1, quatDot1, f2Sign_zero]
  simp [hchi]

/-- **Exact Quaternary Christoffel–Darboux Identity (`christoffel_darboux`):**
For every `t < N` and all `a, x : ℝ`:
  `(a - x) * ∑_{j=0}^t K_j(a) K_j(x) / w_j = ((t+1)/(4 w_t)) * (K_{t+1}(x) K_t(a) - K_t(x) K_{t+1}(a))`! -/
theorem christoffel_darboux {N t : ℕ} (ht : t < N) (a x : ℝ) :
    (a - x) * (∑ j ∈ Finset.range (t + 1), krawVal N j a * krawVal N j x / krawW N j) =
      ((t + 1 : ℕ) : ℝ) / (4 * krawW N t) *
        (krawVal N (t + 1) x * krawVal N t a - krawVal N t x * krawVal N (t + 1) a) := by
  induction t with
  | zero =>
    rw [Finset.sum_range_one, krawVal_zero_idx, krawVal_zero_idx, krawVal_one_idx, krawVal_one_idx]
    simp only [krawW, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add]
    ring
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    have hrec_x := krawVal_rec N t x
    have hrec_a := krawVal_rec N t a
    have hw_t : krawW N t ≠ 0 := krawW_ne_zero (by omega)
    have hw_t1 : krawW N (t + 1) ≠ 0 := krawW_ne_zero (by omega)
    have hsucc := krawW_succ (N := N) (k := t) (by omega)
    -- `4 (a - x) K_{t+1}(a) K_{t+1}(x)` from subtracting `K_{t+1}(x) * hrec_a` and `K_{t+1}(a) * hrec_x`!
    have h4ax :
        4 * (a - x) * krawVal N (t + 1) a * krawVal N (t + 1) x =
        ((t + 2 : ℕ) : ℝ) *
          (krawVal N (t + 2) x * krawVal N (t + 1) a - krawVal N (t + 1) x * krawVal N (t + 2) a) -
        3 * ((N : ℝ) - (t : ℝ)) *
          (krawVal N (t + 1) x * krawVal N t a - krawVal N t x * krawVal N (t + 1) a) := by
      have hdiff := congrArg₂ (· - ·)
        (congrArg (· * krawVal N (t + 1) a) hrec_x)
        (congrArg (· * krawVal N (t + 1) x) hrec_a)
      linarith
    have hratio : 3 * ((N : ℝ) - (t : ℝ)) / (4 * krawW N (t + 1)) =
        ((t + 1 : ℕ) : ℝ) / (4 * krawW N t) := by
      field_simp [hw_t, hw_t1]
      linarith
    have hstep :
        (a - x) * (krawVal N (t + 1) a * krawVal N (t + 1) x / krawW N (t + 1)) =
        ((t + 2 : ℕ) : ℝ) / (4 * krawW N (t + 1)) *
          (krawVal N (t + 2) x * krawVal N (t + 1) a - krawVal N (t + 1) x * krawVal N (t + 2) a) -
        ((t + 1 : ℕ) : ℝ) / (4 * krawW N t) *
          (krawVal N (t + 1) x * krawVal N t a - krawVal N t x * krawVal N (t + 1) a) := by
      rw [← hratio]
      field_simp [hw_t1]
      linarith
    linarith

/-- **Delsarte Quadratic-Product Sum-of-Squares Positivity (`delsarte_pair_sum_ge`):**
For ANY 4-ary code `𝒞 : Finset (Fin N → QuatSym)` and ANY `i, j ≤ N`:
  `∑_{u, w ∈ 𝒞} K_i(dist(u, w)) * K_j(dist(u, w)) ≥ δ_{i, j} * w_i * |𝒞|^2`! -/
theorem delsarte_pair_sum_ge {N : ℕ} (𝒞 : Finset (Fin N → QuatSym))
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (if i = j then krawW N i * (𝒞.card : ℝ) ^ 2 else 0) ≤
      ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, krawVal N i (quatDist u w : ℝ) * krawVal N j (quatDist u w : ℝ) := by
  have hrewrite :
      (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, krawVal N i (quatDist u w : ℝ) * krawVal N j (quatDist u w : ℝ)) =
      ∑ v₁ ∈ weightShell N i, ∑ v₂ ∈ weightShell N j,
        (∑ u ∈ 𝒞, quatChi u (v₁ + v₂)) ^ 2 := by
    have hstep1 : ∀ u w : Fin N → QuatSym,
        krawVal N i (quatDist u w : ℝ) * krawVal N j (quatDist u w : ℝ) =
        ∑ v₁ ∈ weightShell N i, ∑ v₂ ∈ weightShell N j,
          quatChi u (v₁ + v₂) * quatChi w (v₁ + v₂) := fun u w => by
      rw [quatDist_eq_quatWt_add, krawVal_eq_charSum N (u + w) i hi,
        krawVal_eq_charSum N (u + w) j hj]
      unfold charSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [← quatChi_add_right, quatChi_add_left]
    simp_rw [hstep1]
    -- Move `u, w` inside `v₁, v₂`
    calc ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, ∑ v₁ ∈ weightShell N i, ∑ v₂ ∈ weightShell N j,
            quatChi u (v₁ + v₂) * quatChi w (v₁ + v₂)
        = ∑ u ∈ 𝒞, ∑ v₁ ∈ weightShell N i, ∑ w ∈ 𝒞, ∑ v₂ ∈ weightShell N j,
            quatChi u (v₁ + v₂) * quatChi w (v₁ + v₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v₁ ∈ weightShell N i, ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, ∑ v₂ ∈ weightShell N j,
            quatChi u (v₁ + v₂) * quatChi w (v₁ + v₂) := Finset.sum_comm
      _ = ∑ v₁ ∈ weightShell N i, ∑ u ∈ 𝒞, ∑ v₂ ∈ weightShell N j, ∑ w ∈ 𝒞,
            quatChi u (v₁ + v₂) * quatChi w (v₁ + v₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v₁ ∈ weightShell N i, ∑ v₂ ∈ weightShell N j, ∑ u ∈ 𝒞, ∑ w ∈ 𝒞,
            quatChi u (v₁ + v₂) * quatChi w (v₁ + v₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v₁ ∈ weightShell N i, ∑ v₂ ∈ weightShell N j,
            (∑ u ∈ 𝒞, quatChi u (v₁ + v₂)) ^ 2 := by
          refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hrewrite]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hdiag : ∀ v₁ ∈ weightShell N i,
        (𝒞.card : ℝ) ^ 2 ≤ ∑ v₂ ∈ weightShell N i, (∑ u ∈ 𝒞, quatChi u (v₁ + v₂)) ^ 2 := by
      intro v₁ hv₁
      have hsingle := Finset.single_le_sum (f := fun v₂ => (∑ u ∈ 𝒞, quatChi u (v₁ + v₂)) ^ 2)
        (fun _ _ => sq_nonneg _) hv₁
      have hv1_zero : v₁ + v₁ = 0 := by funext idx; exact quatSym_add_self (v₁ idx)
      rw [hv1_zero] at hsingle
      simp only [quatChi_zero_right, Finset.sum_const, nsmul_eq_mul, mul_one] at hsingle
      exact hsingle
    calc krawW N i * (𝒞.card : ℝ) ^ 2
        = ((weightShell N i).card : ℝ) * (𝒞.card : ℝ) ^ 2 := by rw [card_weightShell_eq_krawW N i hi]
      _ = ∑ _v₁ ∈ weightShell N i, (𝒞.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v₁ ∈ weightShell N i, ∑ v₂ ∈ weightShell N i, (∑ u ∈ 𝒞, quatChi u (v₁ + v₂)) ^ 2 :=
          Finset.sum_le_sum hdiag
  · rw [if_neg hij]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Explicit Christoffel–Darboux Delsarte Bound (`delsarte_cd_code_bound`):**
For ANY nonempty 4-ary code `𝒞` of length `N` and minimum distance `≥ d`, any `t < N`, and any
`a ∈ (0, d]` with `∀ j ≤ t, K_j(a) > 0`, `K_{t+1}(a) < 0`, and `K_{t+1}(a)/w_{t+1} = -K_t(a)/w_t`:

  `|𝒞| ≤ (3 (N - t) / a) * w_t`! -/
theorem delsarte_cd_code_bound {N d t : ℕ} (𝒞 : Finset (Fin N → QuatSym))
    (h𝒞 : 𝒞.Nonempty) (hdist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → d ≤ quatDist u w)
    (ht : t < N) {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ (d : ℝ))
    (hpos : ∀ j ≤ t, 0 < krawVal N j a) (hneg : krawVal N (t + 1) a < 0)
    (hbal : krawVal N (t + 1) a / krawW N (t + 1) = -(krawVal N t a / krawW N t)) :
    (𝒞.card : ℝ) ≤ (3 * ((N : ℝ) - (t : ℝ)) / a) * krawW N t := by
  let P : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (t + 1), (krawVal N j a / krawW N j) * krawVal N j x
  let Q : ℝ → ℝ := fun x => krawVal N t a * krawVal N (t + 1) x + (-krawVal N (t + 1) a) * krawVal N t x
  -- Lower bound `∑_{u, w ∈ 𝒞} P(dist) * Q(dist) ≥ (-K_t(a) * K_{t+1}(a)) * |𝒞|^2` via `delsarte_pair_sum_ge`!
  have hlb : (-krawVal N t a * krawVal N (t + 1) a) * (𝒞.card : ℝ) ^ 2 ≤
      ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, P (quatDist u w : ℝ) * Q (quatDist u w : ℝ) := by
    let coeffA : ℕ → ℝ := fun j => krawVal N j a / krawW N j
    have ha_nn : ∀ j ∈ Finset.range (t + 1), 0 ≤ coeffA j := fun j hj =>
      le_of_lt (div_pos (hpos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (krawW_pos (by have := Finset.mem_range.mp hj; omega)))
    have hb1_nn : 0 ≤ krawVal N t a := le_of_lt (hpos t le_rfl)
    have hb2_nn : 0 ≤ -krawVal N (t + 1) a := by linarith
    have hexpand :
        (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, P (quatDist u w : ℝ) * Q (quatDist u w : ℝ)) =
        (∑ j ∈ Finset.range (t + 1), coeffA j * krawVal N t a *
          (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, krawVal N j (quatDist u w : ℝ) * krawVal N (t + 1) (quatDist u w : ℝ))) +
        (∑ j ∈ Finset.range (t + 1), coeffA j * (-krawVal N (t + 1) a) *
          (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, krawVal N j (quatDist u w : ℝ) * krawVal N t (quatDist u w : ℝ))) := by
      have hterm : ∀ u w : Fin N → QuatSym,
          P (quatDist u w : ℝ) * Q (quatDist u w : ℝ) =
          (∑ j ∈ Finset.range (t + 1), coeffA j * krawVal N t a *
            (krawVal N j (quatDist u w : ℝ) * krawVal N (t + 1) (quatDist u w : ℝ))) +
          (∑ j ∈ Finset.range (t + 1), coeffA j * (-krawVal N (t + 1) a) *
            (krawVal N j (quatDist u w : ℝ) * krawVal N t (quatDist u w : ℝ))) := fun u w => by
        dsimp only [P, Q, coeffA]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · trans ∑ u ∈ 𝒞, ∑ j ∈ Finset.range (t + 1), ∑ w ∈ 𝒞,
            coeffA j * krawVal N t a * (krawVal N j (quatDist u w : ℝ) * krawVal N (t + 1) (quatDist u w : ℝ))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      · trans ∑ u ∈ 𝒞, ∑ j ∈ Finset.range (t + 1), ∑ w ∈ 𝒞,
            coeffA j * (-krawVal N (t + 1) a) * (krawVal N j (quatDist u w : ℝ) * krawVal N t (quatDist u w : ℝ))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hexpand]
    have hsum1 : 0 ≤ ∑ j ∈ Finset.range (t + 1), coeffA j * krawVal N t a *
        (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, krawVal N j (quatDist u w : ℝ) * krawVal N (t + 1) (quatDist u w : ℝ)) := by
      refine Finset.sum_nonneg fun j hj => ?_
      have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hge := delsarte_pair_sum_ge 𝒞 (i := j) (j := t + 1) (by omega) (by omega)
      rw [if_neg (by omega)] at hge
      exact mul_nonneg (mul_nonneg (ha_nn j hj) hb1_nn) hge
    have hsum2 : (-krawVal N t a * krawVal N (t + 1) a) * (𝒞.card : ℝ) ^ 2 ≤
        ∑ j ∈ Finset.range (t + 1), coeffA j * (-krawVal N (t + 1) a) *
          (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, krawVal N j (quatDist u w : ℝ) * krawVal N t (quatDist u w : ℝ)) := by
      have hsingle := Finset.single_le_sum
        (f := fun j => coeffA j * (-krawVal N (t + 1) a) *
          (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, krawVal N j (quatDist u w : ℝ) * krawVal N t (quatDist u w : ℝ)))
        (fun j hj => by
          have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hge := delsarte_pair_sum_ge 𝒞 (i := j) (j := t) (by omega) (by omega)
          have hnn : 0 ≤ ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, krawVal N j (quatDist u w : ℝ) * krawVal N t (quatDist u w : ℝ) := by
            by_cases hjt : j = t
            · rw [if_pos hjt] at hge
              exact le_trans (mul_nonneg (le_of_lt (krawW_pos (by omega))) (sq_nonneg _)) hge
            · rw [if_neg hjt] at hge; exact hge
          exact mul_nonneg (mul_nonneg (ha_nn j hj) hb2_nn) hnn)
        (Finset.mem_range.mpr (Nat.lt_succ_self t))
      have ht_ge := delsarte_pair_sum_ge 𝒞 (i := t) (j := t) (by omega) (by omega)
      rw [if_pos rfl] at ht_ge
      have hmul : coeffA t * (-krawVal N (t + 1) a) * (krawW N t * (𝒞.card : ℝ) ^ 2) ≤
          coeffA t * (-krawVal N (t + 1) a) *
            (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, krawVal N t (quatDist u w : ℝ) * krawVal N t (quatDist u w : ℝ)) :=
        mul_le_mul_of_nonneg_left ht_ge (mul_nonneg (ha_nn t (Finset.mem_range.mpr (Nat.lt_succ_self t))) hb2_nn)
      have hwt_ne : krawW N t ≠ 0 := krawW_ne_zero (by omega)
      have hsimp : coeffA t * (-krawVal N (t + 1) a) * (krawW N t * (𝒞.card : ℝ) ^ 2) =
          (-krawVal N t a * krawVal N (t + 1) a) * (𝒞.card : ℝ) ^ 2 := by
        dsimp only [coeffA]; field_simp [hwt_ne]
      linarith
    linarith
  -- Upper bound `∑_{u, w ∈ 𝒞} P(dist) * Q(dist) ≤ |𝒞| * P(0) * Q(0)` via `P(x)*Q(x) ≤ 0` for `x ≥ a`!
  have hPQ_nonpos : ∀ x : ℝ, a ≤ x → P x * Q x ≤ 0 := by
    intro x hax
    by_cases hEq : a = x
    · subst hEq
      have hQa : Q a = 0 := by dsimp only [Q]; ring
      rw [hQa, mul_zero]
    · have hcd := christoffel_darboux ht a x
      have hPeq : (a - x) * P x = ((t + 1 : ℕ) : ℝ) / (4 * krawW N t) * Q x := by
        have hPsum : P x = ∑ j ∈ Finset.range (t + 1), krawVal N j a * krawVal N j x / krawW N j :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [hPsum, hcd]
        dsimp only [Q]; ring
      have hax_neg : a - x < 0 := sub_neg.mpr (lt_of_le_of_ne hax hEq)
      have hP_formula : P x = ((t + 1 : ℕ) : ℝ) / (4 * krawW N t * (a - x)) * Q x := by
        have hne : a - x ≠ 0 := ne_of_lt hax_neg
        have hwt : krawW N t ≠ 0 := krawW_ne_zero (by omega)
        field_simp [hne, hwt] at hPeq ⊢
        linarith
      rw [hP_formula]
      have hcoeff_neg : ((t + 1 : ℕ) : ℝ) / (4 * krawW N t * (a - x)) ≤ 0 := by
        apply div_nonpos_of_nonneg_of_nonpos
        · exact Nat.cast_nonneg _
        · have hwt : 0 < krawW N t := krawW_pos (by omega)
          nlinarith
      have hsq : 0 ≤ Q x * Q x := mul_self_nonneg _
      have : ((t + 1 : ℕ) : ℝ) / (4 * krawW N t * (a - x)) * Q x * Q x =
          ((t + 1 : ℕ) : ℝ) / (4 * krawW N t * (a - x)) * (Q x * Q x) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg hcoeff_neg hsq
  have hub : (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, P (quatDist u w : ℝ) * Q (quatDist u w : ℝ)) ≤
      (𝒞.card : ℝ) * (P 0 * Q 0) := by
    calc ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, P (quatDist u w : ℝ) * Q (quatDist u w : ℝ)
        ≤ ∑ u ∈ 𝒞, P 0 * Q 0 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hsplit : (∑ w ∈ 𝒞, P (quatDist u w : ℝ) * Q (quatDist u w : ℝ)) =
              P 0 * Q 0 + ∑ w ∈ 𝒞.erase u, P (quatDist u w : ℝ) * Q (quatDist u w : ℝ) := by
            rw [← Finset.add_sum_erase 𝒞 _ hu, quatDist_self, Nat.cast_zero]
          rw [hsplit]
          have hrest : ∑ w ∈ 𝒞.erase u, P (quatDist u w : ℝ) * Q (quatDist u w : ℝ) ≤ 0 := by
            refine Finset.sum_nonpos fun w hw => ?_
            rcases Finset.mem_erase.mp hw with ⟨hne, hw𝒞⟩
            have hd_le : (d : ℝ) ≤ (quatDist u w : ℝ) := by exact_mod_cast hdist u hu w hw𝒞 hne.symm
            exact hPQ_nonpos _ (le_trans ha_le hd_le)
          linarith
      _ = (𝒞.card : ℝ) * (P 0 * Q 0) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Evaluate `P 0 * Q 0` using `christoffel_darboux` at `x = 0` and the balance `hbal`!
  have hP0 : a * P 0 = ((t + 1 : ℕ) : ℝ) / (4 * krawW N t) * Q 0 := by
    have hcd := christoffel_darboux ht a 0
    have hPsum : P 0 = ∑ j ∈ Finset.range (t + 1), krawVal N j a * krawVal N j 0 / krawW N j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [sub_zero] at hcd
    rw [hPsum, hcd]
    dsimp only [Q]; ring
  have hQ0 : Q 0 = 2 * krawVal N t a * krawW N (t + 1) := by
    dsimp only [Q]
    rw [krawVal_at_zero N (t + 1) (by omega), krawVal_at_zero N t (by omega)]
    have hwt_ne : krawW N t ≠ 0 := krawW_ne_zero (by omega)
    have hwt1_ne : krawW N (t + 1) ≠ 0 := krawW_ne_zero (by omega)
    have hcross : krawVal N (t + 1) a * krawW N t = -(krawVal N t a * krawW N (t + 1)) := by
      field_simp [hwt_ne, hwt1_ne] at hbal
      linarith
    linarith
  have hneg_prod : -krawVal N t a * krawVal N (t + 1) a =
      (krawVal N t a) ^ 2 * krawW N (t + 1) / krawW N t := by
    have hwt_ne : krawW N t ≠ 0 := krawW_ne_zero (by omega)
    have hwt1_ne : krawW N (t + 1) ≠ 0 := krawW_ne_zero (by omega)
    field_simp [hwt_ne, hwt1_ne] at hbal ⊢
    linear_combination -krawVal N t a * hbal
  have hC_pos : (0 : ℝ) < (𝒞.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h𝒞)
  have hKt_pos : 0 < krawVal N t a := hpos t le_rfl
  have hwt_pos : 0 < krawW N t := krawW_pos (by omega)
  have hwt1_pos : 0 < krawW N (t + 1) := krawW_pos (by omega)
  have hsucc := krawW_succ ht
  have hcomb : (-krawVal N t a * krawVal N (t + 1) a) * (𝒞.card : ℝ) ≤ P 0 * Q 0 := by
    have h1 : (-krawVal N t a * krawVal N (t + 1) a) * (𝒞.card : ℝ) ^ 2 ≤ (𝒞.card : ℝ) * (P 0 * Q 0) :=
      le_trans hlb hub
    nlinarith
  have hPQ0_val : a * (P 0 * Q 0) =
      ((t + 1 : ℕ) : ℝ) * (krawVal N t a) ^ 2 * (krawW N (t + 1)) ^ 2 / krawW N t := by
    have hwt_ne : krawW N t ≠ 0 := ne_of_gt hwt_pos
    calc a * (P 0 * Q 0) = (a * P 0) * Q 0 := by ring
      _ = (((t + 1 : ℕ) : ℝ) / (4 * krawW N t) * Q 0) * Q 0 := by rw [hP0]
      _ = ((t + 1 : ℕ) : ℝ) / (4 * krawW N t) * (2 * krawVal N t a * krawW N (t + 1)) ^ 2 := by
          rw [hQ0]; ring
      _ = ((t + 1 : ℕ) : ℝ) * (krawVal N t a) ^ 2 * (krawW N (t + 1)) ^ 2 / krawW N t := by
          field_simp [hwt_ne]; ring
  -- Cancel `a * (K_t(a))^2 * w_{t+1} / w_t > 0`!
  have hscale_pos : 0 < a * ((krawVal N t a) ^ 2 * krawW N (t + 1) / krawW N t) :=
    mul_pos ha_pos (div_pos (mul_pos (sq_pos_of_pos hKt_pos) hwt1_pos) hwt_pos)
  have hfinal_mul :
      (a * ((krawVal N t a) ^ 2 * krawW N (t + 1) / krawW N t)) * (𝒞.card : ℝ) ≤
      (a * ((krawVal N t a) ^ 2 * krawW N (t + 1) / krawW N t)) *
        ((3 * ((N : ℝ) - (t : ℝ)) / a) * krawW N t) := by
    have hlhs :
        (a * ((krawVal N t a) ^ 2 * krawW N (t + 1) / krawW N t)) * (𝒞.card : ℝ) =
        a * ((-krawVal N t a * krawVal N (t + 1) a) * (𝒞.card : ℝ)) := by
      rw [hneg_prod]; ring
    have hrhs :
        (a * ((krawVal N t a) ^ 2 * krawW N (t + 1) / krawW N t)) *
          ((3 * ((N : ℝ) - (t : ℝ)) / a) * krawW N t) =
        a * (P 0 * Q 0) := by
      rw [hPQ0_val]
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have hwt_ne : krawW N t ≠ 0 := ne_of_gt hwt_pos
      field_simp [ha_ne, hwt_ne]
      nlinarith [hsucc]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hcomb (le_of_lt ha_pos)
  exact le_of_mul_le_mul_left hfinal_mul hscale_pos

/-! ### Completing-the-Square Jacobi Rayleigh Bound & Finite-`N` MRRW1 Theorem -/

/-- Off-diagonal symmetric tridiagonal weight `c_j = (3 (N - j) / 4) * w_j = ((j + 1) / 4) * w_{j+1}`. -/
noncomputable def krawC (N j : ℕ) : ℝ := 3 * ((N : ℝ) - (j : ℝ)) / 4 * krawW N j

lemma krawC_pos {N j : ℕ} (hj : j < N) : 0 < krawC N j := by
  unfold krawC
  have hsub : (0 : ℝ) < (N : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hj
    linarith
  exact mul_pos (div_pos (mul_pos (by norm_num) hsub) (by norm_num)) (krawW_pos (by omega))

lemma krawC_eq_succ {N j : ℕ} (hj : j < N) :
    krawC N j = ((j + 1 : ℕ) : ℝ) / 4 * krawW N (j + 1) := by
  unfold krawC
  have hs := krawW_succ hj
  linarith

/-- Symmetric tridiagonal shifted Jacobi quadratic form `Q_x(u) = u^T (T_m - x I) u` (in the
`w_j`-weighted basis — zero square roots!). -/
noncomputable def jacobiQuad (N m : ℕ) (x : ℝ) (u : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range m, krawW N j * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) * (u j) ^ 2) -
  2 * ∑ j ∈ Finset.range (m - 1), krawC N j * u j * u (j + 1)

/-- **5-Line Completing-the-Square Positivity (`jacobiQuad_pos_of_all_pos`):**
If `K_0(x), ..., K_m(x)` are ALL strictly positive at `x` (`1 ≤ m ≤ N`), then `jacobiQuad N m x u > 0`
for EVERY nonzero vector `u` on `{0, ..., m - 1}`! -/
theorem jacobiQuad_pos_of_all_pos {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    {x : ℝ} (hpos : ∀ j ≤ m, 0 < krawVal N j x)
    {u : ℕ → ℝ} (hunz : ∃ j < m, u j ≠ 0) :
    0 < jacobiQuad N m x u := by
  let p : ℕ → ℝ := fun j => krawVal N j x / krawW N j
  have hp_pos : ∀ j ≤ m, 0 < p j := fun j hj =>
    div_pos (hpos j hj) (krawW_pos (by omega))
  -- Exact weighted recurrence: `w_j * ((3N - 2j)/4 - x) * p_j = c_j * p_{j+1} + c_{j-1} * p_{j-1}`!
  have hrec0 : krawW N 0 * ((3 * (N : ℝ) - 2 * (0 : ℝ)) / 4 - x) * p 0 = krawC N 0 * p 1 := by
    dsimp only [p]
    rw [krawVal_zero_idx, krawVal_one_idx, krawC_eq_succ (by omega : 0 < N)]
    have hw1 : krawW N 1 ≠ 0 := krawW_ne_zero (by omega)
    have hw0 : krawW N 0 = 1 := by simp [krawW]
    rw [hw0]; field_simp [hw1]; ring
  have hrec_succ : ∀ j : ℕ, j + 1 < m →
      krawW N (j + 1) * ((3 * (N : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) / 4 - x) * p (j + 1) =
        krawC N (j + 1) * p (j + 2) + krawC N j * p j := by
    intro j hj
    dsimp only [p]
    have hrec := krawVal_rec N j x
    have hw0 : krawW N j ≠ 0 := krawW_ne_zero (by omega)
    have hw1 : krawW N (j + 1) ≠ 0 := krawW_ne_zero (by omega)
    have hw2 : krawW N (j + 2) ≠ 0 := krawW_ne_zero (by omega)
    rw [krawC_eq_succ (by omega : j + 1 < N)]
    unfold krawC
    field_simp [hw0, hw1, hw2]
    linarith
  -- Completing-the-square telescoping identity!
  have hsq_id :
      jacobiQuad N m x u =
      krawC N (m - 1) * (p m / p (m - 1)) * (u (m - 1)) ^ 2 +
      ∑ j ∈ Finset.range (m - 1),
        krawC N j / (p j * p (j + 1)) * (p (j + 1) * u j - p j * u (j + 1)) ^ 2 := by
    unfold jacobiQuad
    -- Rewrite each diagonal term `w_j * ((3N - 2j)/4 - x) * u_j^2` using `hrec0` / `hrec_succ`!
    have hdiag_split :
        (∑ j ∈ Finset.range m, krawW N j * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) * (u j) ^ 2) =
        (∑ j ∈ Finset.range m, krawC N j * (p (j + 1) / p j) * (u j) ^ 2) +
        (∑ j ∈ Finset.range (m - 1), krawC N j * (p j / p (j + 1)) * (u (j + 1)) ^ 2) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Finset.sum_range_succ']
      conv_rhs => arg 1; rw [hm_eq, Finset.sum_range_succ']
      have h0_eq :
          krawW N 0 * ((3 * (N : ℝ) - 2 * ((0 : ℕ) : ℝ)) / 4 - x) * (u 0) ^ 2 =
          krawC N 0 * (p 1 / p 0) * (u 0) ^ 2 := by
        have hp0 : p 0 ≠ 0 := ne_of_gt (hp_pos 0 (by omega))
        field_simp [hp0]
        simp only [Nat.cast_zero] at hrec0 ⊢
        nlinarith [hrec0]
      have hsucc_eq : ∀ j ∈ Finset.range (m - 1),
          krawW N (j + 1) * ((3 * (N : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) / 4 - x) * (u (j + 1)) ^ 2 =
          krawC N (j + 1) * (p (j + 2) / p (j + 1)) * (u (j + 1)) ^ 2 +
          krawC N j * (p j / p (j + 1)) * (u (j + 1)) ^ 2 := fun j hj => by
        have hjlt : j + 1 < m := by have := Finset.mem_range.mp hj; omega
        have hp1 : p (j + 1) ≠ 0 := ne_of_gt (hp_pos (j + 1) (by omega))
        have hr := hrec_succ j hjlt
        field_simp [hp1]
        nlinarith [hr]
      rw [h0_eq, Finset.sum_congr rfl hsucc_eq, Finset.sum_add_distrib]
      ring
    rw [hdiag_split]
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => arg 1; arg 1; rw [hm_eq, Finset.sum_range_succ]
    have hcombine :
        (∑ j ∈ Finset.range (m - 1), krawC N j * (p (j + 1) / p j) * (u j) ^ 2) +
        (∑ j ∈ Finset.range (m - 1), krawC N j * (p j / p (j + 1)) * (u (j + 1)) ^ 2) -
        2 * (∑ j ∈ Finset.range (m - 1), krawC N j * u j * u (j + 1)) =
        ∑ j ∈ Finset.range (m - 1),
          krawC N j / (p j * p (j + 1)) * (p (j + 1) * u j - p j * u (j + 1)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < m - 1 := Finset.mem_range.mp hj
      have hpj : p j ≠ 0 := ne_of_gt (hp_pos j (by omega))
      have hpj1 : p (j + 1) ≠ 0 := ne_of_gt (hp_pos (j + 1) (by omega))
      field_simp [hpj, hpj1]
      ring
    rw [← hm_eq]
    linarith
  rw [hsq_id]
  have hterm_last_nn : 0 ≤ krawC N (m - 1) * (p m / p (m - 1)) * (u (m - 1)) ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt (krawC_pos (by omega)))
      (le_of_lt (div_pos (hp_pos m le_rfl) (hp_pos (m - 1) (by omega))))) (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (m - 1),
      krawC N j / (p j * p (j + 1)) * (p (j + 1) * u j - p j * u (j + 1)) ^ 2 :=
    Finset.sum_nonneg fun j hj => by
      have hjlt : j < m - 1 := Finset.mem_range.mp hj
      exact mul_nonneg (le_of_lt (div_pos (krawC_pos (by omega))
        (mul_pos (hp_pos j (by omega)) (hp_pos (j + 1) (by omega))))) (sq_nonneg _)
  have htot_nn : 0 ≤ krawC N (m - 1) * (p m / p (m - 1)) * (u (m - 1)) ^ 2 +
      ∑ j ∈ Finset.range (m - 1),
        krawC N j / (p j * p (j + 1)) * (p (j + 1) * u j - p j * u (j + 1)) ^ 2 :=
    add_nonneg hterm_last_nn hsum_nn
  refine lt_of_le_of_ne htot_nn fun hzero => ?_
  have hzero' := hzero.symm
  have hlast0 : krawC N (m - 1) * (p m / p (m - 1)) * (u (m - 1)) ^ 2 = 0 := by linarith
  have hsum0 : (∑ j ∈ Finset.range (m - 1),
      krawC N j / (p j * p (j + 1)) * (p (j + 1) * u j - p j * u (j + 1)) ^ 2) = 0 := by linarith
  have hum1 : u (m - 1) = 0 := by
    have hcpos : 0 < krawC N (m - 1) * (p m / p (m - 1)) :=
      mul_pos (krawC_pos (by omega)) (div_pos (hp_pos m le_rfl) (hp_pos (m - 1) (by omega)))
    have hsq0 : (u (m - 1)) ^ 2 = 0 := (mul_eq_zero.mp hlast0).resolve_left (ne_of_gt hcpos)
    exact sq_eq_zero_iff.mp hsq0
  have hdiff0 : ∀ j < m - 1, p (j + 1) * u j - p j * u (j + 1) = 0 := by
    intro j hj
    have heach := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => by
      have hilt : i < m - 1 := Finset.mem_range.mp hi
      exact mul_nonneg (le_of_lt (div_pos (krawC_pos (by omega))
        (mul_pos (hp_pos i (by omega)) (hp_pos (i + 1) (by omega))))) (sq_nonneg _)).mp hsum0 j
      (Finset.mem_range.mpr hj)
    have hcpos : 0 < krawC N j / (p j * p (j + 1)) :=
      div_pos (krawC_pos (by omega)) (mul_pos (hp_pos j (by omega)) (hp_pos (j + 1) (by omega)))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heach).resolve_left (ne_of_gt hcpos))
  -- Downward induction proves `u j = 0` for all `j < m`, contradicting `hunz`!
  have hall0 : ∀ d : ℕ, d < m → u (m - 1 - d) = 0 := by
    intro d
    induction d with
    | zero => intro _; simpa using hum1
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hj : m - 1 - (d + 1) < m - 1 := by omega
      have hrel := hdiff0 (m - 1 - (d + 1)) hj
      have hidx : m - 1 - (d + 1) + 1 = m - 1 - d := by omega
      rw [hidx, hprev, mul_zero, sub_zero] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left (ne_of_gt (hp_pos (m - 1 - d) (by omega)))
  rcases hunz with ⟨j, hjm, hune⟩
  have hj_eq : m - 1 - (m - 1 - j) = j := by omega
  exact hune (hj_eq ▸ hall0 (m - 1 - j) (by omega))

/-- **5-Line Positivity on `[0, 1/2]` (`krawVal_pos_on_zero_half`):**
For every `N ≥ 2`, `y ∈ [0, 1/2]`, and every `k` with `2 * k ≤ N`, `K_k(y; N, 4) > 0`! -/
lemma krawVal_pos_on_zero_half {N : ℕ} (hN : 2 ≤ N) {y : ℝ} (hy1 : y ≤ 1 / 2) :
    ∀ k : ℕ, 2 * k ≤ N → 0 < krawVal N k y := by
  let p : ℕ → ℝ := fun k => krawVal N k y / krawW N k
  have hstrong : ∀ k : ℕ, 2 * k ≤ N → 0 < p k ∧ (1 ≤ k → p (k - 1) ≤ 2 * p k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun h => by omega⟩
      dsimp only [p]; rw [krawVal_zero_idx]; exact div_pos one_pos (krawW_pos (Nat.zero_le N))
    | succ k ih =>
      intro hk
      cases k with
      | zero =>
        refine ⟨?_, fun _ => ?_⟩
        · dsimp only [p]
          rw [krawVal_one_idx]
          have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          exact div_pos (by linarith) (krawW_pos (by omega))
        · dsimp only [p]
          rw [Nat.sub_self, krawVal_zero_idx, krawVal_one_idx]
          have hw0 : krawW N 0 = 1 := by simp [krawW]
          have hw1 : krawW N 1 = 3 * (N : ℝ) := by simp [krawW]
          rw [hw0, hw1, div_one]
          have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have h3N : (0 : ℝ) < 3 * (N : ℝ) := by linarith
          rw [← mul_div_assoc, le_div_iff₀ h3N]
          linarith
      | succ k' =>
        obtain ⟨hpk_pos, hratio⟩ := ih (by omega)
        have hratio' : p k' ≤ 2 * p (k' + 1) := hratio (by omega)
        -- Normalized recurrence: `3 (N - (k'+1)) p_{k'+2} = (3 N - 2(k'+1) - 4 y) p_{k'+1} - (k'+1) p_{k'}`!
        have hrec_p :
            3 * ((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) * p (k' + 2) =
            (3 * (N : ℝ) - 2 * ((k' + 1 : ℕ) : ℝ) - 4 * y) * p (k' + 1) -
            ((k' + 1 : ℕ) : ℝ) * p k' := by
          dsimp only [p]
          have hrec := krawVal_rec N k' y
          have hw0 : krawW N k' ≠ 0 := krawW_ne_zero (by omega)
          have hw1 : krawW N (k' + 1) ≠ 0 := krawW_ne_zero (by omega)
          have hw2 : krawW N (k' + 2) ≠ 0 := krawW_ne_zero (by omega)
          have hs1 := krawW_succ (N := N) (k := k') (by omega)
          have hs2 := krawW_succ (N := N) (k := k' + 1) (by omega)
          field_simp [hw0, hw1, hw2]
          -- Multiply by `w_{k'} * w_{k'+1} * w_{k'+2}`:
          have h1 : 3 * ((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) * krawW N (k' + 1) =
              ((k' + 2 : ℕ) : ℝ) * krawW N (k' + 2) := hs2.symm
          have h2 : ((k' + 1 : ℕ) : ℝ) * krawW N (k' + 1) =
              3 * ((N : ℝ) - (k' : ℝ)) * krawW N k' := hs1
          have hgoal :
              (3 * ((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) * krawW N (k' + 1)) * krawVal N (k' + 2) y * krawW N k' =
              ((3 * (N : ℝ) - 2 * ((k' + 1 : ℕ) : ℝ) - 4 * y) * krawVal N (k' + 1) y * krawW N k' -
                ((k' + 1 : ℕ) : ℝ) * krawW N (k' + 1) * krawVal N k' y) * krawW N (k' + 2) := by
            rw [h1, h2]
            linear_combination krawW N (k' + 2) * krawW N k' * hrec
          nlinarith [hgoal]
        have hNk_pos : (0 : ℝ) < (N : ℝ) - ((k' + 1 : ℕ) : ℝ) := by
          have : k' + 1 < N := by omega
          have hlt : ((k' + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr this
          linarith
        have hcoeff_ge : (3 / 2 : ℝ) * ((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) ≤
            3 * (N : ℝ) - 4 * ((k' + 1 : ℕ) : ℝ) - 4 * y := by
          have h2k : (2 : ℝ) * ((k' + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
          push_cast at h2k ⊢
          linarith
        have hstep_ge : (3 / 2 : ℝ) * ((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) * p (k' + 1) ≤
            3 * ((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) * p (k' + 2) := by
          rw [hrec_p]
          have hk1_nn : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith [hratio', hcoeff_ge, hpk_pos]
        have hp2_ge : p (k' + 1) ≤ 2 * p (k' + 2) := by nlinarith [hstep_ge, hNk_pos]
        refine ⟨by linarith, fun _ => by simpa using hp2_ge⟩
  intro k hk
  have hpk := (hstrong k hk).1
  have hw := krawW_pos (N := N) (k := k) (by omega)
  dsimp only [p] at hpk
  exact (div_pos_iff_of_pos_right hw).mp hpk

/-- **Master Finite-`N` Quaternary Delsarte–Christoffel–Darboux–Rayleigh Theorem (`quaternary_code_mrrw1_finite_bound`):**
For ANY nonempty 4-ary code `𝒞 : Finset (Fin N → QuatSym)` of length `N` and minimum distance `≥ d`
(`1 ≤ d ≤ N`), ANY `1 ≤ m` with `2 * (m + 1) ≤ N`, and ANY nonzero vector `u : ℕ → ℝ` on
`{0, ..., m - 1}` satisfying `jacobiQuad N m (d : ℝ) u ≤ 0`:

  `(𝒞.card : ℝ) ≤ 6 * (N : ℝ) * krawW N m`! -/
theorem quaternary_code_mrrw1_finite_bound {N d m : ℕ}
    (𝒞 : Finset (Fin N → QuatSym)) (h𝒞 : 𝒞.Nonempty)
    (hdist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → d ≤ quatDist u w)
    (hm1 : 1 ≤ m) (hmN : 2 * (m + 1) ≤ N)
    {u : ℕ → ℝ} (hunz : ∃ j < m, u j ≠ 0) (hquad : jacobiQuad N m (d : ℝ) u ≤ 0) :
    (𝒞.card : ℝ) ≤ 6 * (N : ℝ) * krawW N m := by
  classical
  -- Step 1: Some `j ≤ m` satisfies `K_j(d) ≤ 0`; take the LEAST `r` with a nonpositive point on `[0, d]`!
  have hex_r : ∃ r : ℕ, r ≤ m ∧ ∃ y ∈ Set.Icc (0 : ℝ) (d : ℝ), krawVal N r y ≤ 0 := by
    by_contra hall
    push Not at hall
    have hpos_d : ∀ j ≤ m, 0 < krawVal N j (d : ℝ) := fun j hj =>
      hall j hj (d : ℝ) ⟨Nat.cast_nonneg d, le_rfl⟩
    have hgt := jacobiQuad_pos_of_all_pos hm1 (by omega) hpos_d hunz
    linarith
  let P_nat : ℕ → Prop := fun r => ∃ y ∈ Set.Icc (0 : ℝ) (d : ℝ), krawVal N r y ≤ 0
  have hexP : ∃ r : ℕ, P_nat r := by rcases hex_r with ⟨r, _, hr⟩; exact ⟨r, hr⟩
  let r := Nat.find hexP
  have hr_spec : P_nat r := Nat.find_spec hexP
  have hr_le_m : r ≤ m := by
    rcases hex_r with ⟨r₀, hr₀_le, hr₀_P⟩
    exact le_trans (Nat.find_min' hexP hr₀_P) hr₀_le
  have hr_min : ∀ j < r, ∀ y ∈ Set.Icc (0 : ℝ) (d : ℝ), 0 < krawVal N j y := by
    intro j hj y hy
    by_contra hle
    push Not at hle
    exact Nat.find_min hexP hj ⟨y, hy, hle⟩
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rcases hr_spec with ⟨y, _, hy⟩
    rw [hr0, krawVal_zero_idx] at hy
    linarith
  -- Step 2: Let `x_r` be the FIRST root of `K_r` in `[0, d]`!
  let S : Set ℝ := { y : ℝ | y ∈ Set.Icc (0 : ℝ) (d : ℝ) ∧ krawVal N r y ≤ 0 }
  have hS_ne : S.Nonempty := by rcases hr_spec with ⟨y, hy1, hy2⟩; exact ⟨y, hy1, hy2⟩
  have hS_bdd : BddBelow S := ⟨0, fun y hy => hy.1.1⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (continuous_krawVal N r) continuous_const)
  let x_r : ℝ := sInf S
  have hxr_mem : x_r ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hxr_le_d : x_r ≤ (d : ℝ) := hxr_mem.1.2
  have hxr_nonneg : 0 ≤ x_r := hxr_mem.1.1
  have hxr_le0 : krawVal N r x_r ≤ 0 := hxr_mem.2
  have hxr_pos : 0 < x_r := by
    refine lt_of_le_of_ne hxr_nonneg fun h0 => ?_
    rw [← h0, krawVal_at_zero N r (by omega)] at hxr_le0
    linarith [krawW_pos (N := N) (k := r) (by omega)]
  have hxr_eq0 : krawVal N r x_r = 0 := by
    refine le_antisymm hxr_le0 ?_
    by_contra hlt
    push Not at hlt
    -- By continuity, some `y ∈ (0, x_r)` has `krawVal N r y < 0`, contradicting `x_r = sInf S`!
    have hopen : IsOpen { y : ℝ | krawVal N r y < 0 } :=
      isOpen_lt (continuous_krawVal N r) continuous_const
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen x_r hlt
    let y := max 0 (x_r - ε / 2)
    have hy_lt : y < x_r := max_lt hxr_pos (by linarith)
    have hy_dist : dist y x_r < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : x_r - ε / 2 ≤ y := le_max_right _ _
      linarith
    have hy_neg : krawVal N r y < 0 := hball hy_dist
    have hy_mem : y ∈ S := ⟨⟨le_max_left _ _, le_trans (le_of_lt hy_lt) hxr_le_d⟩, le_of_lt hy_neg⟩
    have hinf_le : x_r ≤ y := csInf_le hS_bdd hy_mem
    linarith
  have hKr_pos_lt : ∀ y : ℝ, 0 ≤ y → y < x_r → 0 < krawVal N r y := by
    intro y hy0 hy_lt
    by_contra hle
    push Not at hle
    have hyS : y ∈ S := ⟨⟨hy0, le_trans (le_of_lt hy_lt) hxr_le_d⟩, hle⟩
    have hinf_le : x_r ≤ y := csInf_le hS_bdd hyS
    linarith
  -- Step 3: 3-term recurrence at `x_r` forces `K_{r+1}(x_r) < 0`!
  have hKr1_neg : krawVal N (r + 1) x_r < 0 := by
    have hrec := krawVal_rec N (r - 1) x_r
    have hr1 : r - 1 + 1 = r := by omega
    have hr2 : r - 1 + 2 = r + 1 := by omega
    rw [hr1, hr2, hxr_eq0, mul_zero, zero_sub] at hrec
    have hprev_pos : 0 < krawVal N (r - 1) x_r :=
      hr_min (r - 1) (by omega) x_r ⟨hxr_nonneg, hxr_le_d⟩
    have hN_gt : (0 : ℝ) < (N : ℝ) - ((r - 1 : ℕ) : ℝ) := by
      have : r - 1 < N := by omega
      have hlt : ((r - 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr this
      linarith
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  -- Step 4: IVT on `H(y) = K_{r+1}(y)/w_{r+1} + K_r(y)/w_r` over `[0, x_r]` gives balanced `a ∈ (1/2, x_r)`!
  let H : ℝ → ℝ := fun y => krawVal N (r + 1) y / krawW N (r + 1) + krawVal N r y / krawW N r
  have hH_cont : ContinuousOn H (Set.Icc 0 x_r) :=
    (((continuous_krawVal N (r + 1)).div_const _).add ((continuous_krawVal N r).div_const _)).continuousOn
  have hH0 : H 0 = 2 := by
    dsimp only [H]
    rw [krawVal_at_zero N (r + 1) (by omega), krawVal_at_zero N r (by omega),
      div_self (krawW_ne_zero (by omega)), div_self (krawW_ne_zero (by omega))]
    norm_num
  have hHxr : H x_r < 0 := by
    dsimp only [H]
    rw [hxr_eq0, zero_div, add_zero]
    exact div_neg_of_neg_of_pos hKr1_neg (krawW_pos (by omega))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (H x_r) (H 0) := ⟨le_of_lt hHxr, by linarith⟩
  obtain ⟨a, ⟨ha0, ha_le_xr⟩, hHa⟩ := intermediate_value_Icc' (le_of_lt hxr_pos) hH_cont h0_mem
  have ha_lt_xr : a < x_r := lt_of_le_of_ne ha_le_xr fun hEq => by rw [hEq] at hHa; linarith
  have ha_gt_half : (1 / 2 : ℝ) < a := by
    by_contra hle
    push Not at hle
    have hp1 := krawVal_pos_on_zero_half (N := N) (by omega) hle (r + 1) (by omega)
    have hp0 := krawVal_pos_on_zero_half (N := N) (by omega) hle r (by omega)
    have hHpos : 0 < H a :=
      add_pos (div_pos hp1 (krawW_pos (by omega))) (div_pos hp0 (krawW_pos (by omega)))
    linarith
  have hbal : krawVal N (r + 1) a / krawW N (r + 1) = -(krawVal N r a / krawW N r) := by
    dsimp only [H] at hHa; linarith
  have hpos_a : ∀ j ≤ r, 0 < krawVal N j a := fun j hj => by
    by_cases hjr : j = r
    · subst hjr; exact hKr_pos_lt a ha0 ha_lt_xr
    · exact hr_min j (by omega) a ⟨ha0, le_trans ha_le_xr hxr_le_d⟩
  have hneg_a : krawVal N (r + 1) a < 0 := by
    have hdiv_neg : krawVal N (r + 1) a / krawW N (r + 1) < 0 := by
      rw [hbal]; exact neg_lt_zero.mpr (div_pos (hpos_a r le_rfl) (krawW_pos (by omega)))
    exact (div_neg_iff.mp hdiv_neg).resolve_left (fun h => by linarith [krawW_pos (N := N) (k := r + 1) (by omega)]) |>.1
  -- Step 5: Apply `delsarte_cd_code_bound` at `(r, a)` and use `1/2 < a` and `w_r ≤ w_m`!
  have hcd_lb := delsarte_cd_code_bound 𝒞 h𝒞 hdist (by omega) (by linarith)
    (le_trans ha_le_xr hxr_le_d) hpos_a hneg_a hbal
  have hratio_le : 3 * ((N : ℝ) - (r : ℝ)) / a ≤ 6 * (N : ℝ) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < a)]
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hw_mono : krawW N r ≤ krawW N m := krawW_mono hr_le_m (by omega)
  calc (𝒞.card : ℝ) ≤ (3 * ((N : ℝ) - (r : ℝ)) / a) * krawW N r := hcd_lb
    _ ≤ (6 * (N : ℝ)) * krawW N r :=
        mul_le_mul_of_nonneg_right hratio_le (le_of_lt (krawW_pos (by omega)))
    _ ≤ (6 * (N : ℝ)) * krawW N m :=
        mul_le_mul_of_nonneg_left hw_mono (by positivity)

/-! ### Explicit Flat-Window Rayleigh Bound & Exact Rational `190/93` (`> 2.043`) Certificate -/

lemma sqrt_sub_ge_sub_div_sqrt {A B : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B) (hBA : B ≤ A) :
    Real.sqrt A - B / Real.sqrt A ≤ Real.sqrt (A - B) := by
  by_cases hneg : Real.sqrt A - B / Real.sqrt A ≤ 0
  · exact le_trans hneg (Real.sqrt_nonneg _)
  · push Not at hneg
    have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (le_of_lt hA)
    have hsA_ne : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
    have hsq_le : (Real.sqrt A - B / Real.sqrt A) ^ 2 ≤ A - B := by
      have hid : (Real.sqrt A - B / Real.sqrt A) ^ 2 = A - 2 * B + B ^ 2 / A := by
        field_simp [hsA_ne]
        rw [Real.sq_sqrt (le_of_lt hA)]
        ring
      rw [hid]
      have hB2 : B ^ 2 / A ≤ B := by
        rw [div_le_iff₀ hA]; nlinarith
      linarith
    have hsq_eq : Real.sqrt ((Real.sqrt A - B / Real.sqrt A) ^ 2) = Real.sqrt A - B / Real.sqrt A :=
      Real.sqrt_sq (le_of_lt hneg)
    rw [← hsq_eq]
    exact Real.sqrt_le_sqrt hsq_le

/-- Explicit flat-window Rayleigh vector `u_j = 1 / √(w_j)` on `[m - L, m - 1]`. -/
lemma flat_window_jacobiQuad_le {N m L : ℕ} (hL1 : 1 ≤ L) (hLm : L ≤ m)
    (h2m : 2 * m ≤ N) (h52 : 3 * N ≤ 52 * m) (x : ℝ) :
    let u : ℕ → ℝ := fun j => if m - L ≤ j ∧ j < m then (Real.sqrt (krawW N j))⁻¹ else 0
    (∃ j < m, u j ≠ 0) ∧
    jacobiQuad N m x u ≤
      (L : ℝ) * ((3 * (N : ℝ) - 2 * (m : ℝ) - 2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ)))) / 4 -
        x + 4 * (L : ℝ) + (N : ℝ) / (2 * (L : ℝ))) := by
  intro u
  have hm1 : 1 ≤ m := le_trans hL1 hLm
  have hN2 : 2 ≤ N := by omega
  refine ⟨⟨m - 1, by omega, ?_⟩, ?_⟩
  · dsimp only [u]
    rw [if_pos ⟨by omega, by omega⟩]
    exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (krawW_pos (by omega))))
  · unfold jacobiQuad
    -- 1. Evaluate diagonal sum over `[m - L, m - 1]`:
    have hdiag_le :
        (∑ j ∈ Finset.range m, krawW N j * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) * (u j) ^ 2) ≤
        (L : ℝ) * ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) := by
      have hterm : ∀ j ∈ Finset.range m,
          krawW N j * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) * (u j) ^ 2 ≤
          if m - L ≤ j then ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) else 0 := by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        by_cases hjL : m - L ≤ j
        · rw [if_pos hjL]
          dsimp only [u]
          rw [if_pos ⟨hjL, hjm⟩, inv_pow, Real.sq_sqrt (le_of_lt (krawW_pos (by omega)))]
          have hwne : krawW N j ≠ 0 := krawW_ne_zero (by omega)
          have hcancel : krawW N j * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) * (krawW N j)⁻¹ =
              (3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x := by field_simp [hwne]
          rw [hcancel]
          have hsub : (m : ℝ) - (L : ℝ) ≤ (j : ℝ) := by
            have : m - L ≤ j := hjL
            have hR : ((m - L : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr this
            rwa [Nat.cast_sub hLm] at hR
          linarith
        · rw [if_neg hjL]; dsimp only [u]; rw [if_neg (fun h => hjL h.1)]; simp
      calc ∑ j ∈ Finset.range m, krawW N j * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) * (u j) ^ 2
          ≤ ∑ j ∈ Finset.range m,
              if m - L ≤ j then ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) else 0 :=
            Finset.sum_le_sum hterm
        _ = ((Finset.range m).filter (fun j => m - L ≤ j)).card *
              ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = (L : ℝ) * ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) := by
            congr 1
            have hcard : ((Finset.range m).filter (fun j => m - L ≤ j)).card = L := by
              have hEq : (Finset.range m).filter (fun j => m - L ≤ j) = Finset.Ico (m - L) m := by
                ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
              rw [hEq, Nat.card_Ico]; omega
            exact_mod_cast hcard
    -- 2. Lower-bound off-diagonal sum over `[m - L, m - 2]`:
    have hoff_ge :
        ((L : ℝ) - 1) / 2 * Real.sqrt (3 * ((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ))) ≤
        2 * ∑ j ∈ Finset.range (m - 1), krawC N j * u j * u (j + 1) := by
      have hterm : ∀ j ∈ Finset.range (m - 1),
          (if m - L ≤ j then Real.sqrt (3 * ((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ))) / 4 else 0) ≤
          krawC N j * u j * u (j + 1) := by
        intro j hj
        have hjm1 : j < m - 1 := Finset.mem_range.mp hj
        by_cases hjL : m - L ≤ j
        · rw [if_pos hjL]
          dsimp only [u]
          rw [if_pos ⟨hjL, by omega⟩, if_pos ⟨by omega, by omega⟩]
          -- `krawC N j / √(w_j * w_{j+1}) = √(3 (j+1) (N - j)) / 4`!
          have hc_eq : krawC N j * (Real.sqrt (krawW N j))⁻¹ * (Real.sqrt (krawW N (j + 1)))⁻¹ =
              Real.sqrt (3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 4 := by
            have hw0 : 0 < krawW N j := krawW_pos (by omega)
            have hw1 : 0 < krawW N (j + 1) := krawW_pos (by omega)
            have hs0 : 0 < Real.sqrt (krawW N j) := Real.sqrt_pos.mpr hw0
            have hs1 : 0 < Real.sqrt (krawW N (j + 1)) := Real.sqrt_pos.mpr hw1
            have hc_pos : 0 < krawC N j := krawC_pos (by omega)
            have hlhs_nn : 0 ≤ krawC N j * (Real.sqrt (krawW N j))⁻¹ * (Real.sqrt (krawW N (j + 1)))⁻¹ :=
              by positivity
            have hrhs_nn : 0 ≤ Real.sqrt (3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 4 :=
              by positivity
            have hsq_eq :
                (krawC N j * (Real.sqrt (krawW N j))⁻¹ * (Real.sqrt (krawW N (j + 1)))⁻¹) ^ 2 =
                (Real.sqrt (3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 4) ^ 2 := by
              have hrad_nn : 0 ≤ 3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ)) := by
                have : j ≤ N := by omega
                have hle : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr this
                have hj1 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg (j + 1)
                nlinarith
              rw [mul_pow, mul_pow, inv_pow, inv_pow, div_pow,
                Real.sq_sqrt (le_of_lt hw0), Real.sq_sqrt (le_of_lt hw1), Real.sq_sqrt hrad_nn]
              have h1 : krawC N j = 3 * ((N : ℝ) - (j : ℝ)) / 4 * krawW N j := rfl
              have h2 := krawC_eq_succ (N := N) (j := j) (by omega)
              have hw0_ne : krawW N j ≠ 0 := ne_of_gt hw0
              have hw1_ne : krawW N (j + 1) ≠ 0 := ne_of_gt hw1
              calc (krawC N j) ^ 2 * (krawW N j)⁻¹ * (krawW N (j + 1))⁻¹
                  = (krawC N j * krawC N j) / (krawW N j * krawW N (j + 1)) := by
                    field_simp [hw0_ne, hw1_ne]
                _ = ((3 * ((N : ℝ) - (j : ℝ)) / 4 * krawW N j) *
                      (((j + 1 : ℕ) : ℝ) / 4 * krawW N (j + 1))) /
                    (krawW N j * krawW N (j + 1)) := by rw [← h1, ← h2]
                _ = 3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ)) / 4 ^ 2 := by
                    field_simp [hw0_ne, hw1_ne]
            nlinarith [sq_nonneg (krawC N j * (Real.sqrt (krawW N j))⁻¹ * (Real.sqrt (krawW N (j + 1)))⁻¹ -
              Real.sqrt (3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 4)]
          rw [hc_eq]
          apply div_le_div_of_nonneg_right _ (by norm_num)
          apply Real.sqrt_le_sqrt
          have h1 : (m : ℝ) - (L : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
            have : m - L ≤ j + 1 := by omega
            have hR : ((m - L : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
            rwa [Nat.cast_sub hLm] at hR
          have h2 : (N : ℝ) - (m : ℝ) ≤ (N : ℝ) - (j : ℝ) := by
            have : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
            linarith
          have hml_nn : (0 : ℝ) ≤ (m : ℝ) - (L : ℝ) := by
            have : (L : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hLm; linarith
          have hNm_nn : (0 : ℝ) ≤ (N : ℝ) - (m : ℝ) := by
            have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega); linarith
          nlinarith
        · rw [if_neg hjL]; dsimp only [u]; rw [if_neg (fun h => hjL h.1)]; simp
      have hsum_ge := Finset.sum_le_sum hterm
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum_ge
      have hcard : ((Finset.range (m - 1)).filter (fun j => m - L ≤ j)).card = L - 1 := by
        have hEq : (Finset.range (m - 1)).filter (fun j => m - L ≤ j) = Finset.Ico (m - L) (m - 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hEq, Nat.card_Ico]; omega
      rw [hcard, Nat.cast_sub hL1, Nat.cast_one] at hsum_ge
      linarith
    -- 3. Compare `√(3(m - L)(N - m))` with `√(3 m (N - m)) - 7 L`!
    set A : ℝ := 3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))
    set B : ℝ := 3 * (L : ℝ) * ((N : ℝ) - (m : ℝ))
    have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega); linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    have hBA : B ≤ A := by
      dsimp only [A, B]
      have : (L : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hLm
      nlinarith
    have hAB_eq : A - B = 3 * ((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ)) := by dsimp only [A, B]; ring
    have hsqrt_drop : Real.sqrt A - 7 * (L : ℝ) ≤ Real.sqrt (3 * ((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ))) := by
      rw [← hAB_eq]
      have h1 := sqrt_sub_ge_sub_div_sqrt hA_pos hB0 hBA
      have hB_div : B / Real.sqrt A ≤ 7 * (L : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hA_pos)]
        have hsq : B ^ 2 ≤ (7 * (L : ℝ)) ^ 2 * A := by
          dsimp only [A, B]
          have h52R : 3 * (N : ℝ) ≤ 52 * (m : ℝ) := by exact_mod_cast h52
          have h3Nm : 3 * ((N : ℝ) - (m : ℝ)) ≤ 49 * (m : ℝ) := by linarith
          nlinarith [sq_nonneg (L : ℝ), sq_nonneg ((N : ℝ) - (m : ℝ))]
        have h7_nn : 0 ≤ 7 * (L : ℝ) * Real.sqrt A := by positivity
        have hsq2 : (7 * (L : ℝ) * Real.sqrt A) ^ 2 = (7 * (L : ℝ)) ^ 2 * A := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hA_pos)]
        nlinarith [sq_nonneg (7 * (L : ℝ) * Real.sqrt A - B)]
      linarith
    have hsqrtA_le_N : Real.sqrt A ≤ (N : ℝ) := by
      have hA_le : A ≤ (N : ℝ) ^ 2 := by
        dsimp only [A]
        have hmN_le : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith [sq_nonneg ((N : ℝ) - 2 * (m : ℝ))]
      calc Real.sqrt A ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hA_le
        _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have hL1_nn : (0 : ℝ) ≤ (L : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      linarith
    have hoff_final :
        ((L : ℝ) - 1) / 2 * (Real.sqrt A - 7 * (L : ℝ)) ≤
        2 * ∑ j ∈ Finset.range (m - 1), krawC N j * u j * u (j + 1) :=
      le_trans (mul_le_mul_of_nonneg_left hsqrt_drop (by linarith)) hoff_ge
    -- Combine `hdiag_le`, `hoff_final`, and `hsqrtA_le_N`!
    have hkey :
        (L : ℝ) * ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) -
          ((L : ℝ) - 1) / 2 * (Real.sqrt A - 7 * (L : ℝ)) ≤
        (L : ℝ) * ((3 * (N : ℝ) - 2 * (m : ℝ) - 2 * Real.sqrt A) / 4 -
          x + 4 * (L : ℝ) + (N : ℝ) / (2 * (L : ℝ))) := by
      have hcancel : (L : ℝ) * ((N : ℝ) / (2 * (L : ℝ))) = (N : ℝ) / 2 := by
        field_simp [ne_of_gt hL_pos]
      have hexp :
          (L : ℝ) * ((3 * (N : ℝ) - 2 * (m : ℝ) - 2 * Real.sqrt A) / 4 -
            x + 4 * (L : ℝ) + (N : ℝ) / (2 * (L : ℝ))) -
          ((L : ℝ) * ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) -
            ((L : ℝ) - 1) / 2 * (Real.sqrt A - 7 * (L : ℝ))) =
          ((N : ℝ) - Real.sqrt A) / 2 + 7 * (L : ℝ) / 2 := by
        have h1 : (L : ℝ) * ((3 * (N : ℝ) - 2 * (m : ℝ) - 2 * Real.sqrt A) / 4 -
            x + 4 * (L : ℝ) + (N : ℝ) / (2 * (L : ℝ))) =
            (L : ℝ) * ((3 * (N : ℝ) - 2 * (m : ℝ) - 2 * Real.sqrt A) / 4 - x + 4 * (L : ℝ)) +
            (L : ℝ) * ((N : ℝ) / (2 * (L : ℝ))) := by ring
        rw [h1, hcancel]; ring
      linarith [hsqrtA_le_N, hL_pos]
    linarith

/-- **Exact Rational Binomial-Chernoff Certificate (`krawW_chernoff_152`):**
For `m = (11 * N + 151) / 152` (`m ≤ N`), `w_m = 3^m C(N, m) ≤ 39 * (358 / 255)^N`!
Zero `Real.log`, zero Stirling — pure binomial theorem + one `norm_num` power check! -/
lemma krawW_chernoff_152 {N : ℕ} (hN : 1 ≤ N) :
    let m := (11 * N + 151) / 152
    krawW N m ≤ 39 * ((358 : ℝ) / 255) ^ N := by
  intro m
  have hm_le_N : m ≤ N := by dsimp only [m]; omega
  have h152m : 152 * m ≤ 11 * N + 151 := by dsimp only [m]; omega
  -- Apply `(1 + 3 * p)^N = ∑ C(N, j) * (3 * p)^j ≥ 3^m C(N, m) * p^m` at `p = 11 / 423`!
  let p : ℝ := (11 : ℝ) / 423
  have hp_pos : 0 < p := by positivity
  have hbinom : krawW N m * p ^ m ≤ (1 + 3 * p) ^ N := by
    have hterm : krawW N m * p ^ m = (3 * p) ^ m * (1 : ℝ) ^ (N - m) * (N.choose m : ℝ) := by
      unfold krawW; rw [one_pow, mul_one, mul_pow]; ring
    rw [hterm, add_comm 1 (3 * p), add_pow]
    exact Finset.single_le_sum
      (f := fun j => (3 * p) ^ j * (1 : ℝ) ^ (N - j) * (N.choose j : ℝ))
      (fun j _ => by positivity)
      (Finset.mem_range.mpr (by omega))
  have h1p : 1 + 3 * p = (152 : ℝ) / 141 := by dsimp only [p]; norm_num
  have hbound1 : krawW N m ≤ ((152 : ℝ) / 141) ^ N * ((423 : ℝ) / 11) ^ m := by
    rw [h1p] at hbinom
    have hpinv : p⁻¹ = (423 : ℝ) / 11 := by dsimp only [p]; norm_num
    calc krawW N m = (krawW N m * p ^ m) * (p⁻¹) ^ m := by
          rw [inv_pow]; field_simp [ne_of_gt (pow_pos hp_pos m)]
      _ ≤ ((152 : ℝ) / 141) ^ N * (p⁻¹) ^ m :=
          mul_le_mul_of_nonneg_right hbinom (by positivity)
      _ = ((152 : ℝ) / 141) ^ N * ((423 : ℝ) / 11) ^ m := by rw [hpinv]
  -- Raise to the 152-nd power so all exponents are natural numbers!
  have hcert152 : ((152 : ℝ) / 141) ^ 152 * ((423 : ℝ) / 11) ^ 11 ≤ ((358 : ℝ) / 255) ^ 152 := by
    norm_num
  have hcert39 : ((423 : ℝ) / 11) ^ 151 ≤ (39 : ℝ) ^ 152 := by
    have h1 : ((423 : ℝ) / 11) ≤ 39 := by norm_num
    calc ((423 : ℝ) / 11) ^ 151 ≤ (39 : ℝ) ^ 151 := pow_le_pow_left₀ (by norm_num) h1 151
      _ ≤ (39 : ℝ) ^ 152 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow152 : (krawW N m) ^ 152 ≤ (39 * ((358 : ℝ) / 255) ^ N) ^ 152 := by
    calc (krawW N m) ^ 152
        ≤ (((152 : ℝ) / 141) ^ N * ((423 : ℝ) / 11) ^ m) ^ 152 :=
          pow_le_pow_left₀ (le_of_lt (krawW_pos hm_le_N)) hbound1 152
      _ = ((152 : ℝ) / 141) ^ (152 * N) * ((423 : ℝ) / 11) ^ (152 * m) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 152, mul_comm m 152]
      _ ≤ ((152 : ℝ) / 141) ^ (152 * N) * ((423 : ℝ) / 11) ^ (11 * N + 151) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) h152m) (by positivity)
      _ = ((423 : ℝ) / 11) ^ 151 *
            (((152 : ℝ) / 141) ^ 152 * ((423 : ℝ) / 11) ^ 11) ^ N := by
          rw [pow_add, mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ (39 : ℝ) ^ 152 * (((358 : ℝ) / 255) ^ 152) ^ N :=
          mul_le_mul hcert39 (pow_le_pow_left₀ (by positivity) hcert152 N)
            (by positivity) (by positivity)
      _ = (39 * ((358 : ℝ) / 255) ^ N) ^ 152 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 152 N]
  by_contra hgt
  push Not at hgt
  have hstrict : (39 * ((358 : ℝ) / 255) ^ N) ^ 152 < (krawW N m) ^ 152 :=
    pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
  linarith

lemma nat_log2_le_five_sqrt (N : ℕ) : Nat.log 2 N ≤ 5 * Nat.sqrt N := by
  by_cases hN2 : N < 2
  · interval_cases N <;> simp
  · have hN_ge2 : 2 ≤ N := by omega
    set r := Nat.sqrt N
    have hr1 : 1 ≤ r := Nat.le_sqrt.mpr (by omega)
    have hlt_sq : N < (r + 1) * (r + 1) := Nat.lt_succ_sqrt N
    have hsq_le_pow : ∀ t : ℕ, 1 ≤ t → (t + 1) * (t + 1) ≤ 2 ^ (5 * t) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ t ht ih =>
        have h4 : (t + 1 + 1) * (t + 1 + 1) ≤ 4 * ((t + 1) * (t + 1)) := by nlinarith
        have hpow : 2 ^ (5 * (t + 1)) = 32 * 2 ^ (5 * t) := by
          rw [show 5 * (t + 1) = 5 * t + 5 by ring, pow_add]; ring
        rw [hpow]
        nlinarith
    have hlt_pow : N < 2 ^ (5 * r) := lt_of_lt_of_le hlt_sq (hsq_le_pow r hr1)
    exact le_of_lt (Nat.log_lt_of_lt_pow (by omega) hlt_pow)

/-- **Exact Quaternary Aaltonen MRRW1 Code Bound (`quaternary_code_190_93_bound`):**
For ANY 4-ary code `𝒞 : Finset (Fin N → QuatSym)` of size `2 ^ n` and minimum distance `≥ n - k + 1`
(`k ≤ n`):

  `190 * n ≤ 93 * N + 190 * k + 1900 * Nat.sqrt n + 58000`

(`N ≥ (190 / 93) n - O(k + √n) > 2.043 n - O(k + √n)` — strictly breaking `2n`!). -/
theorem quaternary_code_190_93_bound {N n k : ℕ}
    (𝒞 : Finset (Fin N → QuatSym))
    (hk : k ≤ n) (hcard : 𝒞.card = 2 ^ n)
    (hdist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → n - k + 1 ≤ quatDist u w) :
    190 * n ≤ 93 * N + 190 * k + 1900 * Nat.sqrt n + 58000 := by
  -- Case 1: `N ≥ 3 * n` is trivial since `93 * N ≥ 279 * n ≥ 190 * n`!
  by_cases hN_big : 3 * n ≤ N
  · omega
  -- Case 2: `N < 300`: since `n ≥ 1` gives two distinct codewords of distance `≤ N`, `n - k + 1 ≤ N`!
  by_cases hN_small : N < 300
  · by_cases hn0 : n = 0
    · omega
    · have hcard2 : 2 ≤ 𝒞.card := by
        rw [hcard]
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < 𝒞.card)
      have hd_le : quatDist u w ≤ N := by
        rw [quatDist_eq_quatWt_add]; exact quatWt_le _
      have hd_ge := hdist u hu w hw hne
      omega
  -- Case 3: `300 ≤ N < 3 * n`!
  have hN300 : 300 ≤ N := by omega
  have hN_lt3n : N < 3 * n := by omega
  have hsqrtN_le : Nat.sqrt N ≤ 2 * Nat.sqrt n + 1 := by
    have hlt : N < (2 * Nat.sqrt n + 2) ^ 2 := by
      have hn_lt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      rw [sq]; nlinarith
    have := Nat.sqrt_lt'.mpr hlt
    omega
  by_contra hlt_goal
  push Not at hlt_goal
  set d := n - k + 1
  set m := (11 * N + 151) / 152
  set L := Nat.sqrt N + 1
  have hm_ge : 11 * N ≤ 152 * m := by dsimp only [m]; omega
  have hm_le : 152 * m ≤ 11 * N + 151 := by dsimp only [m]; omega
  have h2m1 : 2 * (m + 1) ≤ N := by omega
  have h52m : 3 * N ≤ 52 * m := by omega
  have hL_le_m : L ≤ m := by
    -- `√N + 1 ≤ (11 N + 151) / 152` for all `N ≥ 300` (since `152 (√N + 1) ≤ 11 N + 151` ↔ `152 √N + 1 ≤ 11 N`)!
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hr17 : 17 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    have h152 : 152 * Nat.sqrt N + 1 ≤ 11 * N := by nlinarith
    dsimp only [L, m]; omega
  -- Verify `g_4(m / N) ≤ 93 / 190`!
  have hg4_le :
      (3 * (N : ℝ) - 2 * (m : ℝ) - 2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ)))) / 4 ≤
      (93 : ℝ) / 190 * (N : ℝ) := by
    -- Monotonicity on `[11/152, 1/2]`: `3 m (N - m) ≥ 3 * (11/152 N) * (141/152 N)`!
    have hm_geR : (11 : ℝ) / 152 * (N : ℝ) ≤ (m : ℝ) := by
      have : (11 : ℝ) * (N : ℝ) ≤ 152 * (m : ℝ) := by exact_mod_cast hm_ge
      linarith
    have hm_le_half : (m : ℝ) ≤ (N : ℝ) / 2 := by
      have : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * m ≤ N by omega)
      linarith
    have hprod_ge : 3 * ((11 : ℝ) / 152 * (N : ℝ)) * ((141 : ℝ) / 152 * (N : ℝ)) ≤
        3 * (m : ℝ) * ((N : ℝ) - (m : ℝ)) := by
      have hdiff : (m : ℝ) * ((N : ℝ) - (m : ℝ)) - ((11 : ℝ) / 152 * (N : ℝ)) * ((141 : ℝ) / 152 * (N : ℝ)) =
          ((m : ℝ) - (11 : ℝ) / 152 * (N : ℝ)) * ((141 : ℝ) / 152 * (N : ℝ) - (m : ℝ)) := by ring
      have h1 : 0 ≤ (m : ℝ) - (11 : ℝ) / 152 * (N : ℝ) := by linarith
      have h2 : 0 ≤ (141 : ℝ) / 152 * (N : ℝ) - (m : ℝ) := by linarith
      nlinarith
    have hcert_g4 : ((3 : ℝ) - 2 * (11 / 152) - 4 * (93 / 190)) ^ 2 ≤
        12 * (11 / 152 : ℝ) * (141 / 152 : ℝ) := by norm_num
    have hsqrt_ge : ((3 : ℝ) - 2 * (11 / 152) - 4 * (93 / 190)) * (N : ℝ) ≤
        2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by
      have hsq_le : (((3 : ℝ) - 2 * (11 / 152) - 4 * (93 / 190)) * (N : ℝ)) ^ 2 ≤
          4 * (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        calc (((3 : ℝ) - 2 * (11 / 152) - 4 * (93 / 190)) * (N : ℝ)) ^ 2
            = ((3 : ℝ) - 2 * (11 / 152) - 4 * (93 / 190)) ^ 2 * (N : ℝ) ^ 2 := by ring
          _ ≤ (12 * (11 / 152 : ℝ) * (141 / 152 : ℝ)) * (N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hcert_g4 (sq_nonneg _)
          _ = 4 * (3 * ((11 : ℝ) / 152 * (N : ℝ)) * ((141 : ℝ) / 152 * (N : ℝ))) := by ring
          _ ≤ 4 * (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by linarith
      have hrhs_nn : 0 ≤ 2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by positivity
      have hrhs_sq : (2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ)))) ^ 2 =
          4 * (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by
        rw [mul_pow, Real.sq_sqrt (by
          have : (m : ℝ) ≤ (N : ℝ) := by linarith
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith)]
        norm_num
      nlinarith [sq_nonneg (2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) -
        ((3 : ℝ) - 2 * (11 / 152) - 4 * (93 / 190)) * (N : ℝ))]
    linarith
  -- Verify `4 * L + N / (2 * L) ≤ 5 * Nat.sqrt N + 5` and `(93/190)*N + 5*√N + 5 ≤ d`!
  have hL_err : 4 * (L : ℝ) + (N : ℝ) / (2 * (L : ℝ)) ≤ 5 * (Nat.sqrt N : ℝ) + 5 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_lt_L2 : (N : ℝ) ≤ (L : ℝ) * (L : ℝ) := by
      have : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
      exact_mod_cast le_of_lt this
    have hdiv : (N : ℝ) / (2 * (L : ℝ)) ≤ (L : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hL_eq : (L : ℝ) = (Nat.sqrt N : ℝ) + 1 := by dsimp only [L]; push_cast; rfl
    linarith
  have hd_ge : (93 : ℝ) / 190 * (N : ℝ) + 5 * (Nat.sqrt N : ℝ) + 5 ≤ (d : ℝ) := by
    have h190 : 93 * N + 950 * Nat.sqrt N + 950 ≤ 190 * d := by
      dsimp only [d]; omega
    have h190R : 93 * (N : ℝ) + 950 * (Nat.sqrt N : ℝ) + 950 ≤ 190 * (d : ℝ) := by
      exact_mod_cast h190
    linarith
  -- Apply `flat_window_jacobiQuad_le` and `quaternary_code_mrrw1_finite_bound`!
  obtain ⟨hunz, hquad_le⟩ := flat_window_jacobiQuad_le (N := N) (m := m) (L := L)
    (by omega) hL_le_m (by omega) h52m (d : ℝ)
  have hquad_nonpos : jacobiQuad N m (d : ℝ)
      (fun j => if m - L ≤ j ∧ j < m then (Real.sqrt (krawW N j))⁻¹ else 0) ≤ 0 := by
    refine le_trans hquad_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg L) ?_)
    linarith
  have h𝒞_ne : 𝒞.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hbound := quaternary_code_mrrw1_finite_bound 𝒞 h𝒞_ne hdist
    (by omega) h2m1 hunz hquad_nonpos
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hbound
  -- Combine with `krawW_chernoff_152` and raise to the 190-th power!
  have hchern := krawW_chernoff_152 (N := N) (by omega)
  have h2n_le : (2 : ℝ) ^ n ≤ (234 * (N : ℝ)) * ((358 : ℝ) / 255) ^ N := by
    calc (2 : ℝ) ^ n ≤ 6 * (N : ℝ) * krawW N m := hbound
      _ ≤ 6 * (N : ℝ) * (39 * ((358 : ℝ) / 255) ^ N) :=
          mul_le_mul_of_nonneg_left hchern (by positivity)
      _ = (234 * (N : ℝ)) * ((358 : ℝ) / 255) ^ N := by ring
  have hcert190 : ((358 : ℝ) / 255) ^ 190 ≤ (2 : ℝ) ^ 93 := by norm_num
  have h234N_lt : (234 * (N : ℝ)) < (2 : ℝ) ^ (Nat.log 2 N + 9) := by
    have hltN : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hlt234 : 234 * N < 2 ^ (Nat.log 2 N + 9) := by
      calc 234 * N < 256 * 2 ^ (Nat.log 2 N + 1) := by nlinarith
        _ = 2 ^ 8 * 2 ^ (Nat.log 2 N + 1) := by norm_num
        _ = 2 ^ (Nat.log 2 N + 9) := by rw [← pow_add]; congr 1; omega
    exact_mod_cast hlt234
  have hpow190_lt : (2 : ℝ) ^ (190 * n) < (2 : ℝ) ^ (93 * N + 190 * (Nat.log 2 N + 9)) := by
    calc (2 : ℝ) ^ (190 * n) = ((2 : ℝ) ^ n) ^ 190 := by rw [← pow_mul, mul_comm]
      _ ≤ ((234 * (N : ℝ)) * ((358 : ℝ) / 255) ^ N) ^ 190 :=
          pow_le_pow_left₀ (by positivity) h2n_le 190
      _ = (234 * (N : ℝ)) ^ 190 * (((358 : ℝ) / 255) ^ 190) ^ N := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 190]
      _ < ((2 : ℝ) ^ (Nat.log 2 N + 9)) ^ 190 * ((2 : ℝ) ^ 93) ^ N := by
          have h1 : (234 * (N : ℝ)) ^ 190 < ((2 : ℝ) ^ (Nat.log 2 N + 9)) ^ 190 :=
            pow_lt_pow_left₀ h234N_lt (by positivity) (by norm_num)
          have h2 : (((358 : ℝ) / 255) ^ 190) ^ N ≤ ((2 : ℝ) ^ 93) ^ N :=
            pow_le_pow_left₀ (by positivity) hcert190 N
          calc (234 * (N : ℝ)) ^ 190 * (((358 : ℝ) / 255) ^ 190) ^ N
              < ((2 : ℝ) ^ (Nat.log 2 N + 9)) ^ 190 * (((358 : ℝ) / 255) ^ 190) ^ N :=
                mul_lt_mul_of_pos_right h1 (by positivity)
            _ ≤ ((2 : ℝ) ^ (Nat.log 2 N + 9)) ^ 190 * ((2 : ℝ) ^ 93) ^ N :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℝ) ^ (93 * N + 190 * (Nat.log 2 N + 9)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hexp_lt : 190 * n < 93 * N + 190 * (Nat.log 2 N + 9) := by
    by_contra hge
    have hle : 93 * N + 190 * (Nat.log 2 N + 9) ≤ 190 * n := Nat.le_of_not_lt hge
    have hpow_ge : (2 : ℝ) ^ (93 * N + 190 * (Nat.log 2 N + 9)) ≤ (2 : ℝ) ^ (190 * n) :=
      pow_le_pow_right₀ (by norm_num) hle
    exact not_lt_of_ge hpow_ge hpow190_lt
  have hlog_le := nat_log2_le_five_sqrt N
  omega

/-! ### Layer-1 4-ary Additive Code Reduction & Headline Theorems S2.1 -/

/-- **Theorem S2.1 (`quaternary_krawtchouk_layer1_mrrw1_bound` — Breaking `2n` on Layer 1 Alone!):**
For ANY `D ≥ 2`, `k ≤ n := Module.finrank F2 K`, `(k, 2 ^ D - 2)`-directional degree-resistant
`f : K → F2`, and ANY depth-`≤ D` `{∧, ⊕, 1}` circuit `C` computing `f`:

  `190 * n ≤ 93 * C.depthOneGates.card + 190 * k + 1900 * Nat.sqrt n + 58000`

(`q₁ ≥ (190 / 93) n - O(k + √n) > 2.043 n - O(k + √n)` — strictly breaking `2n` on Layer 1 alone!). -/
theorem quaternary_krawtchouk_layer1_mrrw1_bound {K : Type*} [AddCommGroup K] [Module F2 K]
    [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k D : ℕ}
    (hD : 2 ≤ D) (hk : k ≤ Module.finrank F2 K)
    (hf : IsDirectionalDegResistant f k (2 ^ D - 2))
    (hdepth : HasDepthAtMost C D) (hcomp : ∀ x : K, C.eval x = f x) :
    let n := Module.finrank F2 K
    190 * n ≤ 93 * C.depthOneGates.card + 190 * k + 1900 * Nat.sqrt n + 58000 ∧
    2043 * n ≤ 1000 * C.depthOneGates.card + 2043 * k + 20430 * Nat.sqrt n + 624000 := by
  classical
  set n := Module.finrank F2 K
  set L₁ := C.depthOneGates
  set q₁ := L₁.card
  let e : Fin q₁ ≃ L₁ := L₁.equivFin.symm
  -- Additive 4-ary encoding map `Φ : K → (Fin q₁ → F2 × F2)`!
  let Φ : K → (Fin q₁ → QuatSym) := fun h j => (C.Lx (e j).val h, C.Rx (e j).val h)
  have hΦ_add : ∀ x y : K, Φ (x + y) = Φ x + Φ y := fun x y => by
    funext j; simp [Φ, map_add]
  -- Minimum weight `quatWt (Φ h) ≥ n - k + 1` for EVERY `h ≠ 0`!
  have hmin_wt : ∀ h : K, h ≠ 0 → n - k + 1 ≤ quatWt (Φ h) := by
    intro h hh_ne
    let badIdx : Finset (Fin q₁) := Finset.univ.filter (fun j : Fin q₁ => Φ h j ≠ (0, 0))
    let ψ : Fin q₁ → (K →ₗ[F2] F2) := fun j =>
      C.Lx (e j).val h • C.Rx (e j).val + C.Rx (e j).val h • C.Lx (e j).val
    let W₁ : Submodule F2 K := badIdx.inf (fun j => LinearMap.ker (ψ j))
    have hhW₁ : h ∈ W₁ := by
      rw [mem_finset_inf_ker_iff]
      intro j _
      simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [mul_comm (C.Rx (e j).val h) (C.Lx (e j).val h), QuarticTraceMC.f2_add_self]
    have hdimW₁ : n ≤ Module.finrank F2 W₁ + badIdx.card :=
      finrank_finset_inf_ker_add_card_ge badIdx ψ
    have hbase : ∀ i : Fin s, C.gateDepth i ≤ 1 →
        IsSumOfAffineProducts 0
          (fun w : W₁ => C.evalGate (0 + w.val + h) i + C.evalGate (0 + w.val) i) := by
      intro i hi
      have hpos := C.gateDepth_pos i
      have hdep1 : C.gateDepth i = 1 := by omega
      have hiL₁ : i ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep1⟩
      have hi_d1 : C.IsDepthOne i := (C.gateDepth_eq_one_iff i).mp hdep1
      let j : Fin q₁ := e.symm ⟨i, hiL₁⟩
      have hej : (e j).val = i := by simp [j]
      have hψ_zero : ∀ w : W₁, C.Lx i h * C.Rx i w.val + C.Rx i h * C.Lx i w.val = 0 := by
        intro w
        by_cases hj : j ∈ badIdx
        · have hker := (mem_finset_inf_ker_iff badIdx ψ w.val).mp w.2 j hj
          simpa [ψ, hej] using hker
        · have hgood : Φ h j = (0, 0) := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have hL0 : C.Lx i h = 0 := by simpa [Φ, hej] using congrArg Prod.fst hgood
          have hR0 : C.Rx i h = 0 := by simpa [Φ, hej] using congrArg Prod.snd hgood
          simp [hL0, hR0]
      have hfn : (fun w : W₁ => C.evalGate (0 + w.val + h) i + C.evalGate (0 + w.val) i) =
          fun _ : W₁ => C.Lx i h * (C.Rx i 0 + C.Rc i) + C.Rx i h * (C.Lx i 0 + C.Lc i) +
            C.Lx i h * C.Rx i h := by
        funext w
        rw [depthOne_diff_eq C hi_d1 0 h w.val, hψ_zero w, zero_add]
      rw [hfn]; exact IsSumOfAffineProducts.of_const 0 _
    have hdeg := eval_diff_deg_of_layer_base C 0 h W₁ (L := 1) (d_base := 0)
      (by omega) (by omega) (by norm_num) hdepth hbase
    have hpow : 2 ^ D - (2 ^ 1 - 0) = 2 ^ D - 2 := by norm_num
    rw [hpow] at hdeg
    have hfn : (fun w : W₁ => f (0 + w.val + h) + f (0 + w.val)) =
        fun w : W₁ => C.eval (0 + w.val + h) + C.eval (0 + w.val) :=
      funext fun w => by rw [hcomp, hcomp]
    rw [← hfn] at hdeg
    have hdim_lt : Module.finrank F2 W₁ < k := by
      by_contra hge
      exact hf 0 W₁ h (Nat.le_of_not_lt hge) hhW₁ hh_ne hdeg
    change n - k + 1 ≤ badIdx.card
    omega
  -- `Φ` is injective (`n - k + 1 ≥ 1`), so `𝒞 := univ.image Φ` has card `2 ^ n` and min dist `≥ n - k + 1`!
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    by_contra hne
    have hdiff_ne : x + y ≠ 0 := by
      intro h0
      have hx : x = y := by
        calc x = (x + y) + y := by rw [add_assoc, f2_vec_add_self y, add_zero]
          _ = y := by rw [h0, zero_add]
      exact hne hx
    have hwt_pos : 1 ≤ quatWt (Φ (x + y)) := le_trans (by omega) (hmin_wt (x + y) hdiff_ne)
    have hwt0 : quatWt (Φ (x + y)) = 0 := by
      rw [hΦ_add, hxy]
      have h0 : Φ y + Φ y = 0 := by funext j; exact quatSym_add_self (Φ y j)
      rw [h0, quatWt_zero]
    omega
  let 𝒞 : Finset (Fin q₁ → QuatSym) := Finset.univ.image Φ
  have h𝒞_card : 𝒞.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ,
      Module.card_eq_pow_finrank (K := F2), ZMod.card]
  have h𝒞_dist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → n - k + 1 ≤ quatDist u w := by
    intro u hu w hw hne
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
    have hxy_ne : x + y ≠ 0 := by
      intro h0
      have hxy : x = y := by
        calc x = (x + y) + y := by rw [add_assoc, f2_vec_add_self y, add_zero]
          _ = y := by rw [h0, zero_add]
      exact hne (congrArg Φ hxy)
    rw [quatDist_eq_quatWt_add, ← hΦ_add]
    exact hmin_wt (x + y) hxy_ne
  have h190 := quaternary_code_190_93_bound 𝒞 hk h𝒞_card h𝒞_dist
  refine ⟨h190, ?_⟩
  -- Multiply `h190` by `1000 / 93` (clean integer arithmetic: `2043 * 93 = 189999 < 190000`)!
  omega

/-- **Immediate Depth-2 & Depth-`D` `> 2.543 n` Combined Corollary (`depth2_super_two_point_five_mc_lower_bound`):**
Combining Theorem S2.1 (`q₁ ≥ (190/93) n > 2.043 n`) with Module 22's Layer-2 bound (`q₂ ≥ (1/2) n`)
gives, for EVERY depth-`≤ D` (`D ≥ 2`) circuit computing a `(k, 2^D - 2)`-DDR function (ZERO new
assumptions on `f`!):

  `473 * n ≤ 186 * (q₁ + q₂) + 473 * k + 3800 * Nat.sqrt n + 116000`
  `473 * n ≤ 186 * s + 473 * k + 3800 * Nat.sqrt n + 116000`

(`s ≥ 473 / 186 n - O(k + √n) > 2.543 n - O(k + √n)`, smashing Module 22's `7/3 n = 2.333 n` by `+0.210 n`!). -/
theorem depth2_super_two_point_five_mc_lower_bound {K : Type*} [AddCommGroup K] [Module F2 K]
    [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k D : ℕ}
    (hD : 2 ≤ D) (hn : 1 ≤ Module.finrank F2 K) (hk : k ≤ Module.finrank F2 K)
    (hf : IsDirectionalDegResistant f k (2 ^ D - 2))
    (hdepth : HasDepthAtMost C D) (hcomp : ∀ x : K, C.eval x = f x) :
    let n := Module.finrank F2 K
    let q₁ := C.depthOneGates.card
    let q₂ := C.depthTwoGates.card
    473 * n ≤ 186 * (q₁ + q₂) + 473 * k + 3800 * Nat.sqrt n + 116000 ∧
    473 * n ≤ 186 * s + 473 * k + 3800 * Nat.sqrt n + 116000 ∧
    2543 * n ≤ 1000 * s + 2543 * k + 20431 * Nat.sqrt n + 624000 := by
  have h1 := (quaternary_krawtchouk_layer1_mrrw1_bound C hD hk hf hdepth hcomp).1
  have h2 := depth_D_layer2_alternating_polar_bound C hD hn hf hdepth hcomp
  have h12 := C.card_depthOne_add_depthTwo_le
  refine ⟨by omega, by omega, by omega⟩

/-- **Immediate Prime-`n` Upgrade of Module 22's Exact Trace Monomial (`prime_n_depth_D_super_two_point_five_mc_lower_bound`):**
With ZERO new assumptions on `f_n(x) = Tr(x ^ (2 ^ (√n + 1) - 1))`, upgrades Module 22's `7/3 n`
to `> 2.543 n - O(n^{3/4})` at EVERY depth `2 ≤ D` (`2 ^ D - 1 ≤ √n`), including Depth 2! -/
theorem prime_n_depth_D_super_two_point_five_mc_lower_bound
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : 1024 ≤ n) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    ∀ {s D : ℕ} (C : AndXorCircuit (GaloisField 2 n) s),
      2 ≤ D → 2 ^ D - 1 ≤ r →
      HasDepthAtMost C D → (∀ x, C.eval x = f_n x) →
      190 * n ≤ 93 * C.depthOneGates.card + 190 * k_n + 1900 * Nat.sqrt n + 58000 ∧
      473 * n ≤ 186 * s + 473 * k_n + 3800 * Nat.sqrt n + 116000 ∧
      2543 * n ≤ 1000 * s + 2543 * k_n + 20431 * Nat.sqrt n + 624000 := by
  intro r w T k_n f_n
  obtain ⟨hk_ub, hres, -, -⟩ := prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn
  have hn0 : n ≠ 0 := by omega
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 hn0
  have hk_le_n : k_n ≤ n := by
    have hr_ge : 32 ≤ r := Nat.le_sqrt.mpr (by omega)
    have hr_sq : r * r ≤ n := Nat.sqrt_le n
    let S := Nat.sqrt (n * (2 * r + 4))
    have hS_sq : S * S ≤ n * (2 * r + 4) := Nat.sqrt_le _
    have h4S : 4 * S ≤ n + r + 7 := by
      have h16 : (4 * S) * (4 * S) ≤ (n + r + 7) * (n + r + 7) := by
        calc (4 * S) * (4 * S) = 16 * (S * S) := by ring
          _ ≤ 16 * (n * (2 * r + 4)) := Nat.mul_le_mul_left 16 hS_sq
          _ = n * (32 * r + 64) := by ring
          _ ≤ n * (n + 2 * r + 14) := Nat.mul_le_mul_left n (by nlinarith)
          _ ≤ (n + r + 7) * (n + r + 7) := by nlinarith
      nlinarith
    have h3r : 3 * r + 7 ≤ n := by nlinarith
    change k_n ≤ n
    have hk_ub' : k_n ≤ 2 * S + r := hk_ub
    omega
  refine ⟨hk_ub, fun {s D} C hD h2D hdepth hcomp => ?_⟩
  let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hres_D : IsDirectionalDegResistant f_n k_n (2 ^ D - 2) :=
    fun a W h hdim hh hne hsum => hres a W h hdim hh hne (hsum.mono (by omega))
  have hL1 := (quaternary_krawtchouk_layer1_mrrw1_bound C hD (by rw [hfin]; exact hk_le_n)
    hres_D hdepth hcomp).1
  have hcomb := depth2_super_two_point_five_mc_lower_bound C hD (by rw [hfin]; omega)
    (by rw [hfin]; exact hk_le_n) hres_D hdepth hcomp
  rw [hfin] at hL1 hcomb
  exact ⟨hL1, hcomb.2.1, hcomb.2.2⟩

end QuaternaryKrawtchouk

/-! ## Section 3: Explicit `P`-Computable Tag-Trace Function & Combined `2.793 n` Depth-`D` World Record (Theorem S2.3) -/

section ExplicitCombinedWorldRecord

/-- If a Boolean function `f : (Fin n → F2) → F2` is independent of coordinate `i₀ ∈ S`, then its
ANF coefficient on `S` is `0`. -/
lemma anfCoeff_eq_zero_of_indep {n : ℕ} {f : (Fin n → F2) → F2} {S : Finset (Fin n)} {i₀ : Fin n}
    (hi₀ : i₀ ∈ S)
    (hindep : ∀ x y : Fin n → F2, (∀ j : Fin n, j ≠ i₀ → x j = y j) → f x = f y) :
    anfCoeff f S = 0 := by
  unfold anfCoeff
  let P_in : Finset (Finset (Fin n)) := S.powerset.filter (fun T => i₀ ∈ T)
  let P_out : Finset (Finset (Fin n)) := S.powerset.filter (fun T => i₀ ∉ T)
  have hsplit : S.powerset = P_in ∪ P_out := by
    ext T; simp only [P_in, P_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint P_in P_out := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hsplit, Finset.sum_union hdisj]
  have heq : (∑ T ∈ P_in, f (CircuitDiffFourier.vecOfSet T)) =
      ∑ T ∈ P_out, f (CircuitDiffFourier.vecOfSet T) := by
    refine Finset.sum_bij (fun T _ => T.erase i₀) ?_ ?_ ?_ ?_
    · intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i₀ T).trans hTS),
          Finset.notMem_erase i₀ T⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      have h1 : i₀ ∈ T₁ := (Finset.mem_filter.mp hT₁).2
      have h2 : i₀ ∈ T₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
    · intro U hU
      have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      have hni : i₀ ∉ U := (Finset.mem_filter.mp hU).2
      refine ⟨insert i₀ U, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi₀ hUS), Finset.mem_insert_self i₀ U⟩,
        Finset.erase_insert hni⟩
    · intro T _
      refine hindep _ _ fun j hj => ?_
      simp [CircuitDiffFourier.vecOfSet, Finset.mem_erase, hj]
  rw [heq, CircuitDiffFourier.f2_add_self]

/-- The ANF coefficient of a single monomial `monom R` on `S` is `1` iff `R = S`. -/
lemma anfCoeff_monom_eq {n : ℕ} (R S : Finset (Fin n)) :
    anfCoeff (monom R) S = if R = S then 1 else 0 := by
  have hfn : monom R =
      fun x => ∑ T : Finset (Fin n), (if T = R then (1 : F2) else 0) * monom T x := by
    funext x; simp
  rw [hfn, anf_unique]
  by_cases h : R = S
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- Number of tag bits `k₀ := ⌊m / (2 ^ D - 1)⌋` for the degree-`2 ^ D` tag-trace function. -/
def tagCount (m D : ℕ) : ℕ := m / (2 ^ D - 1)

/-- Total number of input variables `n := m + k₀` of the tag-trace function. -/
def tagTotalVars (m D : ℕ) : ℕ := m + tagCount m D

/-- Index of the `t`-th fresh tag bit `y_t` (sitting at coordinate `m + t`). -/
def tagIdx (m D : ℕ) (t : Fin (tagCount m D)) : Fin (tagTotalVars m D) :=
  ⟨m + t.val, by dsimp [tagTotalVars]; omega⟩

lemma payloadIdx_lt {m D : ℕ} (hD : 2 ≤ D) (t : Fin (tagCount m D)) (j : Fin (2 ^ D - 1)) :
    t.val * (2 ^ D - 1) + j.val < m := by
  have hpow : 4 ≤ 2 ^ D :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hD)
  have ht : t.val + 1 ≤ m / (2 ^ D - 1) := t.isLt
  have hmul : (t.val + 1) * (2 ^ D - 1) ≤ (m / (2 ^ D - 1)) * (2 ^ D - 1) :=
    Nat.mul_le_mul_right _ ht
  have hdiv : (m / (2 ^ D - 1)) * (2 ^ D - 1) ≤ m := Nat.div_mul_le_self m (2 ^ D - 1)
  have hj : j.val < 2 ^ D - 1 := j.isLt
  nlinarith

/-- Index of the `j`-th `x`-variable inside the `t`-th disjoint `(2 ^ D - 1)`-block `A_t`. -/
def payloadIdx (m D : ℕ) (hD : 2 ≤ D) (t : Fin (tagCount m D)) (j : Fin (2 ^ D - 1)) :
    Fin (tagTotalVars m D) :=
  ⟨t.val * (2 ^ D - 1) + j.val, lt_of_lt_of_le (payloadIdx_lt hD t j) (Nat.le_add_right m _)⟩

/-- The `t`-th degree-`2 ^ D` tagged monomial support `{y_t} ∪ A_t ⊆ Fin (m + k₀)`. -/
def tagBlock (m D : ℕ) (hD : 2 ≤ D) (t : Fin (tagCount m D)) : Finset (Fin (tagTotalVars m D)) :=
  insert (tagIdx m D t) (Finset.univ.image (payloadIdx m D hD t))

lemma tagIdx_mem_tagBlock {m D : ℕ} (hD : 2 ≤ D) (t : Fin (tagCount m D)) :
    tagIdx m D t ∈ tagBlock m D hD t :=
  Finset.mem_insert_self _ _

lemma tagBlock_eq_tagIdx_of_ge {m D : ℕ} (hD : 2 ≤ D) (t : Fin (tagCount m D))
    {i : Fin (tagTotalVars m D)} (hi : i ∈ tagBlock m D hD t) (hge : m ≤ i.val) :
    i = tagIdx m D t := by
  rcases Finset.mem_insert.mp hi with rfl | himg
  · rfl
  · rcases Finset.mem_image.mp himg with ⟨j, _, rfl⟩
    have hlt : (payloadIdx m D hD t j).val < m := payloadIdx_lt hD t j
    omega

lemma tagBlock_injective {m D : ℕ} (hD : 2 ≤ D) :
    Function.Injective (tagBlock m D hD) := by
  intro t₁ t₂ hEq
  have hmem : tagIdx m D t₁ ∈ tagBlock m D hD t₂ := hEq ▸ tagIdx_mem_tagBlock hD t₁
  have hge : m ≤ (tagIdx m D t₁).val := by dsimp [tagIdx]; omega
  have hidx := tagBlock_eq_tagIdx_of_ge hD t₂ hmem hge
  have hval := congrArg Fin.val hidx
  dsimp [tagIdx] at hval
  exact Fin.ext (by omega)

lemma tagBlock_disjoint {m D : ℕ} (hD : 2 ≤ D) {t₁ t₂ : Fin (tagCount m D)} (hne : t₁ ≠ t₂) :
    Disjoint (tagBlock m D hD t₁) (tagBlock m D hD t₂) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  by_cases hge : m ≤ i.val
  · have e1 := tagBlock_eq_tagIdx_of_ge hD t₁ h1 hge
    have e2 := tagBlock_eq_tagIdx_of_ge hD t₂ h2 hge
    have hval := congrArg Fin.val (e1.symm.trans e2)
    dsimp [tagIdx] at hval
    exact hne (Fin.ext (by omega))
  · have hi_lt : i.val < m := by omega
    have hne1 : i ≠ tagIdx m D t₁ := fun h => by
      have : m ≤ i.val := by rw [h]; dsimp [tagIdx]; omega
      omega
    have hne2 : i ≠ tagIdx m D t₂ := fun h => by
      have : m ≤ i.val := by rw [h]; dsimp [tagIdx]; omega
      omega
    have himg1 := (Finset.mem_insert.mp h1).resolve_left hne1
    have himg2 := (Finset.mem_insert.mp h2).resolve_left hne2
    rcases Finset.mem_image.mp himg1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp himg2 with ⟨j₂, _, hEq⟩
    have hval := congrArg Fin.val hEq
    dsimp [payloadIdx] at hval
    have hj1 : j₁.val < 2 ^ D - 1 := j₁.isLt
    have hj2 : j₂.val < 2 ^ D - 1 := j₂.isLt
    have ht_eq : t₁.val = t₂.val := by
      by_contra htn
      rcases lt_or_gt_of_ne htn with hlt | hgt
      · have : (t₁.val + 1) * (2 ^ D - 1) ≤ t₂.val * (2 ^ D - 1) :=
          Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : (t₂.val + 1) * (2 ^ D - 1) ≤ t₁.val * (2 ^ D - 1) :=
          Nat.mul_le_mul_right _ hgt
        nlinarith
    exact hne (Fin.ext ht_eq)

lemma tagBlock_card {m D : ℕ} (hD : 2 ≤ D) (t : Fin (tagCount m D)) :
    (tagBlock m D hD t).card = 2 ^ D := by
  have hpow : 4 ≤ 2 ^ D :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hD)
  have hnotmem : tagIdx m D t ∉ Finset.univ.image (payloadIdx m D hD t) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨j, _, hEq⟩
    have hval := congrArg Fin.val hEq
    dsimp [payloadIdx, tagIdx] at hval
    have hlt := payloadIdx_lt hD t j
    omega
  have hinj : Function.Injective (payloadIdx m D hD t) := by
    intro j₁ j₂ hEq
    have hval := congrArg Fin.val hEq
    dsimp [payloadIdx] at hval
    exact Fin.ext (by omega)
  unfold tagBlock
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Tag-augmented Boolean function `g(x) ⊕ ⊕_{t < k₀} y_t x_{A_t}` on `n = m + k₀` variables. -/
def tagAugFn {m D : ℕ} (hD : 2 ≤ D) (g : (Fin m → F2) → F2)
    (z : Fin (tagTotalVars m D) → F2) : F2 :=
  g (fun i : Fin m => z ⟨i.val, by dsimp [tagTotalVars]; omega⟩) +
    ∑ t : Fin (tagCount m D), monom (tagBlock m D hD t) z

lemma anfCoeff_tagAugFn_of_has_tag {m D : ℕ} (hD : 2 ≤ D) (g : (Fin m → F2) → F2)
    {S : Finset (Fin (tagTotalVars m D))}
    (htag : ∃ i ∈ S, m ≤ i.val) :
    anfCoeff (tagAugFn hD g) S =
      if ∃ t : Fin (tagCount m D), tagBlock m D hD t = S then 1 else 0 := by
  let gExt : (Fin (tagTotalVars m D) → F2) → F2 :=
    fun z => g (fun i : Fin m => z ⟨i.val, by dsimp [tagTotalVars]; omega⟩)
  have hfn : tagAugFn hD g =
      fun z => gExt z + ∑ t : Fin (tagCount m D), monom (tagBlock m D hD t) z := rfl
  rw [hfn, anfCoeff_add, anfCoeff_sum_gen]
  rcases htag with ⟨i₀, hi₀S, hi₀ge⟩
  have hg0 : anfCoeff gExt S = 0 := by
    refine anfCoeff_eq_zero_of_indep hi₀S fun x y hxy => ?_
    dsimp only [gExt]
    congr 1
    funext i
    refine hxy ⟨i.val, by dsimp [tagTotalVars]; omega⟩ ?_
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp only at hval
    have := i.isLt
    omega
  rw [hg0, zero_add]
  have hterm : ∀ t : Fin (tagCount m D),
      anfCoeff (monom (tagBlock m D hD t)) S = if tagBlock m D hD t = S then 1 else 0 :=
    fun t => anfCoeff_monom_eq (tagBlock m D hD t) S
  simp_rw [hterm]
  by_cases hex : ∃ t : Fin (tagCount m D), tagBlock m D hD t = S
  · rcases hex with ⟨t₀, ht₀⟩
    rw [if_pos ⟨t₀, ht₀⟩, Finset.sum_eq_single t₀]
    · rw [if_pos ht₀]
    · intro t _ hne
      rw [if_neg fun hEq => hne (tagBlock_injective hD (hEq.trans ht₀.symm))]
    · intro hnot; exact absurd (Finset.mem_univ t₀) hnot
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg fun hEq => hex ⟨t, hEq⟩]

/-- **Unique-Partition Divided-Power Nonvanishing (`tagAugFn_divPowMod2_ne_zero`):**
For EVERY base function `g : (Fin m → F2) → F2` and EVERY `D ≥ 2`, the `k₀`-th divided exterior
power of the degree-`2 ^ D` top form of `tagAugFn hD g` is **unconditionally nonzero** (its
coefficient on the disjoint union `U = ⋃_{t < k₀} ({y_t} ∪ A_t)` is `1` via unique partition)! -/
theorem tagAugFn_divPowMod2_ne_zero {m D : ℕ} (hD : 2 ≤ D) (g : (Fin m → F2) → F2) :
    SqFreePoly.divPowMod2 (topForm (2 ^ D) (tagAugFn hD g)) (tagCount m D) ≠ 0 := by
  let U : Finset (Fin (tagTotalVars m D)) := Finset.univ.biUnion (tagBlock m D hD)
  let P₀ : Finset (Finset (Fin (tagTotalVars m D))) := Finset.univ.image (tagBlock m D hD)
  have hP₀_card : P₀.card = tagCount m D := by
    rw [Finset.card_image_of_injective _ (tagBlock_injective hD), Finset.card_univ,
      Fintype.card_fin]
  have hP₀_mem : P₀ ∈ SqFreePoly.unorderedPart U (tagCount m D) := by
    simp only [SqFreePoly.unorderedPart, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hP₀_card, ?_, ?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t, _, hEq⟩
      have hcard := tagBlock_card hD t
      rw [hEq, Finset.card_empty] at hcard
      have hpow : 1 ≤ 2 ^ D := Nat.one_le_pow D 2 (by norm_num)
      omega
    · intro A hA B hB hne
      rcases Finset.mem_image.mp hA with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨t₂, _, rfl⟩
      exact tagBlock_disjoint hD fun ht => hne (congrArg _ ht)
    · ext x
      simp [P₀, U]
  have hP₀_prod : ∏ B ∈ P₀, (topForm (2 ^ D) (tagAugFn hD g)).coeff B = 1 := by
    refine Finset.prod_eq_one fun B hB => ?_
    rcases Finset.mem_image.mp hB with ⟨t, _, rfl⟩
    dsimp only [topForm]
    rw [if_pos (tagBlock_card hD t)]
    have htag : ∃ i ∈ tagBlock m D hD t, m ≤ i.val :=
      ⟨tagIdx m D t, tagIdx_mem_tagBlock hD t, by dsimp [tagIdx]; omega⟩
    rw [anfCoeff_tagAugFn_of_has_tag hD g htag, if_pos ⟨t, rfl⟩]
  have hcoeff_U :
      (SqFreePoly.divPowMod2 (topForm (2 ^ D) (tagAugFn hD g)) (tagCount m D)).coeff U = 1 := by
    rw [SqFreePoly.divPowMod2_coeff, Finset.sum_eq_single P₀]
    · exact hP₀_prod
    · intro P hP hPne
      by_contra hprod_ne
      have hall_ne : ∀ B ∈ P, (topForm (2 ^ D) (tagAugFn hD g)).coeff B ≠ 0 := by
        intro B hBP hB0
        exact hprod_ne (Finset.prod_eq_zero hBP hB0)
      rcases (Finset.mem_filter.mp hP).2 with ⟨hPcard, _, _, hPunion⟩
      have hP₀_sub : P₀ ⊆ P := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨t, _, rfl⟩
        have htag_U : tagIdx m D t ∈ U :=
          Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, tagIdx_mem_tagBlock hD t⟩
        rw [← hPunion] at htag_U
        rcases Finset.mem_biUnion.mp htag_U with ⟨B, hBP, htag_B⟩
        have hB_ne := hall_ne B hBP
        dsimp only [topForm] at hB_ne
        have hanf_ne : anfCoeff (tagAugFn hD g) B ≠ 0 := by
          split_ifs at hB_ne with hc
          · exact hB_ne
          · exact absurd rfl hB_ne
        have htag_ex : ∃ i ∈ B, m ≤ i.val := ⟨tagIdx m D t, htag_B, by dsimp [tagIdx]; omega⟩
        rw [anfCoeff_tagAugFn_of_has_tag hD g htag_ex] at hanf_ne
        have hex : ∃ t' : Fin (tagCount m D), tagBlock m D hD t' = B := by
          by_contra hno
          rw [if_neg hno] at hanf_ne
          exact hanf_ne rfl
        rcases hex with ⟨t', ht'⟩
        have hmem_t' : tagIdx m D t ∈ tagBlock m D hD t' := ht'.symm ▸ htag_B
        have hidx_eq := tagBlock_eq_tagIdx_of_ge hD t' hmem_t' (by dsimp [tagIdx]; omega)
        have hval := congrArg Fin.val hidx_eq
        dsimp [tagIdx] at hval
        have ht_eq : t = t' := Fin.ext (by omega)
        rw [ht_eq, ht']
        exact hBP
      exact hPne (Finset.eq_of_subset_of_card_le hP₀_sub (by rw [hP₀_card, hPcard])).symm
    · intro hnot; exact absurd hP₀_mem hnot
  intro h0
  have := congrArg (fun p : SqFreePoly (tagTotalVars m D) F2 => p.coeff U) h0
  rw [hcoeff_U, SqFreePoly.zero_coeff] at this
  exact one_ne_zero this

/-- Standard `F2`-linear basis equivalence `GaloisField 2 m ≃ₗ[F2] (Fin m → F2)`. -/
noncomputable def galoisFieldStdEquiv (m : ℕ) (hm : m ≠ 0) :
    GaloisField 2 m ≃ₗ[F2] (Fin m → F2) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [GaloisField.finrank 2 hm, Module.finrank_fin_fun])

/-- **Explicit `P`-Computable Tag-Trace Function `F_{m, D}`:**
`F_{m, D}(x, y) := Tr_{𝔽_{2^m}/𝔽_2}(x^{2^{2^D} - 1}) ⊕ ⊕_{t < k₀} y_t x_{A_t}` on `n = m + k₀`
variables, relative to any `F2`-basis equivalence `e : GaloisField 2 m ≃ₗ[F2] (Fin m → F2)`. -/
noncomputable def tagTraceFn {m D : ℕ} (hD : 2 ≤ D) (e : GaloisField 2 m ≃ₗ[F2] (Fin m → F2)) :
    (Fin (tagTotalVars m D) → F2) → F2 :=
  tagAugFn hD (fun x => Algebra.trace F2 (GaloisField 2 m) ((e.symm x) ^ (2 ^ (2 ^ D) - 1)))

/-- Divided-power nonvanishing for the explicit tag-trace function `tagTraceFn hD e`. -/
theorem tagTraceFn_divPowMod2_ne_zero {m D : ℕ} (hD : 2 ≤ D)
    (e : GaloisField 2 m ≃ₗ[F2] (Fin m → F2)) :
    SqFreePoly.divPowMod2 (topForm (2 ^ D) (tagTraceFn hD e)) (tagCount m D) ≠ 0 :=
  tagAugFn_divPowMod2_ne_zero hD _

/-- **Abstract Combined Multi-Layer Depth-`D` Theorem (`depth_D_multilayer_combined_bound`):**
Combines all `D` layers of an arbitrary depth-`≤ D` circuit `C` computing `f : (Fin n → F2) → F2`
whose restriction along a linear map `ι : K →ₗ[F2] (Fin n → F2)` (`m = finrank F2 K`) is
`(k_m, 2^D - 2)`-DDR and whose degree-`2^D` top form has `divPowMod2 (topForm (2^D) f) k₀ ≠ 0`:
- Layer 1 (Theorem S2.1): `q₁ ≥ (190 / 93) m - O(k_m + √m)`,
- Layer 2 (Module 22): `q₂ ≥ (m - k_m + 1) / 2`,
- Layers `3..D` (Theorem S2.2): `∑_{l=3}^D q_l ≥ (2 ^ (D - 2) - 1) * k₀`,
- Combined (when `m + k₀ = n` and `n ≤ k₀ * 2 ^ D + 2 ^ D`):
  `1039 * n ≤ 372 * s + 946 * k_m + 1318 * k₀ + 93 * 2 ^ D + 7600 * Nat.sqrt n + 232000`
  (`s ≥ (1039 / 372) n - ... > 2.793 n - ...`). -/
theorem depth_D_multilayer_combined_bound {K : Type*} [AddCommGroup K] [Module F2 K]
    [Fintype K] [FiniteDimensional F2 K]
    {n s D k_m k₀ : ℕ} (C : AndXorCircuit (Fin n → F2) s) {f : (Fin n → F2) → F2}
    (ι : K →ₗ[F2] (Fin n → F2))
    (hD : 2 ≤ D)
    (hm_pos : 1 ≤ Module.finrank F2 K)
    (hkm : k_m ≤ Module.finrank F2 K)
    (hn_eq : Module.finrank F2 K + k₀ = n)
    (hn_pack : n ≤ k₀ * 2 ^ D + 2 ^ D)
    (hf_ddr : IsDirectionalDegResistant (fun x => f (ι x)) k_m (2 ^ D - 2))
    (hf_dp : SqFreePoly.divPowMod2 (topForm (2 ^ D) f) k₀ ≠ 0)
    (hdepth : HasDepthAtMost C D)
    (hcomp : ∀ z : Fin n → F2, C.eval z = f z) :
    let m := Module.finrank F2 K
    190 * m ≤ 93 * C.depthOneGates.card + 190 * k_m + 1900 * Nat.sqrt m + 58000 ∧
    m + 1 ≤ 2 * C.depthTwoGates.card + k_m ∧
    (2 ^ (D - 2) - 1) * k₀ ≤ ∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card ∧
    1039 * n ≤ 372 * s + 946 * k_m + 1318 * k₀ + 93 * 2 ^ D + 7600 * Nat.sqrt n + 232000 ∧
    2793 * n ≤ 1000 * s + 2544 * k_m + 3544 * k₀ + 250 * 2 ^ D + 20431 * Nat.sqrt n + 623656 := by
  let C' : AndXorCircuit K s := comapCircuit C ι
  have hdepth' : HasDepthAtMost C' D := comapCircuit_hasDepthAtMost C ι hdepth
  have hcomp' : ∀ x : K, C'.eval x = f (ι x) := fun x => by
    rw [comapCircuit_eval, hcomp]
  have hL1 := (quaternary_krawtchouk_layer1_mrrw1_bound C' hD hkm hf_ddr hdepth' hcomp').1
  have hL2 := depth_D_layer2_alternating_polar_bound C' hD hm_pos hf_ddr hdepth' hcomp'
  rw [comapCircuit_depthOneGates] at hL1
  rw [comapCircuit_depthTwoGates] at hL2
  have hUp := char2_divided_power_upper_layers_sum_bound C hD hdepth hcomp hf_dp
  have hsum_le := C.card_depthOne_add_depthTwo_add_upper_le (D := D)
  have hpow4 : 4 * (2 ^ (D - 2) - 1) + 4 = 2 ^ D := by
    have hpow_ge1 : 1 ≤ 2 ^ (D - 2) := Nat.one_le_pow _ 2 (by norm_num)
    have hmul4 : 4 * 2 ^ (D - 2) = 2 ^ D := by
      conv_rhs => rw [show D = (D - 2) + 2 by omega, pow_add]
      ring
    omega
  have hup_scaled : 93 * (k₀ * 2 ^ D) ≤
      372 * (∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card) + 372 * k₀ := by
    have h1 : 93 * (k₀ * 2 ^ D) = 372 * ((2 ^ (D - 2) - 1) * k₀) + 372 * k₀ := by
      calc 93 * (k₀ * 2 ^ D)
          = 93 * (k₀ * (4 * (2 ^ (D - 2) - 1) + 4)) := by rw [hpow4]
        _ = 372 * ((2 ^ (D - 2) - 1) * k₀) + 372 * k₀ := by ring
    have h2 : 372 * ((2 ^ (D - 2) - 1) * k₀) ≤
        372 * (∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card) :=
      Nat.mul_le_mul_left 372 hUp
    omega
  have hsqrt_le : Nat.sqrt (Module.finrank F2 K) ≤ Nat.sqrt n := Nat.sqrt_le_sqrt (by omega)
  have h93n : 93 * n ≤ 93 * (k₀ * 2 ^ D) + 93 * 2 ^ D := by
    calc 93 * n ≤ 93 * (k₀ * 2 ^ D + 2 ^ D) := Nat.mul_le_mul_left 93 hn_pack
      _ = 93 * (k₀ * 2 ^ D) + 93 * 2 ^ D := by ring
  refine ⟨hL1, hL2, hUp, ?_, ?_⟩
  · omega
  · omega

/-- **Exact Degree-`2 ^ D` Ore Directional Degree Resistance (`prime_m_exact_deg_two_pow_ore_resistant`):**
For EVERY prime `m ≥ 4096`, setting `D := Nat.log 2 (Nat.sqrt m)`, `r := 2 ^ D - 1`,
`w := m / (r - 2) + r + 3`, `T := Nat.sqrt (m / w)`, `k_m := m / (T + 1) + T * w + r - 1`:
the exact degree-`2 ^ D` trace monomial `x ↦ Tr_{𝔽_{2^m}/𝔽_2}(x ^ (2 ^ (2 ^ D) - 1))` is
`(k_m, 2 ^ D - 2)`-directionally degree-resistant, with `k_m ≤ m` and
`k_m ≤ 2 * Nat.sqrt (m * (3 * Nat.sqrt m + 19)) + Nat.sqrt m = O(m^{3/4})`. -/
theorem prime_m_exact_deg_two_pow_ore_resistant
    {m : ℕ} (hm_prime : Nat.Prime m) (hm : 4096 ≤ m) :
    let D := Nat.log 2 (Nat.sqrt m)
    let r := 2 ^ D - 1
    let w := m / (r - 2) + r + 3
    let T := Nat.sqrt (m / w)
    let k_m := m / (T + 1) + T * w + r - 1
    6 ≤ D ∧
    w ≤ 3 * Nat.sqrt m + 19 ∧
    k_m ≤ 2 * Nat.sqrt (m * (3 * Nat.sqrt m + 19)) + Nat.sqrt m ∧
    k_m ≤ m ∧
    IsDirectionalDegResistant
      (fun x : GaloisField 2 m => Algebra.trace F2 (GaloisField 2 m) (x ^ (2 ^ (2 ^ D) - 1)))
      k_m (2 ^ D - 2) := by
  intro D r w T k_m
  let sq := Nat.sqrt m
  have hsq_ge : 64 ≤ sq := Nat.le_sqrt.mpr (by omega)
  have hsq_sq : sq * sq ≤ m := Nat.sqrt_le m
  have hm_lt_sq1 : m < (sq + 1) * (sq + 1) := Nat.lt_succ_sqrt m
  have hD_ge6 : 6 ≤ D := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2D_le_sq : 2 ^ D ≤ sq := Nat.pow_log_le_self 2 (by omega)
  have hsq_lt_2D1 : sq < 2 ^ (D + 1) := Nat.lt_pow_succ_log_self (by norm_num) sq
  have h2D_ge64 : 64 ≤ 2 ^ D :=
    le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) hD_ge6)
  have hsq_le_2r : sq ≤ 2 * r + 1 := by
    have h2D1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ, mul_comm]
    dsimp only [r]
    omega
  have hr_ge63 : 63 ≤ r := by dsimp only [r]; omega
  have hr_lt_sq : r < sq := by dsimp only [r]; omega
  -- Upper bound `m / (r - 2) ≤ 2 * sq + 16`, hence `w ≤ 3 * sq + 19`!
  have hdiv_le : m / (r - 2) ≤ 2 * sq + 16 := by
    have hm_lt_prod : m < (2 * sq + 17) * (r - 2) := by
      have h2r2 : sq ≤ 2 * (r - 2) + 5 := by omega
      have hprod : 2 * ((sq + 1) * (sq + 1)) ≤ (2 * sq + 17) * (2 * (r - 2)) := by
        nlinarith only [hsq_ge, h2r2]
      nlinarith only [hm_lt_sq1, hprod]
    have hlt : m / (r - 2) < 2 * sq + 17 := Nat.div_lt_of_lt_mul (by linarith)
    omega
  have hw_ub : w ≤ 3 * sq + 19 := by dsimp only [w]; omega
  have hw_ge : r + 3 ≤ w := by
    have h0 : 0 ≤ m / (r - 2) := Nat.zero_le _
    change r + 3 ≤ m / (r - 2) + r + 3
    omega
  -- `16 * w ≤ m`, hence `16 ≤ m / w` and `4 ≤ T`!
  have h16w_le_m : 16 * w ≤ m := by nlinarith only [hsq_ge, hsq_sq, hw_ub]
  have hT_ge4 : 4 ≤ T := by
    apply Nat.le_sqrt.mpr
    exact (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr (by omega)
  have hT_sq_le : T * T ≤ m / w := Nat.sqrt_le (m / w)
  have hmw_lt_T1 : m / w < (T + 1) * (T + 1) := Nat.lt_succ_sqrt (m / w)
  -- Bound `T * w` and `m / (T + 1)` by `S := Nat.sqrt (m * w)`!
  let S := Nat.sqrt (m * w)
  have hTw_le_S : T * w ≤ S := by
    apply Nat.le_sqrt.mpr
    have h1 : T * T * w ≤ (m / w) * w := Nat.mul_le_mul_right w hT_sq_le
    have h2 : (m / w) * w ≤ m := Nat.div_mul_le_self m w
    calc (T * w) * (T * w) = (T * T * w) * w := by ring
      _ ≤ ((m / w) * w) * w := Nat.mul_le_mul_right w h1
      _ ≤ m * w := Nat.mul_le_mul_right w h2
  have hmT_le_S : m / (T + 1) ≤ S := by
    apply Nat.le_sqrt.mpr
    have hm_lt_T1w : m < (T + 1) * (T + 1) * w := by
      have hdiv := Nat.div_add_mod m w
      have hmod := Nat.mod_lt m (by omega : 0 < w)
      have hle : m / w + 1 ≤ (T + 1) * (T + 1) := hmw_lt_T1
      calc m = w * (m / w) + m % w := hdiv.symm
        _ < w * (m / w) + w := Nat.add_lt_add_left hmod _
        _ = (m / w + 1) * w := by ring
        _ ≤ (T + 1) * (T + 1) * w := Nat.mul_le_mul_right w hle
    have hmul : (m / (T + 1)) * (T + 1) ≤ m := Nat.div_mul_le_self m (T + 1)
    have hsq' : ((m / (T + 1)) * (m / (T + 1))) * ((T + 1) * (T + 1)) ≤
        (m * w) * ((T + 1) * (T + 1)) := by
      calc ((m / (T + 1)) * (m / (T + 1))) * ((T + 1) * (T + 1))
          = ((m / (T + 1)) * (T + 1)) * ((m / (T + 1)) * (T + 1)) := by ring
        _ ≤ m * m := Nat.mul_le_mul hmul hmul
        _ ≤ m * ((T + 1) * (T + 1) * w) := Nat.mul_le_mul_left m (le_of_lt hm_lt_T1w)
        _ = (m * w) * ((T + 1) * (T + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hsq' (by positivity)
  have hS_sq : S * S ≤ m * w := Nat.sqrt_le (m * w)
  have h4S_le_m : 4 * S ≤ m := by
    have h16 : (4 * S) * (4 * S) ≤ m * m := by
      calc (4 * S) * (4 * S) = 16 * (S * S) := by ring
        _ ≤ 16 * (m * w) := Nat.mul_le_mul_left 16 hS_sq
        _ = m * (16 * w) := by ring
        _ ≤ m * m := Nat.mul_le_mul_left m h16w_le_m
    by_contra hgt
    have hlt : m < 4 * S := Nat.lt_of_not_ge hgt
    have hsq_lt : m * m < (4 * S) * (4 * S) := Nat.mul_lt_mul'' hlt hlt
    omega
  have hS_le_ub : S ≤ Nat.sqrt (m * (3 * sq + 19)) := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left m hw_ub)
  let k' := m / (T + 1) + T * w + r - 2
  let ℓ := k' - w - 1
  have hkm_eq : k_m = k' + 1 := by
    have hsub12 : ∀ a : ℕ, 2 ≤ a → a - 1 = (a - 2) + 1 := fun a ha => by omega
    exact hsub12 (m / (T + 1) + T * w + r) (le_trans (by omega : 2 ≤ r) (Nat.le_add_left r _))
  have hTw_ge4w : 4 * w ≤ T * w := Nat.mul_le_mul_right w hT_ge4
  have hk'_ge : 4 * w + r - 2 ≤ k' :=
    Nat.sub_le_sub_right (Nat.add_le_add_right (le_trans hTw_ge4w (Nat.le_add_left _ _)) r) 2
  have hk'_le : k' ≤ 2 * S + r - 2 := by
    change m / (T + 1) + T * w + r - 2 ≤ 2 * S + r - 2
    omega
  have hkm_ub : k_m ≤ 2 * Nat.sqrt (m * (3 * sq + 19)) + sq := by omega
  have hkn : k' < m := by
    have h2r_lt : 2 * r < m := by nlinarith only [hsq_ge, hsq_sq, hr_lt_sq]
    omega
  have hkm_le_m : k_m ≤ m := by omega
  have hℓw : ℓ + w + 1 = k' := by dsimp only [ℓ]; omega
  have hℓ_lo : r - 2 ≤ ℓ := by dsimp only [ℓ]; omega
  have hk_ge : 2 * r - 5 ≤ k' := by omega
  have hℓ_hi : ℓ ≤ (m - k') + r - 2 := by dsimp only [ℓ]; omega
  have hT_lt_m : T < m := by
    have h1 : T ≤ m / w := Nat.sqrt_le_self (m / w)
    have h2 : m / w < m := Nat.div_lt_self (by omega) (by omega)
    omega
  have hcop : ∀ j : ℕ, 1 ≤ j → j ≤ T → Nat.Coprime j m := fun j hj1 hjT =>
    (hm_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hOre_ineq : m / (T + 1) + T * max (r - 3) w + (r - 3) < k' := by
    have hmax : max (r - 3) w = w := max_eq_right (by omega)
    rw [hmax]; dsimp only [k']; omega
  have hbridge : m + 2 * r - 1 ≤ 2 * k' + (r - 2) * (w + 2 - r) := by
    have hw_sub : w + 2 - r = m / (r - 2) + 5 := by
      have hq : ∀ a : ℕ, a + r + 3 + 2 - r = a + 5 := fun a => by omega
      exact hq (m / (r - 2))
    rw [hw_sub]
    have hmul : (r - 2) * (m / (r - 2) + 5) = (r - 2) * (m / (r - 2)) + 5 * (r - 2) := by ring
    rw [hmul]
    have hdiv := Nat.div_add_mod m (r - 2)
    have hmod := Nat.mod_lt m (by omega : 0 < r - 2)
    have h5r : 5 * (r - 2) = 5 * r - 10 := by omega
    have hr_add : m + 2 * r - 1 ≤ (r - 2) * (m / (r - 2)) + 5 * (r - 2) := by omega
    exact le_trans hr_add (Nat.le_add_left _ _)
  have hres_r : IsDirectionalDegResistant
      (fun x : GaloisField 2 m => Algebra.trace F2 (GaloisField 2 m) (x ^ (2 ^ (r + 1) - 1)))
      (k' + 1) (r - 1) :=
    tr_mersenne_isDirectionalDegResistant (by omega) (by omega) hℓ_lo hℓw hk_ge hkn hℓ_hi
      (by omega) hcop hOre_ineq hbridge
  have hr1 : r + 1 = 2 ^ D := by dsimp only [r]; omega
  have hr_sub : r - 1 = 2 ^ D - 2 := by dsimp only [r]; omega
  rw [hr1, hr_sub, ← hkm_eq] at hres_r
  exact ⟨hD_ge6, hw_ub, hkm_ub, hkm_le_m, hres_r⟩

/-- **Theorem S2.3 (`explicit_depth_D_super_two_point_seven_nine_mc_lower_bound` — End-to-End Combined `2.793 n` World Record in `P`!):**
For **EVERY prime `m ≥ 4096`** and **EVERY `F2`-basis equivalence `e : GaloisField 2 m ≃ₗ[F2] (Fin m → F2)`**:
set `D := Nat.log 2 (Nat.sqrt m)` (`D ≥ 6`, `D ≈ (1/2) log₂ n`), `k₀ := tagCount m D = m / (2 ^ D - 1)`,
`n := tagTotalVars m D = m + k₀`, and let `F_{m, D} := tagTraceFn hD e : (Fin n → F2) → F2` be the
explicit `P`-computable tag-trace function
  `F_{m, D}(x, y) := Tr_{𝔽_{2^m}/𝔽_2}(x^{2^{2^D} - 1}) ⊕ ⊕_{t < k₀} y_t x_{A_t}`
of exact algebraic degree `2 ^ D`. Then:
1. **Exact sublinear error bounds:** `k₀ = n / 2 ^ D ≤ 3 * √n`, `2 ^ D ≤ √n`, and
   `k_m ≤ 2 * √(m * (3 * √m + 19)) + √m = O(n^{3/4})`.
2. **Every layer bound & combined `> 2.793 n` World Record:** For EVERY depth-`≤ D`
   `{∧, ⊕, 1}`-circuit `C` of size `s` computing `F_{m, D}` (arbitrary fan-out, unlimited XOR/NOT,
   arbitrary skip edges, full `x_i^2 = x_i` cancellations, ZERO sink-gate assumption):
   - Layer 1: `190 * m ≤ 93 * C.depthOneGates.card + 190 * k_m + 1900 * Nat.sqrt m + 58000` (`> 2.043 m`),
   - Layer 2: `m + 1 ≤ 2 * C.depthTwoGates.card + k_m` (`≥ 0.500 m`),
   - Layers `3..D`: `(2 ^ (D - 2) - 1) * k₀ ≤ ∑ l ∈ Icc 3 D, (C.gatesOfDepth l).card` (`≥ (1/4 - 2^{-D}) n`),
   - Exact rational world record (`1039 / 372 = 2.79301075...`):
     `1039 * n ≤ 372 * s + 946 * k_m + 1318 * k₀ + 93 * 2 ^ D + 7600 * Nat.sqrt n + 232000`,
   - Clean decimal milestone (`2.793 n - O(n^{3/4})`, smashing `7/3 n` by `+0.460 n`!):
     `2793 * n ≤ 1000 * s + 2544 * k_m + 3544 * k₀ + 250 * 2 ^ D + 20431 * Nat.sqrt n + 623656`! -/
theorem explicit_depth_D_super_two_point_seven_nine_mc_lower_bound
    {m : ℕ} (hm_prime : Nat.Prime m) (hm : 4096 ≤ m)
    (e : GaloisField 2 m ≃ₗ[F2] (Fin m → F2)) :
    let D := Nat.log 2 (Nat.sqrt m)
    let hD : 2 ≤ D := le_trans (by norm_num : 2 ≤ 6) (Nat.le_log_of_pow_le (by norm_num)
      (Nat.le_sqrt.mpr (by omega)))
    let r := 2 ^ D - 1
    let w := m / (r - 2) + r + 3
    let T := Nat.sqrt (m / w)
    let k_m := m / (T + 1) + T * w + r - 1
    let k₀ := tagCount m D
    let n := tagTotalVars m D
    let F := tagTraceFn hD e
    6 ≤ D ∧
    k₀ = n / 2 ^ D ∧
    k₀ ≤ 3 * Nat.sqrt n ∧
    2 ^ D ≤ Nat.sqrt n ∧
    k_m ≤ 2 * Nat.sqrt (m * (3 * Nat.sqrt m + 19)) + Nat.sqrt m ∧
    ∀ {s : ℕ} (C : AndXorCircuit (Fin n → F2) s),
      HasDepthAtMost C D → (∀ z : Fin n → F2, C.eval z = F z) →
      190 * m ≤ 93 * C.depthOneGates.card + 190 * k_m + 1900 * Nat.sqrt m + 58000 ∧
      m + 1 ≤ 2 * C.depthTwoGates.card + k_m ∧
      (2 ^ (D - 2) - 1) * k₀ ≤ ∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card ∧
      1039 * n ≤ 372 * s + 946 * k_m + 1318 * k₀ + 93 * 2 ^ D + 7600 * Nat.sqrt n + 232000 ∧
      2793 * n ≤ 1000 * s + 2544 * k_m + 3544 * k₀ + 250 * 2 ^ D + 20431 * Nat.sqrt n + 623656 := by
  intro D hD r w T k_m k₀ n F
  obtain ⟨hD6, _, hkm_ub, hkm_le_m, hres⟩ :=
    prime_m_exact_deg_two_pow_ore_resistant hm_prime hm
  have hsq_ge : 64 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  have h2D_ge64 : 64 ≤ 2 ^ D :=
    le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) hD6)
  have h2D_le_sqrtm : 2 ^ D ≤ Nat.sqrt m := Nat.pow_log_le_self 2 (by omega)
  have h2D_le_sqrtn : 2 ^ D ≤ Nat.sqrt n :=
    le_trans h2D_le_sqrtm (Nat.sqrt_le_sqrt (by dsimp [n, tagTotalVars]; omega))
  -- Exact packing `n = k₀ * 2 ^ D + m % (2 ^ D - 1)`!
  have hn_decomp : n = k₀ * 2 ^ D + m % (2 ^ D - 1) := by
    have hdiv : (2 ^ D - 1) * k₀ + m % (2 ^ D - 1) = m := Nat.div_add_mod m (2 ^ D - 1)
    have hmul_comm : (2 ^ D - 1) * k₀ = k₀ * (2 ^ D - 1) := mul_comm _ _
    have hadd : k₀ * (2 ^ D - 1) + k₀ = k₀ * 2 ^ D := by
      calc k₀ * (2 ^ D - 1) + k₀ = k₀ * ((2 ^ D - 1) + 1) := by ring
        _ = k₀ * 2 ^ D := by rw [Nat.sub_add_cancel (by omega)]
    change m + k₀ = k₀ * 2 ^ D + m % (2 ^ D - 1)
    omega
  have hmod_lt : m % (2 ^ D - 1) < 2 ^ D - 1 := Nat.mod_lt m (by omega)
  have hk₀_eq_div : k₀ = n / 2 ^ D := by
    rw [hn_decomp, mul_comm k₀ (2 ^ D), Nat.mul_add_div (by omega : 0 < 2 ^ D),
      Nat.div_eq_of_lt (by omega : m % (2 ^ D - 1) < 2 ^ D), add_zero]
  have hn_pack : n ≤ k₀ * 2 ^ D + 2 ^ D := by omega
  have hk₀_le_3sqrt : k₀ ≤ 3 * Nat.sqrt n := by
    have hsq_le : Nat.sqrt m ≤ Nat.sqrt n := Nat.sqrt_le_sqrt (by dsimp [n, tagTotalVars]; omega)
    have h2D1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ, mul_comm]
    have hsq_lt : Nat.sqrt m < 2 * 2 ^ D := h2D1 ▸ Nat.lt_pow_succ_log_self (by norm_num) (Nat.sqrt m)
    have hsq_le_2 : Nat.sqrt m ≤ 2 * (2 ^ D - 1) + 1 := by omega
    have hm_lt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
    have hk₀_mul : k₀ * (2 ^ D - 1) ≤ m := Nat.div_mul_le_self m (2 ^ D - 1)
    have hle : k₀ ≤ 3 * Nat.sqrt m := by
      by_contra hgt
      have hge : 3 * Nat.sqrt m + 1 ≤ k₀ := by omega
      have hlb : (3 * Nat.sqrt m + 1) * (2 ^ D - 1) ≤ m :=
        le_trans (Nat.mul_le_mul_right _ hge) hk₀_mul
      have hlb2 : (3 * Nat.sqrt m + 1) * (2 * (2 ^ D - 1)) ≤ 2 * m := by linarith
      nlinarith only [hsq_ge, hsq_le_2, hm_lt, hlb2]
    omega
  refine ⟨hD6, hk₀_eq_div, hk₀_le_3sqrt, h2D_le_sqrtn, hkm_ub, fun {s} C hdepth hcomp => ?_⟩
  let _instF : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  have hm0 : m ≠ 0 := by omega
  have hfin : Module.finrank F2 (GaloisField 2 m) = m := GaloisField.finrank 2 hm0
  -- Zero-padding embedding `ι : GaloisField 2 m →ₗ[F2] (Fin n → F2)` setting all tag bits `y = 0`!
  let pad : (Fin m → F2) →ₗ[F2] (Fin n → F2) :=
    { toFun := fun v i => if hi : i.val < m then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v => by funext i; by_cases hi : i.val < m <;> simp [hi]
      map_smul' := fun c v => by funext i; by_cases hi : i.val < m <;> simp [hi] }
  let ι : GaloisField 2 m →ₗ[F2] (Fin n → F2) := pad.comp e.toLinearMap
  have hF_restrict : (fun x : GaloisField 2 m => F (ι x)) =
      fun x : GaloisField 2 m => Algebra.trace F2 (GaloisField 2 m) (x ^ (2 ^ (2 ^ D) - 1)) := by
    funext x
    dsimp only [F, tagTraceFn, tagAugFn]
    have hproj : (fun i : Fin m => ι x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m _)⟩) =
        e x := by
      funext i
      change (if hi : i.val < m then e x ⟨i.val, hi⟩ else 0) = e x i
      rw [dif_pos i.isLt]
    have htags0 : (∑ t : Fin (tagCount m D), monom (tagBlock m D hD t) (ι x)) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      refine Finset.prod_eq_zero (tagIdx_mem_tagBlock hD t) ?_
      change (if hi : (tagIdx m D t).val < m then e x ⟨(tagIdx m D t).val, hi⟩ else 0) = 0
      rw [dif_neg (by dsimp [tagIdx]; omega)]
    rw [hproj, e.symm_apply_apply, htags0, add_zero]
  have hf_ddr : IsDirectionalDegResistant (fun x : GaloisField 2 m => F (ι x)) k_m (2 ^ D - 2) := by
    rw [hF_restrict]; exact hres
  have hf_dp : SqFreePoly.divPowMod2 (topForm (2 ^ D) F) k₀ ≠ 0 :=
    tagTraceFn_divPowMod2_ne_zero hD e
  have hcomb := depth_D_multilayer_combined_bound C ι hD (by rw [hfin]; omega)
    (by rw [hfin]; exact hkm_le_m) (by rw [hfin]; rfl) hn_pack hf_ddr hf_dp hdepth hcomp
  rwa [hfin] at hcomb

end ExplicitCombinedWorldRecord

end DepthDMultiLayerBounds
