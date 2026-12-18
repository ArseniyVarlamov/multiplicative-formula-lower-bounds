import Mathlib.Tactic
import CircuitDiffFourier.DepthDMultiLayerKrawtchoukAndDividedPowerBounds
import CircuitDiffFourier.ExteriorFourFormAndExactFormulaBounds
import CircuitDiffFourier.HeavyLightSqrtLogAndPfaffianSeparationBounds

/-!
# Track 15 Module 33: Frobenius-Basis Divided Powers, Tag-Free `2.793 n` & Multi-Output `3.793 n` / `3.249 n`, Arbitrary-Depth Correlation & Over-Every-Field `q_ℓ`, Binary Christoffel–Darboux `2.3163 n`, and Arbitrary-Unbounded-Depth AM-GM `1.6887 n / 1.7326 n` & Multi-Output `2.50 n – 2.833 n` World Records

This module machine-verifies (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `maxHeartbeats`
overrides, 0 custom axioms, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]`
only) ALL headline Track 15 breakthroughs from Waves 11B, 12B, 13A, and 14A Prong 2.
-/

namespace FrobeniusMultiOutputAndArbDepthAMGM

open scoped BigOperators Polynomial
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit
  GeneralDegreeTraceOre SuperThreeHalvesMC CutSinkAndReadOnce SharedFormulaAndTwoCNF
  DepthDMultiLayerBounds ExteriorFourFormAndExactFormula HeavyLightSqrtLogAndPfaffian
open CircuitDiffFourier (anfCoeff anf_expansion anf_unique anfCoeff_add anfCoeff_sum_gen
  anfCoeff_const_mul monom DegLe degLe_mono degLe_add degLe_mul vecOfSet)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ============================================================================
    PART 1: 10-LINE FROBENIUS-BASIS DIVIDED-POWER THEOREM, TAG-FREE `2.793 n`,
            AND MULTI-OUTPUT `3.793 n` WORLD RECORD
    ============================================================================ -/

section Part1_FrobeniusDividedPower

/-! ### 1.1: Multi-Output `{∧, ⊕, 1}` Circuit Definition -/

/-- An arbitrary-depth multi-output `{∧, ⊕, 1}` Boolean circuit with `s` shared AND gates and `m`
output wires over any `F2`-vector space `K` (arbitrary fan-out, arbitrary skip edges, unlimited
free XOR/NOT). -/
structure MultiOutputAndXorCircuit (K : Type*) [AddCommGroup K] [Module F2 K] (m s : ℕ) where
  Lx : Fin s → (K →ₗ[F2] F2)
  Lp : Fin s → Fin s → F2
  Lc : Fin s → F2
  Rx : Fin s → (K →ₗ[F2] F2)
  Rp : Fin s → Fin s → F2
  Rc : Fin s → F2
  Ox : Fin m → (K →ₗ[F2] F2)
  Op : Fin m → Fin s → F2
  Oc : Fin m → F2
  hLp : ∀ i j : Fin s, i.val ≤ j.val → Lp i j = 0
  hRp : ∀ i j : Fin s, i.val ≤ j.val → Rp i j = 0

namespace MultiOutputAndXorCircuit

variable {K : Type*} [AddCommGroup K] [Module F2 K] {m s : ℕ}
  (C : MultiOutputAndXorCircuit K m s)

/-- Underlying single-output `AndXorCircuit` formed by taking the `F2`-linear combination `v` of
the `m` output wires (with identical internal AND-gate DAG!). -/
def toSingleOutput (v : Fin m → F2) : AndXorCircuit K s where
  Lx := C.Lx
  Lp := C.Lp
  Lc := C.Lc
  Rx := C.Rx
  Rp := C.Rp
  Rc := C.Rc
  Ox := ∑ j : Fin m, v j • C.Ox j
  Op := fun i => ∑ j : Fin m, v j * C.Op j i
  Oc := ∑ j : Fin m, v j * C.Oc j
  hLp := C.hLp
  hRp := C.hRp

/-- Canonical zero-output single-output view sharing the exact internal DAG of `C`. -/
def baseCircuit : AndXorCircuit K s := C.toSingleOutput 0

/-- Output value of gate `i : Fin s` on input `x : K`. -/
def evalGate (x : K) (i : Fin s) : F2 := C.baseCircuit.evalGate x i

/-- Evaluation of the `j`-th output wire (`j : Fin m`) on input `x : K`. -/
def evalOut (x : K) (j : Fin m) : F2 :=
  C.Ox j x + (∑ i : Fin s, C.Op j i * C.evalGate x i) + C.Oc j

/-- Full vector output `K → (Fin m → F2)`. -/
def evalVec (x : K) : Fin m → F2 := fun j => C.evalOut x j

lemma toSingleOutput_evalGate (v : Fin m → F2) (x : K) (i : Fin s) :
    (C.toSingleOutput v).evalGate x i = C.evalGate x i := by
  have hnat : ∀ k : ℕ, (C.toSingleOutput v).evalGateNat x k = C.baseCircuit.evalGateNat x k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [AndXorCircuit.evalGateNat, AndXorCircuit.evalGateNat]
      by_cases hk : k < s
      · simp only [hk, ↓reduceDIte]
        have hL : (∑ j : Fin s, if j.val < k then (C.toSingleOutput v).Lp ⟨k, hk⟩ j *
              (C.toSingleOutput v).evalGateNat x j.val else 0) =
            ∑ j : Fin s, if j.val < k then C.baseCircuit.Lp ⟨k, hk⟩ j *
              C.baseCircuit.evalGateNat x j.val else 0 :=
          Finset.sum_congr rfl fun j _ => by
            split_ifs with hlt
            · rw [ih j.val hlt]; rfl
            · rfl
        have hR : (∑ j : Fin s, if j.val < k then (C.toSingleOutput v).Rp ⟨k, hk⟩ j *
              (C.toSingleOutput v).evalGateNat x j.val else 0) =
            ∑ j : Fin s, if j.val < k then C.baseCircuit.Rp ⟨k, hk⟩ j *
              C.baseCircuit.evalGateNat x j.val else 0 :=
          Finset.sum_congr rfl fun j _ => by
            split_ifs with hlt
            · rw [ih j.val hlt]; rfl
            · rfl
        rw [hL, hR]; rfl
      · simp [hk]
  exact hnat i.val

lemma toSingleOutput_eval (v : Fin m → F2) (x : K) :
    (C.toSingleOutput v).eval x = ∑ j : Fin m, v j * C.evalOut x j := by
  unfold AndXorCircuit.eval evalOut
  simp_rw [toSingleOutput_evalGate]
  simp only [toSingleOutput, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hswap : (∑ i : Fin s, (∑ j : Fin m, v j * C.Op j i) * C.evalGate x i) =
      ∑ j : Fin m, ∑ i : Fin s, v j * (C.Op j i * C.evalGate x i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hswap]
  simp_rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma toSingleOutput_gateDepth (v : Fin m → F2) (i : Fin s) :
    (C.toSingleOutput v).gateDepth i = C.baseCircuit.gateDepth i := by
  have hnat : ∀ k : ℕ, (C.toSingleOutput v).gateDepthNat k = C.baseCircuit.gateDepthNat k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [AndXorCircuit.gateDepthNat, AndXorCircuit.gateDepthNat]
      by_cases hk : k < s
      · simp only [hk, ↓reduceDIte]
        congr 1
        refine Finset.sup_congr rfl fun j _ => ?_
        by_cases hlt : j.val < k
        · simp only [hlt, true_and]
          change (if C.Lp ⟨k, hk⟩ j ≠ 0 ∨ C.Rp ⟨k, hk⟩ j ≠ 0 then (C.toSingleOutput v).gateDepthNat j.val else 0) =
            if C.Lp ⟨k, hk⟩ j ≠ 0 ∨ C.Rp ⟨k, hk⟩ j ≠ 0 then C.baseCircuit.gateDepthNat j.val else 0
          split_ifs
          · exact ih j.val hlt
          · rfl
        · simp [hlt]
      · simp [hk]
  exact hnat i.val

lemma toSingleOutput_gatesOfDepth (v : Fin m → F2) (l : ℕ) :
    (C.toSingleOutput v).gatesOfDepth l = C.baseCircuit.gatesOfDepth l := by
  ext i; simp [AndXorCircuit.gatesOfDepth, C.toSingleOutput_gateDepth]

lemma toSingleOutput_depthOneGates (v : Fin m → F2) :
    (C.toSingleOutput v).depthOneGates = C.baseCircuit.depthOneGates := by
  ext i; simp [AndXorCircuit.depthOneGates, C.toSingleOutput_gateDepth]

lemma toSingleOutput_depthTwoGates (v : Fin m → F2) :
    (C.toSingleOutput v).depthTwoGates = C.baseCircuit.depthTwoGates := by
  ext i; simp [AndXorCircuit.depthTwoGates, C.toSingleOutput_gateDepth]

lemma toSingleOutput_depthGeTwoGates (v : Fin m → F2) :
    (C.toSingleOutput v).depthGeTwoGates = C.baseCircuit.depthGeTwoGates := by
  ext i; simp [AndXorCircuit.depthGeTwoGates, AndXorCircuit.depthGtGates, C.toSingleOutput_gateDepth]

lemma toSingleOutput_hasDepthAtMost (v : Fin m → F2) {D : ℕ}
    (hD : HasDepthAtMost C.baseCircuit D) : HasDepthAtMost (C.toSingleOutput v) D := by
  rw [AndXorCircuit.hasDepthAtMost_iff_gateDepth_le] at hD ⊢
  intro i; rw [C.toSingleOutput_gateDepth]; exact hD i

lemma toSingleOutput_isSink (v : Fin m → F2) (i : Fin s) :
    (C.toSingleOutput v).IsSink i ↔ C.baseCircuit.IsSink i := Iff.rfl

lemma toSingleOutput_isUpwardClosed (v : Fin m → F2) (B : Finset (Fin s)) :
    (C.toSingleOutput v).IsUpwardClosed B ↔ C.baseCircuit.IsUpwardClosed B := Iff.rfl

lemma toSingleOutput_cutSinks (v : Fin m → F2) (A : Finset (Fin s)) :
    (C.toSingleOutput v).cutSinks A = C.baseCircuit.cutSinks A := rfl

end MultiOutputAndXorCircuit

/-! ### 1.2: Commuting Square-Zero Divided Powers & Exterior Pullback Over Any Ring `R` -/

section CommRingExteriorDivPow

/-- Binomial expansion `(a + b)^k = b^k + k • (a * b^(k - 1))` for commuting `a, b` with `a^2 = 0`. -/
private lemma comm_sq_zero_add_pow {A : Type*} [Ring A] {a b : A}
    (hcomm : Commute a b) (ha2 : a * a = 0) :
    ∀ k : ℕ, 1 ≤ k → (a + b) ^ k = b ^ k + k • (a * b ^ (k - 1)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp [add_comm]
  | succ k hk ih =>
    rw [pow_succ', ih]
    have h1 : (a + b) * (b ^ k + k • (a * b ^ (k - 1))) =
        a * b ^ k + a * (k • (a * b ^ (k - 1))) + b * b ^ k + b * (k • (a * b ^ (k - 1))) := by
      simp only [mul_add, add_mul]; abel
    rw [h1]
    have hzero : a * (k • (a * b ^ (k - 1))) = 0 := by
      calc a * (k • (a * b ^ (k - 1)))
          = a * ((k : A) * (a * b ^ (k - 1))) := by rw [nsmul_eq_mul]
        _ = (k : A) * ((a * a) * b ^ (k - 1)) := by
            rw [← mul_assoc a, ← Nat.cast_comm, mul_assoc, mul_assoc]
        _ = 0 := by rw [ha2, zero_mul, mul_zero]
    have hbk : b * b ^ (k - 1) = b ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hswap : b * (k • (a * b ^ (k - 1))) = k • (a * b ^ k) := by
      calc b * (k • (a * b ^ (k - 1)))
          = b * ((k : A) * (a * b ^ (k - 1))) := by rw [nsmul_eq_mul]
        _ = (k : A) * ((b * a) * b ^ (k - 1)) := by
            rw [← mul_assoc b, ← Nat.cast_comm, mul_assoc, mul_assoc]
        _ = (k : A) * (a * (b * b ^ (k - 1))) := by rw [← hcomm.eq, mul_assoc]
        _ = k • (a * b ^ k) := by rw [hbk, nsmul_eq_mul]
    rw [hzero, add_zero, hswap, ← pow_succ', show k + 1 - 1 = k by omega, succ_nsmul']
    abel

private lemma pairwise_commute_of_forall {ι A : Type*} [Ring A] {t : ι → A}
    (hcomm : ∀ i j : ι, Commute (t i) (t j)) (P : Finset ι) :
    (P : Set ι).Pairwise (Function.onFun Commute t) :=
  fun i _ j _ _ => hcomm i j

/-- Elementary symmetric divided power `∑_{P ⊆ I, |P| = k} ∏_{i ∈ P} t i` of pairwise commuting
elements in any ring `A`. -/
private def elemSymmComm {ι A : Type*} [DecidableEq ι] [Ring A] (I : Finset ι) (t : ι → A)
    (hcomm : ∀ i j : ι, Commute (t i) (t j)) (k : ℕ) : A :=
  ∑ P ∈ I.powersetCard k, P.noncommProd t (pairwise_commute_of_forall hcomm P)

/-- Fundamental factorial identity `(∑_{i ∈ I} t i)^k = k! • elemSymmComm I t hcomm k` for any
pairwise-commuting square-zero family `t : ι → A` in any ring `A`. -/
private lemma pow_sum_eq_factorial_smul_elemSymmComm {ι A : Type*} [DecidableEq ι] [Ring A]
    (I : Finset ι) (t : ι → A)
    (hcomm : ∀ i j : ι, Commute (t i) (t j))
    (hsq : ∀ i ∈ I, t i * t i = 0) :
    ∀ k : ℕ, (∑ i ∈ I, t i) ^ k = k.factorial • elemSymmComm I t hcomm k := by
  induction I using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero =>
      simp only [pow_zero, elemSymmComm, Finset.powersetCard_zero, Finset.sum_singleton,
        Nat.factorial_zero, one_smul]
      exact (Finset.noncommProd_empty t _).symm
    | succ k =>
      have hemp : (∅ : Finset ι).powersetCard (k + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [elemSymmComm, hemp]
  | insert a I ha ih =>
    intro k
    have hsqI : ∀ i ∈ I, t i * t i = 0 := fun i hi => hsq i (Finset.mem_insert_of_mem hi)
    have hsqa : t a * t a = 0 := hsq a (Finset.mem_insert_self a I)
    have hcomm_sum : Commute (t a) (∑ i ∈ I, t i) :=
      Commute.sum_right I t (t a) (fun i _ => hcomm a i)
    cases k with
    | zero =>
      simp only [pow_zero, elemSymmComm, Finset.powersetCard_zero, Finset.sum_singleton,
        Nat.factorial_zero, one_smul]
      exact (Finset.noncommProd_empty t _).symm
    | succ k =>
      rw [Finset.sum_insert ha, comm_sq_zero_add_pow hcomm_sum hsqa (k + 1) (by omega),
        Nat.add_sub_cancel, ih hsqI (k + 1), ih hsqI k]
      -- Expand `elemSymmComm (insert a I) t hcomm (k + 1)` via `Finset.powersetCard_succ_insert`!
      unfold elemSymmComm
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · have hdisj_img :
            (∑ P ∈ (I.powersetCard k).image (insert a),
              P.noncommProd t (pairwise_commute_of_forall hcomm P)) =
            t a * ∑ P ∈ I.powersetCard k, P.noncommProd t (pairwise_commute_of_forall hcomm P) := by
          rw [Finset.sum_image, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun P hP => ?_
            have haP : a ∉ P := fun hm => ha ((Finset.mem_powersetCard.mp hP).1 hm)
            exact Finset.noncommProd_insert_of_notMem P a t _ haP
          · intro P₁ hP₁ P₂ hP₂ hEq
            have ha1 : a ∉ P₁ := fun hm => ha ((Finset.mem_powersetCard.mp hP₁).1 hm)
            have ha2 : a ∉ P₂ := fun hm => ha ((Finset.mem_powersetCard.mp hP₂).1 hm)
            rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, hEq]
        have hmul_k : (k + 1) • (t a * k.factorial •
              ∑ P ∈ I.powersetCard k, P.noncommProd t (pairwise_commute_of_forall hcomm P)) =
            (k + 1).factorial • (t a *
              ∑ P ∈ I.powersetCard k, P.noncommProd t (pairwise_commute_of_forall hcomm P)) := by
          set S := ∑ P ∈ I.powersetCard k, P.noncommProd t (pairwise_commute_of_forall hcomm P)
          calc (k + 1) • (t a * k.factorial • S)
              = ((k + 1 : ℕ) : A) * (t a * ((k.factorial : ℕ) : A) * S) := by
                  simp only [nsmul_eq_mul, mul_assoc]
            _ = ((k + 1 : ℕ) : A) * (((k.factorial : ℕ) : A) * t a * S) := by
                  rw [Nat.cast_comm (k.factorial) (t a)]
            _ = (((k + 1) * k.factorial : ℕ) : A) * (t a * S) := by
                  rw [Nat.cast_mul]; simp only [mul_assoc]
            _ = (k + 1).factorial • (t a * S) := by
                  rw [← Nat.factorial_succ, nsmul_eq_mul]
        rw [hdisj_img, smul_add, hmul_k]
      · rw [Finset.disjoint_left]
        intro P hP1 hP2
        rcases Finset.mem_image.mp hP2 with ⟨Q, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hP1).1 (Finset.mem_insert_self a Q))

/-- Product of two canonical basis elements in `ExtForm n R`. -/
private lemma extForm_eSet_mul {R : Type*} [CommRing R] {n : ℕ} (A B : Finset (Fin n)) :
    (ExtForm.eSet (K := R) A) * (ExtForm.eSet (K := R) B) =
      if Disjoint A B then (wedgeSign A B : R) • ExtForm.eSet (A ∪ B) else 0 := by
  ext S
  rw [ExtForm.mul_coeff]
  by_cases hdisj : Disjoint A B
  · rw [if_pos hdisj, ExtForm.smul_coeff, ExtForm.eSet_coeff]
    by_cases hS : S = A ∪ B
    · subst hS
      rw [if_pos rfl, mul_one, Finset.sum_eq_single A]
      · rw [ExtForm.eSet_coeff, if_pos rfl, Finset.union_sdiff_cancel_left hdisj,
          ExtForm.eSet_coeff, if_pos rfl, mul_one, mul_one]
      · intro T _ hTA
        rw [ExtForm.eSet_coeff, if_neg hTA, mul_zero, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) hnot
    · rw [if_neg hS, mul_zero]
      refine Finset.sum_eq_zero fun T hT => ?_
      by_cases hTA : T = A
      · rw [hTA]
        have hST : S \ A ≠ B := fun hEq => hS (by
          rw [← hEq, Finset.union_sdiff_of_subset (hTA ▸ Finset.mem_powerset.mp hT)])
        simp_rw [ExtForm.eSet_coeff]; rw [if_neg hST, mul_zero]
      · rw [ExtForm.eSet_coeff, if_neg hTA, mul_zero, zero_mul]
  · rw [if_neg hdisj, ExtForm.zero_coeff]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hTA : T = A
    · rw [hTA]
      have hST : S \ A ≠ B := fun hEq => hdisj (by rw [← hEq]; exact disjoint_sdiff_self_right)
      simp_rw [ExtForm.eSet_coeff]; rw [if_neg hST, mul_zero]
    · rw [ExtForm.eSet_coeff, if_neg hTA, mul_zero, zero_mul]

/-- Every even-degree basis term `c • eSet A` commutes with every other even-degree basis term. -/
private lemma extForm_even_term_comm {R : Type*} [CommRing R] {n d : ℕ} (hd : Even d)
    (ω : ExtForm n R) (A B : Finset (Fin n)) :
    Commute (if A.card = d then ω.coeff A • ExtForm.eSet A else (0 : ExtForm n R))
            (if B.card = d then ω.coeff B • ExtForm.eSet B else (0 : ExtForm n R)) := by
  by_cases hA : A.card = d <;> by_cases hB : B.card = d
  · rw [if_pos hA, if_pos hB]
    change (ω.coeff A • ExtForm.eSet A) * (ω.coeff B • ExtForm.eSet B) =
      (ω.coeff B • ExtForm.eSet B) * (ω.coeff A • ExtForm.eSet A)
    have hha : ExtForm.IsHomog d (ω.coeff A • ExtForm.eSet A) :=
      ExtForm.isHomog_smul _ (hA ▸ ExtForm.isHomog_eSet A)
    have hhb : ExtForm.IsHomog d (ω.coeff B • ExtForm.eSet B) :=
      ExtForm.isHomog_smul _ (hB ▸ ExtForm.isHomog_eSet B)
    rw [ExtForm.mul_comm_of_isHomog hhb hha]
    rcases hd with ⟨m, rfl⟩
    have h1 : (((-1 : ℤ) ^ ((m + m) * (m + m)) : ℤ) : R) = 1 := by
      have hev : (m + m) * (m + m) = 2 * (2 * m * m) := by ring
      rw [hev, pow_mul]; norm_num
    rw [h1, one_smul]
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

/-- Signed `k`-th divided power in `ExtForm n R` for an even-degree (`d ≥ 1`) homogeneous form
over ANY commutative ring `R`. -/
private def extDivPow {R : Type*} [CommRing R] {n : ℕ} (d : ℕ) (hd : Even d)
    (ω : ExtForm n R) (k : ℕ) : ExtForm n R :=
  elemSymmComm ((Finset.univ : Finset (Fin n)).powersetCard d)
    (fun B => if B.card = d then ω.coeff B • ExtForm.eSet B else 0)
    (extForm_even_term_comm hd ω) k

/-- Every homogeneous `d`-form equals the sum of its `d`-element basis terms. -/
private lemma extForm_eq_sum_powersetCard {R : Type*} [CommRing R] {n d : ℕ}
    {ω : ExtForm n R} (hω : ExtForm.IsHomog d ω) :
    ω = ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      (if B.card = d then ω.coeff B • ExtForm.eSet B else 0) := by
  ext S
  rw [ExtForm.sum_coeff]
  by_cases hS : S.card = d
  · have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard d :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩
    rw [Finset.sum_eq_single S]
    · simp [hS]
    · intro B hB hne
      have hBc : B.card = d := (Finset.mem_powersetCard.mp hB).2
      rw [if_pos hBc, ExtForm.smul_coeff, ExtForm.eSet_coeff, if_neg hne.symm, mul_zero]
    · intro hnot; exact absurd hSmem hnot
  · rw [hω S hS]
    symm
    refine Finset.sum_eq_zero fun B hB => ?_
    have hBc : B.card = d := (Finset.mem_powersetCard.mp hB).2
    have hne : S ≠ B := fun h => hS (h ▸ hBc)
    rw [if_pos hBc, ExtForm.smul_coeff, ExtForm.eSet_coeff, if_neg hne, mul_zero]

/-- Exact factorial identity `k! • extDivPow d hd ω k = ω ^ k` in `ExtForm n R` over ANY
commutative ring `R` whenever `ω` is homogeneous of even positive degree `d`. -/
private lemma factorial_smul_extDivPow {R : Type*} [CommRing R] {n d : ℕ}
    (hd_even : Even d) (hd_pos : 1 ≤ d) {ω : ExtForm n R} (hω : ExtForm.IsHomog d ω) (k : ℕ) :
    k.factorial • extDivPow d hd_even ω k = ω ^ k := by
  unfold extDivPow
  conv_rhs => rw [extForm_eq_sum_powersetCard hω]
  symm
  refine pow_sum_eq_factorial_smul_elemSymmComm _ _ _ ?_ k
  intro B hB
  have hBc : B.card = d := (Finset.mem_powersetCard.mp hB).2
  rw [if_pos hBc, ExtForm.smul_mul_assoc', ExtForm.mul_smul_comm', extForm_eSet_mul]
  have hnot_disj : ¬ Disjoint B B := by
    rw [disjoint_self, Finset.bot_eq_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at hBc
    omega
  rw [if_neg hnot_disj, smul_zero, smul_zero]

/-- Functorial ring homomorphism `extMap φ : ExtForm n R →+* ExtForm n R'` induced by any ring
homomorphism `φ : R →+* R'`. -/
private def extMap {R R' : Type*} [CommRing R] [CommRing R'] {n : ℕ} (φ : R →+* R') :
    ExtForm n R →+* ExtForm n R' where
  toFun ω := ⟨fun S => φ (ω.coeff S)⟩
  map_one' := by
    ext S; simp only [ExtForm.one_coeff]; split_ifs <;> simp
  map_mul' a b := by
    ext S
    simp only [ExtForm.mul_coeff, map_sum, map_mul, map_intCast]
  map_zero' := by ext S; simp
  map_add' a b := by ext S; simp

@[simp] private lemma extMap_coeff {R R' : Type*} [CommRing R] [CommRing R'] {n : ℕ}
    (φ : R →+* R') (ω : ExtForm n R) (S : Finset (Fin n)) :
    (extMap φ ω).coeff S = φ (ω.coeff S) := rfl

private lemma extMap_smul {R R' : Type*} [CommRing R] [CommRing R'] {n : ℕ}
    (φ : R →+* R') (c : R) (ω : ExtForm n R) :
    extMap φ (c • ω) = φ c • extMap φ ω := by
  ext S; simp

private lemma extMap_eSet {R R' : Type*} [CommRing R] [CommRing R'] {n : ℕ}
    (φ : R →+* R') (S : Finset (Fin n)) :
    extMap φ (ExtForm.eSet S) = ExtForm.eSet S := by
  ext T; simp only [extMap_coeff, ExtForm.eSet_coeff]; split_ifs <;> simp

private lemma extMap_extDivPow {R R' : Type*} [CommRing R] [CommRing R'] {n d : ℕ}
    (φ : R →+* R') (hd : Even d) (ω : ExtForm n R) (k : ℕ) :
    extMap φ (extDivPow d hd ω k) = extDivPow d hd (extMap φ ω) k := by
  unfold extDivPow elemSymmComm
  rw [map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [map_noncommProd]
  refine Finset.noncommProd_congr rfl (fun B _ => ?_) _
  split_ifs with hB
  · rw [extMap_smul, extMap_eSet]; rfl
  · simp

/-- Over any commutative ring `K` of characteristic 2, `extDivPow d hd ω k` agrees on every subset
`U` with the unsigned unordered-partition formula `∑ P ∈ unorderedPart U k, ∏ B ∈ P, ω.coeff B`. -/
private lemma extDivPow_coeff_charTwo {K : Type*} [CommRing K] [CharP K 2] {n d : ℕ}
    (hd_even : Even d) (hd_pos : 1 ≤ d) {ω : ExtForm n K} (hω : ExtForm.IsHomog d ω)
    (k : ℕ) (U : Finset (Fin n)) :
    (extDivPow d hd_even ω k).coeff U =
      ∑ P ∈ SqFreePoly.unorderedPart U k, ∏ B ∈ P, ω.coeff B := by
  have hm1 : (-1 : K) = 1 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have h11 : (1 : K) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
    exact (add_eq_zero_iff_eq_neg.mp h11).symm
  have hws1 : ∀ A B : Finset (Fin n), (wedgeSign A B : K) = 1 := fun A B => by
    unfold wedgeSign; rw [Int.cast_pow, Int.cast_neg, Int.cast_one, hm1, one_pow]
  -- Evaluate `P.noncommProd` for any `P ⊆ powersetCard d`!
  have hprod_eval : ∀ (P : Finset (Finset (Fin n))),
      (∀ B ∈ P, B.card = d) →
      P.noncommProd (fun B => if B.card = d then ω.coeff B • ExtForm.eSet B else 0)
        (pairwise_commute_of_forall (extForm_even_term_comm hd_even ω) P) =
      if (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) then
        (∏ B ∈ P, ω.coeff B) • ExtForm.eSet (P.biUnion id)
      else 0 := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.noncommProd_empty]
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
        Finset.prod_empty, Finset.biUnion_empty, one_smul]
      ext S; simp
    | insert A P hAP ih =>
      intro hcard
      have hAc : A.card = d := hcard A (Finset.mem_insert_self A P)
      have hPc : ∀ B ∈ P, B.card = d := fun B hB => hcard B (Finset.mem_insert_of_mem hB)
      rw [Finset.noncommProd_insert_of_notMem P A _ _ hAP, ih hPc, if_pos hAc]
      by_cases hPdisj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y
      · rw [if_pos hPdisj, ExtForm.smul_mul_assoc', ExtForm.mul_smul_comm', extForm_eSet_mul,
          smul_smul, Finset.prod_insert hAP, Finset.biUnion_insert, id_eq]
        by_cases hAdisj : Disjoint A (P.biUnion id)
        · have hall : ∀ X ∈ insert A P, ∀ Y ∈ insert A P, X ≠ Y → Disjoint X Y := by
            intro X hX Y hY hne
            rcases Finset.mem_insert.mp hX with rfl | hXP <;>
              rcases Finset.mem_insert.mp hY with rfl | hYP
            · exact absurd rfl hne
            · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem id hYP) hAdisj
            · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem id hXP) hAdisj).symm
            · exact hPdisj X hXP Y hYP hne
          rw [if_pos hAdisj, if_pos hall, hws1, one_smul]
        · have hnotall : ¬ (∀ X ∈ insert A P, ∀ Y ∈ insert A P, X ≠ Y → Disjoint X Y) := by
            intro hall
            apply hAdisj
            rw [Finset.disjoint_biUnion_right]
            intro B hBP
            exact hall A (Finset.mem_insert_self A P) B (Finset.mem_insert_of_mem hBP)
              (fun h => hAP (h ▸ hBP))
          rw [if_neg hAdisj, if_neg hnotall, smul_zero]
      · rw [if_neg hPdisj, mul_zero]
        have hnotall : ¬ (∀ X ∈ insert A P, ∀ Y ∈ insert A P, X ≠ Y → Disjoint X Y) := by
          intro hall; apply hPdisj
          intro X hX Y hY hne
          exact hall X (Finset.mem_insert_of_mem hX) Y (Finset.mem_insert_of_mem hY) hne
        rw [if_neg hnotall]
  unfold extDivPow elemSymmComm
  rw [ExtForm.sum_coeff]
  -- Match nonzero terms on both sides: `P ∈ (univ.powersetCard d).powersetCard k` with pairwise
  -- disjoint union `U` vs `P ∈ unorderedPart U k` with all blocks of card `d`.
  have hLHS :
      (∑ P ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).powersetCard k,
        (P.noncommProd (fun B => if B.card = d then ω.coeff B • ExtForm.eSet B else 0)
          (pairwise_commute_of_forall (extForm_even_term_comm hd_even ω) P)).coeff U) =
      ∑ P ∈ (SqFreePoly.unorderedPart U k).filter (fun P => ∀ B ∈ P, B.card = d),
        ∏ B ∈ P, ω.coeff B := by
    trans ∑ P ∈ (((Finset.univ : Finset (Fin n)).powersetCard d).powersetCard k).filter
        (fun P => (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧ P.biUnion id = U),
        ∏ B ∈ P, ω.coeff B
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun P hP => ?_
      have hPc : ∀ B ∈ P, B.card = d := fun B hB =>
        (Finset.mem_powersetCard.mp ((Finset.mem_powersetCard.mp hP).1 hB)).2
      rw [hprod_eval P hPc]
      by_cases hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
      · rw [if_pos hdisj, ExtForm.smul_coeff, ExtForm.eSet_coeff]
        by_cases hU : P.biUnion id = U
        · rw [if_pos hU.symm, if_pos ⟨hdisj, hU⟩, mul_one]
        · rw [if_neg (Ne.symm hU), if_neg (fun h => hU h.2), mul_zero]
      · rw [if_neg hdisj, if_neg (fun h => hdisj h.1), ExtForm.zero_coeff]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext P
      simp only [Finset.mem_filter, Finset.mem_powersetCard, SqFreePoly.unorderedPart,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hPsub, hPk⟩, hdisj, hU⟩
        have hPc : ∀ B ∈ P, B.card = d := fun B hB => (Finset.mem_powersetCard.mp (hPsub hB)).2
        have hne : ∅ ∉ P := fun h0 => by have := hPc ∅ h0; simp at this; omega
        exact ⟨⟨hPk, hne, hdisj, hU⟩, hPc⟩
      · rintro ⟨⟨hPk, _, hdisj, hU⟩, hPc⟩
        exact ⟨⟨fun B hB => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hPc B hB⟩, hPk⟩,
          hdisj, hU⟩
  rw [hLHS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases hPc : ∀ B ∈ P, B.card = d
  · rw [if_pos hPc]
  · rw [if_neg hPc]
    push Not at hPc
    rcases hPc with ⟨B, hBP, hBne⟩
    exact (Finset.prod_eq_zero hBP (hω B hBne)).symm

private lemma finset_sort_pairwise_lt {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hgen : ∀ L : List (Fin n), L.Pairwise (· ≤ ·) → L.Nodup → L.Pairwise (· < ·) := by
    intro L
    induction L with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons a L ih =>
      intro hle hnd
      rcases List.pairwise_cons.mp hle with ⟨ha_le, hL_le⟩
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hL_nd⟩
      exact List.pairwise_cons.mpr ⟨fun b hb => lt_of_le_of_ne (ha_le b hb) (fun h => ha_not (h ▸ hb)),
        ih hL_le hL_nd⟩
  exact hgen _ (Finset.pairwise_sort S (· ≤ ·)) (Finset.sort_nodup S (· ≤ ·))

/-- Linear 1-form `v_i = ∑ j, M i j • eSet {j}` associated to row `i` of matrix `M`. -/
private def rowOneForm {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    ExtForm n R :=
  ∑ j : Fin n, M i j • ExtForm.eSet {j}

private lemma rowOneForm_isHomog {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i : Fin n) : ExtForm.IsHomog 1 (rowOneForm M i) :=
  ExtForm.isHomog_sum fun j _ => ExtForm.isHomog_smul _ (by simpa using ExtForm.isHomog_eSet {j})

/-- Ordered wedge product of `rowOneForm M i` along a list `L : List (Fin n)`. -/
private def pullList {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    List (Fin n) → ExtForm n R
  | [] => 1
  | i :: L => rowOneForm M i * pullList M L

private lemma pullList_isHomog {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    ∀ L : List (Fin n), ExtForm.IsHomog L.length (pullList M L)
  | [] => by
    intro S hS; simp only [pullList, ExtForm.one_coeff, List.length_nil] at hS ⊢
    exact if_neg (fun h => hS (by rw [h]; rfl))
  | i :: L => by
    simpa [pullList, List.length_cons, add_comm] using
      ExtForm.isHomog_mul (rowOneForm_isHomog M i) (pullList_isHomog M L)

/-- Helper: inserting a single element `i` into a sorted list `L` in `pullList M` produces either `0`
(if `i ∈ L`) or `(-1)^{#{j ∈ L | j < i}} • pullList M (orderedInsert i L)`. -/
private lemma rowOneForm_mul_pullList {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i : Fin n) :
    ∀ (L : List (Fin n)), L.Pairwise (· < ·) →
      rowOneForm M i * pullList M L =
        if i ∉ L then
          (((-1 : ℤ) ^ (L.countP (fun j => decide (j < i))) : ℤ) : R) •
            pullList M (L.orderedInsert (· ≤ ·) i)
        else 0 := by
  intro L
  induction L with
  | nil =>
    intro _
    simp [pullList]
  | cons a L ih =>
    intro hpair
    rcases List.pairwise_cons.mp hpair with ⟨haL, hLpair⟩
    by_cases hia : i < a
    · have hni : i ∉ a :: L := by
        simp only [List.mem_cons, not_or]
        exact ⟨ne_of_lt hia, fun hm => not_lt_of_gt (haL i hm) hia⟩
      have hcnt : (a :: L).countP (fun j => decide (j < i)) = 0 := by
        rw [List.countP_eq_zero]
        intro j hj
        simp only [List.mem_cons] at hj
        simp only [decide_eq_true_eq]
        rcases hj with rfl | hjL
        · exact not_lt_of_gt hia
        · exact not_lt_of_gt (lt_trans hia (haL j hjL))
      have hins : (a :: L).orderedInsert (· ≤ ·) i = i :: a :: L := by
        simp [List.orderedInsert, le_of_lt hia]
      rw [if_pos hni, hcnt, hins]; simp [pullList]
    · by_cases heq : i = a
      · subst heq
        have hmem : i ∈ i :: L := List.mem_cons_self ..
        rw [if_neg (not_not.mpr hmem), pullList, ← mul_assoc,
          ExtForm.mul_self_eq_zero_of_isHomog_one (rowOneForm_isHomog M i), zero_mul]
      · have hai : a < i := lt_of_le_of_ne (not_lt.mp hia) (Ne.symm heq)
        have hswap : rowOneForm M i * rowOneForm M a = -(rowOneForm M a * rowOneForm M i) := by
          rw [ExtForm.mul_comm_of_isHomog (rowOneForm_isHomog M a) (rowOneForm_isHomog M i)]
          simp
        rw [pullList, ← mul_assoc, hswap, neg_mul, mul_assoc, ih hLpair]
        have hins : (a :: L).orderedInsert (· ≤ ·) i = a :: L.orderedInsert (· ≤ ·) i := by
          simp [List.orderedInsert, not_le.mpr hai]
        by_cases hiL : i ∉ L
        · have hni : i ∉ a :: L := by
            simp only [List.mem_cons, not_or]; exact ⟨heq, hiL⟩
          rw [if_pos hiL, if_pos hni, hins, pullList, ExtForm.mul_smul_comm', ← neg_smul,
            List.countP_cons, decide_eq_true hai, if_pos rfl]
          congr 1
          rw [pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]
          ring
        · have hmem : i ∈ a :: L := List.mem_cons_of_mem a (not_not.mp hiL)
          rw [if_neg hiL, if_neg (not_not.mpr hmem), mul_zero, neg_zero]

/-- Pullback of a basis set `eSet S` under matrix `M : Matrix (Fin n) (Fin n) R`. -/
private def pullBasis {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (S : Finset (Fin n)) : ExtForm n R :=
  pullList M (S.sort (· ≤ ·))

private lemma sort_insert_eq_orderedInsert {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (ha : a ∉ S) :
    (insert a S).sort (· ≤ ·) = (S.sort (· ≤ ·)).orderedInsert (· ≤ ·) a := by
  have h1 : ((insert a S).sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have h2 : ((S.sort (· ≤ ·)).orderedInsert (· ≤ ·) a).Pairwise (· ≤ ·) :=
    (Finset.pairwise_sort S (· ≤ ·)).orderedInsert a _
  have hperm : ((insert a S).sort (· ≤ ·)).Perm ((S.sort (· ≤ ·)).orderedInsert (· ≤ ·) a) := by
    refine (List.Perm.trans ?_ (List.perm_orderedInsert (· ≤ ·) a (S.sort (· ≤ ·))).symm)
    have hnd1 : ((insert a S).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hnd2 : (a :: S.sort (· ≤ ·)).Nodup :=
      List.nodup_cons.mpr ⟨by rwa [Finset.mem_sort], Finset.sort_nodup _ _⟩
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
    simp [Finset.mem_sort]
  exact hperm.eq_of_pairwise' h1 h2

private lemma rowOneForm_mul_pullBasis {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i : Fin n) (U : Finset (Fin n)) :
    rowOneForm M i * pullBasis M U =
      if i ∉ U then (wedgeSign {i} U : R) • pullBasis M (insert i U) else 0 := by
  unfold pullBasis
  have hlt : (U.sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_pairwise_lt U
  rw [rowOneForm_mul_pullList M i (U.sort (· ≤ ·)) hlt]
  have hmem : (i ∉ U.sort (· ≤ ·)) ↔ i ∉ U := by rw [Finset.mem_sort]
  by_cases hiU : i ∉ U
  · rw [if_pos (hmem.mpr hiU), if_pos hiU, sort_insert_eq_orderedInsert i U hiU]
    congr 1
    unfold wedgeSign invCount
    congr 2
    -- `countP (· < i) (U.sort) = |({i} ×ˢ U).filter (fun p => p.2 < p.1)|`!
    have hcnt : (U.sort (· ≤ ·)).countP (fun j => decide (j < i)) =
        (U.filter (fun j => j < i)).card := by
      have hnd := Finset.sort_nodup U (· ≤ ·)
      rw [List.countP_eq_length_filter]
      have hto : ((U.sort (· ≤ ·)).filter (fun j => decide (j < i))).toFinset =
          U.filter (fun j => j < i) := by
        ext j; simp
      rw [← hto, List.toFinset_card_of_nodup (hnd.filter _)]
    rw [hcnt]
    refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjU, hji⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, hjU⟩, hji⟩
    · intro j₁ _ j₂ _ hEq; exact congrArg Prod.snd hEq
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hltp⟩
      rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
      rw [Finset.mem_singleton] at hp1
      exact ⟨p.2, Finset.mem_filter.mpr ⟨hp2, hp1 ▸ hltp⟩, Prod.ext hp1.symm rfl⟩
  · rw [if_neg (fun h => hiU (hmem.mp h)), if_neg hiU]

private lemma pullBasis_mul_pullBasis {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (T U : Finset (Fin n)) :
    pullBasis M T * pullBasis M U =
      if Disjoint T U then (wedgeSign T U : R) • pullBasis M (T ∪ U) else 0 := by
  -- Induct on `T.sort (· ≤ ·)`!
  have hgen : ∀ (L : List (Fin n)), L.Pairwise (· < ·) →
      pullList M L * pullBasis M U =
        if Disjoint L.toFinset U then
          (wedgeSign L.toFinset U : R) • pullBasis M (L.toFinset ∪ U)
        else 0 := by
    intro L
    induction L with
    | nil =>
      intro _
      simp [pullList, wedgeSign, invCount_empty_left]
    | cons a L ih =>
      intro hpair
      rcases List.pairwise_cons.mp hpair with ⟨haL, hLpair⟩
      have ha_notL : a ∉ L.toFinset := by
        simp only [List.mem_toFinset]
        intro hm; exact lt_irrefl a (haL a hm)
      rw [pullList, mul_assoc, ih hLpair]
      by_cases hLU : Disjoint L.toFinset U
      · rw [if_pos hLU, ExtForm.mul_smul_comm', rowOneForm_mul_pullBasis]
        have hdisj_iff : Disjoint (insert a L.toFinset) U ↔ a ∉ L.toFinset ∪ U := by
          rw [Finset.disjoint_insert_left, Finset.mem_union, not_or]
          exact ⟨fun h => ⟨ha_notL, h.1⟩, fun h => ⟨h.2, hLU⟩⟩
        rw [List.toFinset_cons]
        by_cases ha_not : a ∉ L.toFinset ∪ U
        · rw [if_pos ha_not, if_pos (hdisj_iff.mpr ha_not), smul_smul, Finset.insert_union]
          congr 1
          have hinv_aL : invCount {a} L.toFinset = 0 := by
            unfold invCount
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p hp
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            rw [Finset.mem_singleton] at h1
            rw [List.mem_toFinset] at h2
            rw [h1]; exact not_lt_of_gt (haL p.2 h2)
          have hcnt : invCount (insert a L.toFinset) U =
              invCount L.toFinset U + invCount {a} (L.toFinset ∪ U) := by
            have h1 : insert a L.toFinset = {a} ∪ L.toFinset := by rw [Finset.singleton_union]
            rw [h1, invCount_union_left (Finset.disjoint_singleton_left.mpr ha_notL) U,
              invCount_union_right {a} hLU, hinv_aL, zero_add, add_comm]
          unfold wedgeSign
          rw [← Int.cast_mul, ← pow_add, hcnt]
        · rw [if_neg ha_not, if_neg (fun h => ha_not (hdisj_iff.mp h)), smul_zero]
      · rw [if_neg hLU, mul_zero, List.toFinset_cons]
        have hnot : ¬ Disjoint (insert a L.toFinset) U := fun h =>
          hLU (Disjoint.mono_left (Finset.subset_insert a _) h)
        rw [if_neg hnot]
  have h := hgen (T.sort (· ≤ ·)) (finset_sort_pairwise_lt T)
  have hto : (T.sort (· ≤ ·)).toFinset = T := by ext x; simp
  rw [hto] at h
  exact h

/-- Exterior-algebra pullback ring homomorphism `Λ(M) : ExtForm n R →+* ExtForm n R` induced by
any `n × n` matrix `M : Matrix (Fin n) (Fin n) R` over ANY commutative ring `R`. -/
private def extPullback {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    ExtForm n R →+* ExtForm n R where
  toFun ω := ∑ S : Finset (Fin n), ω.coeff S • pullBasis M S
  map_one' := by
    rw [Finset.sum_eq_single ∅]
    · simp [pullBasis, pullList]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  map_mul' a b := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ExtForm.smul_mul_assoc', ExtForm.mul_smul_comm',
      pullBasis_mul_pullBasis, smul_smul]
    -- Reindex pairs `(T, U)` with `Disjoint T U` by `(S := T ∪ U, T ⊆ S)`!
    have hLHS :
        (∑ S : Finset (Fin n), (a * b).coeff S • pullBasis M S) =
        ∑ S : Finset (Fin n), ∑ T ∈ S.powerset,
          ((wedgeSign T (S \ T) : R) * a.coeff T * b.coeff (S \ T)) • pullBasis M S := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [ExtForm.mul_coeff, Finset.sum_smul]
    rw [hLHS]
    have hsig :
        (∑ S : Finset (Fin n), ∑ T ∈ S.powerset,
          ((wedgeSign T (S \ T) : R) * a.coeff T * b.coeff (S \ T)) • pullBasis M S) =
        ∑ q ∈ (Finset.univ : Finset (Finset (Fin n))).sigma (fun S => S.powerset),
          ((wedgeSign q.2 (q.1 \ q.2) : R) * a.coeff q.2 * b.coeff (q.1 \ q.2)) • pullBasis M q.1 := by
      exact (Finset.sum_sigma (Finset.univ : Finset (Finset (Fin n))) (fun S => S.powerset)
        (fun q => ((wedgeSign q.2 (q.1 \ q.2) : R) * a.coeff q.2 * b.coeff (q.1 \ q.2)) • pullBasis M q.1)).symm
    rw [hsig]
    trans ∑ p ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
        (fun p => Disjoint p.1 p.2),
        (a.coeff p.1 * b.coeff p.2 * (wedgeSign p.1 p.2 : R)) • pullBasis M (p.1 ∪ p.2)
    · refine Finset.sum_bij (fun q _ => (q.2, q.1 \ q.2)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, disjoint_sdiff_self_right⟩
      · intro q₁ hq₁ q₂ hq₂ hEq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hq₁ hq₂
        have hfst : q₁.2 = q₂.2 := congrArg Prod.fst hEq
        have hsnd : q₁.1 \ q₁.2 = q₂.1 \ q₂.2 := congrArg Prod.snd hEq
        have h1 : q₁.1 = q₂.1 := by
          rw [← Finset.union_sdiff_of_subset hq₁, ← Finset.union_sdiff_of_subset hq₂, hsnd, hfst]
        exact Sigma.ext h1 (heq_of_eq hfst)
      · intro p hp
        have hdisj : Disjoint p.1 p.2 := (Finset.mem_filter.mp hp).2
        refine ⟨⟨p.1 ∪ p.2, p.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and]
          exact Finset.subset_union_left
        · exact Prod.ext rfl (Finset.union_sdiff_cancel_left hdisj)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hq
        rw [Finset.union_sdiff_of_subset hq]
        congr 1; ring
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
      by_cases hd : Disjoint T U
      · rw [if_pos hd, if_pos hd, smul_smul]
      · rw [if_neg hd, if_neg hd, smul_zero]
  map_zero' := by simp
  map_add' a b := by
    simp only [ExtForm.add_coeff, add_smul, Finset.sum_add_distrib]

private lemma extPullback_smul {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (c : R) (ω : ExtForm n R) : extPullback M (c • ω) = c • extPullback M ω := by
  change (∑ S : Finset (Fin n), (c * ω.coeff S) • pullBasis M S) =
    c • ∑ S : Finset (Fin n), ω.coeff S • pullBasis M S
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => by rw [mul_smul]

private lemma extPullback_eSet {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (S : Finset (Fin n)) : extPullback M (ExtForm.eSet S) = pullBasis M S := by
  change (∑ T : Finset (Fin n), (if T = S then (1 : R) else 0) • pullBasis M T) = pullBasis M S
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT; simp [hT]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma extPullback_isHomog {R : Type*} [CommRing R] {n d : ℕ} (M : Matrix (Fin n) (Fin n) R)
    {ω : ExtForm n R} (hω : ExtForm.IsHomog d ω) : ExtForm.IsHomog d (extPullback M ω) := by
  change ExtForm.IsHomog d (∑ S : Finset (Fin n), ω.coeff S • pullBasis M S)
  refine ExtForm.isHomog_sum fun S _ => ?_
  by_cases hS : S.card = d
  · refine ExtForm.isHomog_smul _ ?_
    have hlen : (S.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hS]
    exact hlen ▸ pullList_isHomog M (S.sort (· ≤ ·))
  · rw [hω S hS, zero_smul]; exact ExtForm.isHomog_zero d

private lemma extMap_extPullback {R R' : Type*} [CommRing R] [CommRing R'] {n : ℕ}
    (φ : R →+* R') (M : Matrix (Fin n) (Fin n) R) (ω : ExtForm n R) :
    extMap φ (extPullback M ω) = extPullback (Matrix.of fun i j => φ (M i j)) (extMap φ ω) := by
  have hrow : ∀ i : Fin n, extMap φ (rowOneForm M i) = rowOneForm (Matrix.of fun i j => φ (M i j)) i := by
    intro i; unfold rowOneForm; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [extMap_smul, extMap_eSet]; rfl
  have hlist : ∀ L : List (Fin n),
      extMap φ (pullList M L) = pullList (Matrix.of fun i j => φ (M i j)) L := by
    intro L; induction L with
    | nil => exact map_one _
    | cons i L ih => rw [pullList, pullList, map_mul, hrow, ih]
  change extMap φ (∑ S : Finset (Fin n), ω.coeff S • pullBasis M S) =
    ∑ S : Finset (Fin n), φ (ω.coeff S) • pullBasis (Matrix.of fun i j => φ (M i j)) S
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => by rw [extMap_smul, pullBasis, pullBasis, hlist]

private lemma extPullback_one {R : Type*} [CommRing R] {n : ℕ} (ω : ExtForm n R) :
    extPullback (1 : Matrix (Fin n) (Fin n) R) ω = ω := by
  have hrow : ∀ i : Fin n, rowOneForm (1 : Matrix (Fin n) (Fin n) R) i = ExtForm.eSet {i} := by
    intro i
    unfold rowOneForm
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hbasis : ∀ S : Finset (Fin n), pullBasis (1 : Matrix (Fin n) (Fin n) R) S = ExtForm.eSet S := by
    intro S
    have hgen : ∀ L : List (Fin n), L.Pairwise (· < ·) →
        pullList (1 : Matrix (Fin n) (Fin n) R) L = ExtForm.eSet L.toFinset := by
      intro L
      induction L with
      | nil =>
        intro _; ext T; simp [pullList]
      | cons a L ih =>
        intro hpair
        rcases List.pairwise_cons.mp hpair with ⟨haL, hLpair⟩
        change rowOneForm (1 : Matrix (Fin n) (Fin n) R) a * pullList (1 : Matrix (Fin n) (Fin n) R) L = _
        rw [hrow a, ih hLpair, extForm_eSet_mul, List.toFinset_cons]
        have hdisj : Disjoint ({a} : Finset (Fin n)) L.toFinset := by
          rw [Finset.disjoint_singleton_left, List.mem_toFinset]
          intro hm; exact lt_irrefl a (haL a hm)
        rw [if_pos hdisj, Finset.singleton_union]
        have hinv0 : invCount {a} L.toFinset = 0 := by
          unfold invCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          rw [Finset.mem_singleton] at h1
          rw [List.mem_toFinset] at h2
          rw [h1]; exact not_lt_of_gt (haL p.2 h2)
        unfold wedgeSign; rw [hinv0]; simp
    have h := hgen (S.sort (· ≤ ·)) (finset_sort_pairwise_lt S)
    have hto : (S.sort (· ≤ ·)).toFinset = S := by ext x; simp
    rwa [hto] at h
  change (∑ S : Finset (Fin n), ω.coeff S • pullBasis (1 : Matrix (Fin n) (Fin n) R) S) = ω
  simp_rw [hbasis]
  ext T
  rw [ExtForm.sum_coeff, Finset.sum_eq_single T]
  · simp
  · intro S _ hST; simp [hST.symm]
  · intro h; exact absurd (Finset.mem_univ T) h

private lemma extPullback_comp {R : Type*} [CommRing R] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) R) (ω : ExtForm n R) :
    extPullback N (extPullback M ω) = extPullback (M * N) ω := by
  have hrow : ∀ i : Fin n, extPullback N (rowOneForm M i) = rowOneForm (M * N) i := by
    intro i
    unfold rowOneForm
    rw [map_sum]
    have hstep : ∀ j : Fin n, extPullback N (M i j • ExtForm.eSet {j}) =
        ∑ k : Fin n, (M i j * N j k) • ExtForm.eSet {k} := fun j => by
      rw [extPullback_smul, extPullback_eSet, pullBasis]
      have hsort : ({j} : Finset (Fin n)).sort (· ≤ ·) = [j] := Finset.sort_singleton _ _
      rw [hsort]
      change M i j • (rowOneForm N j * 1) = _
      rw [mul_one, rowOneForm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [smul_smul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]
  have hlist : ∀ L : List (Fin n), extPullback N (pullList M L) = pullList (M * N) L := by
    intro L; induction L with
    | nil => exact map_one _
    | cons i L ih =>
      change extPullback N (rowOneForm M i * pullList M L) = rowOneForm (M * N) i * pullList (M * N) L
      rw [map_mul, hrow, ih]
  change extPullback N (∑ S : Finset (Fin n), ω.coeff S • pullBasis M S) =
    ∑ S : Finset (Fin n), ω.coeff S • pullBasis (M * N) S
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => by rw [extPullback_smul, pullBasis, pullBasis, hlist]

/-- Over a field `K`, any invertible matrix `M` (`M.det ≠ 0`) induces an injective exterior
pullback `extPullback M : ExtForm n K →+* ExtForm n K`! -/
private lemma extPullback_injective_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hdet : M.det ≠ 0) :
    Function.Injective (extPullback M) := by
  intro ω₁ ω₂ hEq
  have hinv := congrArg (extPullback M⁻¹) hEq
  rw [extPullback_comp, extPullback_comp, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
    extPullback_one, extPullback_one] at hinv
  exact hinv

/-- Over ANY commutative ring `K` of characteristic 2, the `J`-th coordinate of
`extPullback M (eSet I)` (`|I| = |J| = r`) equals the permutation sum
`∑ σ : Perm (Fin r), ∏ a : Fin r, M (I_a) (J_{σ a}) = Matrix.det (M[I, J])`! -/
private lemma extPullback_eSet_coeff_charTwo {K : Type*} [CommRing K] [CharP K 2] {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) K) {I J : Finset (Fin n)} (hI : I.card = r) (hJ : J.card = r) :
    (extPullback M (ExtForm.eSet I)).coeff J =
      ∑ σ : Equiv.Perm (Fin r),
        ∏ a : Fin r, M ((I.orderEmbOfFin hI) a) ((J.orderEmbOfFin hJ) (σ a)) := by
  have hm1 : (-1 : K) = 1 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have h11 : (1 : K) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
    exact (add_eq_zero_iff_eq_neg.mp h11).symm
  have hws1 : ∀ A B : Finset (Fin n), (wedgeSign A B : K) = 1 := fun A B => by
    unfold wedgeSign; rw [Int.cast_pow, Int.cast_neg, Int.cast_one, hm1, one_pow]
  -- Evaluate `pullList M L` for any list `L` by expanding the product of `rowOneForm`s!
  have hlist_coeff : ∀ (L : List (Fin n)) (S : Finset (Fin n)),
      (pullList M L).coeff S =
        ∑ f : Fin L.length → Fin n,
          if Function.Injective f ∧ Finset.univ.image f = S then
            ∏ a : Fin L.length, M (L.get a) (f a)
          else 0 := by
    intro L
    induction L with
    | nil =>
      intro S
      simp only [pullList, ExtForm.one_coeff, List.length_nil]
      rw [Finset.sum_eq_single Fin.elim0]
      · simp only [Function.Injective, IsEmpty.forall_iff, true_and, Finset.univ_eq_empty,
          Finset.image_empty, Finset.prod_empty]
        by_cases hS : S = ∅
        · subst hS; simp
        · simp [hS, Ne.symm hS]
      · intro f _ hf; exact absurd (Subsingleton.elim f Fin.elim0) hf
      · intro h; exact absurd (Finset.mem_univ _) h
    | cons i L ih =>
      intro S
      rw [pullList, rowOneForm, Finset.sum_mul, ExtForm.sum_coeff]
      simp_rw [ExtForm.smul_mul_assoc', ExtForm.smul_coeff, ExtForm.mul_coeff]
      have hterm : ∀ j : Fin n,
          M i j * (∑ T ∈ S.powerset, (wedgeSign T (S \ T) : K) * (ExtForm.eSet {j}).coeff T *
            (pullList M L).coeff (S \ T)) =
          if j ∈ S then M i j * (pullList M L).coeff (S.erase j) else 0 := fun j => by
        by_cases hjS : j ∈ S
        · rw [if_pos hjS, Finset.sum_eq_single {j}]
          · rw [hws1, one_mul, ExtForm.eSet_coeff, if_pos rfl, one_mul, Finset.sdiff_singleton_eq_erase]
          · intro T _ hT; rw [ExtForm.eSet_coeff, if_neg hT, mul_zero, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hjS)) hnot
        · rw [if_neg hjS]
          have h0 : (∑ T ∈ S.powerset, (wedgeSign T (S \ T) : K) * (ExtForm.eSet {j}).coeff T *
              (pullList M L).coeff (S \ T)) = 0 := by
            refine Finset.sum_eq_zero fun T hT => ?_
            have hne : T ≠ {j} := fun h =>
              hjS ((Finset.mem_powerset.mp hT) (h ▸ Finset.mem_singleton_self j))
            rw [ExtForm.eSet_coeff, if_neg hne, mul_zero, zero_mul]
          rw [h0, mul_zero]
      simp_rw [hterm, ih]
      -- Rewrite as a sum over `(j, g) : Fin n × (Fin L.length → Fin n)` and transport via `Fin.cons`!
      have hpair :
          (∑ j : Fin n, if j ∈ S then
              M i j * ∑ g : Fin L.length → Fin n,
                if Function.Injective g ∧ Finset.univ.image g = S.erase j then
                  ∏ a : Fin L.length, M (L.get a) (g a)
                else 0
            else 0) =
          ∑ p : Fin n × (Fin L.length → Fin n),
            if p.1 ∈ S ∧ Function.Injective p.2 ∧ Finset.univ.image p.2 = S.erase p.1 then
              M i p.1 * ∏ a : Fin L.length, M (L.get a) (p.2 a)
            else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjS : j ∈ S
        · rw [if_pos hjS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          by_cases hg : Function.Injective g ∧ Finset.univ.image g = S.erase j
          · rw [if_pos hg, if_pos ⟨hjS, hg⟩]
          · rw [if_neg hg, if_neg (fun h => hg h.2), mul_zero]
        · rw [if_neg hjS]
          symm; refine Finset.sum_eq_zero fun g _ => by rw [if_neg (fun h => hjS h.1)]
      rw [hpair]
      refine Finset.sum_bij (fun p _ => Fin.cons (α := fun _ => Fin n) p.1 p.2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ _ p₂ _ hEq
        refine Prod.ext ?_ ?_
        · simpa using congrFun hEq 0
        · funext a; simpa using congrFun hEq a.succ
      · intro f _
        exact ⟨(f 0, fun a => f a.succ), Finset.mem_univ _,
          funext fun a => Fin.cases rfl (fun _ => rfl) a⟩
      · intro p _
        have hcond :
            (p.1 ∈ S ∧ Function.Injective p.2 ∧ Finset.univ.image p.2 = S.erase p.1) ↔
            (Function.Injective (Fin.cons (α := fun _ => Fin n) p.1 p.2) ∧
              Finset.univ.image (Fin.cons (α := fun _ => Fin n) p.1 p.2) = S) := by
          have himg : Finset.univ.image (Fin.cons (α := fun _ => Fin n) p.1 p.2) =
              insert p.1 (Finset.univ.image p.2) := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
            exact ⟨fun h => by rcases h with h0 | ⟨a, ha⟩; exact Or.inl h0.symm; exact Or.inr ⟨a, ha⟩,
              fun h => by rcases h with rfl | ⟨a, ha⟩; exact Or.inl rfl; exact Or.inr ⟨a, ha⟩⟩
          constructor
          · rintro ⟨hpS, hinj, hpeq⟩
            refine ⟨?_, by rw [himg, hpeq, Finset.insert_erase hpS]⟩
            intro a b
            refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
            · intro _; rfl
            · intro h
              simp only [Fin.cons_zero, Fin.cons_succ] at h
              have hm : p.1 ∈ S.erase p.1 := hpeq ▸ Finset.mem_image.mpr ⟨b', Finset.mem_univ _, h.symm⟩
              exact absurd hm (Finset.notMem_erase _ _)
            · intro h
              simp only [Fin.cons_zero, Fin.cons_succ] at h
              have hm : p.1 ∈ S.erase p.1 := hpeq ▸ Finset.mem_image.mpr ⟨a', Finset.mem_univ _, h⟩
              exact absurd hm (Finset.notMem_erase _ _)
            · intro h
              simp only [Fin.cons_succ] at h
              exact congrArg Fin.succ (hinj h)
          · rintro ⟨hinj, hfeq⟩
            have hpS : p.1 ∈ S := hfeq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
            have hp_not : p.1 ∉ Finset.univ.image p.2 := by
              intro hm
              rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
              have := hinj (show Fin.cons (α := fun _ => Fin n) p.1 p.2 a.succ =
                Fin.cons (α := fun _ => Fin n) p.1 p.2 0 from ha)
              exact Fin.succ_ne_zero a this
            refine ⟨hpS, fun a b hab => Fin.succ_inj.mp (hinj (by simpa using hab)), ?_⟩
            rw [← hfeq, himg, Finset.erase_insert hp_not]
        by_cases hc : p.1 ∈ S ∧ Function.Injective p.2 ∧ Finset.univ.image p.2 = S.erase p.1
        · rw [if_pos hc, if_pos (hcond.mp hc)]
          symm
          exact Fin.prod_univ_succ (fun a : Fin (i :: L).length =>
            M ((i :: L).get a) (Fin.cons (α := fun _ => Fin n) p.1 p.2 a))
        · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h))]
  rw [extPullback_eSet, pullBasis, hlist_coeff]
  have hlen : (I.sort (· ≤ ·)).length = r := by rw [Finset.length_sort, hI]
  -- Biject surviving injective `f : Fin (I.sort).length → Fin n` with image `J` against `σ : Perm (Fin r)`!
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (σ : Equiv.Perm (Fin r)) _ =>
      fun a : Fin (I.sort (· ≤ ·)).length => (J.orderEmbOfFin hJ) (σ (Fin.cast hlen a)))
    ?_ ?_ ?_ ?_ |>.symm
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro a b hab
      exact (Fin.cast_inj hlen).mp (σ.injective ((J.orderEmbOfFin hJ).injective hab))
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem J hJ _
      · intro hxJ
        obtain ⟨b, hb⟩ : ∃ b : Fin r, (J.orderEmbOfFin hJ) b = x := by
          have hmem : x ∈ Set.range (J.orderEmbOfFin hJ) := by
            rw [Finset.range_orderEmbOfFin]; exact hxJ
          exact hmem
        exact ⟨Fin.cast hlen.symm (σ.symm b), by
          have hcc : Fin.cast hlen (Fin.cast hlen.symm (σ.symm b)) = σ.symm b := Fin.ext rfl
          rw [hcc, σ.apply_symm_apply, hb]⟩
  · intro σ₁ _ σ₂ _ hEq
    refine Equiv.ext fun a => ?_
    have h1 := congrFun hEq (Fin.cast hlen.symm a)
    have hcc : Fin.cast hlen (Fin.cast hlen.symm a) = a := Fin.ext rfl
    rw [hcc] at h1
    exact (J.orderEmbOfFin hJ).injective h1
  · intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hfinj, hfimg⟩
    -- Build `g : Fin r → Fin r` from `f` via `(J.orderEmbOfFin hJ)`!
    have hmemJ : ∀ a : Fin r, f (Fin.cast hlen.symm a) ∈ Set.range (J.orderEmbOfFin hJ) := fun a => by
      rw [Finset.range_orderEmbOfFin, ← hfimg]
      exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    choose g hg using hmemJ
    have hginj : Function.Injective g := fun a b hab => by
      have h1 : f (Fin.cast hlen.symm a) = f (Fin.cast hlen.symm b) := by
        rw [← hg a, ← hg b, hab]
      exact (Fin.cast_inj hlen.symm).mp (hfinj h1)
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    refine ⟨σ, Finset.mem_univ σ, ?_⟩
    funext a
    change (J.orderEmbOfFin hJ) (g (Fin.cast hlen a)) = f a
    rw [hg]; simp
  · intro σ _
    refine Fintype.prod_equiv (Fin.castOrderIso hlen).toEquiv.symm _ _ fun a => ?_
    have hget : ∀ b : Fin r, (I.sort (· ≤ ·)).get (Fin.cast hlen.symm b) = (I.orderEmbOfFin hI) b := by
      -- Both maps are strictly increasing bijections `Fin r → I`, hence identical!
      let f₁ : Fin r → Fin n := fun b => (I.sort (· ≤ ·)).get (Fin.cast hlen.symm b)
      let f₂ : Fin r → Fin n := fun b => (I.orderEmbOfFin hI) b
      have hf₁_mono : StrictMono f₁ := fun x y hxy => by
        have hlt := (List.pairwise_iff_get.mp (finset_sort_pairwise_lt I))
          (Fin.cast hlen.symm x) (Fin.cast hlen.symm y) hxy
        exact hlt
      have hf₂_mono : StrictMono f₂ := (I.orderEmbOfFin hI).strictMono
      have himg : Finset.univ.image f₁ = Finset.univ.image f₂ := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, f₁, f₂]
        constructor
        · rintro ⟨b, rfl⟩
          have hzI : (I.sort (· ≤ ·)).get (Fin.cast hlen.symm b) ∈ I := by
            rw [← Finset.mem_sort (r := (· ≤ ·))]; exact List.get_mem _ _
          have hmem : (I.sort (· ≤ ·)).get (Fin.cast hlen.symm b) ∈ Set.range (I.orderEmbOfFin hI) := by
            rw [Finset.range_orderEmbOfFin]; exact hzI
          exact hmem
        · rintro ⟨b, rfl⟩
          have hzI : (I.orderEmbOfFin hI) b ∈ I.sort (· ≤ ·) := by
            rw [Finset.mem_sort]; exact Finset.orderEmbOfFin_mem I hI b
          rcases List.mem_iff_get.mp hzI with ⟨k, hk⟩
          exact ⟨Fin.cast hlen k, by
            have hcc : Fin.cast hlen.symm (Fin.cast hlen k) = k := Fin.ext rfl
            rw [hcc, hk]⟩
      have hfg : ∀ (m : ℕ) (hm : m < r), f₁ ⟨m, hm⟩ = f₂ ⟨m, hm⟩ := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm
          -- Both `f₁ ⟨m, hm⟩` and `f₂ ⟨m, hm⟩` lie in the common image and avoid `{f₁ j | j < m}`!
          have h12 : f₁ ⟨m, hm⟩ ≤ f₂ ⟨m, hm⟩ := by
            have hmem : f₂ ⟨m, hm⟩ ∈ Finset.univ.image f₁ := himg ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ _)
            rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
            have hkm : m ≤ k.val := by
              by_contra hlt
              have hklt : k.val < m := by omega
              have heq := ih k.val hklt k.isLt
              have hlt2 : f₂ k < f₂ ⟨m, hm⟩ := hf₂_mono hklt
              rw [← heq, hk] at hlt2
              exact lt_irrefl _ hlt2
            rw [← hk]
            exact hf₁_mono.monotone hkm
          have h21 : f₂ ⟨m, hm⟩ ≤ f₁ ⟨m, hm⟩ := by
            have hmem : f₁ ⟨m, hm⟩ ∈ Finset.univ.image f₂ := himg.symm ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ _)
            rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
            have hkm : m ≤ k.val := by
              by_contra hlt
              have hklt : k.val < m := by omega
              have heq := ih k.val hklt k.isLt
              have hlt1 : f₁ k < f₁ ⟨m, hm⟩ := hf₁_mono hklt
              rw [heq, hk] at hlt1
              exact lt_irrefl _ hlt1
            rw [← hk]
            exact hf₂_mono.monotone hkm
          exact le_antisymm h12 h21
      intro b; exact hfg b.val b.isLt
    have hcc : Fin.cast hlen (Fin.cast hlen.symm a) = a := Fin.ext rfl
    change M ((I.orderEmbOfFin hI) a) ((J.orderEmbOfFin hJ) (σ a)) =
      M ((I.sort (· ≤ ·)).get (Fin.cast hlen.symm a)) ((J.orderEmbOfFin hJ) (σ (Fin.cast hlen (Fin.cast hlen.symm a))))
    rw [hget a, hcc]

end CommRingExteriorDivPow

/-! ### 1.3: Torsion-Free Lift `S = ℤ[t]/(P(t))` & Equivariance Over `K = GaloisField 2 n` -/

section TorsionFreeLift

/-- For every `n ≥ 1`, there exists a torsion-free commutative ring `S` (`NoZeroSMulDivisors ℕ S`)
equipped with a surjective ring homomorphism `redS : S →+* GaloisField 2 n` (constructed in 20
lines as `AdjoinRoot P` for a monic integer lift `P ∈ ℤ[X]` of the minimal polynomial of a cyclic
generator of `(GaloisField 2 n)ˣ` — ZERO Witt rings!). -/
private lemma exists_torsionFree_lift_galoisField {n : ℕ} (_hn : 1 ≤ n) :
    ∃ (S : Type) (_ : CommRing S) (_ : NoZeroSMulDivisors ℕ S)
      (redS : S →+* GaloisField 2 n), Function.Surjective redS := by
  let K := GaloisField 2 n
  -- Pick a generator `g : Kˣ` of the finite cyclic group `Kˣ`, and set `θ := (g : K)`.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let θ : K := (g : K)
  have hp_int : IsIntegral F2 θ := Algebra.IsIntegral.isIntegral θ
  let p : F2[X] := minpoly F2 θ
  have hp_monic : p.Monic := minpoly.monic hp_int
  let d : ℕ := p.natDegree
  -- Lift `p : F2[X]` coefficientwise to a monic integer polynomial `P : ℤ[X]` of degree `d`!
  let P : ℤ[X] := (∑ i ∈ Finset.range d, Polynomial.C ((p.coeff i).val : ℤ) * Polynomial.X ^ i) +
    Polynomial.X ^ d
  have hsum_deg :
      (∑ i ∈ Finset.range d, Polynomial.C ((p.coeff i).val : ℤ) * Polynomial.X ^ i).degree <
      (Polynomial.X ^ d : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    have hgen : ∀ (I : Finset ℕ), (∀ i ∈ I, i < d) →
        (∑ i ∈ I, Polynomial.C ((p.coeff i).val : ℤ) * Polynomial.X ^ i).degree < (d : WithBot ℕ) := by
      intro I
      induction I using Finset.induction_on with
      | empty =>
        intro _
        simp
      | insert a I ha ih =>
        intro hlt
        rw [Finset.sum_insert ha]
        have ha_lt : (Polynomial.C ((p.coeff a).val : ℤ) * Polynomial.X ^ a).degree < (d : WithBot ℕ) :=
          lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le a _)
            (WithBot.coe_lt_coe.mpr (hlt a (Finset.mem_insert_self a I)))
        have hI_lt : (∑ i ∈ I, Polynomial.C ((p.coeff i).val : ℤ) * Polynomial.X ^ i).degree < (d : WithBot ℕ) :=
          ih fun i hi => hlt i (Finset.mem_insert_of_mem hi)
        exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ha_lt hI_lt)
    exact hgen (Finset.range d) fun i hi => Finset.mem_range.mp hi
  have hP_monic : P.Monic := by
    dsimp only [P]
    rw [add_comm]
    exact (Polynomial.monic_X_pow d).add_of_left hsum_deg
  have hP_map : P.map (Int.castRingHom F2) = p := by
    ext i
    rw [Polynomial.coeff_map]
    dsimp only [P]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hid : i < d
    · rw [if_neg (ne_of_lt hid), add_zero, Finset.sum_eq_single i]
      · rw [if_pos rfl]; simp
      · intro j _ hji; rw [if_neg hji.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hid) hnot
    · by_cases heq : i = d
      · rw [heq, if_pos rfl]
        have h0 : (∑ j ∈ Finset.range d, if d = j then ((p.coeff j).val : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => if_neg (ne_of_gt (Finset.mem_range.mp hj))
        rw [h0, zero_add, map_one]
        exact hp_monic.coeff_natDegree.symm
      · have hgt : d < i := by omega
        rw [if_neg heq, add_zero]
        have h0 : (∑ j ∈ Finset.range d, if i = j then ((p.coeff j).val : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => if_neg (ne_of_gt (lt_trans (Finset.mem_range.mp hj) hgt))
        rw [h0, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
  let S : Type := AdjoinRoot P
  have hS_noZero : NoZeroSMulDivisors ℕ S := by
    let pb := AdjoinRoot.powerBasis' hP_monic
    refine ⟨fun {c x} hcx => ?_⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have hrepr : pb.basis.repr (c • x) = 0 := by rw [hcx, map_zero]
      apply pb.basis.repr.injective
      rw [map_zero]
      ext i
      have hi := congrArg (fun v : Fin pb.dim →₀ ℤ => v i) hrepr
      rw [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, Finsupp.zero_apply, nsmul_eq_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hc)
  have hP_eval : Polynomial.eval₂ (Int.castRingHom K) θ P = 0 := by
    have hcomp : Int.castRingHom K = (algebraMap F2 K).comp (Int.castRingHom F2) :=
      RingHom.ext fun z => by simp
    rw [hcomp, ← Polynomial.eval₂_map, hP_map]
    exact minpoly.aeval F2 θ
  let redS : S →+* K := AdjoinRoot.lift (Int.castRingHom K) θ hP_eval
  have hsurj : Function.Surjective redS := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by rw [map_zero, hx]⟩
    · let u : Kˣ := Units.mk0 x hx
      obtain ⟨k, hk⟩ := hg u
      -- In the finite group `Kˣ`, `g ^ k = u` for some `k : ℤ`, hence `g ^ m = u` for some `m : ℕ`!
      have hord_pos : 0 < orderOf g := orderOf_pos g
      let m : ℕ := (k % (orderOf g : ℤ)).toNat
      have hm_zpow : g ^ (m : ℤ) = u := by
        have hnonneg : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by positivity)
        have hm_eq : (m : ℤ) = k % (orderOf g : ℤ) := Int.toNat_of_nonneg hnonneg
        rw [hm_eq, zpow_mod_orderOf]; exact hk
      have hm_pow : θ ^ m = x := by
        have h1 : g ^ m = u := by simpa [zpow_natCast] using hm_zpow
        exact congrArg Units.val h1
      refine ⟨(AdjoinRoot.root P) ^ m, ?_⟩
      rw [map_pow, AdjoinRoot.lift_root, hm_pow]
  exact ⟨S, inferInstance, hS_noZero, redS, hsurj⟩

/-- **Exterior-Algebra Equivariance of `extDivPow` Over `K = GaloisField 2 n` (`extPullback_extDivPow_galoisField`):**
For EVERY `n ≥ 1`, EVERY even positive `d`, EVERY matrix `M : Fin n → Fin n → GaloisField 2 n`,
EVERY homogeneous `d`-form `ω : ExtForm n (GaloisField 2 n)`, and EVERY `k : ℕ`:
  `extPullback M (extDivPow d hd ω k) = extDivPow d hd (extPullback M ω) k`! -/
private lemma extPullback_extDivPow_galoisField {n d : ℕ} (hn : 1 ≤ n)
    (hd_even : Even d) (hd_pos : 1 ≤ d)
    (M : Matrix (Fin n) (Fin n) (GaloisField 2 n))
    {ω : ExtForm n (GaloisField 2 n)} (hω : ExtForm.IsHomog d ω) (k : ℕ) :
    extPullback M (extDivPow d hd_even ω k) = extDivPow d hd_even (extPullback M ω) k := by
  obtain ⟨S, instCR, instNoZero, redS, hsurj⟩ := exists_torsionFree_lift_galoisField hn
  -- Lift `M` to `Mlift : Matrix (Fin n) (Fin n) S` and `ω` to a homogeneous `d`-form `ωlift : ExtForm n S`!
  choose liftM hliftM using fun i j => hsurj (M i j)
  let Mlift : Matrix (Fin n) (Fin n) S := Matrix.of liftM
  choose liftC hliftC using fun T => hsurj (ω.coeff T)
  let ωlift : ExtForm n S := ⟨fun T => if T.card = d then liftC T else 0⟩
  have hωlift_homog : ExtForm.IsHomog d ωlift := fun T hT => if_neg hT
  have hωlift_red : extMap redS ωlift = ω := by
    ext T; simp only [extMap_coeff, ωlift]
    by_cases hT : T.card = d
    · rw [if_pos hT, hliftC T]
    · rw [if_neg hT, map_zero, hω T hT]
  have hMlift_red : (Matrix.of fun i j => redS (Mlift i j)) = M := by
    ext i j; exact hliftM i j
  -- Prove `extPullback Mlift (extDivPow d ωlift k) = extDivPow d (extPullback Mlift ωlift) k` over `S`
  -- by multiplying by `k!` and cancelling `k! ≠ 0` using `NoZeroSMulDivisors ℕ S`!
  have hfac_eq :
      k.factorial • extPullback Mlift (extDivPow d hd_even ωlift k) =
      k.factorial • extDivPow d hd_even (extPullback Mlift ωlift) k := by
    rw [← map_nsmul, factorial_smul_extDivPow hd_even hd_pos hωlift_homog k,
      map_pow, factorial_smul_extDivPow hd_even hd_pos (extPullback_isHomog Mlift hωlift_homog) k]
  have heq_S :
      extPullback Mlift (extDivPow d hd_even ωlift k) = extDivPow d hd_even (extPullback Mlift ωlift) k := by
    ext T
    have hT := congrArg (fun η : ExtForm n S => η.coeff T) hfac_eq
    change k.factorial • (extPullback Mlift (extDivPow d hd_even ωlift k)).coeff T =
      k.factorial • (extDivPow d hd_even (extPullback Mlift ωlift) k).coeff T at hT
    have hsub : k.factorial • ((extPullback Mlift (extDivPow d hd_even ωlift k)).coeff T -
        (extDivPow d hd_even (extPullback Mlift ωlift) k).coeff T) = 0 := by
      rw [smul_sub, hT, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (Nat.factorial_ne_zero k))
  have hred := congrArg (extMap redS) heq_S
  rw [extMap_extPullback, extMap_extDivPow, extMap_extDivPow, extMap_extPullback,
    hMlift_red, hωlift_red] at hred
  exact hred

end TorsionFreeLift

/-! ### 1.4: Moore Matrix `det = 1`, Cyclic `d`-Arc Form, & Theorem 1 -/

section FrobeniusTheoremOne

/-- Frobenius power of a finite sum in char 2: `(∑ j ∈ T, f j) ^ (2 ^ a) = ∑ j ∈ T, (f j) ^ (2 ^ a)`. -/
private lemma finset_sum_pow_two_pow_charTwo {K : Type*} [CommRing K] [CharP K 2] {ι : Type*}
    (T : Finset ι) (f : ι → K) (a : ℕ) :
    (∑ j ∈ T, f j) ^ (2 ^ a) = ∑ j ∈ T, (f j) ^ (2 ^ a) := by
  classical
  have hadd2 : ∀ u v : K, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v => by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    calc (u + v) ^ 2 = u ^ 2 + (2 : K) * (u * v) + v ^ 2 := by ring
      _ = u ^ 2 + v ^ 2 := by rw [h2, zero_mul, add_zero]
  have hadd2pow : ∀ (m : ℕ) (u v : K), (u + v) ^ (2 ^ m) = u ^ (2 ^ m) + v ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => intro u v; simp
    | succ m ihm =>
      intro u v
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ihm, hadd2]
  induction T using Finset.induction_on with
  | empty => simp [zero_pow (by positivity : 2 ^ a ≠ 0)]
  | insert x T hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd2pow, ih]

/-- In `GaloisField 2 n`, `x ^ (2 ^ n) = x` for every `x`. -/
private lemma galoisField_pow_two_pow_n {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) :
    x ^ (2 ^ n) = x := by
  let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn]
  rw [← hcard]
  exact FiniteField.pow_card x

/-- Consequently, `x ^ (2 ^ k) = x ^ (2 ^ (k % n))` in `GaloisField 2 n`. -/
private lemma galoisField_pow_two_pow_mod {n : ℕ} (hn : n ≠ 0) (x : GaloisField 2 n) (k : ℕ) :
    x ^ (2 ^ k) = x ^ (2 ^ (k % n)) := by
  have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
  have hmul : ∀ q : ℕ, x ^ (2 ^ (n * q)) = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, galoisField_pow_two_pow_n hn]
  conv_lhs => rw [← hdiv, pow_add, pow_mul, hmul (k / n)]

/-- Moore matrix `M_{i, j} := (e.symm (Pi.single j 1)) ^ (2 ^ i)` of any `F2`-basis
`e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)`. -/
private noncomputable def mooreMatrix {n : ℕ} (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)) :
    Matrix (Fin n) (Fin n) (GaloisField 2 n) :=
  fun i j => (e.symm (Pi.single j 1)) ^ (2 ^ i.val)

/-- **Moore Determinant Identity (`mooreMatrix_det_eq_one`):**
For EVERY `n ≥ 1` and EVERY `F2`-basis `e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)`:
`det (mooreMatrix e) = 1`! -/
private lemma mooreMatrix_det_eq_one {n : ℕ} (hn : 1 ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)) :
    (mooreMatrix e).det = 1 := by
  classical
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  let M : Matrix (Fin n) (Fin n) K := mooreMatrix e
  -- Step 1: `M.det ≠ 0` (any left-kernel vector `c` gives a deg `< 2^n` linearized polynomial
  -- vanishing on the basis `{b_j}`, hence on all of `K`, forcing `c = 0`!).
  have hdet_ne : M.det ≠ 0 := by
    intro hdet0
    have hdetT0 : M.transpose.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
    let Q : K[X] := ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (2 ^ i.val)
    have hQ_eval_zero : ∀ x : K, Q.eval x = 0 := by
      intro x
      have hx_expand : x = ∑ j : Fin n, (e x j) • e.symm (Pi.single j 1) := by
        have hvec : e x = ∑ j : Fin n, (e x j) • (Pi.single j (1 : F2) : Fin n → F2) := by
          funext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
          · intro h; exact absurd (Finset.mem_univ k) h
        calc x = e.symm (e x) := (e.symm_apply_apply x).symm
          _ = e.symm (∑ j : Fin n, (e x j) • Pi.single j 1) := congrArg e.symm hvec
          _ = ∑ j : Fin n, (e x j) • e.symm (Pi.single j 1) := by simp
      have hQ_lin : ∀ (u v : K), Q.eval (u + v) = Q.eval u + Q.eval v := fun u v => by
        dsimp only [Q]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hadd := finset_sum_pow_two_pow_charTwo ({0, 1} : Finset (Fin 2)) ![u, v] i.val
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        rw [Finset.sum_pair h01, Finset.sum_pair h01] at hadd
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hadd
        rw [hadd, mul_add]
      have hQ_zero : Q.eval 0 = 0 := by
        dsimp only [Q]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (by positivity : 2 ^ i.val ≠ 0), mul_zero]
      have hQ_smul : ∀ (a : F2) (u : K), Q.eval (a • u) = a • Q.eval u := fun a u => by
        rcases f2_eq_zero_or_one a with rfl | rfl
        · simpa using hQ_zero
        · simp
      have hQ_basis : ∀ j : Fin n, Q.eval (e.symm (Pi.single j 1)) = 0 := fun j => by
        have hj := congrFun hc_mul j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
        dsimp only [Q]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        convert hj using 2 with i
        dsimp only [M, mooreMatrix]; ring
      rw [hx_expand]
      have hsum_eval : ∀ (I : Finset (Fin n)),
          Q.eval (∑ j ∈ I, (e x j) • e.symm (Pi.single j 1)) =
          ∑ j ∈ I, (e x j) • Q.eval (e.symm (Pi.single j 1)) := by
        intro I; induction I using Finset.induction_on with
        | empty => simpa using hQ_zero
        | insert j I hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, hQ_lin, hQ_smul, ih]
      rw [hsum_eval]
      exact Finset.sum_eq_zero fun j _ => by rw [hQ_basis j, smul_zero]
    have hQ_deg : Q.natDegree < Fintype.card K := by
      rw [hcard]
      have hgen : ∀ (I : Finset (Fin n)),
          (∑ i ∈ I, Polynomial.C (c i) * Polynomial.X ^ (2 ^ i.val)).natDegree < 2 ^ n := by
        intro I; induction I using Finset.induction_on with
        | empty => simp
        | insert a I ha ih =>
          rw [Finset.sum_insert ha]
          have ha_lt : (Polynomial.C (c a) * Polynomial.X ^ (2 ^ a.val)).natDegree < 2 ^ n :=
            lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _)
              (Nat.pow_lt_pow_right (by norm_num) a.isLt)
          exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ha_lt ih)
      exact hgen Finset.univ
    have hQ0 : Q = 0 := poly_eq_of_eval_eq_of_natDegree_lt hQ_deg (by simp [hcard])
      (fun x => by rw [hQ_eval_zero x, Polynomial.eval_zero])
    apply hc_ne
    funext i
    have hcoeff := congrArg (fun P : K[X] => P.coeff (2 ^ i.val)) hQ0
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hji
      refine if_neg fun hpow => hji (Fin.ext ?_)
      exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow).symm
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Step 2: `(M.det)^2 = M.det` (squaring cyclically shifts rows of `M`, preserving `det` in char 2!).
  let cyc : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => Fin.ext (by
        change ((i.val + 1) % n + n - 1) % n = i.val
        by_cases h : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hi : i.val + 1 = n := by omega
          rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
      right_inv := fun i => Fin.ext (by
        change ((i.val + n - 1) % n + 1) % n = i.val
        by_cases h0 : i.val = 0
        · have hinner : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h0, zero_add, hinner, Nat.sub_add_cancel hn, Nat.mod_self]
        · have hinner : (i.val + n - 1) % n = i.val - 1 := by
            conv_lhs => rw [show i.val + n - 1 = (i.val - 1) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hinner, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]) }
  have hsq_eq : M.det ^ 2 = M.det := by
    rw [det_eq_sum_perm_charTwo]
    have hsq_sum := finset_sum_pow_two_pow_charTwo (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun σ => ∏ i : Fin n, M (σ i) i) 1
    simp only [pow_one] at hsq_sum
    rw [hsq_sum]
    refine Finset.sum_bij (fun σ _ => σ.trans cyc) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro σ₁ _ σ₂ _ hEq
      refine Equiv.ext fun i => ?_
      have h := congrArg (fun τ : Equiv.Perm (Fin n) => cyc.symm (τ i)) hEq
      simpa using h
    · intro τ _
      exact ⟨τ.trans cyc.symm, Finset.mem_univ _, Equiv.ext fun i => by simp⟩
    · intro σ _
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [M, mooreMatrix, Equiv.trans_apply, cyc]
      rw [← pow_mul, ← pow_succ, galoisField_pow_two_pow_mod hn0]
      rfl
  have hmul0 : M.det * (M.det - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hsq_eq, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hdet_ne)

/-- Cyclic `d`-arc `{i, (i + 1) % n, ..., (i + d - 1) % n} ⊆ Fin n`. -/
private def cycArc (n d : ℕ) (hn : 0 < n) (i : Fin n) : Finset (Fin n) :=
  (Finset.range d).image (fun t => ⟨(i.val + t) % n, Nat.mod_lt _ hn⟩)

private lemma cycArc_card {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n) (i : Fin n) :
    (cycArc n d hn i).card = d := by
  unfold cycArc
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ hEq
  have h1 : t₁ < d := Finset.mem_range.mp ht₁
  have h2 : t₂ < d := Finset.mem_range.mp ht₂
  have hmod : (i.val + t₁) % n = (i.val + t₂) % n := congrArg Fin.val hEq
  have hi : i.val < n := i.isLt
  have hcase : ∀ a : ℕ, a < n → (i.val + a) % n = if i.val + a < n then i.val + a else i.val + a - n :=
    fun a ha => by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · conv_lhs => rw [show i.val + a = (i.val + a - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hcase t₁ (by omega), hcase t₂ (by omega)] at hmod
  split_ifs at hmod <;> omega

private lemma cycArc_injective {n d : ℕ} (hn : 0 < n) (hd1 : 1 ≤ d) (hdn : d < n) :
    Function.Injective (cycArc n d hn) := by
  intro i₁ i₂ hEq
  by_contra hne
  let prev : Fin n := ⟨(i₁.val + n - 1) % n, Nat.mod_lt _ hn⟩
  have hprev_not : prev ∉ cycArc n d hn i₁ := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, hteq⟩
    have htd : t < d := Finset.mem_range.mp ht
    have hmod : (i₁.val + t) % n = (i₁.val + n - 1) % n := congrArg Fin.val hteq
    have hi1 := i₁.isLt
    have h1 : (i₁.val + t) % n = if i₁.val + t < n then i₁.val + t else i₁.val + t - n := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · conv_lhs => rw [show i₁.val + t = (i₁.val + t - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i₁.val + n - 1) % n = if i₁.val = 0 then n - 1 else i₁.val - 1 := by
      split_ifs with h0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      · conv_lhs => rw [show i₁.val + n - 1 = (i₁.val - 1) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hmod
    split_ifs at hmod <;> omega
  have hi1_mem : i₁ ∈ cycArc n d hn i₂ := by
    rw [← hEq]
    refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    simp [Nat.mod_eq_of_lt i₁.isLt]
  rcases Finset.mem_image.mp hi1_mem with ⟨t₀, ht₀, ht₀eq⟩
  have ht₀d : t₀ < d := Finset.mem_range.mp ht₀
  have ht₀_pos : 1 ≤ t₀ := by
    by_contra h0
    have ht0 : t₀ = 0 := by omega
    subst ht0
    apply hne
    apply Fin.ext
    have h := congrArg Fin.val ht₀eq
    simp only [add_zero, Nat.mod_eq_of_lt i₂.isLt] at h
    exact h.symm
  have hprev_in : prev ∈ cycArc n d hn i₂ := by
    refine Finset.mem_image.mpr ⟨t₀ - 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    have hmod0 : (i₂.val + t₀) % n = i₁.val := congrArg Fin.val ht₀eq
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    change (i₂.val + (t₀ - 1)) % n = (i₁.val + n - 1) % n
    have hmod_add : (i₂.val + (t₀ - 1) + 1) % n = i₁.val := by
      rw [show i₂.val + (t₀ - 1) + 1 = i₂.val + t₀ by omega, hmod0]
    have hstep : ((i₂.val + (t₀ - 1)) % n + 1) % n = i₁.val := by
      simpa [Nat.add_mod] using hmod_add
    have hr := Nat.mod_lt (i₂.val + (t₀ - 1)) hn
    by_cases h0 : i₁.val = 0
    · rw [h0] at hstep ⊢
      have hval : (i₂.val + (t₀ - 1)) % n + 1 = n := by
        by_cases hlt : (i₂.val + (t₀ - 1)) % n + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hstep; omega
        · omega
      rw [zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
    · have h2 : (i₁.val + n - 1) % n = i₁.val - 1 := by
        conv_lhs => rw [show i₁.val + n - 1 = (i₁.val - 1) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      by_cases hlt : (i₂.val + (t₀ - 1)) % n + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hstep; omega
      · have hne' : (i₂.val + (t₀ - 1)) % n + 1 = n := by omega
        rw [hne', Nat.mod_self] at hstep; omega
  exact hprev_not (hEq ▸ hprev_in)

/-- Cyclic `d`-arc `d`-form `η_{α, d} := ∑ i : Fin n, α^{2^i} • eSet (cycArc n d i)` in
`ExtForm n (GaloisField 2 n)`. -/
private noncomputable def cyclicArcForm {n d : ℕ} (hn : 0 < n) (α : GaloisField 2 n) :
    ExtForm n (GaloisField 2 n) :=
  ∑ i : Fin n, α ^ (2 ^ i.val) • ExtForm.eSet (cycArc n d hn i)

private lemma cyclicArcForm_isHomog {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n) (α : GaloisField 2 n) :
    ExtForm.IsHomog d (cyclicArcForm (d := d) hn α) :=
  ExtForm.isHomog_sum fun i _ =>
    ExtForm.isHomog_smul _ (by
      have h := ExtForm.isHomog_eSet (K := GaloisField 2 n) (cycArc n d hn i)
      rwa [cycArc_card hn hdn i] at h)

private lemma cyclicArcForm_coeff_of_lt {n d : ℕ} (hn : 0 < n) (hd1 : 1 ≤ d) (hdn : d < n)
    (α : GaloisField 2 n) (B : Finset (Fin n)) :
    (cyclicArcForm (d := d) hn α).coeff B =
      if h : ∃ i : Fin n, cycArc n d hn i = B then α ^ (2 ^ h.choose.val) else 0 := by
  unfold cyclicArcForm
  rw [ExtForm.sum_coeff]
  by_cases hex : ∃ i : Fin n, cycArc n d hn i = B
  · rw [dif_pos hex, Finset.sum_eq_single hex.choose]
    · simp [hex.choose_spec]
    · intro i _ hne
      simp only [ExtForm.smul_coeff, ExtForm.eSet_coeff]
      have hBne : B ≠ cycArc n d hn i := fun h =>
        hne (cycArc_injective hn hd1 hdn (h.symm.trans hex.choose_spec.symm))
      rw [if_neg hBne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hex]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ExtForm.smul_coeff, ExtForm.eSet_coeff]
    rw [if_neg (fun h => hex ⟨i, h.symm⟩), mul_zero]

/-- Exact Moore pullback identity: `extPullback (mooreMatrix e) (cyclicArcForm α)` coincides with
the `K`-embedded degree-`d` top form of `x ↦ Algebra.trace F2 K (α * (e.symm x) ^ (2 ^ d - 1))`! -/
private lemma extPullback_moore_cyclicArcForm_eq_topForm {n d : ℕ} (hn : 1 ≤ n)
    (_hd1 : 1 ≤ d) (hdn : d ≤ n) (α : GaloisField 2 n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)) :
    extPullback (mooreMatrix e) (cyclicArcForm (d := d) (by omega) α) =
      extMap (algebraMap F2 (GaloisField 2 n))
        ((ExtForm.equivSqFreePoly n).symm
          (topForm d (fun x : Fin n → F2 =>
            Algebra.trace F2 (GaloisField 2 n) (α * (e.symm x) ^ (2 ^ d - 1))))) := by
  classical
  let K := GaloisField 2 n
  have hn0 : n ≠ 0 := by omega
  let f_α : (Fin n → F2) → F2 := fun x => Algebra.trace F2 K (α * (e.symm x) ^ (2 ^ d - 1))
  let b : Fin n → K := fun j => e.symm (Pi.single j 1)
  ext J
  by_cases hJ : J.card = d
  · -- Compute LHS `(extPullback (mooreMatrix e) (cyclicArcForm α)).coeff J`!
    have hLHS :
        (extPullback (mooreMatrix e) (cyclicArcForm (d := d) (by omega) α)).coeff J =
        algebraMap F2 K (Algebra.trace F2 K (α *
          ∑ σ : Equiv.Perm (Fin d),
            ∏ a : Fin d, (b ((J.orderEmbOfFin hJ) (σ a))) ^ (2 ^ a.val))) := by
      unfold cyclicArcForm
      rw [map_sum, ExtForm.sum_coeff]
      have htr := FiniteField.algebraMap_trace_eq_sum_pow F2 K
        (α * ∑ σ : Equiv.Perm (Fin d),
          ∏ a : Fin d, (b ((J.orderEmbOfFin hJ) (σ a))) ^ (2 ^ a.val))
      rw [GaloisField.finrank 2 hn0, Nat.card_eq_fintype_card, ZMod.card] at htr
      rw [htr, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [extPullback_smul, ExtForm.smul_coeff,
        extPullback_eSet_coeff_charTwo (mooreMatrix e) (cycArc_card (by omega) hdn i) hJ,
        mul_pow, finset_sum_pow_two_pow_charTwo]
      congr 1
      -- Reorder the indices of `cycArc n d i` from `orderEmbOfFin` to `a ↦ (i + a) % n`!
      let shiftFun : Fin d → Fin n := fun a => ⟨(i.val + a.val) % n, Nat.mod_lt _ (by omega)⟩
      have hshift_inj : Function.Injective shiftFun := by
        intro a₁ a₂ hEq
        have h1 : a₁.val < d := a₁.isLt; have h2 : a₂.val < d := a₂.isLt
        have hmod : (i.val + a₁.val) % n = (i.val + a₂.val) % n := congrArg Fin.val hEq
        have hi := i.isLt
        have hcase : ∀ a : ℕ, a < n → (i.val + a) % n = if i.val + a < n then i.val + a else i.val + a - n :=
          fun a ha => by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · conv_lhs => rw [show i.val + a = (i.val + a - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hcase a₁.val (by omega), hcase a₂.val (by omega)] at hmod
        exact Fin.ext (by split_ifs at hmod <;> omega)
      have hshift_mem : ∀ a : Fin d,
          shiftFun a ∈ Set.range ((cycArc n d (by omega) i).orderEmbOfFin (cycArc_card (by omega) hdn i)) := by
        intro a
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr a.isLt, rfl⟩
      choose τfun hτfun using hshift_mem
      have hτ_inj : Function.Injective τfun := fun a₁ a₂ hEq =>
        hshift_inj (by rw [← hτfun a₁, ← hτfun a₂, hEq])
      let τ : Equiv.Perm (Fin d) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
      refine Finset.sum_bij (fun σ _ => τ.symm.trans σ) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ |>.symm
      · intro σ₁ _ σ₂ _ hEq
        refine Equiv.ext fun a => ?_
        have h := congrArg (fun ρ : Equiv.Perm (Fin d) => ρ (τ a)) hEq
        simpa using h
      · intro ρ _
        exact ⟨τ.trans ρ, Finset.mem_univ _, by refine Equiv.ext fun a => by simp⟩
      · intro σ _
        rw [← Finset.prod_pow]
        refine Fintype.prod_equiv τ _ _ fun a => ?_
        have hτa : ((cycArc n d (by omega) i).orderEmbOfFin (cycArc_card (by omega) hdn i)) (τ a) =
            shiftFun a := hτfun a
        rw [hτa]
        dsimp only [mooreMatrix, shiftFun, Equiv.trans_apply, b]
        rw [Equiv.symm_apply_apply, ← pow_mul, ← pow_add, add_comm a.val i.val,
          galoisField_pow_two_pow_mod hn0]
    -- Compute RHS `algebraMap F2 K (anfCoeff f_α J)` via Möbius inversion + inclusion-exclusion!
    have hRHS :
        (extMap (algebraMap F2 K) ((ExtForm.equivSqFreePoly n).symm (topForm d f_α))).coeff J =
        algebraMap F2 K (Algebra.trace F2 K (α *
          ∑ σ : Equiv.Perm (Fin d),
            ∏ a : Fin d, (b ((J.orderEmbOfFin hJ) (σ a))) ^ (2 ^ a.val))) := by
      change algebraMap F2 K (if J.card = d then anfCoeff f_α J else 0) = _
      rw [if_pos hJ, anfCoeff, map_sum]
      have hvec : ∀ T : Finset (Fin n), e.symm (vecOfSet T) = ∑ j ∈ T, b j := fun T => by
        have hv : vecOfSet T = ∑ j ∈ T, (Pi.single j (1 : F2) : Fin n → F2) := by
          funext k; simp only [vecOfSet, Finset.sum_apply]
          by_cases hk : k ∈ T
          · rw [if_pos hk, Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
            · intro h; exact absurd hk h
          · rw [if_neg hk]
            symm; refine Finset.sum_eq_zero fun j hj => ?_
            exact Pi.single_eq_of_ne (M := fun _ => F2) (fun h : k = j => hk (h ▸ hj)) 1
        rw [hv, map_sum]
      have h2d : 2 ^ d - 1 = ∑ a : Fin d, 2 ^ a.val := by
        rw [Fin.sum_univ_eq_sum_range]
        have hgen : ∀ m : ℕ, 2 ^ m - 1 = ∑ i ∈ Finset.range m, 2 ^ i := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ← ih, pow_succ]
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
            omega
        exact hgen d
      have hpow_sum : ∀ (I : Finset (Fin d)) (u : K),
          u ^ (∑ a ∈ I, 2 ^ a.val) = ∏ a ∈ I, u ^ (2 ^ a.val) := by
        intro I u
        induction I using Finset.induction_on with
        | empty => simp
        | insert a I ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
      have hpow_expand : ∀ T : Finset (Fin n),
          (∑ j ∈ T, b j) ^ (2 ^ d - 1) =
          ∑ g : Fin d → Fin n,
            if Finset.univ.image g ⊆ T then ∏ a : Fin d, (b (g a)) ^ (2 ^ a.val) else 0 := fun T => by
        rw [h2d, hpow_sum]
        simp_rw [finset_sum_pow_two_pow_charTwo]
        have hstep : (∏ a : Fin d, ∑ j ∈ T, (b j) ^ (2 ^ a.val)) =
            ∏ a : Fin d, ∑ j : Fin n, if j ∈ T then (b j) ^ (2 ^ a.val) else 0 :=
          Finset.prod_congr rfl fun a _ => by
            rw [← Finset.sum_filter]; congr 1; ext j; simp
        rw [hstep, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hsub : Finset.univ.image g ⊆ T
        · rw [if_pos hsub]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [if_pos (hsub (Finset.mem_image_of_mem g (Finset.mem_univ a)))]
        · rw [if_neg hsub]
          have hex : ∃ a : Fin d, g a ∉ T := by
            by_contra hall; push Not at hall
            exact hsub (fun x hx => by rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact hall a)
          rcases hex with ⟨a₀, ha₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ a₀) (if_neg ha₀)
      have hmobius :
          (∑ T ∈ J.powerset, (∑ j ∈ T, b j) ^ (2 ^ d - 1)) =
          ∑ σ : Equiv.Perm (Fin d), ∏ a : Fin d, (b ((J.orderEmbOfFin hJ) (σ a))) ^ (2 ^ a.val) := by
        simp_rw [hpow_expand]
        rw [Finset.sum_comm]
        have hinner : ∀ g : Fin d → Fin n,
            (∑ T ∈ J.powerset, if Finset.univ.image g ⊆ T then ∏ a : Fin d, (b (g a)) ^ (2 ^ a.val) else 0) =
            if Finset.univ.image g = J then ∏ a : Fin d, (b (g a)) ^ (2 ^ a.val) else 0 := fun g => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          by_cases hsub : Finset.univ.image g ⊆ J
          · have hcard_filt :
                (J.powerset.filter (fun T => Finset.univ.image g ⊆ T)).card =
                2 ^ (J \ Finset.univ.image g).card := by
              rw [← Finset.card_powerset]
              refine Finset.card_bij (fun T _ => T \ Finset.univ.image g) ?_ ?_ ?_
              · intro T hT
                rcases Finset.mem_filter.mp hT with ⟨hTJ, _⟩
                exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hTJ) subset_rfl)
              · intro T₁ hT₁ T₂ hT₂ hEq
                have h1 := (Finset.mem_filter.mp hT₁).2
                have h2 := (Finset.mem_filter.mp hT₂).2
                rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
              · intro U hU
                have hUsub : U ⊆ J \ Finset.univ.image g := Finset.mem_powerset.mp hU
                refine ⟨Finset.univ.image g ∪ U, Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr (Finset.union_subset hsub (hUsub.trans Finset.sdiff_subset)),
                    Finset.subset_union_left⟩, ?_⟩
                exact Finset.union_sdiff_cancel_left (Disjoint.mono_right hUsub disjoint_sdiff_self_right)
            rw [hcard_filt]
            by_cases heq : Finset.univ.image g = J
            · rw [if_pos heq, heq, Finset.sdiff_self, Finset.card_empty, pow_zero, Nat.cast_one, one_mul]
            · rw [if_neg heq]
              have hpos : 0 < (J \ Finset.univ.image g).card := by
                rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
                intro hemp
                exact heq (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
              have h20 : ((2 ^ (J \ Finset.univ.image g).card : ℕ) : K) = 0 := by
                have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
                rw [Nat.cast_pow, Nat.cast_ofNat, h2K, zero_pow (Nat.ne_of_gt hpos)]
              rw [h20, zero_mul]
          · have hne : Finset.univ.image g ≠ J := fun h => hsub (h ▸ subset_rfl)
            rw [if_neg hne]
            have hemp : J.powerset.filter (fun T => Finset.univ.image g ⊆ T) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro T hT hgt; exact hsub (hgt.trans (Finset.mem_powerset.mp hT))
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
        simp_rw [hinner]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin d)) _ => fun a => (J.orderEmbOfFin hJ) (σ a))
          ?_ ?_ ?_ (fun _ _ => rfl) |>.symm
        · intro σ _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem J hJ _
          · intro hxJ
            have hmem : x ∈ Set.range (J.orderEmbOfFin hJ) := by rw [Finset.range_orderEmbOfFin]; exact hxJ
            rcases hmem with ⟨c, hc⟩
            exact ⟨σ.symm c, by simp [hc]⟩
        · intro σ₁ _ σ₂ _ hEq
          exact Equiv.ext fun a => (J.orderEmbOfFin hJ).injective (congrFun hEq a)
        · intro g hg
          have himg : Finset.univ.image g = J := (Finset.mem_filter.mp hg).2
          have hginj : Function.Injective g := by
            have hcard_eq : (Finset.univ.image g).card = (Finset.univ : Finset (Fin d)).card := by
              rw [himg, hJ, Finset.card_univ, Fintype.card_fin]
            exact fun a b hab => Finset.injOn_of_card_image_eq hcard_eq
              (Finset.mem_univ a) (Finset.mem_univ b) hab
          have hmemJ : ∀ a : Fin d, g a ∈ Set.range (J.orderEmbOfFin hJ) := fun a => by
            rw [Finset.range_orderEmbOfFin, ← himg]; exact Finset.mem_image_of_mem g (Finset.mem_univ a)
          choose σfun hσfun using hmemJ
          have hσinj : Function.Injective σfun := fun a₁ a₂ hEq =>
            hginj (by rw [← hσfun a₁, ← hσfun a₂, hEq])
          exact ⟨Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσinj), Finset.mem_univ _,
            funext fun a => hσfun a⟩
      -- Push `algebraMap` and `Algebra.trace` outside the `T ∈ J.powerset` sum!
      have htr_sum :
          (∑ T ∈ J.powerset, algebraMap F2 K (f_α (vecOfSet T))) =
          algebraMap F2 K (Algebra.trace F2 K (α * ∑ T ∈ J.powerset, (∑ j ∈ T, b j) ^ (2 ^ d - 1))) := by
        rw [Finset.mul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun T _ => by dsimp only [f_α]; rw [hvec T]
      rw [htr_sum, hmobius]
    rw [hLHS, hRHS]
  · -- `J.card ≠ d`: both sides vanish!
    have hL0 : (extPullback (mooreMatrix e) (cyclicArcForm (d := d) (by omega) α)).coeff J = 0 :=
      extPullback_isHomog (mooreMatrix e) (cyclicArcForm_isHomog (by omega) hdn α) J hJ
    have hR0 : (extMap (algebraMap F2 K) ((ExtForm.equivSqFreePoly n).symm (topForm d f_α))).coeff J = 0 := by
      change algebraMap F2 K (if J.card = d then anfCoeff f_α J else 0) = 0
      rw [if_neg hJ, map_zero]
    rw [hL0, hR0]

/-- Case 1 (`¬ (d ∣ n)`) of Theorem 1: unique tiling on `U = {x | n % d ≤ x.val}` gives
`(extDivPow d η (n / d)).coeff U ≠ 0`, hence `SqFreePoly.divPowMod2 ω (n / d) ≠ 0`. -/
private lemma frobenius_basis_divPow_not_dvd
    {n d : ℕ} (hn : 1 ≤ n) (hd_even : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {α : GaloisField 2 n} (hα : α ≠ 0)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (hndvd : ¬ (d ∣ n)) :
    SqFreePoly.divPowMod2
      (topForm d (fun x : Fin n → F2 =>
        Algebra.trace F2 (GaloisField 2 n) (α * (e.symm x) ^ (2 ^ d - 1)))) (n / d) ≠ 0 := by
  classical
  let K := GaloisField 2 n
  let ω := topForm d (fun x : Fin n → F2 => Algebra.trace F2 K (α * (e.symm x) ^ (2 ^ d - 1)))
  have hn_pos : 0 < n := by omega
  have hd_pos : 1 ≤ d := by omega
  let M := mooreMatrix e
  let η : ExtForm n K := cyclicArcForm (d := d) hn_pos α
  have hη_homog : ExtForm.IsHomog d η := cyclicArcForm_isHomog hn_pos hdn α
  let ωK : ExtForm n K := extMap (algebraMap F2 K) ((ExtForm.equivSqFreePoly n).symm ω)
  have hωK_homog : ExtForm.IsHomog d ωK := fun S hS => by
    change algebraMap F2 K (if S.card = d then _ else 0) = 0
    rw [if_neg hS, map_zero]
  have hM_eq : extPullback M η = ωK :=
    extPullback_moore_cyclicArcForm_eq_topForm hn hd_pos hdn α e
  have hdet1 : M.det = 1 := mooreMatrix_det_eq_one hn e
  have hM_inj : Function.Injective (extPullback M) :=
    extPullback_injective_of_det_ne_zero M (by rw [hdet1]; exact one_ne_zero)
  have hequiv : extPullback M (extDivPow d hd_even η (n / d)) = extDivPow d hd_even ωK (n / d) := by
    rw [← hM_eq]
    exact extPullback_extDivPow_galoisField hn hd_even hd_pos M hη_homog (n / d)
  have hdivK_eq : ∀ U : Finset (Fin n),
      (extDivPow d hd_even ωK (n / d)).coeff U =
      algebraMap F2 K ((SqFreePoly.divPowMod2 ω (n / d)).coeff U) := fun U => by
    rw [extDivPow_coeff_charTwo hd_even hd_pos hωK_homog, SqFreePoly.divPowMod2_coeff, map_sum]
    refine Finset.sum_congr rfl fun P _ => by rw [map_prod]; rfl
  set k : ℕ := n / d
  set r : ℕ := n % d
  have hr_pos : 1 ≤ r := by
    have : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hr_lt : r < d := Nat.mod_lt n (by omega)
  have hdk_r : d * k + r = n := Nat.div_add_mod n d
  have hdn_lt : d < n := by
    by_contra hge
    have hEq : d = n := by omega
    exact hndvd (hEq ▸ dvd_refl n)
  let U : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => r ≤ x.val)
  let block : Fin k → Finset (Fin n) := fun t =>
    cycArc n d hn_pos ⟨r + t.val * d, by nlinarith [t.isLt]⟩
  have hblock_mem : ∀ (t : Fin k) (x : Fin n),
      x ∈ block t ↔ r + t.val * d ≤ x.val ∧ x.val < r + (t.val + 1) * d := fun t x => by
    have hbound : r + (t.val + 1) * d ≤ n := by nlinarith [t.isLt]
    have htd : (t.val + 1) * d = t.val * d + d := by ring
    dsimp only [block, cycArc]
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨u, hu, hux⟩
      have hv : (r + t.val * d + u) % n = x.val := congrArg Fin.val hux
      have hlt : r + t.val * d + u < n := by nlinarith
      rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨x.val - (r + t.val * d), by omega, Fin.ext ?_⟩
      change (r + t.val * d + (x.val - (r + t.val * d))) % n = x.val
      have hadd : r + t.val * d + (x.val - (r + t.val * d)) = x.val := by omega
      rw [hadd, Nat.mod_eq_of_lt x.isLt]
  have hblock_inj : Function.Injective block := fun t₁ t₂ hEq => by
    have h1 : ⟨r + t₁.val * d, by nlinarith [t₁.isLt]⟩ ∈ block t₂ :=
      hEq ▸ (hblock_mem t₁ _).mpr ⟨le_rfl, by nlinarith⟩
    have h2 := (hblock_mem t₂ _).mp h1
    exact Fin.ext (by nlinarith)
  let P₀ : Finset (Finset (Fin n)) := Finset.univ.image block
  have hP₀_mem : P₀ ∈ SqFreePoly.unorderedPart U k := by
    simp only [SqFreePoly.unorderedPart, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hblock_inj, Finset.card_univ, Fintype.card_fin]
    · intro h0; rcases Finset.mem_image.mp h0 with ⟨t, _, ht⟩
      have hc := cycArc_card hn_pos hdn ⟨r + t.val * d, by nlinarith [t.isLt]⟩
      change (block t).card = d at hc; rw [ht, Finset.card_empty] at hc; omega
    · intro A hA B hB hne
      rcases Finset.mem_image.mp hA with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨t₂, _, rfl⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (hblock_mem t₁ x).mp hx1
      have h2 := (hblock_mem t₂ x).mp hx2
      have htne : t₁.val ≠ t₂.val := fun h => hne (congrArg block (Fin.ext h))
      rcases lt_or_gt_of_ne htne with hlt | hgt <;> nlinarith
    · ext x
      simp only [Finset.mem_biUnion, P₀, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
        U, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, hxt⟩
        exact le_trans (Nat.le_add_right r _) ((hblock_mem t x).mp hxt).1
      · intro hrx
        let t : Fin k := ⟨(x.val - r) / d, by
          have hlt : x.val - r < d * k := by omega
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by linarith)⟩
        refine ⟨block t, ⟨t, rfl⟩, (hblock_mem t x).mpr ?_⟩
        have hdiv := Nat.div_add_mod (x.val - r) d
        have hmod := Nat.mod_lt (x.val - r) (by omega : 0 < d)
        have hmul_comm : (x.val - r) / d * d = d * ((x.val - r) / d) := mul_comm _ _
        have hmul_succ : ((x.val - r) / d + 1) * d = (x.val - r) / d * d + d := by ring
        change r + (x.val - r) / d * d ≤ x.val ∧ x.val < r + ((x.val - r) / d + 1) * d
        omega
  have hcoeff_U : (extDivPow d hd_even η k).coeff U ≠ 0 := by
    rw [extDivPow_coeff_charTwo hd_even hd_pos hη_homog, Finset.sum_eq_single P₀]
    · refine Finset.prod_ne_zero_iff.mpr fun B hB => ?_
      rcases Finset.mem_image.mp hB with ⟨t, _, rfl⟩
      rw [cyclicArcForm_coeff_of_lt hn_pos hd_pos hdn_lt α]
      rw [dif_pos ⟨⟨r + t.val * d, by nlinarith [t.isLt]⟩, rfl⟩]
      exact pow_ne_zero _ hα
    · intro P hP hPne
      by_contra hprod_ne
      have hall_ne : ∀ B ∈ P, η.coeff B ≠ 0 := fun B hBP h0 =>
        hprod_ne (Finset.prod_eq_zero hBP h0)
      rcases (Finset.mem_filter.mp hP).2 with ⟨hPcard, _, hPdisj, hPun⟩
      have hB_arc : ∀ B ∈ P, ∃ i : Fin n, B = cycArc n d hn_pos i ∧ r ≤ i.val ∧ i.val + d ≤ n := by
        intro B hBP
        have hne := hall_ne B hBP
        rw [cyclicArcForm_coeff_of_lt hn_pos hd_pos hdn_lt α] at hne
        have hex : ∃ i : Fin n, cycArc n d hn_pos i = B := by
          by_contra hno; rw [dif_neg hno] at hne; exact hne rfl
        rcases hex with ⟨i, hiB⟩
        have hBU : B ⊆ U := by rw [← hPun]; exact Finset.subset_biUnion_of_mem id hBP
        have hi_in : i ∈ U := hBU (hiB ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
          Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])⟩)
        have hri : r ≤ i.val := (Finset.mem_filter.mp hi_in).2
        have hid : i.val + d ≤ n := by
          by_contra hgt
          have h0_in : (⟨0, hn_pos⟩ : Fin n) ∈ U := hBU (hiB ▸ Finset.mem_image.mpr
            ⟨n - i.val, Finset.mem_range.mpr (by omega), Fin.ext (by
              have hadd : i.val + (n - i.val) = n := by omega
              simp [hadd])⟩)
          have hr0 : r ≤ 0 := (Finset.mem_filter.mp h0_in).2
          omega
        exact ⟨i, hiB.symm, hri, hid⟩
      have hblock_in_P : ∀ (t : ℕ) (ht : t < k), block ⟨t, ht⟩ ∈ P := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          intro ht
          let x : Fin n := ⟨r + t * d, by nlinarith⟩
          have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right r _⟩
          rw [← hPun] at hxU
          rcases Finset.mem_biUnion.mp hxU with ⟨B, hBP, hxB⟩
          rcases hB_arc B hBP with ⟨i, rfl, hri, hid⟩
          have hix : i.val ≤ r + t * d ∧ r + t * d < i.val + d := by
            rcases Finset.mem_image.mp hxB with ⟨u, hu, hux⟩
            have hud : u < d := Finset.mem_range.mp hu
            have hv : (i.val + u) % n = r + t * d := congrArg Fin.val hux
            rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
          have hi_eq : i.val = r + t * d := by
            by_contra hne_i
            have hlt_i : i.val < r + t * d := by omega
            let t' : ℕ := (i.val - r) / d
            have ht'_lt : t' < t := by
              have hmc : t * d = d * t := mul_comm _ _
              exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by omega)
            have hB'_in : block ⟨t', lt_trans ht'_lt ht⟩ ∈ P := ih t' ht'_lt (lt_trans ht'_lt ht)
            have hi_in_B' : i ∈ block ⟨t', lt_trans ht'_lt ht⟩ := by
              rw [hblock_mem]
              have hdiv : d * t' + (i.val - r) % d = i.val - r := Nat.div_add_mod (i.val - r) d
              have hmod : (i.val - r) % d < d := Nat.mod_lt (i.val - r) (by omega : 0 < d)
              have hmc : t' * d = d * t' := mul_comm _ _
              have hms : (t' + 1) * d = t' * d + d := by ring
              change r + t' * d ≤ i.val ∧ i.val < r + (t' + 1) * d
              omega
            have hi_in_B : i ∈ cycArc n d hn_pos i := Finset.mem_image.mpr
              ⟨0, Finset.mem_range.mpr (by omega), Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])⟩
            have hEqBB' : cycArc n d hn_pos i = block ⟨t', lt_trans ht'_lt ht⟩ := by
              by_contra hBB'
              exact Finset.disjoint_left.mp (hPdisj _ hBP _ hB'_in hBB') hi_in_B hi_in_B'
            have hx_in_B' : x ∈ block ⟨t', lt_trans ht'_lt ht⟩ := hEqBB' ▸ hxB
            have hx_hi : r + t * d < r + (t' + 1) * d :=
              ((hblock_mem ⟨t', lt_trans ht'_lt ht⟩ x).mp hx_in_B').2
            have hmul_le : (t' + 1) * d ≤ t * d := Nat.mul_le_mul_right d ht'_lt
            omega
          have hEqB : cycArc n d hn_pos i = block ⟨t, ht⟩ := by
            dsimp only [block]; congr 1; exact Fin.ext hi_eq
          rwa [← hEqB]
      have hP₀_sub : P₀ ⊆ P := by
        intro B hB; rcases Finset.mem_image.mp hB with ⟨t, _, rfl⟩
        exact hblock_in_P t.val t.isLt
      have hP₀_card : P₀.card = k := by
        rw [Finset.card_image_of_injective _ hblock_inj, Finset.card_univ, Fintype.card_fin]
      exact hPne (Finset.eq_of_subset_of_card_le hP₀_sub (by rw [hP₀_card, hPcard])).symm
    · intro hnot; exact absurd hP₀_mem hnot
  intro h0
  have hω0 : extDivPow d hd_even ωK k = 0 := by
    ext V; rw [hdivK_eq V, h0, SqFreePoly.zero_coeff, map_zero]; rfl
  have hη0 : extDivPow d hd_even η k = 0 := hM_inj (by rw [hequiv, hω0, map_zero])
  exact hcoeff_U (by rw [hη0]; rfl)

/-- Case 2 (`d ∣ n`) of Theorem 1: exact Norm–Trace dichotomy. -/
private lemma frobenius_basis_divPow_dvd
    {n d : ℕ} (hn : 1 ≤ n) (hd_even : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {α : GaloisField 2 n}
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (hdvd : d ∣ n) :
    let K := GaloisField 2 n
    let ω := topForm d (fun x : Fin n → F2 =>
      Algebra.trace F2 K (α * (e.symm x) ^ (2 ^ d - 1)))
    algebraMap F2 K ((SqFreePoly.divPowMod2 ω (n / d)).coeff Finset.univ) =
      ∑ s : Fin d, (∏ t : Fin (n / d), α ^ (2 ^ (t.val * d))) ^ (2 ^ s.val) ∧
    (SqFreePoly.divPowMod2 ω (n / d) ≠ 0 ↔
      (∑ s : Fin d, (∏ t : Fin (n / d), α ^ (2 ^ (t.val * d))) ^ (2 ^ s.val)) = 1) := by
  classical
  intro K ω
  have hn_pos : 0 < n := by omega
  have hd_pos : 1 ≤ d := by omega
  let M := mooreMatrix e
  let η : ExtForm n K := cyclicArcForm (d := d) hn_pos α
  have hη_homog : ExtForm.IsHomog d η := cyclicArcForm_isHomog hn_pos hdn α
  let ωK : ExtForm n K := extMap (algebraMap F2 K) ((ExtForm.equivSqFreePoly n).symm ω)
  have hωK_homog : ExtForm.IsHomog d ωK := fun S hS => by
    change algebraMap F2 K (if S.card = d then _ else 0) = 0
    rw [if_neg hS, map_zero]
  have hM_eq : extPullback M η = ωK :=
    extPullback_moore_cyclicArcForm_eq_topForm hn hd_pos hdn α e
  have hdet1 : M.det = 1 := mooreMatrix_det_eq_one hn e
  have hequiv : extPullback M (extDivPow d hd_even η (n / d)) = extDivPow d hd_even ωK (n / d) := by
    rw [← hM_eq]
    exact extPullback_extDivPow_galoisField hn hd_even hd_pos M hη_homog (n / d)
  have hdivK_eq : ∀ U : Finset (Fin n),
      (extDivPow d hd_even ωK (n / d)).coeff U =
      algebraMap F2 K ((SqFreePoly.divPowMod2 ω (n / d)).coeff U) := fun U => by
    rw [extDivPow_coeff_charTwo hd_even hd_pos hωK_homog, SqFreePoly.divPowMod2_coeff, map_sum]
    refine Finset.sum_congr rfl fun P _ => by rw [map_prod]; rfl
  set k : ℕ := n / d
  have hdk : d * k = n := Nat.mul_div_cancel' hdvd
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, mul_zero] at hdk; omega
    · exact hkpos
  have htop_homog : ExtForm.IsHomog n (extDivPow d hd_even η k) := fun V hV => by
    rw [extDivPow_coeff_charTwo hd_even hd_pos hη_homog]
    refine Finset.sum_eq_zero fun P hP => ?_
    by_cases hall : ∀ B ∈ P, B.card = d
    · rcases (Finset.mem_filter.mp hP).2 with ⟨hPk, _, hPdisj, hPun⟩
      have hVcard : V.card = n := by
        rw [← hPun, Finset.card_biUnion (s := P) (t := id) (fun A hA B hB hne => hPdisj A hA B hB hne)]
        simp only [id_eq]
        rw [Finset.sum_const_nat hall, hPk, mul_comm, hdk]
      exact absurd hVcard hV
    · push Not at hall
      rcases hall with ⟨B, hBP, hBne⟩
      exact Finset.prod_eq_zero hBP (hη_homog B hBne)
  have htop_scalar : extDivPow d hd_even η k =
      (extDivPow d hd_even η k).coeff Finset.univ • ExtForm.eSet Finset.univ := by
    ext V
    rw [ExtForm.smul_coeff, ExtForm.eSet_coeff]
    by_cases hV : V = Finset.univ
    · subst hV; simp
    · rw [if_neg hV, mul_zero]
      have hVlt : V.card < n := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ V, hV⟩)
        simpa using this
      exact htop_homog V (by omega)
  have hpull_univ : (extDivPow d hd_even ωK k).coeff Finset.univ =
      (extDivPow d hd_even η k).coeff Finset.univ := by
    conv_lhs => rw [← hequiv, htop_scalar]
    rw [extPullback_smul, ExtForm.smul_coeff]
    have huniv_card : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [extPullback_eSet_coeff_charTwo M huniv_card huniv_card]
    have hord_id : ∀ a : Fin n, ((Finset.univ : Finset (Fin n)).orderEmbOfFin huniv_card) a = a := by
      intro a
      let f := (Finset.univ : Finset (Fin n)).orderEmbOfFin huniv_card
      have hmono : StrictMono f := f.strictMono
      have hsurj : Function.Surjective f := fun x => by
        have hmem : x ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_univ x
        exact hmem
      have hbi : Function.Bijective f := ⟨hmono.injective, hsurj⟩
      have hle : ∀ x : Fin n, x ≤ f x := StrictMono.id_le hmono
      have hinv_mono : StrictMono (Equiv.ofBijective f hbi).symm := by
        intro x y hxy
        by_contra hle'
        have hge' := not_lt.mp hle'
        have h1 := hmono.monotone hge'
        change f ((Equiv.ofBijective f hbi).symm y) ≤ f ((Equiv.ofBijective f hbi).symm x) at h1
        have hfy : f ((Equiv.ofBijective f hbi).symm y) = y := (Equiv.ofBijective f hbi).apply_symm_apply y
        have hfx : f ((Equiv.ofBijective f hbi).symm x) = x := (Equiv.ofBijective f hbi).apply_symm_apply x
        rw [hfy, hfx] at h1
        exact not_le_of_gt hxy h1
      have hge : f a ≤ a := by
        have h1 := StrictMono.id_le hinv_mono (f a)
        have h2 : (Equiv.ofBijective f hbi).symm (f a) = a := (Equiv.ofBijective f hbi).symm_apply_apply a
        rwa [h2] at h1
      exact le_antisymm hge (hle a)
    simp_rw [hord_id]
    have hdet_eq : (∑ σ : Equiv.Perm (Fin n), ∏ a : Fin n, M a (σ a)) = M.det := by
      rw [← Matrix.det_transpose, det_eq_sum_perm_charTwo]
      refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun a _ => rfl
    rw [hdet_eq, hdet1, mul_one]
  have heval_nt : (extDivPow d hd_even η k).coeff Finset.univ =
      ∑ s : Fin d, (∏ t : Fin k, α ^ (2 ^ (t.val * d))) ^ (2 ^ s.val) := by
    have hrewrite_rhs :
        (∑ s : Fin d, (∏ t : Fin k, α ^ (2 ^ (t.val * d))) ^ (2 ^ s.val)) =
        ∑ s : Fin d, ∏ t : Fin k, α ^ (2 ^ (s.val + t.val * d)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ => by rw [← pow_mul, ← pow_add, add_comm]
    rw [hrewrite_rhs]
    by_cases hdeq : d = n
    · have hk1 : k = 1 := by dsimp only [k]; rw [hdeq, Nat.div_self hn_pos]
      rw [extDivPow_coeff_charTwo hd_even hd_pos hη_homog]
      have hunord1 : SqFreePoly.unorderedPart (Finset.univ : Finset (Fin n)) k = {{Finset.univ}} := by
        rw [hk1]
        ext P
        simp only [SqFreePoly.unorderedPart, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hP1, _, _, hPun⟩
          obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp hP1
          rw [Finset.singleton_biUnion, id_eq] at hPun
          rw [hPun]
        · rintro rfl
          refine ⟨Finset.card_singleton _, ?_, ?_, by simp⟩
          · simp only [Finset.mem_singleton]
            intro h; have := congrArg Finset.card h; simp at this; omega
          · intro A hA B hB hne
            rw [Finset.mem_singleton] at hA hB; exact absurd (hA.trans hB.symm) hne
      rw [hunord1, Finset.sum_singleton, Finset.prod_singleton]
      unfold η cyclicArcForm
      rw [ExtForm.sum_coeff]
      refine Fintype.sum_equiv (finCongr hdeq.symm) _ _ fun s => ?_
      have harc_univ : cycArc n d hn_pos s = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [cycArc_card hn_pos hdn s, Fintype.card_fin, hdeq])
      rw [ExtForm.smul_coeff, ExtForm.eSet_coeff, harc_univ, if_pos rfl, mul_one]
      have h1prod : (∏ t : Fin k, α ^ (2 ^ ((finCongr hdeq.symm s).val + t.val * d))) =
          α ^ (2 ^ s.val) := by
        rw [Finset.prod_eq_single ⟨0, hk_pos⟩]
        · change α ^ (2 ^ (s.val + 0 * d)) = α ^ (2 ^ s.val)
          rw [zero_mul, add_zero]
        · intro t _ ht; exact absurd (Fin.ext (by have := t.isLt; omega)) ht
        · intro h; exact absurd (Finset.mem_univ _) h
      exact h1prod.symm
    · have hdn_lt : d < n := by omega
      let block : Fin d → Fin k → Finset (Fin n) := fun s t =>
        cycArc n d hn_pos ⟨s.val + t.val * d, by nlinarith [s.isLt, t.isLt]⟩
      let P_of : Fin d → Finset (Finset (Fin n)) := fun s => Finset.univ.image (block s)
      have hblock_inj : ∀ s : Fin d, Function.Injective (block s) := fun s t₁ t₂ hEq => by
        have hinj := cycArc_injective hn_pos hd_pos hdn_lt hEq
        have hv := congrArg Fin.val hinj
        exact Fin.ext (by dsimp only at hv; nlinarith)
      have hP_inj : Function.Injective P_of := fun s₁ s₂ hEq => by
        have hmem : block s₁ ⟨0, hk_pos⟩ ∈ P_of s₂ := hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
        have hv := congrArg Fin.val (cycArc_injective hn_pos hd_pos hdn_lt ht)
        dsimp only at hv
        have hmod := congrArg (· % d) hv
        simp only [zero_mul, add_zero, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt s₁.isLt, Nat.mod_eq_of_lt s₂.isLt] at hmod
        exact Fin.ext hmod.symm
      have hP_mem : ∀ s : Fin d, P_of s ∈ SqFreePoly.unorderedPart (Finset.univ : Finset (Fin n)) k := by
        intro s
        simp only [SqFreePoly.unorderedPart, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (hblock_inj s), Finset.card_univ, Fintype.card_fin]
        · intro h0; rcases Finset.mem_image.mp h0 with ⟨t, _, ht⟩
          have hc := cycArc_card hn_pos hdn ⟨s.val + t.val * d, by nlinarith [s.isLt, t.isLt]⟩
          change (block s t).card = d at hc; rw [ht, Finset.card_empty] at hc; omega
        · intro A hA B hB hne
          rcases Finset.mem_image.mp hA with ⟨t₁, _, rfl⟩
          rcases Finset.mem_image.mp hB with ⟨t₂, _, rfl⟩
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨u₁, hu₁, h1⟩
          rcases Finset.mem_image.mp hx2 with ⟨u₂, hu₂, h2⟩
          have hu1d := Finset.mem_range.mp hu₁; have hu2d := Finset.mem_range.mp hu₂
          have hmod : (s.val + t₁.val * d + u₁) % n = (s.val + t₂.val * d + u₂) % n :=
            (congrArg Fin.val h1).trans (congrArg Fin.val h2).symm
          have hmod_d : (s.val + t₁.val * d + u₁) % d = (s.val + t₂.val * d + u₂) % d := by
            rw [← Nat.mod_mod_of_dvd _ hdvd, hmod, Nat.mod_mod_of_dvd _ hdvd]
          have hu_eq : u₁ = u₂ := by
            have h1' : (s.val + t₁.val * d + u₁) % d = (s.val + u₁) % d := by
              rw [show s.val + t₁.val * d + u₁ = (s.val + u₁) + t₁.val * d by ring, Nat.add_mul_mod_self_right]
            have h2' : (s.val + t₂.val * d + u₂) % d = (s.val + u₂) % d := by
              rw [show s.val + t₂.val * d + u₂ = (s.val + u₂) + t₂.val * d by ring, Nat.add_mul_mod_self_right]
            rw [h1', h2'] at hmod_d
            have hs := s.isLt
            have hc : ∀ u : ℕ, u < d → (s.val + u) % d = if s.val + u < d then s.val + u else s.val + u - d :=
              fun u hu => by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · conv_lhs => rw [show s.val + u = (s.val + u - d) + d by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hc u₁ hu1d, hc u₂ hu2d] at hmod_d
            split_ifs at hmod_d <;> omega
          subst hu_eq
          have ht_eq : t₁ = t₂ := by
            have htd1 : t₁.val * d + d ≤ n := by
              have hle := Nat.mul_le_mul_right d t₁.isLt
              rw [Nat.succ_mul] at hle; rw [mul_comm] at hdk; omega
            have htd2 : t₂.val * d + d ≤ n := by
              have hle := Nat.mul_le_mul_right d t₂.isLt
              rw [Nat.succ_mul] at hle; rw [mul_comm] at hdk; omega
            have hb1 : s.val + t₁.val * d + u₁ < n + d := by have := s.isLt; omega
            have hb2 : s.val + t₂.val * d + u₁ < n + d := by have := s.isLt; omega
            have hcase : ∀ t : Fin k, s.val + t.val * d + u₁ < n + d →
                (s.val + t.val * d + u₁) % n =
                if s.val + t.val * d + u₁ < n then s.val + t.val * d + u₁ else s.val + t.val * d + u₁ - n :=
              fun t hb => by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · conv_lhs => rw [show s.val + t.val * d + u₁ = (s.val + t.val * d + u₁ - n) + n by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hcase t₁ hb1, hcase t₂ hb2] at hmod
            have hmul_eq : t₁.val * d = t₂.val * d := by
              split_ifs at hmod <;> omega
            exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hmul_eq)
          exact hne (congrArg (block s) ht_eq)
        · ext x; simp only [Finset.mem_biUnion, P_of, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
          let y : ℕ := (x.val + n - s.val) % n
          have hy_lt : y < n := Nat.mod_lt _ hn_pos
          let t : Fin k := ⟨y / d, (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by linarith)⟩
          let u : ℕ := y % d
          refine ⟨block s t, ⟨t, rfl⟩, Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr (Nat.mod_lt y (by omega)), Fin.ext ?_⟩⟩
          have hy_eq : t.val * d + u = y := by
            have := Nat.div_add_mod y d; dsimp only [t, u]; linarith
          change (s.val + t.val * d + u) % n = x.val
          rw [add_assoc, hy_eq]
          dsimp only [y]
          have hadd : (s.val + (x.val + n - s.val) % n) % n = (s.val + (x.val + n - s.val)) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hadd, show s.val + (x.val + n - s.val) = x.val + n by have := s.isLt; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      have hP_classify : ∀ P ∈ SqFreePoly.unorderedPart (Finset.univ : Finset (Fin n)) k,
          (∏ B ∈ P, η.coeff B) ≠ 0 → ∃ s : Fin d, P = P_of s := by
        intro P hP hprod_ne
        have hall_ne : ∀ B ∈ P, η.coeff B ≠ 0 := fun B hBP h0 =>
          hprod_ne (Finset.prod_eq_zero hBP h0)
        rcases (Finset.mem_filter.mp hP).2 with ⟨hPcard, _, hPdisj, hPun⟩
        have hB_arc : ∀ B ∈ P, ∃ i : Fin n, B = cycArc n d hn_pos i := by
          intro B hBP
          have hne := hall_ne B hBP
          rw [cyclicArcForm_coeff_of_lt hn_pos hd_pos hdn_lt α] at hne
          by_contra hno
          rw [dif_neg (fun ⟨i, hi⟩ => hno ⟨i, hi.symm⟩)] at hne
          exact hne rfl
        have h0_mem : (⟨0, hn_pos⟩ : Fin n) ∈ P.biUnion id := by rw [hPun]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp h0_mem with ⟨B₀, hB₀P, _⟩
        rcases hB_arc B₀ hB₀P with ⟨i₀, rfl⟩
        have hstep_P : ∀ j : ℕ, cycArc n d hn_pos ⟨(i₀.val + j * d) % n, Nat.mod_lt _ hn_pos⟩ ∈ P := by
          intro j
          induction j with
          | zero => simpa [Nat.mod_eq_of_lt i₀.isLt] using hB₀P
          | succ j ih =>
            let x : Fin n := ⟨(i₀.val + (j + 1) * d) % n, Nat.mod_lt _ hn_pos⟩
            have hx_in : x ∈ P.biUnion id := by rw [hPun]; exact Finset.mem_univ _
            rcases Finset.mem_biUnion.mp hx_in with ⟨B, hBP, hxB⟩
            rcases hB_arc B hBP with ⟨i, rfl⟩
            rcases Finset.mem_image.mp hxB with ⟨u, hu, hux⟩
            have hud : u < d := Finset.mem_range.mp hu
            have hu0 : u = 0 := by
              by_contra hne0
              let prevArc := cycArc n d hn_pos ⟨(i₀.val + j * d) % n, Nat.mod_lt _ hn_pos⟩
              let y : Fin n := ⟨(i.val + (u - 1)) % n, Nat.mod_lt _ hn_pos⟩
              have hy_in_B : y ∈ cycArc n d hn_pos i :=
                Finset.mem_image.mpr ⟨u - 1, Finset.mem_range.mpr (by omega), rfl⟩
              have hy_in_prev : y ∈ prevArc := by
                refine Finset.mem_image.mpr ⟨d - 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
                change ((i₀.val + j * d) % n + (d - 1)) % n = (i.val + (u - 1)) % n
                have h1 : ((i₀.val + j * d) % n + (d - 1)) % n = (i₀.val + j * d + (d - 1)) % n := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                rw [h1]
                have hux_val : (i.val + u) % n = (i₀.val + (j + 1) * d) % n := congrArg Fin.val hux
                have heq1 : ((i.val + (u - 1)) + 1) % n = ((i₀.val + j * d + (d - 1)) + 1) % n := by
                  have h1d : i₀.val + j * d + (d - 1) + 1 = i₀.val + (j + 1) * d := by
                    rw [Nat.succ_mul]; omega
                  rw [show i.val + (u - 1) + 1 = i.val + u by omega, h1d, hux_val]
                have hmod1 : ((i.val + (u - 1)) % n + 1) % n = ((i₀.val + j * d + (d - 1)) % n + 1) % n := by
                  simpa [Nat.add_mod] using heq1
                set a1 := (i.val + (u - 1)) % n
                set a2 := (i₀.val + j * d + (d - 1)) % n
                have ha1 := Nat.mod_lt (i.val + (u - 1)) hn_pos
                have ha2 := Nat.mod_lt (i₀.val + j * d + (d - 1)) hn_pos
                have hcase : ∀ a : ℕ, a < n → (a + 1) % n = if a + 1 < n then a + 1 else 0 :=
                  fun a ha => by
                    split_ifs with hlt
                    · exact Nat.mod_eq_of_lt hlt
                    · have : a + 1 = n := by omega
                      rw [this, Nat.mod_self]
                rw [hcase a1 ha1, hcase a2 ha2] at hmod1
                split_ifs at hmod1 <;> omega
              have hBeq : cycArc n d hn_pos i = prevArc := by
                by_contra hBne
                exact Finset.disjoint_left.mp (hPdisj _ hBP _ ih hBne) hy_in_B hy_in_prev
              have hx_in_prev : x ∈ prevArc := hBeq ▸ hxB
              rcases Finset.mem_image.mp hx_in_prev with ⟨v, hv, hvx⟩
              have hvd : v < d := Finset.mem_range.mp hv
              have hv_mod : ((i₀.val + j * d) % n + v) % n = (i₀.val + (j + 1) * d) % n :=
                congrArg Fin.val hvx
              have hv_mod' : (i₀.val + j * d + v) % n = (i₀.val + j * d + d) % n := by
                have h1 : ((i₀.val + j * d) % n + v) % n = (i₀.val + j * d + v) % n := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                rw [h1] at hv_mod
                simpa [Nat.succ_mul, add_assoc] using hv_mod
              have hdiff : ((i₀.val + j * d) % n + v) % n = ((i₀.val + j * d) % n + d) % n := by
                simpa [Nat.add_mod] using hv_mod'
              set m0 := (i₀.val + j * d) % n
              have hm0 := Nat.mod_lt (i₀.val + j * d) hn_pos
              have hc : ∀ w : ℕ, w < n → (m0 + w) % n = if m0 + w < n then m0 + w else m0 + w - n :=
                fun w hw => by
                  split_ifs with hlt
                  · exact Nat.mod_eq_of_lt hlt
                  · conv_lhs => rw [show m0 + w = (m0 + w - n) + n by omega]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hc v (by omega), hc d hdn_lt] at hdiff
              split_ifs at hdiff <;> omega
            subst hu0
            have hi_eq : i = x := Fin.ext (by
              have h := congrArg Fin.val hux
              simp only [add_zero, Nat.mod_eq_of_lt i.isLt] at h
              exact h)
            rwa [hi_eq] at hBP
        let s : Fin d := ⟨i₀.val % d, Nat.mod_lt _ (by omega)⟩
        have hP_sub : P_of s ⊆ P := by
          intro B hB
          rcases Finset.mem_image.mp hB with ⟨t, _, rfl⟩
          have hi₀_div := Nat.div_add_mod i₀.val d
          let q₀ : ℕ := i₀.val / d
          let j : ℕ := (t.val + k - q₀ % k) % k
          have hj_eq : (i₀.val + j * d) % n = s.val + t.val * d := by
            have hq₀_lt : q₀ < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by linarith [i₀.isLt])
            have hq₀_mod : q₀ % k = q₀ := Nat.mod_eq_of_lt hq₀_lt
            have hi₀_eq : i₀.val = s.val + q₀ * d := by dsimp only [s, q₀]; linarith
            rw [hi₀_eq, add_assoc, ← add_mul]
            have hsum_mod : (q₀ + j) % k = t.val := by
              dsimp only [j]; rw [hq₀_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show q₀ + (t.val + k - q₀) = t.val + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt t.isLt]
            have hdiv_k := Nat.div_add_mod (q₀ + j) k
            rw [hsum_mod] at hdiv_k
            have hmul : (q₀ + j) * d = ((q₀ + j) / k) * n + t.val * d := by
              calc (q₀ + j) * d = (k * ((q₀ + j) / k) + t.val) * d := by rw [hdiv_k]
                _ = ((q₀ + j) / k) * (d * k) + t.val * d := by ring
                _ = ((q₀ + j) / k) * n + t.val * d := by rw [hdk]
            rw [hmul, show s.val + (((q₀ + j) / k) * n + t.val * d) =
              (s.val + t.val * d) + ((q₀ + j) / k) * n by ring, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by nlinarith [s.isLt, t.isLt])]
          have hmem := hstep_P j
          have heq : (⟨(i₀.val + j * d) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
              ⟨s.val + t.val * d, by nlinarith [s.isLt, t.isLt]⟩ := Fin.ext hj_eq
          rwa [heq] at hmem
        have hP_of_card : (P_of s).card = k := by
          rw [Finset.card_image_of_injective _ (hblock_inj s), Finset.card_univ, Fintype.card_fin]
        exact ⟨s, (Finset.eq_of_subset_of_card_le hP_sub (by rw [hP_of_card, hPcard])).symm⟩
      rw [extDivPow_coeff_charTwo hd_even hd_pos hη_homog]
      rw [← Finset.sum_subset (show Finset.univ.image P_of ⊆ SqFreePoly.unorderedPart Finset.univ k from
        fun P hP => by rcases Finset.mem_image.mp hP with ⟨s, _, rfl⟩; exact hP_mem s)]
      · rw [Finset.sum_image (fun s₁ _ s₂ _ h => hP_inj h)]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [P_of]
        rw [Finset.prod_image (fun t₁ _ t₂ _ h => hblock_inj s h)]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [cyclicArcForm_coeff_of_lt hn_pos hd_pos hdn_lt α]
        have hex : ∃ i : Fin n, cycArc n d hn_pos i = block s t :=
          ⟨⟨s.val + t.val * d, by nlinarith [s.isLt, t.isLt]⟩, rfl⟩
        rw [dif_pos hex]
        have heq_ch : hex.choose = ⟨s.val + t.val * d, by nlinarith [s.isLt, t.isLt]⟩ :=
          cycArc_injective hn_pos hd_pos hdn_lt hex.choose_spec
        rw [heq_ch]
      · intro P hP hnot
        by_contra hne
        rcases hP_classify P hP hne with ⟨s, rfl⟩
        exact hnot (Finset.mem_image_of_mem P_of (Finset.mem_univ s))
  have hcoeff_eq :
      algebraMap F2 K ((SqFreePoly.divPowMod2 ω k).coeff Finset.univ) =
      ∑ s : Fin d, (∏ t : Fin k, α ^ (2 ^ (t.val * d))) ^ (2 ^ s.val) := by
    rw [← hdivK_eq Finset.univ, hpull_univ, heval_nt]
  refine ⟨hcoeff_eq, ?_⟩
  have hsupp_univ : ∀ U : Finset (Fin n), U ≠ Finset.univ →
      (SqFreePoly.divPowMod2 ω k).coeff U = 0 := fun U hUne => by
    have h0 : algebraMap F2 K ((SqFreePoly.divPowMod2 ω k).coeff U) = 0 := by
      rw [← hdivK_eq U, ← hequiv, htop_scalar, extPullback_smul, ExtForm.smul_coeff]
      have hUlt : U.card < n := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ U, hUne⟩)
        simpa using this
      have hhom : ExtForm.IsHomog n (extPullback M (ExtForm.eSet (Finset.univ : Finset (Fin n)))) :=
        extPullback_isHomog M (by simpa using ExtForm.isHomog_eSet (Finset.univ : Finset (Fin n)))
      rw [hhom U (by omega), mul_zero]
    exact (RingHom.injective (algebraMap F2 K)) (by rw [h0, map_zero])
  constructor
  · intro hne
    have huniv_ne : (SqFreePoly.divPowMod2 ω k).coeff Finset.univ ≠ 0 := by
      intro h0; apply hne; ext U
      by_cases hU : U = Finset.univ
      · subst hU; exact h0
      · exact hsupp_univ U hU
    have huniv_one : (SqFreePoly.divPowMod2 ω k).coeff Finset.univ = 1 :=
      (f2_eq_zero_or_one _).resolve_left huniv_ne
    rw [← hcoeff_eq, huniv_one, map_one]
  · intro h1 h0
    rw [h0, SqFreePoly.zero_coeff, map_zero] at hcoeff_eq
    exact zero_ne_one (hcoeff_eq.trans h1)

/-- **HEADLINE THEOREM 1 (PART 1 — Universal Frobenius-Basis Divided-Power Theorem, ZERO Witt Rings!):**
Over `K = GaloisField 2 n` (`1 ≤ n`), for EVERY even `d` with `2 ≤ d ≤ n`, EVERY nonzero `α : K`,
and EVERY `F2`-basis equivalence `e : K ≃ₗ[F2] (Fin n → F2)`, letting
`ω := topForm d (fun x => Algebra.trace F2 K (α * (e.symm x) ^ (2 ^ d - 1)))`:
1. **Case `¬ (d ∣ n)` (Every odd `n > d`, every prime `n > d`, ALL `α ≠ 0`):**
   `SqFreePoly.divPowMod2 ω (n / d) ≠ 0`!
2. **Case `d ∣ n` (Exact Norm–Trace Dichotomy):**
   `algebraMap F2 K ((SqFreePoly.divPowMod2 ω (n / d)).coeff Finset.univ) = ∑ s : Fin d, (∏ t : Fin (n / d), α ^ (2 ^ (t.val * d))) ^ (2 ^ s.val)`
   and hence `SqFreePoly.divPowMod2 ω (n / d) ≠ 0 ↔ ∑ s : Fin d, (∏ t : Fin (n / d), α ^ (2 ^ (t.val * d))) ^ (2 ^ s.val) = 1`! -/
theorem frobenius_basis_divided_power_trace_monomial
    {n d : ℕ} (hn : 1 ≤ n) (hd_even : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {α : GaloisField 2 n} (hα : α ≠ 0)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)) :
    let K := GaloisField 2 n
    let ω := topForm d (fun x : Fin n → F2 =>
      Algebra.trace F2 K (α * (e.symm x) ^ (2 ^ d - 1)))
    (¬ (d ∣ n) → SqFreePoly.divPowMod2 ω (n / d) ≠ 0) ∧
    (d ∣ n →
      algebraMap F2 K ((SqFreePoly.divPowMod2 ω (n / d)).coeff Finset.univ) =
        ∑ s : Fin d, (∏ t : Fin (n / d), α ^ (2 ^ (t.val * d))) ^ (2 ^ s.val) ∧
      (SqFreePoly.divPowMod2 ω (n / d) ≠ 0 ↔
        (∑ s : Fin d, (∏ t : Fin (n / d), α ^ (2 ^ (t.val * d))) ^ (2 ^ s.val)) = 1)) :=
  ⟨frobenius_basis_divPow_not_dvd hn hd_even hd2 hdn hα e,
   frobenius_basis_divPow_dvd hn hd_even hd2 hdn e⟩

end FrobeniusTheoremOne

/-! ### 1.5: Sharpened Layer-1 `√n` Constant, Tag-Free `2.793 n`, & Multi-Output `3.793 n` -/

section TagFreeAndMultiOutput3793

/-- Elementary logarithmic bound: `Nat.log 2 N ≤ Nat.sqrt N + 1` for EVERY `N : ℕ`. -/
private lemma nat_log2_le_sqrt_add_one (N : ℕ) : Nat.log 2 N ≤ Nat.sqrt N + 1 := by
  by_cases hN16 : N < 16
  · interval_cases N <;> norm_num
  · set r := Nat.sqrt N
    have hr4 : 4 ≤ r := Nat.le_sqrt.mpr (by omega)
    have hlt_sq : N < (r + 1) * (r + 1) := Nat.lt_succ_sqrt N
    have hsq_le : ∀ t : ℕ, 4 ≤ t → (t + 1) * (t + 1) ≤ 2 ^ (t + 2) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ t ht ih =>
        have h2 : (t + 1 + 1) * (t + 1 + 1) ≤ 2 * ((t + 1) * (t + 1)) := by nlinarith
        rw [show t + 1 + 2 = (t + 2) + 1 by omega, pow_succ]
        nlinarith
    have hlt_pow : N < 2 ^ (r + 2) := lt_of_lt_of_le hlt_sq (hsq_le r hr4)
    have hlt_log := Nat.log_lt_of_lt_pow (by omega) hlt_pow
    omega

/-- Sharpened `√n` error constant in Module 28's `quaternary_code_190_93_bound`:
`190 * n ≤ 93 * N + 190 * k + 1425 * Nat.sqrt n + 58000` (using `93 * N < 190 * n ⇒ 4 * N < 9 * n ⇒ 2 * √N ≤ 3 * √n + 2`,
freeing `1900 * √n` when multiplied by `4` to absorb Layer `3..D` divided-power slack cleanly!). -/
private lemma quaternary_code_190_93_bound_sharp {N n k : ℕ}
    (𝒞 : Finset (Fin N → QuatSym))
    (hk : k ≤ n) (hcard : 𝒞.card = 2 ^ n)
    (hdist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → n - k + 1 ≤ quatDist u w) :
    190 * n ≤ 93 * N + 190 * k + 1425 * Nat.sqrt n + 58000 := by
  by_cases hN_big : 9 * n ≤ 4 * N
  · omega
  by_cases hN_small : N < 300
  · by_cases hn0 : n = 0
    · omega
    · have hcard2 : 2 ≤ 𝒞.card := by
        rw [hcard]
        exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < 𝒞.card)
      have hd_le : quatDist u w ≤ N := by rw [quatDist_eq_quatWt_add]; exact quatWt_le _
      have hd_ge := hdist u hu w hw hne
      omega
  have hN300 : 300 ≤ N := by omega
  have h4N_lt : 4 * N < 9 * n := by omega
  have h2sqrtN : 2 * Nat.sqrt N ≤ 3 * Nat.sqrt n + 2 := by
    have hNsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hn_lt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hlt_sq : (2 * Nat.sqrt N) * (2 * Nat.sqrt N) < (3 * Nat.sqrt n + 3) * (3 * Nat.sqrt n + 3) := by
      nlinarith
    by_contra hgt; push Not at hgt
    have : (3 * Nat.sqrt n + 3) * (3 * Nat.sqrt n + 3) ≤ (2 * Nat.sqrt N) * (2 * Nat.sqrt N) :=
      Nat.mul_le_mul (by omega) (by omega)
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
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hr17 : 17 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    have h152 : 152 * Nat.sqrt N + 1 ≤ 11 * N := by nlinarith
    dsimp only [L, m]; omega
  have hg4_le :
      (3 * (N : ℝ) - 2 * (m : ℝ) - 2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ)))) / 4 ≤
      (93 : ℝ) / 190 * (N : ℝ) := by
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
  have hL_err : 4 * (L : ℝ) + (N : ℝ) / (2 * (L : ℝ)) ≤ 5 * (Nat.sqrt N : ℝ) + 5 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_lt_L2 : (N : ℝ) ≤ (L : ℝ) * (L : ℝ) := by
      have : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
      exact_mod_cast le_of_lt this
    have hdiv : (N : ℝ) / (2 * (L : ℝ)) ≤ (L : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hL_eq : (L : ℝ) = (Nat.sqrt N : ℝ) + 1 := by dsimp only [L]; push_cast; rfl
    linarith
  have hd_ge : (93 : ℝ) / 190 * (N : ℝ) + 5 * (Nat.sqrt N : ℝ) + 5 ≤ (d : ℝ) := by
    have h190 : 93 * N + 950 * Nat.sqrt N + 950 ≤ 190 * d := by dsimp only [d]; omega
    have h190R : 93 * (N : ℝ) + 950 * (Nat.sqrt N : ℝ) + 950 ≤ 190 * (d : ℝ) := by exact_mod_cast h190
    linarith
  obtain ⟨hunz, hquad_le⟩ := flat_window_jacobiQuad_le (N := N) (m := m) (L := L)
    (by omega) hL_le_m (by omega) h52m (d : ℝ)
  have hquad_nonpos : jacobiQuad N m (d : ℝ)
      (fun j => if m - L ≤ j ∧ j < m then (Real.sqrt (krawW N j))⁻¹ else 0) ≤ 0 :=
    le_trans hquad_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg L) (by linarith))
  have h𝒞_ne : 𝒞.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hbound := quaternary_code_mrrw1_finite_bound 𝒞 h𝒞_ne hdist (by omega) h2m1 hunz hquad_nonpos
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hbound
  have hchern := krawW_chernoff_152 (N := N) (by omega)
  have h2n_le : (2 : ℝ) ^ n ≤ (234 * (N : ℝ)) * ((358 : ℝ) / 255) ^ N := by
    calc (2 : ℝ) ^ n ≤ 6 * (N : ℝ) * krawW N m := hbound
      _ ≤ 6 * (N : ℝ) * (39 * ((358 : ℝ) / 255) ^ N) := mul_le_mul_of_nonneg_left hchern (by positivity)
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
      _ ≤ ((234 * (N : ℝ)) * ((358 : ℝ) / 255) ^ N) ^ 190 := pow_le_pow_left₀ (by positivity) h2n_le 190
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
    have hpow_ge : (2 : ℝ) ^ (93 * N + 190 * (Nat.log 2 N + 9)) ≤ (2 : ℝ) ^ (190 * n) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_lt hge)
    exact not_lt_of_ge hpow_ge hpow190_lt
  have hlog_le := nat_log2_le_sqrt_add_one N
  omega

/-- Sharpened Layer-1 4-ary MRRW1 bound (`1425 * Nat.sqrt n` error term). -/
private lemma quaternary_krawtchouk_layer1_mrrw1_bound_sharp {K : Type*} [AddCommGroup K]
    [Module F2 K] [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k D : ℕ}
    (hD : 2 ≤ D) (hk : k ≤ Module.finrank F2 K)
    (hf : IsDirectionalDegResistant f k (2 ^ D - 2))
    (hdepth : HasDepthAtMost C D) (hcomp : ∀ x : K, C.eval x = f x) :
    let n := Module.finrank F2 K
    190 * n ≤ 93 * C.depthOneGates.card + 190 * k + 1425 * Nat.sqrt n + 58000 := by
  classical
  set n := Module.finrank F2 K
  set L₁ := C.depthOneGates
  set q₁ := L₁.card
  let e : Fin q₁ ≃ L₁ := L₁.equivFin.symm
  let Φ : K → (Fin q₁ → QuatSym) := fun h j => (C.Lx (e j).val h, C.Rx (e j).val h)
  have hΦ_add : ∀ x y : K, Φ (x + y) = Φ x + Φ y := fun x y => by
    funext j; simp [Φ, map_add]
  have hwt_lb : ∀ h : K, h ≠ 0 → n - k + 1 ≤ quatWt (Φ h) := by
    intro h hh_ne
    let S : Finset (Fin q₁) := Finset.univ.filter (fun j : Fin q₁ => Φ h j ≠ (0, 0))
    let W : Submodule F2 K := S.inf (fun j => LinearMap.ker (C.Lx (e j).val) ⊓ LinearMap.ker (C.Rx (e j).val))
    let ψ : Fin s → (K →ₗ[F2] F2) := fun i => C.Lx i h • C.Rx i + C.Rx i h • C.Lx i
    let W' : Submodule F2 K := S.inf (fun j => LinearMap.ker (ψ (e j).val))
    have hψh : ∀ i : Fin s, ψ i h = 0 := fun i => by
      simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [mul_comm (C.Rx i h) (C.Lx i h), f2_add_self]
    have hmem_inf : ∀ (I : Finset (Fin q₁)) (v : K),
        v ∈ I.inf (fun j => LinearMap.ker (ψ (e j).val)) ↔ ∀ j ∈ I, ψ (e j).val v = 0 := by
      intro I v
      induction I using Finset.induction_on with
      | empty => simp
      | insert j I hj ih =>
        rw [Finset.inf_insert, Submodule.mem_inf, LinearMap.mem_ker, ih]
        simp only [Finset.mem_insert, forall_eq_or_imp]
    have hhW' : h ∈ W' := (hmem_inf S h).mpr fun j _ => hψh (e j).val
    have hdimW' : n ≤ Module.finrank F2 W' + S.card := by
      have hgen : ∀ (I : Finset (Fin q₁)),
          n ≤ Module.finrank F2 ↥(I.inf (fun j => LinearMap.ker (ψ (e j).val))) + I.card := by
        intro I; induction I using Finset.induction_on with
        | empty => rw [Finset.inf_empty, Finset.card_empty, add_zero, finrank_top]
        | insert j I hj ih =>
          rw [Finset.inf_insert, Finset.card_insert_of_notMem hj]
          set M : Submodule F2 K := I.inf (fun j' => LinearMap.ker (ψ (e j').val))
          have hker := finrank_ker_add_one_ge ((ψ (e j).val).comp M.subtype)
          have hsub : LinearMap.ker (ψ (e j).val) ⊓ M = (LinearMap.ker ((ψ (e j).val).comp M.subtype)).map M.subtype := by
            ext x; simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map,
              LinearMap.comp_apply, Submodule.coe_subtype, Subtype.exists, exists_prop]
            exact ⟨fun ⟨h1, h2⟩ => ⟨x, h2, h1, rfl⟩, fun ⟨y, hyM, hy0, hyx⟩ => ⟨hyx ▸ hy0, hyx ▸ hyM⟩⟩
          rw [hsub, Submodule.finrank_map_subtype_eq]; omega
      exact hgen S
    have hdepth_le := C.hasDepthAtMost_iff_gateDepth_le.mp hdepth
    have hbase : ∀ g : Fin s, C.gateDepth g ≤ 1 →
        IsSumOfAffineProducts 0 (fun w : W' => C.evalGate (0 + w.val + h) g + C.evalGate (0 + w.val) g) := by
      intro g hg
      have h1 : C.IsDepthOne g := (C.gateDepth_eq_one_iff g).mp (le_antisymm hg (C.gateDepth_pos g))
      have hgL1 : g ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (C.gateDepth_eq_one_iff g).mpr h1⟩
      let j : Fin q₁ := e.symm ⟨g, hgL1⟩
      have hej : (e j).val = g := congrArg Subtype.val (e.apply_symm_apply ⟨g, hgL1⟩)
      have hψ0 : ∀ w : W', ψ g w.val = 0 := fun w => by
        by_cases hjS : j ∈ S
        · have hw := (hmem_inf S w.val).mp w.2 j hjS
          rwa [hej] at hw
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjS
          have hLx0 : C.Lx g h = 0 := by
            have := congrArg Prod.fst hjS; dsimp only [Φ] at this; rwa [hej] at this
          have hRx0 : C.Rx g h = 0 := by
            have := congrArg Prod.snd hjS; dsimp only [Φ] at this; rwa [hej] at this
          simp [ψ, hLx0, hRx0]
      have hconst : (fun w : W' => C.evalGate (0 + w.val + h) g + C.evalGate (0 + w.val) g) =
          fun _ => C.Lx g h * (C.Rx g 0 + C.Rc g) + C.Rx g h * (C.Lx g 0 + C.Lc g) + C.Lx g h * C.Rx g h := by
        funext w
        rw [depthOne_diff_eq C h1 0 h w.val]
        have h0 := hψ0 w
        simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
        calc C.Lx g h * C.Rx g w.val + C.Rx g h * C.Lx g w.val +
              (C.Lx g h * (C.Rx g 0 + C.Rc g) + C.Rx g h * (C.Lx g 0 + C.Lc g) + C.Lx g h * C.Rx g h)
            = 0 + (C.Lx g h * (C.Rx g 0 + C.Rc g) + C.Rx g h * (C.Lx g 0 + C.Lc g) + C.Lx g h * C.Rx g h) := by
              rw [h0]
          _ = _ := zero_add _
      rw [hconst]
      exact IsSumOfAffineProducts.of_const 0 _
    -- Induct on gate depth `l` (`1 ≤ l ≤ D`): `D_h g|_{W'}` has degree `≤ 2 ^ l - 2`!
    have hgate_deg : ∀ (l : ℕ), 1 ≤ l → ∀ g : Fin s, C.gateDepth g ≤ l →
        IsSumOfAffineProducts (2 ^ l - 2)
          (fun w : W' => C.evalGate (0 + w.val + h) g + C.evalGate (0 + w.val) g) := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base =>
        intro g hg; simpa using hbase g hg
      | succ l hl ih =>
        intro g hg
        by_cases hgl : C.gateDepth g ≤ l
        · exact (ih g hgl).mono (by
            have : 2 ^ l ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega)
        · have hge_deg : ∀ j : Fin s, C.gateDepth j ≤ l →
              IsSumOfAffineProducts (2 ^ l) (fun w : W' => C.evalGate (0 + w.val) j) := by
            clear g hg hgl ih
            intro j hj
            induction l, hl using Nat.le_induction generalizing j with
            | base =>
              have hj1 : C.IsDepthOne j := (C.gateDepth_eq_one_iff j).mp (le_antisymm hj (C.gateDepth_pos j))
              have hfn : (fun w : W' => C.evalGate (0 + w.val) j) =
                  fun w => ((C.Lx j ∘ₗ W'.subtype) w + C.Lc j) * ((C.Rx j ∘ₗ W'.subtype) w + C.Rc j) := by
                funext w; rw [C.evalGate_of_isDepthOne hj1]; simp
              rw [hfn]
              exact (IsSumOfAffineProducts.of_affine (d := 1) le_rfl _ _).mul
                (IsSumOfAffineProducts.of_affine (d := 1) le_rfl _ _)
            | succ l' hl' ihl =>
              have hL_deg : IsSumOfAffineProducts (2 ^ l') (fun w : W' => C.evalL (0 + w.val) j) := by
                have hfn : (fun w : W' => C.evalL (0 + w.val) j) =
                    fun w => ((C.Lx j ∘ₗ W'.subtype) w + C.Lc j) + ∑ u : Fin s, C.Lp j u * C.evalGate (0 + w.val) u := by
                  funext w; unfold AndXorCircuit.evalL; simp; ring
                rw [hfn]
                refine (IsSumOfAffineProducts.of_affine (d := 2 ^ l') (Nat.one_le_pow l' 2 (by norm_num)) _ _).add
                  (IsSumOfAffineProducts.finset_sum Finset.univ _ fun u _ => ?_)
                by_cases hlp : C.Lp j u = 0
                · simpa [hlp] using IsSumOfAffineProducts.of_const (W := W') (2 ^ l') 0
                · have hu_lt : C.gateDepth u < C.gateDepth j := C.gateDepth_lt_of_dep (Or.inl hlp)
                  exact (ihl u (by omega)).smul_const (C.Lp j u)
              have hR_deg : IsSumOfAffineProducts (2 ^ l') (fun w : W' => C.evalR (0 + w.val) j) := by
                have hfn : (fun w : W' => C.evalR (0 + w.val) j) =
                    fun w => ((C.Rx j ∘ₗ W'.subtype) w + C.Rc j) + ∑ u : Fin s, C.Rp j u * C.evalGate (0 + w.val) u := by
                  funext w; unfold AndXorCircuit.evalR; simp; ring
                rw [hfn]
                refine (IsSumOfAffineProducts.of_affine (d := 2 ^ l') (Nat.one_le_pow l' 2 (by norm_num)) _ _).add
                  (IsSumOfAffineProducts.finset_sum Finset.univ _ fun u _ => ?_)
                by_cases hrp : C.Rp j u = 0
                · simpa [hrp] using IsSumOfAffineProducts.of_const (W := W') (2 ^ l') 0
                · have hu_lt : C.gateDepth u < C.gateDepth j := C.gateDepth_lt_of_dep (Or.inr hrp)
                  exact (ihl u (by omega)).smul_const (C.Rp j u)
              have hfn : (fun w : W' => C.evalGate (0 + w.val) j) =
                  fun w => C.evalL (0 + w.val) j * C.evalR (0 + w.val) j :=
                funext fun w => C.evalGate_eq _ j
              rw [hfn]
              exact (hL_deg.mul hR_deg).mono (by rw [pow_succ]; omega)
          have hL_eval : IsSumOfAffineProducts (2 ^ l) (fun w : W' => C.evalL (0 + w.val) g) := by
            have hfn : (fun w : W' => C.evalL (0 + w.val) g) =
                fun w => ((C.Lx g ∘ₗ W'.subtype) w + C.Lc g) + ∑ u : Fin s, C.Lp g u * C.evalGate (0 + w.val) u := by
              funext w; unfold AndXorCircuit.evalL; simp; ring
            rw [hfn]
            refine (IsSumOfAffineProducts.of_affine (d := 2 ^ l) (Nat.one_le_pow l 2 (by norm_num)) _ _).add
              (IsSumOfAffineProducts.finset_sum Finset.univ _ fun u _ => ?_)
            by_cases hlp : C.Lp g u = 0
            · simpa [hlp] using IsSumOfAffineProducts.of_const (W := W') (2 ^ l) 0
            · have hu_lt := C.gateDepth_lt_of_dep (Or.inl hlp)
              exact (hge_deg u (by omega)).smul_const (C.Lp g u)
          have hR_eval : IsSumOfAffineProducts (2 ^ l) (fun w : W' => C.evalR (0 + w.val) g) := by
            have hfn : (fun w : W' => C.evalR (0 + w.val) g) =
                fun w => ((C.Rx g ∘ₗ W'.subtype) w + C.Rc g) + ∑ u : Fin s, C.Rp g u * C.evalGate (0 + w.val) u := by
              funext w; unfold AndXorCircuit.evalR; simp; ring
            rw [hfn]
            refine (IsSumOfAffineProducts.of_affine (d := 2 ^ l) (Nat.one_le_pow l 2 (by norm_num)) _ _).add
              (IsSumOfAffineProducts.finset_sum Finset.univ _ fun u _ => ?_)
            by_cases hrp : C.Rp g u = 0
            · simpa [hrp] using IsSumOfAffineProducts.of_const (W := W') (2 ^ l) 0
            · have hu_lt := C.gateDepth_lt_of_dep (Or.inr hrp)
              exact (hge_deg u (by omega)).smul_const (C.Rp g u)
          have hDL : IsSumOfAffineProducts (2 ^ l - 2)
              (fun w : W' => C.evalL (0 + w.val + h) g + C.evalL (0 + w.val) g) := by
            have hfn : (fun w : W' => C.evalL (0 + w.val + h) g + C.evalL (0 + w.val) g) =
                fun w => C.Lx g h + ∑ u : Fin s, C.Lp g u * (C.evalGate (0 + w.val + h) u + C.evalGate (0 + w.val) u) := by
              funext w; unfold AndXorCircuit.evalL; rw [map_add]
              simp only [mul_add, Finset.sum_add_distrib]
              have h1 : ∀ a b : F2, a + a = 0 := fun a _ => f2_add_self a
              have hsum0 : (∑ u : Fin s, C.Lp g u * C.evalGate (0 + w.val) u) +
                  (∑ u : Fin s, C.Lp g u * C.evalGate (0 + w.val) u) = 0 := f2_add_self _
              calc C.Lx g (0 + w.val) + C.Lx g h + (∑ u : Fin s, C.Lp g u * C.evalGate (0 + w.val + h) u) + C.Lc g +
                    (C.Lx g (0 + w.val) + (∑ u : Fin s, C.Lp g u * C.evalGate (0 + w.val) u) + C.Lc g)
                  = (C.Lx g (0 + w.val) + C.Lx g (0 + w.val)) + (C.Lc g + C.Lc g) + C.Lx g h +
                      ((∑ u : Fin s, C.Lp g u * C.evalGate (0 + w.val + h) u) +
                        (∑ u : Fin s, C.Lp g u * C.evalGate (0 + w.val) u)) := by ring
                _ = C.Lx g h + ((∑ u : Fin s, C.Lp g u * C.evalGate (0 + w.val + h) u) +
                      (∑ u : Fin s, C.Lp g u * C.evalGate (0 + w.val) u)) := by
                    rw [f2_add_self, f2_add_self, zero_add, zero_add]
            rw [hfn]
            refine (IsSumOfAffineProducts.of_const (2 ^ l - 2) (C.Lx g h)).add
              (IsSumOfAffineProducts.finset_sum Finset.univ _ fun u _ => ?_)
            by_cases hlp : C.Lp g u = 0
            · simpa [hlp] using IsSumOfAffineProducts.of_const (W := W') (2 ^ l - 2) 0
            · have hu_lt := C.gateDepth_lt_of_dep (Or.inl hlp)
              exact (ih u (by omega)).smul_const (C.Lp g u)
          have hDR : IsSumOfAffineProducts (2 ^ l - 2)
              (fun w : W' => C.evalR (0 + w.val + h) g + C.evalR (0 + w.val) g) := by
            have hfn : (fun w : W' => C.evalR (0 + w.val + h) g + C.evalR (0 + w.val) g) =
                fun w => C.Rx g h + ∑ u : Fin s, C.Rp g u * (C.evalGate (0 + w.val + h) u + C.evalGate (0 + w.val) u) := by
              funext w; unfold AndXorCircuit.evalR; rw [map_add]
              simp only [mul_add, Finset.sum_add_distrib]
              calc C.Rx g (0 + w.val) + C.Rx g h + (∑ u : Fin s, C.Rp g u * C.evalGate (0 + w.val + h) u) + C.Rc g +
                    (C.Rx g (0 + w.val) + (∑ u : Fin s, C.Rp g u * C.evalGate (0 + w.val) u) + C.Rc g)
                  = (C.Rx g (0 + w.val) + C.Rx g (0 + w.val)) + (C.Rc g + C.Rc g) + C.Rx g h +
                      ((∑ u : Fin s, C.Rp g u * C.evalGate (0 + w.val + h) u) +
                        (∑ u : Fin s, C.Rp g u * C.evalGate (0 + w.val) u)) := by ring
                _ = C.Rx g h + ((∑ u : Fin s, C.Rp g u * C.evalGate (0 + w.val + h) u) +
                      (∑ u : Fin s, C.Rp g u * C.evalGate (0 + w.val) u)) := by
                    rw [f2_add_self, f2_add_self, zero_add, zero_add]
            rw [hfn]
            refine (IsSumOfAffineProducts.of_const (2 ^ l - 2) (C.Rx g h)).add
              (IsSumOfAffineProducts.finset_sum Finset.univ _ fun u _ => ?_)
            by_cases hrp : C.Rp g u = 0
            · simpa [hrp] using IsSumOfAffineProducts.of_const (W := W') (2 ^ l - 2) 0
            · have hu_lt := C.gateDepth_lt_of_dep (Or.inr hrp)
              exact (ih u (by omega)).smul_const (C.Rp g u)
          -- Product derivative identity: `D_h (L * R) = (D_h L) * R + L * (D_h R) + (D_h L) * (D_h R)`!
          have hfn : (fun w : W' => C.evalGate (0 + w.val + h) g + C.evalGate (0 + w.val) g) =
              fun w =>
                (C.evalL (0 + w.val + h) g + C.evalL (0 + w.val) g) * C.evalR (0 + w.val) g +
                C.evalL (0 + w.val) g * (C.evalR (0 + w.val + h) g + C.evalR (0 + w.val) g) +
                (C.evalL (0 + w.val + h) g + C.evalL (0 + w.val) g) *
                  (C.evalR (0 + w.val + h) g + C.evalR (0 + w.val) g) := by
            funext w; rw [C.evalGate_eq, C.evalGate_eq]
            set L1 := C.evalL (0 + w.val + h) g; set L0 := C.evalL (0 + w.val) g
            set R1 := C.evalR (0 + w.val + h) g; set R0 := C.evalR (0 + w.val) g
            rcases f2_eq_zero_or_one L1 with h1 | h1 <;>
              rcases f2_eq_zero_or_one L0 with h2 | h2 <;>
              rcases f2_eq_zero_or_one R1 with h3 | h3 <;>
              rcases f2_eq_zero_or_one R0 with h4 | h4 <;>
              (rw [h1, h2, h3, h4]; decide)
          rw [hfn]
          have h2l_ge2 : 2 ≤ 2 ^ l := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hl)
          have hdeg1 : (2 ^ l - 2) + 2 ^ l ≤ 2 ^ (l + 1) - 2 := by rw [pow_succ]; omega
          have hdeg2 : 2 ^ l + (2 ^ l - 2) ≤ 2 ^ (l + 1) - 2 := by rw [pow_succ]; omega
          have hdeg3 : (2 ^ l - 2) + (2 ^ l - 2) ≤ 2 ^ (l + 1) - 2 := by rw [pow_succ]; omega
          exact (((hDL.mul hR_eval).mono hdeg1).add ((hL_eval.mul hDR).mono hdeg2)).add
            ((hDL.mul hDR).mono hdeg3)
    have hf_deg : IsSumOfAffineProducts (2 ^ D - 2) (fun w : W' => f (0 + w.val + h) + f (0 + w.val)) := by
      have hfn : (fun w : W' => f (0 + w.val + h) + f (0 + w.val)) =
          fun w => C.Ox h + ∑ g : Fin s, C.Op g * (C.evalGate (0 + w.val + h) g + C.evalGate (0 + w.val) g) := by
        funext w; rw [← hcomp, ← hcomp]; unfold AndXorCircuit.eval; rw [map_add]
        simp only [mul_add, Finset.sum_add_distrib]
        calc C.Ox (0 + w.val) + C.Ox h + (∑ g : Fin s, C.Op g * C.evalGate (0 + w.val + h) g) + C.Oc +
              (C.Ox (0 + w.val) + (∑ g : Fin s, C.Op g * C.evalGate (0 + w.val) g) + C.Oc)
            = (C.Ox (0 + w.val) + C.Ox (0 + w.val)) + (C.Oc + C.Oc) + C.Ox h +
                ((∑ g : Fin s, C.Op g * C.evalGate (0 + w.val + h) g) +
                  (∑ g : Fin s, C.Op g * C.evalGate (0 + w.val) g)) := by ring
          _ = C.Ox h + ((∑ g : Fin s, C.Op g * C.evalGate (0 + w.val + h) g) +
                (∑ g : Fin s, C.Op g * C.evalGate (0 + w.val) g)) := by
              rw [f2_add_self, f2_add_self, zero_add, zero_add]
      rw [hfn]
      exact (IsSumOfAffineProducts.of_const (2 ^ D - 2) (C.Ox h)).add
        (IsSumOfAffineProducts.finset_sum Finset.univ _ fun g _ =>
          (hgate_deg D (by omega) g (hdepth_le g)).smul_const (C.Op g))
    have hdim_lt : Module.finrank F2 W' < k := by
      by_contra hge
      exact hf 0 W' h (Nat.le_of_not_lt hge) hhW' hh_ne hf_deg
    change n - k + 1 ≤ S.card
    omega
  have hadd_self_K : ∀ y : K, y + y = 0 := fun y => by
    have h11 : (1 : F2) + 1 = 0 := by decide
    have h := congrArg (fun c : F2 => c • y) h11
    simpa [add_smul] using h
  -- `Φ` is injective whenever `n - k + 1 ≥ 1` (since `k ≤ n`), so `𝒞 = image Φ` has size `2 ^ n`!
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    by_contra hne
    have hxy0 : x + y ≠ 0 := by
      intro h0
      have : x = y := by
        calc x = x + (y + y) := by rw [hadd_self_K y, add_zero]
          _ = (x + y) + y := by abel
          _ = y := by rw [h0, zero_add]
      exact hne this
    have hwt := hwt_lb (x + y) hxy0
    have hΦ0 : ∀ j : Fin q₁, Φ (x + y) j = (0, 0) := fun j => by
      have := congrFun (hΦ_add x y) j
      rw [this, hxy]
      exact quatSym_add_self _
    have hwt0 : quatWt (Φ (x + y)) = 0 := by simp [quatWt, hΦ0]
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
      have : x = y := by
        calc x = x + (y + y) := by rw [hadd_self_K y, add_zero]
          _ = (x + y) + y := by abel
          _ = y := by rw [h0, zero_add]
      exact hne (congrArg Φ this)
    rw [quatDist_eq_quatWt_add, ← hΦ_add]
    exact hwt_lb (x + y) hxy_ne
  exact quaternary_code_190_93_bound_sharp 𝒞 hk h𝒞_card h𝒞_dist

/-- **HEADLINE THEOREM 2 (PART 1 — Corollary 1A: Tag-Free Single-Output `2.793 n` World Record!):**
For **EVERY prime `n ≥ 4096`** and **EVERY `F2`-basis equivalence `e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)`**,
setting `D := Nat.log 2 (Nat.sqrt n)` (`D ≥ 6`) and `k_n = O(n^{3/4})`, the **PURE UNMODIFIED
SINGLE TRACE MONOMIAL** `f_n(x) := Tr_{𝔽_{2^n}/𝔽_2}((e.symm x)^{2^{2^D} - 1})` (**ZERO tag bits!**)
unconditionally satisfies for EVERY depth-`≤ D` `AndXorCircuit (Fin n → F2) s` computing `f_n`:
- Layer 1: `190 * n ≤ 93 * C.depthOneGates.card + 190 * k_n + 1425 * Nat.sqrt n + 58000` (`> 2.043 n`),
- Layer 2: `n + 1 ≤ 2 * C.depthTwoGates.card + k_n` (`≥ 0.500 n`),
- Layers `3..D`: `(2 ^ (D - 2) - 1) * (n / 2 ^ D) ≤ ∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card`,
- Exact rational world record (`1039 / 372 = 2.79301...`, ZERO `k₀` tag-variable loss!):
  `1039 * n ≤ 372 * s + 946 * k_n + 93 * 2 ^ D + 7600 * Nat.sqrt n + 232000`! -/
theorem tag_free_pure_trace_super_two_point_seven_nine_n
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : 4096 ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)) :
    let D := Nat.log 2 (Nat.sqrt n)
    let r := 2 ^ D - 1
    let w := n / (r - 2) + r + 3
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let f_n : (Fin n → F2) → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) ((e.symm x) ^ (2 ^ (2 ^ D) - 1))
    6 ≤ D ∧
    k_n ≤ 2 * Nat.sqrt (n * (3 * Nat.sqrt n + 19)) + Nat.sqrt n ∧
    ∀ {s : ℕ} (C : AndXorCircuit (Fin n → F2) s),
      HasDepthAtMost C D → (∀ x : Fin n → F2, C.eval x = f_n x) →
      190 * n ≤ 93 * C.depthOneGates.card + 190 * k_n + 1425 * Nat.sqrt n + 58000 ∧
      n + 1 ≤ 2 * C.depthTwoGates.card + k_n ∧
      (2 ^ (D - 2) - 1) * (n / 2 ^ D) ≤ ∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card ∧
      1039 * n ≤ 372 * s + 946 * k_n + 93 * 2 ^ D + 7600 * Nat.sqrt n + 232000 := by
  intro D r w T k_n f_n
  obtain ⟨hD6, _, hkn_ub, hkn_le_n, hres⟩ := prime_m_exact_deg_two_pow_ore_resistant hn_prime hn
  have hsq_ge : 64 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have h2D_ge64 : 64 ≤ 2 ^ D :=
    le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) hD6)
  have h2D_le_sq : 2 ^ D ≤ Nat.sqrt n := Nat.pow_log_le_self 2 (by omega)
  have h2D_le_n : 2 ^ D ≤ n := le_trans h2D_le_sq (Nat.sqrt_le_self n)
  have h2D_even : Even (2 ^ D) := ⟨2 ^ (D - 1), by
    conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ]
    ring⟩
  have hnot_dvd : ¬ (2 ^ D ∣ n) := by
    intro hdvd
    have h2dvd : 2 ∣ n := dvd_trans (dvd_pow_self 2 (by omega : D ≠ 0)) hdvd
    have hodd := hn_prime.odd_of_ne_two (by omega)
    rcases hodd with ⟨m, hm⟩
    rcases h2dvd with ⟨q, hq⟩
    omega
  have hdp : SqFreePoly.divPowMod2 (topForm (2 ^ D) f_n) (n / 2 ^ D) ≠ 0 := by
    have h1 := (frobenius_basis_divided_power_trace_monomial (n := n) (d := 2 ^ D)
      (by omega) h2D_even (by omega) h2D_le_n (α := (1 : GaloisField 2 n)) one_ne_zero e).1 hnot_dvd
    simpa [f_n] using h1
  refine ⟨hD6, hkn_ub, fun {s} C hdepth hcomp => ?_⟩
  let _instF : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  let C' : AndXorCircuit (GaloisField 2 n) s := comapCircuit C e.toLinearMap
  have hdepth' : HasDepthAtMost C' D := comapCircuit_hasDepthAtMost C e.toLinearMap hdepth
  have hcomp' : ∀ x : GaloisField 2 n, C'.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (2 ^ D) - 1)) :=
    fun x => by rw [comapCircuit_eval, hcomp]; simp [f_n]
  have hL1 := quaternary_krawtchouk_layer1_mrrw1_bound_sharp C' (by omega) (by rw [hfin]; exact hkn_le_n)
    hres hdepth' hcomp'
  have hL2 := depth_D_layer2_alternating_polar_bound C' (by omega) (by rw [hfin]; omega)
    hres hdepth' hcomp'
  rw [hfin, comapCircuit_depthOneGates] at hL1
  rw [hfin, comapCircuit_depthTwoGates] at hL2
  change 190 * n ≤ 93 * C.depthOneGates.card + 190 * k_n + 1425 * Nat.sqrt n + 58000 at hL1
  change n + 1 ≤ 2 * C.depthTwoGates.card + k_n at hL2
  have hUp := char2_divided_power_upper_layers_sum_bound C (by omega) hdepth hcomp hdp
  have hsum_le := C.card_depthOne_add_depthTwo_add_upper_le (D := D)
  have hpow4 : 4 * (2 ^ (D - 2) - 1) + 4 = 2 ^ D := by
    have h1 : 1 ≤ 2 ^ (D - 2) := Nat.one_le_pow _ 2 (by norm_num)
    have h4 : 4 * 2 ^ (D - 2) = 2 ^ D := by
      conv_rhs => rw [show D = (D - 2) + 2 by omega, pow_add]
      norm_num; ring
    omega
  -- Upper bound `n / 2 ^ D ≤ 2 * Nat.sqrt n + 2`!
  have hdiv_le : n / 2 ^ D ≤ 2 * Nat.sqrt n + 2 := by
    have h2D1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ, mul_comm]
    have hsq_lt : Nat.sqrt n < 2 * 2 ^ D := h2D1 ▸ Nat.lt_pow_succ_log_self (by norm_num) (Nat.sqrt n)
    have hn_lt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hmul : (n / 2 ^ D) * 2 ^ D ≤ n := Nat.div_mul_le_self n (2 ^ D)
    by_contra hgt
    have hge : 2 * Nat.sqrt n + 3 ≤ n / 2 ^ D := by omega
    have hlb : (2 * Nat.sqrt n + 3) * (2 * 2 ^ D) ≤ 2 * n := by
      have := Nat.mul_le_mul_right (2 ^ D) hge; linarith
    nlinarith
  have hn_pack : n ≤ (n / 2 ^ D) * 2 ^ D + 2 ^ D := by
    have hdiv := Nat.div_add_mod n (2 ^ D)
    have hmod := Nat.mod_lt n (by omega : 0 < 2 ^ D)
    linarith
  have hup_scaled : 93 * ((n / 2 ^ D) * 2 ^ D) ≤
      372 * (∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card) + 372 * (n / 2 ^ D) := by
    have h1 : 93 * ((n / 2 ^ D) * 2 ^ D) = 372 * ((2 ^ (D - 2) - 1) * (n / 2 ^ D)) + 372 * (n / 2 ^ D) := by
      calc 93 * ((n / 2 ^ D) * 2 ^ D)
          = 93 * ((n / 2 ^ D) * (4 * (2 ^ (D - 2) - 1) + 4)) := by rw [hpow4]
        _ = 372 * ((2 ^ (D - 2) - 1) * (n / 2 ^ D)) + 372 * (n / 2 ^ D) := by ring
    have h2 : 372 * ((2 ^ (D - 2) - 1) * (n / 2 ^ D)) ≤
        372 * (∑ l ∈ Finset.Icc 3 D, (C.gatesOfDepth l).card) := Nat.mul_le_mul_left 372 hUp
    omega
  have h93n : 93 * n ≤ 93 * ((n / 2 ^ D) * 2 ^ D) + 93 * 2 ^ D := by
    calc 93 * n ≤ 93 * ((n / 2 ^ D) * 2 ^ D + 2 ^ D) := Nat.mul_le_mul_left 93 hn_pack
      _ = 93 * ((n / 2 ^ D) * 2 ^ D) + 93 * 2 ^ D := by ring
  refine ⟨hL1, hL2, hUp, ?_⟩
  omega

/-- **HEADLINE THEOREM 3 (PART 1 — Theorem 2: Multi-Output `n → n` Depth-`D` `3.793 n` World Record!):**
For **EVERY prime `n ≥ 4096`** and **EVERY `F2`-basis `e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)`**,
setting `D := Nat.log 2 (Nat.sqrt n)` and `G_n(x) := e (x ^ (2 ^ (2 ^ D) - 1))` (the pure `n`-input,
`n`-output field exponentiation `x ↦ x^{2^{2^D} - 1}`, ZERO tags!), EVERY depth-`≤ D`
`MultiOutputAndXorCircuit (GaloisField 2 n) n s` computing `G_n` (arbitrary fan-out, arbitrary
skip edges, unlimited free XOR/NOT) satisfies:
- Layer `D` linear-independence floor: `n ≤ (C.baseCircuit.gatesOfDepth D).card`,
- Exact rational `3.79301 n - O(n^{3/4})` World Record (smashing `3.2493 n` by `+0.544 n`!):
  `1411 * n ≤ 372 * s + 946 * k_n + 93 * 2 ^ D + 7600 * Nat.sqrt n + 232000`! -/
theorem multi_output_depth_D_super_three_point_seven_nine_n
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : 4096 ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)) :
    let D := Nat.log 2 (Nat.sqrt n)
    let r := 2 ^ D - 1
    let w := n / (r - 2) + r + 3
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    6 ≤ D ∧
    k_n ≤ 2 * Nat.sqrt (n * (3 * Nat.sqrt n + 19)) + Nat.sqrt n ∧
    ∀ {s : ℕ} (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s),
      HasDepthAtMost C.baseCircuit D →
      (∀ x : GaloisField 2 n, C.evalVec x = e (x ^ (2 ^ (2 ^ D) - 1))) →
      n ≤ (C.baseCircuit.gatesOfDepth D).card ∧
      1411 * n ≤ 372 * s + 946 * k_n + 93 * 2 ^ D + 7600 * Nat.sqrt n + 232000 := by
  classical
  intro D r w T k_n
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn0 : n ≠ 0 := by omega
  have hfin : Module.finrank F2 K = n := GaloisField.finrank 2 hn0
  obtain ⟨hD6, _, hkn_ub, hkn_le_n, hres⟩ := prime_m_exact_deg_two_pow_ore_resistant hn_prime hn
  have hsq_ge : 64 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have h2D_ge64 : 64 ≤ 2 ^ D :=
    le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) hD6)
  have h2D_le_sq : 2 ^ D ≤ Nat.sqrt n := Nat.pow_log_le_self 2 (by omega)
  have h2D_le_n : 2 ^ D ≤ n := le_trans h2D_le_sq (Nat.sqrt_le_self n)
  have h2D_even : Even (2 ^ D) := ⟨2 ^ (D - 1), by
    conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ]
    omega⟩
  have hnot_dvd : ¬ (2 ^ D ∣ n) := by
    intro hdvd
    have h2dvd : 2 ∣ n := dvd_trans (dvd_pow_self 2 (by omega : D ≠ 0)) hdvd
    rcases hn_prime.odd_of_ne_two (by omega) with ⟨m, hm⟩
    rcases h2dvd with ⟨q, hq⟩
    omega
  refine ⟨hD6, hkn_ub, fun {s} C hdepth hcomp => ?_⟩
  -- Step 1: Layer `D` linear independence (`n ≤ (C.baseCircuit.gatesOfDepth D).card`) via Theorem 1!
  set LD := C.baseCircuit.gatesOfDepth D
  let φD : (Fin n → F2) →ₗ[F2] (LD → F2) :=
    { toFun := fun v g => ∑ j : Fin n, v j * C.Op j g.val
      map_add' := fun u v => by funext g; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext g; simp [mul_assoc, Finset.mul_sum] }
  have hφD_inj : Function.Injective φD := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    -- Represent `x ↦ ∑ j, v j * e(x) j` as `Tr(α * x)` for a unique `α ≠ 0`!
    let linV : K →ₗ[F2] F2 :=
      { toFun := fun y => ∑ j : Fin n, v j * e y j
        map_add' := fun y₁ y₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y => by simp [map_smul, mul_left_comm, Finset.mul_sum] }
    obtain ⟨α, hα_eq⟩ := exists_trace_repr_linear hn0 linV
    have hα_ne : α ≠ 0 := by
      intro hα0
      apply hv_ne
      funext j₀
      have h0 : linV (e.symm (Pi.single j₀ 1)) = 0 := by rw [hα_eq, hα0, zero_mul, map_zero]
      change (∑ j : Fin n, v j * e (e.symm (Pi.single j₀ 1)) j) = 0 at h0
      rw [e.apply_symm_apply, Finset.sum_eq_single j₀] at h0
      · simpa using h0
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    -- The single-output circuit `C_v := C.toSingleOutput v` has `Op g = 0` for EVERY `g ∈ LD`!
    let C_v : AndXorCircuit (Fin n → F2) s := comapCircuit (C.toSingleOutput v) e.symm.toLinearMap
    have hC_v_eval : ∀ x : Fin n → F2,
        C_v.eval x = Algebra.trace F2 K (α * (e.symm x) ^ (2 ^ (2 ^ D) - 1)) := fun x => by
      rw [comapCircuit_eval, C.toSingleOutput_eval]
      have hvec := hcomp (e.symm x)
      have h1 : (∑ j : Fin n, v j * C.evalOut (e.symm x) j) =
          ∑ j : Fin n, v j * e ((e.symm x) ^ (2 ^ (2 ^ D) - 1)) j :=
        Finset.sum_congr rfl fun j _ => by
          have := congrFun hvec j; dsimp only [MultiOutputAndXorCircuit.evalVec] at this; rw [this]
      change (∑ j : Fin n, v j * C.evalOut (e.symm x) j) = _
      rw [h1]; exact hα_eq _
    -- Every gate of `C_v` with `C_v.Op g ≠ 0` has depth `≤ D - 1`, hence `DegLe (2 ^ (D - 1))`!
    have hdeg_Cv : DegLe C_v.eval (2 ^ (D - 1)) := by
      have hfn : C_v.eval = fun x => (C_v.Ox x + ∑ g : Fin s, C_v.Op g * C_v.evalGate x g) + C_v.Oc := rfl
      rw [hfn]
      have h1_le : 1 ≤ 2 ^ (D - 1) := Nat.one_le_pow _ 2 (by norm_num)
      refine degLe_add (degLe_add (degLe_mono (degLe_linearMap C_v.Ox) h1_le) ?_) (degLe_const C_v.Oc _)
      have hsum_deg : ∀ (I : Finset (Fin s)),
          DegLe (fun x => ∑ g ∈ I, C_v.Op g * C_v.evalGate x g) (2 ^ (D - 1)) := by
        intro I; induction I using Finset.induction_on with
        | empty => simpa using degLe_const (0 : F2) (2 ^ (D - 1))
        | insert g I hg ih =>
          have hfn' : (fun x => ∑ u ∈ insert g I, C_v.Op u * C_v.evalGate x u) =
              fun x => C_v.Op g * C_v.evalGate x g + ∑ u ∈ I, C_v.Op u * C_v.evalGate x u := by
            funext x; exact Finset.sum_insert hg
          rw [hfn']
          refine degLe_add ?_ ih
          by_cases hOp0 : C_v.Op g = 0
          · simpa [hOp0] using degLe_const (0 : F2) (2 ^ (D - 1))
          · have hnotLD : g ∉ LD := by
              intro hgLD
              have h0 := congrFun hv ⟨g, hgLD⟩
              exact hOp0 h0
            have hleD : C.baseCircuit.gateDepth g ≤ D :=
              (C.baseCircuit.hasDepthAtMost_iff_gateDepth_le.mp hdepth) g
            have hneD : C.baseCircuit.gateDepth g ≠ D := fun h =>
              hnotLD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hgd : C_v.gateDepth g ≤ D - 1 := by
              rw [comapCircuit_gateDepth, C.toSingleOutput_gateDepth]; omega
            have hgd_deg := circuit_evalGate_degLe_two_pow C_v (D - 1) (by omega) g hgd
            have hcm : (fun x => C_v.Op g * C_v.evalGate x g) =
                fun x => (fun _ => C_v.Op g) x * C_v.evalGate x g := rfl
            rw [hcm]
            simpa using degLe_mul (degLe_const (C_v.Op g) 0) hgd_deg
      exact hsum_deg Finset.univ
    have hpow_lt : 2 ^ (D - 1) < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have htop0 : topForm (2 ^ D) (fun x : Fin n → F2 =>
        Algebra.trace F2 K (α * (e.symm x) ^ (2 ^ (2 ^ D) - 1))) = 0 := by
      have hfn : (fun x : Fin n → F2 => Algebra.trace F2 K (α * (e.symm x) ^ (2 ^ (2 ^ D) - 1))) =
          C_v.eval := funext fun x => (hC_v_eval x).symm
      rw [hfn]
      exact topForm_eq_zero_of_degLe_lt hdeg_Cv hpow_lt
    -- Contradicts Theorem 1 (`divPowMod2 ≠ 0` at `k = n / 2^D ≥ 1`)!
    have hdp := (frobenius_basis_divided_power_trace_monomial (n := n) (d := 2 ^ D)
      (by omega) h2D_even (by omega) h2D_le_n hα_ne e).1 hnot_dvd
    rw [htop0] at hdp
    have hk_pos : 1 ≤ n / 2 ^ D := (Nat.le_div_iff_mul_le (by omega : 0 < 2 ^ D)).mpr (by omega)
    have hdp0 : SqFreePoly.divPowMod2 (0 : SqFreePoly n F2) (n / 2 ^ D) = 0 := by
      ext U; rw [SqFreePoly.divPowMod2_coeff, SqFreePoly.zero_coeff]
      refine Finset.sum_eq_zero fun P hP => ?_
      have hPne : P.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hP).2.1]; omega)
      rcases hPne with ⟨B, hBP⟩
      exact Finset.prod_eq_zero hBP rfl
    exact hdp hdp0
  have hLD_ge : n ≤ LD.card := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φD
    rw [LinearMap.ker_eq_bot.mpr hφD_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrk
    have hle := Submodule.finrank_le (LinearMap.range φD)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    omega
  -- Step 2: Single-output bounds on `v₁` representing `Tr(1 * x^{2^{2^D} - 1})`!
  let v₁ : Fin n → F2 := fun j => Algebra.trace F2 K (e.symm (Pi.single j 1))
  have hv₁_eval : ∀ x : K, (C.toSingleOutput v₁).eval x =
      Algebra.trace F2 K (x ^ (2 ^ (2 ^ D) - 1)) := fun x => by
    rw [C.toSingleOutput_eval]
    have hvec := hcomp x
    have h1 : (∑ j : Fin n, v₁ j * C.evalOut x j) =
        ∑ j : Fin n, e (x ^ (2 ^ (2 ^ D) - 1)) j * Algebra.trace F2 K (e.symm (Pi.single j 1)) :=
      Finset.sum_congr rfl fun j _ => by
        have := congrFun hvec j; dsimp only [MultiOutputAndXorCircuit.evalVec] at this
        rw [this]; dsimp only [v₁]; ring
    rw [h1]
    have hlin : ∀ y : K, (∑ j : Fin n, e y j * Algebra.trace F2 K (e.symm (Pi.single j 1))) =
        Algebra.trace F2 K y := fun y => by
      have hy : y = ∑ j : Fin n, (e y j) • e.symm (Pi.single j 1) := by
        have hve : e y = ∑ j : Fin n, (e y j) • (Pi.single j (1 : F2) : Fin n → F2) := by
          funext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single k]; · simp
          · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
          · intro h; exact absurd (Finset.mem_univ k) h
        calc y = e.symm (e y) := (e.symm_apply_apply y).symm
          _ = e.symm (∑ j : Fin n, (e y j) • Pi.single j 1) := congrArg e.symm hve
          _ = ∑ j : Fin n, (e y j) • e.symm (Pi.single j 1) := by simp
      conv_rhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    exact hlin _
  let C₁ : AndXorCircuit K s := C.toSingleOutput v₁
  have hdepth₁ : HasDepthAtMost C₁ D := C.toSingleOutput_hasDepthAtMost v₁ hdepth
  have hL1 := quaternary_krawtchouk_layer1_mrrw1_bound_sharp C₁ (by omega)
    (by rw [hfin]; exact hkn_le_n) hres hdepth₁ hv₁_eval
  have hL2 := depth_D_layer2_alternating_polar_bound C₁ (by omega) (by rw [hfin]; omega)
    hres hdepth₁ hv₁_eval
  rw [hfin, C.toSingleOutput_depthOneGates] at hL1
  rw [hfin, C.toSingleOutput_depthTwoGates] at hL2
  change 190 * n ≤ 93 * C.baseCircuit.depthOneGates.card + 190 * k_n + 1425 * Nat.sqrt n + 58000 at hL1
  change n + 1 ≤ 2 * C.baseCircuit.depthTwoGates.card + k_n at hL2
  -- Layers `3 .. D - 1` (disjoint from Layer `D`!): `∑_{l ∈ Icc 3 (D-1)} q_l ≥ (2^(D-2) - 2) * (n / 2^D)`!
  let C₁_fin : AndXorCircuit (Fin n → F2) s := comapCircuit C₁ e.symm.toLinearMap
  have hdepth₁_fin : HasDepthAtMost C₁_fin D := comapCircuit_hasDepthAtMost C₁ e.symm.toLinearMap hdepth₁
  have hcomp₁_fin : ∀ x : Fin n → F2,
      C₁_fin.eval x = Algebra.trace F2 K ((e.symm x) ^ (2 ^ (2 ^ D) - 1)) := fun x => by
    rw [comapCircuit_eval, hv₁_eval]; rfl
  have hdp₁ : SqFreePoly.divPowMod2 (topForm (2 ^ D) (fun x : Fin n → F2 =>
      Algebra.trace F2 K ((e.symm x) ^ (2 ^ (2 ^ D) - 1)))) (n / 2 ^ D) ≠ 0 := by
    simpa using (frobenius_basis_divided_power_trace_monomial (n := n) (d := 2 ^ D)
      (by omega) h2D_even (by omega) h2D_le_n (α := (1 : K)) one_ne_zero e).1 hnot_dvd
  have hmid : (2 ^ (D - 2) - 2) * (n / 2 ^ D) ≤
      ∑ l ∈ Finset.Icc 3 (D - 1), (C.baseCircuit.gatesOfDepth l).card := by
    have hpow_sum : ∑ l ∈ Finset.Icc 3 (D - 1), 2 ^ (D - l) = 2 ^ (D - 2) - 2 := by
      have hfull := sum_two_pow_upper_layers (D := D) (by omega)
      have hsplit : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : D ∉ Finset.Icc 3 (D - 1) := by simp; omega
      rw [hsplit, Finset.sum_insert hnot, Nat.sub_self, pow_zero] at hfull
      omega
    rw [← hpow_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl => ?_
    have hl1 : 1 ≤ l := by have := (Finset.mem_Icc.mp hl).1; omega
    have hlD : l ≤ D := by have := (Finset.mem_Icc.mp hl).2; omega
    have hlb := char2_divided_power_multilayer_bound C₁_fin (by omega) hl1 hlD hdepth₁_fin hcomp₁_fin hdp₁
    have hge_eq : C₁_fin.gatesOfDepth l = C.baseCircuit.gatesOfDepth l := by
      ext g
      simp only [AndXorCircuit.gatesOfDepth, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [C₁_fin, C₁]
      rw [comapCircuit_gateDepth, C.toSingleOutput_gateDepth]
    rwa [hge_eq] at hlb
  -- Disjointness of `{1}, {2}, Icc 3 (D - 1), {D}` inside `Finset.Icc 1 D`:
  have hsum_all :
      C.baseCircuit.depthOneGates.card + C.baseCircuit.depthTwoGates.card +
        (∑ l ∈ Finset.Icc 3 (D - 1), (C.baseCircuit.gatesOfDepth l).card) + LD.card ≤ s := by
    have hsum_le := C.baseCircuit.card_depthOne_add_depthTwo_add_upper_le (D := D)
    have hsplit : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : D ∉ Finset.Icc 3 (D - 1) := by simp; omega
    rw [hsplit, Finset.sum_insert hnot] at hsum_le
    dsimp only [LD]; omega
  -- Combine all four disjoint layer bounds!
  have hpow4 : 4 * (2 ^ (D - 2) - 2) + 8 = 2 ^ D := by
    have h2 : 2 ≤ 2 ^ (D - 2) := le_trans (by norm_num : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : 4 * 2 ^ (D - 2) = 2 ^ D := by
      conv_rhs => rw [show D = (D - 2) + 2 by omega, pow_add]
      norm_num; ring
    omega
  have hdiv_le : n / 2 ^ D ≤ 2 * Nat.sqrt n + 2 := by
    have h2D1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ, mul_comm]
    have hsq_lt : Nat.sqrt n < 2 * 2 ^ D := h2D1 ▸ Nat.lt_pow_succ_log_self (by norm_num) (Nat.sqrt n)
    have hn_lt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hmul : (n / 2 ^ D) * 2 ^ D ≤ n := Nat.div_mul_le_self n (2 ^ D)
    by_contra hgt
    have hge : 2 * Nat.sqrt n + 3 ≤ n / 2 ^ D := by omega
    have hlb : (2 * Nat.sqrt n + 3) * (2 * 2 ^ D) ≤ 2 * n := by
      have := Nat.mul_le_mul_right (2 ^ D) hge; linarith
    nlinarith
  have hn_pack : n ≤ (n / 2 ^ D) * 2 ^ D + 2 ^ D := by
    have hdiv := Nat.div_add_mod n (2 ^ D)
    have hmod := Nat.mod_lt n (by omega : 0 < 2 ^ D)
    linarith
  have hmid_scaled : 93 * ((n / 2 ^ D) * 2 ^ D) ≤
      372 * (∑ l ∈ Finset.Icc 3 (D - 1), (C.baseCircuit.gatesOfDepth l).card) + 744 * (n / 2 ^ D) := by
    have h1 : 93 * ((n / 2 ^ D) * 2 ^ D) =
        372 * ((2 ^ (D - 2) - 2) * (n / 2 ^ D)) + 744 * (n / 2 ^ D) := by
      calc 93 * ((n / 2 ^ D) * 2 ^ D)
          = 93 * ((n / 2 ^ D) * (4 * (2 ^ (D - 2) - 2) + 8)) := by rw [hpow4]
        _ = 372 * ((2 ^ (D - 2) - 2) * (n / 2 ^ D)) + 744 * (n / 2 ^ D) := by ring
    have h2 : 372 * ((2 ^ (D - 2) - 2) * (n / 2 ^ D)) ≤
        372 * (∑ l ∈ Finset.Icc 3 (D - 1), (C.baseCircuit.gatesOfDepth l).card) :=
      Nat.mul_le_mul_left 372 hmid
    omega
  have h93n : 93 * n ≤ 93 * ((n / 2 ^ D) * 2 ^ D) + 93 * 2 ^ D := by
    calc 93 * n ≤ 93 * ((n / 2 ^ D) * 2 ^ D + 2 ^ D) := Nat.mul_le_mul_left 93 hn_pack
      _ = 93 * ((n / 2 ^ D) * 2 ^ D) + 93 * 2 ^ D := by ring
  refine ⟨hLD_ge, ?_⟩
  omega

end TagFreeAndMultiOutput3793

end Part1_FrobeniusDividedPower

/-! ============================================================================
    PART 2: ARBITRARY-DEPTH MULTI-LAYER CORRELATION BOUND, OVER-EVERY-FIELD
            `q_ℓ = Θ(n^{(2^D - 2^{ℓ-1})/(2^D - 1)})`, & BINARY CHRISTOFFEL–DARBOUX
            `2.3163 n` (GOLD APN) / `3.249 n` (DEPTH-2 `x ↦ x^{15}`)
    ============================================================================ -/

section Part2_CorrelationChainRuleAndBinaryCD

/-! ### 2.1: Arbitrary-Depth Multi-Layer Correlation Bound (`s_{>L} ≥ -log₂ corr_{2^L}(C)`) -/

section ArbitraryDepthCorrelation

private lemma evalGate_isSumOfAffineProducts_two_pow {K : Type*} [AddCommGroup K] [Module F2 K]
    {s : ℕ} (C : AndXorCircuit K s) :
    ∀ (L : ℕ) (g : Fin s), C.gateDepth g ≤ L →
      IsSumOfAffineProducts (2 ^ L) (fun x => C.evalGate x g) := by
  intro L
  induction L with
  | zero =>
    intro g hg
    have hpos := C.gateDepth_pos g
    omega
  | succ L ih =>
    intro g hg
    by_cases hL0 : L = 0
    · subst hL0
      have h1 : C.IsDepthOne g := (C.gateDepth_eq_one_iff g).mp (le_antisymm hg (C.gateDepth_pos g))
      have hfn : (fun x : K => C.evalGate x g) = fun x => (C.Lx g x + C.Lc g) * (C.Rx g x + C.Rc g) :=
        funext fun x => C.evalGate_of_isDepthOne h1 x
      rw [hfn]
      exact ((IsSumOfAffineProducts.of_affine (d := 1) le_rfl (C.Lx g) (C.Lc g)).mul
        (IsSumOfAffineProducts.of_affine (d := 1) le_rfl (C.Rx g) (C.Rc g))).mono (by norm_num)
    · have hL_pow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
      have hL_eval : IsSumOfAffineProducts (2 ^ L) (fun x => C.evalL x g) := by
        have hfn : (fun x : K => C.evalL x g) =
            fun x => (C.Lx g x + C.Lc g) + ∑ j : Fin s, C.Lp g j * C.evalGate x j := by
          funext x; unfold AndXorCircuit.evalL; ring
        rw [hfn]
        refine (IsSumOfAffineProducts.of_affine hL_pow (C.Lx g) (C.Lc g)).add
          (IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_)
        by_cases hlp : C.Lp g j = 0
        · simpa [hlp] using IsSumOfAffineProducts.of_const (W := K) (2 ^ L) 0
        · have hj_lt : C.gateDepth j < C.gateDepth g := C.gateDepth_lt_of_dep (Or.inl hlp)
          exact (ih j (by omega)).smul_const (C.Lp g j)
      have hR_eval : IsSumOfAffineProducts (2 ^ L) (fun x => C.evalR x g) := by
        have hfn : (fun x : K => C.evalR x g) =
            fun x => (C.Rx g x + C.Rc g) + ∑ j : Fin s, C.Rp g j * C.evalGate x j := by
          funext x; unfold AndXorCircuit.evalR; ring
        rw [hfn]
        refine (IsSumOfAffineProducts.of_affine hL_pow (C.Rx g) (C.Rc g)).add
          (IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_)
        by_cases hrp : C.Rp g j = 0
        · simpa [hrp] using IsSumOfAffineProducts.of_const (W := K) (2 ^ L) 0
        · have hj_lt : C.gateDepth j < C.gateDepth g := C.gateDepth_lt_of_dep (Or.inr hrp)
          exact (ih j (by omega)).smul_const (C.Rp g j)
      have hfn : (fun x : K => C.evalGate x g) = fun x => C.evalL x g * C.evalR x g :=
        funext fun x => C.evalGate_eq x g
      rw [hfn]
      exact (hL_eval.mul hR_eval).mono (by rw [pow_succ]; omega)

/-- Recursive fiber-evaluated right-input wire `B_c(x, r)` for upper gates `t + r` (`r < m`),
replacing every prior upper gate `t + k` (`k < r`) by `c k * B_c(x, k)`! -/
private def fiberEvalB {K : Type*} [AddCommGroup K] [Module F2 K] {s t m : ℕ}
    (htm : t + m = s) (C' : AndXorCircuit K s) (c : Fin m → F2) (x : K) : ℕ → F2
  | r =>
    if hr : r < m then
      let g : Fin s := ⟨t + r, by omega⟩
      C'.Rx g x +
        (∑ j : Fin s, if j.val < t then C'.Rp g j * C'.evalGate x j else 0) +
        (∑ k : Fin m, if hk : k.val < r then C'.Rp g ⟨t + k.val, by omega⟩ * (c k * fiberEvalB htm C' c x k.val) else 0) +
        C'.Rc g
    else 0
termination_by r => r

private def fiberEvalP {K : Type*} [AddCommGroup K] [Module F2 K] {s t m : ℕ}
    (htm : t + m = s) (C' : AndXorCircuit K s) (c : Fin m → F2) (x : K) (r : Fin m) : F2 :=
  let g : Fin s := ⟨t + r.val, by omega⟩
  C'.Lx g x +
    (∑ j : Fin s, if j.val < t then C'.Lp g j * C'.evalGate x j else 0) +
    (∑ k : Fin m, if k.val < r.val then C'.Lp g ⟨t + k.val, by omega⟩ * (c k * fiberEvalB htm C' c x k.val) else 0) +
    C'.Lc g

private def fiberEvalQ {K : Type*} [AddCommGroup K] [Module F2 K] {s t m : ℕ}
    (htm : t + m = s) (C' : AndXorCircuit K s) (c : Fin m → F2) (x : K) : F2 :=
  C'.Ox x +
    (∑ j : Fin s, if j.val < t then C'.Op j * C'.evalGate x j else 0) +
    (∑ k : Fin m, C'.Op ⟨t + k.val, by omega⟩ * (c k * fiberEvalB htm C' c x k.val)) +
    C'.Oc

private lemma fiberEvalB_isSumOfAffineProducts {K : Type*} [AddCommGroup K] [Module F2 K]
    {s t m L : ℕ} (htm : t + m = s) (C' : AndXorCircuit K s)
    (hlow : ∀ j : Fin s, j.val < t → C'.gateDepth j ≤ L) (c : Fin m → F2) :
    ∀ r : ℕ, IsSumOfAffineProducts (2 ^ L) (fun x => fiberEvalB htm C' c x r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r < m
    · have h1le : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
      let g : Fin s := ⟨t + r, by omega⟩
      have hfn : (fun x : K => fiberEvalB htm C' c x r) = fun x =>
          (C'.Rx g x + C'.Rc g) +
            ((∑ j : Fin s, if j.val < t then C'.Rp g j * C'.evalGate x j else 0) +
             (∑ k : Fin m, if k.val < r then C'.Rp g ⟨t + k.val, by omega⟩ * (c k * fiberEvalB htm C' c x k.val) else 0)) := by
        funext x; rw [fiberEvalB, dif_pos hr]; simp only [dite_eq_ite]; dsimp only [g]; ring
      rw [hfn]
      refine (IsSumOfAffineProducts.of_affine h1le (C'.Rx g) (C'.Rc g)).add
        ((IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_).add
          (IsSumOfAffineProducts.finset_sum Finset.univ _ fun k _ => ?_))
      · by_cases hjt : j.val < t
        · simp only [hjt, ↓reduceIte]
          exact (evalGate_isSumOfAffineProducts_two_pow C' L j (hlow j hjt)).smul_const (C'.Rp g j)
        · simp only [hjt, ↓reduceIte]
          exact IsSumOfAffineProducts.of_const (2 ^ L) 0
      · by_cases hkr : k.val < r
        · simp only [hkr, ↓reduceIte]
          exact ((ih k.val hkr).smul_const (c k)).smul_const (C'.Rp g ⟨t + k.val, by omega⟩)
        · simp only [hkr, ↓reduceIte]
          exact IsSumOfAffineProducts.of_const (2 ^ L) 0
    · have hfn : (fun x : K => fiberEvalB htm C' c x r) = fun _ => 0 := by
        funext x; rw [fiberEvalB, dif_neg hr]
      rw [hfn]; exact IsSumOfAffineProducts.of_const (2 ^ L) 0

private lemma fiberEvalP_isSumOfAffineProducts {K : Type*} [AddCommGroup K] [Module F2 K]
    {s t m L : ℕ} (htm : t + m = s) (C' : AndXorCircuit K s)
    (hlow : ∀ j : Fin s, j.val < t → C'.gateDepth j ≤ L) (c : Fin m → F2) (r : Fin m) :
    IsSumOfAffineProducts (2 ^ L) (fun x => fiberEvalP htm C' c x r) := by
  have h1le : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  let g : Fin s := ⟨t + r.val, by omega⟩
  have hfn : (fun x : K => fiberEvalP htm C' c x r) = fun x =>
      (C'.Lx g x + C'.Lc g) +
        ((∑ j : Fin s, if j.val < t then C'.Lp g j * C'.evalGate x j else 0) +
         (∑ k : Fin m, if k.val < r.val then C'.Lp g ⟨t + k.val, by omega⟩ * (c k * fiberEvalB htm C' c x k.val) else 0)) := by
    funext x; unfold fiberEvalP; ring
  rw [hfn]
  refine (IsSumOfAffineProducts.of_affine h1le (C'.Lx g) (C'.Lc g)).add
    ((IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_).add
      (IsSumOfAffineProducts.finset_sum Finset.univ _ fun k _ => ?_))
  · by_cases hjt : j.val < t
    · simp only [hjt, ↓reduceIte]
      exact (evalGate_isSumOfAffineProducts_two_pow C' L j (hlow j hjt)).smul_const (C'.Lp g j)
    · simp only [hjt, ↓reduceIte]
      exact IsSumOfAffineProducts.of_const (2 ^ L) 0
  · by_cases hkr : k.val < r.val
    · simp only [hkr, ↓reduceIte]
      exact ((fiberEvalB_isSumOfAffineProducts htm C' hlow c k.val).smul_const (c k)).smul_const
        (C'.Lp g ⟨t + k.val, by omega⟩)
    · simp only [hkr, ↓reduceIte]
      exact IsSumOfAffineProducts.of_const (2 ^ L) 0

private lemma fiberEvalQ_isSumOfAffineProducts {K : Type*} [AddCommGroup K] [Module F2 K]
    {s t m L : ℕ} (htm : t + m = s) (C' : AndXorCircuit K s)
    (hlow : ∀ j : Fin s, j.val < t → C'.gateDepth j ≤ L) (c : Fin m → F2) :
    IsSumOfAffineProducts (2 ^ L) (fun x => fiberEvalQ htm C' c x) := by
  have h1le : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  have hfn : (fun x : K => fiberEvalQ htm C' c x) = fun x =>
      (C'.Ox x + C'.Oc) +
        ((∑ j : Fin s, if j.val < t then C'.Op j * C'.evalGate x j else 0) +
         (∑ k : Fin m, C'.Op ⟨t + k.val, by omega⟩ * (c k * fiberEvalB htm C' c x k.val))) := by
    funext x; unfold fiberEvalQ; ring
  rw [hfn]
  refine (IsSumOfAffineProducts.of_affine h1le C'.Ox C'.Oc).add
    ((IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_).add
      (IsSumOfAffineProducts.finset_sum Finset.univ _ fun k _ => ?_))
  · by_cases hjt : j.val < t
    · simp only [hjt, ↓reduceIte]
      exact (evalGate_isSumOfAffineProducts_two_pow C' L j (hlow j hjt)).smul_const (C'.Op j)
    · simp only [hjt, ↓reduceIte]
      exact IsSumOfAffineProducts.of_const (2 ^ L) 0
  · exact ((fiberEvalB_isSumOfAffineProducts htm C' hlow c k.val).smul_const (c k)).smul_const
      (C'.Op ⟨t + k.val, by omega⟩)

/-- **HEADLINE THEOREM 4 (PART 2 — Arbitrary-Unbounded-Depth Multi-Layer Correlation Bound!):**
For **ANY** `AndXorCircuit K s` of **ARBITRARY UNBOUNDED DEPTH** (arbitrary fan-out, arbitrary
skip edges, unlimited free XOR/NOT) and **ANY** layer threshold `L : ℕ`, letting
`m := (C.depthGtGates L).card` be the number of AND gates of depth `> L`, there exists a
degree-`≤ 2 ^ L` polynomial `Q : K → F2` (`IsSumOfAffineProducts (2 ^ L) Q`) such that:

  `2 ^ Module.finrank F2 K ≤ 2 ^ m * Int.natAbs (∑ x : K, if C.eval x = Q x then (1 : ℤ) else -1)`

(i.e. `s_{>L} ≥ -log₂ corr_{2^L}(C)` unconditionally at ALL depths!). -/
theorem arbitrary_depth_multilayer_correlation_bound
    {K : Type*} [AddCommGroup K] [Module F2 K] [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) (L : ℕ) :
    ∃ Q : K → F2,
      IsSumOfAffineProducts (2 ^ L) Q ∧
      2 ^ Module.finrank F2 K ≤
        2 ^ (C.depthGtGates L).card *
          Int.natAbs (∑ x : K, if C.eval x = Q x then (1 : ℤ) else -1) := by
  classical
  let A : Finset (Fin s) := C.depthLeGates L
  have hA_dc : C.IsDownwardClosed A := by
    intro i hi j hdep
    have hiL : C.gateDepth i ≤ L := (Finset.mem_filter.mp hi).2
    have hj_lt : C.gateDepth j < C.gateDepth i := C.gateDepth_lt_of_dep hdep
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  obtain ⟨e, he_topo, he_mem⟩ := C.exists_reindex_downwardClosed A hA_dc
  let C' : AndXorCircuit K s := C.reindex e he_topo
  set t : ℕ := A.card
  set m : ℕ := (C.depthGtGates L).card
  have htm : t + m = s := by
    have hdisj : Disjoint A (C.depthGtGates L) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hun : A ∪ C.depthGtGates L = Finset.univ := by
      ext g; simp only [A, AndXorCircuit.depthLeGates, AndXorCircuit.depthGtGates,
        Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hlow : ∀ j : Fin s, j.val < t → C'.gateDepth j ≤ L := by
    intro j hj
    have hpre : e.symm j ∈ A := (he_mem (e.symm j)).mp (by simpa using hj)
    have hle : C.gateDepth (e.symm j) ≤ L := (Finset.mem_filter.mp hpre).2
    have hgd := C.reindex_gateDepth e he_topo j
    exact le_of_eq_of_le hgd hle
  -- Helper: split any sum over `Fin s` into `{j | j.val < t}` and `{t + k | k : Fin m}`!
  have hsplit_sum : ∀ f : Fin s → F2,
      (∑ j : Fin s, f j) =
        (∑ j : Fin s, if j.val < t then f j else 0) +
        (∑ k : Fin m, f ⟨t + k.val, by omega⟩) := by
    intro f
    have h1 : (∑ j : Fin s, f j) =
        (∑ j : Fin s, if j.val < t then f j else 0) +
        (∑ j : Fin s, if ¬ (j.val < t) then f j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [h1]; congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (k : Fin m) _ => (⟨t + k.val, by omega⟩ : Fin s)) ?_ ?_ ?_ (fun _ _ => rfl) |>.symm
    · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show ¬ (t + k.val < t); omega⟩
    · intro k₁ _ k₂ _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)
    · intro j hj
      have hj_ge : t ≤ j.val := by have := (Finset.mem_filter.mp hj).2; omega
      exact ⟨⟨j.val - t, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  -- For any `x : K`, let `cx : Fin m → F2 := fun k => C'.evalL x ⟨t + k.val, _⟩`.
  let cx : K → (Fin m → F2) := fun x k => C'.evalL x ⟨t + k.val, by omega⟩
  -- Agreement lemma: if `∀ k < r, c k = cx x k`, then `fiberEvalB c x k = C'.evalR x (t + k)` for `k ≤ r`!
  have hagree : ∀ (x : K) (c : Fin m → F2) (r : ℕ) (hr : r < m),
      (∀ k : Fin m, k.val < r → c k = cx x k) →
      fiberEvalB htm C' c x r = C'.evalR x ⟨t + r, by omega⟩ ∧
      fiberEvalP htm C' c x ⟨r, hr⟩ = cx x ⟨r, hr⟩ := by
    intro x c r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr hprev
      have hB_prev : ∀ k : Fin m, k.val < r →
          c k * fiberEvalB htm C' c x k.val = C'.evalGate x ⟨t + k.val, by omega⟩ := fun k hkr => by
        have hrec := (ih k.val hkr k.isLt (fun j hj => hprev j (lt_trans hj hkr))).1
        rw [hrec, hprev k hkr, C'.evalGate_eq]
      have hR_eq : fiberEvalB htm C' c x r = C'.evalR x ⟨t + r, by omega⟩ := by
        rw [fiberEvalB, dif_pos hr]
        simp only [dite_eq_ite]
        unfold AndXorCircuit.evalR
        rw [hsplit_sum (fun j => C'.Rp ⟨t + r, by omega⟩ j * C'.evalGate x j)]
        have htail : (∑ k : Fin m, if k.val < r then
            C'.Rp ⟨t + r, by omega⟩ ⟨t + k.val, by omega⟩ * (c k * fiberEvalB htm C' c x k.val) else 0) =
            ∑ k : Fin m, C'.Rp ⟨t + r, by omega⟩ ⟨t + k.val, by omega⟩ * C'.evalGate x ⟨t + k.val, by omega⟩ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkr : k.val < r
          · rw [if_pos hkr, hB_prev k hkr]
          · rw [if_neg hkr, C'.hRp ⟨t + r, by omega⟩ ⟨t + k.val, by omega⟩ (by show t + r ≤ t + k.val; omega), zero_mul]
        rw [htail]; ring
      have hP_eq : fiberEvalP htm C' c x ⟨r, hr⟩ = cx x ⟨r, hr⟩ := by
        unfold fiberEvalP cx AndXorCircuit.evalL
        dsimp only
        rw [hsplit_sum (fun j => C'.Lp ⟨t + r, by omega⟩ j * C'.evalGate x j)]
        have htail : (∑ k : Fin m, if k.val < r then
            C'.Lp ⟨t + r, by omega⟩ ⟨t + k.val, by omega⟩ * (c k * fiberEvalB htm C' c x k.val) else 0) =
            ∑ k : Fin m, C'.Lp ⟨t + r, by omega⟩ ⟨t + k.val, by omega⟩ * C'.evalGate x ⟨t + k.val, by omega⟩ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkr : k.val < r
          · rw [if_pos hkr, hB_prev k hkr]
          · rw [if_neg hkr, C'.hLp ⟨t + r, by omega⟩ ⟨t + k.val, by omega⟩ (by show t + r ≤ t + k.val; omega), zero_mul]
        rw [htail]; ring
      exact ⟨hR_eq, hP_eq⟩
  -- Exact partition equivalence: `(∀ r, P_c(x, r) = c r) ↔ c = cx x`, and `Q_{cx x}(x) = C.eval x`!
  have hpart : ∀ (x : K) (c : Fin m → F2), (∀ r : Fin m, fiberEvalP htm C' c x r = c r) ↔ c = cx x := by
    intro x c
    constructor
    · intro hall
      have hstep : ∀ (r : ℕ) (hr : r < m), c ⟨r, hr⟩ = cx x ⟨r, hr⟩ := by
        intro r
        induction r using Nat.strong_induction_on with
        | h r ih =>
          intro hr
          have hP := (hagree x c r hr (fun k hkr => ih k.val hkr k.isLt)).2
          rw [← hall ⟨r, hr⟩, hP]
      exact funext fun r => hstep r.val r.isLt
    · rintro rfl r
      exact (hagree x (cx x) r.val r.isLt (fun _ _ => rfl)).2
  have hQ_agree : ∀ x : K, fiberEvalQ htm C' (cx x) x = C.eval x := by
    intro x
    rw [← C.reindex_eval e he_topo x]
    change fiberEvalQ htm C' (cx x) x = C'.eval x
    unfold fiberEvalQ AndXorCircuit.eval
    rw [hsplit_sum (fun j => C'.Op j * C'.evalGate x j)]
    have htail : (∑ k : Fin m, C'.Op ⟨t + k.val, by omega⟩ * (cx x k * fiberEvalB htm C' (cx x) x k.val)) =
        ∑ k : Fin m, C'.Op ⟨t + k.val, by omega⟩ * C'.evalGate x ⟨t + k.val, by omega⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hagree x (cx x) k.val k.isLt (fun _ _ => rfl)).1, C'.evalGate_eq]
    rw [htail]; ring
  -- Define the `4^m` degree-`≤ 2^L` polynomials `R (c, α) x = Q_c(x) + ∑ r, α r * (P_c(x, r) + c r)`.
  let R : (Fin m → F2) × (Fin m → F2) → K → F2 := fun p x =>
    fiberEvalQ htm C' p.1 x + ∑ r : Fin m, p.2 r * (fiberEvalP htm C' p.1 x r + p.1 r)
  have hR_deg : ∀ p : (Fin m → F2) × (Fin m → F2), IsSumOfAffineProducts (2 ^ L) (R p) := fun p => by
    refine (fiberEvalQ_isSumOfAffineProducts htm C' hlow p.1).add
      (IsSumOfAffineProducts.finset_sum Finset.univ _ fun r _ => ?_)
    exact ((fiberEvalP_isSumOfAffineProducts htm C' hlow p.1 r).add
      (IsSumOfAffineProducts.of_const (2 ^ L) (p.1 r))).smul_const (p.2 r)
  -- Pointwise exact Fourier identity: `∑ p, (-1)^{C(x) = R p x} = 2 ^ m` for EVERY `x : K`!
  have hpt : ∀ x : K,
      (∑ p : (Fin m → F2) × (Fin m → F2), if C.eval x = R p x then (1 : ℤ) else -1) = (2 : ℤ) ^ m := by
    intro x
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (cx x)]
    · have hall1 : ∀ α : Fin m → F2, (if C.eval x = R (cx x, α) x then (1 : ℤ) else -1) = 1 := fun α => by
        have hzero : (∑ r : Fin m, α r * (fiberEvalP htm C' (cx x) x r + cx x r)) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [(hpart x (cx x)).mpr rfl r, f2_add_self, mul_zero]
        have hReq : R (cx x, α) x = C.eval x := by dsimp only [R]; rw [hQ_agree x, hzero, add_zero]
        rw [if_pos hReq.symm]
      simp_rw [hall1]
      simp [Finset.sum_const, ZMod.card]
    · intro c _ hc_ne
      have hnot_all : ¬ (∀ r : Fin m, fiberEvalP htm C' c x r = c r) := fun h => hc_ne ((hpart x c).mp h)
      push Not at hnot_all
      rcases hnot_all with ⟨r₀, hr₀⟩
      have hbit1 : fiberEvalP htm C' c x r₀ + c r₀ = 1 := by
        rcases f2_eq_zero_or_one (fiberEvalP htm C' c x r₀) with h1 | h1 <;>
          rcases f2_eq_zero_or_one (c r₀) with h2 | h2
        · exact absurd (h1.trans h2.symm) hr₀
        · rw [h1, h2]; decide
        · rw [h1, h2]; decide
        · exact absurd (h1.trans h2.symm) hr₀
      -- Pair each `α` with `flip α = α + Pi.single r₀ 1` to cancel `+1` with `-1`!
      let flip : (Fin m → F2) → (Fin m → F2) := fun α r => if r = r₀ then α r + 1 else α r
      have hflip_inv : ∀ α, flip (flip α) = α := fun α => by
        funext r; dsimp only [flip]; split_ifs
        · rw [add_assoc, f2_add_self, add_zero]
        · rfl
      have hflip_R : ∀ α, R (c, flip α) x = R (c, α) x + 1 := fun α => by
        dsimp only [R]
        have hsum_flip : (∑ r : Fin m, flip α r * (fiberEvalP htm C' c x r + c r)) =
            (∑ r : Fin m, α r * (fiberEvalP htm C' c x r + c r)) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
          have hrest : (∑ r ∈ Finset.univ.erase r₀, flip α r * (fiberEvalP htm C' c x r + c r)) =
              ∑ r ∈ Finset.univ.erase r₀, α r * (fiberEvalP htm C' c x r + c r) :=
            Finset.sum_congr rfl fun r hr => by
              dsimp only [flip]; rw [if_neg (Finset.ne_of_mem_erase hr)]
          rw [hrest]; dsimp only [flip]; rw [if_pos rfl, hbit1]; ring
        rw [hsum_flip]; ring
      have hflip_val : ∀ α,
          (if C.eval x = R (c, flip α) x then (1 : ℤ) else -1) =
          -(if C.eval x = R (c, α) x then (1 : ℤ) else -1) := fun α => by
        rw [hflip_R α]
        rcases f2_eq_zero_or_one (C.eval x) with h1 | h1 <;>
          rcases f2_eq_zero_or_one (R (c, α) x) with h2 | h2 <;>
          (rw [h1, h2]; decide)
      have hneg : (∑ α : Fin m → F2, if C.eval x = R (c, α) x then (1 : ℤ) else -1) =
          -(∑ α : Fin m → F2, if C.eval x = R (c, α) x then (1 : ℤ) else -1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun α _ => flip α) (fun _ _ => Finset.mem_univ _)
          (fun α₁ _ α₂ _ h => by have := congrArg flip h; rwa [hflip_inv, hflip_inv] at this)
          (fun β _ => ⟨flip β, Finset.mem_univ _, hflip_inv β⟩)
          (fun α _ => (hflip_val α).symm) |>.symm
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Sum over all `x : K` and average over all `4 ^ m` pairs `p`!
  have htot :
      (∑ p : (Fin m → F2) × (Fin m → F2), ∑ x : K, if C.eval x = R p x then (1 : ℤ) else -1) =
      (2 : ℤ) ^ (Module.finrank F2 K + m) := by
    rw [Finset.sum_comm]
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, Module.card_eq_pow_finrank (K := F2), ZMod.card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hsum_abs :
      2 ^ (Module.finrank F2 K + m) ≤
      ∑ p : (Fin m → F2) × (Fin m → F2),
        Int.natAbs (∑ x : K, if C.eval x = R p x then (1 : ℤ) else -1) := by
    have habs_eq : Int.natAbs (∑ p : (Fin m → F2) × (Fin m → F2),
        ∑ x : K, if C.eval x = R p x then (1 : ℤ) else -1) = 2 ^ (Module.finrank F2 K + m) := by
      rw [htot]
      have hcast : ((2 : ℤ) ^ (Module.finrank F2 K + m)) = ((2 ^ (Module.finrank F2 K + m) : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast, Int.natAbs_natCast]
    rw [← habs_eq]
    have hnatAbs_sum : ∀ (I : Finset ((Fin m → F2) × (Fin m → F2)))
        (g : (Fin m → F2) × (Fin m → F2) → ℤ),
        Int.natAbs (∑ p ∈ I, g p) ≤ ∑ p ∈ I, Int.natAbs (g p) := by
      intro I g; induction I using Finset.induction_on with
      | empty => simp
      | insert a I ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    exact hnatAbs_sum Finset.univ _
  have hcard_p : (Finset.univ : Finset ((Fin m → F2) × (Fin m → F2))).card = 2 ^ (2 * m) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_add, two_mul]
  have hne_p : (Finset.univ : Finset ((Fin m → F2) × (Fin m → F2))).Nonempty :=
    ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨p₀, _, hp₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun p : (Fin m → F2) × (Fin m → F2) =>
      Int.natAbs (∑ x : K, if C.eval x = R p x then (1 : ℤ) else -1)) hne_p
  have hbound_p₀ :
      2 ^ (Module.finrank F2 K + m) ≤
      2 ^ (2 * m) * Int.natAbs (∑ x : K, if C.eval x = R p₀ x then (1 : ℤ) else -1) := by
    calc 2 ^ (Module.finrank F2 K + m)
        ≤ ∑ p : (Fin m → F2) × (Fin m → F2),
            Int.natAbs (∑ x : K, if C.eval x = R p x then (1 : ℤ) else -1) := hsum_abs
      _ ≤ ∑ _p : (Fin m → F2) × (Fin m → F2),
            Int.natAbs (∑ x : K, if C.eval x = R p₀ x then (1 : ℤ) else -1) :=
          Finset.sum_le_sum fun p hp => hp₀_max p hp
      _ = 2 ^ (2 * m) * Int.natAbs (∑ x : K, if C.eval x = R p₀ x then (1 : ℤ) else -1) := by
          rw [Finset.sum_const, hcard_p, smul_eq_mul]
  have hcancel : 2 ^ Module.finrank F2 K ≤
      2 ^ m * Int.natAbs (∑ x : K, if C.eval x = R p₀ x then (1 : ℤ) else -1) := by
    have hmul : 2 ^ m * 2 ^ Module.finrank F2 K ≤
        2 ^ m * (2 ^ m * Int.natAbs (∑ x : K, if C.eval x = R p₀ x then (1 : ℤ) else -1)) := by
      have h1 : 2 ^ m * 2 ^ Module.finrank F2 K = 2 ^ (Module.finrank F2 K + m) := by
        rw [pow_add, mul_comm]
      have h2 : 2 ^ m * (2 ^ m * Int.natAbs (∑ x : K, if C.eval x = R p₀ x then (1 : ℤ) else -1)) =
          2 ^ (2 * m) * Int.natAbs (∑ x : K, if C.eval x = R p₀ x then (1 : ℤ) else -1) := by
        rw [← mul_assoc, ← pow_add, two_mul]
      rw [h1, h2]; exact hbound_p₀
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  exact ⟨R p₀, hR_deg p₀, hcancel⟩

/-- **Corollary (Conditional `> 3.043 n` at Depth `D ≥ 3` from `deg-4` Correlation Bounds):**
If `f : K → F2` is `(k, 2 ^ D - 2)`-DDR (`D ≥ 3`) AND has degree-`4` correlation `≤ 2^{-c_bits}`
(`2 ^ c_bits * |∑ (-1)^{f = Q}| ≤ 2 ^ n` for all `IsSumOfAffineProducts 4 Q`), then EVERY
depth-`≤ D` `AndXorCircuit K s` computing `f` satisfies:
- `c_bits ≤ (C.depthGtGates 2).card`,
- Combined exact rational `473 * n + 186 * c_bits ≤ 186 * s + 473 * k + 2850 * Nat.sqrt n + 116000`
  (giving `566 / 186 = 3.04301 n` when `c_bits = n / 2`, crossing `3 n` whenever `c_bits > 0.457 n`!). -/
theorem conditional_depth_3_super_three_n
    {K : Type*} [AddCommGroup K] [Module F2 K] [Fintype K] [FiniteDimensional F2 K]
    {s k D c_bits : ℕ} (C : AndXorCircuit K s) {f : K → F2}
    (hD : 3 ≤ D) (hk : k ≤ Module.finrank F2 K)
    (hf_ddr : IsDirectionalDegResistant f k (2 ^ D - 2))
    (hf_corr : ∀ Q : K → F2, IsSumOfAffineProducts 4 Q →
      2 ^ c_bits * Int.natAbs (∑ x : K, if f x = Q x then (1 : ℤ) else -1) ≤
        2 ^ Module.finrank F2 K)
    (hdepth : HasDepthAtMost C D) (hcomp : ∀ x : K, C.eval x = f x) :
    let n := Module.finrank F2 K
    c_bits ≤ (C.depthGtGates 2).card ∧
    473 * n + 186 * c_bits ≤ 186 * s + 473 * k + 2850 * Nat.sqrt n + 116000 := by
  set n := Module.finrank F2 K
  obtain ⟨Q, hQdeg, hQcorr⟩ := arbitrary_depth_multilayer_correlation_bound C 2
  have hQdeg4 : IsSumOfAffineProducts 4 Q := by simpa using hQdeg
  have hsum_eq : (∑ x : K, if C.eval x = Q x then (1 : ℤ) else -1) =
      ∑ x : K, if f x = Q x then (1 : ℤ) else -1 :=
    Finset.sum_congr rfl fun x _ => by rw [hcomp x]
  rw [hsum_eq] at hQcorr
  have hcorr_ub := hf_corr Q hQdeg4
  have hgt_ge : c_bits ≤ (C.depthGtGates 2).card := by
    by_contra hlt
    have hgt_lt : (C.depthGtGates 2).card < c_bits := by omega
    have hpow_lt : 2 ^ (C.depthGtGates 2).card < 2 ^ c_bits :=
      Nat.pow_lt_pow_right (by norm_num) hgt_lt
    have hSpos : 0 < Int.natAbs (∑ x : K, if f x = Q x then (1 : ℤ) else -1) := by
      by_contra h0
      have h0' : Int.natAbs (∑ x : K, if f x = Q x then (1 : ℤ) else -1) = 0 := by omega
      rw [h0', mul_zero] at hQcorr
      have : 0 < 2 ^ Module.finrank F2 K := by positivity
      omega
    have hstrict : 2 ^ (C.depthGtGates 2).card *
        Int.natAbs (∑ x : K, if f x = Q x then (1 : ℤ) else -1) <
        2 ^ c_bits * Int.natAbs (∑ x : K, if f x = Q x then (1 : ℤ) else -1) :=
      Nat.mul_lt_mul_of_pos_right hpow_lt hSpos
    exact absurd (lt_of_le_of_lt hQcorr hstrict) (not_lt_of_ge hcorr_ub)
  by_cases hn0 : n = 0
  · refine ⟨hgt_ge, ?_⟩
    have hcard_gt : (C.depthGtGates 2).card ≤ s := by
      calc (C.depthGtGates 2).card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_univ _
        _ = s := by simp
    omega
  have hL1 := quaternary_krawtchouk_layer1_mrrw1_bound_sharp C (by omega) hk hf_ddr hdepth hcomp
  have hL2 := depth_D_layer2_alternating_polar_bound C (by omega) (by omega) hf_ddr hdepth hcomp
  change 190 * n ≤ 93 * C.depthOneGates.card + 190 * k + 1425 * Nat.sqrt n + 58000 at hL1
  change n + 1 ≤ 2 * C.depthTwoGates.card + k at hL2
  have hdisj12 : Disjoint C.depthOneGates C.depthTwoGates := by
    rw [Finset.disjoint_left]; intro g h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2; omega
  have hdisj12_gt : Disjoint (C.depthOneGates ∪ C.depthTwoGates) (C.depthGtGates 2) := by
    rw [Finset.disjoint_left]; intro g h12 hgt
    have hg_gt : 2 < C.gateDepth g := (Finset.mem_filter.mp hgt).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  have hcard_le : C.depthOneGates.card + C.depthTwoGates.card + (C.depthGtGates 2).card ≤ s := by
    have h1 := Finset.card_union_of_disjoint hdisj12
    have h2 := Finset.card_union_of_disjoint hdisj12_gt
    have h3 : ((C.depthOneGates ∪ C.depthTwoGates) ∪ C.depthGtGates 2).card ≤ s := by
      simpa using Finset.card_le_univ ((C.depthOneGates ∪ C.depthTwoGates) ∪ C.depthGtGates 2)
    omega
  refine ⟨hgt_ge, ?_⟩
  omega

end ArbitraryDepthCorrelation

/-! ### 2.2: Over-Every-Field Multi-Layer Exterior Chain Rule (`q_ℓ = Θ(n^{(2^D - 2^{ℓ-1})/(2^D - 1)})`) -/

section OverEveryFieldChainRule

/-- Inductive subalgebra of `ExtForm n K` generated by a family `γ : Fin q → ExtForm n K` of
even-degree homogeneous forms (`Even p`). Every element is a sum of even-degree forms! -/
inductive IsEvenGenSubalg {K : Type*} [CommRing K] {n q : ℕ} (γ : Fin q → ExtForm n K) :
    ExtForm n K → Prop
  | of_const (c : K) : IsEvenGenSubalg γ (c • (1 : ExtForm n K))
  | of_gen (i : Fin q) : IsEvenGenSubalg γ (γ i)
  | add {α β : ExtForm n K} : IsEvenGenSubalg γ α → IsEvenGenSubalg γ β → IsEvenGenSubalg γ (α + β)
  | smul (c : K) {α : ExtForm n K} : IsEvenGenSubalg γ α → IsEvenGenSubalg γ (c • α)
  | mul {α β : ExtForm n K} : IsEvenGenSubalg γ α → IsEvenGenSubalg γ β → IsEvenGenSubalg γ (α * β)

/-- Predicate that `ω : ExtForm n K` is supported solely on even-cardinality subsets. -/
private def IsEvenForm {K : Type*} [CommRing K] {n : ℕ} (ω : ExtForm n K) : Prop :=
  ∀ S : Finset (Fin n), Odd S.card → ω.coeff S = 0

private lemma isEvenForm_of_isHomog {K : Type*} [CommRing K] {n p : ℕ}
    (hp : Even p) {ω : ExtForm n K} (hω : ExtForm.IsHomog p ω) : IsEvenForm ω := by
  intro S hSodd
  refine hω S fun hEq => ?_
  rw [hEq] at hSodd
  rcases hp with ⟨m, rfl⟩; rcases hSodd with ⟨k, hk⟩; omega

private lemma isEvenForm_mul {K : Type*} [CommRing K] {n : ℕ} {α β : ExtForm n K}
    (hα : IsEvenForm α) (hβ : IsEvenForm β) : IsEvenForm (α * β) := by
  intro S hSodd
  rw [ExtForm.mul_coeff]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
  have hcard : T.card + (S \ T).card = S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub]; have := Finset.card_le_card hTsub; omega
  by_cases hTodd : Odd T.card
  · rw [hα T hTodd, mul_zero, zero_mul]
  · have hSTodd : Odd (S \ T).card := by
      rcases hSodd with ⟨k, hk⟩
      have hTeven : Even T.card := Nat.not_odd_iff_even.mp hTodd
      rcases hTeven with ⟨m, hm⟩
      exact ⟨k - m, by omega⟩
    rw [hβ (S \ T) hSTodd, mul_zero]

private lemma isEvenForm_of_isEvenGenSubalg {K : Type*} [CommRing K] {n q p : ℕ}
    (hp : Even p) {γ : Fin q → ExtForm n K} (hγ : ∀ i : Fin q, ExtForm.IsHomog p (γ i))
    {ω : ExtForm n K} (hω : IsEvenGenSubalg γ ω) : IsEvenForm ω := by
  induction hω with
  | of_const c =>
    intro S hSodd
    rw [ExtForm.smul_coeff, ExtForm.one_coeff, if_neg (fun h => by rw [h, Finset.card_empty] at hSodd; rcases hSodd with ⟨k, hk⟩; omega), mul_zero]
  | of_gen i => exact isEvenForm_of_isHomog hp (hγ i)
  | add _ _ ih1 ih2 => intro S hS; rw [ExtForm.add_coeff, ih1 S hS, ih2 S hS, add_zero]
  | smul c _ ih => intro S hS; rw [ExtForm.smul_coeff, ih S hS, mul_zero]
  | mul _ _ ih1 ih2 => exact isEvenForm_mul ih1 ih2

private lemma extForm_eq_sum_even_homog {K : Type*} [CommRing K] {n : ℕ}
    {α : ExtForm n K} (hα : IsEvenForm α) :
    α = ∑ k ∈ Finset.range (n + 1),
      (⟨fun S => if S.card = 2 * k then α.coeff S else 0⟩ : ExtForm n K) := by
  ext S
  rw [ExtForm.sum_coeff]
  by_cases hSodd : Odd S.card
  · rw [hα S hSodd]
    symm; refine Finset.sum_eq_zero fun k _ => ?_
    change (if S.card = 2 * k then α.coeff S else 0) = 0
    rw [if_neg (fun h => by rw [h] at hSodd; rcases hSodd with ⟨m, hm⟩; omega)]
  · have hSev : Even S.card := Nat.not_odd_iff_even.mp hSodd
    rcases hSev with ⟨m, hm⟩
    have hm_le : m < n + 1 := by
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
    rw [Finset.sum_eq_single m]
    · change α.coeff S = if S.card = 2 * m then α.coeff S else 0
      rw [if_pos (by omega)]
    · intro k _ hkm
      change (if S.card = 2 * k then α.coeff S else 0) = 0
      rw [if_neg (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm_le) hnot

private lemma interiorProd_mul_of_isEvenForm {K : Type*} [CommRing K] {n : ℕ}
    (u : Fin n → K) {α β : ExtForm n K} (hα : IsEvenForm α) :
    ExtForm.interiorProd u (α * β) = ExtForm.interiorProd u α * β + α * ExtForm.interiorProd u β := by
  conv_lhs => rw [extForm_eq_sum_even_homog hα]
  conv_rhs => rw [extForm_eq_sum_even_homog hα]
  rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hhom : ExtForm.IsHomog (2 * k) (⟨fun S => if S.card = 2 * k then α.coeff S else 0⟩ : ExtForm n K) :=
    fun S hS => if_neg hS
  rw [ExtForm.interiorProd_mul_of_isHomog u hhom]
  have hsign : (((-1 : ℤ) ^ (2 * k) : ℤ) : K) = 1 := by
    rw [pow_mul]; norm_num
  rw [hsign, one_smul]

private lemma extForm_mul_comm_of_isEvenForm {K : Type*} [CommRing K] {n : ℕ}
    {α β : ExtForm n K} (hα : IsEvenForm α) : α * β = β * α := by
  have hβ_split : β = ∑ j ∈ Finset.range (n + 1),
      (⟨fun S => if S.card = j then β.coeff S else 0⟩ : ExtForm n K) := by
    ext S; rw [ExtForm.sum_coeff]
    have hlt : S.card < n + 1 := by have := Finset.card_le_univ S; simp at this; omega
    rw [Finset.sum_eq_single S.card]
    · change β.coeff S = if S.card = S.card then β.coeff S else 0; rw [if_pos rfl]
    · intro j _ hj; change (if S.card = j then β.coeff S else 0) = 0; rw [if_neg (Ne.symm hj)]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  conv_lhs => rw [extForm_eq_sum_even_homog hα, hβ_split]
  conv_rhs => rw [extForm_eq_sum_even_homog hα, hβ_split]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have h1 : ExtForm.IsHomog (2 * k) (⟨fun S => if S.card = 2 * k then α.coeff S else 0⟩ : ExtForm n K) :=
    fun S hS => if_neg hS
  have h2 : ExtForm.IsHomog j (⟨fun S => if S.card = j then β.coeff S else 0⟩ : ExtForm n K) :=
    fun S hS => if_neg hS
  rw [ExtForm.mul_comm_of_isHomog h2 h1]
  have hsign : (((-1 : ℤ) ^ (j * (2 * k)) : ℤ) : K) = 1 := by
    rw [show j * (2 * k) = 2 * (j * k) by ring, pow_mul]; norm_num
  rw [hsign, one_smul]

/-- **Universal Exterior Chain Rule Over EVERY Commutative Ring `K` (`extForm_even_chain_rule`):**
For ANY family `γ : Fin q → ExtForm n K` of even-degree homogeneous forms (`Even p`) and ANY
`ω ∈ IsEvenGenSubalg γ`, there exist cofactors `Γ : Fin q → ExtForm n K` such that for EVERY
vector `u : Fin n → K`:
  `ExtForm.interiorProd u ω = ∑ i : Fin q, ExtForm.interiorProd u (γ i) * Γ i`! -/
theorem extForm_even_chain_rule {K : Type*} [CommRing K] {n q p : ℕ} (hp : Even p)
    {γ : Fin q → ExtForm n K} (hγ : ∀ i : Fin q, ExtForm.IsHomog p (γ i))
    {ω : ExtForm n K} (hω : IsEvenGenSubalg γ ω) :
    ∃ Γ : Fin q → ExtForm n K, ∀ u : Fin n → K,
      ExtForm.interiorProd u ω = ∑ i : Fin q, ExtForm.interiorProd u (γ i) * Γ i := by
  induction hω with
  | of_const c =>
    refine ⟨fun _ => 0, fun u => ?_⟩
    simp only [mul_zero, Finset.sum_const_zero, map_smul]
    have h1 : ExtForm.interiorProd u (1 : ExtForm n K) = 0 := by
      ext S
      rw [ExtForm.interiorProd_coeff, ExtForm.zero_coeff]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∉ S
      · rw [if_pos hk, ExtForm.one_coeff, if_neg (Finset.insert_ne_empty k S), mul_zero]
      · rw [if_neg hk]
    rw [h1, smul_zero]
  | of_gen i =>
    refine ⟨fun j => if j = i then 1 else 0, fun u => ?_⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  | add _ _ ih1 ih2 =>
    rcases ih1 with ⟨Γ₁, hΓ₁⟩; rcases ih2 with ⟨Γ₂, hΓ₂⟩
    refine ⟨fun i => Γ₁ i + Γ₂ i, fun u => ?_⟩
    rw [map_add, hΓ₁ u, hΓ₂ u, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_add]
  | smul c _ ih =>
    rcases ih with ⟨Γ, hΓ⟩
    refine ⟨fun i => c • Γ i, fun u => ?_⟩
    rw [map_smul, hΓ u, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [ExtForm.mul_smul_comm']
  | @mul α β hα_sub hβ_sub ih1 ih2 =>
    rcases ih1 with ⟨Γ₁, hΓ₁⟩; rcases ih2 with ⟨Γ₂, hΓ₂⟩
    have hα_ev : IsEvenForm α := isEvenForm_of_isEvenGenSubalg hp hγ hα_sub
    refine ⟨fun i => Γ₁ i * β + α * Γ₂ i, fun u => ?_⟩
    rw [interiorProd_mul_of_isEvenForm u hα_ev, hΓ₁ u, hΓ₂ u, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, mul_assoc, ← mul_assoc α, extForm_mul_comm_of_isEvenForm hα_ev, mul_assoc]

/-- Projection algebra homomorphism `π_Y : ExtForm (nx + b) K →+* ExtForm b K` restricting an
exterior form to the `b`-element variable block `Y = {nx, ..., nx + b - 1}`! -/
private def extProjY {K : Type*} [CommRing K] (nx b : ℕ) :
    ExtForm (nx + b) K →+* ExtForm b K where
  toFun ω := ⟨fun S => ω.coeff (S.map (Fin.natAddEmb nx))⟩
  map_one' := by
    ext S; simp only [ExtForm.one_coeff]
    have hiff : S.map (Fin.natAddEmb nx) = ∅ ↔ S = ∅ := Finset.map_eq_empty
    by_cases hS : S = ∅
    · rw [if_pos hS, if_pos (hiff.mpr hS)]
    · rw [if_neg hS, if_neg (fun h => hS (hiff.mp h))]
  map_mul' α β := by
    ext S
    simp only [ExtForm.mul_coeff]
    refine Finset.sum_bij (fun (T : Finset (Fin b)) _ => T.map (Fin.natAddEmb nx)) ?_ ?_ ?_ ?_ |>.symm
    · intro T hT
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT))
    · intro T₁ _ T₂ _ hEq
      exact Finset.map_injective (Fin.natAddEmb nx) hEq
    · intro U hU
      have hUsub : U ⊆ S.map (Fin.natAddEmb nx) := Finset.mem_powerset.mp hU
      let T : Finset (Fin b) := S.filter (fun j => Fin.natAddEmb nx j ∈ U)
      refine ⟨T, Finset.mem_powerset.mpr (Finset.filter_subset _ S), ?_⟩
      ext z; simp only [Finset.mem_map, T, Finset.mem_filter]
      constructor
      · rintro ⟨j, ⟨_, hjU⟩, rfl⟩; exact hjU
      · intro hzU
        rcases Finset.mem_map.mp (hUsub hzU) with ⟨j, hjS, rfl⟩
        exact ⟨j, ⟨hjS, hzU⟩, rfl⟩
    · intro T _
      have hsdiff : S.map (Fin.natAddEmb nx) \ T.map (Fin.natAddEmb nx) = (S \ T).map (Fin.natAddEmb nx) := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_map]
        constructor
        · rintro ⟨⟨j, hjS, rfl⟩, hnot⟩
          exact ⟨j, ⟨hjS, fun hjT => hnot ⟨j, hjT, rfl⟩⟩, rfl⟩
        · rintro ⟨j, ⟨hjS, hjT⟩, rfl⟩
          exact ⟨⟨j, hjS, rfl⟩, fun ⟨j', hj'T, hEq⟩ => hjT ((Fin.natAddEmb nx).injective hEq ▸ hj'T)⟩
      have hinv : invCount (T.map (Fin.natAddEmb nx)) ((S \ T).map (Fin.natAddEmb nx)) =
          invCount T (S \ T) := by
        unfold invCount
        refine Finset.card_bij (fun p _ => ((Fin.natAddEmb nx) p.1, (Fin.natAddEmb nx) p.2)) ?_ ?_ ?_ |>.symm
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
          rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_map_of_mem _ h1, Finset.mem_map_of_mem _ h2⟩, ?_⟩
          show nx + p.2.val < nx + p.1.val; have : p.2.val < p.1.val := hlt; omega
        · intro p₁ _ p₂ _ hEq
          exact Prod.ext ((Fin.natAddEmb nx).injective (congrArg Prod.fst hEq))
            ((Fin.natAddEmb nx).injective (congrArg Prod.snd hEq))
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hprod, hlt⟩
          rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
          rcases Finset.mem_map.mp h1 with ⟨a, ha, haEq⟩
          rcases Finset.mem_map.mp h2 with ⟨c, hc, hcEq⟩
          refine ⟨(a, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hc⟩, ?_⟩, Prod.ext haEq hcEq⟩
          rw [← haEq, ← hcEq] at hlt
          have : nx + c.val < nx + a.val := hlt
          exact show c.val < a.val by omega
      rw [hsdiff]; unfold wedgeSign; rw [hinv]
  map_zero' := by ext S; rfl
  map_add' α β := by ext S; rfl

private lemma extProjY_smul {K : Type*} [CommRing K] (nx b : ℕ) (c : K) (ω : ExtForm (nx + b) K) :
    extProjY nx b (c • ω) = c • extProjY nx b ω := by
  ext S; rfl

private lemma extProjY_isHomog {K : Type*} [CommRing K] {nx b d : ℕ}
    {ω : ExtForm (nx + b) K} (hω : ExtForm.IsHomog d ω) :
    ExtForm.IsHomog d (extProjY nx b ω) := fun S hS =>
  hω (S.map (Fin.natAddEmb nx)) (by rwa [Finset.card_map])

private lemma extForm_isHomog_interiorProd {K : Type*} [CommRing K] {n d : ℕ}
    (u : Fin n → K) {ω : ExtForm n K} (hω : ExtForm.IsHomog d ω) (hd1 : 1 ≤ d) :
    ExtForm.IsHomog (d - 1) (ExtForm.interiorProd u ω) := fun S hS => by
  rw [ExtForm.interiorProd_coeff]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ∉ S
  · rw [if_pos hk]
    have hcard : (insert k S).card ≠ d := by rw [Finset.card_insert_of_notMem hk]; omega
    rw [hω _ hcard, mul_zero]
  · rw [if_neg hk]

private noncomputable def sliceEquiv (b d : ℕ) :
    Fin (b.choose (d - 1)) ≃ (Finset.univ : Finset (Fin b)).powersetCard (d - 1) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Explicit tensor-slice `d`-form `ω_{X, Y}^{(d)} ∈ ExtForm (b.choose (d - 1) + b) K` over ANY
field `K`: `∑_{I ⊆ Y, |I| = d - 1} e_{x_I} ∧ e_I`! -/
noncomputable def tensorSliceExtForm (K : Type*) [CommRing K] (b d : ℕ) :
    ExtForm (b.choose (d - 1) + b) K :=
  ∑ j : Fin (b.choose (d - 1)),
    ExtForm.eSet (insert (Fin.castAdd b j)
      (((sliceEquiv b d) j).val.map (Fin.natAddEmb (b.choose (d - 1)))))

/-- **HEADLINE THEOREM 5 (PART 2 — Over-Every-Field Multi-Layer Exterior Chain Rule!):**
Over **EVERY field `K`** (ANY characteristic: `𝔽_2, 𝔽_p, ℚ, ℝ, ℂ`!), for EVERY `D ≥ 1`,
EVERY `b ≥ 2 ^ D`, and `n := b.choose (2 ^ D - 1) + b`, let `ω := tensorSliceExtForm K b (2 ^ D)`
(`ExtForm n K`, homogeneous of degree `2 ^ D`):
1. **General Layer-`ℓ` Tight Bound (`1 ≤ ℓ ≤ D`):**
   Whenever `ω ∈ IsEvenGenSubalg γ` for `q_ℓ` Layer-`ℓ` gate forms `γ i = L_i * R_i` where each
   `L_i, R_i` is homogeneous of degree `2 ^ (ℓ - 1)`:
     `b.choose (2 ^ D - 1) ≤ 2 * b.choose (2 ^ (ℓ - 1) - 1) * q_ℓ`
   (yielding `q_ℓ = Θ(n^{(2^D - 2^{ℓ-1}) / (2^D - 1)})`!).
2. **Depth-2 Layer-2 Cubic-to-Quadratic Smash (`D = 2, ℓ = 2`):**
     `(b - 1) * (b - 2) ≤ 12 * q_2` (i.e. `q_2 ≥ (b - 1) * (b - 2) / 12 = Θ(n^{2/3})`, smashing
     Module 29's `¼ n^{1/2}`!).
3. **Layer-1 Full Linear Form-B Floor (`ℓ = 1`):**
   Whenever `ω ∈ IsEvenGenSubalg γ` for `q_1` Layer-1 quadratic forms `γ i = L_i * R_i`
   (`IsHomog 1 (L i)`, `IsHomog 1 (R i)`):
     `n ≤ 2 * q_1` (linear `q_1 ≥ ½ n` over EVERY field `K`!). -/
theorem over_every_field_multilayer_chain_rule_tight
    (K : Type*) [Field K] {D b : ℕ} (hD : 1 ≤ D) (hb : 2 ^ D ≤ b) :
    let d := 2 ^ D
    let nx := b.choose (d - 1)
    let n := nx + b
    let ω := tensorSliceExtForm K b d
    (∀ {ℓ q : ℕ} (_hℓ1 : 1 ≤ ℓ) (_hℓD : ℓ ≤ D)
      (L R : Fin q → ExtForm n K),
      (∀ i : Fin q, ExtForm.IsHomog (2 ^ (ℓ - 1)) (L i)) →
      (∀ i : Fin q, ExtForm.IsHomog (2 ^ (ℓ - 1)) (R i)) →
      IsEvenGenSubalg (fun i => L i * R i) ω →
      b.choose (d - 1) ≤ 2 * b.choose (2 ^ (ℓ - 1) - 1) * q) ∧
    (D = 2 → ∀ {q₂ : ℕ} (L R : Fin q₂ → ExtForm n K),
      (∀ i : Fin q₂, ExtForm.IsHomog 2 (L i)) →
      (∀ i : Fin q₂, ExtForm.IsHomog 2 (R i)) →
      IsEvenGenSubalg (fun i => L i * R i) ω →
      (b - 1) * (b - 2) ≤ 12 * q₂) ∧
    (∀ {q₁ : ℕ} (L R : Fin q₁ → ExtForm n K),
      (∀ i : Fin q₁, ExtForm.IsHomog 1 (L i)) →
      (∀ i : Fin q₁, ExtForm.IsHomog 1 (R i)) →
      IsEvenGenSubalg (fun i => L i * R i) ω →
      n ≤ 2 * q₁) := by
  classical
  intro d nx n ω
  let eX : Fin nx ≃ (Finset.univ : Finset (Fin b)).powersetCard (d - 1) := sliceEquiv b d
  -- Helper: compute `interiorProd (Pi.single (Fin.castAdd b j) 1) ω = eSet ((eX j).val.map natAddEmb)`!
  have hX_int : ∀ j : Fin nx,
      ExtForm.interiorProd (Pi.single (Fin.castAdd b j) (1 : K)) ω =
        ExtForm.eSet ((eX j).val.map (Fin.natAddEmb nx)) := by
    intro j
    ext S
    dsimp only [ω, tensorSliceExtForm]
    rw [map_sum, ExtForm.sum_coeff]
    have hterm : ∀ j' : Fin nx,
        (ExtForm.interiorProd (Pi.single (Fin.castAdd b j) (1 : K))
          (ExtForm.eSet (insert (Fin.castAdd b j') ((eX j').val.map (Fin.natAddEmb nx))))).coeff S =
        if j' = j then (ExtForm.eSet ((eX j).val.map (Fin.natAddEmb nx))).coeff S else 0 := fun j' => by
      rw [ExtForm.interiorProd_coeff, Finset.sum_eq_single (Fin.castAdd b j)]
      · by_cases hnot : Fin.castAdd b j ∉ S
        · rw [if_pos hnot, Pi.single_eq_same, one_mul, ExtForm.eSet_coeff]
          by_cases hjj : j' = j
          · subst hjj
            rw [if_pos rfl, ExtForm.eSet_coeff]
            have hnot_map : Fin.castAdd b j' ∉ (eX j').val.map (Fin.natAddEmb nx) := by
              intro hm; rcases Finset.mem_map.mp hm with ⟨k, _, hk⟩
              have hval := congrArg Fin.val hk
              simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
              have := j'.isLt; omega
            have hiff : insert (Fin.castAdd b j') S = insert (Fin.castAdd b j') ((eX j').val.map (Fin.natAddEmb nx)) ↔
                S = (eX j').val.map (Fin.natAddEmb nx) := by
              constructor
              · intro hEq
                have := congrArg (fun A => A.erase (Fin.castAdd b j')) hEq
                rwa [Finset.erase_insert hnot, Finset.erase_insert hnot_map] at this
              · intro hEq; rw [hEq]
            by_cases hS : S = (eX j').val.map (Fin.natAddEmb nx)
            · rw [if_pos (hiff.mpr hS), if_pos hS, mul_one]
              have hinv0 : invCount {Fin.castAdd b j'} S = 0 := by
                unfold invCount
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro p hp
                rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                rw [Finset.mem_singleton] at h1
                rw [hS] at h2
                rcases Finset.mem_map.mp h2 with ⟨k, _, hk⟩
                rw [h1, ← hk]
                change ¬ (nx + k.val < j'.val); have := j'.isLt; omega
              unfold wedgeSign; rw [hinv0]; simp
            · rw [if_neg (fun h => hS (hiff.mp h)), if_neg hS, mul_zero]
          · rw [if_neg hjj]
            have hne : insert (Fin.castAdd b j) S ≠ insert (Fin.castAdd b j') ((eX j').val.map (Fin.natAddEmb nx)) := by
              intro hEq
              have hmem : Fin.castAdd b j ∈ insert (Fin.castAdd b j') ((eX j').val.map (Fin.natAddEmb nx)) :=
                hEq ▸ Finset.mem_insert_self _ S
              rcases Finset.mem_insert.mp hmem with hEq' | hmap
              · exact hjj (Fin.ext (by have := congrArg Fin.val hEq'; simp only [Fin.val_castAdd] at this; exact this.symm))
              · rcases Finset.mem_map.mp hmap with ⟨k, _, hk⟩
                have hval := congrArg Fin.val hk
                simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
                have := j.isLt; omega
            rw [if_neg hne, mul_zero]
        · rw [if_neg hnot]
          by_cases hjj : j' = j
          · subst hjj; rw [if_pos rfl, ExtForm.eSet_coeff]
            have hne : S ≠ (eX j').val.map (Fin.natAddEmb nx) := by
              intro hS; rw [hS] at hnot
              rcases Finset.mem_map.mp (not_not.mp hnot) with ⟨k, _, hk⟩
              have hval := congrArg Fin.val hk
              simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
              have := j'.isLt; omega
            rw [if_neg hne]
          · rw [if_neg hjj]
      · intro k _ hkj
        by_cases hk : k ∉ S
        · rw [if_pos hk, Pi.single_eq_of_ne hkj, zero_mul, zero_mul]
        · rw [if_neg hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [eX, nx] at hterm
    simp_rw [hterm]
    rw [Finset.sum_eq_single j]
    · simp [eX, nx]
    · intro j' _ hj'; rw [if_neg hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  -- Part 1: General Layer-`ℓ` bound `b.choose (d - 1) ≤ 2 * b.choose (2^(ℓ - 1) - 1) * q`!
  have hPart1 : ∀ {ℓ q : ℕ} (hℓ1 : 1 ≤ ℓ) (_hℓD : ℓ ≤ D)
      (L R : Fin q → ExtForm n K),
      (∀ i : Fin q, ExtForm.IsHomog (2 ^ (ℓ - 1)) (L i)) →
      (∀ i : Fin q, ExtForm.IsHomog (2 ^ (ℓ - 1)) (R i)) →
      IsEvenGenSubalg (fun i => L i * R i) ω →
      b.choose (d - 1) ≤ 2 * b.choose (2 ^ (ℓ - 1) - 1) * q := by
    intro ℓ q hℓ1 _hℓD L R hL hR hsub
    set pHalf := 2 ^ (ℓ - 1)
    have hpHalf_pos : 1 ≤ pHalf := Nat.one_le_pow _ 2 (by norm_num)
    have hγ_homog : ∀ i : Fin q, ExtForm.IsHomog (2 * pHalf) (L i * R i) := fun i => by
      have := ExtForm.isHomog_mul (hL i) (hR i)
      rwa [← two_mul] at this
    obtain ⟨Γ, hΓ⟩ := extForm_even_chain_rule (p := 2 * pHalf) (even_two_mul pHalf) hγ_homog hsub
    -- Define linear map `Φ : (Fin nx → K) →ₗ[K] ExtForm b K` sending `v` to `π_Y (interiorProd (v, 0) ω)`.
    let padX : (Fin nx → K) →ₗ[K] (Fin n → K) :=
      { toFun := fun v z => if hz : z.val < nx then v ⟨z.val, hz⟩ else 0
        map_add' := fun v₁ v₂ => by funext z; by_cases hz : z.val < nx <;> simp [hz]
        map_smul' := fun c v => by funext z; by_cases hz : z.val < nx <;> simp [hz] }
    let πY_lin : ExtForm n K →ₗ[K] ExtForm b K :=
      { toFun := extProjY nx b
        map_add' := map_add _
        map_smul' := extProjY_smul nx b }
    let intLin : (Fin n → K) →ₗ[K] ExtForm n K :=
      { toFun := fun u => ExtForm.interiorProd u ω
        map_add' := fun u₁ u₂ => by
          ext S; simp only [ExtForm.interiorProd_coeff, ExtForm.add_coeff, Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by by_cases hk : k ∉ S <;> simp [hk]; ring
        map_smul' := fun c u => by
          ext S; simp only [ExtForm.interiorProd_coeff, ExtForm.smul_coeff, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by by_cases hk : k ∉ S <;> simp [hk]; ring }
    let Φ : (Fin nx → K) →ₗ[K] ExtForm b K := πY_lin.comp (intLin.comp padX)
    -- `Φ` is INJECTIVE because `Φ (Pi.single j 1) = eSet (eX j).val`!
    have hΦ_single : ∀ j : Fin nx, Φ (Pi.single j 1) = ExtForm.eSet (eX j).val := by
      intro j
      have hpad : padX (Pi.single j 1) = Pi.single (Fin.castAdd b j) (1 : K) := by
        funext z
        change (if hz : z.val < nx then (Pi.single j (1 : K) : Fin nx → K) ⟨z.val, hz⟩ else 0) = _
        by_cases hz : z.val < nx
        · rw [dif_pos hz]
          by_cases hzj : z = Fin.castAdd b j
          · subst hzj; simp
          · have hne : (⟨z.val, hz⟩ : Fin nx) ≠ j :=
              fun h => hzj (Fin.ext (by simpa [Fin.val_castAdd] using congrArg (Fin.val : Fin nx → ℕ) h))
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hzj]
        · rw [dif_neg hz, Pi.single_eq_of_ne (fun h => hz (by rw [h]; exact j.isLt))]
      change extProjY nx b (ExtForm.interiorProd (padX (Pi.single j 1)) ω) = _
      rw [hpad, hX_int j]
      ext S
      change (ExtForm.eSet ((eX j).val.map (Fin.natAddEmb nx))).coeff (S.map (Fin.natAddEmb nx)) =
        (ExtForm.eSet (eX j).val).coeff S
      rw [ExtForm.eSet_coeff, ExtForm.eSet_coeff]
      have hiff : S.map (Fin.natAddEmb nx) = (eX j).val.map (Fin.natAddEmb nx) ↔ S = (eX j).val :=
        ⟨fun h => Finset.map_injective _ h, fun h => by rw [h]⟩
      by_cases hS : S = (eX j).val
      · rw [if_pos (hiff.mpr hS), if_pos hS]
      · rw [if_neg (fun h => hS (hiff.mp h)), if_neg hS]
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv_sum : v = ∑ j : Fin nx, v j • (Pi.single j (1 : K) : Fin nx → K) := by
        funext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; rw [Pi.single_eq_of_ne (Ne.symm hjk), mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hΦv : Φ v = ∑ j : Fin nx, v j • ExtForm.eSet (eX j).val := by
        conv_lhs => rw [hv_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul, hΦ_single j]
      funext k
      have hk := congrArg (fun η : ExtForm b K => η.coeff (eX k).val) (hΦv.symm.trans hv)
      rw [ExtForm.sum_coeff, ExtForm.zero_coeff, Finset.sum_eq_single k] at hk
      · simpa using hk
      · intro j _ hjk
        rw [ExtForm.smul_coeff, ExtForm.eSet_coeff,
          if_neg (fun h => hjk (eX.injective (Subtype.ext h.symm))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    -- On the other hand, `range Φ` lies in the span of at most `2 * b.choose (pHalf - 1) * q` forms!
    let P_set : Finset (Finset (Fin b)) := (Finset.univ : Finset (Fin b)).powersetCard (pHalf - 1)
    let gens : Fin q × P_set × Bool → ExtForm b K := fun t =>
      if t.2.2 then
        ExtForm.eSet t.2.1.val * (extProjY nx b (R t.1) * extProjY nx b (Γ t.1))
      else
        (extProjY nx b (L t.1) * ExtForm.eSet t.2.1.val) * extProjY nx b (Γ t.1)
    have hrange_le : LinearMap.range Φ ≤ Submodule.span K (Set.range gens) := by
      rintro _ ⟨v, rfl⟩
      change extProjY nx b (ExtForm.interiorProd (padX v) ω) ∈ _
      rw [hΓ (padX v), map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_mul, ExtForm.interiorProd_mul_of_isHomog (padX v) (hL i), map_add,
        map_mul, extProjY_smul, map_mul, add_mul, ExtForm.smul_mul_assoc']
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · -- First term: `extProjY (interiorProd u (L i)) * extProjY (R i) * extProjY (Γ i)`!
        have hhomL : ExtForm.IsHomog (pHalf - 1) (extProjY nx b (ExtForm.interiorProd (padX v) (L i))) :=
          extProjY_isHomog (extForm_isHomog_interiorProd (padX v) (hL i) hpHalf_pos)
        rw [extForm_eq_sum_powersetCard hhomL, Finset.sum_mul, Finset.sum_mul]
        refine Submodule.sum_mem _ fun S hS => ?_
        have hSc : S.card = pHalf - 1 := (Finset.mem_powersetCard.mp hS).2
        rw [if_pos hSc, ExtForm.smul_mul_assoc', ExtForm.smul_mul_assoc', mul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, ⟨S, hS⟩, true), by simp [gens]⟩)
      · -- Second term: `extProjY (L i) * extProjY (interiorProd u (R i)) * extProjY (Γ i)`!
        have hhomR : ExtForm.IsHomog (pHalf - 1) (extProjY nx b (ExtForm.interiorProd (padX v) (R i))) :=
          extProjY_isHomog (extForm_isHomog_interiorProd (padX v) (hR i) hpHalf_pos)
        rw [extForm_eq_sum_powersetCard hhomR, Finset.mul_sum, Finset.sum_mul]
        refine Submodule.sum_mem _ fun S hS => ?_
        have hSc : S.card = pHalf - 1 := (Finset.mem_powersetCard.mp hS).2
        rw [if_pos hSc, ExtForm.mul_smul_comm', ExtForm.smul_mul_assoc']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, ⟨S, hS⟩, false), by simp [gens]⟩)
    -- Compare `finrank`!
    have hdim_range : Module.finrank K (LinearMap.range Φ) = nx := by
      have h1 := LinearMap.finrank_range_add_finrank_ker Φ
      rw [LinearMap.ker_eq_bot.mpr hΦ_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
      exact h1
    let spanMap : (Fin q × P_set × Bool → K) →ₗ[K] ExtForm b K :=
      { toFun := fun c => ∑ t : Fin q × P_set × Bool, c t • gens t
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c => by simp [mul_smul, Finset.smul_sum] }
    have hspan_eq : Submodule.span K (Set.range gens) = LinearMap.range spanMap := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        refine ⟨Pi.single t 1, ?_⟩
        change (∑ t' : Fin q × P_set × Bool, (Pi.single (M := fun _ => K) t (1 : K)) t' • gens t') = gens t
        rw [Finset.sum_eq_single t]
        · simp
        · intro t' _ ht'; rw [Pi.single_eq_of_ne ht', zero_smul]
        · intro h; exact absurd (Finset.mem_univ t) h
      · rintro _ ⟨c, rfl⟩
        exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have hdim_span : Module.finrank K (Submodule.span K (Set.range gens)) ≤
        2 * b.choose (pHalf - 1) * q := by
      rw [hspan_eq]
      have h1 := LinearMap.finrank_range_le spanMap
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_coe, Fintype.card_bool] at h1
      have hPcard : P_set.card = b.choose (pHalf - 1) := by simp [P_set]
      rw [hPcard] at h1
      linarith
    have hfd_span : FiniteDimensional K (Submodule.span K (Set.range gens)) := by
      rw [hspan_eq]; exact LinearMap.finiteDimensional_range spanMap
    have hle := Submodule.finrank_mono hrange_le
    rw [hdim_range] at hle
    exact le_trans hle hdim_span
  -- Part 2: `D = 2, ℓ = 2` → `(b - 1) * (b - 2) ≤ 12 * q₂`!
  have hPart2 : D = 2 → ∀ {q₂ : ℕ} (L R : Fin q₂ → ExtForm n K),
      (∀ i : Fin q₂, ExtForm.IsHomog 2 (L i)) →
      (∀ i : Fin q₂, ExtForm.IsHomog 2 (R i)) →
      IsEvenGenSubalg (fun i => L i * R i) ω →
      (b - 1) * (b - 2) ≤ 12 * q₂ := by
    intro hD2 q₂ L R hL hR hsub
    have h1 := hPart1 (ℓ := 2) (by omega) (by omega) L R hL hR hsub
    have hd4 : d = 4 := by dsimp only [d]; rw [hD2]; norm_num
    rw [hd4] at h1
    simp only [show 4 - 1 = 3 by rfl, show 2 - 1 = 1 by rfl, pow_one,
      Nat.choose_one_right] at h1
    -- `6 * b.choose 3 = b * (b - 1) * (b - 2)`!
    have hchoose3 : 6 * b.choose 3 = b * ((b - 1) * (b - 2)) := by
      have hdesc : b.descFactorial 3 = b * ((b - 1) * (b - 2)) := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]; ring
      have h3 : b.choose 3 = b.descFactorial 3 / 6 := by
        rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
      have hdvd : 6 ∣ b.descFactorial 3 := Nat.factorial_dvd_descFactorial b 3
      rw [h3, Nat.mul_div_cancel' hdvd, hdesc]
    have hmul : b * ((b - 1) * (b - 2)) ≤ b * (12 * q₂) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  -- Part 3: Form B Layer-1 linear bound `n ≤ 2 * q₁` over EVERY field `K`!
  have hPart3 : ∀ {q₁ : ℕ} (L R : Fin q₁ → ExtForm n K),
      (∀ i : Fin q₁, ExtForm.IsHomog 1 (L i)) →
      (∀ i : Fin q₁, ExtForm.IsHomog 1 (R i)) →
      IsEvenGenSubalg (fun i => L i * R i) ω →
      n ≤ 2 * q₁ := by
    intro q₁ L R hL hR hsub
    have hγ_homog : ∀ i : Fin q₁, ExtForm.IsHomog 2 (L i * R i) := fun i =>
      ExtForm.isHomog_mul (hL i) (hR i)
    obtain ⟨Γ, hΓ⟩ := extForm_even_chain_rule (p := 2) (by decide) hγ_homog hsub
    let intLin : (Fin n → K) →ₗ[K] ExtForm n K :=
      { toFun := fun u => ExtForm.interiorProd u ω
        map_add' := fun u₁ u₂ => by
          ext S; simp only [ExtForm.interiorProd_coeff, ExtForm.add_coeff, Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by by_cases hk : k ∉ S <;> simp [hk]; ring
        map_smul' := fun c u => by
          ext S; simp only [ExtForm.interiorProd_coeff, ExtForm.smul_coeff, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by by_cases hk : k ∉ S <;> simp [hk]; ring }
    -- Prove `intLin` is INJECTIVE on ALL of `Fin n → K` (`n = nx + b`!)
    have hint_inj : Function.Injective intLin := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hu_expand : u = ∑ z : Fin n, u z • (Pi.single z (1 : K) : Fin n → K) := by
        funext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]; · simp
        · intro j _ hjk; rw [Pi.single_eq_of_ne (Ne.symm hjk), mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      -- First show `u (Fin.castAdd b j) = 0` for every `j : Fin nx` by evaluating `hu` on `S_j = (eX j).val.map natAddEmb`!
      have huX : ∀ j : Fin nx, u (Fin.castAdd b j) = 0 := by
        intro j
        set Sj : Finset (Fin n) := (eX j).val.map (Fin.natAddEmb nx)
        have hcoeff := congrArg (fun η : ExtForm n K => η.coeff Sj) hu
        conv_lhs at hcoeff => rw [hu_expand, map_sum, ExtForm.sum_coeff]
        rw [ExtForm.zero_coeff, Finset.sum_eq_single (Fin.castAdd b j)] at hcoeff
        · rw [map_smul, ExtForm.smul_coeff] at hcoeff
          change u (Fin.castAdd b j) * (ExtForm.interiorProd (Pi.single (Fin.castAdd b j) 1) ω).coeff Sj = 0 at hcoeff
          rw [hX_int j, ExtForm.eSet_coeff, if_pos rfl, mul_one] at hcoeff
          exact hcoeff
        · intro z _ hz
          rw [map_smul, ExtForm.smul_coeff]
          by_cases hzx : z.val < nx
          · let j' : Fin nx := ⟨z.val, hzx⟩
            have hz_eq : z = Fin.castAdd b j' := Fin.ext rfl
            rw [hz_eq]
            change u (Fin.castAdd b j') * (ExtForm.interiorProd (Pi.single (Fin.castAdd b j') 1) ω).coeff Sj = 0
            rw [hX_int j', ExtForm.eSet_coeff]
            have hne : Sj ≠ (eX j').val.map (Fin.natAddEmb nx) := fun hEq =>
              hz (hz_eq ▸ congrArg (Fin.castAdd b) (eX.injective (Subtype.ext (Finset.map_injective _ hEq.symm))))
            rw [if_neg hne, mul_zero]
          · -- `z = Fin.natAdd nx y`: every surviving monomial of `interiorProd (e_z) ω` contains some `Fin.castAdd b j'`,
            -- whereas `Sj` has NO `X`-elements!
            have h0 : (intLin (Pi.single z 1)).coeff Sj = 0 := by
              change (ExtForm.interiorProd (Pi.single z 1) ω).coeff Sj = 0
              rw [ExtForm.interiorProd_coeff, Finset.sum_eq_single z]
              · by_cases hnot : z ∉ Sj
                · rw [if_pos hnot, Pi.single_eq_same, one_mul]
                  dsimp only [ω, tensorSliceExtForm]; rw [ExtForm.sum_coeff]
                  rw [Finset.sum_eq_zero (fun j' _ => by
                    rw [ExtForm.eSet_coeff, if_neg]
                    intro hEq
                    have hmem : Fin.castAdd b j' ∈ insert z Sj := hEq ▸ Finset.mem_insert_self _ _
                    rcases Finset.mem_insert.mp hmem with h1 | h2
                    · have hval := congrArg Fin.val h1; simp only [Fin.val_castAdd] at hval; have := j'.isLt; omega
                    · rcases Finset.mem_map.mp h2 with ⟨k, _, hk⟩
                      have hval := congrArg Fin.val hk
                      simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
                      have := j'.isLt; omega), mul_zero]
                · rw [if_neg hnot]
              · intro k _ hk; by_cases hkS : k ∉ Sj
                · rw [if_pos hkS, Pi.single_eq_of_ne hk, zero_mul, zero_mul]
                · rw [if_neg hkS]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Next show `u (Fin.natAdd nx y) = 0` for every `y : Fin b`!
      have huY : ∀ y : Fin b, u (Fin.natAdd nx y) = 0 := by
        intro y
        have hcard_er : (Finset.univ.erase y : Finset (Fin b)).card = b - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]
        have hd_ge2 : 2 ≤ d := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hD)
        obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase y)
          (n := d - 2) (by omega)
        have hy_notJ : y ∉ J := fun hm => (Finset.mem_erase.mp (hJsub hm)).1 rfl
        let I : Finset (Fin b) := insert y J
        have hIcard : I.card = d - 1 := by rw [Finset.card_insert_of_notMem hy_notJ, hJcard]; omega
        have hImem : I ∈ (Finset.univ : Finset (Fin b)).powersetCard (d - 1) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩
        let j₀ : Fin nx := eX.symm ⟨I, hImem⟩
        have hj₀_val : (eX j₀).val = I := congrArg Subtype.val (eX.apply_symm_apply ⟨I, hImem⟩)
        let S₀ : Finset (Fin n) := insert (Fin.castAdd b j₀) (J.map (Fin.natAddEmb nx))
        have hcoeff := congrArg (fun η : ExtForm n K => η.coeff S₀) hu
        change (ExtForm.interiorProd u ω).coeff S₀ = 0 at hcoeff
        rw [ExtForm.interiorProd_coeff] at hcoeff
        rw [Finset.sum_eq_single (Fin.natAdd nx y)] at hcoeff
        · have hy_notS₀ : Fin.natAdd nx y ∉ S₀ := by
            intro hm
            rcases Finset.mem_insert.mp hm with h1 | h2
            · have hval := congrArg Fin.val h1; simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
              have := j₀.isLt; omega
            · rcases Finset.mem_map.mp h2 with ⟨y', hy', hEq⟩
              exact hy_notJ (((Fin.natAddEmb nx).injective hEq) ▸ hy')
          rw [if_pos hy_notS₀] at hcoeff
          have hins_eq : insert (Fin.natAdd nx y) S₀ =
              insert (Fin.castAdd b j₀) ((eX j₀).val.map (Fin.natAddEmb nx)) := by
            rw [hj₀_val]; ext z
            simp only [S₀, I, Finset.mem_insert, Finset.mem_map]
            constructor
            · rintro (rfl | rfl | ⟨a, ha, rfl⟩)
              · exact Or.inr ⟨y, Or.inl rfl, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨a, Or.inr ha, rfl⟩
            · rintro (rfl | ⟨a, rfl | ha, rfl⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
          have hω_coeff : ω.coeff (insert (Fin.natAdd nx y) S₀) = 1 := by
            dsimp only [ω, tensorSliceExtForm]; rw [ExtForm.sum_coeff, Finset.sum_eq_single j₀]
            · rw [ExtForm.eSet_coeff, if_pos hins_eq]
            · intro j' _ hj'
              rw [ExtForm.eSet_coeff, if_neg]
              intro hEq
              have hmem : Fin.castAdd b j' ∈ insert (Fin.castAdd b j₀) ((eX j₀).val.map (Fin.natAddEmb nx)) :=
                hins_eq ▸ hEq ▸ Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact hj' (Fin.ext (by have := congrArg Fin.val h1; simp only [Fin.val_castAdd] at this; exact this))
              · rcases Finset.mem_map.mp h2 with ⟨a, _, ha⟩
                have hval := congrArg Fin.val ha
                simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
                have := j'.isLt; omega
            · intro h; exact absurd (Finset.mem_univ j₀) h
          rw [hω_coeff, mul_one] at hcoeff
          have hws_ne : (wedgeSign {Fin.natAdd nx y} S₀ : K) ≠ 0 := by
            unfold wedgeSign; rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
            exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
          exact (mul_eq_zero.mp hcoeff).resolve_right hws_ne
        · intro k _ hky
          by_cases hkS₀ : k ∉ S₀
          · rw [if_pos hkS₀]
            by_cases hkx : k.val < nx
            · have hk0 : u k = 0 := by
                have heq : k = Fin.castAdd b ⟨k.val, hkx⟩ := Fin.ext rfl
                rw [heq]; exact huX _
              rw [hk0, zero_mul, zero_mul]
            · have hω0 : ω.coeff (insert k S₀) = 0 := by
                dsimp only [ω, tensorSliceExtForm]; rw [ExtForm.sum_coeff]
                refine Finset.sum_eq_zero fun j' _ => ?_
                rw [ExtForm.eSet_coeff, if_neg]
                intro hEq
                have hj'_eq : j' = j₀ := by
                  have hmem : Fin.castAdd b j₀ ∈ insert (Fin.castAdd b j') ((eX j').val.map (Fin.natAddEmb nx)) :=
                    hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                  rcases Finset.mem_insert.mp hmem with h1 | h2
                  · exact Fin.ext (by have := congrArg Fin.val h1; simp only [Fin.val_castAdd] at this; exact this.symm)
                  · rcases Finset.mem_map.mp h2 with ⟨a, _, ha⟩
                    have hval := congrArg Fin.val ha
                    simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
                    have := j₀.isLt; omega
                subst hj'_eq
                have hk_in : k ∈ insert (Fin.castAdd b j₀) ((eX j₀).val.map (Fin.natAddEmb nx)) :=
                  hEq ▸ Finset.mem_insert_self k S₀
                rcases Finset.mem_insert.mp hk_in with h1 | h2
                · have hval := congrArg Fin.val h1; simp only [Fin.val_castAdd] at hval; have := j₀.isLt; omega
                · rcases Finset.mem_map.mp h2 with ⟨a, ha, rfl⟩
                  rw [hj₀_val] at ha
                  rcases Finset.mem_insert.mp ha with rfl | haJ
                  · exact hky rfl
                  · exact hkS₀ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ haJ))
              rw [hω0, mul_zero]
          · rw [if_neg hkS₀]
        · intro h; exact absurd (Finset.mem_univ _) h
      funext z
      by_cases hz : z.val < nx
      · exact (show z = Fin.castAdd b ⟨z.val, hz⟩ from Fin.ext rfl) ▸ huX ⟨z.val, hz⟩
      · exact (show z = Fin.natAdd nx ⟨z.val - nx, by omega⟩ from Fin.ext (by simp only [Fin.val_natAdd]; omega)) ▸
          huY ⟨z.val - nx, by omega⟩
    -- Range of `intLin` is spanned by the `2 * q₁` forms `{R i * Γ i, L i * Γ i}`!
    let gens : Fin q₁ × Bool → ExtForm n K := fun t =>
      if t.2 then R t.1 * Γ t.1 else L t.1 * Γ t.1
    have hrange_le : LinearMap.range intLin ≤ Submodule.span K (Set.range gens) := by
      rintro _ ⟨u, rfl⟩
      change ExtForm.interiorProd u ω ∈ _
      rw [hΓ u]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [ExtForm.interiorProd_mul_of_isHomog u (hL i), add_mul, ExtForm.smul_mul_assoc']
      have h0L : ExtForm.IsHomog 0 (ExtForm.interiorProd u (L i)) :=
        extForm_isHomog_interiorProd u (hL i) le_rfl
      have h0R : ExtForm.IsHomog 0 (ExtForm.interiorProd u (R i)) :=
        extForm_isHomog_interiorProd u (hR i) le_rfl
      have hL_sc : ExtForm.interiorProd u (L i) = (ExtForm.interiorProd u (L i)).coeff ∅ • (1 : ExtForm n K) := by
        ext S; rw [ExtForm.smul_coeff, ExtForm.one_coeff]
        by_cases hS : S = ∅
        · subst hS; simp
        · rw [if_neg hS, mul_zero]
          exact h0L S (by rw [ne_eq, Finset.card_eq_zero]; exact hS)
      have hR_sc : ExtForm.interiorProd u (R i) = (ExtForm.interiorProd u (R i)).coeff ∅ • (1 : ExtForm n K) := by
        ext S; rw [ExtForm.smul_coeff, ExtForm.one_coeff]
        by_cases hS : S = ∅
        · subst hS; simp
        · rw [if_neg hS, mul_zero]
          exact h0R S (by rw [ne_eq, Finset.card_eq_zero]; exact hS)
      rw [hL_sc, hR_sc, ExtForm.smul_mul_assoc', one_mul, ExtForm.smul_mul_assoc',
        ExtForm.mul_smul_comm', mul_one, ExtForm.smul_mul_assoc']
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_))
      · exact Submodule.subset_span ⟨(i, true), by simp [gens]⟩
      · exact Submodule.subset_span ⟨(i, false), by simp [gens]⟩
    have hdim_range : Module.finrank K (LinearMap.range intLin) = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker intLin
      rw [LinearMap.ker_eq_bot.mpr hint_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
      exact h1
    let spanMap : (Fin q₁ × Bool → K) →ₗ[K] ExtForm n K :=
      { toFun := fun c => ∑ t : Fin q₁ × Bool, c t • gens t
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c => by simp [mul_smul, Finset.smul_sum] }
    have hspan_eq : Submodule.span K (Set.range gens) = LinearMap.range spanMap := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
        refine ⟨Pi.single t 1, ?_⟩
        change (∑ t' : Fin q₁ × Bool, (Pi.single (M := fun _ => K) t (1 : K)) t' • gens t') = gens t
        rw [Finset.sum_eq_single t]; · simp
        · intro t' _ ht'; rw [Pi.single_eq_of_ne ht', zero_smul]
        · intro h; exact absurd (Finset.mem_univ t) h
      · rintro _ ⟨c, rfl⟩
        exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have hdim_span : Module.finrank K (Submodule.span K (Set.range gens)) ≤ 2 * q₁ := by
      rw [hspan_eq]
      have h1 := LinearMap.finrank_range_le spanMap
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
      linarith
    have hfd_span : FiniteDimensional K (Submodule.span K (Set.range gens)) := by
      rw [hspan_eq]; exact LinearMap.finiteDimensional_range spanMap
    have hle := Submodule.finrank_mono hrange_le
    rw [hdim_range] at hle
    exact le_trans hle hdim_span
  exact ⟨hPart1, hPart2, hPart3⟩

end OverEveryFieldChainRule

/-! ### 2.3: Binary Christoffel–Darboux + Triangle-Window Rayleigh (`2.3163 n` & `3.249 n`) -/

section BinaryCDAndMultiOutputRecords

/-! #### 2.3.1: Integer Cube Root `natCbrt`, `gcd(2^a - 1, 2^b - 1)`, and Downward-Closed Truncation -/

private lemma lt_succ_cube (n : ℕ) : n < (n + 1) ^ 3 := by
  rw [pow_succ, pow_succ, pow_one]; nlinarith

/-- Exact integer floor cube root `⌊n^{1/3}⌋` (smallest `m` with `n < (m + 1)^3`). -/
def natCbrt (n : ℕ) : ℕ :=
  Nat.find (⟨n, lt_succ_cube n⟩ : ∃ m : ℕ, n < (m + 1) ^ 3)

lemma lt_succ_natCbrt_cube (n : ℕ) : n < (natCbrt n + 1) ^ 3 :=
  Nat.find_spec (⟨n, lt_succ_cube n⟩ : ∃ m : ℕ, n < (m + 1) ^ 3)

lemma natCbrt_cube_le (n : ℕ) : (natCbrt n) ^ 3 ≤ n := by
  by_cases h0 : natCbrt n = 0
  · rw [h0]; simp
  · have hlt : natCbrt n - 1 < natCbrt n := by omega
    have hnot : ¬ (n < ((natCbrt n - 1) + 1) ^ 3) :=
      Nat.find_min (⟨n, lt_succ_cube n⟩ : ∃ m : ℕ, n < (m + 1) ^ 3) hlt
    rw [show natCbrt n - 1 + 1 = natCbrt n by omega] at hnot
    omega

lemma natCbrt_le_of_lt_cube {n m : ℕ} (h : n < (m + 1) ^ 3) : natCbrt n ≤ m :=
  Nat.find_min' (⟨n, lt_succ_cube n⟩ : ∃ m : ℕ, n < (m + 1) ^ 3) h

lemma le_natCbrt_of_cube_le {n m : ℕ} (h : m ^ 3 ≤ n) : m ≤ natCbrt n := by
  by_contra hlt
  have h1 : natCbrt n + 1 ≤ m := by omega
  have h2 : (natCbrt n + 1) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 := lt_succ_natCbrt_cube n
  omega

lemma natCbrt_mul_four_le {N n : ℕ} (h : N < 4 * n) : natCbrt N ≤ 2 * natCbrt n + 1 := by
  apply natCbrt_le_of_lt_cube
  have hn := lt_succ_natCbrt_cube n
  have hcube : (2 * natCbrt n + 1 + 1) ^ 3 = 8 * (natCbrt n + 1) ^ 3 := by ring
  rw [hcube]; omega

lemma nat_log2_le_three_cbrt_add_three (N : ℕ) : Nat.log 2 N ≤ 3 * natCbrt N + 3 := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hpow : ∀ r : ℕ, (r + 1) ^ 3 ≤ 2 ^ (3 * r + 3) := by
      intro r
      induction r with
      | zero => norm_num
      | succ r ih =>
        have hstep : (r + 1 + 1) ^ 3 ≤ 8 * (r + 1) ^ 3 := by
          have : r + 1 + 1 ≤ 2 * (r + 1) := by omega
          calc (r + 1 + 1) ^ 3 ≤ (2 * (r + 1)) ^ 3 := Nat.pow_le_pow_left this 3
            _ = 8 * (r + 1) ^ 3 := by ring
        have h2 : 2 ^ (3 * (r + 1) + 3) = 8 * 2 ^ (3 * r + 3) := by
          rw [show 3 * (r + 1) + 3 = (3 * r + 3) + 3 by ring, pow_add]; ring
        rw [h2]; exact le_trans hstep (Nat.mul_le_mul_left 8 ih)
    have hlt : N < 2 ^ (3 * natCbrt N + 3) := lt_of_lt_of_le (lt_succ_natCbrt_cube N) (hpow (natCbrt N))
    exact le_of_lt (Nat.log_lt_of_lt_pow hN0 hlt)

/-- Elementary Euclidean identity `gcd (2^a - 1) (2^b - 1) = 2^(gcd a b) - 1`. -/
lemma gcd_two_pow_sub_one (a b : ℕ) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  suffices h : ∀ s a b : ℕ, a + b ≤ s → Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 by
    exact h (a + b) a b le_rfl
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp
  | succ s ih =>
    intro a b hab
    by_cases ha0 : a = 0
    · subst ha0; simp
    by_cases hb0 : b = 0
    · subst hb0; simp
    have hgcd_add_mul : ∀ x y k : ℕ, Nat.gcd (x + y * k) y = Nat.gcd x y := fun x y k => by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have h1 : Nat.gcd (x + y * k) y ∣ x + y * k := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd (x + y * k) y ∣ y * k := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) k
        exact (Nat.dvd_add_left h2).mp h1
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        exact dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) k)
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hsub_id : 2 ^ b - 1 = (2 ^ (b - a) - 1) + (2 ^ a - 1) * 2 ^ (b - a) := by
        have h1 : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow _ 2 (by norm_num)
        have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by norm_num)
        have h3 : 2 ^ a * 2 ^ (b - a) = 2 ^ b := by rw [← pow_add, show a + (b - a) = b by omega]
        zify [h1, h2, Nat.one_le_pow b 2 (by norm_num)]
        have h3Z : ((2 : ℤ) ^ a) * ((2 : ℤ) ^ (b - a)) = (2 : ℤ) ^ b := by exact_mod_cast h3
        linarith
      rw [Nat.gcd_comm (2 ^ a - 1), hsub_id, hgcd_add_mul, Nat.gcd_comm]
      have hrec := ih a (b - a) (by omega)
      have hgcd_eq : Nat.gcd a (b - a) = Nat.gcd a b := by
        conv_rhs => rw [show b = (b - a) + a * 1 by omega]
        rw [Nat.gcd_comm a ((b - a) + a * 1), hgcd_add_mul, Nat.gcd_comm]
      rw [hrec, hgcd_eq]
    · simp
    · have hsub_id : 2 ^ a - 1 = (2 ^ (a - b) - 1) + (2 ^ b - 1) * 2 ^ (a - b) := by
        have h1 : 1 ≤ 2 ^ (a - b) := Nat.one_le_pow _ 2 (by norm_num)
        have h2 : 1 ≤ 2 ^ b := Nat.one_le_pow _ 2 (by norm_num)
        have h3 : 2 ^ b * 2 ^ (a - b) = 2 ^ a := by rw [← pow_add, show b + (a - b) = a by omega]
        zify [h1, h2, Nat.one_le_pow a 2 (by norm_num)]
        have h3Z : ((2 : ℤ) ^ b) * ((2 : ℤ) ^ (a - b)) = (2 : ℤ) ^ a := by exact_mod_cast h3
        linarith
      rw [hsub_id, hgcd_add_mul]
      have hrec := ih (a - b) b (by omega)
      have hgcd_eq : Nat.gcd (a - b) b = Nat.gcd a b := by
        conv_rhs => rw [show a = (a - b) + b * 1 by omega]
        rw [hgcd_add_mul]
      rw [hrec, hgcd_eq]

/-- Surjectivity of `x ↦ x ^ e` on `(GaloisField 2 n)ˣ` whenever `Nat.Coprime e (2^n - 1)`. -/
lemma exists_pow_eq_of_coprime_galoisField {n e : ℕ} (hn0 : n ≠ 0)
    (hcop : Nat.Coprime e (2 ^ n - 1)) {α : GaloisField 2 n} (hα : α ≠ 0) :
    ∃ β : GaloisField 2 n, β ≠ 0 ∧ β ^ e = α := by
  classical
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  have hcardU : Fintype.card Kˣ = 2 ^ n - 1 := by
    rw [Fintype.card_units, hcardK]
  have hinj : Function.Injective (fun u : Kˣ => u ^ e) := by
    intro u v huv
    dsimp only at huv
    have h1 : (u * v⁻¹) ^ e = 1 := by rw [mul_pow, huv, inv_pow, mul_inv_cancel]
    have h2 : (u * v⁻¹) ^ (2 ^ n - 1) = 1 := by rw [← hcardU]; exact pow_card_eq_one
    have hd1 : orderOf (u * v⁻¹) ∣ e := orderOf_dvd_of_pow_eq_one h1
    have hd2 : orderOf (u * v⁻¹) ∣ 2 ^ n - 1 := orderOf_dvd_of_pow_eq_one h2
    have hd : orderOf (u * v⁻¹) ∣ Nat.gcd e (2 ^ n - 1) := Nat.dvd_gcd hd1 hd2
    rw [hcop.gcd_eq_one] at hd
    have hord1 : orderOf (u * v⁻¹) = 1 := Nat.dvd_one.mp hd
    have hmul1 : u * v⁻¹ = 1 := orderOf_eq_one_iff.mp hord1
    exact mul_inv_eq_one.mp hmul1
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.mp hinj) (Units.mk0 α hα)
  exact ⟨u.val, u.ne_zero, by simpa using congrArg Units.val hu⟩

/-- Downward-closed truncation of an `AndXorCircuit` dropping all gates outside `A` when every
gate `g ∉ A` has `C.Op g = 0`! Preserves exact evaluation, canonical gate depths, sinks, and
downward-closed structure! -/
lemma exists_truncate_downwardClosed {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (A : Finset (Fin s)) (hA : C.IsDownwardClosed A)
    (hOp : ∀ g : Fin s, g ∉ A → C.Op g = 0) :
    ∃ (C' : AndXorCircuit K A.card) (emb : Fin A.card ↪ Fin s),
      (∀ i : Fin A.card, emb i ∈ A) ∧
      (∀ g ∈ A, ∃ i : Fin A.card, emb i = g) ∧
      (∀ i : Fin A.card, C'.Lx i = C.Lx (emb i) ∧ C'.Rx i = C.Rx (emb i)) ∧
      (∀ i j : Fin A.card, C'.Lp i j = C.Lp (emb i) (emb j) ∧ C'.Rp i j = C.Rp (emb i) (emb j)) ∧
      (∀ x : K, C'.eval x = C.eval x) ∧
      (∀ i : Fin A.card, C'.gateDepth i = C.gateDepth (emb i)) ∧
      (∀ i : Fin A.card, C.IsSink (emb i) → C'.IsSink i) := by
  obtain ⟨e, he_topo, he_mem⟩ := C.exists_reindex_downwardClosed A hA
  let C1 : AndXorCircuit K s := C.reindex e he_topo
  have hcard : A.card ≤ s := le_trans (Finset.card_le_univ A) (by simp)
  let emb : Fin A.card ↪ Fin s :=
    ⟨fun i => e.symm (Fin.castLE hcard i),
     fun i j hij => Fin.ext (by
       have := congrArg Fin.val (e.symm.injective hij)
       simpa using this)⟩
  let C' : AndXorCircuit K A.card :=
    { Lx := fun i => C1.Lx (Fin.castLE hcard i)
      Lp := fun i j => C1.Lp (Fin.castLE hcard i) (Fin.castLE hcard j)
      Lc := fun i => C1.Lc (Fin.castLE hcard i)
      Rx := fun i => C1.Rx (Fin.castLE hcard i)
      Rp := fun i j => C1.Rp (Fin.castLE hcard i) (Fin.castLE hcard j)
      Rc := fun i => C1.Rc (Fin.castLE hcard i)
      Ox := C1.Ox
      Op := fun i => C1.Op (Fin.castLE hcard i)
      Oc := C1.Oc
      hLp := fun i j hij => C1.hLp (Fin.castLE hcard i) (Fin.castLE hcard j) hij
      hRp := fun i j hij => C1.hRp (Fin.castLE hcard i) (Fin.castLE hcard j) hij }
  have hemb_mem : ∀ i : Fin A.card, emb i ∈ A := fun i =>
    (he_mem (emb i)).mp (by
      change (e (e.symm (Fin.castLE hcard i))).val < A.card
      rw [e.apply_symm_apply]; exact i.isLt)
  have hemb_surj : ∀ g ∈ A, ∃ i : Fin A.card, emb i = g := fun g hg => by
    have hlt : (e g).val < A.card := (he_mem g).mpr hg
    refine ⟨⟨(e g).val, hlt⟩, ?_⟩
    change e.symm (Fin.castLE hcard ⟨(e g).val, hlt⟩) = g
    have hcast : Fin.castLE hcard ⟨(e g).val, hlt⟩ = e g := Fin.ext rfl
    rw [hcast, e.symm_apply_apply]
  -- Gate values agree for all `k < A.card`!
  have hgateNat : ∀ (x : K) (k : ℕ) (hk : k < A.card),
      C'.evalGateNat x k = C1.evalGateNat x k := by
    intro x k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rw [AndXorCircuit.evalGateNat, AndXorCircuit.evalGateNat,
        dif_pos hk, dif_pos (lt_of_lt_of_le hk hcard)]
      have hLsum : (∑ j : Fin A.card, if j.val < k then C'.Lp ⟨k, hk⟩ j * C'.evalGateNat x j.val else 0) =
          ∑ j : Fin s, if j.val < k then C1.Lp ⟨k, lt_of_lt_of_le hk hcard⟩ j * C1.evalGateNat x j.val else 0 := by
        have hfilt : (∑ j : Fin s, if j.val < k then C1.Lp ⟨k, lt_of_lt_of_le hk hcard⟩ j * C1.evalGateNat x j.val else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < A.card),
              if j.val < k then C1.Lp ⟨k, lt_of_lt_of_le hk hcard⟩ j * C1.evalGateNat x j.val else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjk : j.val < k
          · rw [if_pos (lt_trans hjk hk), if_pos hjk]
          · rw [if_neg hjk]; split_ifs <;> rfl
        rw [hfilt]
        refine Finset.sum_bij (fun (j : Fin A.card) _ => Fin.castLE hcard j)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => ?_)
        by_cases hjk : j.val < k
        · simp only [Fin.val_castLE, hjk, ↓reduceIte, ih j.val hjk j.isLt]; rfl
        · simp only [Fin.val_castLE, hjk, ↓reduceIte]
      have hRsum : (∑ j : Fin A.card, if j.val < k then C'.Rp ⟨k, hk⟩ j * C'.evalGateNat x j.val else 0) =
          ∑ j : Fin s, if j.val < k then C1.Rp ⟨k, lt_of_lt_of_le hk hcard⟩ j * C1.evalGateNat x j.val else 0 := by
        have hfilt : (∑ j : Fin s, if j.val < k then C1.Rp ⟨k, lt_of_lt_of_le hk hcard⟩ j * C1.evalGateNat x j.val else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < A.card),
              if j.val < k then C1.Rp ⟨k, lt_of_lt_of_le hk hcard⟩ j * C1.evalGateNat x j.val else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjk : j.val < k
          · rw [if_pos (lt_trans hjk hk), if_pos hjk]
          · rw [if_neg hjk]; split_ifs <;> rfl
        rw [hfilt]
        refine Finset.sum_bij (fun (j : Fin A.card) _ => Fin.castLE hcard j)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => ?_)
        by_cases hjk : j.val < k
        · simp only [Fin.val_castLE, hjk, ↓reduceIte, ih j.val hjk j.isLt]; rfl
        · simp only [Fin.val_castLE, hjk, ↓reduceIte]
      have hcast : Fin.castLE hcard ⟨k, hk⟩ = ⟨k, lt_of_lt_of_le hk hcard⟩ := rfl
      change (C1.Lx (Fin.castLE hcard ⟨k, hk⟩) x +
          (∑ j : Fin A.card, if j.val < k then C'.Lp ⟨k, hk⟩ j * C'.evalGateNat x j.val else 0) +
          C1.Lc (Fin.castLE hcard ⟨k, hk⟩)) *
          (C1.Rx (Fin.castLE hcard ⟨k, hk⟩) x +
          (∑ j : Fin A.card, if j.val < k then C'.Rp ⟨k, hk⟩ j * C'.evalGateNat x j.val else 0) +
          C1.Rc (Fin.castLE hcard ⟨k, hk⟩)) = _
      rw [hcast, hLsum, hRsum]
  have heval : ∀ x : K, C'.eval x = C.eval x := fun x => by
    rw [← C.reindex_eval e he_topo x]
    change C'.eval x = C1.eval x
    unfold AndXorCircuit.eval
    have hsum : (∑ i : Fin A.card, C'.Op i * C'.evalGate x i) =
        ∑ i : Fin s, C1.Op i * C1.evalGate x i := by
      have hfilt : (∑ i : Fin s, C1.Op i * C1.evalGate x i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val < A.card), C1.Op i * C1.evalGate x i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val < A.card
        · rw [if_pos hi]
        · rw [if_neg hi]
          have hnotA : e.symm i ∉ A := fun hm => hi (by simpa using (he_mem (e.symm i)).mpr hm)
          change C.Op (e.symm i) * C1.evalGate x i = 0
          rw [hOp _ hnotA, zero_mul]
      rw [hfilt]
      refine Finset.sum_bij (fun (i : Fin A.card) _ => Fin.castLE hcard i)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      change C1.Op (Fin.castLE hcard i) * C'.evalGateNat x i.val =
        C1.Op (Fin.castLE hcard i) * C1.evalGateNat x i.val
      rw [hgateNat x i.val i.isLt]
    change C1.Ox x + (∑ i : Fin A.card, C'.Op i * C'.evalGate x i) + C1.Oc = _
    rw [hsum]
  -- Gate depths agree identically!
  have hdepthNat : ∀ (k : ℕ) (hk : k < A.card),
      C'.gateDepthNat k = C1.gateDepthNat k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rw [AndXorCircuit.gateDepthNat, AndXorCircuit.gateDepthNat,
        dif_pos hk, dif_pos (lt_of_lt_of_le hk hcard)]
      dsimp only
      congr 1
      have hsup_eq :
          (Finset.univ : Finset (Fin A.card)).sup
            (fun j => if j.val < k ∧ (C'.Lp ⟨k, hk⟩ j ≠ 0 ∨ C'.Rp ⟨k, hk⟩ j ≠ 0) then C'.gateDepthNat j.val else 0) =
          (Finset.univ : Finset (Fin s)).sup
            (fun j => if j.val < k ∧ (C1.Lp ⟨k, lt_of_lt_of_le hk hcard⟩ j ≠ 0 ∨ C1.Rp ⟨k, lt_of_lt_of_le hk hcard⟩ j ≠ 0)
              then C1.gateDepthNat j.val else 0) := by
        apply le_antisymm
        · refine Finset.sup_le fun j _ => ?_
          have hle := Finset.le_sup (f := fun j : Fin s =>
            if j.val < k ∧ (C1.Lp ⟨k, lt_of_lt_of_le hk hcard⟩ j ≠ 0 ∨ C1.Rp ⟨k, lt_of_lt_of_le hk hcard⟩ j ≠ 0)
              then C1.gateDepthNat j.val else 0) (Finset.mem_univ (Fin.castLE hcard j))
          by_cases hcond : j.val < k ∧ (C'.Lp ⟨k, hk⟩ j ≠ 0 ∨ C'.Rp ⟨k, hk⟩ j ≠ 0)
          · rw [if_pos hcond, ih j.val hcond.1 j.isLt]
            have hcond1 : (Fin.castLE hcard j).val < k ∧
                (C1.Lp ⟨k, lt_of_lt_of_le hk hcard⟩ (Fin.castLE hcard j) ≠ 0 ∨
                 C1.Rp ⟨k, lt_of_lt_of_le hk hcard⟩ (Fin.castLE hcard j) ≠ 0) := hcond
            rw [if_pos hcond1] at hle
            exact hle
          · rw [if_neg hcond]; exact Nat.zero_le _
        · refine Finset.sup_le fun j _ => ?_
          by_cases hcond : j.val < k ∧ (C1.Lp ⟨k, lt_of_lt_of_le hk hcard⟩ j ≠ 0 ∨ C1.Rp ⟨k, lt_of_lt_of_le hk hcard⟩ j ≠ 0)
          · rw [if_pos hcond]
            let j' : Fin A.card := ⟨j.val, lt_trans hcond.1 hk⟩
            have hle := Finset.le_sup (f := fun j : Fin A.card =>
              if j.val < k ∧ (C'.Lp ⟨k, hk⟩ j ≠ 0 ∨ C'.Rp ⟨k, hk⟩ j ≠ 0) then C'.gateDepthNat j.val else 0)
              (Finset.mem_univ j')
            have hcond' : j'.val < k ∧ (C'.Lp ⟨k, hk⟩ j' ≠ 0 ∨ C'.Rp ⟨k, hk⟩ j' ≠ 0) := hcond
            rw [if_pos hcond', ih j'.val hcond'.1 j'.isLt] at hle
            exact hle
          · rw [if_neg hcond]; exact Nat.zero_le _
      exact hsup_eq
  have hdepth : ∀ i : Fin A.card, C'.gateDepth i = C.gateDepth (emb i) := fun i => by
    have h1 : C'.gateDepth i = C1.gateDepth (Fin.castLE hcard i) := hdepthNat i.val i.isLt
    rw [h1, C.reindex_gateDepth e he_topo (Fin.castLE hcard i)]; rfl
  have hsink : ∀ i : Fin A.card, C.IsSink (emb i) → C'.IsSink i := fun i hi j => by
    have h := hi (emb j)
    exact ⟨h.1, h.2⟩
  exact ⟨C', emb, hemb_mem, hemb_surj, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
    heval, hdepth, hsink⟩

/-! #### 2.3.2: Binary (`q = 2`) Krawtchouk Polynomials, Exact Christoffel–Darboux, & Finite-`N` MRRW1 -/

/-- Hamming weight of a binary vector `u : Fin N → F2`. -/
def binWt {N : ℕ} (u : Fin N → F2) : ℕ :=
  (Finset.univ.filter fun i : Fin N => u i ≠ 0).card

/-- Hamming distance between binary vectors `u, w : Fin N → F2`. -/
def binDist {N : ℕ} (u w : Fin N → F2) : ℕ := binWt (u + w)

lemma binWt_zero (N : ℕ) : binWt (0 : Fin N → F2) = 0 := by simp [binWt]

lemma binWt_le {N : ℕ} (u : Fin N → F2) : binWt u ≤ N := by
  calc binWt u ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
    _ = N := by simp

lemma binDist_self {N : ℕ} (u : Fin N → F2) : binDist u u = 0 := by
  have h0 : u + u = 0 := by funext i; exact f2_add_self (u i)
  rw [binDist, h0, binWt_zero]

/-- Binary additive character `χ_u(v) = (-1)^{⟨u, v⟩}` taking values in `{±1} ⊆ ℝ`. -/
def binChi {N : ℕ} (u v : Fin N → F2) : ℝ :=
  if (∑ i : Fin N, u i * v i) = 0 then 1 else -1

lemma binChi_zero_right {N : ℕ} (u : Fin N → F2) : binChi u 0 = 1 := by
  simp [binChi]

lemma binChi_add_right {N : ℕ} (u v₁ v₂ : Fin N → F2) :
    binChi u (v₁ + v₂) = binChi u v₁ * binChi u v₂ := by
  unfold binChi
  have hsum : (∑ i : Fin N, u i * (v₁ + v₂) i) =
      (∑ i : Fin N, u i * v₁ i) + (∑ i : Fin N, u i * v₂ i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_add]
  rw [hsum]
  rcases f2_eq_zero_or_one (∑ i : Fin N, u i * v₁ i) with h1 | h1 <;>
    rcases f2_eq_zero_or_one (∑ i : Fin N, u i * v₂ i) with h2 | h2 <;>
    simp [h1, h2]
  decide

lemma binChi_add_left {N : ℕ} (u₁ u₂ v : Fin N → F2) :
    binChi (u₁ + u₂) v = binChi u₁ v * binChi u₂ v := by
  unfold binChi
  have hsum : (∑ i : Fin N, (u₁ + u₂) i * v i) =
      (∑ i : Fin N, u₁ i * v i) + (∑ i : Fin N, u₂ i * v i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
  rw [hsum]
  rcases f2_eq_zero_or_one (∑ i : Fin N, u₁ i * v i) with h1 | h1 <;>
    rcases f2_eq_zero_or_one (∑ i : Fin N, u₂ i * v i) with h2 | h2 <;>
    simp [h1, h2]
  decide

lemma binChi_single {N : ℕ} (u : Fin N → F2) (i : Fin N) :
    binChi u (Pi.single i 1) = if u i = 0 then 1 else -1 := by
  unfold binChi
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Binary Hamming weight shell `{v : Fin N → F2 | binWt v = k}`. -/
def binWeightShell (N k : ℕ) : Finset (Fin N → F2) :=
  Finset.univ.filter fun v : Fin N → F2 => binWt v = k

/-- Binary Krawtchouk weight `w_k = C(N, k) ∈ ℝ`. -/
def binKrawW (N k : ℕ) : ℝ := (N.choose k : ℝ)

lemma binKrawW_pos {N k : ℕ} (hk : k ≤ N) : 0 < binKrawW N k :=
  Nat.cast_pos.mpr (Nat.choose_pos hk)

lemma binKrawW_ne_zero {N k : ℕ} (hk : k ≤ N) : binKrawW N k ≠ 0 := ne_of_gt (binKrawW_pos hk)

lemma binKrawW_succ {N k : ℕ} (hk : k < N) :
    ((k + 1 : ℕ) : ℝ) * binKrawW N (k + 1) = ((N : ℝ) - (k : ℝ)) * binKrawW N k := by
  unfold binKrawW
  have hch : N.choose (k + 1) * (k + 1) = N.choose k * (N - k) := by
    have := Nat.choose_succ_right_eq N k; linarith
  have hchR : (N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (N.choose k : ℝ) * ((N : ℝ) - (k : ℝ)) := by
    have h1 : ((N.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((N.choose k * (N - k) : ℕ) : ℝ) := by
      exact_mod_cast hch
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hk)] at h1
  linarith

lemma binKrawW_mono {N r m : ℕ} (hrm : r ≤ m) (hm : 2 * m ≤ N) : binKrawW N r ≤ binKrawW N m := by
  induction m, hrm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hkr ih =>
    have hkN : k < N := by omega
    have hs := binKrawW_succ hkN
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) - (k : ℝ) := by
      have : k + 1 ≤ N - k := by omega
      have hR : ((k + 1 : ℕ) : ℝ) ≤ ((N - k : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (le_of_lt hkN)] at hR
    have hwpos : 0 < binKrawW N k := binKrawW_pos (by omega)
    exact le_trans (ih (by omega)) (by nlinarith)

lemma card_binWeightShell (N k : ℕ) : (binWeightShell N k).card = N.choose k := by
  classical
  have hbij : (binWeightShell N k).card = ((Finset.univ : Finset (Fin N)).powersetCard k).card := by
    refine Finset.card_bij (fun (v : Fin N → F2) _ => Finset.univ.filter fun i : Fin N => v i ≠ 0)
      ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ hEq
      funext i
      have hiff : v₁ i ≠ 0 ↔ v₂ i ≠ 0 := by
        have h1 : i ∈ Finset.univ.filter (fun j : Fin N => v₁ j ≠ 0) ↔
            i ∈ Finset.univ.filter (fun j : Fin N => v₂ j ≠ 0) := by rw [hEq]
        simpa using h1
      rcases f2_eq_zero_or_one (v₁ i) with h1 | h1 <;> rcases f2_eq_zero_or_one (v₂ i) with h2 | h2
      · rw [h1, h2]
      · exfalso; exact (hiff.mpr (by rw [h2]; decide)) h1
      · exfalso; exact (hiff.mp (by rw [h1]; decide)) h2
      · rw [h1, h2]
    · intro S hS
      refine ⟨fun i => if i ∈ S then 1 else 0, ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun i : Fin N => (if i ∈ S then (1 : F2) else 0) ≠ 0) = S := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S <;> simp [hi]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold binWt; rw [hfilt]; exact (Finset.mem_powersetCard.mp hS).2⟩
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ S <;> simp [hi]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Binary Krawtchouk character sum `∑_{wt(v)=k} (-1)^{⟨u, v⟩}`. -/
def binCharSum (N k : ℕ) (u : Fin N → F2) : ℝ :=
  ∑ v ∈ binWeightShell N k, binChi u v

lemma binCharSum_zero (N : ℕ) (u : Fin N → F2) : binCharSum N 0 u = 1 := by
  unfold binCharSum
  have hshell : binWeightShell N 0 = {0} := by
    ext v; simp only [binWeightShell, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, binWt, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_not]
    exact ⟨fun h => funext fun i => h trivial, fun h => by subst h; intro i _; rfl⟩
  rw [hshell, Finset.sum_singleton, binChi_zero_right]

lemma binCharSum_one (N : ℕ) (u : Fin N → F2) :
    binCharSum N 1 u = (N : ℝ) - 2 * (binWt u : ℝ) := by
  unfold binCharSum
  have hbij : (∑ v ∈ binWeightShell N 1, binChi u v) = ∑ i : Fin N, binChi u (Pi.single i 1) := by
    refine Finset.sum_bij (fun (i : Fin N) _ => (Pi.single i (1 : F2) : Fin N → F2))
      ?_ ?_ ?_ (fun _ _ => rfl) |>.symm
    · intro i _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hfilt : (Finset.univ.filter fun j : Fin N => (Pi.single i (1 : F2) : Fin N → F2) j ≠ 0) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      unfold binWt; rw [hfilt, Finset.card_singleton]
    · intro i₁ _ i₂ _ hEq
      by_contra hne
      have := congrFun hEq i₁
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      exact one_ne_zero this
    · intro v hv
      have hcard1 : (Finset.univ.filter fun i : Fin N => v i ≠ 0).card = 1 := (Finset.mem_filter.mp hv).2
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
      refine ⟨i₀, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hji : j = i₀
      · subst hji
        have hmem : j ∈ Finset.univ.filter (fun i : Fin N => v i ≠ 0) := by rw [hi₀]; exact Finset.mem_singleton_self j
        have hne0 : v j ≠ 0 := (Finset.mem_filter.mp hmem).2
        rcases f2_eq_zero_or_one (v j) with h0 | h1
        · exact absurd h0 hne0
        · rw [h1, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hji]
        by_contra hvj
        have hmem : j ∈ Finset.univ.filter (fun i : Fin N => v i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hvj h.symm⟩
        rw [hi₀, Finset.mem_singleton] at hmem
        exact hji hmem
  rw [hbij]
  simp_rw [binChi_single]
  have hterm : ∀ i : Fin N, (if u i = 0 then (1 : ℝ) else -1) = 1 - 2 * (if u i ≠ 0 then (1 : ℝ) else 0) := fun i => by
    by_cases h : u i = 0 <;> simp [h]; norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
  unfold binWt; ring

lemma binCharSum_recurrence (N k : ℕ) (hk1 : 1 ≤ k) (_hkN : k < N) (u : Fin N → F2) :
    ((k + 1 : ℕ) : ℝ) * binCharSum N (k + 1) u =
      ((N : ℝ) - 2 * (binWt u : ℝ)) * binCharSum N k u -
      ((N : ℝ) - ((k - 1 : ℕ) : ℝ)) * binCharSum N (k - 1) u := by
  classical
  -- Evaluate `S := ∑_{v ∈ shell k} ∑_{i : Fin N} binChi u (v + e_i)` two ways!
  have hlhs : (∑ v ∈ binWeightShell N k, ∑ i : Fin N, binChi u (v + Pi.single i 1)) =
      ((N : ℝ) - 2 * (binWt u : ℝ)) * binCharSum N k u := by
    have h1 : ∀ v : Fin N → F2, (∑ i : Fin N, binChi u (v + Pi.single i 1)) =
        binChi u v * ((N : ℝ) - 2 * (binWt u : ℝ)) := fun v => by
      simp_rw [binChi_add_right, ← Finset.mul_sum]
      congr 1
      have hterm : ∀ i : Fin N, binChi u (Pi.single i 1) = 1 - 2 * (if u i ≠ 0 then (1 : ℝ) else 0) := fun i => by
        rw [binChi_single]; by_cases h : u i = 0 <;> simp [h]; norm_num
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
      unfold binWt; ring
    simp_rw [h1, ← Finset.sum_mul]
    unfold binCharSum; ring
  -- Split by whether `v i = 0` (`wt(v + e_i) = k + 1`) or `v i ≠ 0` (`wt(v + e_i) = k - 1`)!
  have hwt_flip : ∀ (v : Fin N → F2) (i : Fin N),
      (v i = 0 → binWt (v + Pi.single i 1) = binWt v + 1) ∧
      (v i ≠ 0 → binWt (v + Pi.single i 1) + 1 = binWt v) := fun v i => by
    constructor
    · intro h0
      have hfilt : (Finset.univ.filter fun j : Fin N => (v + (Pi.single i (1 : F2) : Fin N → F2)) j ≠ 0) =
          insert i (Finset.univ.filter fun j : Fin N => v j ≠ 0) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Pi.add_apply]
        by_cases hji : j = i
        · subst hji; simp [h0]
        · simp [hji]
      unfold binWt; rw [hfilt, Finset.card_insert_of_notMem (by simp [h0])]
    · intro hne
      have h1 : v i = 1 := (f2_eq_zero_or_one (v i)).resolve_left hne
      have hfilt : (Finset.univ.filter fun j : Fin N => (v + (Pi.single i (1 : F2) : Fin N → F2)) j ≠ 0) =
          (Finset.univ.filter fun j : Fin N => v j ≠ 0).erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Pi.add_apply]
        by_cases hji : j = i
        · subst hji; simp [h1]; decide
        · simp [hji]
      unfold binWt; rw [hfilt]
      have hmem : i ∈ Finset.univ.filter (fun j : Fin N => v j ≠ 0) := by simp [hne]
      have := Finset.card_erase_add_one hmem
      omega
  have hsplit : (∑ v ∈ binWeightShell N k, ∑ i : Fin N, binChi u (v + Pi.single i 1)) =
      (∑ v ∈ binWeightShell N k, ∑ i : Fin N, if v i = 0 then binChi u (v + Pi.single i 1) else 0) +
      (∑ v ∈ binWeightShell N k, ∑ i : Fin N, if v i ≠ 0 then binChi u (v + Pi.single i 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by by_cases h : v i = 0 <;> simp [h]
  have hup : (∑ v ∈ binWeightShell N k, ∑ i : Fin N, if v i = 0 then binChi u (v + Pi.single i 1) else 0) =
      ((k + 1 : ℕ) : ℝ) * binCharSum N (k + 1) u := by
    -- Biject `{(v, i) | v ∈ shell k, v i = 0}` with `{(w, i) | w ∈ shell (k+1), w i ≠ 0}` via `(v, i) ↦ (v + e_i, i)`!
    let S1 : Finset ((Fin N → F2) × Fin N) :=
      (binWeightShell N k ×ˢ Finset.univ).filter fun p => p.1 p.2 = 0
    let S2 : Finset ((Fin N → F2) × Fin N) :=
      (binWeightShell N (k + 1) ×ˢ Finset.univ).filter fun p => p.1 p.2 ≠ 0
    have hL1 : (∑ v ∈ binWeightShell N k, ∑ i : Fin N, if v i = 0 then binChi u (v + Pi.single i 1) else 0) =
        ∑ p ∈ S1, binChi u (p.1 + Pi.single p.2 1) := by
      rw [Finset.sum_filter, Finset.sum_product]
    have hL2 : (∑ p ∈ S1, binChi u (p.1 + Pi.single p.2 1)) = ∑ p ∈ S2, binChi u p.1 := by
      refine Finset.sum_bij (fun p _ => (p.1 + Pi.single p.2 1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨v, i⟩ hp
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          binWeightShell] at hp ⊢
        refine ⟨⟨trivial, ?_⟩, by simp [hp.2]⟩
        rw [(hwt_flip v i).1 hp.2, hp.1.2]
      · rintro ⟨v₁, i₁⟩ _ ⟨v₂, i₂⟩ _ hEq
        have hi : i₁ = i₂ := congrArg Prod.snd hEq
        subst hi
        have hv : v₁ + Pi.single i₁ 1 = v₂ + Pi.single i₁ 1 := congrArg Prod.fst hEq
        refine Prod.ext (funext fun j => ?_) rfl
        have := congrFun hv j
        exact add_right_cancel this
      · rintro ⟨w, i⟩ hp
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          binWeightShell] at hp ⊢
        have hw1 : w i = 1 := (f2_eq_zero_or_one (w i)).resolve_left hp.2
        refine ⟨(w + Pi.single i 1, i), ⟨⟨trivial, ?_⟩, by simp [hw1]; decide⟩, Prod.ext (funext fun j => ?_) rfl⟩
        · dsimp only; have := (hwt_flip w i).2 hp.2; have := hp.1.2; omega
        · simp only [Pi.add_apply, add_assoc, f2_add_self, add_zero]
    have hL3 : (∑ p ∈ S2, binChi u p.1) = ((k + 1 : ℕ) : ℝ) * binCharSum N (k + 1) u := by
      rw [Finset.sum_filter, Finset.sum_product]
      have hinner : ∀ w ∈ binWeightShell N (k + 1),
          (∑ i : Fin N, if w i ≠ 0 then binChi u w else 0) = ((k + 1 : ℕ) : ℝ) * binChi u w := fun w hw => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hwt : (Finset.univ.filter fun i : Fin N => w i ≠ 0).card = k + 1 := (Finset.mem_filter.mp hw).2
        rw [hwt]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; rfl
    rw [hL1, hL2, hL3]
  have hdn : (∑ v ∈ binWeightShell N k, ∑ i : Fin N, if v i ≠ 0 then binChi u (v + Pi.single i 1) else 0) =
      ((N : ℝ) - ((k - 1 : ℕ) : ℝ)) * binCharSum N (k - 1) u := by
    let S1 : Finset ((Fin N → F2) × Fin N) :=
      (binWeightShell N k ×ˢ Finset.univ).filter fun p => p.1 p.2 ≠ 0
    let S2 : Finset ((Fin N → F2) × Fin N) :=
      (binWeightShell N (k - 1) ×ˢ Finset.univ).filter fun p => p.1 p.2 = 0
    have hL1 : (∑ v ∈ binWeightShell N k, ∑ i : Fin N, if v i ≠ 0 then binChi u (v + Pi.single i 1) else 0) =
        ∑ p ∈ S1, binChi u (p.1 + Pi.single p.2 1) := by
      rw [Finset.sum_filter, Finset.sum_product]
    have hL2 : (∑ p ∈ S1, binChi u (p.1 + Pi.single p.2 1)) = ∑ p ∈ S2, binChi u p.1 := by
      refine Finset.sum_bij (fun p _ => (p.1 + Pi.single p.2 1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨v, i⟩ hp
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          binWeightShell] at hp ⊢
        have hv1 : v i = 1 := (f2_eq_zero_or_one (v i)).resolve_left hp.2
        refine ⟨⟨trivial, ?_⟩, by simp [hv1]; decide⟩
        have := (hwt_flip v i).2 hp.2; have := hp.1.2; omega
      · rintro ⟨v₁, i₁⟩ _ ⟨v₂, i₂⟩ _ hEq
        have hi : i₁ = i₂ := congrArg Prod.snd hEq
        subst hi
        have hv : v₁ + Pi.single i₁ 1 = v₂ + Pi.single i₁ 1 := congrArg Prod.fst hEq
        refine Prod.ext (funext fun j => ?_) rfl
        exact add_right_cancel (congrFun hv j)
      · rintro ⟨w, i⟩ hp
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          binWeightShell] at hp ⊢
        refine ⟨(w + Pi.single i 1, i), ⟨⟨trivial, ?_⟩, by simp [hp.2]⟩, Prod.ext (funext fun j => ?_) rfl⟩
        · dsimp only; have := (hwt_flip w i).1 hp.2; have := hp.1.2; omega
        · simp only [Pi.add_apply, add_assoc, f2_add_self, add_zero]
    have hL3 : (∑ p ∈ S2, binChi u p.1) = ((N : ℝ) - ((k - 1 : ℕ) : ℝ)) * binCharSum N (k - 1) u := by
      rw [Finset.sum_filter, Finset.sum_product]
      have hinner : ∀ w ∈ binWeightShell N (k - 1),
          (∑ i : Fin N, if w i = 0 then binChi u w else 0) = ((N : ℝ) - ((k - 1 : ℕ) : ℝ)) * binChi u w := fun w hw => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hwt : (Finset.univ.filter fun i : Fin N => w i ≠ 0).card = k - 1 := (Finset.mem_filter.mp hw).2
        have hcomp : (Finset.univ.filter fun i : Fin N => w i = 0).card +
            (Finset.univ.filter fun i : Fin N => w i ≠ 0).card = N := by
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin N => w i = 0)
              (Finset.univ.filter fun i : Fin N => w i ≠ 0) :=
            Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hun : (Finset.univ.filter fun i : Fin N => w i = 0) ∪
              (Finset.univ.filter fun i : Fin N => w i ≠ 0) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact em _
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
        have h0c : (Finset.univ.filter fun i : Fin N => w i = 0).card = N - (k - 1) := by omega
        rw [h0c, Nat.cast_sub (by omega)]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; rfl
    rw [hL1, hL2, hL3]
  linarith

/-- Binary (`q = 2`) Krawtchouk polynomial `K_k(X; N, 2) ∈ ℝ[X]`. -/
noncomputable def binKrawPoly (N : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.C (N : ℝ) - Polynomial.C 2 * Polynomial.X
  | k + 2 =>
      Polynomial.C (((k + 2 : ℕ) : ℝ)⁻¹) *
        ((Polynomial.C (N : ℝ) - Polynomial.C 2 * Polynomial.X) * binKrawPoly N (k + 1) -
         Polynomial.C ((N : ℝ) - (k : ℝ)) * binKrawPoly N k)

/-- Value of the `k`-th binary Krawtchouk polynomial at `x : ℝ`. -/
noncomputable def binKrawVal (N k : ℕ) (x : ℝ) : ℝ := (binKrawPoly N k).eval x

lemma continuous_binKrawVal (N k : ℕ) : Continuous (binKrawVal N k) :=
  (binKrawPoly N k).continuous

lemma binKrawVal_zero_idx (N : ℕ) (x : ℝ) : binKrawVal N 0 x = 1 := by
  simp [binKrawVal, binKrawPoly]

lemma binKrawVal_one_idx (N : ℕ) (x : ℝ) : binKrawVal N 1 x = (N : ℝ) - 2 * x := by
  simp [binKrawVal, binKrawPoly]

lemma binKrawVal_rec (N k : ℕ) (x : ℝ) :
    ((k + 2 : ℕ) : ℝ) * binKrawVal N (k + 2) x =
      ((N : ℝ) - 2 * x) * binKrawVal N (k + 1) x - ((N : ℝ) - (k : ℝ)) * binKrawVal N k x := by
  unfold binKrawVal; rw [binKrawPoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

lemma binKrawVal_at_zero (N : ℕ) : ∀ k ≤ N, binKrawVal N k 0 = binKrawW N k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => simp [binKrawVal_zero_idx, binKrawW]
    | 1 => rw [binKrawVal_one_idx, mul_zero, sub_zero, binKrawW, Nat.choose_one_right]
    | k' + 2 =>
      have hrec := binKrawVal_rec N k' 0
      rw [ih (k' + 1) (by omega) (by omega), ih k' (by omega) (by omega), mul_zero, sub_zero] at hrec
      have hsucc1 := binKrawW_succ (N := N) (k := k') (by omega)
      have hsucc2 := binKrawW_succ (N := N) (k := k' + 1) (by omega)
      have hne : ((k' + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ hne
      rw [hrec, hsucc2]; push_cast at hsucc1 ⊢; linarith

lemma binKrawVal_eq_charSum (N : ℕ) (u : Fin N → F2) :
    ∀ k ≤ N, binKrawVal N k (binWt u : ℝ) = binCharSum N k u := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => rw [binKrawVal_zero_idx, binCharSum_zero]
    | 1 => rw [binKrawVal_one_idx, binCharSum_one]
    | k' + 2 =>
      have hrec := binKrawVal_rec N k' (binWt u : ℝ)
      have hcrec := binCharSum_recurrence N (k' + 1) (by omega) (by omega) u
      rw [ih (k' + 1) (by omega) (by omega), ih k' (by omega) (by omega)] at hrec
      have hne : ((k' + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ hne
      rw [hrec, hcrec]; simp only [Nat.add_sub_cancel]

/-- Exact Binary (`q = 2`) Christoffel–Darboux Identity! -/
lemma binChristoffel_darboux {N t : ℕ} (ht : t < N) (a x : ℝ) :
    (a - x) * ∑ j ∈ Finset.range (t + 1), binKrawVal N j a * binKrawVal N j x / binKrawW N j =
      ((t + 1 : ℕ) : ℝ) / (2 * binKrawW N t) *
        (binKrawVal N t a * binKrawVal N (t + 1) x - binKrawVal N (t + 1) a * binKrawVal N t x) := by
  induction t with
  | zero =>
    rw [Finset.sum_range_one, binKrawVal_zero_idx, binKrawVal_zero_idx,
      binKrawVal_one_idx, binKrawVal_one_idx]
    simp only [binKrawW, Nat.choose_zero_right, Nat.cast_one, Nat.zero_add]; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    have hrec_a := binKrawVal_rec N k a
    have hrec_x := binKrawVal_rec N k x
    have hwk_ne : binKrawW N k ≠ 0 := binKrawW_ne_zero (by omega)
    have hwk1_ne : binKrawW N (k + 1) ≠ 0 := binKrawW_ne_zero (by omega)
    have hsucc := binKrawW_succ (N := N) (k := k) (by omega)
    have hcross :
        2 * (a - x) * (binKrawVal N (k + 1) a * binKrawVal N (k + 1) x) =
        ((k + 2 : ℕ) : ℝ) * (binKrawVal N (k + 1) a * binKrawVal N (k + 2) x -
          binKrawVal N (k + 2) a * binKrawVal N (k + 1) x) -
        ((N : ℝ) - (k : ℝ)) * (binKrawVal N k a * binKrawVal N (k + 1) x -
          binKrawVal N (k + 1) a * binKrawVal N k x) := by
      linear_combination binKrawVal N (k + 1) x * hrec_a - binKrawVal N (k + 1) a * hrec_x
    field_simp [hwk_ne, hwk1_ne]
    linear_combination binKrawW N k * hcross +
      (binKrawVal N k a * binKrawVal N (k + 1) x - binKrawVal N (k + 1) a * binKrawVal N k x) * hsucc

lemma binDelsarte_pair_sum_ge {N i j : ℕ} (𝒞 : Finset (Fin N → F2))
    (hi : i ≤ N) (hj : j ≤ N) :
    (if i = j then binKrawW N i * (𝒞.card : ℝ) ^ 2 else 0) ≤
      ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, binKrawVal N i (binDist u w : ℝ) * binKrawVal N j (binDist u w : ℝ) := by
  have hrewrite :
      (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, binKrawVal N i (binDist u w : ℝ) * binKrawVal N j (binDist u w : ℝ)) =
      ∑ v₁ ∈ binWeightShell N i, ∑ v₂ ∈ binWeightShell N j, (∑ u ∈ 𝒞, binChi u (v₁ + v₂)) ^ 2 := by
    have hterm : ∀ u w : Fin N → F2,
        binKrawVal N i (binDist u w : ℝ) * binKrawVal N j (binDist u w : ℝ) =
        ∑ v₁ ∈ binWeightShell N i, ∑ v₂ ∈ binWeightShell N j,
          binChi u (v₁ + v₂) * binChi w (v₁ + v₂) := fun u w => by
      rw [binDist, binKrawVal_eq_charSum N (u + w) i hi, binKrawVal_eq_charSum N (u + w) j hj]
      unfold binCharSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [binChi_add_left, binChi_add_left, binChi_add_right, binChi_add_right]; ring
    simp_rw [hterm]
    calc ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, ∑ v₁ ∈ binWeightShell N i, ∑ v₂ ∈ binWeightShell N j,
            binChi u (v₁ + v₂) * binChi w (v₁ + v₂)
        = ∑ u ∈ 𝒞, ∑ v₁ ∈ binWeightShell N i, ∑ w ∈ 𝒞, ∑ v₂ ∈ binWeightShell N j,
            binChi u (v₁ + v₂) * binChi w (v₁ + v₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v₁ ∈ binWeightShell N i, ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, ∑ v₂ ∈ binWeightShell N j,
            binChi u (v₁ + v₂) * binChi w (v₁ + v₂) := Finset.sum_comm
      _ = ∑ v₁ ∈ binWeightShell N i, ∑ u ∈ 𝒞, ∑ v₂ ∈ binWeightShell N j, ∑ w ∈ 𝒞,
            binChi u (v₁ + v₂) * binChi w (v₁ + v₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v₁ ∈ binWeightShell N i, ∑ v₂ ∈ binWeightShell N j, ∑ u ∈ 𝒞, ∑ w ∈ 𝒞,
            binChi u (v₁ + v₂) * binChi w (v₁ + v₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v₁ ∈ binWeightShell N i, ∑ v₂ ∈ binWeightShell N j,
            (∑ u ∈ 𝒞, binChi u (v₁ + v₂)) ^ 2 := by
          refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hrewrite]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]
    have hdiag : ∀ v₁ ∈ binWeightShell N i,
        (𝒞.card : ℝ) ^ 2 ≤ ∑ v₂ ∈ binWeightShell N i, (∑ u ∈ 𝒞, binChi u (v₁ + v₂)) ^ 2 := fun v₁ hv₁ => by
      have hsingle := Finset.single_le_sum (f := fun v₂ => (∑ u ∈ 𝒞, binChi u (v₁ + v₂)) ^ 2)
        (fun _ _ => sq_nonneg _) hv₁
      have hv1_zero : v₁ + v₁ = 0 := by funext idx; exact f2_add_self (v₁ idx)
      rw [hv1_zero] at hsingle
      simpa [binChi_zero_right] using hsingle
    calc binKrawW N i * (𝒞.card : ℝ) ^ 2
        = ((binWeightShell N i).card : ℝ) * (𝒞.card : ℝ) ^ 2 := by rw [card_binWeightShell, binKrawW]
      _ = ∑ _v₁ ∈ binWeightShell N i, (𝒞.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v₁ ∈ binWeightShell N i, ∑ v₂ ∈ binWeightShell N i, (∑ u ∈ 𝒞, binChi u (v₁ + v₂)) ^ 2 :=
          Finset.sum_le_sum hdiag
  · rw [if_neg hij]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exact Binary Christoffel–Darboux Delsarte Bound: `|𝒞| ≤ (2 (N - t) / a) * w_t`. -/
lemma binDelsarte_cd_code_bound {N d t : ℕ} (𝒞 : Finset (Fin N → F2))
    (h𝒞 : 𝒞.Nonempty) (hdist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → d ≤ binDist u w)
    (ht : t < N) {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ (d : ℝ))
    (hpos : ∀ j ≤ t, 0 < binKrawVal N j a) (hneg : binKrawVal N (t + 1) a < 0)
    (hbal : binKrawVal N (t + 1) a / binKrawW N (t + 1) = -(binKrawVal N t a / binKrawW N t)) :
    (𝒞.card : ℝ) ≤ (2 * ((N : ℝ) - (t : ℝ)) / a) * binKrawW N t := by
  let P : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (t + 1), (binKrawVal N j a / binKrawW N j) * binKrawVal N j x
  let Q : ℝ → ℝ := fun x => binKrawVal N t a * binKrawVal N (t + 1) x + (-binKrawVal N (t + 1) a) * binKrawVal N t x
  have hlb : (-binKrawVal N t a * binKrawVal N (t + 1) a) * (𝒞.card : ℝ) ^ 2 ≤
      ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, P (binDist u w : ℝ) * Q (binDist u w : ℝ) := by
    let coeffA : ℕ → ℝ := fun j => binKrawVal N j a / binKrawW N j
    have ha_nn : ∀ j ∈ Finset.range (t + 1), 0 ≤ coeffA j := fun j hj =>
      le_of_lt (div_pos (hpos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (binKrawW_pos (by have := Finset.mem_range.mp hj; omega)))
    have hb1_nn : 0 ≤ binKrawVal N t a := le_of_lt (hpos t le_rfl)
    have hb2_nn : 0 ≤ -binKrawVal N (t + 1) a := by linarith
    have hexpand :
        (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, P (binDist u w : ℝ) * Q (binDist u w : ℝ)) =
        (∑ j ∈ Finset.range (t + 1), coeffA j * binKrawVal N t a *
          (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, binKrawVal N j (binDist u w : ℝ) * binKrawVal N (t + 1) (binDist u w : ℝ))) +
        (∑ j ∈ Finset.range (t + 1), coeffA j * (-binKrawVal N (t + 1) a) *
          (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, binKrawVal N j (binDist u w : ℝ) * binKrawVal N t (binDist u w : ℝ))) := by
      have hterm : ∀ u w : Fin N → F2,
          P (binDist u w : ℝ) * Q (binDist u w : ℝ) =
          (∑ j ∈ Finset.range (t + 1), coeffA j * binKrawVal N t a *
            (binKrawVal N j (binDist u w : ℝ) * binKrawVal N (t + 1) (binDist u w : ℝ))) +
          (∑ j ∈ Finset.range (t + 1), coeffA j * (-binKrawVal N (t + 1) a) *
            (binKrawVal N j (binDist u w : ℝ) * binKrawVal N t (binDist u w : ℝ))) := fun u w => by
        dsimp only [P, Q, coeffA]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · trans ∑ u ∈ 𝒞, ∑ j ∈ Finset.range (t + 1), ∑ w ∈ 𝒞,
            coeffA j * binKrawVal N t a * (binKrawVal N j (binDist u w : ℝ) * binKrawVal N (t + 1) (binDist u w : ℝ))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      · trans ∑ u ∈ 𝒞, ∑ j ∈ Finset.range (t + 1), ∑ w ∈ 𝒞,
            coeffA j * (-binKrawVal N (t + 1) a) * (binKrawVal N j (binDist u w : ℝ) * binKrawVal N t (binDist u w : ℝ))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hexpand]
    have hsum1 : 0 ≤ ∑ j ∈ Finset.range (t + 1), coeffA j * binKrawVal N t a *
        (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, binKrawVal N j (binDist u w : ℝ) * binKrawVal N (t + 1) (binDist u w : ℝ)) := by
      refine Finset.sum_nonneg fun j hj => ?_
      have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hge := binDelsarte_pair_sum_ge 𝒞 (i := j) (j := t + 1) (by omega) (by omega)
      rw [if_neg (by omega)] at hge
      exact mul_nonneg (mul_nonneg (ha_nn j hj) hb1_nn) hge
    have hsum2 : (-binKrawVal N t a * binKrawVal N (t + 1) a) * (𝒞.card : ℝ) ^ 2 ≤
        ∑ j ∈ Finset.range (t + 1), coeffA j * (-binKrawVal N (t + 1) a) *
          (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, binKrawVal N j (binDist u w : ℝ) * binKrawVal N t (binDist u w : ℝ)) := by
      have hsingle := Finset.single_le_sum
        (f := fun j => coeffA j * (-binKrawVal N (t + 1) a) *
          (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, binKrawVal N j (binDist u w : ℝ) * binKrawVal N t (binDist u w : ℝ)))
        (fun j hj => by
          have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hge := binDelsarte_pair_sum_ge 𝒞 (i := j) (j := t) (by omega) (by omega)
          have hnn : 0 ≤ ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, binKrawVal N j (binDist u w : ℝ) * binKrawVal N t (binDist u w : ℝ) := by
            by_cases hjt : j = t
            · rw [if_pos hjt] at hge
              exact le_trans (mul_nonneg (le_of_lt (binKrawW_pos (by omega))) (sq_nonneg _)) hge
            · rw [if_neg hjt] at hge; exact hge
          exact mul_nonneg (mul_nonneg (ha_nn j hj) hb2_nn) hnn)
        (Finset.mem_range.mpr (Nat.lt_succ_self t))
      have ht_ge := binDelsarte_pair_sum_ge 𝒞 (i := t) (j := t) (by omega) (by omega)
      rw [if_pos rfl] at ht_ge
      have hmul := mul_le_mul_of_nonneg_left ht_ge
        (mul_nonneg (ha_nn t (Finset.mem_range.mpr (Nat.lt_succ_self t))) hb2_nn)
      have hwt_ne : binKrawW N t ≠ 0 := binKrawW_ne_zero (by omega)
      have hsimp : coeffA t * (-binKrawVal N (t + 1) a) * (binKrawW N t * (𝒞.card : ℝ) ^ 2) =
          (-binKrawVal N t a * binKrawVal N (t + 1) a) * (𝒞.card : ℝ) ^ 2 := by
        dsimp only [coeffA]; field_simp [hwt_ne]
      linarith
    linarith
  have hPQ_nonpos : ∀ x : ℝ, a ≤ x → P x * Q x ≤ 0 := by
    intro x hax
    by_cases hEq : a = x
    · subst hEq; have hQa : Q a = 0 := by dsimp only [Q]; ring
      rw [hQa, mul_zero]
    · have hcd := binChristoffel_darboux ht a x
      have hPeq : (a - x) * P x = ((t + 1 : ℕ) : ℝ) / (2 * binKrawW N t) * Q x := by
        have hPsum : P x = ∑ j ∈ Finset.range (t + 1), binKrawVal N j a * binKrawVal N j x / binKrawW N j :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [hPsum, hcd]; dsimp only [Q]; ring
      have hax_neg : a - x < 0 := sub_neg.mpr (lt_of_le_of_ne hax hEq)
      have hP_formula : P x = ((t + 1 : ℕ) : ℝ) / (2 * binKrawW N t * (a - x)) * Q x := by
        have hne : a - x ≠ 0 := ne_of_lt hax_neg
        have hwt : binKrawW N t ≠ 0 := binKrawW_ne_zero (by omega)
        field_simp [hne, hwt] at hPeq ⊢; linarith
      rw [hP_formula]
      have hcoeff_neg : ((t + 1 : ℕ) : ℝ) / (2 * binKrawW N t * (a - x)) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (mul_nonpos_of_nonneg_of_nonpos (by linarith [binKrawW_pos (N := N) (k := t) (by omega)])
            (le_of_lt hax_neg))
      have : ((t + 1 : ℕ) : ℝ) / (2 * binKrawW N t * (a - x)) * Q x * Q x =
          ((t + 1 : ℕ) : ℝ) / (2 * binKrawW N t * (a - x)) * (Q x) ^ 2 := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg hcoeff_neg (sq_nonneg _)
  have hub : (∑ u ∈ 𝒞, ∑ w ∈ 𝒞, P (binDist u w : ℝ) * Q (binDist u w : ℝ)) ≤
      (𝒞.card : ℝ) * (P 0 * Q 0) := by
    have hinner : ∀ u ∈ 𝒞, (∑ w ∈ 𝒞, P (binDist u w : ℝ) * Q (binDist u w : ℝ)) ≤ P 0 * Q 0 := fun u hu => by
      rw [← Finset.add_sum_erase _ _ hu]
      have hdiag : P (binDist u u : ℝ) * Q (binDist u u : ℝ) = P 0 * Q 0 := by rw [binDist_self]; simp
      rw [hdiag]
      have hoff : ∑ w ∈ 𝒞.erase u, P (binDist u w : ℝ) * Q (binDist u w : ℝ) ≤ 0 :=
        Finset.sum_nonpos fun w hw => hPQ_nonpos _
          (le_trans ha_le (Nat.cast_le.mpr (hdist u hu w (Finset.mem_of_mem_erase hw)
            (Ne.symm (Finset.ne_of_mem_erase hw)))))
      linarith
    calc ∑ u ∈ 𝒞, ∑ w ∈ 𝒞, P (binDist u w : ℝ) * Q (binDist u w : ℝ)
        ≤ ∑ _u ∈ 𝒞, (P 0 * Q 0) := Finset.sum_le_sum hinner
      _ = (𝒞.card : ℝ) * (P 0 * Q 0) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Evaluate `P 0 * Q 0` using `hbal` and Christoffel–Darboux at `x = 0`!
  have hQ0 : Q 0 = 2 * binKrawVal N t a * binKrawW N (t + 1) := by
    dsimp only [Q]
    rw [binKrawVal_at_zero N (t + 1) (by omega), binKrawVal_at_zero N t (by omega)]
    have hwt : binKrawW N t ≠ 0 := binKrawW_ne_zero (by omega)
    have hwt1 : binKrawW N (t + 1) ≠ 0 := binKrawW_ne_zero (by omega)
    have hcross : binKrawVal N (t + 1) a * binKrawW N t = -(binKrawVal N t a * binKrawW N (t + 1)) := by
      field_simp [hwt, hwt1] at hbal; linarith
    linarith
  have haP0 : a * P 0 = ((t + 1 : ℕ) : ℝ) / (2 * binKrawW N t) * Q 0 := by
    have hcd := binChristoffel_darboux ht a 0
    have hPsum : P 0 = ∑ j ∈ Finset.range (t + 1), binKrawVal N j a * binKrawVal N j 0 / binKrawW N j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [sub_zero] at hcd; rw [hPsum, hcd]; dsimp only [Q]; ring
  have hcard_pos : (0 : ℝ) < (𝒞.card : ℝ) := Nat.cast_pos.mpr h𝒞.card_pos
  have hKt_pos : 0 < binKrawVal N t a := hpos t le_rfl
  have hscale_pos : 0 < (-binKrawVal N t a * binKrawVal N (t + 1) a) := by nlinarith
  have hcomb : (-binKrawVal N t a * binKrawVal N (t + 1) a) * (𝒞.card : ℝ) ≤ P 0 * Q 0 := by
    have : (-binKrawVal N t a * binKrawVal N (t + 1) a) * (𝒞.card : ℝ) * (𝒞.card : ℝ) ≤
        (P 0 * Q 0) * (𝒞.card : ℝ) := by linarith [sq (𝒞.card : ℝ)]
    exact le_of_mul_le_mul_right this hcard_pos
  have hP0Q0_eq : P 0 * Q 0 =
      (-binKrawVal N t a * binKrawVal N (t + 1) a) * ((2 * ((N : ℝ) - (t : ℝ)) / a) * binKrawW N t) := by
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hwt_ne : binKrawW N t ≠ 0 := binKrawW_ne_zero (by omega)
    have hwt1_ne : binKrawW N (t + 1) ≠ 0 := binKrawW_ne_zero (by omega)
    have hP0_eq : P 0 = ((t + 1 : ℕ) : ℝ) / (2 * binKrawW N t * a) * Q 0 := by
      field_simp [ha_ne, hwt_ne] at haP0 ⊢; linarith
    have hsucc := binKrawW_succ ht
    have hcross : binKrawVal N (t + 1) a * binKrawW N t = -(binKrawVal N t a * binKrawW N (t + 1)) := by
      field_simp [hwt_ne, hwt1_ne] at hbal; linarith
    rw [hP0_eq, hQ0]
    field_simp [ha_ne, hwt_ne]
    linear_combination binKrawW N (t + 1) * binKrawVal N t a * hsucc +
      binKrawW N t * ((N : ℝ) - (t : ℝ)) * hcross
  rw [hP0Q0_eq] at hcomb
  exact le_of_mul_le_mul_left hcomb hscale_pos

/-- Binary off-diagonal symmetric tridiagonal weight `c_j = ((N - j)/2) w_j = ((j+1)/2) w_{j+1}`. -/
noncomputable def binKrawC (N j : ℕ) : ℝ := ((N : ℝ) - (j : ℝ)) / 2 * binKrawW N j

lemma binKrawC_pos {N j : ℕ} (hj : j < N) : 0 < binKrawC N j := by
  unfold binKrawC
  have hsub : (0 : ℝ) < (N : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hj; linarith
  exact mul_pos (div_pos hsub (by norm_num)) (binKrawW_pos (by omega))

lemma binKrawC_eq_succ {N j : ℕ} (hj : j < N) :
    binKrawC N j = ((j + 1 : ℕ) : ℝ) / 2 * binKrawW N (j + 1) := by
  unfold binKrawC; linarith [binKrawW_succ hj]

/-- Binary shifted tridiagonal Jacobi quadratic form `Q_x(u) = u^T (T_m^{(2)} - x I) u`. -/
noncomputable def binJacobiQuad (N m : ℕ) (x : ℝ) (u : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range m, binKrawW N j * ((N : ℝ) / 2 - x) * (u j) ^ 2) -
  2 * ∑ j ∈ Finset.range (m - 1), binKrawC N j * u j * u (j + 1)

/-- Completing-the-square positivity for `binJacobiQuad`. -/
lemma binJacobiQuad_pos_of_all_pos {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    {x : ℝ} (hpos : ∀ j ≤ m, 0 < binKrawVal N j x)
    {u : ℕ → ℝ} (hunz : ∃ j < m, u j ≠ 0) :
    0 < binJacobiQuad N m x u := by
  let p : ℕ → ℝ := fun j => binKrawVal N j x / binKrawW N j
  have hp_pos : ∀ j ≤ m, 0 < p j := fun j hj => div_pos (hpos j hj) (binKrawW_pos (by omega))
  have hrec0 : binKrawW N 0 * ((N : ℝ) / 2 - x) * p 0 = binKrawC N 0 * p 1 := by
    dsimp only [p]
    rw [binKrawVal_zero_idx, binKrawVal_one_idx, binKrawC_eq_succ (by omega : 0 < N)]
    have hw1 : binKrawW N 1 ≠ 0 := binKrawW_ne_zero (by omega)
    have hw0 : binKrawW N 0 = 1 := by simp [binKrawW]
    rw [hw0]; field_simp [hw1]; ring
  have hrec_succ : ∀ j : ℕ, j + 1 < m →
      binKrawW N (j + 1) * ((N : ℝ) / 2 - x) * p (j + 1) =
        binKrawC N (j + 1) * p (j + 2) + binKrawC N j * p j := by
    intro j hj; dsimp only [p]
    have hrec := binKrawVal_rec N j x
    have hw0 : binKrawW N j ≠ 0 := binKrawW_ne_zero (by omega)
    have hw1 : binKrawW N (j + 1) ≠ 0 := binKrawW_ne_zero (by omega)
    have hw2 : binKrawW N (j + 2) ≠ 0 := binKrawW_ne_zero (by omega)
    rw [binKrawC_eq_succ (by omega : j + 1 < N)]
    unfold binKrawC; field_simp [hw0, hw1, hw2]; linarith
  have hsq_id :
      binJacobiQuad N m x u =
      binKrawC N (m - 1) * (p m / p (m - 1)) * (u (m - 1)) ^ 2 +
      ∑ j ∈ Finset.range (m - 1),
        binKrawC N j / (p j * p (j + 1)) * (p (j + 1) * u j - p j * u (j + 1)) ^ 2 := by
    unfold binJacobiQuad
    have hdiag_split :
        (∑ j ∈ Finset.range m, binKrawW N j * ((N : ℝ) / 2 - x) * (u j) ^ 2) =
        (∑ j ∈ Finset.range m, binKrawC N j * (p (j + 1) / p j) * (u j) ^ 2) +
        (∑ j ∈ Finset.range (m - 1), binKrawC N j * (p j / p (j + 1)) * (u (j + 1)) ^ 2) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Finset.sum_range_succ']
      conv_rhs => arg 1; rw [hm_eq, Finset.sum_range_succ']
      have h0_eq : binKrawW N 0 * ((N : ℝ) / 2 - x) * (u 0) ^ 2 =
          binKrawC N 0 * (p 1 / p 0) * (u 0) ^ 2 := by
        have hp0 : p 0 ≠ 0 := ne_of_gt (hp_pos 0 (by omega))
        field_simp [hp0]; nlinarith [hrec0]
      have hsucc_eq : ∀ j ∈ Finset.range (m - 1),
          binKrawW N (j + 1) * ((N : ℝ) / 2 - x) * (u (j + 1)) ^ 2 =
          binKrawC N (j + 1) * (p (j + 2) / p (j + 1)) * (u (j + 1)) ^ 2 +
          binKrawC N j * (p j / p (j + 1)) * (u (j + 1)) ^ 2 := fun j hj => by
        have hjlt : j + 1 < m := by have := Finset.mem_range.mp hj; omega
        have hp1 : p (j + 1) ≠ 0 := ne_of_gt (hp_pos (j + 1) (by omega))
        have hr := hrec_succ j hjlt
        field_simp [hp1]; nlinarith [hr]
      rw [h0_eq, Finset.sum_congr rfl hsucc_eq, Finset.sum_add_distrib]; ring
    rw [hdiag_split]
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => arg 1; arg 1; rw [hm_eq, Finset.sum_range_succ]
    have hcombine :
        (∑ j ∈ Finset.range (m - 1), binKrawC N j * (p (j + 1) / p j) * (u j) ^ 2) +
        (∑ j ∈ Finset.range (m - 1), binKrawC N j * (p j / p (j + 1)) * (u (j + 1)) ^ 2) -
        2 * (∑ j ∈ Finset.range (m - 1), binKrawC N j * u j * u (j + 1)) =
        ∑ j ∈ Finset.range (m - 1),
          binKrawC N j / (p j * p (j + 1)) * (p (j + 1) * u j - p j * u (j + 1)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < m - 1 := Finset.mem_range.mp hj
      have hpj : p j ≠ 0 := ne_of_gt (hp_pos j (by omega))
      have hpj1 : p (j + 1) ≠ 0 := ne_of_gt (hp_pos (j + 1) (by omega))
      field_simp [hpj, hpj1]; ring
    rw [← hm_eq]; linarith
  rw [hsq_id]
  have hterm_last_nn : 0 ≤ binKrawC N (m - 1) * (p m / p (m - 1)) * (u (m - 1)) ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt (binKrawC_pos (by omega)))
      (le_of_lt (div_pos (hp_pos m le_rfl) (hp_pos (m - 1) (by omega))))) (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (m - 1),
      binKrawC N j / (p j * p (j + 1)) * (p (j + 1) * u j - p j * u (j + 1)) ^ 2 :=
    Finset.sum_nonneg fun j hj => by
      have hjlt : j < m - 1 := Finset.mem_range.mp hj
      exact mul_nonneg (le_of_lt (div_pos (binKrawC_pos (by omega))
        (mul_pos (hp_pos j (by omega)) (hp_pos (j + 1) (by omega))))) (sq_nonneg _)
  refine lt_of_le_of_ne (add_nonneg hterm_last_nn hsum_nn) fun hzero => ?_
  have hzero' := hzero.symm
  have hlast0 : binKrawC N (m - 1) * (p m / p (m - 1)) * (u (m - 1)) ^ 2 = 0 := by linarith
  have hsum0 : (∑ j ∈ Finset.range (m - 1),
      binKrawC N j / (p j * p (j + 1)) * (p (j + 1) * u j - p j * u (j + 1)) ^ 2) = 0 := by linarith
  have hum1 : u (m - 1) = 0 := by
    have hcpos : 0 < binKrawC N (m - 1) * (p m / p (m - 1)) :=
      mul_pos (binKrawC_pos (by omega)) (div_pos (hp_pos m le_rfl) (hp_pos (m - 1) (by omega)))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hlast0).resolve_left (ne_of_gt hcpos))
  have hdiff0 : ∀ j < m - 1, p (j + 1) * u j - p j * u (j + 1) = 0 := fun j hj => by
    have heach := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => by
      have hilt : i < m - 1 := Finset.mem_range.mp hi
      exact mul_nonneg (le_of_lt (div_pos (binKrawC_pos (by omega))
        (mul_pos (hp_pos i (by omega)) (hp_pos (i + 1) (by omega))))) (sq_nonneg _)).mp hsum0 j
      (Finset.mem_range.mpr hj)
    have hcpos : 0 < binKrawC N j / (p j * p (j + 1)) :=
      div_pos (binKrawC_pos (by omega)) (mul_pos (hp_pos j (by omega)) (hp_pos (j + 1) (by omega)))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heach).resolve_left (ne_of_gt hcpos))
  have hall0 : ∀ d : ℕ, d < m → u (m - 1 - d) = 0 := by
    intro d; induction d with
    | zero => intro _; simpa using hum1
    | succ d ih =>
      intro hd; have hprev := ih (by omega)
      have hrel := hdiff0 (m - 1 - (d + 1)) (by omega)
      rw [show m - 1 - (d + 1) + 1 = m - 1 - d by omega, hprev, mul_zero, sub_zero] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left (ne_of_gt (hp_pos (m - 1 - d) (by omega)))
  rcases hunz with ⟨j, hjm, hune⟩
  exact hune ((show m - 1 - (m - 1 - j) = j by omega) ▸ hall0 (m - 1 - j) (by omega))

/-- Positivity of binary Krawtchouk polynomials on `[0, 1/2]` for all `3 * k ≤ N` (`N ≥ 3`). -/
lemma binKrawVal_pos_on_zero_half {N : ℕ} (hN : 3 ≤ N) {y : ℝ} (hy1 : y ≤ 1 / 2) :
    ∀ k : ℕ, 3 * k ≤ N → 0 < binKrawVal N k y := by
  let p : ℕ → ℝ := fun k => binKrawVal N k y / binKrawW N k
  have hstrong : ∀ k : ℕ, 3 * k ≤ N → 0 < p k ∧ (1 ≤ k → p (k - 1) ≤ 2 * p k) := by
    intro k
    induction k with
    | zero =>
      intro _; refine ⟨?_, fun h => by omega⟩
      dsimp only [p]; rw [binKrawVal_zero_idx]; exact div_pos one_pos (binKrawW_pos (Nat.zero_le N))
    | succ k ih =>
      intro hk
      cases k with
      | zero =>
        refine ⟨?_, fun _ => ?_⟩
        · dsimp only [p]; rw [binKrawVal_one_idx]
          have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          exact div_pos (by linarith) (binKrawW_pos (by omega))
        · dsimp only [p]; rw [Nat.sub_self, binKrawVal_zero_idx, binKrawVal_one_idx]
          have hw0 : binKrawW N 0 = 1 := by simp [binKrawW]
          have hw1 : binKrawW N 1 = (N : ℝ) := by simp [binKrawW]
          rw [hw0, hw1, div_one]
          have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          rw [← mul_div_assoc, le_div_iff₀ (by linarith : (0 : ℝ) < (N : ℝ))]; linarith
      | succ k' =>
        obtain ⟨hpk_pos, hratio⟩ := ih (by omega)
        have hratio' : p k' ≤ 2 * p (k' + 1) := hratio (by omega)
        have hrec_p :
            ((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) * p (k' + 2) =
            ((N : ℝ) - 2 * y) * p (k' + 1) - ((k' + 1 : ℕ) : ℝ) * p k' := by
          dsimp only [p]
          have hrec := binKrawVal_rec N k' y
          have hw0 : binKrawW N k' ≠ 0 := binKrawW_ne_zero (by omega)
          have hw1 : binKrawW N (k' + 1) ≠ 0 := binKrawW_ne_zero (by omega)
          have hw2 : binKrawW N (k' + 2) ≠ 0 := binKrawW_ne_zero (by omega)
          have hs1 := binKrawW_succ (N := N) (k := k') (by omega)
          have hs2 := binKrawW_succ (N := N) (k := k' + 1) (by omega)
          field_simp [hw0, hw1, hw2]
          have hgoal :
              (((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) * binKrawW N (k' + 1)) * binKrawVal N (k' + 2) y * binKrawW N k' =
              (((N : ℝ) - 2 * y) * binKrawVal N (k' + 1) y * binKrawW N k' -
                ((k' + 1 : ℕ) : ℝ) * binKrawW N (k' + 1) * binKrawVal N k' y) * binKrawW N (k' + 2) := by
            rw [← hs2, hs1]
            linear_combination binKrawW N (k' + 2) * binKrawW N k' * hrec
          nlinarith [hgoal]
        have hNk_pos : (0 : ℝ) < (N : ℝ) - ((k' + 1 : ℕ) : ℝ) := by
          have hlt : ((k' + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega); linarith
        have hcoeff_ge : (1 / 2 : ℝ) * ((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) ≤
            (N : ℝ) - 2 * y - 2 * ((k' + 1 : ℕ) : ℝ) := by
          have h3k : (3 : ℝ) * ((k' + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
          push_cast at h3k ⊢; linarith
        have hstep_ge : (1 / 2 : ℝ) * ((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) * p (k' + 1) ≤
            ((N : ℝ) - ((k' + 1 : ℕ) : ℝ)) * p (k' + 2) := by
          rw [hrec_p]
          have hk1_nn : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith [hratio', hcoeff_ge, hpk_pos]
        have hp2_ge : p (k' + 1) ≤ 2 * p (k' + 2) := by nlinarith [hstep_ge, hNk_pos]
        refine ⟨by linarith, fun _ => by simpa using hp2_ge⟩
  intro k hk
  have hpk := (hstrong k hk).1
  exact (div_pos_iff_of_pos_right (binKrawW_pos (by omega))).mp hpk

/-- **Master Finite-`N` Binary (`q = 2`) Delsarte–Christoffel–Darboux–Rayleigh Theorem:**
For ANY nonempty binary code `𝒞 : Finset (Fin N → F2)` of min distance `≥ d`, ANY `1 ≤ m` with
`3 * (m + 1) ≤ N`, and ANY nonzero `u` on `{0, ..., m - 1}` with `binJacobiQuad N m d u ≤ 0`:
  `(𝒞.card : ℝ) ≤ 4 * (N : ℝ) * binKrawW N m`! -/
theorem binary_code_mrrw1_finite_bound {N d m : ℕ}
    (𝒞 : Finset (Fin N → F2)) (h𝒞 : 𝒞.Nonempty)
    (hdist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → d ≤ binDist u w)
    (hm1 : 1 ≤ m) (hmN : 3 * (m + 1) ≤ N)
    {u : ℕ → ℝ} (hunz : ∃ j < m, u j ≠ 0) (hquad : binJacobiQuad N m (d : ℝ) u ≤ 0) :
    (𝒞.card : ℝ) ≤ 4 * (N : ℝ) * binKrawW N m := by
  classical
  have hex_r : ∃ r : ℕ, r ≤ m ∧ ∃ y ∈ Set.Icc (0 : ℝ) (d : ℝ), binKrawVal N r y ≤ 0 := by
    by_contra hall; push Not at hall
    have hgt := binJacobiQuad_pos_of_all_pos hm1 (by omega)
      (fun j hj => hall j hj (d : ℝ) ⟨Nat.cast_nonneg d, le_rfl⟩) hunz
    linarith
  let P_nat : ℕ → Prop := fun r => ∃ y ∈ Set.Icc (0 : ℝ) (d : ℝ), binKrawVal N r y ≤ 0
  have hexP : ∃ r : ℕ, P_nat r := by rcases hex_r with ⟨r, _, hr⟩; exact ⟨r, hr⟩
  let r := Nat.find hexP
  have hr_spec : P_nat r := Nat.find_spec hexP
  have hr_le_m : r ≤ m := by rcases hex_r with ⟨r₀, hr₀_le, hr₀_P⟩; exact le_trans (Nat.find_min' hexP hr₀_P) hr₀_le
  have hr_min : ∀ j < r, ∀ y ∈ Set.Icc (0 : ℝ) (d : ℝ), 0 < binKrawVal N j y := fun j hj y hy => by
    by_contra hle; push Not at hle; exact Nat.find_min hexP hj ⟨y, hy, hle⟩
  have hr_pos : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rcases hr_spec with ⟨y, _, hy⟩; rw [hr0, binKrawVal_zero_idx] at hy; linarith
  let S : Set ℝ := { y : ℝ | y ∈ Set.Icc (0 : ℝ) (d : ℝ) ∧ binKrawVal N r y ≤ 0 }
  have hS_ne : S.Nonempty := by rcases hr_spec with ⟨y, hy1, hy2⟩; exact ⟨y, hy1, hy2⟩
  have hS_bdd : BddBelow S := ⟨0, fun y hy => hy.1.1⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le (continuous_binKrawVal N r) continuous_const)
  let x_r : ℝ := sInf S
  have hxr_mem : x_r ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hxr_le_d : x_r ≤ (d : ℝ) := hxr_mem.1.2
  have hxr_nonneg : 0 ≤ x_r := hxr_mem.1.1
  have hxr_le0 : binKrawVal N r x_r ≤ 0 := hxr_mem.2
  have hxr_pos : 0 < x_r := by
    refine lt_of_le_of_ne hxr_nonneg fun h0 => ?_
    rw [← h0, binKrawVal_at_zero N r (by omega)] at hxr_le0
    linarith [binKrawW_pos (N := N) (k := r) (by omega)]
  have hxr_eq0 : binKrawVal N r x_r = 0 := by
    refine le_antisymm hxr_le0 ?_
    by_contra hlt; push Not at hlt
    have hopen : IsOpen { y : ℝ | binKrawVal N r y < 0 } := isOpen_lt (continuous_binKrawVal N r) continuous_const
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen x_r hlt
    let y := max 0 (x_r - ε / 2)
    have hy_lt : y < x_r := max_lt hxr_pos (by linarith)
    have hy_dist : dist y x_r < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : x_r - ε / 2 ≤ y := le_max_right _ _; linarith
    have hy_mem : y ∈ S := ⟨⟨le_max_left _ _, le_trans (le_of_lt hy_lt) hxr_le_d⟩, le_of_lt (hball hy_dist)⟩
    linarith [csInf_le hS_bdd hy_mem]
  have hKr_pos_lt : ∀ y : ℝ, 0 ≤ y → y < x_r → 0 < binKrawVal N r y := fun y hy0 hy_lt => by
    by_contra hle; push Not at hle
    linarith [csInf_le hS_bdd (⟨⟨hy0, le_trans (le_of_lt hy_lt) hxr_le_d⟩, hle⟩ : y ∈ S)]
  have hKr1_neg : binKrawVal N (r + 1) x_r < 0 := by
    have hrec := binKrawVal_rec N (r - 1) x_r
    rw [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega, hxr_eq0, mul_zero, zero_sub] at hrec
    have hprev_pos : 0 < binKrawVal N (r - 1) x_r := hr_min (r - 1) (by omega) x_r ⟨hxr_nonneg, hxr_le_d⟩
    have hN_gt : (0 : ℝ) < (N : ℝ) - ((r - 1 : ℕ) : ℝ) := by
      have : ((r - 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega); linarith
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  let H : ℝ → ℝ := fun y => binKrawVal N (r + 1) y / binKrawW N (r + 1) + binKrawVal N r y / binKrawW N r
  have hH_cont : ContinuousOn H (Set.Icc 0 x_r) :=
    (((continuous_binKrawVal N (r + 1)).div_const _).add ((continuous_binKrawVal N r).div_const _)).continuousOn
  have hH0 : H 0 = 2 := by
    dsimp only [H]
    rw [binKrawVal_at_zero N (r + 1) (by omega), binKrawVal_at_zero N r (by omega),
      div_self (binKrawW_ne_zero (by omega)), div_self (binKrawW_ne_zero (by omega))]; norm_num
  have hHxr : H x_r < 0 := by
    dsimp only [H]; rw [hxr_eq0, zero_div, add_zero]
    exact div_neg_of_neg_of_pos hKr1_neg (binKrawW_pos (by omega))
  obtain ⟨a, ⟨ha0, ha_le_xr⟩, hHa⟩ :=
    intermediate_value_Icc' (le_of_lt hxr_pos) hH_cont ⟨le_of_lt hHxr, by linarith⟩
  have ha_lt_xr : a < x_r := lt_of_le_of_ne ha_le_xr fun hEq => by rw [hEq] at hHa; linarith
  have ha_gt_half : (1 / 2 : ℝ) < a := by
    by_contra hle; push Not at hle
    have hp1 := binKrawVal_pos_on_zero_half (N := N) (by omega) hle (r + 1) (by omega)
    have hp0 := binKrawVal_pos_on_zero_half (N := N) (by omega) hle r (by omega)
    have hHpos : 0 < H a := add_pos (div_pos hp1 (binKrawW_pos (by omega))) (div_pos hp0 (binKrawW_pos (by omega)))
    linarith
  have hbal : binKrawVal N (r + 1) a / binKrawW N (r + 1) = -(binKrawVal N r a / binKrawW N r) := by
    dsimp only [H] at hHa; linarith
  have hpos_a : ∀ j ≤ r, 0 < binKrawVal N j a := fun j hj => by
    by_cases hjr : j = r
    · subst hjr; exact hKr_pos_lt a ha0 ha_lt_xr
    · exact hr_min j (by omega) a ⟨ha0, le_trans ha_le_xr hxr_le_d⟩
  have hneg_a : binKrawVal N (r + 1) a < 0 := by
    have hdiv_neg : binKrawVal N (r + 1) a / binKrawW N (r + 1) < 0 := by
      rw [hbal]; exact neg_lt_zero.mpr (div_pos (hpos_a r le_rfl) (binKrawW_pos (by omega)))
    exact (div_neg_iff.mp hdiv_neg).resolve_left (fun h => by linarith [binKrawW_pos (N := N) (k := r + 1) (by omega)]) |>.1
  have hcd_lb := binDelsarte_cd_code_bound 𝒞 h𝒞 hdist (by omega) (by linarith)
    (le_trans ha_le_xr hxr_le_d) hpos_a hneg_a hbal
  have hratio_le : 2 * ((N : ℝ) - (r : ℝ)) / a ≤ 4 * (N : ℝ) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < a)]
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  calc (𝒞.card : ℝ) ≤ (2 * ((N : ℝ) - (r : ℝ)) / a) * binKrawW N r := hcd_lb
    _ ≤ (4 * (N : ℝ)) * binKrawW N r := mul_le_mul_of_nonneg_right hratio_le (le_of_lt (binKrawW_pos (by omega)))
    _ ≤ (4 * (N : ℝ)) * binKrawW N m := mul_le_mul_of_nonneg_left (binKrawW_mono hr_le_m (by omega)) (by positivity)

/-! #### 2.3.3: Triangle-Window Rayleigh (`O(n^{1/3})`, ZERO Trig!) for Binary & 4-ary Jacobi Forms -/

/-- Exact triangular window weights `[1, 2, ..., M, M - 1, ..., 1]` of length `2*M - 1`. -/
def triW (M r : ℕ) : ℝ := ((min (r + 1) (2 * M - 1 - r) : ℕ) : ℝ)

lemma triW_nonneg (M r : ℕ) : 0 ≤ triW M r := Nat.cast_nonneg _

lemma triW_sum_sq_eq (M : ℕ) (hM : 1 ≤ M) :
    3 * (∑ r ∈ Finset.range (2 * M - 1), (triW M r) ^ 2) =
      (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) := by
  -- Split `range (2*M - 1)` into `[0, M - 1]` and `[M, 2*M - 2]`, proving by induction on `M`!
  have hsum_sq : ∀ k : ℕ, 6 * (∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ 2) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hsplit : (∑ r ∈ Finset.range (2 * M - 1), (triW M r) ^ 2) =
      (∑ r ∈ Finset.range M, ((r + 1 : ℕ) : ℝ) ^ 2) +
      (∑ r ∈ Finset.range (M - 1), ((r + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : (∑ r ∈ Finset.range (2 * M - 1), (triW M r) ^ 2) =
        (∑ r ∈ Finset.range M, (triW M r) ^ 2) +
        (∑ r ∈ Finset.Ico M (2 * M - 1), (triW M r) ^ 2) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 => by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
      congr 1; ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [h1]; congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r < M := Finset.mem_range.mp hr
      unfold triW; rw [min_eq_left (by omega)]
    · refine Finset.sum_bij (fun r _ => 2 * M - 2 - r)
        (fun r hr => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega))
        (fun r₁ hr₁ r₂ hr₂ h => by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
        (fun k hk => ⟨2 * M - 2 - k, Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hk; omega),
          by rw [Finset.mem_range] at hk; omega⟩)
        (fun r hr => ?_)
      rw [Finset.mem_Ico] at hr; unfold triW
      rw [min_eq_right (by omega), show 2 * M - 2 - r + 1 = 2 * M - 1 - r by omega]
  rw [hsplit]
  have hs1 := hsum_sq M
  have hs2 := hsum_sq (M - 1)
  have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
  rw [hMsub] at hs2
  linarith

lemma triW_inner_eq (M : ℕ) (hM : 1 ≤ M) :
    (∑ r ∈ Finset.range (2 * M - 2), triW M r * triW M (r + 1)) =
      (∑ r ∈ Finset.range (2 * M - 1), (triW M r) ^ 2) - (M : ℝ) := by
  have hdiff_sq : ∀ r ∈ Finset.range (2 * M - 2), (triW M r - triW M (r + 1)) ^ 2 = 1 := by
    intro r hr
    have hlt : r < 2 * M - 2 := Finset.mem_range.mp hr
    unfold triW
    by_cases h1 : r + 1 < M
    · rw [min_eq_left (by omega), min_eq_left (by omega)]; push_cast; ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      have hsub : 2 * M - 1 - r = (2 * M - 1 - (r + 1)) + 1 := by omega
      rw [hsub]; push_cast; ring
  have hsum_diff : (∑ r ∈ Finset.range (2 * M - 2), (triW M r - triW M (r + 1)) ^ 2) =
      2 * (M : ℝ) - 2 := by
    rw [Finset.sum_congr rfl hdiff_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 2 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat]
  have hexp :
      (∑ r ∈ Finset.range (2 * M - 2), (triW M r - triW M (r + 1)) ^ 2) =
      (∑ r ∈ Finset.range (2 * M - 2), (triW M r) ^ 2) +
      (∑ r ∈ Finset.range (2 * M - 2), (triW M (r + 1)) ^ 2) -
      2 * (∑ r ∈ Finset.range (2 * M - 2), triW M r * triW M (r + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have h0 : (triW M 0) ^ 2 = 1 := by unfold triW; rw [min_eq_left (by omega)]; norm_num
  have hlast : (triW M (2 * M - 2)) ^ 2 = 1 := by
    unfold triW; rw [min_eq_right (by omega), show 2 * M - 1 - (2 * M - 2) = 1 by omega]; norm_num
  have hS1 : (∑ r ∈ Finset.range (2 * M - 1), (triW M r) ^ 2) =
      (∑ r ∈ Finset.range (2 * M - 2), (triW M r) ^ 2) + 1 := by
    rw [show 2 * M - 1 = (2 * M - 2) + 1 by omega, Finset.sum_range_succ, hlast]
  have hS2 : (∑ r ∈ Finset.range (2 * M - 1), (triW M r) ^ 2) =
      (∑ r ∈ Finset.range (2 * M - 2), (triW M (r + 1)) ^ 2) + 1 := by
    rw [show 2 * M - 1 = (2 * M - 2) + 1 by omega, Finset.sum_range_succ', h0]
  linarith

/-- Triangle-window Rayleigh bound for `binJacobiQuad` (`O(n^{1/3})` error, zero trig!). -/
lemma tri_window_binJacobiQuad_le {N m : ℕ} (hN : 729 ≤ N) (h2m : 2 * m ≤ N)
    (h17 : N ≤ 17 * m) (x : ℝ) :
    let M := natCbrt N + 1
    let L := 2 * M - 1
    let u : ℕ → ℝ := fun j =>
      if m - L ≤ j ∧ j < m then triW M (j - (m - L)) / Real.sqrt (binKrawW N j) else 0
    (∃ j < m, u j ≠ 0) ∧
    binJacobiQuad N m x u ≤
      (∑ r ∈ Finset.range L, (triW M r) ^ 2) *
        ((N : ℝ) / 2 - Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ))) - x + 9 * (M : ℝ)) := by
  intro M L u
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hr9 : 9 ≤ natCbrt N := le_natCbrt_of_cube_le (by omega)
  have hLm : L ≤ m := by
    have hcube := natCbrt_cube_le N
    rw [pow_succ, pow_succ, pow_one] at hcube
    have h81 : 81 * natCbrt N ≤ N := by nlinarith
    have h17L : 17 * L ≤ N := by dsimp only [L, M]; omega
    omega
  have hm1 : 1 ≤ m := by omega
  have hL1 : 1 ≤ L := by dsimp only [L, M]; omega
  refine ⟨⟨m - 1, by omega, ?_⟩, ?_⟩
  · dsimp only [u]; rw [if_pos ⟨by omega, by omega⟩]
    have hpos_w : 0 < triW M (m - 1 - (m - L)) := by
      unfold triW
      rw [show m - 1 - (m - L) = 2 * M - 2 by dsimp only [L]; omega,
        min_eq_right (by omega), show 2 * M - 1 - (2 * M - 2) = 1 by omega]
      norm_num
    exact div_ne_zero (ne_of_gt hpos_w) (ne_of_gt (Real.sqrt_pos.mpr (binKrawW_pos (by omega))))
  · set S := ∑ r ∈ Finset.range L, (triW M r) ^ 2
    have h3S : 3 * S = (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) := triW_sum_sq_eq M hM1
    have hS_pos : 0 < S := by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1; nlinarith
    unfold binJacobiQuad
    -- 1. Exact diagonal sum = `S * (N / 2 - x)`!
    have hdiag : (∑ j ∈ Finset.range m, binKrawW N j * ((N : ℝ) / 2 - x) * (u j) ^ 2) =
        S * ((N : ℝ) / 2 - x) := by
      have hfilt : (∑ j ∈ Finset.range m, binKrawW N j * ((N : ℝ) / 2 - x) * (u j) ^ 2) =
          ∑ j ∈ Finset.Ico (m - L) m, ((triW M (j - (m - L))) ^ 2) * ((N : ℝ) / 2 - x) := by
        rw [← Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
          dsimp only [u]; rw [if_pos ⟨h1, h2⟩, div_pow, Real.sq_sqrt (le_of_lt (binKrawW_pos (by omega)))]
          have hwne : binKrawW N j ≠ 0 := binKrawW_ne_zero (by omega)
          field_simp [hwne]
        · intro j hj hnot
          have hlt : j < m - L := by
            have := Finset.mem_range.mp hj
            by_contra hge; exact hnot (Finset.mem_Ico.mpr ⟨by omega, this⟩)
          dsimp only [u]; rw [if_neg (by omega)]; simp
      rw [hfilt, ← Finset.sum_mul]
      congr 1
      refine Finset.sum_bij (fun j _ => j - (m - L))
        (fun j hj => Finset.mem_range.mpr (by rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by rcases Finset.mem_Ico.mp hj₁ with ⟨_, _⟩; rcases Finset.mem_Ico.mp hj₂ with ⟨_, _⟩; omega)
        (fun r hr => ⟨m - L + r, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩, by omega⟩)
        (fun _ _ => rfl)
    -- 2. Off-diagonal lower bound = `(S - M) * √((m - L)(N - m))`!
    have hoff : (S - (M : ℝ)) * Real.sqrt (((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ))) ≤
        2 * ∑ j ∈ Finset.range (m - 1), binKrawC N j * u j * u (j + 1) := by
      have hterm : ∀ j ∈ Finset.Ico (m - L) (m - 1),
          (triW M (j - (m - L)) * triW M (j - (m - L) + 1)) *
            (Real.sqrt (((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ))) / 2) ≤
          binKrawC N j * u j * u (j + 1) := fun j hj => by
        rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
        dsimp only [u]
        rw [if_pos ⟨h1, by omega⟩, if_pos ⟨by omega, by omega⟩,
          show j + 1 - (m - L) = j - (m - L) + 1 by omega]
        have hc_eq : binKrawC N j / (Real.sqrt (binKrawW N j) * Real.sqrt (binKrawW N (j + 1))) =
            Real.sqrt (((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 2 := by
          have hw0 : 0 < binKrawW N j := binKrawW_pos (by omega)
          have hw1 : 0 < binKrawW N (j + 1) := binKrawW_pos (by omega)
          have hc_pos : 0 < binKrawC N j := binKrawC_pos (by omega)
          have hlhs_nn : 0 ≤ binKrawC N j / (Real.sqrt (binKrawW N j) * Real.sqrt (binKrawW N (j + 1))) := by positivity
          have hrhs_nn : 0 ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 2 := by positivity
          have hrad_nn : 0 ≤ ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ)) := by
            have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
            have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
          have hsq : (binKrawC N j / (Real.sqrt (binKrawW N j) * Real.sqrt (binKrawW N (j + 1)))) ^ 2 =
              (Real.sqrt (((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 2) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hw0), Real.sq_sqrt (le_of_lt hw1),
              div_pow, Real.sq_sqrt hrad_nn]
            have h1c : binKrawC N j = ((N : ℝ) - (j : ℝ)) / 2 * binKrawW N j := rfl
            have h2c := binKrawC_eq_succ (N := N) (j := j) (by omega)
            have hw0_ne := ne_of_gt hw0; have hw1_ne := ne_of_gt hw1
            calc (binKrawC N j) ^ 2 / (binKrawW N j * binKrawW N (j + 1))
                = (binKrawC N j * binKrawC N j) / (binKrawW N j * binKrawW N (j + 1)) := by ring
              _ = ((((N : ℝ) - (j : ℝ)) / 2 * binKrawW N j) * (((j + 1 : ℕ) : ℝ) / 2 * binKrawW N (j + 1))) /
                    (binKrawW N j * binKrawW N (j + 1)) := by rw [← h1c, ← h2c]
              _ = ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ)) / 2 ^ 2 := by field_simp [hw0_ne, hw1_ne]
          nlinarith [sq_nonneg (binKrawC N j / (Real.sqrt (binKrawW N j) * Real.sqrt (binKrawW N (j + 1))) -
            Real.sqrt (((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 2)]
        have hrew : binKrawC N j * (triW M (j - (m - L)) / Real.sqrt (binKrawW N j)) *
            (triW M (j - (m - L) + 1) / Real.sqrt (binKrawW N (j + 1))) =
            (triW M (j - (m - L)) * triW M (j - (m - L) + 1)) *
              (binKrawC N j / (Real.sqrt (binKrawW N j) * Real.sqrt (binKrawW N (j + 1)))) := by ring
        rw [hrew, hc_eq]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num))
          (mul_nonneg (triW_nonneg _ _) (triW_nonneg _ _))
        have h_1 : (m : ℝ) - (L : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          have : ((m - L : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          rwa [Nat.cast_sub hLm] at this
        have h_2 : (N : ℝ) - (m : ℝ) ≤ (N : ℝ) - (j : ℝ) := by
          have : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); linarith
        have hml_nn : (0 : ℝ) ≤ (m : ℝ) - (L : ℝ) := by
          have : (L : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hLm; linarith
        have hNm_nn : (0 : ℝ) ≤ (N : ℝ) - (m : ℝ) := by
          have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega); linarith
        nlinarith
      have hsum_eq : (∑ j ∈ Finset.range (m - 1), binKrawC N j * u j * u (j + 1)) =
          ∑ j ∈ Finset.Ico (m - L) (m - 1), binKrawC N j * u j * u (j + 1) := by
        symm
        refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
        intro j hj hnot
        have hlt : j < m - L := by
          have := Finset.mem_range.mp hj
          by_contra hge; exact hnot (Finset.mem_Ico.mpr ⟨by omega, this⟩)
        dsimp only [u]; rw [if_neg (by omega)]; simp
      rw [hsum_eq]
      have hge := Finset.sum_le_sum hterm
      rw [← Finset.sum_mul] at hge
      have hP_eq : (∑ j ∈ Finset.Ico (m - L) (m - 1), triW M (j - (m - L)) * triW M (j - (m - L) + 1)) =
          S - (M : ℝ) := by
        rw [← triW_inner_eq M hM1]
        refine Finset.sum_bij (fun j _ => j - (m - L))
          (fun j hj => Finset.mem_range.mpr (by rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩; dsimp only [L] at *; omega))
          (fun j₁ hj₁ j₂ hj₂ h => by rcases Finset.mem_Ico.mp hj₁ with ⟨_, _⟩; rcases Finset.mem_Ico.mp hj₂ with ⟨_, _⟩; omega)
          (fun r hr => ⟨m - L + r, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hr; dsimp only [L] at *; omega⟩, by omega⟩)
          (fun _ _ => rfl)
      rw [hP_eq] at hge; linarith
    -- 3. Drop `√((m - L)(N - m)) ≥ √(m(N - m)) - 4 * L` (using `N ≤ 17 * m` ⇒ `(N - m)/m ≤ 16`)!
    set A : ℝ := (m : ℝ) * ((N : ℝ) - (m : ℝ))
    set B : ℝ := (L : ℝ) * ((N : ℝ) - (m : ℝ))
    have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega); linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hA_pos : 0 < A := mul_pos hm_pos hNm_pos
    have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg L) (le_of_lt hNm_pos)
    have hBA : B ≤ A := by
      have : (L : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hLm; dsimp only [A, B]; nlinarith
    have hsqrt_drop : Real.sqrt A - 4 * (L : ℝ) ≤ Real.sqrt (((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ))) := by
      rw [show ((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ)) = A - B by dsimp only [A, B]; ring]
      have h1 := sqrt_sub_ge_sub_div_sqrt hA_pos hB0 hBA
      have hB_div : B / Real.sqrt A ≤ 4 * (L : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hA_pos)]
        have hsq : B ^ 2 ≤ (4 * (L : ℝ)) ^ 2 * A := by
          have h17R : (N : ℝ) ≤ 17 * (m : ℝ) := by exact_mod_cast h17
          have hNm16 : (N : ℝ) - (m : ℝ) ≤ 16 * (m : ℝ) := by linarith
          dsimp only [A, B]; nlinarith [sq_nonneg (L : ℝ), sq_nonneg ((N : ℝ) - (m : ℝ))]
        have h4_nn : 0 ≤ 4 * (L : ℝ) * Real.sqrt A := by positivity
        have hsq2 : (4 * (L : ℝ) * Real.sqrt A) ^ 2 = (4 * (L : ℝ)) ^ 2 * A := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hA_pos)]
        nlinarith [sq_nonneg (4 * (L : ℝ) * Real.sqrt A - B)]
      linarith
    have hsqrtA_le : Real.sqrt A ≤ (N : ℝ) / 2 := by
      have hA_le : A ≤ ((N : ℝ) / 2) ^ 2 := by dsimp only [A]; nlinarith [sq_nonneg ((N : ℝ) - 2 * (m : ℝ))]
      calc Real.sqrt A ≤ Real.sqrt (((N : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hA_le
        _ = (N : ℝ) / 2 := Real.sqrt_sq (by positivity)
    have hSM_nn : 0 ≤ S - (M : ℝ) := by
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith
    have hL_le_2M : (L : ℝ) ≤ 2 * (M : ℝ) := by
      have : L ≤ 2 * M := by dsimp only [L]; omega
      exact_mod_cast this
    have hMN_le_2MS : (M : ℝ) * ((N : ℝ) / 2) ≤ (M : ℝ) * S := by
      have hN_lt_M3 : (N : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast le_of_lt (lt_succ_natCbrt_cube N)
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith [sq_nonneg (M : ℝ)]
    have hoff2 := le_trans (mul_le_mul_of_nonneg_left hsqrt_drop hSM_nn) hoff
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith

/-- Triangle-window Rayleigh bound for quaternary `jacobiQuad` (`O(n^{1/3})` error, zero trig!). -/
lemma tri_window_quatJacobiQuad_le {N m : ℕ} (hN : 729 ≤ N) (h2m : 2 * m ≤ N)
    (h17 : N ≤ 17 * m) (x : ℝ) :
    let M := natCbrt N + 1
    let L := 2 * M - 1
    let u : ℕ → ℝ := fun j =>
      if m - L ≤ j ∧ j < m then triW M (j - (m - L)) / Real.sqrt (krawW N j) else 0
    (∃ j < m, u j ≠ 0) ∧
    jacobiQuad N m x u ≤
      (∑ r ∈ Finset.range L, (triW M r) ^ 2) *
        ((3 * (N : ℝ) - 2 * (m : ℝ) - 2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ)))) / 4 -
          x + 9 * (M : ℝ)) := by
  intro M L u
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hr9 : 9 ≤ natCbrt N := le_natCbrt_of_cube_le (by omega)
  have hLm : L ≤ m := by
    have hcube := natCbrt_cube_le N
    rw [pow_succ, pow_succ, pow_one] at hcube
    have h81 : 81 * natCbrt N ≤ N := by nlinarith
    have h17L : 17 * L ≤ N := by dsimp only [L, M]; omega
    omega
  have hm1 : 1 ≤ m := by omega
  refine ⟨⟨m - 1, by omega, ?_⟩, ?_⟩
  · dsimp only [u]; rw [if_pos ⟨by omega, by omega⟩]
    have hpos_w : 0 < triW M (m - 1 - (m - L)) := by
      unfold triW
      rw [show m - 1 - (m - L) = 2 * M - 2 by dsimp only [L]; omega,
        min_eq_right (by omega), show 2 * M - 1 - (2 * M - 2) = 1 by omega]
      norm_num
    exact div_ne_zero (ne_of_gt hpos_w) (ne_of_gt (Real.sqrt_pos.mpr (krawW_pos (by omega))))
  · set S := ∑ r ∈ Finset.range L, (triW M r) ^ 2
    have h3S : 3 * S = (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) := triW_sum_sq_eq M hM1
    have hS_pos : 0 < S := by have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1; nlinarith
    unfold jacobiQuad
    -- 1. Diagonal upper bound `≤ S * ((3N - 2m + 2L)/4 - x)`!
    have hdiag : (∑ j ∈ Finset.range m, krawW N j * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) * (u j) ^ 2) ≤
        S * ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) := by
      have hterm : ∀ j ∈ Finset.range m,
          krawW N j * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) * (u j) ^ 2 ≤
          if m - L ≤ j then (triW M (j - (m - L))) ^ 2 * ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) else 0 := by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        by_cases hjL : m - L ≤ j
        · rw [if_pos hjL]; dsimp only [u]
          rw [if_pos ⟨hjL, hjm⟩, div_pow, Real.sq_sqrt (le_of_lt (krawW_pos (by omega)))]
          have hwne : krawW N j ≠ 0 := krawW_ne_zero (by omega)
          have hrew : krawW N j * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) *
              ((triW M (j - (m - L))) ^ 2 / krawW N j) =
              (triW M (j - (m - L))) ^ 2 * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) := by field_simp [hwne]
          rw [hrew]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hsub : (m : ℝ) - (L : ℝ) ≤ (j : ℝ) := by
            have : ((m - L : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hjL; rwa [Nat.cast_sub hLm] at this
          linarith
        · rw [if_neg hjL]; dsimp only [u]; rw [if_neg (by omega)]; simp
      calc ∑ j ∈ Finset.range m, krawW N j * ((3 * (N : ℝ) - 2 * (j : ℝ)) / 4 - x) * (u j) ^ 2
          ≤ ∑ j ∈ Finset.range m, if m - L ≤ j then
              (triW M (j - (m - L))) ^ 2 * ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) else 0 :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.Ico (m - L) m, (triW M (j - (m - L))) ^ 2) *
              ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) := by
            rw [← Finset.sum_filter, ← Finset.sum_mul]
            congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        _ = S * ((3 * (N : ℝ) - 2 * (m : ℝ) + 2 * (L : ℝ)) / 4 - x) := by
            congr 1
            refine Finset.sum_bij (fun j _ => j - (m - L))
              (fun j hj => Finset.mem_range.mpr (by rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩; omega))
              (fun j₁ hj₁ j₂ hj₂ h => by rcases Finset.mem_Ico.mp hj₁ with ⟨_, _⟩; rcases Finset.mem_Ico.mp hj₂ with ⟨_, _⟩; omega)
              (fun r hr => ⟨m - L + r, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩, by omega⟩)
              (fun _ _ => rfl)
    -- 2. Off-diagonal lower bound `≥ ((S - M) / 2) * √(3 (m - L)(N - m))`!
    have hoff : ((S - (M : ℝ)) / 2) * Real.sqrt (3 * ((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ))) ≤
        2 * ∑ j ∈ Finset.range (m - 1), krawC N j * u j * u (j + 1) := by
      have hterm : ∀ j ∈ Finset.Ico (m - L) (m - 1),
          (triW M (j - (m - L)) * triW M (j - (m - L) + 1)) *
            (Real.sqrt (3 * ((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ))) / 4) ≤
          krawC N j * u j * u (j + 1) := fun j hj => by
        rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
        dsimp only [u]
        rw [if_pos ⟨h1, by omega⟩, if_pos ⟨by omega, by omega⟩,
          show j + 1 - (m - L) = j - (m - L) + 1 by omega]
        have hc_eq : krawC N j / (Real.sqrt (krawW N j) * Real.sqrt (krawW N (j + 1))) =
            Real.sqrt (3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 4 := by
          have hw0 : 0 < krawW N j := krawW_pos (by omega)
          have hw1 : 0 < krawW N (j + 1) := krawW_pos (by omega)
          have hc_pos : 0 < krawC N j := krawC_pos (by omega)
          have hlhs_nn : 0 ≤ krawC N j / (Real.sqrt (krawW N j) * Real.sqrt (krawW N (j + 1))) := by positivity
          have hrhs_nn : 0 ≤ Real.sqrt (3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 4 := by positivity
          have hrad_nn : 0 ≤ 3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ)) := by
            have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
            have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
          have hsq : (krawC N j / (Real.sqrt (krawW N j) * Real.sqrt (krawW N (j + 1)))) ^ 2 =
              (Real.sqrt (3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 4) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hw0), Real.sq_sqrt (le_of_lt hw1),
              div_pow, Real.sq_sqrt hrad_nn]
            have h1c : krawC N j = 3 * ((N : ℝ) - (j : ℝ)) / 4 * krawW N j := rfl
            have h2c := krawC_eq_succ (N := N) (j := j) (by omega)
            have hw0_ne := ne_of_gt hw0; have hw1_ne := ne_of_gt hw1
            calc (krawC N j) ^ 2 / (krawW N j * krawW N (j + 1))
                = (krawC N j * krawC N j) / (krawW N j * krawW N (j + 1)) := by ring
              _ = ((3 * ((N : ℝ) - (j : ℝ)) / 4 * krawW N j) * (((j + 1 : ℕ) : ℝ) / 4 * krawW N (j + 1))) /
                    (krawW N j * krawW N (j + 1)) := by rw [← h1c, ← h2c]
              _ = 3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ)) / 4 ^ 2 := by field_simp [hw0_ne, hw1_ne]
          nlinarith [sq_nonneg (krawC N j / (Real.sqrt (krawW N j) * Real.sqrt (krawW N (j + 1))) -
            Real.sqrt (3 * ((j + 1 : ℕ) : ℝ) * ((N : ℝ) - (j : ℝ))) / 4)]
        have hrew : krawC N j * (triW M (j - (m - L)) / Real.sqrt (krawW N j)) *
            (triW M (j - (m - L) + 1) / Real.sqrt (krawW N (j + 1))) =
            (triW M (j - (m - L)) * triW M (j - (m - L) + 1)) *
              (krawC N j / (Real.sqrt (krawW N j) * Real.sqrt (krawW N (j + 1)))) := by ring
        rw [hrew, hc_eq]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num))
          (mul_nonneg (triW_nonneg _ _) (triW_nonneg _ _))
        have h_1 : (m : ℝ) - (L : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          have : ((m - L : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          rwa [Nat.cast_sub hLm] at this
        have h_2 : (N : ℝ) - (m : ℝ) ≤ (N : ℝ) - (j : ℝ) := by
          have : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega); linarith
        have hml_nn : (0 : ℝ) ≤ (m : ℝ) - (L : ℝ) := by
          have : (L : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hLm; linarith
        have hNm_nn : (0 : ℝ) ≤ (N : ℝ) - (m : ℝ) := by
          have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega); linarith
        nlinarith
      have hsum_eq : (∑ j ∈ Finset.range (m - 1), krawC N j * u j * u (j + 1)) =
          ∑ j ∈ Finset.Ico (m - L) (m - 1), krawC N j * u j * u (j + 1) := by
        symm
        refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
        intro j hj hnot
        have hlt : j < m - L := by
          have := Finset.mem_range.mp hj
          by_contra hge; exact hnot (Finset.mem_Ico.mpr ⟨by omega, this⟩)
        dsimp only [u]; rw [if_neg (by omega)]; simp
      rw [hsum_eq]
      have hge := Finset.sum_le_sum hterm
      rw [← Finset.sum_mul] at hge
      have hP_eq : (∑ j ∈ Finset.Ico (m - L) (m - 1), triW M (j - (m - L)) * triW M (j - (m - L) + 1)) =
          S - (M : ℝ) := by
        rw [← triW_inner_eq M hM1]
        refine Finset.sum_bij (fun j _ => j - (m - L))
          (fun j hj => Finset.mem_range.mpr (by rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩; dsimp only [L] at *; omega))
          (fun j₁ hj₁ j₂ hj₂ h => by rcases Finset.mem_Ico.mp hj₁ with ⟨_, _⟩; rcases Finset.mem_Ico.mp hj₂ with ⟨_, _⟩; omega)
          (fun r hr => ⟨m - L + r, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hr; dsimp only [L] at *; omega⟩, by omega⟩)
          (fun _ _ => rfl)
      rw [hP_eq] at hge; linarith
    -- 3. Drop `√(3(m - L)(N - m)) ≥ √(3 m (N - m)) - 7 * L`!
    set A : ℝ := 3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))
    set B : ℝ := 3 * (L : ℝ) * ((N : ℝ) - (m : ℝ))
    have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega); linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    have hBA : B ≤ A := by
      have : (L : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hLm; dsimp only [A, B]; nlinarith
    have hsqrt_drop : Real.sqrt A - 7 * (L : ℝ) ≤ Real.sqrt (3 * ((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ))) := by
      rw [show 3 * ((m : ℝ) - (L : ℝ)) * ((N : ℝ) - (m : ℝ)) = A - B by dsimp only [A, B]; ring]
      have h1 := sqrt_sub_ge_sub_div_sqrt hA_pos hB0 hBA
      have hB_div : B / Real.sqrt A ≤ 7 * (L : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hA_pos)]
        have hsq : B ^ 2 ≤ (7 * (L : ℝ)) ^ 2 * A := by
          have h17R : (N : ℝ) ≤ 17 * (m : ℝ) := by exact_mod_cast h17
          have h3Nm : 3 * ((N : ℝ) - (m : ℝ)) ≤ 49 * (m : ℝ) := by linarith
          dsimp only [A, B]; nlinarith [sq_nonneg (L : ℝ), sq_nonneg ((N : ℝ) - (m : ℝ))]
        have h7_nn : 0 ≤ 7 * (L : ℝ) * Real.sqrt A := by positivity
        have hsq2 : (7 * (L : ℝ) * Real.sqrt A) ^ 2 = (7 * (L : ℝ)) ^ 2 * A := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hA_pos)]
        nlinarith [sq_nonneg (7 * (L : ℝ) * Real.sqrt A - B)]
      linarith
    have hsqrtA_le : Real.sqrt A ≤ (N : ℝ) := by
      have hA_le : A ≤ (N : ℝ) ^ 2 := by dsimp only [A]; nlinarith [sq_nonneg ((N : ℝ) - 2 * (m : ℝ))]
      calc Real.sqrt A ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hA_le
        _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
    have hSM_nn : 0 ≤ (S - (M : ℝ)) / 2 := by
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have hMS : (M : ℝ) ≤ S := by nlinarith
      linarith
    have hL_le_2M : (L : ℝ) ≤ 2 * (M : ℝ) := by
      have : L ≤ 2 * M := by dsimp only [L]; omega
      exact_mod_cast this
    have hMN_le_2MS : (M : ℝ) * ((N : ℝ) / 2) ≤ (M : ℝ) * S := by
      have hN_lt_M3 : (N : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast le_of_lt (lt_succ_natCbrt_cube N)
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith [sq_nonneg (M : ℝ)]
    have hoff2 := le_trans (mul_le_mul_of_nonneg_left hsqrt_drop hSM_nn) hoff
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith

/-! #### 2.3.4: Generic Rational Chernoff + MRRW1 `O(n^{1/3})` Wrappers & Pre-Verified Certificates -/

/-- Generic Binary (`q = 2`) Rational Chernoff + MRRW1 `O(n^{1/3})` engine:
given `(a, b, p, q, numB, denB, C₀, δ_num, δ_den)` certifying:
1. `((b : ℝ) / (b - a)) ^ b * ((b - a : ℝ) / a) ^ a ≤ (numB / denB : ℝ) ^ b`,
2. `(numB / denB : ℝ) ^ p ≤ (2 : ℝ) ^ q`,
3. `(1 / 2 - (δ_num : ℝ) / δ_den) ^ 2 ≤ ((a : ℝ) / b) * ((b - a : ℝ) / b)` (`2 * δ_num ≤ δ_den`),
any binary code `𝒞` of length `N ≥ 729`, size `2^n`, and min distance
`d ≥ (δ_num / δ_den) * N + 9 * (natCbrt N + 1)` obeys `p * n < q * N + p * (3 * natCbrt N + K_log)`! -/
lemma binary_code_mrrw1_cbrt_step
    {N n d a b p q numB denB C₀ δ_num δ_den K_log : ℕ}
    (𝒞 : Finset (Fin N → F2)) (hcard : 𝒞.card = 2 ^ n)
    (hdist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → d ≤ binDist u w)
    (hN729 : 729 ≤ N) (ha : 1 ≤ a) (hab : 4 * a ≤ b) (hb17 : b ≤ 17 * a)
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
    have hbm : b * (3 * (m + 1)) ≤ b * N := by nlinarith
    exact Nat.le_of_mul_le_mul_left hbm hb_pos
  have h17m : N ≤ 17 * m := by
    have : b * N ≤ 17 * a * N := Nat.mul_le_mul_right N hb17
    have : b * N ≤ b * (17 * m) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  -- Step 1: Verify `g_2(m / N) ≤ δ_num / δ_den`!
  have hg2_le : (N : ℝ) / 2 - Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ))) ≤
      (δ_num : ℝ) / (δ_den : ℝ) * (N : ℝ) := by
    have hm_geR : (a : ℝ) / (b : ℝ) * (N : ℝ) ≤ (m : ℝ) := by
      have : (a : ℝ) * (N : ℝ) ≤ (b : ℝ) * (m : ℝ) := by exact_mod_cast hm_ge
      rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < b))]; linarith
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
      have h1 : 0 ≤ (m : ℝ) - (a : ℝ) / (b : ℝ) * (N : ℝ) := by linarith
      have habR : (a : ℝ) / (b : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < b))]
        have : 2 * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 2 * a ≤ b by omega)
        linarith
      have h2 : 0 ≤ (1 - (a : ℝ) / (b : ℝ)) * (N : ℝ) - (m : ℝ) := by nlinarith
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
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hsq_le
    linarith
  -- Step 2: Apply triangle-window Rayleigh + `binary_code_mrrw1_finite_bound`!
  obtain ⟨hunz, hquad_le⟩ := tri_window_binJacobiQuad_le hN729 (by omega) h17m (d : ℝ)
  have hS_nn : 0 ≤ ∑ r ∈ Finset.range (2 * (natCbrt N + 1) - 1), (triW (natCbrt N + 1) r) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquad_nonpos : binJacobiQuad N m (d : ℝ) _ ≤ 0 :=
    le_trans hquad_le (mul_nonpos_of_nonneg_of_nonpos hS_nn (by linarith))
  have h𝒞_ne : 𝒞.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hbound := binary_code_mrrw1_finite_bound 𝒞 h𝒞_ne hdist hm1 h3m1 hunz hquad_nonpos
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hbound
  -- Step 3: Chernoff bound `binKrawW N m ≤ C₀ * (numB / denB)^N`!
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
    rw [Nat.cast_sub (by omega : a ≤ b)] at hne ⊢
    field_simp [hne]; ring
  have hpinv : pv⁻¹ = ((b - a : ℕ) : ℝ) / (a : ℝ) := by dsimp only [pv]; rw [inv_div]
  have hbound1 : binKrawW N m ≤ ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ m := by
    rw [h1pv] at hbinom
    calc binKrawW N m = (binKrawW N m * pv ^ m) * (pv⁻¹) ^ m := by
          rw [inv_pow]; field_simp [ne_of_gt (pow_pos hpv_pos m)]
      _ ≤ ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (pv⁻¹) ^ m := mul_le_mul_of_nonneg_right hbinom (by positivity)
      _ = ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ m := by rw [hpinv]
  have hC₀_ge1 : (1 : ℝ) ≤ (C₀ : ℝ) := by
    have hge1 : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) / (a : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr ha)]
      exact_mod_cast (show a ≤ b - a by omega)
    have hba_eq : (b - a : ℝ) = ((b - a : ℕ) : ℝ) := (Nat.cast_sub (by omega : a ≤ b)).symm
    linarith [hba_eq ▸ hC₀]
  have hcertC₀ : (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (b - 1) ≤ (C₀ : ℝ) ^ b := by
    have hle : (((b - a : ℕ) : ℝ) / (a : ℝ)) ≤ (C₀ : ℝ) := by
      rwa [← Nat.cast_sub (by omega : a ≤ b)] at hC₀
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
  -- Step 4: Raise `2^n ≤ 4 * C₀ * N * (numB / denB)^N` to the `p`-th power!
  have h2n_le : (2 : ℝ) ^ n ≤ (4 * (C₀ : ℝ) * (N : ℝ)) * ((numB : ℝ) / (denB : ℝ)) ^ N := by
    calc (2 : ℝ) ^ n ≤ 4 * (N : ℝ) * binKrawW N m := hbound
      _ ≤ 4 * (N : ℝ) * ((C₀ : ℝ) * ((numB : ℝ) / (denB : ℝ)) ^ N) :=
          mul_le_mul_of_nonneg_left hchern (by positivity)
      _ = (4 * (C₀ : ℝ) * (N : ℝ)) * ((numB : ℝ) / (denB : ℝ)) ^ N := by ring
  have hpre_lt : (4 * (C₀ : ℝ) * (N : ℝ)) < (2 : ℝ) ^ (3 * natCbrt N + 4 + K_log) := by
    have hltN : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hlog := nat_log2_le_three_cbrt_add_three N
    have hpow_le : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (3 * natCbrt N + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnat : 4 * C₀ * N < 2 ^ (3 * natCbrt N + 4 + K_log) := by
      have h1 : 4 * C₀ * N < 2 ^ K_log * 2 ^ (3 * natCbrt N + 4) := by
        have hlt2 : N < 2 ^ (3 * natCbrt N + 4) := lt_of_lt_of_le hltN hpow_le
        have hCpos : 0 < 4 * C₀ := by
          have : 1 ≤ C₀ := by
            have h1R : (1 : ℝ) ≤ (C₀ : ℝ) := hC₀_ge1; exact_mod_cast h1R
          omega
        calc 4 * C₀ * N < 4 * C₀ * 2 ^ (3 * natCbrt N + 4) := Nat.mul_lt_mul_of_pos_left hlt2 hCpos
          _ ≤ 2 ^ K_log * 2 ^ (3 * natCbrt N + 4) := Nat.mul_le_mul_right _ hK
      rwa [← pow_add, add_comm K_log] at h1
    exact_mod_cast hnat
  have hpowp_lt : (2 : ℝ) ^ (p * n) < (2 : ℝ) ^ (q * N + p * (3 * natCbrt N + 4 + K_log)) := by
    calc (2 : ℝ) ^ (p * n) = ((2 : ℝ) ^ n) ^ p := by rw [← pow_mul, mul_comm]
      _ ≤ ((4 * (C₀ : ℝ) * (N : ℝ)) * ((numB : ℝ) / (denB : ℝ)) ^ N) ^ p :=
          pow_le_pow_left₀ (by positivity) h2n_le p
      _ = (4 * (C₀ : ℝ) * (N : ℝ)) ^ p * (((numB : ℝ) / (denB : ℝ)) ^ p) ^ N := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N p]
      _ < ((2 : ℝ) ^ (3 * natCbrt N + 4 + K_log)) ^ p * ((2 : ℝ) ^ q) ^ N := by
          have h1 := pow_lt_pow_left₀ hpre_lt (by positivity) (by omega : p ≠ 0)
          have h2 := pow_le_pow_left₀ (by positivity) h_rate N
          have hpos2 : 0 < (((numB : ℝ) / (denB : ℝ)) ^ p) ^ N := by positivity
          calc (4 * (C₀ : ℝ) * (N : ℝ)) ^ p * (((numB : ℝ) / (denB : ℝ)) ^ p) ^ N
              < ((2 : ℝ) ^ (3 * natCbrt N + 4 + K_log)) ^ p * (((numB : ℝ) / (denB : ℝ)) ^ p) ^ N :=
                mul_lt_mul_of_pos_right h1 hpos2
            _ ≤ ((2 : ℝ) ^ (3 * natCbrt N + 4 + K_log)) ^ p * ((2 : ℝ) ^ q) ^ N :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℝ) ^ (q * N + p * (3 * natCbrt N + 4 + K_log)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  by_contra hge
  have hpow_ge : (2 : ℝ) ^ (q * N + p * (3 * natCbrt N + 4 + K_log)) ≤ (2 : ℝ) ^ (p * n) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_lt hge)
  exact not_lt_of_ge hpow_ge hpowp_lt

private lemma quaternary_chernoff_step {N m a b numB denB C₀ : ℕ}
    (ha : 1 ≤ a) (hab : 4 * a ≤ b) (hmN : m ≤ N) (hm_le : b * m ≤ a * N + b - 1)
    (hC₀ : 3 * ((b - a : ℕ) : ℝ) / (a : ℝ) ≤ (C₀ : ℝ))
    (h_chern : ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ b * (3 * ((b - a : ℕ) : ℝ) / (a : ℝ)) ^ a ≤
      ((numB : ℝ) / (denB : ℝ)) ^ b) :
    krawW N m ≤ (C₀ : ℝ) * ((numB : ℝ) / (denB : ℝ)) ^ N := by
  let pv : ℝ := (a : ℝ) / (3 * ((b - a : ℕ) : ℝ))
  have hba_posR : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpv_pos : 0 < pv := div_pos (Nat.cast_pos.mpr ha) (mul_pos (by norm_num) hba_posR)
  have hbinom : krawW N m * pv ^ m ≤ (1 + 3 * pv) ^ N := by
    have hterm : krawW N m * pv ^ m = (3 * pv) ^ m * (1 : ℝ) ^ (N - m) * (N.choose m : ℝ) := by
      unfold krawW; rw [one_pow, mul_one, mul_pow]; ring
    rw [hterm, add_comm 1 (3 * pv), add_pow]
    exact Finset.single_le_sum (f := fun j => (3 * pv) ^ j * (1 : ℝ) ^ (N - j) * (N.choose j : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
  have h1pv : 1 + 3 * pv = (b : ℝ) / ((b - a : ℕ) : ℝ) := by
    dsimp only [pv]; have hne : (((b - a : ℕ) : ℝ)) ≠ 0 := ne_of_gt hba_posR
    rw [Nat.cast_sub (by omega : a ≤ b)] at hne ⊢; field_simp [hne]; ring
  have hpinv : pv⁻¹ = 3 * ((b - a : ℕ) : ℝ) / (a : ℝ) := by dsimp only [pv]; rw [inv_div]
  have hbound1 : krawW N m ≤ ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (3 * ((b - a : ℕ) : ℝ) / (a : ℝ)) ^ m := by
    rw [h1pv] at hbinom
    calc krawW N m = (krawW N m * pv ^ m) * (pv⁻¹) ^ m := by
          rw [inv_pow]; field_simp [ne_of_gt (pow_pos hpv_pos m)]
      _ ≤ ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (pv⁻¹) ^ m := mul_le_mul_of_nonneg_right hbinom (by positivity)
      _ = ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (3 * ((b - a : ℕ) : ℝ) / (a : ℝ)) ^ m := by rw [hpinv]
  have hge1 : (1 : ℝ) ≤ 3 * ((b - a : ℕ) : ℝ) / (a : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr ha)]
    have : (a : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (show a ≤ b - a by omega)
    linarith
  have hC₀_ge1 : (1 : ℝ) ≤ (C₀ : ℝ) := le_trans hge1 hC₀
  have hcertC₀ : (3 * ((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (b - 1) ≤ (C₀ : ℝ) ^ b :=
    le_trans (pow_le_pow_left₀ (by positivity) hC₀ (b - 1)) (pow_le_pow_right₀ hC₀_ge1 (by omega))
  have hpowb : (krawW N m) ^ b ≤ ((C₀ : ℝ) * ((numB : ℝ) / (denB : ℝ)) ^ N) ^ b := by
    calc (krawW N m) ^ b
        ≤ (((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ N * (3 * ((b - a : ℕ) : ℝ) / (a : ℝ)) ^ m) ^ b :=
          pow_le_pow_left₀ (le_of_lt (krawW_pos hmN)) hbound1 b
      _ = ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ (b * N) * (3 * ((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (b * m) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N b, mul_comm m b]
      _ ≤ ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ (b * N) * (3 * ((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (a * N + (b - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (by omega)) (by positivity)
      _ = (3 * ((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (b - 1) *
            (((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ b * (3 * ((b - a : ℕ) : ℝ) / (a : ℝ)) ^ a) ^ N := by
          rw [pow_add, mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ (C₀ : ℝ) ^ b * (((numB : ℝ) / (denB : ℝ)) ^ b) ^ N :=
          mul_le_mul hcertC₀ (pow_le_pow_left₀ (by positivity) h_chern N) (by positivity) (by positivity)
      _ = ((C₀ : ℝ) * ((numB : ℝ) / (denB : ℝ)) ^ N) ^ b := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b N]
  by_contra hgt; push Not at hgt
  exact not_lt_of_ge hpowb (pow_lt_pow_left₀ hgt (by positivity) (by omega))

/-- Generic Quaternary (`q = 4`) Rational Chernoff + MRRW1 `O(n^{1/3})` engine (for `x ↦ x^{15}` Layer 1). -/
lemma quaternary_code_mrrw1_cbrt_step
    {N n d a b p q numB denB C₀ δ_num δ_den K_log : ℕ}
    (𝒞 : Finset (Fin N → QuatSym)) (hcard : 𝒞.card = 2 ^ n)
    (hdist : ∀ u ∈ 𝒞, ∀ w ∈ 𝒞, u ≠ w → d ≤ quatDist u w)
    (hN729 : 729 ≤ N) (ha : 1 ≤ a) (hab : 4 * a ≤ b) (hb17 : b ≤ 17 * a)
    (hp : 1 ≤ p) (hnumB : 1 ≤ numB) (hdenB : 1 ≤ denB)
    (hC₀ : 3 * ((b - a : ℕ) : ℝ) / (a : ℝ) ≤ (C₀ : ℝ)) (hK : 6 * C₀ ≤ 2 ^ K_log)
    (_hδ_pos : 1 ≤ δ_den)
    (hδ_cap : 4 * (δ_num : ℝ) / (δ_den : ℝ) ≤ 3 - 2 * (a : ℝ) / (b : ℝ))
    (h_chern : ((b : ℝ) / ((b - a : ℕ) : ℝ)) ^ b * (3 * ((b - a : ℕ) : ℝ) / (a : ℝ)) ^ a ≤
      ((numB : ℝ) / (denB : ℝ)) ^ b)
    (h_rate : ((numB : ℝ) / (denB : ℝ)) ^ p ≤ (2 : ℝ) ^ q)
    (h_g4 : (3 - 2 * ((a : ℝ) / (b : ℝ)) - 4 * ((δ_num : ℝ) / (δ_den : ℝ))) ^ 2 ≤
      12 * ((a : ℝ) / (b : ℝ)) * (((b - a : ℕ) : ℝ) / (b : ℝ)))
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
  have h2m1 : 2 * (m + 1) ≤ N := by
    have hbm : b * (2 * (m + 1)) ≤ b * N := by nlinarith
    exact Nat.le_of_mul_le_mul_left hbm hb_pos
  have h17m : N ≤ 17 * m := by
    have : b * N ≤ 17 * a * N := Nat.mul_le_mul_right N hb17
    have : b * N ≤ b * (17 * m) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hg4_le : (3 * (N : ℝ) - 2 * (m : ℝ) - 2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ)))) / 4 ≤
      (δ_num : ℝ) / (δ_den : ℝ) * (N : ℝ) := by
    have hm_geR : (a : ℝ) / (b : ℝ) * (N : ℝ) ≤ (m : ℝ) := by
      have : (a : ℝ) * (N : ℝ) ≤ (b : ℝ) * (m : ℝ) := by exact_mod_cast hm_ge
      rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < b))]; linarith
    have hm_le_half : (m : ℝ) ≤ (N : ℝ) / 2 := by
      have : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * m ≤ N by omega)
      linarith
    have hbaR : (((b - a : ℕ) : ℝ) / (b : ℝ)) = 1 - (a : ℝ) / (b : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ b), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
    have hprod_ge : 3 * ((a : ℝ) / (b : ℝ) * (N : ℝ)) * ((((b - a : ℕ) : ℝ) / (b : ℝ)) * (N : ℝ)) ≤
        3 * (m : ℝ) * ((N : ℝ) - (m : ℝ)) := by
      have hdiff : (m : ℝ) * ((N : ℝ) - (m : ℝ)) -
          ((a : ℝ) / (b : ℝ) * (N : ℝ)) * ((1 - (a : ℝ) / (b : ℝ)) * (N : ℝ)) =
          ((m : ℝ) - (a : ℝ) / (b : ℝ) * (N : ℝ)) * ((1 - (a : ℝ) / (b : ℝ)) * (N : ℝ) - (m : ℝ)) := by ring
      have habR : (a : ℝ) / (b : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < b))]
        have : 2 * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 2 * a ≤ b by omega)
        linarith
      rw [hbaR]; nlinarith
    have hsqrt_ge : (3 - 2 * ((a : ℝ) / (b : ℝ)) - 4 * ((δ_num : ℝ) / (δ_den : ℝ))) * (N : ℝ) ≤
        2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by
      have hsq_le : ((3 - 2 * ((a : ℝ) / (b : ℝ)) - 4 * ((δ_num : ℝ) / (δ_den : ℝ))) * (N : ℝ)) ^ 2 ≤
          4 * (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by
        calc ((3 - 2 * ((a : ℝ) / (b : ℝ)) - 4 * ((δ_num : ℝ) / (δ_den : ℝ))) * (N : ℝ)) ^ 2
            = (3 - 2 * ((a : ℝ) / (b : ℝ)) - 4 * ((δ_num : ℝ) / (δ_den : ℝ))) ^ 2 * (N : ℝ) ^ 2 := by ring
          _ ≤ (12 * ((a : ℝ) / (b : ℝ)) * (((b - a : ℕ) : ℝ) / (b : ℝ))) * (N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h_g4 (sq_nonneg _)
          _ = 4 * (3 * ((a : ℝ) / (b : ℝ) * (N : ℝ)) * ((((b - a : ℕ) : ℝ) / (b : ℝ)) * (N : ℝ))) := by ring
          _ ≤ 4 * (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by linarith
      have hrhs_nn : 0 ≤ 2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by positivity
      have hrhs_sq : (2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ)))) ^ 2 =
          4 * (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by
        rw [mul_pow, Real.sq_sqrt (by
          have : (m : ℝ) ≤ (N : ℝ) := by linarith
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith)]; norm_num
      have hlhs_nn : 0 ≤ (3 - 2 * ((a : ℝ) / (b : ℝ)) - 4 * ((δ_num : ℝ) / (δ_den : ℝ))) * (N : ℝ) := by
        have hcap' : 4 * ((δ_num : ℝ) / (δ_den : ℝ)) ≤ 3 - 2 * ((a : ℝ) / (b : ℝ)) := by
          rwa [mul_div_assoc, mul_div_assoc] at hδ_cap
        exact mul_nonneg (by linarith) (Nat.cast_nonneg N)
      nlinarith [sq_nonneg (2 * Real.sqrt (3 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) -
        (3 - 2 * ((a : ℝ) / (b : ℝ)) - 4 * ((δ_num : ℝ) / (δ_den : ℝ))) * (N : ℝ))]
    linarith
  obtain ⟨hunz, hquad_le⟩ := tri_window_quatJacobiQuad_le hN729 (by omega) h17m (d : ℝ)
  have hS_nn : 0 ≤ ∑ r ∈ Finset.range (2 * (natCbrt N + 1) - 1), (triW (natCbrt N + 1) r) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquad_nonpos : jacobiQuad N m (d : ℝ) _ ≤ 0 :=
    le_trans hquad_le (mul_nonpos_of_nonneg_of_nonpos hS_nn (by linarith))
  have h𝒞_ne : 𝒞.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hbound := quaternary_code_mrrw1_finite_bound 𝒞 h𝒞_ne hdist hm1 h2m1 hunz hquad_nonpos
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hbound
  have hchern := quaternary_chernoff_step ha hab (by omega : m ≤ N) hm_le hC₀ h_chern
  have hC₀_ge1 : (1 : ℝ) ≤ (C₀ : ℝ) := by
    have hge1 : (1 : ℝ) ≤ 3 * ((b - a : ℕ) : ℝ) / (a : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr ha)]
      have : (a : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (show a ≤ b - a by omega)
      linarith
    exact le_trans hge1 hC₀
  have h2n_le : (2 : ℝ) ^ n ≤ (6 * (C₀ : ℝ) * (N : ℝ)) * ((numB : ℝ) / (denB : ℝ)) ^ N := by
    calc (2 : ℝ) ^ n ≤ 6 * (N : ℝ) * krawW N m := hbound
      _ ≤ 6 * (N : ℝ) * ((C₀ : ℝ) * ((numB : ℝ) / (denB : ℝ)) ^ N) :=
          mul_le_mul_of_nonneg_left hchern (by positivity)
      _ = (6 * (C₀ : ℝ) * (N : ℝ)) * ((numB : ℝ) / (denB : ℝ)) ^ N := by ring
  have hpre_lt : (6 * (C₀ : ℝ) * (N : ℝ)) < (2 : ℝ) ^ (3 * natCbrt N + 4 + K_log) := by
    have hltN : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hlog := nat_log2_le_three_cbrt_add_three N
    have hpow_le : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (3 * natCbrt N + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnat : 6 * C₀ * N < 2 ^ (3 * natCbrt N + 4 + K_log) := by
      have h1 : 6 * C₀ * N < 2 ^ K_log * 2 ^ (3 * natCbrt N + 4) := by
        have hlt2 : N < 2 ^ (3 * natCbrt N + 4) := lt_of_lt_of_le hltN hpow_le
        have hCpos : 0 < 6 * C₀ := by
          have : 1 ≤ C₀ := by exact_mod_cast hC₀_ge1
          omega
        calc 6 * C₀ * N < 6 * C₀ * 2 ^ (3 * natCbrt N + 4) := Nat.mul_lt_mul_of_pos_left hlt2 hCpos
          _ ≤ 2 ^ K_log * 2 ^ (3 * natCbrt N + 4) := Nat.mul_le_mul_right _ hK
      rwa [← pow_add, add_comm K_log] at h1
    exact_mod_cast hnat
  have hpowp_lt : (2 : ℝ) ^ (p * n) < (2 : ℝ) ^ (q * N + p * (3 * natCbrt N + 4 + K_log)) := by
    have hpos_base : (0 : ℝ) < ((numB : ℝ) / (denB : ℝ)) :=
      div_pos (Nat.cast_pos.mpr hnumB) (Nat.cast_pos.mpr hdenB)
    have hpos2 : (0 : ℝ) < (((numB : ℝ) / (denB : ℝ)) ^ p) ^ N := pow_pos (pow_pos hpos_base p) N
    have hpre_nn : (0 : ℝ) ≤ 6 * (C₀ : ℝ) * (N : ℝ) := by positivity
    calc (2 : ℝ) ^ (p * n) = ((2 : ℝ) ^ n) ^ p := by rw [← pow_mul, mul_comm]
      _ ≤ ((6 * (C₀ : ℝ) * (N : ℝ)) * ((numB : ℝ) / (denB : ℝ)) ^ N) ^ p :=
          pow_le_pow_left₀ (by positivity) h2n_le p
      _ = (6 * (C₀ : ℝ) * (N : ℝ)) ^ p * (((numB : ℝ) / (denB : ℝ)) ^ p) ^ N := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N p]
      _ < ((2 : ℝ) ^ (3 * natCbrt N + 4 + K_log)) ^ p * (((numB : ℝ) / (denB : ℝ)) ^ p) ^ N :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hpre_lt hpre_nn (by omega : p ≠ 0)) hpos2
      _ ≤ ((2 : ℝ) ^ (3 * natCbrt N + 4 + K_log)) ^ p * ((2 : ℝ) ^ q) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt (pow_pos hpos_base p)) h_rate N) (by positivity)
      _ = (2 : ℝ) ^ (q * N + p * (3 * natCbrt N + 4 + K_log)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  by_contra hge
  have hpow_ge : (2 : ℝ) ^ (q * N + p * (3 * natCbrt N + 4 + K_log)) ≤ (2 : ℝ) ^ (p * n) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_lt hge)
  exact not_lt_of_ge hpow_ge hpowp_lt

/-! #### 2.3.5: Exact Factored `norm_num` Certificates (Zero Floats, Zero Heartbeat Overrides!) -/

private lemma cert_gold_chern :
    ((508 : ℝ) / (508 - 45 : ℕ)) ^ 508 * (((508 - 45 : ℕ) : ℝ) / 45) ^ 45 ≤
      ((5247 : ℝ) / 3890) ^ 508 := by
  have h1 : ((508 : ℝ) * 3890 / (5247 * 463)) ^ 127 ≤ 20407 / 5000000000000000 := by norm_num
  have h2 : (20407 / 5000000000000000 : ℝ) ^ 4 ≤ (45 / 463) ^ 45 := by norm_num
  have h3 : ((508 : ℝ) * 3890 / (5247 * 463)) ^ 508 ≤ (45 / 463 : ℝ) ^ 45 := by
    calc ((508 : ℝ) * 3890 / (5247 * 463)) ^ 508
        = (((508 : ℝ) * 3890 / (5247 * 463)) ^ 127) ^ 4 := by rw [← pow_mul]
      _ ≤ (20407 / 5000000000000000 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ ≤ (45 / 463 : ℝ) ^ 45 := h2
  rw [show (508 - 45 : ℕ) = 463 by rfl]
  have hrew : ((508 : ℝ) * 3890 / (5247 * 463)) ^ 508 =
      ((508 : ℝ) / 463) ^ 508 / ((5247 : ℝ) / 3890) ^ 508 := by
    rw [← div_pow]; congr 1; ring
  have hinv : (45 / 463 : ℝ) ^ 45 = (((463 : ℝ) / 45) ^ 45)⁻¹ := by rw [← inv_pow, inv_div]
  rw [hrew, hinv, div_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)] at h3
  rw [Nat.cast_ofNat, mul_comm]; exact h3

private lemma cert_gold_rate : ((5247 : ℝ) / 3890) ^ 952 ≤ (2 : ℝ) ^ 411 := by
  have h1 : ((5247 : ℝ) / 3890) ^ 119 ≤ 14601049933112898 / 5 := by norm_num
  have h2 : (14601049933112898 / 5 : ℝ) ^ 8 ≤ ((2 : ℝ) ^ 205) ^ 2 * 2 := by norm_num
  calc ((5247 : ℝ) / 3890) ^ 952 = (((5247 : ℝ) / 3890) ^ 119) ^ 8 := by rw [← pow_mul]
    _ ≤ (14601049933112898 / 5 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
    _ ≤ ((2 : ℝ) ^ 205) ^ 2 * 2 := h2
    _ = (2 : ℝ) ^ 411 := by rw [← pow_mul, ← pow_succ]

private lemma cert_x15_L1_chern :
    ((131 : ℝ) / (131 - 15 : ℕ)) ^ 131 * (3 * ((131 - 15 : ℕ) : ℝ) / 15) ^ 15 ≤
      ((225 : ℝ) / 139) ^ 131 := by
  rw [show (131 - 15 : ℕ) = 116 by rfl]; norm_num

private lemma cert_x15_L1_rate : ((225 : ℝ) / 139) ^ 259 ≤ (2 : ℝ) ^ 180 := by
  have h1 : ((225 : ℝ) / 139) ^ 129 ≤ 9608058 * 10 ^ 20 := by norm_num
  have h2 : (9608058 * 10 ^ 20 : ℝ) ^ 2 * ((225 : ℝ) / 139) ≤ (2 : ℝ) ^ 180 := by norm_num
  calc ((225 : ℝ) / 139) ^ 259 = (((225 : ℝ) / 139) ^ 129) ^ 2 * ((225 : ℝ) / 139) := by
        rw [← pow_mul, ← pow_succ]
    _ ≤ (9608058 * 10 ^ 20 : ℝ) ^ 2 * ((225 : ℝ) / 139) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
    _ ≤ (2 : ℝ) ^ 180 := h2

private lemma cert_x15_L2_chern :
    ((554 : ℝ) / (554 - 71 : ℕ)) ^ 554 * (((554 - 71 : ℕ) : ℝ) / 71) ^ 71 ≤
      ((569 : ℝ) / 388) ^ 554 := by
  have h1 : ((554 : ℝ) * 388 / (569 * 483)) ^ 110 ≤ 18241 / 10000000000000000 := by norm_num
  have h2 : (18241 / 10000000000000000 : ℝ) ^ 5 * ((554 : ℝ) * 388 / (569 * 483)) ^ 4 ≤
      (71 / 483 : ℝ) ^ 71 := by norm_num
  have h3 : ((554 : ℝ) * 388 / (569 * 483)) ^ 554 ≤ (71 / 483 : ℝ) ^ 71 := by
    calc ((554 : ℝ) * 388 / (569 * 483)) ^ 554
        = (((554 : ℝ) * 388 / (569 * 483)) ^ 110) ^ 5 * ((554 : ℝ) * 388 / (569 * 483)) ^ 4 := by
          rw [← pow_mul, ← pow_add]
      _ ≤ (18241 / 10000000000000000 : ℝ) ^ 5 * ((554 : ℝ) * 388 / (569 * 483)) ^ 4 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 5) (by positivity)
      _ ≤ (71 / 483 : ℝ) ^ 71 := h2
  rw [show (554 - 71 : ℕ) = 483 by rfl]
  have hrew : ((554 : ℝ) * 388 / (569 * 483)) ^ 554 =
      ((554 : ℝ) / 483) ^ 554 / ((569 : ℝ) / 388) ^ 554 := by
    rw [← div_pow]; congr 1; ring
  have hinv : (71 / 483 : ℝ) ^ 71 = (((483 : ℝ) / 71) ^ 71)⁻¹ := by rw [← inv_pow, inv_div]
  rw [hrew, hinv, div_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)] at h3
  rw [Nat.cast_ofNat, mul_comm]; exact h3

private lemma cert_x15_L2_rate : ((569 : ℝ) / 388) ^ 143 ≤ (2 : ℝ) ^ 79 := by norm_num

/-! #### 2.3.6: Gold APN Polar-Rank Lemma (`rk = n - 1`) & Headline Theorem 6 (`2.3163 n` & `3.249 n`) -/

private lemma add_pow_two_pow_f2 {R : Type*} [CommRing R] [CharP R 2] (a : ℕ) (x y : R) :
    (x + y) ^ (2 ^ a) = x ^ (2 ^ a) + y ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, ih, sq, pow_mul, pow_mul, sq, sq]
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    linear_combination x ^ (2 ^ a) * y ^ (2 ^ a) * h2

private lemma trace_sq_eq_galoisField {n : ℕ} (hn0 : n ≠ 0) (z : GaloisField 2 n) :
    Algebra.trace F2 (GaloisField 2 n) (z ^ 2) = Algebra.trace F2 (GaloisField 2 n) z := by
  let K := GaloisField 2 n
  apply (algebraMap F2 K).injective
  have h1 := FiniteField.algebraMap_trace_eq_sum_pow F2 K (z ^ 2)
  have h2 := FiniteField.algebraMap_trace_eq_sum_pow F2 K z
  rw [GaloisField.finrank 2 hn0, Nat.card_eq_fintype_card, ZMod.card] at h1 h2
  have hsq : algebraMap F2 K (Algebra.trace F2 K z) = (algebraMap F2 K (Algebra.trace F2 K z)) ^ 2 := by
    rw [← map_pow]; congr 1
    rcases f2_eq_zero_or_one (Algebra.trace F2 K z) with h | h <;> (rw [h]; decide)
  rw [hsq, h1, h2]
  have hpow1 : (∑ i ∈ Finset.range n, z ^ (2 ^ i)) ^ 2 = ∑ i ∈ Finset.range n, (z ^ (2 ^ i)) ^ 2 := by
    simpa [pow_one] using finset_sum_pow_two_pow_charTwo (Finset.range n) (fun i => z ^ (2 ^ i)) 1
  rw [hpow1]
  refine Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]

private lemma trace_frob_two_pow {n : ℕ} (hn0 : n ≠ 0) (a : ℕ) (z : GaloisField 2 n) :
    Algebra.trace F2 (GaloisField 2 n) (z ^ (2 ^ a)) = Algebra.trace F2 (GaloisField 2 n) z := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, trace_sq_eq_galoisField hn0, ih]

/-- For EVERY odd `n ≥ 3`, `Nat.Coprime a n`, and nonzero `α : GaloisField 2 n`, the polar radical
`{y | ∀ x, Tr(α * ((x+y)^{2^a+1} + x^{2^a+1} + y^{2^a+1})) = 0}` has `F2`-dimension `≤ 1`! -/
lemma gold_apn_polar_radical_finrank_le_one {n a : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    (hcop : Nat.Coprime a n) {α : GaloisField 2 n} (hα : α ≠ 0)
    (W : Submodule F2 (GaloisField 2 n))
    (hW : ∀ y ∈ W, ∀ x : GaloisField 2 n,
      Algebra.trace F2 (GaloisField 2 n)
        (α * ((x + y) ^ (2 ^ a + 1) + x ^ (2 ^ a + 1) + y ^ (2 ^ a + 1))) = 0) :
    Module.finrank F2 W ≤ 1 := by
  classical
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn0 : n ≠ 0 := by omega
  have hcardK : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, GaloisField.finrank 2 hn0]
  have hcardU : Fintype.card Kˣ = 2 ^ n - 1 := by rw [Fintype.card_units, hcardK]
  -- Every `y ∈ W` satisfies `α * y + α ^ (2 ^ a) * y ^ (2 ^ (2 * a)) = 0`!
  have heq_y : ∀ y ∈ W, α * y + α ^ (2 ^ a) * y ^ (2 ^ (2 * a)) = 0 := by
    intro y hy
    have htr0 : ∀ z : K, Algebra.trace F2 K (z * (α * y + α ^ (2 ^ a) * y ^ (2 ^ (2 * a)))) = 0 := by
      -- First show `x ↦ x ^ (2 ^ a)` is surjective on `K` (injective on `Fintype`!)
      have hfrob_surj : Function.Surjective (fun x : K => x ^ (2 ^ a)) := by
        refine Finite.injective_iff_surjective.mp fun x₁ x₂ hx => ?_
        have hdiff : (x₁ + x₂) ^ (2 ^ a) = 0 := by
          rw [add_pow_two_pow_f2, hx, f2_vec_add_self]
        have h0 : x₁ + x₂ = 0 := eq_zero_of_pow_eq_zero hdiff
        have h2 : x₁ + x₂ + x₂ = x₁ := by rw [add_assoc, f2_vec_add_self, add_zero]
        rw [h0, zero_add] at h2; exact h2.symm
      intro z
      obtain ⟨x, rfl⟩ := hfrob_surj z
      have hpolar := hW y hy x
      have hexp : (x + y) ^ (2 ^ a + 1) + x ^ (2 ^ a + 1) + y ^ (2 ^ a + 1) =
          x ^ (2 ^ a) * y + y ^ (2 ^ a) * x := by
        rw [pow_succ, pow_succ, pow_succ, add_pow_two_pow_f2]
        have hsum : (x ^ (2 ^ a) + y ^ (2 ^ a)) * (x + y) + x ^ (2 ^ a) * x + y ^ (2 ^ a) * y =
            (x ^ (2 ^ a) * x + x ^ (2 ^ a) * x) + (y ^ (2 ^ a) * y + y ^ (2 ^ a) * y) +
            (x ^ (2 ^ a) * y + y ^ (2 ^ a) * x) := by ring
        rw [hsum, f2_vec_add_self, f2_vec_add_self, zero_add, zero_add]
      rw [hexp, mul_add, map_add] at hpolar
      have hterm2 : Algebra.trace F2 K (α * (y ^ (2 ^ a) * x)) =
          Algebra.trace F2 K (x ^ (2 ^ a) * (α ^ (2 ^ a) * y ^ (2 ^ (2 * a)))) := by
        rw [← trace_frob_two_pow hn0 a (α * (y ^ (2 ^ a) * x)), mul_pow, mul_pow, ← pow_mul,
          ← pow_add, ← two_mul]
        congr 1; ring
      rw [hterm2, ← map_add] at hpolar
      convert hpolar using 2; ring
    exact (traceForm_nondegenerate F2 K).1 _ fun z => by
      change Algebra.trace F2 K ((α * y + α ^ (2 ^ a) * y ^ (2 ^ (2 * a))) * z) = 0
      rw [mul_comm]; exact htr0 z
  -- Any two nonzero `y₁, y₂ ∈ W` satisfy `y₁ = y₂` because `gcd(2^(2a) - 1, 2^n - 1) = 1`!
  have huniq : ∀ y₁ ∈ W, ∀ y₂ ∈ W, y₁ ≠ 0 → y₂ ≠ 0 → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ h1ne h2ne
    have hcop2a : Nat.Coprime (2 * a) n := Nat.Coprime.mul_left (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hd => by rcases hodd with ⟨m, hm⟩; rcases hd with ⟨q, hq⟩; omega)) hcop
    have hgcd1 : Nat.gcd (2 ^ (2 * a) - 1) (2 ^ n - 1) = 1 := by
      rw [gcd_two_pow_sub_one, hcop2a.gcd_eq_one]; norm_num
    have hpow_eq : ∀ y ∈ W, y ≠ 0 → α ^ (2 ^ a) * y ^ (2 ^ (2 * a) - 1) = α := fun y hy hyne => by
      have heq := heq_y y hy
      have hsplit : y ^ (2 ^ (2 * a)) = y ^ (2 ^ (2 * a) - 1) * y := by
        rw [← pow_succ, show 2 ^ (2 * a) - 1 + 1 = 2 ^ (2 * a) by
          have := Nat.one_le_pow (2 * a) 2 (by norm_num); omega]
      rw [hsplit] at heq
      have hfac : (α + α ^ (2 ^ a) * y ^ (2 ^ (2 * a) - 1)) * y = 0 := by linear_combination heq
      have h0 : α + α ^ (2 ^ a) * y ^ (2 ^ (2 * a) - 1) = 0 := (mul_eq_zero.mp hfac).resolve_right hyne
      calc α ^ (2 ^ a) * y ^ (2 ^ (2 * a) - 1)
          = α + (α + α ^ (2 ^ a) * y ^ (2 ^ (2 * a) - 1)) := by rw [← add_assoc, f2_vec_add_self, zero_add]
        _ = α := by rw [h0, add_zero]
    let u : Kˣ := Units.mk0 y₁ h1ne * (Units.mk0 y₂ h2ne)⁻¹
    have hu1 : u ^ (2 ^ (2 * a) - 1) = 1 := by
      apply Units.ext
      have hp1 := hpow_eq y₁ hy₁ h1ne
      have hp2 := hpow_eq y₂ hy₂ h2ne
      have hαpow : α ^ (2 ^ a) ≠ 0 := pow_ne_zero _ hα
      have hy_pow_eq : y₁ ^ (2 ^ (2 * a) - 1) = y₂ ^ (2 ^ (2 * a) - 1) :=
        mul_left_cancel₀ hαpow (hp1.trans hp2.symm)
      change (y₁ * y₂⁻¹) ^ (2 ^ (2 * a) - 1) = 1
      rw [mul_pow, hy_pow_eq, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ h2ne)]
    have hu2 : u ^ (2 ^ n - 1) = 1 := by rw [← hcardU]; exact pow_card_eq_one
    have hd : orderOf u ∣ Nat.gcd (2 ^ (2 * a) - 1) (2 ^ n - 1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu1) (orderOf_dvd_of_pow_eq_one hu2)
    rw [hgcd1] at hd
    have hmul1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
    have hunit_eq : Units.mk0 y₁ h1ne = Units.mk0 y₂ h2ne := mul_inv_eq_one.mp hmul1
    exact congrArg Units.val hunit_eq
  -- Therefore `Fintype.card W ≤ 2`, hence `finrank F2 W ≤ 1`!
  have hcardW : Fintype.card W ≤ 2 := by
    by_cases hex : ∃ y₀ : W, y₀ ≠ 0
    · rcases hex with ⟨y₀, hy₀⟩
      have hsub : (Finset.univ : Finset W) ⊆ {0, y₀} := fun w _ => by
        by_cases hw : w = 0
        · rw [hw]; exact Finset.mem_insert_self 0 _
        · rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Subtype.ext (huniq w.val w.2 y₀.val y₀.2 (fun h => hw (Subtype.ext h))
            (fun h => hy₀ (Subtype.ext h))))
      calc Fintype.card W = (Finset.univ : Finset W).card := (Finset.card_univ).symm
        _ ≤ ({0, y₀} : Finset W).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    · push Not at hex
      have hsub : (Finset.univ : Finset W) ⊆ {0} := fun w _ => Finset.mem_singleton.mpr (hex w)
      calc Fintype.card W = (Finset.univ : Finset W).card := (Finset.card_univ).symm
        _ ≤ ({0} : Finset W).card := Finset.card_le_card hsub
        _ ≤ 2 := by simp
  rw [Module.card_eq_pow_finrank (K := F2), ZMod.card] at hcardW
  by_contra hgt
  have h4 : 2 ^ 2 ≤ 2 ^ Module.finrank F2 W := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **HEADLINE THEOREM 6 (PART 2 — Binary Christoffel–Darboux + Jacobi World Records `2.3163 n` & `3.249 n`!):**
1. **Gold APN Depth-1 Multi-Output `2.3163 n` World Record (smashing `2.043 n` by `+0.273 n`!):**
   For EVERY odd `n ≥ 3`, EVERY `a` with `Nat.Coprime a n`, EVERY `F2`-basis
   `e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)`, and EVERY depth-`1` `MultiOutputAndXorCircuit` `C`
   of size `s` computing `x ↦ e (x ^ (2 ^ a + 1))` (e.g. `x ↦ x ^ 3` at `a = 1`!):
     `952 * n ≤ 411 * s + 34272 * natCbrt n + 1400000`
     `23163 * n ≤ 10000 * s + 833869 * natCbrt n + 34100000`
   (**`s ≥ 2.3163 n - O(n^{1/3})`** via exact binary Christoffel–Darboux + triangle-window Jacobi!).
2. **Explicit Depth-2 Multi-Output `x ↦ x ^ 15` `3.249 n` World Record (ALL odd `n ≥ 33`!):**
   For EVERY odd `n ≥ 33`, EVERY `F2`-basis `e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)`, and EVERY
   depth-`≤ 2` `MultiOutputAndXorCircuit` `C` of size `s` computing `x ↦ e (x ^ 15)`:
     - Layer 1 (4-ary MRRW1): `259 * n ≤ 180 * C.baseCircuit.depthOneGates.card + 7770 * natCbrt n + 320000` (`≥ 1.4388 n`),
     - Layer 2 (Binary MRRW1): `143 * n ≤ 79 * C.baseCircuit.depthTwoGates.card + 8580 * natCbrt n + 350000` (`≥ 1.8101 n`),
     - Combined: **`3249 * n ≤ 1000 * s + 151775 * natCbrt n + 6210000`** (**`s ≥ 3.249 n - O(n^{1/3})`**!). -/
theorem binary_krawtchouk_cd_jacobi_2316_and_x15_3249 :
    (∀ {n a s : ℕ}, Odd n → 3 ≤ n → Nat.Coprime a n →
      ∀ (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
      (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s),
      HasDepthAtMost C.baseCircuit 1 →
      (∀ x : GaloisField 2 n, C.evalVec x = e (x ^ (2 ^ a + 1))) →
      952 * n ≤ 411 * s + 34272 * natCbrt n + 1400000 ∧
      23163 * n ≤ 10000 * s + 833869 * natCbrt n + 34100000) ∧
    (∀ {n s : ℕ}, Odd n → 33 ≤ n →
      ∀ (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
      (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s),
      HasDepthAtMost C.baseCircuit 2 →
      (∀ x : GaloisField 2 n, C.evalVec x = e (x ^ 15)) →
      259 * n ≤ 180 * C.baseCircuit.depthOneGates.card + 7770 * natCbrt n + 320000 ∧
      143 * n ≤ 79 * C.baseCircuit.depthTwoGates.card + 8580 * natCbrt n + 350000 ∧
      3249 * n ≤ 1000 * s + 151775 * natCbrt n + 6210000) := by
  classical
  constructor
  · -- PART 1: Gold APN `x ↦ x ^ (2 ^ a + 1)` at Depth 1 (`2.3163 n - O(n^{1/3})`)!
    intro n a s hodd hn3 hcop e C hdepth hcomp
    let K := GaloisField 2 n
    let _instF : Fintype K := Fintype.ofFinite K
    have hn0 : n ≠ 0 := by omega
    have hfin : Module.finrank F2 K = n := GaloisField.finrank 2 hn0
    -- Linear map `ψ : (Fin n → F2) → (Fin s → F2)` sending `v` to the output mask `g ↦ ∑ j, v j * C.Op j g`!
    let ψ : (Fin n → F2) → (Fin s → F2) := fun v g => ∑ j : Fin n, v j * C.Op j g
    have hψ_add : ∀ u v : Fin n → F2, ψ (u + v) = ψ u + ψ v := fun u v => by
      funext g; simp only [ψ, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    -- Every nonzero `v : Fin n → F2` has `n - 1 ≤ 2 * binWt (ψ v)` via `gold_apn_polar_radical_finrank_le_one`!
    have hmin_wt : ∀ v : Fin n → F2, v ≠ 0 → n - 1 ≤ 2 * binWt (ψ v) := by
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
      have hCv_eval : ∀ x : K, (C.toSingleOutput v).eval x = Algebra.trace F2 K (α * x ^ (2 ^ a + 1)) := fun x => by
        rw [C.toSingleOutput_eval]
        have hvec := hcomp x
        have h1 : (∑ j : Fin n, v j * C.evalOut x j) = ∑ j : Fin n, v j * e (x ^ (2 ^ a + 1)) j :=
          Finset.sum_congr rfl fun j _ => by
            have := congrFun hvec j; dsimp only [MultiOutputAndXorCircuit.evalVec] at this; rw [this]
        rw [h1]; exact hα_eq _
      -- On `W := (supp (ψ v)).inf (fun g => ker (C.Lx g) ⊓ ker (C.Rx g))`, polar vanishes identically!
      let suppV : Finset (Fin s) := Finset.univ.filter fun g : Fin s => ψ v g ≠ 0
      let pairMap : Fin s × Bool → (K →ₗ[F2] F2) := fun p => if p.2 then C.Lx p.1 else C.Rx p.1
      let idxSet : Finset (Fin s × Bool) := suppV ×ˢ Finset.univ
      let W : Submodule F2 K := idxSet.inf (fun p => LinearMap.ker (pairMap p))
      have hdimW : n ≤ Module.finrank F2 W + 2 * suppV.card := by
        have h1 := finrank_finset_inf_ker_add_card_ge idxSet pairMap
        rw [hfin, Finset.card_product, Finset.card_univ, Fintype.card_bool] at h1; linarith
      have hW_rad : ∀ y ∈ W, ∀ x : K,
          Algebra.trace F2 K (α * ((x + y) ^ (2 ^ a + 1) + x ^ (2 ^ a + 1) + y ^ (2 ^ a + 1))) = 0 := by
        intro y hy x
        have htr_eq : Algebra.trace F2 K (α * ((x + y) ^ (2 ^ a + 1) + x ^ (2 ^ a + 1) + y ^ (2 ^ a + 1))) =
            (C.toSingleOutput v).eval (x + y) + (C.toSingleOutput v).eval x +
            (C.toSingleOutput v).eval y + (C.toSingleOutput v).eval 0 := by
          rw [hCv_eval, hCv_eval, hCv_eval, hCv_eval, zero_pow (by positivity), mul_zero,
            map_zero, add_zero, ← map_add, ← map_add, ← mul_add, ← mul_add]
        rw [htr_eq]
        -- Depth 1: every gate `g` has `evalGate x g = (C.Lx g x + C.Lc g) * (C.Rx g x + C.Rc g)`!
        have hg_d1 : ∀ g : Fin s, C.baseCircuit.IsDepthOne g := fun g =>
          (C.baseCircuit.gateDepth_eq_one_iff g).mp (le_antisymm
            (C.baseCircuit.hasDepthAtMost_iff_gateDepth_le.mp hdepth g) (C.baseCircuit.gateDepth_pos g))
        have hg_polar : ∀ g ∈ suppV,
            (C.toSingleOutput v).evalGate (x + y) g + (C.toSingleOutput v).evalGate x g +
            (C.toSingleOutput v).evalGate y g + (C.toSingleOutput v).evalGate 0 g = 0 := fun g hg => by
          rw [C.toSingleOutput_evalGate, C.toSingleOutput_evalGate,
            C.toSingleOutput_evalGate, C.toSingleOutput_evalGate]
          change C.baseCircuit.evalGate (x + y) g + C.baseCircuit.evalGate x g +
            C.baseCircuit.evalGate y g + C.baseCircuit.evalGate 0 g = 0
          have heval_d1 : ∀ z : K, C.baseCircuit.evalGate z g = (C.Lx g z + C.Lc g) * (C.Rx g z + C.Rc g) := fun z => by
            rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
            have hL0 : (∑ j : Fin s, C.baseCircuit.Lp g j * C.baseCircuit.evalGate z j) = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [(hg_d1 g j).1, zero_mul]
            have hR0 : (∑ j : Fin s, C.baseCircuit.Rp g j * C.baseCircuit.evalGate z j) = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [(hg_d1 g j).2, zero_mul]
            rw [hL0, hR0, add_zero, add_zero]; rfl
          rw [heval_d1, heval_d1, heval_d1, heval_d1, map_add, map_add, map_zero, map_zero]
          have hLy : C.Lx g y = 0 := by
            have := (mem_finset_inf_ker_iff idxSet pairMap y).mp hy (g, true)
              (Finset.mem_product.mpr ⟨hg, Finset.mem_univ _⟩)
            simpa [pairMap] using this
          have hRy : C.Rx g y = 0 := by
            have := (mem_finset_inf_ker_iff idxSet pairMap y).mp hy (g, false)
              (Finset.mem_product.mpr ⟨hg, Finset.mem_univ _⟩)
            simpa [pairMap] using this
          rw [hLy, hRy, add_zero, add_zero, zero_add, zero_add]
          rw [add_assoc, add_assoc, f2_add_self, add_zero, f2_add_self]
        unfold AndXorCircuit.eval
        simp only [map_add, map_zero]
        have hlin : (C.toSingleOutput v).Ox x + (C.toSingleOutput v).Ox y +
            (C.toSingleOutput v).Ox x + (C.toSingleOutput v).Ox y = 0 := by
          have : (C.toSingleOutput v).Ox x + (C.toSingleOutput v).Ox y +
              (C.toSingleOutput v).Ox x + (C.toSingleOutput v).Ox y =
              ((C.toSingleOutput v).Ox x + (C.toSingleOutput v).Ox x) +
              ((C.toSingleOutput v).Ox y + (C.toSingleOutput v).Ox y) := by ring
          rw [this, f2_add_self, f2_add_self, add_zero]
        have hc4 : (C.toSingleOutput v).Oc + (C.toSingleOutput v).Oc +
            (C.toSingleOutput v).Oc + (C.toSingleOutput v).Oc = 0 := by
          rcases f2_eq_zero_or_one (C.toSingleOutput v).Oc with h | h <;> (rw [h]; decide)
        have hgates : (∑ g : Fin s, (C.toSingleOutput v).Op g * (C.toSingleOutput v).evalGate (x + y) g) +
            (∑ g : Fin s, (C.toSingleOutput v).Op g * (C.toSingleOutput v).evalGate x g) +
            (∑ g : Fin s, (C.toSingleOutput v).Op g * (C.toSingleOutput v).evalGate y g) +
            (∑ g : Fin s, (C.toSingleOutput v).Op g * (C.toSingleOutput v).evalGate 0 g) = 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun g _ => ?_
          by_cases hg : g ∈ suppV
          · have hfac : (C.toSingleOutput v).Op g * (C.toSingleOutput v).evalGate (x + y) g +
                (C.toSingleOutput v).Op g * (C.toSingleOutput v).evalGate x g +
                (C.toSingleOutput v).Op g * (C.toSingleOutput v).evalGate y g +
                (C.toSingleOutput v).Op g * (C.toSingleOutput v).evalGate 0 g =
                (C.toSingleOutput v).Op g * ((C.toSingleOutput v).evalGate (x + y) g +
                  (C.toSingleOutput v).evalGate x g + (C.toSingleOutput v).evalGate y g +
                  (C.toSingleOutput v).evalGate 0 g) := by ring
            rw [hfac, hg_polar g hg, mul_zero]
          · have hOp0 : (C.toSingleOutput v).Op g = 0 := by
              by_contra hne; exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            rw [hOp0, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
        linear_combination hlin + hc4 + hgates
      have hrad := gold_apn_polar_radical_finrank_le_one hodd hn3 hcop hα_ne W hW_rad
      change Module.finrank F2 W ≤ 1 at hrad
      change n - 1 ≤ 2 * suppV.card; omega
    -- Build binary linear code `ℬ := univ.image ψ ⊆ (Fin s → F2)` of card `2 ^ n` and min dist `(n - 1) / 2`!
    have hψ_inj : Function.Injective ψ := by
      intro u v huv; by_contra hne
      have hdiff : u + v ≠ 0 := fun h0 => hne (by
        calc u = (u + v) + v := by rw [add_assoc, f2_vec_add_self, add_zero]
          _ = v := by rw [h0, zero_add])
      have hwt_pos : 1 ≤ binWt (ψ (u + v)) := by have := hmin_wt (u + v) hdiff; omega
      have hwt0 : binWt (ψ (u + v)) = 0 := by
        rw [hψ_add, huv, show ψ v + ψ v = 0 by funext g; exact f2_add_self _, binWt_zero]
      omega
    let ℬ : Finset (Fin s → F2) := Finset.univ.image ψ
    have hℬ_card : ℬ.card = 2 ^ n := by
      rw [Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hℬ_dist : ∀ u ∈ ℬ, ∀ w ∈ ℬ, u ≠ w → (n - 1) / 2 ≤ binDist u w := by
      intro u hu w hw hne
      rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
      have hxy : x + y ≠ 0 := fun h0 => hne (congrArg ψ (by
        calc x = (x + y) + y := by rw [add_assoc, f2_vec_add_self, add_zero]
          _ = y := by rw [h0, zero_add]))
      rw [binDist, ← hψ_add]
      have := hmin_wt (x + y) hxy; omega
    -- Apply `binary_code_mrrw1_cbrt_step` with Gold APN cert `(45, 508, 952, 411, 5247, 3890, 11, 411, 1904, 6)`!
    have h952 : 952 * n ≤ 411 * s + 34272 * natCbrt n + 1400000 := by
      by_cases hs_big : 3 * n ≤ s
      · omega
      by_cases hs_small : s < 729
      · have hv0 : (Pi.single (⟨0, by omega⟩ : Fin n) (1 : F2) : Fin n → F2) ≠ 0 := fun h => by
          have := congrFun h ⟨0, by omega⟩; simp at this
        have hwt := hmin_wt _ hv0
        have hle := binWt_le (ψ (Pi.single ⟨0, by omega⟩ 1))
        omega
      have hcbrt_le : natCbrt s ≤ 2 * natCbrt n + 1 := natCbrt_mul_four_le (by omega)
      by_contra hlt; push Not at hlt
      have hd_ge : (411 : ℝ) / 1904 * (s : ℝ) + 9 * ((natCbrt s + 1 : ℕ) : ℝ) ≤ (((n - 1) / 2 : ℕ) : ℝ) := by
        have hnat : 411 * s + 17136 * (natCbrt s + 1) ≤ 1904 * ((n - 1) / 2) := by
          have h2d : n - 2 ≤ 2 * ((n - 1) / 2) := by omega
          omega
        have hR : (411 : ℝ) * (s : ℝ) + 17136 * ((natCbrt s + 1 : ℕ) : ℝ) ≤
            1904 * (((n - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hstep := binary_code_mrrw1_cbrt_step (a := 45) (b := 508) (p := 952) (q := 411)
        (numB := 5247) (denB := 3890) (C₀ := 11) (δ_num := 411) (δ_den := 1904) (K_log := 6)
        ℬ hℬ_card hℬ_dist (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by omega) (by omega)
        cert_gold_chern cert_gold_rate (by norm_num) hd_ge
      omega
    exact ⟨h952, by omega⟩
  · -- PART 2: Depth-2 Multi-Output `x ↦ x ^ 15` (`3.249 n - O(n^{1/3})`, ALL odd `n ≥ 33`!)
    intro n s hodd hn33 e C hdepth hcomp
    let K := GaloisField 2 n
    let _instF : Fintype K := Fintype.ofFinite K
    have hn0 : n ≠ 0 := by omega
    have hfin : Module.finrank F2 K = n := GaloisField.finrank 2 hn0
    set k' := (2 * n + 18) / 5
    have h5k' : 2 * n + 14 ≤ 5 * k' := by dsimp only [k']; omega
    have h2k' : 2 * k' ≤ n - 1 := by
      rcases hodd with ⟨m, hm⟩; dsimp only [k']; omega
    have hk_le_n : k' + 1 ≤ n := by omega
    -- Uniform `(k' + 1, 2)`-DDR for EVERY nonzero `α : K` via `gcd(15, 2^n - 1) = 1` + Module 22!
    have hcop4 : Nat.Coprime 4 n := by
      have h2 : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun hd => by rcases hodd with ⟨m, hm⟩; rcases hd with ⟨q, hq⟩; omega)
      simpa [show (4 : ℕ) = 2 * 2 by rfl] using Nat.Coprime.mul_left h2 h2
    have hcop15 : Nat.Coprime 15 (2 ^ n - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one, show (15 : ℕ) = 2 ^ 4 - 1 by norm_num,
        gcd_two_pow_sub_one, hcop4.gcd_eq_one]; norm_num
    have hbase_ddr := tr15_isDirectionalDegResistant_two hodd h5k' h2k'
    have hall_ddr : ∀ α : K, α ≠ 0 →
        IsDirectionalDegResistant (fun x : K => Algebra.trace F2 K (α * x ^ 15)) (k' + 1) 2 := by
      intro α hα
      obtain ⟨β, hβ_ne, hβ_pow⟩ := exists_pow_eq_of_coprime_galoisField hn0 hcop15 hα
      intro a W h hdim hhW hh_ne hdeg
      let mulβ : K →ₗ[F2] K := LinearMap.mulLeft F2 β
      have hmulβ_inj : Function.Injective mulβ := fun x y hxy => mul_left_cancel₀ hβ_ne hxy
      let W' : Submodule F2 K := W.map mulβ
      have hdimW' : Module.finrank F2 W' = Module.finrank F2 W := by
        have hker : LinearMap.ker (mulβ.comp W.subtype) = ⊥ :=
          LinearMap.ker_eq_bot.mpr (hmulβ_inj.comp W.injective_subtype)
        have hrange : LinearMap.range (mulβ.comp W.subtype) = W' := by
          ext y; simp only [W', LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
            Submodule.coe_subtype, Subtype.exists, exists_prop]
        have h1 := LinearMap.finrank_range_add_finrank_ker (mulβ.comp W.subtype)
        rw [hrange, hker, finrank_bot, add_zero] at h1; exact h1
      -- Pullback `hdeg` along `W' →ₗ W` given by multiplication by `β⁻¹`!
      let invW : W' →ₗ[F2] W :=
        { toFun := fun w' => ⟨β⁻¹ * w'.val, by
            rcases Submodule.mem_map.mp w'.2 with ⟨w, hw, hw_eq⟩
            have : β⁻¹ * w'.val = w := by rw [← hw_eq]; change β⁻¹ * (β * w) = w; rw [← mul_assoc, inv_mul_cancel₀ hβ_ne, one_mul]
            rwa [this]⟩
          map_add' := fun u v => Subtype.ext (by simp [mul_add])
          map_smul' := fun c u => Subtype.ext (by simp) }
      have hdeg' : IsSumOfAffineProducts 2
          (fun w' : W' => Algebra.trace F2 K ((β * a + w'.val + β * h) ^ 15) +
            Algebra.trace F2 K ((β * a + w'.val) ^ 15)) := by
        rcases hdeg with ⟨M_t, deg_t, L_t, c_t, hdeg_t, hrepr⟩
        refine ⟨M_t, deg_t, fun i j => (L_t i j).comp invW, c_t, hdeg_t, fun w' => ?_⟩
        have hw_eq : β * (invW w').val = w'.val := by
          change β * (β⁻¹ * w'.val) = w'.val; rw [← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul]
        have heval_eq : Algebra.trace F2 K ((β * a + w'.val + β * h) ^ 15) +
            Algebra.trace F2 K ((β * a + w'.val) ^ 15) =
            Algebra.trace F2 K (α * (a + (invW w').val + h) ^ 15) +
            Algebra.trace F2 K (α * (a + (invW w').val) ^ 15) := by
          rw [← hβ_pow, ← mul_pow, ← mul_pow]
          simp only [mul_add, hw_eq]
        dsimp only
        rw [heval_eq]
        exact hrepr (invW w')
      exact hbase_ddr (β * a) W' (β * h) (by rw [hdimW']; exact hdim)
        (Submodule.mem_map.mpr ⟨h, hhW, rfl⟩) (mul_ne_zero hβ_ne hh_ne) hdeg'
    -- Helper: extract nonzero `α` for any `v ≠ 0`!
    have hex_α : ∀ v : Fin n → F2, v ≠ 0 →
        ∃ α : K, α ≠ 0 ∧ ∀ x : K, (C.toSingleOutput v).eval x = Algebra.trace F2 K (α * x ^ 15) := by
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
      refine ⟨α, hα_ne, fun x => ?_⟩
      rw [C.toSingleOutput_eval]
      have hvec := hcomp x
      have h1 : (∑ j : Fin n, v j * C.evalOut x j) = ∑ j : Fin n, v j * e (x ^ 15) j :=
        Finset.sum_congr rfl fun j _ => by
          have := congrFun hvec j; dsimp only [MultiOutputAndXorCircuit.evalVec] at this; rw [this]
      rw [h1]; exact hα_eq _
    -- STEP A: Layer 1 (4-ary MRRW1 on `L₁ := C.baseCircuit.depthOneGates`, `259 * n ≤ 180 * q₁ + ...`)!
    set L₁ := C.baseCircuit.depthOneGates
    set q₁ := L₁.card
    have hL1_bound : 259 * n ≤ 180 * q₁ + 7770 * natCbrt n + 320000 := by
      let v₀ : Fin n → F2 := Pi.single ⟨0, by omega⟩ 1
      have hv₀_ne : v₀ ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [v₀] at this
      obtain ⟨α₀, hα₀_ne, hC₀_eval⟩ := hex_α v₀ hv₀_ne
      let C₀ : AndXorCircuit K s := C.toSingleOutput v₀
      have hdepth₀ : HasDepthAtMost C₀ 2 := C.toSingleOutput_hasDepthAtMost v₀ hdepth
      have hddr₀ := hall_ddr α₀ hα₀_ne
      -- Construct the 4-ary Layer-1 additive code `𝒞₁ ⊆ (Fin q₁ → QuatSym)` of card `2 ^ n`, min dist `≥ n - (k'+1) + 1`!
      let e₁ : Fin q₁ ≃ L₁ := L₁.equivFin.symm
      let Φ₁ : K → (Fin q₁ → QuatSym) := fun h j => (C₀.Lx (e₁ j).val h, C₀.Rx (e₁ j).val h)
      have hΦ₁_add : ∀ x y : K, Φ₁ (x + y) = Φ₁ x + Φ₁ y := fun x y => by funext j; simp [Φ₁, map_add]
      have hmin_wt₁ : ∀ h : K, h ≠ 0 → n - (k' + 1) + 1 ≤ quatWt (Φ₁ h) := by
        intro h hh_ne
        let badIdx : Finset (Fin q₁) := Finset.univ.filter fun j : Fin q₁ => Φ₁ h j ≠ (0, 0)
        let ψ₁ : Fin q₁ → (K →ₗ[F2] F2) := fun j =>
          C₀.Lx (e₁ j).val h • C₀.Rx (e₁ j).val + C₀.Rx (e₁ j).val h • C₀.Lx (e₁ j).val
        let W₁ : Submodule F2 K := badIdx.inf (fun j => LinearMap.ker (ψ₁ j))
        have hhW₁ : h ∈ W₁ := by
          rw [mem_finset_inf_ker_iff]; intro j _
          simp only [ψ₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [mul_comm (C₀.Rx (e₁ j).val h) (C₀.Lx (e₁ j).val h), f2_add_self]
        have hdimW₁ : n ≤ Module.finrank F2 W₁ + badIdx.card := by
          have := finrank_finset_inf_ker_add_card_ge badIdx ψ₁; rwa [hfin] at this
        have hbase : ∀ i : Fin s, C₀.gateDepth i ≤ 1 →
            IsSumOfAffineProducts 0 (fun w : W₁ => C₀.evalGate (0 + w.val + h) i + C₀.evalGate (0 + w.val) i) := by
          intro i hi
          have hdep1 : C₀.gateDepth i = 1 := le_antisymm hi (C₀.gateDepth_pos i)
          have hiL₁ : i ∈ L₁ := by
            have := C.toSingleOutput_depthOneGates v₀
            have hmem : i ∈ C₀.depthOneGates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep1⟩
            rwa [this] at hmem
          have hi_d1 : C₀.IsDepthOne i := (C₀.gateDepth_eq_one_iff i).mp hdep1
          let j : Fin q₁ := e₁.symm ⟨i, hiL₁⟩
          have hej : (e₁ j).val = i := by simp [j]
          have hψ_zero : ∀ w : W₁, C₀.Lx i h * C₀.Rx i w.val + C₀.Rx i h * C₀.Lx i w.val = 0 := fun w => by
            by_cases hj : j ∈ badIdx
            · have hker := (mem_finset_inf_ker_iff badIdx ψ₁ w.val).mp w.2 j hj
              simpa [ψ₁, hej] using hker
            · have hgood : Φ₁ h j = (0, 0) := by
                by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              have hL0 : C₀.Lx i h = 0 := by simpa [Φ₁, hej] using congrArg Prod.fst hgood
              have hR0 : C₀.Rx i h = 0 := by simpa [Φ₁, hej] using congrArg Prod.snd hgood
              simp [hL0, hR0]
          have hfn : (fun w : W₁ => C₀.evalGate (0 + w.val + h) i + C₀.evalGate (0 + w.val) i) =
              fun _ : W₁ => C₀.Lx i h * (C₀.Rx i 0 + C₀.Rc i) + C₀.Rx i h * (C₀.Lx i 0 + C₀.Lc i) +
                C₀.Lx i h * C₀.Rx i h := funext fun w => by
            rw [depthOne_diff_eq C₀ hi_d1 0 h w.val, hψ_zero w, zero_add]
          rw [hfn]; exact IsSumOfAffineProducts.of_const 0 _
        have hdeg := eval_diff_deg_of_layer_base C₀ 0 h W₁ (L := 1) (d_base := 0)
          (by omega) (by omega) (by norm_num) hdepth₀ hbase
        rw [show 2 ^ 2 - (2 ^ 1 - 0) = 2 by norm_num] at hdeg
        have hfn : (fun w : W₁ => Algebra.trace F2 K (α₀ * (0 + w.val + h) ^ 15) +
            Algebra.trace F2 K (α₀ * (0 + w.val) ^ 15)) =
            fun w : W₁ => C₀.eval (0 + w.val + h) + C₀.eval (0 + w.val) :=
          funext fun w => by rw [hC₀_eval, hC₀_eval]
        rw [← hfn] at hdeg
        have hdim_lt : Module.finrank F2 W₁ < k' + 1 := by
          by_contra hge; exact hddr₀ 0 W₁ h (Nat.le_of_not_lt hge) hhW₁ hh_ne hdeg
        change n - (k' + 1) + 1 ≤ badIdx.card; omega
      have hΦ₁_inj : Function.Injective Φ₁ := by
        intro x y hxy; by_contra hne
        have hdiff : x + y ≠ 0 := fun h0 => hne (by
          calc x = (x + y) + y := by rw [add_assoc, f2_vec_add_self, add_zero]
            _ = y := by rw [h0, zero_add])
        have hwt_pos : 1 ≤ quatWt (Φ₁ (x + y)) := le_trans (by omega) (hmin_wt₁ (x + y) hdiff)
        have hwt0 : quatWt (Φ₁ (x + y)) = 0 := by
          rw [hΦ₁_add, hxy, show Φ₁ y + Φ₁ y = 0 by funext j; exact quatSym_add_self _, quatWt_zero]
        omega
      let 𝒞₁ : Finset (Fin q₁ → QuatSym) := Finset.univ.image Φ₁
      have h𝒞₁_card : 𝒞₁.card = 2 ^ n := by
        rw [Finset.card_image_of_injective _ hΦ₁_inj, Finset.card_univ,
          Module.card_eq_pow_finrank (K := F2), ZMod.card, hfin]
      have h𝒞₁_dist : ∀ u ∈ 𝒞₁, ∀ w ∈ 𝒞₁, u ≠ w → n - (k' + 1) + 1 ≤ quatDist u w := by
        intro u hu w hw hne
        rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
        have hxy : x + y ≠ 0 := fun h0 => hne (congrArg Φ₁ (by
          calc x = (x + y) + y := by rw [add_assoc, f2_vec_add_self, add_zero]
            _ = y := by rw [h0, zero_add]))
        rw [quatDist_eq_quatWt_add, ← hΦ₁_add]; exact hmin_wt₁ (x + y) hxy
      by_cases hq_big : 3 * n ≤ q₁
      · omega
      by_cases hq_small : q₁ < 729
      · have hwt := hmin_wt₁ (1 : K) one_ne_zero
        have hle := quatWt_le (Φ₁ 1)
        have h5d : 3 * n - 18 ≤ 5 * (n - (k' + 1) + 1) := by dsimp only [k']; omega
        omega
      have hcbrt_le : natCbrt q₁ ≤ 2 * natCbrt n + 1 := natCbrt_mul_four_le (by omega)
      by_contra hlt; push Not at hlt
      have hd_ge : (108 : ℝ) / 259 * (q₁ : ℝ) + 9 * ((natCbrt q₁ + 1 : ℕ) : ℝ) ≤
          ((n - (k' + 1) + 1 : ℕ) : ℝ) := by
        have h5d : 3 * n - 18 ≤ 5 * (n - (k' + 1) + 1) := by dsimp only [k']; omega
        have hnat : 108 * q₁ + 2331 * (natCbrt q₁ + 1) ≤ 259 * (n - (k' + 1) + 1) := by omega
        have hR : (108 : ℝ) * (q₁ : ℝ) + 2331 * ((natCbrt q₁ + 1 : ℕ) : ℝ) ≤
            259 * ((n - (k' + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hstep := quaternary_code_mrrw1_cbrt_step (a := 15) (b := 131) (p := 259) (q := 180)
        (numB := 225) (denB := 139) (C₀ := 24) (δ_num := 108) (δ_den := 259) (K_log := 8)
        𝒞₁ h𝒞₁_card h𝒞₁_dist (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by omega) (by norm_num)
        cert_x15_L1_chern cert_x15_L1_rate (by norm_num) hd_ge
      omega
    -- STEP B: Layer 2 (Binary MRRW1 on `L₂ := C.baseCircuit.depthTwoGates`, `143 * n ≤ 79 * q₂ + ...`)!
    set L₂ := C.baseCircuit.depthTwoGates
    set q₂ := L₂.card
    have hL2_bound : 143 * n ≤ 79 * q₂ + 8580 * natCbrt n + 350000 := by
      let e₂ : Fin q₂ ≃ L₂ := L₂.equivFin.symm
      let ψ₂ : (Fin n → F2) → (Fin q₂ → F2) := fun v j => ∑ r : Fin n, v r * C.Op r (e₂ j).val
      have hψ₂_add : ∀ u v : Fin n → F2, ψ₂ (u + v) = ψ₂ u + ψ₂ v := fun u v => by
        funext j; simp only [ψ₂, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have hmin_wt₂ : ∀ v : Fin n → F2, v ≠ 0 → n + 1 ≤ 2 * binWt (ψ₂ v) + (k' + 1) := by
        intro v hv_ne
        obtain ⟨α, hα_ne, hCv_eval⟩ := hex_α v hv_ne
        let C_v : AndXorCircuit K s := C.toSingleOutput v
        let S_v : Finset (Fin s) := L₂.filter fun g => C_v.Op g ≠ 0
        let A_v : Finset (Fin s) := L₁ ∪ S_v
        have hAv_dc : C_v.IsDownwardClosed A_v := by
          intro i hi j hdep
          have hi_eq : C_v.gateDepth i = C.baseCircuit.gateDepth i := by
            rw [C.toSingleOutput_gateDepth]
          have hj_lt : C.baseCircuit.gateDepth j < C.baseCircuit.gateDepth i := by
            have := C_v.gateDepth_lt_of_dep hdep
            rwa [C.toSingleOutput_gateDepth, C.toSingleOutput_gateDepth] at this
          have hi_le2 : C.baseCircuit.gateDepth i ≤ 2 :=
            C.baseCircuit.hasDepthAtMost_iff_gateDepth_le.mp hdepth i
          have hj_pos := C.baseCircuit.gateDepth_pos j
          have hj_eq1 : C.baseCircuit.gateDepth j = 1 := by omega
          exact Finset.mem_union_left S_v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq1⟩)
        have hAv_Op : ∀ g : Fin s, g ∉ A_v → C_v.Op g = 0 := by
          intro g hg
          have hg_le2 := C.baseCircuit.hasDepthAtMost_iff_gateDepth_le.mp hdepth g
          have hg_pos := C.baseCircuit.gateDepth_pos g
          by_cases hg1 : C.baseCircuit.gateDepth g = 1
          · exact absurd (Finset.mem_union_left S_v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩)) hg
          · have hg2 : C.baseCircuit.gateDepth g = 2 := by omega
            by_contra hne
            exact hg (Finset.mem_union_right L₁ (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg2⟩, hne⟩))
        obtain ⟨C', emb, hemb_mem, hemb_surj, _, _, hC'_eval, hC'_depth, _⟩ :=
          exists_truncate_downwardClosed C_v A_v hAv_dc hAv_Op
        have hC'_d2 : HasDepthAtMost C' 2 := by
          rw [C'.hasDepthAtMost_iff_gateDepth_le]
          intro i; rw [hC'_depth i, C.toSingleOutput_gateDepth]
          exact C.baseCircuit.hasDepthAtMost_iff_gateDepth_le.mp hdepth (emb i)
        have hC'_comp : ∀ x : K, C'.eval x = Algebra.trace F2 K (α * x ^ 15) := fun x =>
          (hC'_eval x).trans (hCv_eval x)
        have hlb := depth_D_layer2_alternating_polar_bound C' (by omega : 2 ≤ 2) (by rw [hfin]; omega)
          (by simpa using hall_ddr α hα_ne) hC'_d2 hC'_comp
        rw [hfin] at hlb
        -- Count `C'.depthTwoGates.card = S_v.card = binWt (ψ₂ v)`!
        have hcard_d2 : C'.depthTwoGates.card = binWt (ψ₂ v) := by
          have h1 : C'.depthTwoGates.card = S_v.card := by
            refine Finset.card_bij (fun i _ => emb i) ?_ (fun _ _ _ _ h => emb.injective h) ?_
            · intro i hi
              have hd2 : C.baseCircuit.gateDepth (emb i) = 2 := by
                have := (Finset.mem_filter.mp hi).2
                rwa [hC'_depth i, C.toSingleOutput_gateDepth] at this
              rcases Finset.mem_union.mp (hemb_mem i) with hL1 | hSv
              · have := (Finset.mem_filter.mp hL1).2; omega
              · exact hSv
            · intro g hg
              obtain ⟨i, rfl⟩ := hemb_surj g (Finset.mem_union_right L₁ hg)
              refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              rw [hC'_depth i, C.toSingleOutput_gateDepth]
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
          have h2 : S_v.card = binWt (ψ₂ v) := by
            unfold binWt
            refine Finset.card_bij (fun g hg => e₂.symm ⟨g, (Finset.mem_filter.mp hg).1⟩) ?_ ?_ ?_
            · intro g hg
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hne : C_v.Op g ≠ 0 := (Finset.mem_filter.mp hg).2
              simpa [ψ₂, C_v, MultiOutputAndXorCircuit.toSingleOutput] using hne
            · intro g₁ hg₁ g₂ hg₂ hEq
              have := congrArg (fun j => (e₂ j).val) hEq
              simpa using this
            · intro j hj
              refine ⟨(e₂ j).val, Finset.mem_filter.mpr ⟨(e₂ j).2, ?_⟩, by simp⟩
              have hne := (Finset.mem_filter.mp hj).2
              simpa [ψ₂, C_v, MultiOutputAndXorCircuit.toSingleOutput] using hne
          rw [h1, h2]
        omega
      have hψ₂_inj : Function.Injective ψ₂ := by
        intro u v huv; by_contra hne
        have hdiff : u + v ≠ 0 := fun h0 => hne (by
          calc u = (u + v) + v := by rw [add_assoc, f2_vec_add_self, add_zero]
            _ = v := by rw [h0, zero_add])
        have hwt_pos : 1 ≤ binWt (ψ₂ (u + v)) := by have := hmin_wt₂ (u + v) hdiff; omega
        have hwt0 : binWt (ψ₂ (u + v)) = 0 := by
          rw [hψ₂_add, huv, show ψ₂ v + ψ₂ v = 0 by funext j; exact f2_add_self _, binWt_zero]
        omega
      let ℬ₂ : Finset (Fin q₂ → F2) := Finset.univ.image ψ₂
      have hℬ₂_card : ℬ₂.card = 2 ^ n := by
        rw [Finset.card_image_of_injective _ hψ₂_inj, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      set d₂ := (n - k' + 1) / 2
      have hℬ₂_dist : ∀ u ∈ ℬ₂, ∀ w ∈ ℬ₂, u ≠ w → d₂ ≤ binDist u w := by
        intro u hu w hw hne
        rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
        have hxy : x + y ≠ 0 := fun h0 => hne (congrArg ψ₂ (by
          calc x = (x + y) + y := by rw [add_assoc, f2_vec_add_self, add_zero]
            _ = y := by rw [h0, zero_add]))
        rw [binDist, ← hψ₂_add]
        have := hmin_wt₂ (x + y) hxy; dsimp only [d₂]; omega
      by_cases hq_big : 3 * n ≤ q₂
      · omega
      by_cases hq_small : q₂ < 729
      · have hv0 : (Pi.single (⟨0, by omega⟩ : Fin n) (1 : F2) : Fin n → F2) ≠ 0 := fun h => by
          have := congrFun h ⟨0, by omega⟩; simp at this
        have hwt := hmin_wt₂ _ hv0
        have hle := binWt_le (ψ₂ (Pi.single ⟨0, by omega⟩ 1))
        dsimp only [k'] at hwt; omega
      have hcbrt_le : natCbrt q₂ ≤ 2 * natCbrt n + 1 := natCbrt_mul_four_le (by omega)
      by_contra hlt; push Not at hlt
      have hd_ge : (237 : ℝ) / 1430 * (q₂ : ℝ) + 9 * ((natCbrt q₂ + 1 : ℕ) : ℝ) ≤ (d₂ : ℝ) := by
        have h10d : 3 * n - 18 ≤ 10 * d₂ := by dsimp only [d₂, k']; omega
        have hnat : 237 * q₂ + 12870 * (natCbrt q₂ + 1) ≤ 1430 * d₂ := by omega
        have hR : (237 : ℝ) * (q₂ : ℝ) + 12870 * ((natCbrt q₂ + 1 : ℕ) : ℝ) ≤
            1430 * (d₂ : ℝ) := by exact_mod_cast hnat
        linarith
      have hstep := binary_code_mrrw1_cbrt_step (a := 71) (b := 554) (p := 143) (q := 79)
        (numB := 569) (denB := 388) (C₀ := 7) (δ_num := 237) (δ_den := 1430) (K_log := 5)
        ℬ₂ hℬ₂_card hℬ₂_dist (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by omega) (by omega)
        cert_x15_L2_chern cert_x15_L2_rate (by norm_num) hd_ge
      omega
    -- Combine `q₁ + q₂ ≤ s` (`L₁` and `L₂` are disjoint subsets of `Fin s`!)
    have hdisj : Disjoint L₁ L₂ := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hq12_le_s : q₁ + q₂ ≤ s := by
      calc q₁ + q₂ = (L₁ ∪ L₂).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_univ _
        _ = s := by simp
    exact ⟨hL1_bound, hL2_bound, by omega⟩

end BinaryCDAndMultiOutputRecords

end Part2_CorrelationChainRuleAndBinaryCD

/-! ============================================================================
    PART 3: ARBITRARY-UNBOUNDED-DEPTH AM-GM `1.6887 n / 1.7326 n`,
            MULTI-OUTPUT `n → n` `2.50 n – 2.833 n` WORLD RECORDS,
            AND HIGH-FAN-OUT STRUCTURAL FLOOR
    ============================================================================ -/

section Part3_ArbitraryDepthAMGMAndHighFanout

/-! ### 3.1: Pure-Integer AM-GM Layer-1 Entropy + 3-Bucket Cauchy–Schwarz (`1.6887 n / 1.7326 n`) -/

section ArbitraryDepthAMGM

variable {K : Type*} [AddCommGroup K] [Module F2 K]

/-- Non-degenerate Layer-1 gates: depth-1 gates whose left and right linear parts `Lx, Rx` are
`F2`-linearly independent (`Lx ≠ 0 ∧ Rx ≠ 0 ∧ Lx ≠ Rx`, so `Pr[g(x) = 1] = 1/4`!). -/
noncomputable def nonDegLayer1Gates {s : ℕ} (C : AndXorCircuit K s) : Finset (Fin s) :=
  letI := Classical.decEq (K →ₗ[F2] F2)
  C.depthOneGates.filter fun g => C.Lx g ≠ 0 ∧ C.Rx g ≠ 0 ∧ C.Lx g ≠ C.Rx g

/-- Degenerate (affine) Layer-1 gates: `depthOneGates \ nonDegLayer1Gates`. -/
noncomputable def degLayer1Gates {s : ℕ} (C : AndXorCircuit K s) : Finset (Fin s) :=
  C.depthOneGates \ nonDegLayer1Gates C

/-- `F2`-subspace spanned by all raw-`x` skip-wire linear forms feeding depth-`≥ 2` gates. -/
noncomputable def upperRawXSubspace {s : ℕ} (C : AndXorCircuit K s) : Submodule F2 (K →ₗ[F2] F2) :=
  Submodule.span F2
    ({ℓ : K →ₗ[F2] F2 | ∃ j ∈ C.depthGeTwoGates, ℓ = C.Lx j ∨ ℓ = C.Rx j})

/-- `F2`-rank `r_x := dim span({Lx_j, Rx_j : j ∈ depthGeTwoGates})` of raw-`x` skip wires into
depth-`≥ 2` gates (`r_x = 0` for all strictly layered / input-isolated-Layer-1 circuits!). -/
noncomputable def upperRawXRank {s : ℕ} (C : AndXorCircuit K s) : ℕ :=
  Module.finrank F2 (upperRawXSubspace C)

lemma nonDegLayer1Gates_disjoint_deg {s : ℕ} (C : AndXorCircuit K s) :
    Disjoint (nonDegLayer1Gates C) (degLayer1Gates C) :=
  Finset.disjoint_sdiff

lemma nonDegLayer1Gates_union_deg {s : ℕ} (C : AndXorCircuit K s) :
    nonDegLayer1Gates C ∪ degLayer1Gates C = C.depthOneGates := by
  classical
  exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)

lemma card_nonDeg_add_deg_add_geTwo {s : ℕ} (C : AndXorCircuit K s) :
    (nonDegLayer1Gates C).card + (degLayer1Gates C).card + C.depthGeTwoGates.card = s := by
  have h1 : (nonDegLayer1Gates C).card + (degLayer1Gates C).card = C.depthOneGates.card := by
    rw [← Finset.card_union_of_disjoint (nonDegLayer1Gates_disjoint_deg C), nonDegLayer1Gates_union_deg]
  have hdisj : Disjoint C.depthOneGates C.depthGeTwoGates := by
    rw [Finset.disjoint_left]; intro g h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2; omega
  have hun : C.depthOneGates ∪ C.depthGeTwoGates = Finset.univ := by
    ext g; simp only [AndXorCircuit.depthOneGates, AndXorCircuit.depthGeTwoGates,
      AndXorCircuit.depthGtGates, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have := C.gateDepth_pos g; omega
  have h2 := Finset.card_union_of_disjoint hdisj
  rw [hun, Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- Every depth-1 gate evaluates to `(Lx x + Lc) * (Rx x + Rc)`. -/
private lemma evalGate_depthOne_eq {s : ℕ} (C : AndXorCircuit K s) {g : Fin s}
    (hg : g ∈ C.depthOneGates) (x : K) :
    C.evalGate x g = (C.Lx g x + C.Lc g) * (C.Rx g x + C.Rc g) := by
  have hd1 : C.IsDepthOne g := (C.gateDepth_eq_one_iff g).mp (Finset.mem_filter.mp hg).2
  rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
  have hL : (∑ j : Fin s, C.Lp g j * C.evalGate x j) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [(hd1 j).1, zero_mul]
  have hR : (∑ j : Fin s, C.Rp g j * C.evalGate x j) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [(hd1 j).2, zero_mul]
  rw [hL, hR, add_zero, add_zero]

/-- Every degenerate Layer-1 gate evaluates to a strictly affine function `A x + c` on `K`! -/
private lemma degLayer1_is_affine {s : ℕ} (C : AndXorCircuit K s) {g : Fin s}
    (hg : g ∈ degLayer1Gates C) :
    ∃ (A : K →ₗ[F2] F2) (c : F2), ∀ x : K, C.evalGate x g = A x + c := by
  classical
  have hg1 : g ∈ C.depthOneGates := (Finset.mem_sdiff.mp hg).1
  have hnot : g ∉ nonDegLayer1Gates C := (Finset.mem_sdiff.mp hg).2
  have hdisj : C.Lx g = 0 ∨ C.Rx g = 0 ∨ C.Lx g = C.Rx g := by
    by_contra h
    push Not at h
    apply hnot
    exact Finset.mem_filter.mpr ⟨hg1, h.1, h.2.1, h.2.2⟩
  rcases hdisj with hL0 | hR0 | hLR
  · refine ⟨C.Lc g • C.Rx g, C.Lc g * C.Rc g, fun x => ?_⟩
    rw [evalGate_depthOne_eq C hg1 x, hL0]; simp [mul_add]
  · refine ⟨C.Rc g • C.Lx g, C.Lc g * C.Rc g, fun x => ?_⟩
    rw [evalGate_depthOne_eq C hg1 x, hR0]
    simp only [LinearMap.zero_apply, zero_add, LinearMap.smul_apply, smul_eq_mul]; ring
  · refine ⟨(1 + C.Lc g + C.Rc g) • C.Lx g, C.Lc g * C.Rc g, fun x => ?_⟩
    rw [evalGate_depthOne_eq C hg1 x, ← hLR]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rcases f2_eq_zero_or_one (C.Lx g x) with h | h <;> rw [h] <;> ring

/-- Every non-degenerate Layer-1 gate takes value `1` on EXACTLY `1/4` of all inputs in `K`! -/
private lemma nonDegLayer1_card_eq_quarter [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {g : Fin s} (hg : g ∈ nonDegLayer1Gates C) :
    4 * (Finset.univ.filter fun x : K => C.evalGate x g = 1).card = Fintype.card K := by
  classical
  have hg1 : g ∈ C.depthOneGates := (Finset.mem_filter.mp hg).1
  obtain ⟨hL0, hR0, hLR⟩ := (Finset.mem_filter.mp hg).2
  let pair : K →ₗ[F2] (F2 × F2) :=
    { toFun := fun x => (C.Lx g x, C.Rx g x)
      map_add' := fun x y => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun c x => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  -- Prove `pair` is surjective onto `F2 × F2`!
  have hex10 : ∃ x : K, pair x = (1, 0) := by
    by_contra hno
    push Not at hno
    have hexL : ∃ x₁ : K, C.Lx g x₁ = 1 := by
      by_contra h; push Not at h; apply hL0; ext x
      exact (f2_eq_zero_or_one (C.Lx g x)).resolve_right (h x)
    rcases hexL with ⟨x₁, hx₁⟩
    have hx₁R : C.Rx g x₁ = 1 := by
      rcases f2_eq_zero_or_one (C.Rx g x₁) with h0 | h1
      · exact absurd (Prod.ext hx₁ h0) (hno x₁)
      · exact h1
    have hexNe : ∃ x₂ : K, C.Lx g x₂ ≠ C.Rx g x₂ := by
      by_contra h; push Not at h; apply hLR; ext x; exact h x
    rcases hexNe with ⟨x₂, hx₂⟩
    have hx₂p : pair x₂ = (0, 1) := by
      rcases f2_eq_zero_or_one (C.Lx g x₂) with h1 | h1 <;>
        rcases f2_eq_zero_or_one (C.Rx g x₂) with h2 | h2
      · exact absurd (h1.trans h2.symm) hx₂
      · exact Prod.ext h1 h2
      · exact absurd (Prod.ext h1 h2) (hno x₂)
      · exact absurd (h1.trans h2.symm) hx₂
    apply hno (x₁ + x₂)
    rw [map_add, show pair x₁ = (1, 1) from Prod.ext hx₁ hx₁R, hx₂p]
    decide
  have hex01 : ∃ y : K, pair y = (0, 1) := by
    by_contra hno
    push Not at hno
    have hexR : ∃ y₁ : K, C.Rx g y₁ = 1 := by
      by_contra h; push Not at h; apply hR0; ext x
      exact (f2_eq_zero_or_one (C.Rx g x)).resolve_right (h x)
    rcases hexR with ⟨y₁, hy₁⟩
    have hy₁L : C.Lx g y₁ = 1 := by
      rcases f2_eq_zero_or_one (C.Lx g y₁) with h0 | h1
      · exact absurd (Prod.ext h0 hy₁) (hno y₁)
      · exact h1
    rcases hex10 with ⟨x₀, hx₀⟩
    apply hno (y₁ + x₀)
    rw [map_add, show pair y₁ = (1, 1) from Prod.ext hy₁L hy₁, hx₀]
    decide
  have hsurj : Function.Surjective pair := by
    rcases hex10 with ⟨x₀, hx₀⟩
    rcases hex01 with ⟨y₀, hy₀⟩
    rintro ⟨a, b⟩
    refine ⟨a • x₀ + b • y₀, ?_⟩
    rw [map_add, map_smul, map_smul, hx₀, hy₀]
    rcases f2_eq_zero_or_one a with rfl | rfl <;> rcases f2_eq_zero_or_one b with rfl | rfl <;> decide
  -- Count fiber of `(1 + Lc, 1 + Rc)`: bijection with `LinearMap.ker pair`!
  let target : F2 × F2 := (1 + C.Lc g, 1 + C.Rc g)
  obtain ⟨x₀, hx₀⟩ := hsurj target
  have hiff : ∀ x : K, C.evalGate x g = 1 ↔ pair x = target := fun x => by
    rw [evalGate_depthOne_eq C hg1 x]
    change (C.Lx g x + C.Lc g) * (C.Rx g x + C.Rc g) = 1 ↔ (C.Lx g x, C.Rx g x) = (1 + C.Lc g, 1 + C.Rc g)
    rcases f2_eq_zero_or_one (C.Lx g x) with h1 | h1 <;>
      rcases f2_eq_zero_or_one (C.Lc g) with h2 | h2 <;>
      rcases f2_eq_zero_or_one (C.Rx g x) with h3 | h3 <;>
      rcases f2_eq_zero_or_one (C.Rc g) with h4 | h4 <;>
      (rw [h1, h2, h3, h4]; decide)
  have hcard_eq : (Finset.univ.filter fun x : K => C.evalGate x g = 1).card =
      Fintype.card (LinearMap.ker pair) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x hx => (⟨x + x₀, by
        rw [LinearMap.mem_ker, map_add, (hiff x).mp (Finset.mem_filter.mp hx).2, hx₀]
        exact Prod.ext (f2_add_self _) (f2_add_self _)⟩ : LinearMap.ker pair))
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ hEq => by
        have h := congrArg Subtype.val hEq
        dsimp only at h
        exact add_right_cancel h)
      (fun w _ => ⟨w.val + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr (by
        rw [map_add, LinearMap.mem_ker.mp w.2, zero_add, hx₀])⟩,
        Subtype.ext (by dsimp only; rw [add_assoc, f2_vec_add_self, add_zero])⟩)
  have hrk := LinearMap.finrank_range_add_finrank_ker pair
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self] at hrk
  rw [hcard_eq, Module.card_eq_pow_finrank (K := F2) (V := LinearMap.ker pair),
    Module.card_eq_pow_finrank (K := F2) (V := K), ZMod.card, ← hrk, pow_add]
  ring

/-- **8-Line Unweighted AM-GM Inequality over `ℝ`** (via `Real.add_one_le_exp`):
for every nonempty `I : Finset α` and `a : α → ℝ` (`∀ i ∈ I, 0 ≤ a i`):
  `(I.card : ℝ) ^ I.card * ∏ i ∈ I, a i ≤ (∑ i ∈ I, a i) ^ I.card`! -/
lemma unweighted_amgm_real {α : Type*} (I : Finset α) (hI : I.Nonempty)
    (a : α → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) :
    (I.card : ℝ) ^ I.card * (∏ i ∈ I, a i) ≤ (∑ i ∈ I, a i) ^ I.card := by
  set S := ∑ i ∈ I, a i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg ha
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · rcases hI with ⟨i₀, hi₀⟩
    have hi₀0 : a i₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hS0.symm i₀ hi₀
    rw [Finset.prod_eq_zero hi₀ hi₀0, mul_zero, ← hS0]; positivity
  · have hprod_le : (∏ i ∈ I, ((I.card : ℝ) * a i / S)) ≤ 1 := by
      calc ∏ i ∈ I, ((I.card : ℝ) * a i / S)
          ≤ ∏ i ∈ I, Real.exp ((I.card : ℝ) * a i / S - 1) := by
            refine Finset.prod_le_prod (fun i hi => by have := ha i hi; positivity) fun i _ => ?_
            linarith [Real.add_one_le_exp ((I.card : ℝ) * a i / S - 1)]
        _ = Real.exp (∑ i ∈ I, ((I.card : ℝ) * a i / S - 1)) := (Real.exp_sum I _).symm
        _ = Real.exp 0 := by
            congr 1
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
            simp_rw [mul_div_assoc]
            rw [← Finset.mul_sum, ← Finset.sum_div, div_self (ne_of_gt hSpos), mul_one, sub_self]
        _ = 1 := Real.exp_zero
    have hprod_eq : (∏ i ∈ I, ((I.card : ℝ) * a i / S)) =
        ((I.card : ℝ) ^ I.card * (∏ i ∈ I, a i)) / S ^ I.card := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    rw [hprod_eq, div_le_one (pow_pos hSpos I.card)] at hprod_le
    exact hprod_le

/-- Exact factored `norm_num` certificate `2 ^ 737 ≤ 27 ^ 155` (certifying `h_2(1/4) < 503 / 620`!). -/
private lemma cert_amgm_737_155 : (2 : ℕ) ^ 737 ≤ 27 ^ 155 := by
  have hR : (2 : ℝ) ^ 737 ≤ (27 : ℝ) ^ 155 := by
    have h1 : (2 : ℝ) ^ 147 * (1320 / 1000) ≤ (27 : ℝ) ^ 31 := by norm_num
    have h2 : (4 : ℝ) ≤ (1320 / 1000 : ℝ) ^ 5 := by norm_num
    calc (2 : ℝ) ^ 737 = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (147 * 5) := by rw [← pow_add]
      _ = 4 * ((2 : ℝ) ^ 147) ^ 5 := by rw [pow_mul]; norm_num
      _ ≤ (1320 / 1000 : ℝ) ^ 5 * ((2 : ℝ) ^ 147) ^ 5 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((2 : ℝ) ^ 147 * (1320 / 1000)) ^ 5 := by rw [mul_pow]; ring
      _ ≤ ((27 : ℝ) ^ 31) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
      _ = (27 : ℝ) ^ 155 := by rw [← pow_mul]
  exact_mod_cast hR

/-- Pure-integer AM-GM fiber bound helper (separated for crisp, fast elaboration):
given `Φ : K → (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2)` with max fiber `M`
and `4 * ∑ x, binWt (Φ x).2.2 = q₁' * 2 ^ n`, proves
`27 ^ q₁' * 2 ^ (4 * n) ≤ M ^ 4 * 2 ^ (4 * (r_x + d_deg)) * 256 ^ q₁'`. -/
private lemma amgm_fiber_pure_int {K : Type*} [Fintype K] {n r_x d_deg q₁' M : ℕ}
    (hcardK : Fintype.card K = 2 ^ n)
    (Φ : K → (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2))
    (hmax : ∀ z, (Finset.univ.filter fun x : K => Φ x = z).card ≤ M)
    (hsum_wt : 4 * (∑ x : K, binWt (Φ x).2.2) = q₁' * 2 ^ n) :
    27 ^ q₁' * 2 ^ (4 * n) ≤ M ^ 4 * 2 ^ (4 * (r_x + d_deg)) * 256 ^ q₁' := by
  let wtX : K → ℕ := fun x => binWt (Φ x).2.2
  have hK_ne : (Finset.univ : Finset K).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, hcardK]; positivity
  have h1 := unweighted_amgm_real (Finset.univ : Finset K) hK_ne
    (fun x : K => ((1 : ℝ) / 3) ^ wtX x) (fun _ _ => by positivity)
  rw [Finset.card_univ, hcardK, Finset.prod_pow_eq_pow_sum] at h1
  have hpow4 : ((2 : ℝ) ^ (4 * n) * ((1 : ℝ) / 3) ^ q₁') ^ (2 ^ n) ≤
      ((∑ x : K, ((1 : ℝ) / 3) ^ wtX x) ^ 4) ^ (2 ^ n) := by
    have h1_4 := pow_le_pow_left₀ (by positivity) h1 4
    calc ((2 : ℝ) ^ (4 * n) * ((1 : ℝ) / 3) ^ q₁') ^ (2 ^ n)
        = (((2 ^ n : ℕ) : ℝ) ^ (2 ^ n) * ((1 : ℝ) / 3) ^ (∑ x : K, wtX x)) ^ 4 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
            mul_comm (∑ x : K, wtX x) 4, hsum_wt]
          push_cast; rw [← pow_mul]
          congr 1; congr 1; ring
      _ ≤ ((∑ x : K, ((1 : ℝ) / 3) ^ wtX x) ^ (2 ^ n)) ^ 4 := h1_4
      _ = ((∑ x : K, ((1 : ℝ) / 3) ^ wtX x) ^ 4) ^ (2 ^ n) := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hlbR : (2 : ℝ) ^ (4 * n) * ((1 : ℝ) / 3) ^ q₁' ≤ (∑ x : K, ((1 : ℝ) / 3) ^ wtX x) ^ 4 :=
    le_of_pow_le_pow_left₀ (by positivity : 2 ^ n ≠ 0) (by positivity) hpow4
  have hsum_y : (∑ y : Fin q₁' → F2, ((1 : ℝ) / 3) ^ binWt y) = ((4 : ℝ) / 3) ^ q₁' := by
    have hterm : ∀ y : Fin q₁' → F2,
        ((1 : ℝ) / 3) ^ binWt y = ∏ t : Fin q₁', if y t = 0 then (1 : ℝ) else 1 / 3 := fun y => by
      have h1 : ∀ t : Fin q₁',
          (if y t = 0 then (1 : ℝ) else 1 / 3) = ((1 : ℝ) / 3) ^ (if y t ≠ 0 then 1 else 0) := fun t => by
        by_cases h : y t = 0 <;> simp [h]
      simp_rw [h1, Finset.prod_pow_eq_pow_sum]
      congr 1; unfold binWt; rw [Finset.card_filter]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin q₁') (b : F2) => if b = 0 then (1 : ℝ) else 1 / 3)]
    have hfactor : (∑ b : F2, if b = 0 then (1 : ℝ) else 1 / 3) = 4 / 3 := by
      have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (0 : F2) ≠ 1)]
      norm_num
    rw [Finset.prod_congr rfl (fun _ _ => hfactor), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hub_sum : (∑ x : K, ((1 : ℝ) / 3) ^ wtX x) ≤
      (M : ℝ) * (2 : ℝ) ^ (r_x + d_deg) * ((4 : ℝ) / 3) ^ q₁' := by
    have hfiber : (∑ x : K, ((1 : ℝ) / 3) ^ wtX x) =
        ∑ z : (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2),
          ((Finset.univ.filter fun x : K => Φ x = z).card : ℝ) * ((1 : ℝ) / 3) ^ binWt z.2.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Φ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hcongr : (∑ x ∈ Finset.univ.filter fun x : K => Φ x = z, ((1 : ℝ) / 3) ^ wtX x) =
          ∑ _x ∈ Finset.univ.filter fun x : K => Φ x = z, ((1 : ℝ) / 3) ^ binWt z.2.2 :=
        Finset.sum_congr rfl fun x hx => by dsimp only [wtX]; rw [(Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hfiber]
    have hsum_all : (∑ z : (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2),
          ((1 : ℝ) / 3) ^ binWt z.2.2) = (2 : ℝ) ^ (r_x + d_deg) * ((4 : ℝ) / 3) ^ q₁' := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hsum_y, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
      rw [pow_add]; push_cast; ring
    have hle1 : (∑ z : (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2),
          ((Finset.univ.filter fun x : K => Φ x = z).card : ℝ) * ((1 : ℝ) / 3) ^ binWt z.2.2) ≤
        ∑ z : (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2),
          (M : ℝ) * ((1 : ℝ) / 3) ^ binWt z.2.2 :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax z)) (by positivity)
    rw [← Finset.mul_sum, hsum_all] at hle1
    linarith
  have hcomb : (2 : ℝ) ^ (4 * n) * ((1 : ℝ) / 3) ^ q₁' ≤
      ((M : ℝ) * (2 : ℝ) ^ (r_x + d_deg) * ((4 : ℝ) / 3) ^ q₁') ^ 4 :=
    le_trans hlbR (pow_le_pow_left₀ (by positivity) hub_sum 4)
  have hmul81 := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ (81 : ℝ) ^ q₁')
  have hlhs_eq : (2 : ℝ) ^ (4 * n) * ((1 : ℝ) / 3) ^ q₁' * (81 : ℝ) ^ q₁' =
      (27 : ℝ) ^ q₁' * (2 : ℝ) ^ (4 * n) := by
    rw [mul_assoc, ← mul_pow]; norm_num; ring
  have hrhs_eq : ((M : ℝ) * (2 : ℝ) ^ (r_x + d_deg) * ((4 : ℝ) / 3) ^ q₁') ^ 4 * (81 : ℝ) ^ q₁' =
      (M : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (r_x + d_deg)) * (256 : ℝ) ^ q₁' := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h4q : (((4 : ℝ) / 3) ^ (q₁' * 4)) * (81 : ℝ) ^ q₁' = (256 : ℝ) ^ q₁' := by
      rw [mul_comm q₁' 4, pow_mul, ← mul_pow]; norm_num
    calc (M : ℝ) ^ 4 * (2 : ℝ) ^ ((r_x + d_deg) * 4) * ((4 : ℝ) / 3) ^ (q₁' * 4) * (81 : ℝ) ^ q₁'
        = (M : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (r_x + d_deg)) * (((4 : ℝ) / 3) ^ (q₁' * 4) * (81 : ℝ) ^ q₁') := by
          rw [mul_comm (r_x + d_deg) 4]; ring
      _ = (M : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (r_x + d_deg)) * (256 : ℝ) ^ q₁' := by rw [h4q]
  rw [hlhs_eq, hrhs_eq] at hmul81
  exact_mod_cast hmul81

/-- **Pure-Integer AM-GM Layer-1 Entropy + 3-Bucket Cauchy–Schwarz Dichotomy:**
For EVERY arbitrary-depth `AndXorCircuit K s` computing `IsDirectionalDisperser f k` (`k ≤ n := finrank F2 K`),
letting `q₁' := (nonDegLayer1Gates C).card`, `d_deg := (degLayer1Gates C).card`,
`r_x := upperRawXRank C`, and `d₀ := Nat.log 2 (n + 1) + 1`:
1. There exists a fiber map `Φ` with max fiber size `M` obeying the exact pure-integer AM-GM law
   `27 ^ q₁' * 2 ^ (4 * n) ≤ M ^ 4 * 2 ^ (4 * (r_x + d_deg)) * 256 ^ q₁'`,
2. If `n + 1 ≤ M`, then 3-bucket Cauchy–Schwarz yields `3 * (n - k) ≤ 2 * q₁'`,
3. Hence unconditionally: `3 * (n - k) ≤ 2 * q₁' ∨ 620 * n ≤ 503 * q₁' + 620 * (r_x + d_deg + d₀)`! -/
lemma amgm_layer1_entropy_or_three_bucket_cs [Fintype K] [FiniteDimensional F2 K]
    {s k : ℕ} (C : AndXorCircuit K s) {f : K → F2}
    (hk : k ≤ Module.finrank F2 K) (hf : IsDirectionalDisperser f k)
    (hcomp : ∀ x : K, C.eval x = f x) :
    let n := Module.finrank F2 K
    let q₁' := (nonDegLayer1Gates C).card
    let d_deg := (degLayer1Gates C).card
    let r_x := upperRawXRank C
    let d₀ := Nat.log 2 (n + 1) + 1
    (∃ M : ℕ, 27 ^ q₁' * 2 ^ (4 * n) ≤ M ^ 4 * 2 ^ (4 * (r_x + d_deg)) * 256 ^ q₁' ∧
      (n + 1 ≤ M → 3 * (n - k) ≤ 2 * q₁')) ∧
    (3 * (n - k) ≤ 2 * q₁' ∨ 620 * n ≤ 503 * q₁' + 620 * (r_x + d_deg + d₀)) := by
  classical
  set n := Module.finrank F2 K
  set L₁' := nonDegLayer1Gates C
  set Ldeg := degLayer1Gates C
  set q₁' := L₁'.card
  set d_deg := Ldeg.card
  set U := upperRawXSubspace C
  set r_x := upperRawXRank C
  set d₀ := Nat.log 2 (n + 1) + 1
  have hcardK : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card]
  -- Choose a finite basis `bU : Fin r_x → U` of `upperRawXSubspace C`!
  let bU : Module.Basis (Fin r_x) F2 U := Module.finBasis F2 U
  let eDeg : Fin d_deg ≃ Ldeg := Ldeg.equivFin.symm
  let eND : Fin q₁' ≃ L₁' := L₁'.equivFin.symm
  -- Combined fiber map `Φ : K → (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2)`!
  let Φ : K → (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2) := fun x =>
    (fun i => (bU i).val x, fun j => C.evalGate x (eDeg j).val, fun t => C.evalGate x (eND t).val)
  let fibCard : ((Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2)) → ℕ :=
    fun z => (Finset.univ.filter fun x : K => Φ x = z).card
  obtain ⟨zStar, _, hzStar_max⟩ := Finset.exists_max_image Finset.univ fibCard
    ⟨(0, 0, 0), Finset.mem_univ _⟩
  set M := fibCard zStar
  -- STEP 1: Pure-integer AM-GM fiber bound `27^q₁' * 2^(4*n) ≤ M^4 * 2^(4*(r_x + d_deg)) * 256^q₁'`!
  have hamgm : 27 ^ q₁' * 2 ^ (4 * n) ≤ M ^ 4 * 2 ^ (4 * (r_x + d_deg)) * 256 ^ q₁' := by
    have hsum_wt : 4 * (∑ x : K, binWt (Φ x).2.2) = q₁' * 2 ^ n := by
      have hswap : (∑ x : K, binWt (Φ x).2.2) =
          ∑ t : Fin q₁', (Finset.univ.filter fun x : K => C.evalGate x (eND t).val = 1).card := by
        have hterm : ∀ x : K, binWt (Φ x).2.2 = ∑ t : Fin q₁', if C.evalGate x (eND t).val = 1 then 1 else 0 := fun x => by
          unfold binWt
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          change (if C.evalGate x (eND t).val ≠ 0 then 1 else 0) = if C.evalGate x (eND t).val = 1 then 1 else 0
          rcases f2_eq_zero_or_one (C.evalGate x (eND t).val) with h | h <;> simp [h]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => by rw [Finset.card_filter]
      rw [hswap, Finset.mul_sum]
      have heach : ∀ t : Fin q₁',
          4 * (Finset.univ.filter fun x : K => C.evalGate x (eND t).val = 1).card = 2 ^ n := fun t => by
        rw [nonDegLayer1_card_eq_quarter C (eND t).2, hcardK]
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact amgm_fiber_pure_int hcardK Φ (fun z => hzStar_max z (Finset.mem_univ z)) hsum_wt
  -- STEP 2: 3-Bucket Cauchy–Schwarz on `S := Φ⁻¹(zStar)` whenever `n + 1 ≤ M`!
  have hcs : n + 1 ≤ M → 3 * (n - k) ≤ 2 * q₁' := by
    intro hMn
    by_cases hn0 : n = 0
    · omega
    set S : Finset K := Finset.univ.filter fun x : K => Φ x = zStar
    have hScard : S.card = M := rfl
    have hM2 : 2 ≤ M := by omega
    -- For every `g ∈ L₁'`, count ordered bad pairs `(a, b) ∈ S × S` with `(Lx g a, Rx g a) ≠ (Lx g b, Rx g b)`!
    let badPairSet : Finset (K × K) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    have hcard_badPair : badPairSet.card = M * (M - 1) := by
      have hdiag : ((S ×ˢ S).filter fun p : K × K => p.1 = p.2).card = M := by
        rw [← hScard]
        refine Finset.card_bij (fun p _ => p.1)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          (fun p₁ hp₁ p₂ hp₂ hEq => Prod.ext hEq
            (((Finset.mem_filter.mp hp₁).2.symm.trans hEq).trans (Finset.mem_filter.mp hp₂).2))
          (fun x hx => ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
      have hdisj : Disjoint badPairSet ((S ×ˢ S).filter fun p : K × K => p.1 = p.2) :=
        Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hun : badPairSet ∪ ((S ×ˢ S).filter fun p : K × K => p.1 = p.2) = S ×ˢ S := by
        ext p; simp only [badPairSet, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases heq : p.1 = p.2
          · exact Or.inr ⟨h, heq⟩
          · exact Or.inl ⟨h, heq⟩
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hun, Finset.card_product, hScard, hdiag] at htot
      have hM_mul : M * M = M * (M - 1) + M := by zify [show 1 ≤ M by omega]; ring
      omega
    have hgate_bad : ∀ t : Fin q₁',
        3 * (badPairSet.filter fun p =>
            (C.Lx (eND t).val p.1, C.Rx (eND t).val p.1) ≠ (C.Lx (eND t).val p.2, C.Rx (eND t).val p.2)).card ≤
          2 * M * M := by
      intro t
      set g := (eND t).val
      have hg1 : g ∈ C.depthOneGates := (Finset.mem_filter.mp (eND t).2).1
      -- Partition `S` into buckets by `(Lx g x + Lc g, Rx g x + Rc g) ∈ F2 × F2`!
      let wirePair : K → F2 × F2 := fun x => (C.Lx g x + C.Lc g, C.Rx g x + C.Rc g)
      have hsame_iff : ∀ a b : K, (C.Lx g a, C.Rx g a) = (C.Lx g b, C.Rx g b) ↔ wirePair a = wirePair b := fun a b => by
        simp only [wirePair, Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by rw [h1], by rw [h2]⟩,
          fun ⟨h1, h2⟩ => ⟨add_right_cancel h1, add_right_cancel h2⟩⟩
      rcases f2_eq_zero_or_one (zStar.2.2 t) with hval0 | hval1
      · -- `g(x) = 0` on `S`: `wirePair x ∈ {(0, 0), (0, 1), (1, 0)}` (ONLY 3 buckets)!
        let S00 := S.filter fun x => wirePair x = (0, 0)
        let S01 := S.filter fun x => wirePair x = (0, 1)
        let S10 := S.filter fun x => wirePair x = (1, 0)
        have hpart3 : S00.card + S01.card + S10.card = M := by
          have hd1 : Disjoint S00 S01 := Finset.disjoint_left.mpr fun x h1 h2 => by
            have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; simp at this
          have hd2 : Disjoint (S00 ∪ S01) S10 := Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases Finset.mem_union.mp h1 with h1 | h1
            · have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; simp at this
            · have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; simp at this
          have hun3 : (S00 ∪ S01) ∪ S10 = S := by
            ext x; simp only [S00, S01, S10, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
            · intro hx
              have hgx0 : C.evalGate x g = 0 := by
                have := congrArg (fun z : (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2) => z.2.2 t)
                  (Finset.mem_filter.mp hx).2
                simpa [Φ, g, hval0] using this
              rw [evalGate_depthOne_eq C hg1 x] at hgx0
              rcases f2_eq_zero_or_one (C.Lx g x + C.Lc g) with h1 | h1 <;>
                rcases f2_eq_zero_or_one (C.Rx g x + C.Rc g) with h2 | h2
              · exact Or.inl (Or.inl ⟨hx, Prod.ext h1 h2⟩)
              · exact Or.inl (Or.inr ⟨hx, Prod.ext h1 h2⟩)
              · exact Or.inr ⟨hx, Prod.ext h1 h2⟩
              · rw [h1, h2, mul_one] at hgx0; exact absurd hgx0 one_ne_zero
          rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hun3, hScard]
        -- Good pairs `((S × S) with wirePair p.1 = wirePair p.2)` has card `S00^2 + S01^2 + S10^2`!
        let goodSet := (S ×ˢ S).filter fun p => wirePair p.1 = wirePair p.2
        have hgood_ge : S00.card * S00.card + S01.card * S01.card + S10.card * S10.card ≤ goodSet.card := by
          have hsub : (S00 ×ˢ S00 ∪ S01 ×ˢ S01) ∪ S10 ×ˢ S10 ⊆ goodSet := by
            intro p hp
            simp only [Finset.mem_union, Finset.mem_product, S00, S01, S10, Finset.mem_filter, goodSet] at hp ⊢
            rcases hp with (⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩ | ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩) | ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
            · exact ⟨⟨h1, h2⟩, e1.trans e2.symm⟩
            · exact ⟨⟨h1, h2⟩, e1.trans e2.symm⟩
            · exact ⟨⟨h1, h2⟩, e1.trans e2.symm⟩
          have hd1 : Disjoint (S00 ×ˢ S00) (S01 ×ˢ S01) := Finset.disjoint_left.mpr fun p h1 h2 => by
            have e1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
            have e2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
            have := e1.symm.trans e2; simp at this
          have hd2 : Disjoint (S00 ×ˢ S00 ∪ S01 ×ˢ S01) (S10 ×ˢ S10) := Finset.disjoint_left.mpr fun p h1 h2 => by
            have e2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
            rcases Finset.mem_union.mp h1 with h1 | h1
            · have e1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
              have := e1.symm.trans e2; simp at this
            · have e1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
              have := e1.symm.trans e2; simp at this
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            Finset.card_product, Finset.card_product, Finset.card_product] at hle
          exact hle
        have hbad_disj : Disjoint (badPairSet.filter fun p =>
              (C.Lx g p.1, C.Rx g p.1) ≠ (C.Lx g p.2, C.Rx g p.2)) goodSet :=
          Finset.disjoint_left.mpr fun p h1 h2 =>
            (Finset.mem_filter.mp h1).2 ((hsame_iff p.1 p.2).mpr (Finset.mem_filter.mp h2).2)
        have hbad_add_good : (badPairSet.filter fun p =>
              (C.Lx g p.1, C.Rx g p.1) ≠ (C.Lx g p.2, C.Rx g p.2)).card + goodSet.card ≤ M * M := by
          rw [← Finset.card_union_of_disjoint hbad_disj]
          have hsub : (badPairSet.filter fun p =>
              (C.Lx g p.1, C.Rx g p.1) ≠ (C.Lx g p.2, C.Rx g p.2)) ∪ goodSet ⊆ S ×ˢ S :=
            Finset.union_subset (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
              (Finset.filter_subset _ _)
          exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_product, hScard])
        -- 3-bucket Cauchy–Schwarz: `M^2 ≤ 3 * (S00^2 + S01^2 + S10^2)`!
        have hcs3 : M * M ≤ 3 * (S00.card * S00.card + S01.card * S01.card + S10.card * S10.card) := by
          zify [← hpart3]
          nlinarith [sq_nonneg ((S00.card : ℤ) - S01.card), sq_nonneg ((S01.card : ℤ) - S10.card),
            sq_nonneg ((S10.card : ℤ) - S00.card)]
        have h2MM : 2 * M * M = 2 * (M * M) := by ring
        omega
      · -- `g(x) = 1` on `S`: `wirePair x = (1, 1)` identically, so 0 bad pairs!
        have hempty : (badPairSet.filter fun p =>
            (C.Lx g p.1, C.Rx g p.1) ≠ (C.Lx g p.2, C.Rx g p.2)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp; push Not
          rw [hsame_iff]
          have h11 : ∀ x ∈ S, wirePair x = (1, 1) := fun x hx => by
            have hgx1 : C.evalGate x g = 1 := by
              have := congrArg (fun z : (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2) => z.2.2 t)
                (Finset.mem_filter.mp hx).2
              simpa [Φ, g, hval1] using this
            rw [evalGate_depthOne_eq C hg1 x] at hgx1
            rcases f2_eq_zero_or_one (C.Lx g x + C.Lc g) with h1 | h1 <;>
              rcases f2_eq_zero_or_one (C.Rx g x + C.Rc g) with h2 | h2
            · rw [h1, h2, zero_mul] at hgx1; exact absurd hgx1 zero_ne_one
            · rw [h1, h2, zero_mul] at hgx1; exact absurd hgx1 zero_ne_one
            · rw [h1, h2, mul_zero] at hgx1; exact absurd hgx1 zero_ne_one
            · exact Prod.ext h1 h2
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
          rw [h11 p.1 hp1, h11 p.2 hp2]
        rw [hempty, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    -- Average over all `p ∈ badPairSet` to pick `(a, b)` with `3 * (M - 1) * |Q_bad(a, b)| ≤ 2 * M * q₁'`!
    let badCount : K × K → ℕ := fun p =>
      (Finset.univ.filter fun t : Fin q₁' =>
        (C.Lx (eND t).val p.1, C.Rx (eND t).val p.1) ≠ (C.Lx (eND t).val p.2, C.Rx (eND t).val p.2)).card
    have hsum_bad : 3 * (∑ p ∈ badPairSet, badCount p) ≤ 2 * M * M * q₁' := by
      have hswap : (∑ p ∈ badPairSet, badCount p) =
          ∑ t : Fin q₁', (badPairSet.filter fun p =>
            (C.Lx (eND t).val p.1, C.Rx (eND t).val p.1) ≠ (C.Lx (eND t).val p.2, C.Rx (eND t).val p.2)).card := by
        simp_rw [badCount, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
      calc ∑ t : Fin q₁', 3 * (badPairSet.filter fun p =>
              (C.Lx (eND t).val p.1, C.Rx (eND t).val p.1) ≠ (C.Lx (eND t).val p.2, C.Rx (eND t).val p.2)).card
          ≤ ∑ _t : Fin q₁', (2 * M * M) := Finset.sum_le_sum fun t _ => hgate_bad t
        _ = 2 * M * M * q₁' := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hbp_ne : badPairSet.Nonempty :=
      Finset.card_pos.mp (by rw [hcard_badPair]; exact Nat.mul_pos (by omega) (by omega))
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image badPairSet badCount hbp_ne
    have hp₀_avg : 3 * (M - 1) * badCount p₀ ≤ 2 * M * q₁' := by
      have hmul : M * (3 * (M - 1) * badCount p₀) ≤ M * (2 * M * q₁') := by
        have hle : badPairSet.card * badCount p₀ ≤ ∑ p ∈ badPairSet, badCount p := by
          calc badPairSet.card * badCount p₀ = ∑ _p ∈ badPairSet, badCount p₀ := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ p ∈ badPairSet, badCount p := Finset.sum_le_sum fun p hp => hp₀_min p hp
        rw [hcard_badPair] at hle
        nlinarith
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    -- Set `a := p₀.1`, `b := p₀.2`, `h := a + b ≠ 0`, and linearize ONLY `Q_bad` preserving `h`!
    set a := p₀.1
    set b := p₀.2
    have haS : a ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp₀_mem).1).1
    have hbS : b ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp₀_mem).1).2
    have hab_ne : a ≠ b := (Finset.mem_filter.mp hp₀_mem).2
    have hΦ_eq : Φ a = Φ b := (Finset.mem_filter.mp haS).2.trans (Finset.mem_filter.mp hbS).2.symm
    set h : K := a + b
    have hh_ne : h ≠ 0 := fun h0 => hab_ne (by
      calc a = h + b := by dsimp only [h]; rw [add_assoc, f2_vec_add_self, add_zero]
        _ = b := by rw [h0, zero_add])
    have hah_eq : a + h = b := by dsimp only [h]; rw [← add_assoc, f2_vec_add_self, zero_add]
    let Qbad : Finset (Fin q₁') := Finset.univ.filter fun t : Fin q₁' =>
      (C.Lx (eND t).val a, C.Rx (eND t).val a) ≠ (C.Lx (eND t).val b, C.Rx (eND t).val b)
    let ψ : Fin q₁' → (K →ₗ[F2] F2) := fun t =>
      C.Lx (eND t).val h • C.Rx (eND t).val + C.Rx (eND t).val h • C.Lx (eND t).val
    let W : Submodule F2 K := Qbad.inf (fun t => LinearMap.ker (ψ t))
    have hhW : h ∈ W := by
      rw [mem_finset_inf_ker_iff]; intro t _
      simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [mul_comm (C.Rx (eND t).val h) (C.Lx (eND t).val h), f2_add_self]
    have hdimW : n ≤ Module.finrank F2 W + Qbad.card := finrank_finset_inf_ker_add_card_ge Qbad ψ
    -- Every gate `g : Fin s` is `+h`-invariant on `a + W`!
    have hall_inv : ∀ (idx : ℕ) (hidx : idx < s) (w : W),
        C.evalGateNat (a + w.val + h) idx = C.evalGateNat (a + w.val) idx := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | h idx ih =>
        intro hidx w
        let g : Fin s := ⟨idx, hidx⟩
        change C.evalGate (a + w.val + h) g = C.evalGate (a + w.val) g
        by_cases hg1 : g ∈ C.depthOneGates
        · by_cases hnd : g ∈ L₁'
          · let t : Fin q₁' := eND.symm ⟨g, hnd⟩
            have het : (eND t).val = g := by simp [t]
            have hg_eq_ab : C.evalGate b g = C.evalGate a g := by
              have := congrArg (fun z : (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2) => z.2.2 t) hΦ_eq
              simpa [Φ, het] using this.symm
            have hdiff := depthOne_diff_eq C ((C.gateDepth_eq_one_iff g).mp (Finset.mem_filter.mp hg1).2) a h w.val
            have hdiff0 := depthOne_diff_eq C ((C.gateDepth_eq_one_iff g).mp (Finset.mem_filter.mp hg1).2) a h 0
            rw [add_zero, hah_eq, hg_eq_ab, f2_add_self, map_zero, map_zero, mul_zero, mul_zero,
              add_zero, zero_add] at hdiff0
            have hlin0 : C.Lx g h * C.Rx g w.val + C.Rx g h * C.Lx g w.val = 0 := by
              by_cases ht : t ∈ Qbad
              · have := (mem_finset_inf_ker_iff Qbad ψ w.val).mp w.2 t ht
                simpa [ψ, het] using this
              · have heq_pair : (C.Lx g a, C.Rx g a) = (C.Lx g b, C.Rx g b) := by
                  by_contra hne
                  exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [het] using hne⟩)
                have hLh0 : C.Lx g h = 0 := by
                  have hL := congrArg Prod.fst heq_pair; dsimp only at hL
                  dsimp only [h]; rw [map_add, hL, f2_add_self]
                have hRh0 : C.Rx g h = 0 := by
                  have hR := congrArg Prod.snd heq_pair; dsimp only at hR
                  dsimp only [h]; rw [map_add, hR, f2_add_self]
                simp [hLh0, hRh0]
            rw [hlin0, zero_add, ← hdiff0] at hdiff
            have h2 := congrArg (· + C.evalGate (a + w.val) g) hdiff
            simpa [add_assoc, f2_add_self] using h2
          · have hgdeg : g ∈ Ldeg := Finset.mem_sdiff.mpr ⟨hg1, hnd⟩
            obtain ⟨Ag, cg, hAg⟩ := degLayer1_is_affine C hgdeg
            let j : Fin d_deg := eDeg.symm ⟨g, hgdeg⟩
            have hej : (eDeg j).val = g := by simp [j]
            have hAg_h : Ag h = 0 := by
              have hg_eq : C.evalGate a g = C.evalGate b g := by
                have := congrArg (fun z : (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2) => z.2.1 j) hΦ_eq
                simpa [Φ, hej] using this
              rw [hAg a, hAg b] at hg_eq
              dsimp only [h]; rw [map_add, add_right_cancel hg_eq, f2_add_self]
            rw [hAg, hAg, map_add, hAg_h, add_zero]
        · -- `g ∈ C.depthGeTwoGates`: BOTH `C.Lx g` and `C.Rx g` are in `upperRawXSubspace C`, so they kill `h`!
          have hg2 : g ∈ C.depthGeTwoGates := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hpos := C.gateDepth_pos g
            by_contra hlt; exact hg1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          have hkillU : ∀ ℓ ∈ U, ℓ h = 0 := by
            intro ℓ hℓ
            have hbasis : ∀ i : Fin r_x, (bU i).val h = 0 := fun i => by
              have := congrArg (fun z : (Fin r_x → F2) × (Fin d_deg → F2) × (Fin q₁' → F2) => z.1 i) hΦ_eq
              dsimp only [Φ] at this
              dsimp only [h]; rw [map_add, this, f2_add_self]
            have hrepr := (bU.sum_repr ⟨ℓ, hℓ⟩).symm
            have hval := congrArg Subtype.val hrepr
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
            rw [hval, LinearMap.sum_apply]
            exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.smul_apply, hbasis i, smul_zero]
          have hLh0 : C.Lx g h = 0 := hkillU (C.Lx g) (Submodule.subset_span ⟨g, hg2, Or.inl rfl⟩)
          have hRh0 : C.Rx g h = 0 := hkillU (C.Rx g) (Submodule.subset_span ⟨g, hg2, Or.inr rfl⟩)
          have hLx_eq : C.Lx g (a + w.val + h) = C.Lx g (a + w.val) := by rw [map_add, hLh0, add_zero]
          have hRx_eq : C.Rx g (a + w.val + h) = C.Rx g (a + w.val) := by rw [map_add, hRh0, add_zero]
          rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq,
            AndXorCircuit.evalL, AndXorCircuit.evalL, AndXorCircuit.evalR, AndXorCircuit.evalR,
            hLx_eq, hRx_eq]
          have hLsum : (∑ j : Fin s, C.Lp g j * C.evalGate (a + w.val + h) j) =
              ∑ j : Fin s, C.Lp g j * C.evalGate (a + w.val) j :=
            Finset.sum_congr rfl fun j _ => by
              by_cases hj : j.val < idx
              · exact congrArg (C.Lp g j * ·) (ih j.val hj j.isLt w)
              · rw [C.hLp g j (by show idx ≤ j.val; omega), zero_mul, zero_mul]
          have hRsum : (∑ j : Fin s, C.Rp g j * C.evalGate (a + w.val + h) j) =
              ∑ j : Fin s, C.Rp g j * C.evalGate (a + w.val) j :=
            Finset.sum_congr rfl fun j _ => by
              by_cases hj : j.val < idx
              · exact congrArg (C.Rp g j * ·) (ih j.val hj j.isLt w)
              · rw [C.hRp g j (by show idx ≤ j.val; omega), zero_mul, zero_mul]
          rw [hLsum, hRsum]
    -- Therefore `D_h f|_{a + W}` is constant (`= C.Ox h`), contradicting `IsDirectionalDisperser f k` if `dim W ≥ k`!
    have hconst : ∃ c : F2, ∀ w : W, f (a + w.val + h) + f (a + w.val) = c := by
      refine ⟨C.Ox h, fun w => ?_⟩
      rw [← hcomp, ← hcomp, AndXorCircuit.eval, AndXorCircuit.eval, map_add]
      have hgates : (∑ g : Fin s, C.Op g * C.evalGate (a + w.val + h) g) =
          ∑ g : Fin s, C.Op g * C.evalGate (a + w.val) g :=
        Finset.sum_congr rfl fun g _ => congrArg (C.Op g * ·) (hall_inv g.val g.isLt w)
      rw [hgates]
      have h1 : (C.Ox (a + w.val) + C.Ox h + (∑ g : Fin s, C.Op g * C.evalGate (a + w.val) g) + C.Oc) +
          (C.Ox (a + w.val) + (∑ g : Fin s, C.Op g * C.evalGate (a + w.val) g) + C.Oc) =
          (C.Ox (a + w.val) + C.Ox (a + w.val)) +
          ((∑ g : Fin s, C.Op g * C.evalGate (a + w.val) g) + (∑ g : Fin s, C.Op g * C.evalGate (a + w.val) g)) +
          (C.Oc + C.Oc) + C.Ox h := by ring
      simp only [h1, f2_add_self, zero_add]
    have hdim_lt : Module.finrank F2 W < k := by
      by_contra hge
      exact hf a W h (Nat.le_of_not_lt hge) hhW hh_ne hconst
    have hQbad_ge : n - k + 1 ≤ badCount p₀ := by
      change n - k + 1 ≤ Qbad.card; omega
    -- `n + 1 ≤ M` ⇒ `M * (n - k) ≤ (M - 1) * (n - k + 1)`!
    have hmul : M * (3 * (n - k)) ≤ M * (2 * q₁') := by
      have h1 : M * (n - k) ≤ (M - 1) * (n - k + 1) := by
        zify [show 1 ≤ M by omega, hk]; nlinarith
      have h2 : 3 * (M - 1) * (n - k + 1) ≤ 3 * (M - 1) * badCount p₀ :=
        Nat.mul_le_mul_left _ hQbad_ge
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  refine ⟨⟨M, hamgm, hcs⟩, ?_⟩
  by_cases hMn : n + 1 ≤ M
  · exact Or.inl (hcs hMn)
  · right
    have hM_lt : M < 2 ^ d₀ := lt_of_lt_of_le (by omega : M < n + 1)
      (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (n + 1)))
    have hpow_le : 2 ^ (737 * q₁' + 620 * n) ≤ 2 ^ (620 * (r_x + d_deg + d₀) + 1240 * q₁') := by
      have h155 := Nat.pow_le_pow_left hamgm 155
      have hM4 : M ^ 4 ≤ 2 ^ (4 * d₀) := by
        calc M ^ 4 ≤ (2 ^ d₀) ^ 4 := Nat.pow_le_pow_left (le_of_lt hM_lt) 4
          _ = 2 ^ (4 * d₀) := by rw [← pow_mul, mul_comm]
      have h256 : (256 : ℕ) ^ q₁' = 2 ^ (8 * q₁') := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
      calc 2 ^ (737 * q₁' + 620 * n)
          = (2 ^ 737) ^ q₁' * (2 ^ (4 * n)) ^ 155 := by
            rw [pow_add, ← pow_mul, ← pow_mul, show 4 * n * 155 = 620 * n by ring]
        _ ≤ (27 ^ 155) ^ q₁' * (2 ^ (4 * n)) ^ 155 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cert_amgm_737_155 q₁')
        _ = (27 ^ q₁' * 2 ^ (4 * n)) ^ 155 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 155 q₁']
        _ ≤ (M ^ 4 * 2 ^ (4 * (r_x + d_deg)) * 256 ^ q₁') ^ 155 := h155
        _ ≤ (2 ^ (4 * d₀) * 2 ^ (4 * (r_x + d_deg)) * 2 ^ (8 * q₁')) ^ 155 := by
            rw [h256]
            exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM4)) 155
        _ = 2 ^ (620 * (r_x + d_deg + d₀) + 1240 * q₁') := by
            rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; ring
    have hexp := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
    omega

/-- **Dummy-Gate Elimination (`3 * n + 2 * d_deg ≤ 2 * s + 2 * k`):**
Absorbing all `d_deg := (degLayer1Gates C).card` affine Layer-1 gates into the remaining
`s - d_deg` gates eliminates `d_deg` identically! -/
lemma dummy_gate_elim_disperser_mc_lower_bound [Fintype K] [FiniteDimensional F2 K]
    {s k : ℕ} (C : AndXorCircuit K s) {f : K → F2}
    (hk : k + 1 ≤ Module.finrank F2 K) (hf : IsDirectionalDisperser f k)
    (hcomp : ∀ x : K, C.eval x = f x) :
    3 * Module.finrank F2 K + 2 * (degLayer1Gates C).card ≤ 2 * s + 2 * k := by
  classical
  set D := degLayer1Gates C
  -- Choose affine representations `(Ag g, cg g)` for every `g ∈ D`!
  let Ag : Fin s → (K →ₗ[F2] F2) := fun g =>
    if h : g ∈ D then (degLayer1_is_affine C h).choose else 0
  let cg : Fin s → F2 := fun g =>
    if h : g ∈ D then (degLayer1_is_affine C h).choose_spec.choose else 0
  have hAff : ∀ g ∈ D, ∀ x : K, C.evalGate x g = Ag g x + cg g := fun g hg x => by
    dsimp only [Ag, cg]; rw [dif_pos hg, dif_pos hg]
    exact (degLayer1_is_affine C hg).choose_spec.choose_spec x
  -- Absorb every wire from `g ∈ D` into `Lx, Lc, Rx, Rc, Ox, Oc`, and zero `Lp · g, Rp · g, Op g`!
  let C_abs : AndXorCircuit K s :=
    { Lx := fun i => C.Lx i + ∑ g ∈ D, C.Lp i g • Ag g
      Lp := fun i j => if j ∈ D then 0 else C.Lp i j
      Lc := fun i => C.Lc i + ∑ g ∈ D, C.Lp i g * cg g
      Rx := fun i => C.Rx i + ∑ g ∈ D, C.Rp i g • Ag g
      Rp := fun i j => if j ∈ D then 0 else C.Rp i j
      Rc := fun i => C.Rc i + ∑ g ∈ D, C.Rp i g * cg g
      Ox := C.Ox + ∑ g ∈ D, C.Op g • Ag g
      Op := fun j => if j ∈ D then 0 else C.Op j
      Oc := C.Oc + ∑ g ∈ D, C.Op g * cg g
      hLp := fun i j hij => by by_cases hjD : j ∈ D <;> simp [hjD, C.hLp i j hij]
      hRp := fun i j hij => by by_cases hjD : j ∈ D <;> simp [hjD, C.hRp i j hij] }
  -- Every gate `i ∉ D` computes the EXACT same value in `C_abs` as in `C`!
  have hgate_eq : ∀ (x : K) (k_idx : ℕ) (hk_idx : k_idx < s),
      (⟨k_idx, hk_idx⟩ : Fin s) ∉ D → C_abs.evalGateNat x k_idx = C.evalGateNat x k_idx := by
    intro x k_idx
    induction k_idx using Nat.strong_induction_on with
    | h k_idx ih =>
      intro hk_idx hnotD
      let i : Fin s := ⟨k_idx, hk_idx⟩
      change C_abs.evalGate x i = C.evalGate x i
      rw [AndXorCircuit.evalGate_eq, AndXorCircuit.evalGate_eq,
        AndXorCircuit.evalL, AndXorCircuit.evalL, AndXorCircuit.evalR, AndXorCircuit.evalR]
      have hL : C_abs.Lx i x + (∑ j : Fin s, C_abs.Lp i j * C_abs.evalGate x j) + C_abs.Lc i =
          C.Lx i x + (∑ j : Fin s, C.Lp i j * C.evalGate x j) + C.Lc i := by
        simp only [C_abs, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        have hDsum : (∑ g ∈ D, C.Lp i g * Ag g x) + (∑ g ∈ D, C.Lp i g * cg g) =
            ∑ g ∈ D, C.Lp i g * C.evalGate x g := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g hg => by rw [hAff g hg x]; ring
        have hCsum : (∑ j : Fin s, (if j ∈ D then 0 else C.Lp i j) * C_abs.evalGate x j) =
            ∑ j ∈ Finset.univ \ D, C.Lp i j * C.evalGate x j := by
          have hfilt : (Finset.univ.filter fun j : Fin s => j ∉ D) = Finset.univ \ D := by
            ext j; simp
          rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjD : j ∈ D
          · simp [hjD]
          · rw [if_neg hjD, if_pos hjD]
            by_cases hjlt : j.val < k_idx
            · exact congrArg (C.Lp i j * ·) (ih j.val hjlt j.isLt hjD)
            · rw [C.hLp i j (by show k_idx ≤ j.val; omega), zero_mul, zero_mul]
        have hsplit : (∑ j : Fin s, C.Lp i j * C.evalGate x j) =
            (∑ j ∈ D, C.Lp i j * C.evalGate x j) + (∑ j ∈ Finset.univ \ D, C.Lp i j * C.evalGate x j) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ D)]
        rw [hCsum, hsplit]; linear_combination hDsum
      have hR : C_abs.Rx i x + (∑ j : Fin s, C_abs.Rp i j * C_abs.evalGate x j) + C_abs.Rc i =
          C.Rx i x + (∑ j : Fin s, C.Rp i j * C.evalGate x j) + C.Rc i := by
        simp only [C_abs, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        have hDsum : (∑ g ∈ D, C.Rp i g * Ag g x) + (∑ g ∈ D, C.Rp i g * cg g) =
            ∑ g ∈ D, C.Rp i g * C.evalGate x g := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g hg => by rw [hAff g hg x]; ring
        have hCsum : (∑ j : Fin s, (if j ∈ D then 0 else C.Rp i j) * C_abs.evalGate x j) =
            ∑ j ∈ Finset.univ \ D, C.Rp i j * C.evalGate x j := by
          have hfilt : (Finset.univ.filter fun j : Fin s => j ∉ D) = Finset.univ \ D := by ext j; simp
          rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjD : j ∈ D
          · simp [hjD]
          · rw [if_neg hjD, if_pos hjD]
            by_cases hjlt : j.val < k_idx
            · exact congrArg (C.Rp i j * ·) (ih j.val hjlt j.isLt hjD)
            · rw [C.hRp i j (by show k_idx ≤ j.val; omega), zero_mul, zero_mul]
        have hsplit : (∑ j : Fin s, C.Rp i j * C.evalGate x j) =
            (∑ j ∈ D, C.Rp i j * C.evalGate x j) + (∑ j ∈ Finset.univ \ D, C.Rp i j * C.evalGate x j) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ D)]
        rw [hCsum, hsplit]; linear_combination hDsum
      rw [hL, hR]
  have heval_abs : ∀ x : K, C_abs.eval x = f x := fun x => by
    rw [← hcomp x, AndXorCircuit.eval, AndXorCircuit.eval]
    simp only [C_abs, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hDsum : (∑ g ∈ D, C.Op g * Ag g x) + (∑ g ∈ D, C.Op g * cg g) =
        ∑ g ∈ D, C.Op g * C.evalGate x g := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g hg => by rw [hAff g hg x]; ring
    have hCsum : (∑ j : Fin s, (if j ∈ D then 0 else C.Op j) * C_abs.evalGate x j) =
        ∑ j ∈ Finset.univ \ D, C.Op j * C.evalGate x j := by
      have hfilt : (Finset.univ.filter fun j : Fin s => j ∉ D) = Finset.univ \ D := by ext j; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjD : j ∈ D
      · simp [hjD]
      · rw [if_neg hjD, if_pos hjD]
        exact congrArg (C.Op j * ·) (hgate_eq x j.val j.isLt hjD)
    have hsplit : (∑ j : Fin s, C.Op j * C.evalGate x j) =
        (∑ j ∈ D, C.Op j * C.evalGate x j) + (∑ j ∈ Finset.univ \ D, C.Op j * C.evalGate x j) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ D)]
    rw [hCsum, hsplit]; linear_combination hDsum
  -- Truncate `C_abs` to `A := Finset.univ \ D` (downward closed, `A.card = s - D.card`, `Op = 0` outside `A`)!
  let A : Finset (Fin s) := Finset.univ \ D
  have hA_dc : C_abs.IsDownwardClosed A := by
    intro i _ j hdep
    by_contra hjA
    have hjD : j ∈ D := by simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hjA; exact hjA
    rcases hdep with hL | hR
    · exact hL (by change (if j ∈ D then (0 : F2) else C.Lp i j) = 0; rw [if_pos hjD])
    · exact hR (by change (if j ∈ D then (0 : F2) else C.Rp i j) = 0; rw [if_pos hjD])
  have hA_Op : ∀ g : Fin s, g ∉ A → C_abs.Op g = 0 := fun g hg => by
    have hgD : g ∈ D := by simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hg; exact hg
    change (if g ∈ D then (0 : F2) else C.Op g) = 0; rw [if_pos hgD]
  obtain ⟨C', _, _, _, _, _, hC'_eval, _, _⟩ := exists_truncate_downwardClosed C_abs A hA_dc hA_Op
  have hlb := C'.directional_disperser_mc_lower_bound (by omega) hf (fun x => (hC'_eval x).trans (heval_abs x))
  have hAcard : A.card = s - D.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hDle : D.card ≤ s := le_trans (Finset.card_le_univ D) (by simp)
  omega

/-- **HEADLINE THEOREM 7 (PART 3 — Arbitrary-Unbounded-Depth AM-GM `1.6887 n / 1.7326 n`!):**
With **ZERO depth cap** (`D` up to `Ω(n)`!), **ZERO sink-gate assumption** (`q_sink = 1`), and
**arbitrary gate-to-gate skip edges**, for EVERY `k`-directional affine disperser `f : K → F2`
(`k + 1 ≤ n := finrank F2 K`) and EVERY `AndXorCircuit K s` computing `f`, letting
`r_x := upperRawXRank C`, `d_deg := (degLayer1Gates C).card`, and `d₀ := Nat.log 2 (n + 1) + 1`:
1. **Unconditional (ALL arbitrary-depth circuits, even with degenerate Layer-1 gates):**
   - `1047 * n ≤ 620 * s + 620 * r_x + 1047 * k + 620 * d₀` (`s ≥ (5/2 - h₂(1/4)) n - r_x - ...`),
   - `16887 * n ≤ 10000 * s + 10000 * r_x + 16887 * k + 10000 * d₀` (**`≥ 1.6887 n - r_x - O(k + log n)`** —
     strictly shattering `3/2 n` for ALL strictly layered / `r_x = 0` / `r_x < 0.1887 n` circuits!).
2. **Non-Redundant Layer 1 (`d_deg = 0`):**
   - `1743 * n ≤ 1006 * s + 1240 * r_x + 1743 * k + 1240 * d₀` (`s ≥ (1/h₂(1/4) + 1/2) n - ...`),
   - `17326 * n ≤ 10000 * s + 12327 * r_x + 17326 * k + 12327 * d₀` (**`≥ 1.7326 n - 1.2327 r_x - O(k + log n)`**!). -/
theorem arbitrary_depth_amgm_layer1_entropy_super_three_halves [Fintype K] [FiniteDimensional F2 K]
    {s k : ℕ} (C : AndXorCircuit K s) {f : K → F2}
    (hk : k + 1 ≤ Module.finrank F2 K) (hf : IsDirectionalDisperser f k)
    (hcomp : ∀ x : K, C.eval x = f x) :
    let n := Module.finrank F2 K
    let r_x := upperRawXRank C
    let d₀ := Nat.log 2 (n + 1) + 1
    (1047 * n ≤ 620 * s + 620 * r_x + 1047 * k + 620 * d₀ ∧
     16887 * n ≤ 10000 * s + 10000 * r_x + 16887 * k + 10000 * d₀) ∧
    ((degLayer1Gates C).card = 0 →
      1743 * n ≤ 1006 * s + 1240 * r_x + 1743 * k + 1240 * d₀ ∧
      17326 * n ≤ 10000 * s + 12327 * r_x + 17326 * k + 12327 * d₀) := by
  set n := Module.finrank F2 K
  set q₁' := (nonDegLayer1Gates C).card
  set d_deg := (degLayer1Gates C).card
  set s2 := C.depthGeTwoGates.card
  set r_x := upperRawXRank C
  set d₀ := Nat.log 2 (n + 1) + 1
  have hsum_s : q₁' + d_deg + s2 = s := card_nonDeg_add_deg_add_geTwo C
  have hfloor : n ≤ 2 * s2 + k := universal_depth_ge_two_floor C hf hcomp
  have hdummy : 3 * n + 2 * d_deg ≤ 2 * s + 2 * k :=
    dummy_gate_elim_disperser_mc_lower_bound C hk hf hcomp
  have hdisj := (amgm_layer1_entropy_or_three_bucket_cs C (by omega) hf hcomp).2
  change 3 * (n - k) ≤ 2 * q₁' ∨ 620 * n ≤ 503 * q₁' + 620 * (r_x + d_deg + d₀) at hdisj
  rcases hdisj with hcs | hent
  · refine ⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  · refine ⟨⟨by omega, by omega⟩, fun hd0 => ⟨by omega, by omega⟩⟩

end ArbitraryDepthAMGM

/-! ### 3.2: Arbitrary-Unbounded-Depth Multi-Output `n → n` `2.50 n – 2.833 n` World Records -/

section ArbitraryDepthMultiOutput

/-- Every upward-closed `U` of size `≥ t` contains an upward-closed subset `T ⊆ U` of exact size `t`! -/
lemma exists_upwardClosed_subset_card {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) {U : Finset (Fin s)} (hU : C.IsUpwardClosed U)
    {t : ℕ} (ht : t ≤ U.card) :
    ∃ T : Finset (Fin s), T ⊆ U ∧ C.IsUpwardClosed T ∧ T.card = t := by
  classical
  let A : Finset (Fin s) := Finset.univ \ U
  have hA_dc : C.IsDownwardClosed A := (C.isUpwardClosed_iff_sdiff_isDownwardClosed U).mp hU
  obtain ⟨e, he_topo, he_mem⟩ := C.exists_reindex_downwardClosed A hA_dc
  have hA_card : A.card = s - U.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
  have hU_le : U.card ≤ s := le_trans (Finset.card_le_univ U) (by simp)
  let T : Finset (Fin s) := Finset.univ.filter fun g : Fin s => s - t ≤ (e g).val
  refine ⟨T, ?_, ?_, ?_⟩
  · intro g hg
    have hge : s - t ≤ (e g).val := (Finset.mem_filter.mp hg).2
    by_contra hgU
    have hgA : g ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgU⟩
    have hlt : (e g).val < A.card := (he_mem g).mpr hgA
    omega
  · intro j hj i hdep
    have hge : s - t ≤ (e j).val := (Finset.mem_filter.mp hj).2
    have hlt := he_topo i j hdep
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · have hbij : T.card = (Finset.Ico (s - t) s).card := by
      refine Finset.card_bij (fun g _ => (e g).val)
        (fun g hg => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hg).2, (e g).isLt⟩)
        (fun g₁ _ g₂ _ h => e.injective (Fin.ext h))
        (fun k hk => ⟨e.symm ⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_Ico.mp hk).1⟩, by simp⟩)
    rw [hbij, Nat.card_Ico]; omega

/-- **Upward-Closed Multi-Output Truncation Engine (`multi_output_upward_truncation`):**
For ANY `MultiOutputAndXorCircuit K m s` and ANY upward-closed `T` with `T.card < m`,
rank-nullity on the `m × |T|` output matrix produces a nonzero linear combination `v ≠ 0`
eliminating ALL gates in `T`, yielding a truncated circuit `C' : AndXorCircuit K (s - T.card)`
computing `x ↦ ∑ j, v j * C.evalOut x j` while preserving depths, sinks, cut-sinks, `r_x`, and `d_deg`! -/
lemma multi_output_upward_truncation {K : Type*} [AddCommGroup K] [Module F2 K] {m s : ℕ}
    (C : MultiOutputAndXorCircuit K m s) {T : Finset (Fin s)}
    (hT : C.baseCircuit.IsUpwardClosed T) (hTm : T.card < m) :
    ∃ (v : Fin m → F2) (C' : AndXorCircuit K (Finset.univ \ T).card)
      (emb : Fin (Finset.univ \ T).card ↪ Fin s),
      v ≠ 0 ∧
      (∀ i, emb i ∈ Finset.univ \ T) ∧
      (∀ g ∈ Finset.univ \ T, ∃ i, emb i = g) ∧
      (∀ x : K, C'.eval x = ∑ j : Fin m, v j * C.evalOut x j) ∧
      (∀ i, C'.gateDepth i = C.baseCircuit.gateDepth (emb i)) ∧
      (∀ i, C'.Lx i = C.Lx (emb i) ∧ C'.Rx i = C.Rx (emb i)) ∧
      (∀ i j, C'.Lp i j = C.Lp (emb i) (emb j) ∧ C'.Rp i j = C.Rp (emb i) (emb j)) ∧
      (∀ i, C.baseCircuit.IsSink (emb i) → C'.IsSink i) := by
  classical
  let φ : (Fin m → F2) →ₗ[F2] (T → F2) :=
    { toFun := fun v g => ∑ j : Fin m, v j * C.Op j g.val
      map_add' := fun u v => by funext g; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext g; simp [mul_assoc, Finset.mul_sum] }
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrk
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let C_v : AndXorCircuit K s := C.toSingleOutput v
  let A : Finset (Fin s) := Finset.univ \ T
  have hA_dc : C_v.IsDownwardClosed A := by
    have hbase := (C.baseCircuit.isUpwardClosed_iff_sdiff_isDownwardClosed T).mp hT
    exact hbase
  have hA_Op : ∀ g : Fin s, g ∉ A → C_v.Op g = 0 := fun g hg => by
    have hgT : g ∈ T := by simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hg; exact hg
    have h0 := congrFun (LinearMap.mem_ker.mp hv_ker) ⟨g, hgT⟩
    simpa [φ, C_v, MultiOutputAndXorCircuit.toSingleOutput] using h0
  obtain ⟨C', emb, hmem, hsurj, hLR, hLP, heval, hdep, hsink⟩ :=
    exists_truncate_downwardClosed C_v A hA_dc hA_Op
  refine ⟨v, C', emb, hv_ne, hmem, hsurj, fun x => (heval x).trans (C.toSingleOutput_eval v x),
    fun i => (hdep i).trans (C.toSingleOutput_gateDepth v (emb i)), hLR, hLP,
    fun i hi => hsink i (by rwa [C.toSingleOutput_isSink])⟩

/-- Uniform `(k_n, r - 1)`-DDR for EVERY nonzero linear component `Tr(α * x^{2^{⌊√n⌋+1} - 1})`
on prime `n ≥ 1024` (via `gcd(2^{r+1} - 1, 2^n - 1) = 1` + Module 21)! -/
private lemma prime_n_mersenne_uniform_ddr {n : ℕ} (hn_prime : Nat.Prime n) (hn : 1024 ≤ n)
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
  have hr_lt : r + 1 < n := by
    have hsq := Nat.sqrt_le n
    nlinarith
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
  rcases hdeg with ⟨M_t, deg_t, L_t, c_t, hdeg_t, hrepr⟩
  have hdeg' : IsSumOfAffineProducts (r - 1)
      (fun w' : W' => Algebra.trace F2 K ((β * a + w'.val + β * h) ^ (2 ^ (r + 1) - 1)) +
        Algebra.trace F2 K ((β * a + w'.val) ^ (2 ^ (r + 1) - 1))) := by
    refine ⟨M_t, deg_t, fun i j => (L_t i j).comp invW, c_t, hdeg_t, fun w' => ?_⟩
    have hw_eq : β * (invW w').val = w'.val := by
      change β * (β⁻¹ * w'.val) = w'.val; rw [← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul]
    have heval_eq : Algebra.trace F2 K ((β * a + w'.val + β * h) ^ (2 ^ (r + 1) - 1)) +
        Algebra.trace F2 K ((β * a + w'.val) ^ (2 ^ (r + 1) - 1)) =
        Algebra.trace F2 K (α * (a + (invW w').val + h) ^ (2 ^ (r + 1) - 1)) +
        Algebra.trace F2 K (α * (a + (invW w').val) ^ (2 ^ (r + 1) - 1)) := by
      rw [← hβ_pow, ← mul_pow, ← mul_pow]; simp only [mul_add, hw_eq]
    dsimp only; rw [heval_eq]; exact hrepr (invW w')
  exact hbase_ddr (β * a) W' (β * h) (by rw [hdimW']; exact hdim)
    (Submodule.mem_map.mpr ⟨h, hhW, rfl⟩) (mul_ne_zero hβ_ne hh_ne) hdeg'

/-- The `Finset` of all sink gates (`C.IsSink g`) in an `AndXorCircuit K s`. -/
noncomputable def sinkGates {K : Type*} [AddCommGroup K] [Module F2 K] {s : ℕ}
    (C : AndXorCircuit K s) : Finset (Fin s) := by
  classical exact Finset.univ.filter C.IsSink

/-- **HEADLINE THEOREM 8 (PART 3 — Arbitrary-Unbounded-Depth Multi-Output `n → n` `2.50 n – 2.833 n` World Records!):**
With **ZERO depth cap** and **ZERO sink-gate assumption**, for EVERY prime `n ≥ 1024`, EVERY
`F2`-basis `e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2)`, and EVERY arbitrary-depth
`MultiOutputAndXorCircuit (GaloisField 2 n) n s` computing the explicit permutation
`F_n(x) = x ^ (2 ^ (Nat.sqrt n + 1) - 1)` (`r := Nat.sqrt n`, `k_n = O(n^{3/4})`):
1. **Core World Record (`2.50 n - O(n^{3/4})`):** `5 * n ≤ 2 * s + 2 * k_n + 2`,
2. **Upper-Layer Floor (`s_{≥2} ≥ 1.50 n`):** `3 * n ≤ 2 * C.baseCircuit.depthGeTwoGates.card + k_n + 2`,
3. **Global-Sink Upgrade (Wave 14A — beats `2.50 n` whenever `q_sink > 7/6 n`):**
   `4 * n + 3 * (sinkGates C.baseCircuit).card ≤ 3 * s + 3 * k_n + 3`,
4. **Universal Cut-Sink Antichain Upgrade (Wave 14A) + `(17/6) n ≈ 2.833 n`:**
   - For EVERY upward-closed `U` with `U.card = (n - 1) + (n - (Nat.log 2 n + 1)) / 2`:
     `20 * n + 2 * (C.baseCircuit.cutSinks (Finset.univ \ U)).card ≤ 8 * s + 8 * k_n + 4 * (Nat.log 2 n + 1) + 12`,
   - Whenever `C.baseCircuit.depthGeTwoGates.card ≤ (n - 1) + (n - (Nat.log 2 n + 1)) / 2`:
     `17 * n ≤ 6 * s + 8 * k_n + 3 * (Nat.log 2 n + 1) + 10` (`(17 / 6) n ≈ 2.833 n`!),
5. **AM-GM Sparse-`x`-Skip & Non-Redundant Layer-1 Upgrades (Wave 13A + Wave 14A):**
   - All circuits: `1667 * n ≤ 620 * s + 620 * upperRawXRank C.baseCircuit + 1047 * k_n + 620 * (Nat.log 2 (n + 1) + 1) + 620` (`2.6887 n - r_x`),
   - Non-redundant Layer 1 (`(degLayer1Gates C.baseCircuit).card = 0`):
     `2749 * n ≤ 1006 * s + 1240 * upperRawXRank C.baseCircuit + 1743 * k_n + 1240 * (Nat.log 2 (n + 1) + 1) + 1006` (`2.7326 n - 1.2326 r_x`)! -/
theorem arbitrary_depth_multi_output_five_halves_and_beyond
    {n s : ℕ} (hn_prime : Nat.Prime n) (hn : 1024 ≤ n)
    (e : GaloisField 2 n ≃ₗ[F2] (Fin n → F2))
    (C : MultiOutputAndXorCircuit (GaloisField 2 n) n s)
    (hcomp : ∀ x : GaloisField 2 n, C.evalVec x = e (x ^ (2 ^ (Nat.sqrt n + 1) - 1))) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let d_log := Nat.log 2 n + 1
    let d₀ := Nat.log 2 (n + 1) + 1
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    5 * n ≤ 2 * s + 2 * k_n + 2 ∧
    3 * n ≤ 2 * C.baseCircuit.depthGeTwoGates.card + k_n + 2 ∧
    4 * n + 3 * (sinkGates C.baseCircuit).card ≤ 3 * s + 3 * k_n + 3 ∧
    (∀ U : Finset (Fin s), C.baseCircuit.IsUpwardClosed U →
      U.card = (n - 1) + (n - d_log) / 2 →
      20 * n + 2 * (C.baseCircuit.cutSinks (Finset.univ \ U)).card ≤
        8 * s + 8 * k_n + 4 * d_log + 12) ∧
    (C.baseCircuit.depthGeTwoGates.card ≤ (n - 1) + (n - d_log) / 2 →
      17 * n ≤ 6 * s + 8 * k_n + 3 * d_log + 10) ∧
    1667 * n ≤ 620 * s + 620 * upperRawXRank C.baseCircuit + 1047 * k_n + 620 * d₀ + 620 ∧
    ((degLayer1Gates C.baseCircuit).card = 0 →
      2749 * n ≤ 1006 * s + 1240 * upperRawXRank C.baseCircuit + 1743 * k_n + 1240 * d₀ + 1006) := by
  classical
  let K := GaloisField 2 n
  let _instF : Fintype K := Fintype.ofFinite K
  have hn0 : n ≠ 0 := by omega
  have hfin : Module.finrank F2 K = n := GaloisField.finrank 2 hn0
  set r := Nat.sqrt n
  set w := 2 * r + 4
  set T_p := Nat.sqrt (n / w)
  set k_n := n / (T_p + 1) + T_p * w + r - 1
  set d_log := Nat.log 2 n + 1
  set d₀ := Nat.log 2 (n + 1) + 1
  have hkn_ub : k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n :=
    (prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn).1
  have hkn_lt : k_n + 10 ≤ n := by
    have hr32 : 32 ≤ r := Nat.le_sqrt.mpr (by omega)
    have hr_sq : r * r ≤ n := Nat.sqrt_le n
    have h32r : 32 * r ≤ n := le_trans (Nat.mul_le_mul_right r hr32) hr_sq
    set S := Nat.sqrt (n * (2 * r + 4))
    have h3S : 3 * S ≤ n := by
      by_contra hgt
      have hge : n + 1 ≤ 3 * S := by omega
      have hsq1 : (n + 1) * (n + 1) ≤ (3 * S) * (3 * S) := Nat.mul_le_mul hge hge
      have hS_sq : S * S ≤ n * (2 * r + 4) := Nat.sqrt_le _
      have h9S : (3 * S) * (3 * S) = 9 * (S * S) := by ring
      have h9le : 9 * (S * S) ≤ 9 * (n * (2 * r + 4)) := Nat.mul_le_mul_left 9 hS_sq
      have h2r : 2 * r + 4 ≤ 3 * r := by omega
      have h27 : 9 * (n * (2 * r + 4)) ≤ 27 * (n * r) := by
        calc 9 * (n * (2 * r + 4)) ≤ 9 * (n * (3 * r)) :=
              Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left n h2r)
          _ = 27 * (n * r) := by ring
      have h27n : 27 * (n * r) ≤ n * n := by
        calc 27 * (n * r) = n * (27 * r) := by ring
          _ ≤ n * (32 * r) := Nat.mul_le_mul_left n (by omega)
          _ ≤ n * n := Nat.mul_le_mul_left n h32r
      have hlt : n * n < (n + 1) * (n + 1) := by nlinarith
      omega
    have h96 : 96 * k_n ≤ 67 * n := by
      calc 96 * k_n ≤ 96 * (2 * S + r) := Nat.mul_le_mul_left 96 hkn_ub
        _ = 64 * (3 * S) + 3 * (32 * r) := by ring
        _ ≤ 64 * n + 3 * n := Nat.add_le_add (Nat.mul_le_mul_left 64 h3S) (Nat.mul_le_mul_left 3 h32r)
        _ = 67 * n := by ring
    omega
  -- Helper: any `v ≠ 0` gives a `k_n`-directional disperser `x ↦ ∑ j, v j * C.evalOut x j`!
  have hv_disp : ∀ v : Fin n → F2, v ≠ 0 →
      IsDirectionalDisperser (fun x : K => ∑ j : Fin n, v j * C.evalOut x j) k_n := by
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
    exact (prime_n_mersenne_uniform_ddr hn_prime hn hα_ne).to_disperser
  -- 1. Core World Record (`5 * n ≤ 2 * s + 2 * k_n + 2`)!
  have hs_ge_n1 : n - 1 ≤ s := by
    by_contra hlt
    have hT_all : C.baseCircuit.IsUpwardClosed (Finset.univ : Finset (Fin s)) := fun _ _ _ _ => Finset.mem_univ _
    have hcard_lt : (Finset.univ : Finset (Fin s)).card < n := by simp; omega
    obtain ⟨v, C', _, hv_ne, _, _, hC'_eval, _, _, _, _⟩ :=
      multi_output_upward_truncation C hT_all hcard_lt
    have hlb := C'.directional_disperser_mc_lower_bound (by rw [hfin]; omega) (hv_disp v hv_ne) hC'_eval
    rw [hfin, Finset.sdiff_self, Finset.card_empty] at hlb
    omega
  have h5_2 : 5 * n ≤ 2 * s + 2 * k_n + 2 := by
    have huniv_uc : C.baseCircuit.IsUpwardClosed (Finset.univ : Finset (Fin s)) := fun _ _ _ _ => Finset.mem_univ _
    obtain ⟨T, _, hT_uc, hT_card⟩ := exists_upwardClosed_subset_card C.baseCircuit huniv_uc
      (by simp; omega : n - 1 ≤ (Finset.univ : Finset (Fin s)).card)
    obtain ⟨v, C', _, hv_ne, _, _, hC'_eval, _, _, _, _⟩ :=
      multi_output_upward_truncation C hT_uc (by omega)
    have hlb := C'.directional_disperser_mc_lower_bound (by rw [hfin]; omega) (hv_disp v hv_ne) hC'_eval
    rw [hfin, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
      Finset.card_univ, Fintype.card_fin, hT_card] at hlb
    omega
  -- 2. Upper-Layer Floor (`3 * n ≤ 2 * depthGeTwoGates.card + k_n + 2`)!
  have hge2_uc : C.baseCircuit.IsUpwardClosed C.baseCircuit.depthGeTwoGates :=
    C.baseCircuit.isUpwardClosed_depthGtGates 1
  have hge2_ge_n1 : n - 1 ≤ C.baseCircuit.depthGeTwoGates.card := by
    by_contra hlt
    obtain ⟨v, C', emb, hv_ne, hmem, _, hC'_eval, hdep, _, _, _⟩ :=
      multi_output_upward_truncation C hge2_uc (by omega)
    have hfloor := universal_depth_ge_two_floor C' (hv_disp v hv_ne) hC'_eval
    have hempty : C'.depthGeTwoGates = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have h1 : 1 < C'.gateDepth i := (Finset.mem_filter.mp hi).2
      rw [hdep i] at h1
      exact (Finset.mem_sdiff.mp (hmem i)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    rw [hfin, hempty, Finset.card_empty] at hfloor; omega
  have h3_2_ge2 : 3 * n ≤ 2 * C.baseCircuit.depthGeTwoGates.card + k_n + 2 := by
    obtain ⟨T, hT_sub, hT_uc, hT_card⟩ := exists_upwardClosed_subset_card C.baseCircuit hge2_uc hge2_ge_n1
    obtain ⟨v, C', emb, hv_ne, hmem, hsurj, hC'_eval, hdep, _, _, _⟩ :=
      multi_output_upward_truncation C hT_uc (by omega)
    have hfloor := universal_depth_ge_two_floor C' (hv_disp v hv_ne) hC'_eval
    have hcard_ge2 : C'.depthGeTwoGates.card = C.baseCircuit.depthGeTwoGates.card - (n - 1) := by
      have hbij : C'.depthGeTwoGates.card = (C.baseCircuit.depthGeTwoGates \ T).card := by
        refine Finset.card_bij (fun i _ => emb i) ?_ (fun _ _ _ _ h => emb.injective h) ?_
        · intro i hi
          have h2 : 1 < C.baseCircuit.gateDepth (emb i) := by rw [← hdep i]; exact (Finset.mem_filter.mp hi).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, (Finset.mem_sdiff.mp (hmem i)).2⟩
        · intro g hg
          rcases Finset.mem_sdiff.mp hg with ⟨hg2, hgT⟩
          obtain ⟨i, rfl⟩ := hsurj g (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgT⟩)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdep i]; exact (Finset.mem_filter.mp hg2).2⟩, rfl⟩
      rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hT_card]
    rw [hfin, hcard_ge2] at hfloor; omega
  -- 3. Global-Sink Upgrade (`4 * n + 3 * (sinkGates C.baseCircuit).card ≤ 3 * s + 3 * k_n + 3`)!
  let sinkSet : Finset (Fin s) := sinkGates C.baseCircuit
  have hsink_mem : ∀ g : Fin s, g ∈ sinkSet ↔ C.baseCircuit.IsSink g := fun g => by
    unfold sinkSet sinkGates; simp
  have hsink_bound : 4 * n + 3 * sinkSet.card ≤ 3 * s + 3 * k_n + 3 := by
    by_cases hq : sinkSet.card < n - 1
    · omega
    · obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (by omega : n - 1 ≤ sinkSet.card)
      have hT_uc : C.baseCircuit.IsUpwardClosed T := fun j hj i hdep => by
        have hsink_j : C.baseCircuit.IsSink j := (hsink_mem j).mp (hT_sub hj)
        rcases hdep with hL | hR
        · exact absurd (hsink_j i).1 hL
        · exact absurd (hsink_j i).2 hR
      obtain ⟨v, C', emb, hv_ne, hmem, hsurj, hC'_eval, _, _, _, hsink'⟩ :=
        multi_output_upward_truncation C hT_uc (by omega)
      let S' : Finset (Fin (Finset.univ \ T).card) :=
        Finset.univ.filter fun i => emb i ∈ sinkSet \ T
      have hS'_sink : ∀ i ∈ S', C'.IsSink i := fun i hi =>
        hsink' i ((hsink_mem (emb i)).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).2).1)
      have hS'_card : S'.card = sinkSet.card - (n - 1) := by
        have hbij : S'.card = (sinkSet \ T).card := by
          refine Finset.card_bij (fun i _ => emb i) (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => emb.injective h) ?_
          intro g hg
          obtain ⟨i, rfl⟩ := hsurj g (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hg).2⟩)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
        rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hT_card]
      have hlb := sink_gate_disperser_mc_lower_bound C' (by rw [hfin]; omega) (hv_disp v hv_ne) S' hS'_sink hC'_eval
      have hcardT : (Finset.univ \ T).card = s - (n - 1) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
          Finset.card_univ, Fintype.card_fin, hT_card]
      rw [hfin] at hlb
      have hs_le : sinkSet.card ≤ s := le_trans (Finset.card_le_univ _) (by simp)
      omega
  -- 4. Universal Cut-Sink Antichain Upgrade (`20 * n + 2 * |cutSinks(univ \ U)| ≤ 8 * s + ...`)!
  have hcut_bound : ∀ U : Finset (Fin s), C.baseCircuit.IsUpwardClosed U →
      U.card = (n - 1) + (n - d_log) / 2 →
      20 * n + 2 * (C.baseCircuit.cutSinks (Finset.univ \ U)).card ≤
        8 * s + 8 * k_n + 4 * d_log + 12 := by
    intro U hU hUcard
    obtain ⟨T, hT_sub, hT_uc, hT_card⟩ := exists_upwardClosed_subset_card C.baseCircuit hU (by omega : n - 1 ≤ U.card)
    obtain ⟨v, C', emb, hv_ne, hmem, hsurj, hC'_eval, _, _, hLP, _⟩ :=
      multi_output_upward_truncation C hT_uc (by omega)
    let B' : Finset (Fin (Finset.univ \ T).card) := Finset.univ.filter fun i => emb i ∈ U \ T
    have hB'_uc : C'.IsUpwardClosed B' := by
      intro j hj i hdep
      have hjU : emb j ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).2).1
      have hdepC : C.baseCircuit.Lp (emb i) (emb j) ≠ 0 ∨ C.baseCircuit.Rp (emb i) (emb j) ≠ 0 := by
        rcases hdep with hL | hR
        · exact Or.inl (by change C.Lp (emb i) (emb j) ≠ 0; rw [← (hLP i j).1]; exact hL)
        · exact Or.inr (by change C.Rp (emb i) (emb j) ≠ 0; rw [← (hLP i j).2]; exact hR)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨hU (emb j) hjU (emb i) hdepC, (Finset.mem_sdiff.mp (hmem i)).2⟩⟩
    have hB'_card : B'.card = (n - d_log) / 2 := by
      have hbij : B'.card = (U \ T).card := by
        refine Finset.card_bij (fun i _ => emb i) (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => emb.injective h) ?_
        intro g hg
        obtain ⟨i, rfl⟩ := hsurj g (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hg).2⟩)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
      rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hUcard, hT_card]; omega
    have hcs_le : (C.baseCircuit.cutSinks (Finset.univ \ U)).card ≤ (C'.cutSinks (Finset.univ \ B')).card := by
      let preCS : Finset (Fin (Finset.univ \ T).card) :=
        Finset.univ.filter fun i => emb i ∈ C.baseCircuit.cutSinks (Finset.univ \ U)
      have hbij : (C.baseCircuit.cutSinks (Finset.univ \ U)).card = preCS.card := by
        symm
        refine Finset.card_bij (fun i _ => emb i) (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => emb.injective h) ?_
        intro g hg
        have hgU : g ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).2
        have hgT : g ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hgU (hT_sub h)⟩
        obtain ⟨i, rfl⟩ := hsurj g hgT
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
      rw [hbij]
      refine Finset.card_le_card fun i hi => ?_
      have hg : emb i ∈ C.baseCircuit.cutSinks (Finset.univ \ U) := (Finset.mem_filter.mp hi).2
      have hgU : emb i ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiB => ?_⟩, ?_⟩
      · exact hgU (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiB).2).1
      · intro j hj
        have hj_notB : j ∉ B' := (Finset.mem_sdiff.mp hj).2
        have hj_notU : emb j ∉ U := fun hjU =>
          hj_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_sdiff.mpr ⟨hjU, (Finset.mem_sdiff.mp (hmem j)).2⟩⟩)
        have hcs_g := (Finset.mem_filter.mp hg).2 (emb j) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_notU⟩)
        rw [(hLP j i).1, (hLP j i).2]
        exact hcs_g
    have hlb := cut_sink_antichain_fiber_averaging_mc_lower_bound C' (by rw [hfin]; omega)
      (by rw [hfin]; omega) B' hB'_uc (by rw [hfin]; exact hB'_card) (hv_disp v hv_ne) hC'_eval
    have hcardT : (Finset.univ \ T).card = s - (n - 1) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
        Finset.card_univ, Fintype.card_fin, hT_card]
    rw [hfin] at hlb
    omega
  -- 4b. `(17/6) n ≈ 2.833 n` whenever `depthGeTwoGates.card ≤ (n - 1) + (n - d_log) / 2`!
  have h17_6 : C.baseCircuit.depthGeTwoGates.card ≤ (n - 1) + (n - d_log) / 2 →
      17 * n ≤ 6 * s + 8 * k_n + 3 * d_log + 10 := by
    intro hge2_le
    set M0 := (n - 1) + (n - d_log) / 2
    have hM0_le_s : M0 ≤ s := by
      have hd_log_le : d_log ≤ n := by
        have := Nat.log_lt_of_lt_pow (by omega : n ≠ 0) (Nat.lt_two_pow_self (n := n))
        omega
      omega
    have hcomp_card : (Finset.univ \ C.baseCircuit.depthGeTwoGates).card = s - C.baseCircuit.depthGeTwoGates.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ \ C.baseCircuit.depthGeTwoGates) (n := M0 - C.baseCircuit.depthGeTwoGates.card) (by omega)
    let U : Finset (Fin s) := C.baseCircuit.depthGeTwoGates ∪ E
    have hU_disj : Disjoint C.baseCircuit.depthGeTwoGates E :=
      Finset.disjoint_left.mpr fun g h1 h2 => (Finset.mem_sdiff.mp (hE_sub h2)).2 h1
    have hU_card : U.card = M0 := by
      rw [Finset.card_union_of_disjoint hU_disj, hE_card]; omega
    have hU_uc : C.baseCircuit.IsUpwardClosed U := fun j _ i hdep => by
      have hlt := C.baseCircuit.gateDepth_lt_of_dep hdep
      have hj_pos := C.baseCircuit.gateDepth_pos j
      exact Finset.mem_union_left E (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    -- Every gate in `univ \ U` is depth 1, so ALL of `univ \ U` lies in `cutSinks (univ \ U)`!
    have hcs_all : C.baseCircuit.cutSinks (Finset.univ \ U) = Finset.univ \ U := by
      ext g; simp only [AndXorCircuit.cutSinks, Finset.mem_filter, and_iff_left_iff_imp]
      intro hg j hj
      have hj_d1 : C.baseCircuit.IsDepthOne j := by
        have hj_not2 : j ∉ C.baseCircuit.depthGeTwoGates := fun h =>
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_left E h)
        have hpos := C.baseCircuit.gateDepth_pos j
        have hlt2 : C.baseCircuit.gateDepth j < 2 := by
          by_contra hge; exact hj_not2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        exact (C.baseCircuit.gateDepth_eq_one_iff j).mp (by omega)
      exact hj_d1 g
    have hcs_card : (C.baseCircuit.cutSinks (Finset.univ \ U)).card = s - M0 := by
      rw [hcs_all, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U),
        Finset.card_univ, Fintype.card_fin, hU_card]
    have hcb := hcut_bound U hU_uc hU_card
    rw [hcs_card] at hcb
    dsimp only [M0] at hcb; omega
  -- 5. AM-GM Multi-Output Upgrades (`2.6887 n - r_x` & Non-Redundant `2.7326 n - 1.2326 r_x`)!
  have hamgm_multi :
      1667 * n ≤ 620 * s + 620 * upperRawXRank C.baseCircuit + 1047 * k_n + 620 * d₀ + 620 ∧
      ((degLayer1Gates C.baseCircuit).card = 0 →
        2749 * n ≤ 1006 * s + 1240 * upperRawXRank C.baseCircuit + 1743 * k_n + 1240 * d₀ + 1006) := by
    obtain ⟨T, hT_sub, hT_uc, hT_card⟩ := exists_upwardClosed_subset_card C.baseCircuit hge2_uc hge2_ge_n1
    obtain ⟨v, C', emb, hv_ne, hmem, _, hC'_eval, hdep, hLR, _, _⟩ :=
      multi_output_upward_truncation C hT_uc (by omega)
    have hrx_le : upperRawXRank C' ≤ upperRawXRank C.baseCircuit := by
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
    have hddeg_le : (degLayer1Gates C').card ≤ (degLayer1Gates C.baseCircuit).card := by
      refine Finset.card_le_card_of_injOn (fun i => emb i) ?_ (fun _ _ _ _ h => emb.injective h)
      intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hi1, hi_not_nd⟩
      have he1 : emb i ∈ C.baseCircuit.depthOneGates :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hdep i]; exact (Finset.mem_filter.mp hi1).2⟩
      refine Finset.mem_sdiff.mpr ⟨he1, fun hnd => hi_not_nd ?_⟩
      obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hnd
      exact Finset.mem_filter.mpr ⟨hi1, by rw [(hLR i).1]; exact h1, by rw [(hLR i).2]; exact h2,
        by rw [(hLR i).1, (hLR i).2]; exact h3⟩
    have hT7 := arbitrary_depth_amgm_layer1_entropy_super_three_halves C' (by rw [hfin]; omega)
      (hv_disp v hv_ne) hC'_eval
    have hcard_s' : (Finset.univ \ T).card = s - (n - 1) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
        Finset.card_univ, Fintype.card_fin, hT_card]
    rcases hT7 with ⟨⟨h1, _⟩, h2⟩
    rw [hfin] at h1
    refine ⟨by omega, fun hd0 => ?_⟩
    have hd0' : (degLayer1Gates C').card = 0 := by omega
    have h2' := (h2 hd0').1
    rw [hfin] at h2'; omega
  exact ⟨hkn_ub, h5_2, h3_2_ge2, hsink_bound, hcut_bound, h17_6, hamgm_multi.1, hamgm_multi.2⟩

/-- Factorial modulus `P' := (constDegD M)!` ensuring `Coprime m n'` for ALL `1 ≤ m ≤ d`! -/
def constDegMultiP (M : ℕ) : ℕ := Nat.factorial (constDegD M)
/-- Active field degree `n' := ((n - 1) / P') * P' + 1 ≤ n` (`n' ≡ 1 (mod d!)`). -/
def constDegMultiN' (M n : ℕ) : ℕ := ((n - 1) / constDegMultiP M) * constDegMultiP M + 1

/-- Ore-parameter setup + `IsDirectionalDegResistant` on `GaloisField 2 (constDegMultiN' M n)`
for constant degree `d = constDegD M`. -/
private lemma const_deg_mersenne_ddr_on_n' {M : ℕ} (hM : 1 ≤ M) (n : ℕ)
    (hn : 10 * constDegB M + 2 * constDegMultiP M ≤ n) :
    let T := constDegT M
    let r := constDegR M
    let d := constDegD M
    let B := constDegB M
    let P' := constDegMultiP M
    let n' := constDegMultiN' M n
    let w := n' / (r - 2) + r + 3
    let k' := n' / (T + 1) + T * w + r - 2
    n' ≤ n ∧ n < n' + P' ∧ n' ≠ 0 ∧ 1 ≤ B ∧
    k' + 1 ≤ 2 * (n' / (T + 1)) + B ∧ 2 * k' ≤ n' ∧ 10 ≤ n' ∧
    Nat.Coprime (2 ^ d - 1) (2 ^ n' - 1) ∧
    IsDirectionalDegResistant
      (fun x : GaloisField 2 n' => Algebra.trace F2 (GaloisField 2 n') (x ^ (2 ^ (r + 1) - 1)))
      (k' + 1) (r - 1) := by
  let T := constDegT M
  let r := constDegR M
  let d := constDegD M
  let B := constDegB M
  let P' := constDegMultiP M
  let n' := constDegMultiN' M n
  have hT_def : T = 2 * M + 2 := rfl
  have hr_def : r = T * (T + 1) + 4 := rfl
  have hd_def : d = r + 1 := rfl
  have hB_def : B = T * (r + 3) + r := rfl
  have hP'_def : P' = Nat.factorial d := rfl
  have hn'_def : n' = ((n - 1) / P') * P' + 1 := rfl
  have hn_ge : 10 * B + 2 * P' ≤ n := hn
  have hT_ge4 : 4 ≤ T := by omega
  have hr_ge24 : 24 ≤ r := by
    have : 4 * 5 ≤ T * (T + 1) := Nat.mul_le_mul hT_ge4 (by omega)
    omega
  have hTd : T ≤ d := by
    have : T ≤ T * (T + 1) := Nat.le_mul_of_pos_right T (by omega)
    omega
  have hP'_pos : 1 ≤ P' := Nat.factorial_pos d
  have hB_pos : 1 ≤ B := by omega
  have hn'_le_n : n' ≤ n := by
    have h1 : ((n - 1) / P') * P' ≤ n - 1 := Nat.div_mul_le_self (n - 1) P'
    omega
  have hn_lt : n < n' + P' := by
    have hdiv := Nat.div_add_mod (n - 1) P'
    rw [mul_comm] at hdiv
    have hmod := Nat.mod_lt (n - 1) hP'_pos
    omega
  have hn'_ge_10B : 10 * B ≤ n' := by omega
  have hn'0 : n' ≠ 0 := by omega
  have hcop_all : ∀ m : ℕ, 1 ≤ m → m ≤ d → Nat.Coprime m n' := fun m hm1 hmd => by
    have hmP : m ∣ P' := Nat.dvd_factorial hm1 hmd
    have hm_mul : m ∣ ((n - 1) / P') * P' := dvd_mul_of_dvd_right hmP _
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd1 : Nat.gcd m n' ∣ ((n - 1) / P') * P' := dvd_trans (Nat.gcd_dvd_left m n') hm_mul
    have hdvd2 : Nat.gcd m n' ∣ ((n - 1) / P') * P' + 1 := hn'_def ▸ Nat.gcd_dvd_right m n'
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
    rw [max_eq_right (by dsimp only [w]; omega)]; dsimp only [k']; omega
  have hbridge : n' + 2 * r - 1 ≤ 2 * k' + (r - 2) * (w + 2 - r) := by
    have hw_sub : w + 2 - r = n' / (r - 2) + 5 := by dsimp only [w]; omega
    rw [hw_sub, mul_add]
    have hdiv := Nat.div_add_mod n' (r - 2)
    have hmod := Nat.mod_lt n' (by omega : 0 < r - 2)
    have hr_add : n' + 2 * r - 1 ≤ (r - 2) * (n' / (r - 2)) + (r - 2) * 5 := by omega
    exact le_trans hr_add (Nat.le_add_left _ _)
  have hres := tr_mersenne_isDirectionalDegResistant (n := n') (k' := k') (r := r) (ℓ := ℓ) (w := w) (T := T)
    (by omega) hw_ge hℓ_lo hℓw hk_ge hkn hℓ_hi (by omega)
    (fun m hm1 hmT => hcop_all m hm1 (le_trans hmT hTd)) hOre_ineq hbridge
  have hcop_pow : Nat.Coprime (2 ^ d - 1) (2 ^ n' - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, gcd_two_pow_sub_one, (hcop_all d (by omega) le_rfl).gcd_eq_one]; norm_num
  exact ⟨hn'_le_n, hn_lt, hn'0, hB_pos, hk'_ub, h2k'_le_n', by omega, hcop_pow, hres⟩

/-- **Companion Theorem 8B (All-Integers Constant-Degree Multi-Output `(5/2 - 1/M) n - O(1)`!):**
For EVERY `M ≥ 1` (constant degree `d := constDegD M = 4*M^2 + 10*M + 11`, factorial modulus
`P' := constDegMultiP M = d!`), and EVERY integer `n ≥ 10 * constDegB M + 2 * P'` (odd, even, composite,
or prime!), setting `n' := constDegMultiN' M n ≤ n`, there exists `e : GaloisField 2 n' ≃ₗ[F2] (Fin n' → F2)`
such that EVERY arbitrary-unbounded-depth `MultiOutputAndXorCircuit (Fin n → F2) n' s` computing
`x ↦ e ((e.symm (proj x)) ^ (2 ^ d - 1))` obeys:
  `(5 * M - 2) * n ≤ 2 * M * s + 2 * M * (10 * constDegB M + 4 * P')`
(**`s ≥ (5/2 - 1/M) n - O(1)` for ALL integers `n` at CONSTANT algebraic degree!**). -/
theorem all_n_const_deg_multi_output_five_halves
    {M : ℕ} (hM : 1 ≤ M) (n : ℕ)
    (hn : 10 * constDegB M + 2 * constDegMultiP M ≤ n) :
    ∃ (e : GaloisField 2 (constDegMultiN' M n) ≃ₗ[F2] (Fin (constDegMultiN' M n) → F2)),
      ∀ {s : ℕ} (C : MultiOutputAndXorCircuit (Fin n → F2) (constDegMultiN' M n) s),
        (∀ x : Fin n → F2, C.evalVec x =
          e ((e.symm (fun i : Fin (constDegMultiN' M n) =>
            x ⟨i.val, padIdx_of_le (Nat.factorial_pos (constDegD M)) hn i⟩)) ^
            (2 ^ constDegD M - 1))) →
        (5 * M - 2) * n ≤ 2 * M * s + 2 * M * (10 * constDegB M + 4 * constDegMultiP M) := by
  classical
  let T := constDegT M
  let r := constDegR M
  let d := constDegD M
  let B := constDegB M
  let P' := constDegMultiP M
  let n' := constDegMultiN' M n
  let w := n' / (r - 2) + r + 3
  let k' := n' / (T + 1) + T * w + r - 2
  obtain ⟨_, hn_lt, hn'0, hB_pos, hk'_ub, h2k'_le, hn'10, hcop_pow, hres⟩ := const_deg_mersenne_ddr_on_n' hM n hn
  change k' + 1 ≤ 2 * (n' / (T + 1)) + B at hk'_ub
  change 2 * k' ≤ n' at h2k'_le
  change 10 ≤ n' at hn'10
  have hfinrank_eq : Module.finrank F2 (GaloisField 2 n') = Module.finrank F2 (Fin n' → F2) := by
    rw [GaloisField.finrank 2 hn'0, Module.finrank_fin_fun]
  let e : GaloisField 2 n' ≃ₗ[F2] (Fin n' → F2) := LinearEquiv.ofFinrankEq _ _ hfinrank_eq
  refine ⟨e, fun {s} C hcomp => ?_⟩
  let K' := GaloisField 2 n'
  let _instF : Fintype K' := Fintype.ofFinite K'
  have hfin' : Module.finrank F2 K' = n' := GaloisField.finrank 2 hn'0
  -- Pull back `C` along zero-padding `ι : K' →ₗ[F2] (Fin n → F2)`!
  let pad : (Fin n' → F2) →ₗ[F2] (Fin n → F2) :=
    { toFun := fun v i => if hi : i.val < n' then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v => by funext i; by_cases hi : i.val < n' <;> simp [hi]
      map_smul' := fun c v => by funext i; by_cases hi : i.val < n' <;> simp [hi] }
  let ι : K' →ₗ[F2] (Fin n → F2) := pad.comp e.toLinearMap
  let C_K : MultiOutputAndXorCircuit K' n' s :=
    { Lx := fun i => (C.Lx i).comp ι
      Lp := C.Lp
      Lc := C.Lc
      Rx := fun i => (C.Rx i).comp ι
      Rp := C.Rp
      Rc := C.Rc
      Ox := fun j => (C.Ox j).comp ι
      Op := C.Op
      Oc := C.Oc
      hLp := C.hLp
      hRp := C.hRp }
  have hCK_eval : ∀ x : K', C_K.evalVec x = e (x ^ (2 ^ d - 1)) := fun x => by
    have hgate : ∀ k_idx : ℕ, C_K.baseCircuit.evalGateNat x k_idx = C.baseCircuit.evalGateNat (ι x) k_idx := by
      intro k_idx; induction k_idx using Nat.strong_induction_on with
      | h k_idx ih =>
        rw [AndXorCircuit.evalGateNat, AndXorCircuit.evalGateNat]
        by_cases hk : k_idx < s
        · simp only [hk, ↓reduceDIte]
          have hL : (∑ j : Fin s, if j.val < k_idx then C_K.baseCircuit.Lp ⟨k_idx, hk⟩ j *
                C_K.baseCircuit.evalGateNat x j.val else 0) =
              ∑ j : Fin s, if j.val < k_idx then C.baseCircuit.Lp ⟨k_idx, hk⟩ j *
                C.baseCircuit.evalGateNat (ι x) j.val else 0 :=
            Finset.sum_congr rfl fun j _ => by
              by_cases hj : j.val < k_idx
              · rw [if_pos hj, if_pos hj, ih j.val hj]; rfl
              · rw [if_neg hj, if_neg hj]
          have hR : (∑ j : Fin s, if j.val < k_idx then C_K.baseCircuit.Rp ⟨k_idx, hk⟩ j *
                C_K.baseCircuit.evalGateNat x j.val else 0) =
              ∑ j : Fin s, if j.val < k_idx then C.baseCircuit.Rp ⟨k_idx, hk⟩ j *
                C.baseCircuit.evalGateNat (ι x) j.val else 0 :=
            Finset.sum_congr rfl fun j _ => by
              by_cases hj : j.val < k_idx
              · rw [if_pos hj, if_pos hj, ih j.val hj]; rfl
              · rw [if_neg hj, if_neg hj]
          rw [hL, hR]; rfl
        · simp [hk]
    funext j
    have hvec : C_K.evalOut x j = C.evalOut (ι x) j := by
      unfold MultiOutputAndXorCircuit.evalOut MultiOutputAndXorCircuit.evalGate
      have hsum : (∑ i : Fin s, C_K.Op j i * C_K.baseCircuit.evalGate x i) =
          ∑ i : Fin s, C.Op j i * C.baseCircuit.evalGate (ι x) i :=
        Finset.sum_congr rfl fun i _ => by
          change C.Op j i * C_K.baseCircuit.evalGateNat x i.val = C.Op j i * C.baseCircuit.evalGateNat (ι x) i.val
          rw [hgate i.val]
      rw [hsum]; rfl
    change C_K.evalOut x j = _
    rw [hvec]
    have hc := congrFun (hcomp (ι x)) j
    dsimp only [MultiOutputAndXorCircuit.evalVec] at hc
    rw [hc]
    have hproj : (fun i : Fin n' => ι x ⟨i.val, padIdx_of_le (Nat.factorial_pos (constDegD M)) hn i⟩) = e x := by
      funext i
      change (if hi : i.val < n' then e x ⟨i.val, hi⟩ else 0) = e x i
      rw [dif_pos i.isLt]
    rw [hproj, e.symm_apply_apply]
  have hv_disp : ∀ v : Fin n' → F2, v ≠ 0 →
      IsDirectionalDisperser (fun x : K' => ∑ j : Fin n', v j * C_K.evalOut x j) (k' + 1) := by
    intro v hv_ne
    let linV : K' →ₗ[F2] F2 :=
      { toFun := fun y => ∑ j : Fin n', v j * e y j
        map_add' := fun y₁ y₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y => by simp [map_smul, mul_left_comm, Finset.mul_sum] }
    obtain ⟨α, hα_eq⟩ := exists_trace_repr_linear hn'0 linV
    have hα_ne : α ≠ 0 := by
      intro hα0; apply hv_ne; funext j₀
      have h0 : linV (e.symm (Pi.single j₀ 1)) = 0 := by rw [hα_eq, hα0, zero_mul, map_zero]
      change (∑ j : Fin n', v j * e (e.symm (Pi.single j₀ 1)) j) = 0 at h0
      rw [e.apply_symm_apply, Finset.sum_eq_single j₀] at h0
      · simpa using h0
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    obtain ⟨β, hβ_ne, hβ_pow⟩ := exists_pow_eq_of_coprime_galoisField hn'0 hcop_pow hα_ne
    have hfn : (fun x : K' => ∑ j : Fin n', v j * C_K.evalOut x j) =
        fun x : K' => Algebra.trace F2 K' ((β * x) ^ (2 ^ d - 1)) := funext fun x => by
      have h1 : (∑ j : Fin n', v j * C_K.evalOut x j) = ∑ j : Fin n', v j * e (x ^ (2 ^ d - 1)) j :=
        Finset.sum_congr rfl fun j _ => by
          have := congrFun (hCK_eval x) j; dsimp only [MultiOutputAndXorCircuit.evalVec] at this; rw [this]
      rw [h1]
      change linV (x ^ (2 ^ d - 1)) = _
      rw [hα_eq, ← hβ_pow, ← mul_pow]
    rw [hfn]
    intro a W h hdim hhW hh_ne hc
    rcases hc with ⟨c, hc⟩
    let mulβ : K' →ₗ[F2] K' := LinearMap.mulLeft F2 β
    have hmulβ_inj : Function.Injective mulβ := fun x y hxy => mul_left_cancel₀ hβ_ne hxy
    let W' : Submodule F2 K' := W.map mulβ
    have hdimW' : Module.finrank F2 W' = Module.finrank F2 W := by
      have hker : LinearMap.ker (mulβ.comp W.subtype) = ⊥ :=
        LinearMap.ker_eq_bot.mpr (hmulβ_inj.comp W.injective_subtype)
      have hrange : LinearMap.range (mulβ.comp W.subtype) = W' := by
        ext y; simp only [W', LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
          Submodule.coe_subtype, Subtype.exists, exists_prop]
      have h1 := LinearMap.finrank_range_add_finrank_ker (mulβ.comp W.subtype)
      rw [hrange, hker, finrank_bot, add_zero] at h1; exact h1
    exact hres.to_disperser (β * a) W' (β * h) (by rw [hdimW']; exact hdim)
      (Submodule.mem_map.mpr ⟨h, hhW, rfl⟩) (mul_ne_zero hβ_ne hh_ne) ⟨c, fun w' => by
      rcases Submodule.mem_map.mp w'.2 with ⟨w, hw, hw_eq⟩
      have := hc ⟨w, hw⟩
      dsimp only at this ⊢
      rw [mul_add, mul_add] at this
      have hbw : β * w = w'.val := hw_eq
      rwa [hbw] at this⟩
  have h5_2 : 5 * n' ≤ 2 * s + 2 * (k' + 1) + 2 := by
    have huniv_uc : C_K.baseCircuit.IsUpwardClosed (Finset.univ : Finset (Fin s)) := fun _ _ _ _ => Finset.mem_univ _
    by_cases hs_lt : s < n'
    · obtain ⟨v, C', _, hv_ne, _, _, hC'_eval, _, _, _, _⟩ :=
        multi_output_upward_truncation C_K huniv_uc (by simp; exact hs_lt)
      have hlb := C'.directional_disperser_mc_lower_bound (by rw [hfin']; omega) (hv_disp v hv_ne) hC'_eval
      rw [hfin', Finset.sdiff_self, Finset.card_empty] at hlb
      change 3 * n' ≤ 2 * (0 + (k' + 1)) at hlb
      omega
    · obtain ⟨T_s, _, hT_uc, hT_card⟩ := exists_upwardClosed_subset_card C_K.baseCircuit huniv_uc
        (by simp; omega : n' - 1 ≤ (Finset.univ : Finset (Fin s)).card)
      obtain ⟨v, C', _, hv_ne, _, _, hC'_eval, _, _, _, _⟩ :=
        multi_output_upward_truncation C_K hT_uc (by omega)
      have hlb := C'.directional_disperser_mc_lower_bound (by rw [hfin']; omega) (hv_disp v hv_ne) hC'_eval
      rw [hfin', Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T_s),
        Finset.card_univ, Fintype.card_fin, hT_card] at hlb
      change 3 * n' ≤ 2 * (s - (n' - 1) + (k' + 1)) at hlb
      omega
  -- Convert `5 * n' ≤ 2 * s + 2 * (k' + 1) + 2` to `(5 * M - 2) * n ≤ 2 * M * s + 2 * M * (10 * B + 4 * P')`!
  have hM_div : 2 * M * (n' / (T + 1)) ≤ n' := by
    have h1 : (n' / (T + 1)) * (T + 1) ≤ n' := Nat.div_mul_le_self n' (T + 1)
    have h2 : 2 * M ≤ T + 1 := by dsimp only [T, constDegT]; omega
    calc 2 * M * (n' / (T + 1)) = (n' / (T + 1)) * (2 * M) := by ring
      _ ≤ (n' / (T + 1)) * (T + 1) := Nat.mul_le_mul_left _ h2
      _ ≤ n' := h1
  have h_s1 : (5 * M - 2) * n ≤ (5 * M - 2) * (n' + P') := Nat.mul_le_mul_left _ (le_of_lt hn_lt)
  have h_s2 : (5 * M - 2) * (n' + P') + 2 * n' = 5 * M * n' + (5 * M - 2) * P' := by
    rw [mul_add, add_right_comm, ← add_mul, Nat.sub_add_cancel (by omega : 2 ≤ 5 * M)]
  have h_s3 : 5 * M * n' ≤ 2 * M * s + 2 * M * (k' + 1) + 2 * M := by
    calc 5 * M * n' = M * (5 * n') := by ring
      _ ≤ M * (2 * s + 2 * (k' + 1) + 2) := Nat.mul_le_mul_left M h5_2
      _ = 2 * M * s + 2 * M * (k' + 1) + 2 * M := by ring
  have h_s4 : 2 * M * (k' + 1) ≤ 2 * n' + 2 * M * B := by
    calc 2 * M * (k' + 1) ≤ 2 * M * (2 * (n' / (T + 1)) + B) := Nat.mul_le_mul_left _ hk'_ub
      _ = 2 * (2 * M * (n' / (T + 1))) + 2 * M * B := by ring
      _ ≤ 2 * n' + 2 * M * B := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hM_div) _
  have h_s5 : (5 * M - 2) * P' ≤ 5 * M * P' := Nat.mul_le_mul_right P' (Nat.sub_le _ _)
  have h_s6 : 2 * M * B + 2 * M + 5 * M * P' ≤ 2 * M * (10 * B + 4 * P') := by
    have h1 : 2 * M ≤ 2 * M * B := Nat.le_mul_of_pos_right _ hB_pos
    have h2 : 5 * M * P' ≤ 8 * M * P' := Nat.mul_le_mul_right P' (Nat.mul_le_mul_right M (by decide))
    have h3 : 2 * M * (10 * B + 4 * P') = 10 * (2 * M * B) + 8 * M * P' := by ring
    omega
  change (5 * M - 2) * n ≤ 2 * M * s + 2 * M * (10 * B + 4 * P')
  omega

end ArbitraryDepthMultiOutput

/-! ### 3.3: Universal High-Fan-Out Downward-Closure Structural Floor (Upgraded with Module 32!) -/

section HighFanoutStructuralFloor

variable {K : Type*} [AddCommGroup K] [Module F2 K]

/-- Number of outgoing consumer wires (left gate inputs + right gate inputs + output wire)
leaving gate `j` in an arbitrary-depth `AndXorCircuit K s`. -/
def wireFanout {s : ℕ} (C : AndXorCircuit K s) (j : Fin s) : ℕ :=
  (Finset.univ.filter fun i : Fin s => C.Lp i j ≠ 0).card +
  (Finset.univ.filter fun i : Fin s => C.Rp i j ≠ 0).card +
  if C.Op j ≠ 0 then 1 else 0

/-- `H : Finset (Fin s)` is a downward-closed gate set containing EVERY gate of `wireFanout ≥ 2`
(i.e. all gates outside `H` have fan-out `≤ 1`, forming a forest of shared-variable formulas!). -/
def IsHighFanoutClosure {s : ℕ} (C : AndXorCircuit K s) (H : Finset (Fin s)) : Prop :=
  C.IsDownwardClosed H ∧ ∀ j : Fin s, 2 ≤ wireFanout C j → j ∈ H

private lemma wireFanout_reindex {s : ℕ} (C : AndXorCircuit K s) (e : Fin s ≃ Fin s)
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

/-- Helper: fold a list of `SharedMultFormula`s with `.xor`. -/
private def xorFormulaList {U : Type*} [AddCommGroup U] [Module F2 U]
    (base : SharedMultFormula U) : List (SharedMultFormula U) → SharedMultFormula U
  | [] => base
  | F :: Fs => SharedMultFormula.xor F (xorFormulaList base Fs)

private lemma xorFormulaList_eval {U : Type*} [AddCommGroup U] [Module F2 U]
    (base : SharedMultFormula U) (Fs : List (SharedMultFormula U)) (x : U) :
    (xorFormulaList base Fs).eval x = base.eval x + (Fs.map fun F => F.eval x).sum := by
  induction Fs with
  | nil => simp [xorFormulaList]
  | cons F Fs ih => simp only [xorFormulaList, SharedMultFormula.eval, List.map_cons, List.sum_cons, ih]; ring

private lemma xorFormulaList_andSize {U : Type*} [AddCommGroup U] [Module F2 U]
    (base : SharedMultFormula U) (Fs : List (SharedMultFormula U)) :
    (xorFormulaList base Fs).andSize = base.andSize + (Fs.map SharedMultFormula.andSize).sum := by
  induction Fs with
  | nil => simp [xorFormulaList]
  | cons F Fs ih => simp only [xorFormulaList, SharedMultFormula.andSize, List.map_cons, List.sum_cons, ih]; omega

/-- Sequential linearization of the first `t ≤ s` gates on a linear subspace `W ≤ K` of
codimension `≤ t`! -/
private lemma exists_linearize_prefix [FiniteDimensional F2 K] {s : ℕ}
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
    -- On `W`, both `evalL · g` and `evalR · g` are affine!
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
    -- Restrict to `W' := (ker Lg).map W.subtype` (codim +1), killing `Lg` so `evalGate · g` is affine!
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

/-- **Linearizing `H` Turns Every High-Fanout-Closure Complement into a `SharedMultFormula` of Size `≤ s - |H|`!**
Uses the 5-line algebraic fan-out sum cancellation (`F.andSize + ∑_{j ≥ h} a_j = (s - h) + ∑_{k ≥ h} fanout(k) * a_k`)! -/
lemma high_fanout_closure_to_sharedMultFormula [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {H : Finset (Fin s)}
    (hH : IsHighFanoutClosure C H) :
    ∃ (W : Submodule F2 K) (F : SharedMultFormula W),
      Module.finrank F2 K ≤ Module.finrank F2 W + H.card ∧
      F.andSize ≤ s - H.card ∧
      ∀ w : W, F.eval w = C.eval w.val := by
  classical
  obtain ⟨e, he_topo, he_mem⟩ := C.exists_reindex_downwardClosed H hH.1
  let C1 : AndXorCircuit K s := C.reindex e he_topo
  set h := H.card
  have hh_le_s : h ≤ s := le_trans (Finset.card_le_univ H) (by simp)
  -- Every gate `j` with `h ≤ j.val` has `wireFanout C1 j ≤ 1`!
  have hfan_le1 : ∀ j : Fin s, h ≤ j.val → wireFanout C1 j ≤ 1 := by
    intro j hj
    rw [wireFanout_reindex C e he_topo j]
    by_contra hgt
    have hmemH : e.symm j ∈ H := hH.2 (e.symm j) (by omega)
    have hlt := (he_mem (e.symm j)).mpr hmemH
    rw [e.apply_symm_apply] at hlt; omega
  -- Linearize the prefix `{0, ..., h - 1}` on `W ≤ K` (`codim W ≤ h`)!
  obtain ⟨W, A, c, hdim, haff⟩ := exists_linearize_prefix C1 h hh_le_s
  -- Recursively unfold each gate `k < s` into a `SharedMultFormula W` (`andSize = 0` for `k < h`)!
  let buildGate : ℕ → SharedMultFormula W :=
    WellFounded.fix Nat.lt_wfRel.wf fun k rec =>
      if hk : k < s then
        if hkh : k < h then
          SharedMultFormula.aff (A ⟨k, hk⟩) (c ⟨k, hk⟩)
        else
          let g : Fin s := ⟨k, hk⟩
          let Llist : List (SharedMultFormula W) :=
            (List.finRange s).filterMap fun j =>
              if hj : j.val < k ∧ C1.Lp g j ≠ 0 then some (rec j.val hj.1) else none
          let Rlist : List (SharedMultFormula W) :=
            (List.finRange s).filterMap fun j =>
              if hj : j.val < k ∧ C1.Rp g j ≠ 0 then some (rec j.val hj.1) else none
          SharedMultFormula.mul
            (xorFormulaList (SharedMultFormula.aff ((C1.Lx g).comp W.subtype) (C1.Lc g)) Llist)
            (xorFormulaList (SharedMultFormula.aff ((C1.Rx g).comp W.subtype) (C1.Rc g)) Rlist)
      else SharedMultFormula.aff 0 0
  -- Helper for summing a function over `filterMap` of `List.finRange s`!
  have hfilterMap_sum_nat : ∀ (P : Fin s → Prop) [DecidablePred P] (F : Fin s → SharedMultFormula W),
      (((List.finRange s).filterMap fun j => if P j then some (F j) else none).map
        SharedMultFormula.andSize).sum =
      ∑ j : Fin s, if P j then (F j).andSize else 0 := by
    intro P _ F
    have hlist : ∀ l : List (Fin s),
        ((l.filterMap fun j => if P j then some (F j) else none).map SharedMultFormula.andSize).sum =
        (l.map fun j => if P j then (F j).andSize else 0).sum := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        by_cases ha : P a <;> simp [ha, ih]
    rw [hlist, ← Fin.sum_univ_def]
  have hfilterMap_sum_f2 : ∀ (P : Fin s → Prop) [DecidablePred P] (F : Fin s → SharedMultFormula W) (w : W),
      (((List.finRange s).filterMap fun j => if P j then some (F j) else none).map
        fun G => G.eval w).sum =
      ∑ j : Fin s, if P j then (F j).eval w else 0 := by
    intro P _ F w
    have hlist : ∀ l : List (Fin s),
        ((l.filterMap fun j => if P j then some (F j) else none).map fun G => G.eval w).sum =
        (l.map fun j => if P j then (F j).eval w else 0).sum := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        by_cases ha : P a <;> simp [ha, ih]
    rw [hlist, ← Fin.sum_univ_def]
  -- Unfold `buildGate k` for `k < s` cleanly!
  have hbuild_lt : ∀ (k : ℕ) (hk : k < s) (hkh : k < h),
      buildGate k = SharedMultFormula.aff (A ⟨k, hk⟩) (c ⟨k, hk⟩) := fun k hk hkh => by
    dsimp only [buildGate]; rw [WellFounded.fix_eq, dif_pos hk, dif_pos hkh]
  have hbuild_ge : ∀ (k : ℕ) (hk : k < s) (hkh : ¬ k < h),
      buildGate k = SharedMultFormula.mul
        (xorFormulaList (SharedMultFormula.aff ((C1.Lx ⟨k, hk⟩).comp W.subtype) (C1.Lc ⟨k, hk⟩))
          ((List.finRange s).filterMap fun j => if j.val < k ∧ C1.Lp ⟨k, hk⟩ j ≠ 0 then some (buildGate j.val) else none))
        (xorFormulaList (SharedMultFormula.aff ((C1.Rx ⟨k, hk⟩).comp W.subtype) (C1.Rc ⟨k, hk⟩))
          ((List.finRange s).filterMap fun j => if j.val < k ∧ C1.Rp ⟨k, hk⟩ j ≠ 0 then some (buildGate j.val) else none)) := by
    intro k hk hkh
    dsimp only [buildGate]; rw [WellFounded.fix_eq, dif_pos hk, dif_neg hkh]; congr 1
  -- Semantic agreement: `(buildGate j.val).eval w = C1.evalGate w.val j`!
  have hbuild_eval : ∀ (k : ℕ) (hk : k < s) (w : W),
      (buildGate k).eval w = C1.evalGate w.val ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk w
      by_cases hkh : k < h
      · rw [hbuild_lt k hk hkh, SharedMultFormula.eval, haff ⟨k, hk⟩ hkh w]
      · rw [hbuild_ge k hk hkh, SharedMultFormula.eval, xorFormulaList_eval, xorFormulaList_eval,
          SharedMultFormula.eval, SharedMultFormula.eval,
          hfilterMap_sum_f2 _ (fun j => buildGate j.val) w,
          hfilterMap_sum_f2 _ (fun j => buildGate j.val) w,
          AndXorCircuit.evalGate_eq, AndXorCircuit.evalL, AndXorCircuit.evalR]
        have hLsum : (∑ j : Fin s, if j.val < k ∧ C1.Lp ⟨k, hk⟩ j ≠ 0 then (buildGate j.val).eval w else 0) =
            ∑ j : Fin s, C1.Lp ⟨k, hk⟩ j * C1.evalGate w.val j :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hcond : j.val < k ∧ C1.Lp ⟨k, hk⟩ j ≠ 0
            · rw [if_pos hcond, ih j.val hcond.1 j.isLt w,
                (f2_eq_zero_or_one (C1.Lp ⟨k, hk⟩ j)).resolve_left hcond.2, one_mul]
            · rw [if_neg hcond]
              by_cases hjlt : j.val < k
              · have h0 : C1.Lp ⟨k, hk⟩ j = 0 := by by_contra hne; exact hcond ⟨hjlt, hne⟩
                rw [h0, zero_mul]
              · rw [C1.hLp ⟨k, hk⟩ j (by show k ≤ j.val; omega), zero_mul]
        have hRsum : (∑ j : Fin s, if j.val < k ∧ C1.Rp ⟨k, hk⟩ j ≠ 0 then (buildGate j.val).eval w else 0) =
            ∑ j : Fin s, C1.Rp ⟨k, hk⟩ j * C1.evalGate w.val j :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hcond : j.val < k ∧ C1.Rp ⟨k, hk⟩ j ≠ 0
            · rw [if_pos hcond, ih j.val hcond.1 j.isLt w,
                (f2_eq_zero_or_one (C1.Rp ⟨k, hk⟩ j)).resolve_left hcond.2, one_mul]
            · rw [if_neg hcond]
              by_cases hjlt : j.val < k
              · have h0 : C1.Rp ⟨k, hk⟩ j = 0 := by by_contra hne; exact hcond ⟨hjlt, hne⟩
                rw [h0, zero_mul]
              · rw [C1.hRp ⟨k, hk⟩ j (by show k ≤ j.val; omega), zero_mul]
        rw [hLsum, hRsum]; simp only [LinearMap.comp_apply, Submodule.coe_subtype]; ring
  -- Build output formula `F_out`!
  let F_out : SharedMultFormula W :=
    xorFormulaList (SharedMultFormula.aff (C1.Ox.comp W.subtype) C1.Oc)
      ((List.finRange s).filterMap fun j => if C1.Op j ≠ 0 then some (buildGate j.val) else none)
  have hF_eval : ∀ w : W, F_out.eval w = C.eval w.val := fun w => by
    rw [← C.reindex_eval e he_topo w.val]
    change F_out.eval w = C1.eval w.val
    rw [xorFormulaList_eval, SharedMultFormula.eval, hfilterMap_sum_f2 _ (fun j => buildGate j.val) w,
      AndXorCircuit.eval]
    have hOsum : (∑ j : Fin s, if C1.Op j ≠ 0 then (buildGate j.val).eval w else 0) =
        ∑ j : Fin s, C1.Op j * C1.evalGate w.val j :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hj : C1.Op j ≠ 0
        · rw [if_pos hj, hbuild_eval j.val j.isLt w, (f2_eq_zero_or_one (C1.Op j)).resolve_left hj, one_mul]
        · push Not at hj; rw [if_neg (not_not.mpr hj), hj, zero_mul]
    rw [hOsum]; simp only [LinearMap.comp_apply, Submodule.coe_subtype]; ring
  -- 5-line algebraic fan-out sum cancellation proving `F_out.andSize ≤ s - h`!
  let aSize : Fin s → ℕ := fun j => (buildGate j.val).andSize
  have ha_lt : ∀ j : Fin s, j.val < h → aSize j = 0 := fun j hj => by
    dsimp only [aSize]; rw [hbuild_lt j.val j.isLt hj]; rfl
  have ha_ge : ∀ j : Fin s, ¬ j.val < h →
      aSize j = 1 + (∑ k : Fin s, if C1.Lp j k ≠ 0 then aSize k else 0) +
        (∑ k : Fin s, if C1.Rp j k ≠ 0 then aSize k else 0) := fun j hj => by
    dsimp only [aSize]
    rw [hbuild_ge j.val j.isLt hj, SharedMultFormula.andSize, xorFormulaList_andSize, xorFormulaList_andSize,
      SharedMultFormula.andSize, SharedMultFormula.andSize, zero_add, zero_add,
      hfilterMap_sum_nat _ (fun k => buildGate k.val), hfilterMap_sum_nat _ (fun k => buildGate k.val)]
    have hL : (∑ k : Fin s, if k.val < j.val ∧ C1.Lp j k ≠ 0 then aSize k else 0) =
        ∑ k : Fin s, if C1.Lp j k ≠ 0 then aSize k else 0 :=
      Finset.sum_congr rfl fun k _ => by
        by_cases hLne : C1.Lp j k ≠ 0
        · have hkj : k.val < j.val := by
            by_contra hle; exact hLne (C1.hLp j k (by omega))
          rw [if_pos ⟨hkj, hLne⟩, if_pos hLne]
        · rw [if_neg (fun h => hLne h.2), if_neg hLne]
    have hR : (∑ k : Fin s, if k.val < j.val ∧ C1.Rp j k ≠ 0 then aSize k else 0) =
        ∑ k : Fin s, if C1.Rp j k ≠ 0 then aSize k else 0 :=
      Finset.sum_congr rfl fun k _ => by
        by_cases hRne : C1.Rp j k ≠ 0
        · have hkj : k.val < j.val := by
            by_contra hle; exact hRne (C1.hRp j k (by omega))
          rw [if_pos ⟨hkj, hRne⟩, if_pos hRne]
        · rw [if_neg (fun h => hRne h.2), if_neg hRne]
    dsimp only [aSize] at hL hR; rw [hL, hR]; omega
  have hF_size_eq : F_out.andSize = ∑ k : Fin s, if C1.Op k ≠ 0 then aSize k else 0 := by
    dsimp only [F_out]; rw [xorFormulaList_andSize, SharedMultFormula.andSize, zero_add,
      hfilterMap_sum_nat _ (fun k => buildGate k.val)]
  -- Sum `ha_ge` over all `j` with `h ≤ j.val` and add `F_out.andSize`!
  let hiSet : Finset (Fin s) := Finset.univ.filter fun j : Fin s => ¬ j.val < h
  have hhi_card : hiSet.card = s - h := by
    have hbij : hiSet.card = (Finset.Ico h s).card :=
      Finset.card_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega, j.isLt⟩)
        (fun j₁ _ j₂ _ hEq => Fin.ext hEq)
        (fun k hk => ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  have hsum_hi : (∑ j ∈ hiSet, aSize j) = ∑ j : Fin s, aSize j := by
    refine Finset.sum_subset (Finset.subset_univ hiSet) fun j _ hj => ?_
    have hjlt : j.val < h := by
      by_contra hge; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    exact ha_lt j hjlt
  have hsum_balance : F_out.andSize + (∑ j : Fin s, aSize j) ≤
      (s - h) + ∑ k : Fin s, wireFanout C1 k * aSize k := by
    have h1 : (∑ j ∈ hiSet, aSize j) =
        (s - h) + (∑ j ∈ hiSet, ∑ k : Fin s, if C1.Lp j k ≠ 0 then aSize k else 0) +
          (∑ j ∈ hiSet, ∑ k : Fin s, if C1.Rp j k ≠ 0 then aSize k else 0) := by
      rw [Finset.sum_congr rfl fun j hj => ha_ge j (Finset.mem_filter.mp hj).2,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hhi_card]
    rw [← hsum_hi, h1]
    have hL_le : (∑ j ∈ hiSet, ∑ k : Fin s, if C1.Lp j k ≠ 0 then aSize k else 0) ≤
        ∑ k : Fin s, (Finset.univ.filter fun j : Fin s => C1.Lp j k ≠ 0).card * aSize k := by
      calc (∑ j ∈ hiSet, ∑ k : Fin s, if C1.Lp j k ≠ 0 then aSize k else 0)
          ≤ ∑ j : Fin s, ∑ k : Fin s, if C1.Lp j k ≠ 0 then aSize k else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ k : Fin s, ∑ j : Fin s, if C1.Lp j k ≠ 0 then aSize k else 0 := Finset.sum_comm
        _ = ∑ k : Fin s, (Finset.univ.filter fun j : Fin s => C1.Lp j k ≠ 0).card * aSize k :=
            Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hR_le : (∑ j ∈ hiSet, ∑ k : Fin s, if C1.Rp j k ≠ 0 then aSize k else 0) ≤
        ∑ k : Fin s, (Finset.univ.filter fun j : Fin s => C1.Rp j k ≠ 0).card * aSize k := by
      calc (∑ j ∈ hiSet, ∑ k : Fin s, if C1.Rp j k ≠ 0 then aSize k else 0)
          ≤ ∑ j : Fin s, ∑ k : Fin s, if C1.Rp j k ≠ 0 then aSize k else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ k : Fin s, ∑ j : Fin s, if C1.Rp j k ≠ 0 then aSize k else 0 := Finset.sum_comm
        _ = ∑ k : Fin s, (Finset.univ.filter fun j : Fin s => C1.Rp j k ≠ 0).card * aSize k :=
            Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hO_eq : F_out.andSize = ∑ k : Fin s, (if C1.Op k ≠ 0 then 1 else 0) * aSize k := by
      rw [hF_size_eq]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    have hfan_sum : (∑ k : Fin s, wireFanout C1 k * aSize k) =
        (∑ k : Fin s, (Finset.univ.filter fun j : Fin s => C1.Lp j k ≠ 0).card * aSize k) +
        (∑ k : Fin s, (Finset.univ.filter fun j : Fin s => C1.Rp j k ≠ 0).card * aSize k) +
        (∑ k : Fin s, (if C1.Op k ≠ 0 then 1 else 0) * aSize k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by unfold wireFanout; ring
    omega
  have hfan_ub : (∑ k : Fin s, wireFanout C1 k * aSize k) ≤ ∑ k : Fin s, aSize k :=
    Finset.sum_le_sum fun k _ => by
      by_cases hk : k.val < h
      · rw [ha_lt k hk, mul_zero]
      · have h1 := hfan_le1 k (by omega)
        calc wireFanout C1 k * aSize k ≤ 1 * aSize k := Nat.mul_le_mul_right _ h1
          _ = aSize k := one_mul _
  exact ⟨W, F_out, hdim, by omega, hF_eval⟩

private lemma high_fanout_closure_degCodim_real {K : Type*} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] {s : ℕ} (C : AndXorCircuit K s) {f : K → F2}
    (hcomp : ∀ x : K, C.eval x = f x) {H : Finset (Fin s)} (hH : IsHighFanoutClosure C H)
    {α : ℚ} (hα : 0 < α) :
    (affDegCodim f (R_hl α) : ℝ) ≤ (H.card : ℝ) + (α : ℝ) * ((s - H.card : ℕ) : ℝ) := by
  obtain ⟨W, F, hdim, hsz, hFeval⟩ := high_fanout_closure_to_sharedMultFormula C hH
  have hfn : (fun w : W => f (0 + w.val)) = F.eval := funext fun w => by
    rw [zero_add, ← hcomp, hFeval]
  have hcod_le : affDegCodim f (R_hl α) ≤ H.card + affDegCodim F.eval (R_hl α) :=
    affDegCodim_le_trans_subspace (f := f) (r := R_hl α) (c₁ := H.card)
      (c₂ := affDegCodim F.eval (R_hl α)) 0 W hdim (by rw [hfn])
  have hB := universal_sqrt_log_deg_codim hα F
  have hcodR : (affDegCodim f (R_hl α) : ℝ) ≤ (H.card : ℝ) + (affDegCodim F.eval (R_hl α) : ℝ) := by
    exact_mod_cast hcod_le
  have hszR : (F.andSize : ℝ) ≤ ((s - H.card : ℕ) : ℝ) := by exact_mod_cast hsz
  have hα_nn : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast le_of_lt hα
  nlinarith

private lemma high_fanout_closure_degCodim_nat {K : Type*} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] {s : ℕ} (C : AndXorCircuit K s) {f : K → F2}
    (hcomp : ∀ x : K, C.eval x = f x) {H : Finset (Fin s)} (hH : IsHighFanoutClosure C H)
    {M : ℕ} (hM : 1 ≤ M) :
    M * affDegCodim f (R_hl (1 / (M : ℚ))) ≤ (M - 1) * H.card + s := by
  have hMposQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h1 := high_fanout_closure_degCodim_real C hcomp hH (div_pos one_pos hMposQ)
  have hcast : ((1 / (M : ℚ) : ℚ) : ℝ) = 1 / (M : ℝ) := by push_cast; rfl
  rw [hcast] at h1
  have hH_le : H.card ≤ s := le_trans (Finset.card_le_univ H) (by simp)
  have hmul : (M : ℝ) * (affDegCodim f (R_hl (1 / (M : ℚ))) : ℝ) ≤
      (M : ℝ) * (H.card : ℝ) + ((s - H.card : ℕ) : ℝ) := by
    have h1' := mul_le_mul_of_nonneg_left h1 (le_of_lt hMposR)
    have h2 : (M : ℝ) * (1 / (M : ℝ) * ((s - H.card : ℕ) : ℝ)) = ((s - H.card : ℕ) : ℝ) := by
      field_simp [ne_of_gt hMposR]
    linarith
  have hnat : M * affDegCodim f (R_hl (1 / (M : ℚ))) ≤ M * H.card + (s - H.card) := by
    exact_mod_cast hmul
  have hrew : M * H.card + (s - H.card) = (M - 1) * H.card + s := by
    zify [hM, hH_le]; ring
  omega

/-- **HEADLINE THEOREM 9 (PART 3 — Arbitrary-Depth High-Fan-Out Structural Floor, Upgraded with Module 32!):**
1. **Universal High-Fan-Out Downward-Closure Floor (ZERO additive constant!):**
   For EVERY finite-dimensional `F2`-vector space `K`, EVERY rational `α > 0`, EVERY arbitrary-depth
   `AndXorCircuit K s` computing `f : K → F2`, and EVERY high-fan-out downward closure `H`
   (`IsHighFanoutClosure C H`):
     `(affDegCodim f (R_hl α) : ℝ) ≤ (H.card : ℝ) + (α : ℝ) * ((s - H.card : ℕ) : ℝ)`
   (and for every `M ≥ 1`: `M * affDegCodim f (R_hl (1 / (M : ℚ))) ≤ (M - 1) * H.card + s`,
   i.e., **`|H| ≥ affDegCodim(f, R_hl α) - O(s / √(log n / log log n))`**!).
2. **Concrete `elemSymm` Structural Floor (ALL integers `n`):**
   For EVERY `n, m, M` with `1 ≤ m`, `2 * m ≤ n`, `1 ≤ M`, `R_hl (1 / (M : ℚ)) ≤ 2 * m`, EVERY
   arbitrary-depth `C : AndXorCircuit (Fin n → F2) s` computing `elemSymm n (2 * m)`, and EVERY
   `IsHighFanoutClosure C H`:
     `M * (n - 2 * m) ≤ 2 * (M - 1) * H.card + 2 * s`!
3. **Unbounded-Fanout `KSharedGateDAG` Floor (Module 32 Lifting):**
   For EVERY `k : ℕ`, EVERY rational `α > 0`, and EVERY `C : KSharedGateDAG K k` computing `f`:
     `(affDegCodim f (2 ^ k * R_hl (α / (2 : ℚ) ^ (k + 1))) : ℝ) ≤ (α : ℝ) * (C.andSize : ℝ)`! -/
theorem arbitrary_depth_high_fanout_structural_floor :
    (∀ {K : Type*} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      {s : ℕ} (C : AndXorCircuit K s) {f : K → F2},
      (∀ x : K, C.eval x = f x) →
      ∀ {H : Finset (Fin s)}, IsHighFanoutClosure C H →
      ∀ {α : ℚ}, 0 < α →
      (affDegCodim f (R_hl α) : ℝ) ≤ (H.card : ℝ) + (α : ℝ) * ((s - H.card : ℕ) : ℝ)) ∧
    (∀ {K : Type*} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      {s : ℕ} (C : AndXorCircuit K s) {f : K → F2},
      (∀ x : K, C.eval x = f x) →
      ∀ {H : Finset (Fin s)}, IsHighFanoutClosure C H →
      ∀ {M : ℕ}, 1 ≤ M →
      M * affDegCodim f (R_hl (1 / (M : ℚ))) ≤ (M - 1) * H.card + s) ∧
    (∀ {n m M s : ℕ}, 1 ≤ m → 2 * m ≤ n → 1 ≤ M →
      R_hl (1 / (M : ℚ)) ≤ 2 * m →
      ∀ (C : AndXorCircuit (Fin n → F2) s),
      (∀ x : Fin n → F2, C.eval x = elemSymm n (2 * m) x) →
      ∀ {H : Finset (Fin s)}, IsHighFanoutClosure C H →
      M * (n - 2 * m) ≤ 2 * (M - 1) * H.card + 2 * s) ∧
    (∀ {K : Type*} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      {k : ℕ} {α : ℚ}, 0 < α →
      ∀ (C : KSharedGateDAG K k) {f : K → F2}, (∀ x : K, C.eval x = f x) →
      (affDegCodim f (2 ^ k * R_hl (α / (2 : ℚ) ^ (k + 1))) : ℝ) ≤ (α : ℝ) * (C.andSize : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _ s C f hcomp H hH α hα
    exact high_fanout_closure_degCodim_real C hcomp hH hα
  · intro K _ _ _ s C f hcomp H hH M hM
    exact high_fanout_closure_degCodim_nat C hcomp hH hM
  · intro n m M s hm hle hM hR C hcomp H hH
    have h2 := high_fanout_closure_degCodim_nat C hcomp hH hM
    have hpf := elemSymm_even_affDegCodim_ge_half_sub (n := n) (m := m) hm hle
    have hanti := affDegCodim_antitone (elemSymm n (2 * m)) hR
    have h2le : M * (n - 2 * m) ≤ M * (2 * affDegCodim (elemSymm n (2 * m)) (R_hl (1 / (M : ℚ)))) :=
      Nat.mul_le_mul_left M (le_trans hpf (Nat.mul_le_mul_left 2 hanti))
    linarith
  · intro K _ _ _ k α hα C f hcomp
    have hfn : f = C.eval := funext fun x => (hcomp x).symm
    rw [hfn]
    exact k_shared_gate_dag_degCodim_bound hα C

end HighFanoutStructuralFloor

end Part3_ArbitraryDepthAMGMAndHighFanout

end FrobeniusMultiOutputAndArbDepthAMGM
