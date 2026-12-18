import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Basic Definitions: Shifted Boolean Circuits, ANF, Derivatives, and Weighted Degree

This module defines arbitrary-depth Boolean circuits over `{∧, ⊕, 1}` with gate shifts
`s : Fin m → ZMod 2` (for `m + 1` multiplication gates on `n` input variables), their
wire matrix `M = [M_x | M_P]`, algebraic normal form (Möbius transform) over `ZMod 2`,
directional derivatives `D_ξ`, algebraic degree, and weighted degree (`w(x_i) = 1`, `w(s_g) = 2`).
-/

namespace CircuitDiffFourier

open scoped BigOperators

abbrev F2 := ZMod 2

lemma f2_add_self (a : F2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma f2_mul_self (a : F2) : a * a = a := by
  fin_cases a <;> rfl

lemma f2_sub_eq_add (a b : F2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma f2_eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma f2_ne_zero_iff (a : F2) : a ≠ 0 ↔ a = 1 := by
  fin_cases a
  · exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ h => by cases h⟩

/-! ## Section 1: Shifted Arbitrary-Depth Boolean Circuits -/

/-- A Boolean circuit over `{∧, ⊕, 1}` on `n` inputs with `m + 1` multiplication gates
(internal gates `0, ..., m - 1` carrying shift parameters `s : Fin m → F2`, and top
output gate `Fin.last m`). -/
structure ShiftCircuit (n m : ℕ) where
  Ax : Fin (m + 1) → Fin n → F2
  Ap : Fin (m + 1) → Fin m → F2
  Ac : Fin (m + 1) → F2
  Bx : Fin (m + 1) → Fin n → F2
  Bp : Fin (m + 1) → Fin m → F2
  Bc : Fin (m + 1) → F2
  Op : Fin m → F2
  hAp : ∀ (g : Fin (m + 1)) (j : Fin m), g.val ≤ j.val → Ap g j = 0
  hBp : ∀ (g : Fin (m + 1)) (j : Fin m), g.val ≤ j.val → Bp g j = 0

namespace ShiftCircuit

variable {n m : ℕ} (C : ShiftCircuit n m)

/-- Well-founded evaluation of gate `g` (as a natural number `< m + 1`).
For `g < m`, gate `g` includes its additive shift `s ⟨g, _⟩`; for `g = m` (top gate), no shift. -/
def evalGateNat (x : Fin n → F2) (s : Fin m → F2) : ℕ → F2
  | g =>
    if hg : g < m + 1 then
      let gf : Fin (m + 1) := ⟨g, hg⟩
      let aVal : F2 :=
        (∑ i : Fin n, C.Ax gf i * x i) +
        (∑ j : Fin m, if j.val < g then C.Ap gf j * evalGateNat x s j.val else 0) +
        C.Ac gf
      let bVal : F2 :=
        (∑ i : Fin n, C.Bx gf i * x i) +
        (∑ j : Fin m, if j.val < g then C.Bp gf j * evalGateNat x s j.val else 0) +
        C.Bc gf
      if hgm : g < m then aVal * bVal + s ⟨g, hgm⟩ else aVal * bVal
    else 0
termination_by g => g

/-- Gate output `P_g(x; s)` for `g : Fin (m + 1)`. -/
def evalGate (x : Fin n → F2) (s : Fin m → F2) (g : Fin (m + 1)) : F2 :=
  C.evalGateNat x s g.val

/-- Internal gate vector `P_int(x; s) : Fin m → F2`. -/
def evalInt (x : Fin n → F2) (s : Fin m → F2) (j : Fin m) : F2 :=
  C.evalGate x s j.castSucc

/-- Left input wire `A_g(x; s)` of gate `g`. -/
def evalA (x : Fin n → F2) (s : Fin m → F2) (g : Fin (m + 1)) : F2 :=
  (∑ i : Fin n, C.Ax g i * x i) + (∑ j : Fin m, C.Ap g j * C.evalInt x s j) + C.Ac g

/-- Right input wire `B_g(x; s)` of gate `g`. -/
def evalB (x : Fin n → F2) (s : Fin m → F2) (g : Fin (m + 1)) : F2 :=
  (∑ i : Fin n, C.Bx g i * x i) + (∑ j : Fin m, C.Bp g j * C.evalInt x s j) + C.Bc g

lemma evalGate_eq_int (x : Fin n → F2) (s : Fin m → F2) (j : Fin m) :
    C.evalInt x s j = C.evalA x s j.castSucc * C.evalB x s j.castSucc + s j := by
  unfold evalInt evalGate evalA evalB
  conv_lhs => rw [evalGateNat]
  simp only [Fin.val_castSucc, j.isLt, Nat.lt_succ_of_lt, ↓reduceDIte, Fin.eta]
  have hcast : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (m + 1)) = j.castSucc := rfl
  rw [hcast]
  have hA :
      (∑ k : Fin m, if k.val < j.val then C.Ap j.castSucc k * C.evalGateNat x s k.val else 0) =
      ∑ k : Fin m, C.Ap j.castSucc k * C.evalGateNat x s k.val := by
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hlt
    · rfl
    · rw [C.hAp j.castSucc k (Nat.le_of_not_lt hlt), zero_mul]
  have hB :
      (∑ k : Fin m, if k.val < j.val then C.Bp j.castSucc k * C.evalGateNat x s k.val else 0) =
      ∑ k : Fin m, C.Bp j.castSucc k * C.evalGateNat x s k.val := by
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hlt
    · rfl
    · rw [C.hBp j.castSucc k (Nat.le_of_not_lt hlt), zero_mul]
  rw [hA, hB]
  rfl

lemma evalGate_last (x : Fin n → F2) (s : Fin m → F2) :
    C.evalGate x s (Fin.last m) = C.evalA x s (Fin.last m) * C.evalB x s (Fin.last m) := by
  unfold evalGate evalA evalB evalInt
  conv_lhs => rw [evalGateNat]
  simp only [Fin.val_last, Nat.lt_succ_self, ↓reduceDIte, lt_self_iff_false]
  have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hlast]
  have hA :
      (∑ k : Fin m, if k.val < m then C.Ap (Fin.last m) k * C.evalGateNat x s k.val else 0) =
      ∑ k : Fin m, C.Ap (Fin.last m) k * C.evalGateNat x s k.val := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  have hB :
      (∑ k : Fin m, if k.val < m then C.Bp (Fin.last m) k * C.evalGateNat x s k.val else 0) =
      ∑ k : Fin m, C.Bp (Fin.last m) k * C.evalGateNat x s k.val := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  rw [hA, hB]
  rfl

/-- Circuit output `Φ(x; s) = P_m(x; s) + ∑_{j < m} Op_j * P_j(x; s)`. -/
def evalOut (x : Fin n → F2) (s : Fin m → F2) : F2 :=
  C.evalGate x s (Fin.last m) + ∑ j : Fin m, C.Op j * C.evalInt x s j

/-- The `2(m+1) × (n + m)` wire matrix `M = [M_x | M_P]`, indexed by `(Fin (m + 1) × Bool)` rows
(`(g, false)` = wire `A_g`, `(g, true)` = wire `B_g`) and `(Fin n ⊕ Fin m)` columns. -/
def wireMatrix : Matrix (Fin (m + 1) × Bool) (Fin n ⊕ Fin m) F2
  | (g, false), Sum.inl i => C.Ax g i
  | (g, false), Sum.inr j => C.Ap g j
  | (g, true),  Sum.inl i => C.Bx g i
  | (g, true),  Sum.inr j => C.Bp g j

/-- Row nullity `ν = 0` (`rank(M) = 2(m + 1)`): the wire matrix `M` has full row rank,
i.e. `M.mulVec` is surjective onto `Fin (m + 1) × Bool → F2`. -/
def FullRowRank : Prop :=
  Function.Surjective C.wireMatrix.mulVec

/-- Explicit wire-matrix action on a pair `(r, p) : (Fin n → F2) × (Fin m → F2)`. -/
lemma wireMatrix_mulVec_false (r : Fin n → F2) (p : Fin m → F2) (g : Fin (m + 1)) :
    C.wireMatrix.mulVec (Sum.elim r p) (g, false) =
      (∑ i : Fin n, C.Ax g i * r i) + (∑ j : Fin m, C.Ap g j * p j) := by
  simp [Matrix.mulVec, dotProduct, wireMatrix, Fintype.sum_sum_type]

lemma wireMatrix_mulVec_true (r : Fin n → F2) (p : Fin m → F2) (g : Fin (m + 1)) :
    C.wireMatrix.mulVec (Sum.elim r p) (g, true) =
      (∑ i : Fin n, C.Bx g i * r i) + (∑ j : Fin m, C.Bp g j * p j) := by
  simp [Matrix.mulVec, dotProduct, wireMatrix, Fintype.sum_sum_type]

end ShiftCircuit

/-! ## Section 2: Directional Derivatives, Möbius Transform (ANF), and Weighted Degree -/

/-- Directional derivative of a Boolean function `f : V → F2` along `v : V`. -/
def dirDeriv {V : Type*} [Add V] (v : V) (f : V → F2) : V → F2 :=
  fun x => f (x + v) + f x

lemma dirDeriv_comm {V : Type*} [AddCommSemigroup V] (u v : V) (f : V → F2) :
    dirDeriv u (dirDeriv v f) = dirDeriv v (dirDeriv u f) := by
  funext x
  simp only [dirDeriv, add_assoc]
  rw [add_comm u v]
  ring

lemma dirDeriv_add {V : Type*} [Add V] (v : V) (f g : V → F2) :
    dirDeriv v (fun x => f x + g x) = fun x => dirDeriv v f x + dirDeriv v g x := by
  funext x
  simp only [dirDeriv]
  ring

lemma dirDeriv_sum {V ι : Type*} [Add V] (v : V) (s : Finset ι) (f : ι → V → F2) :
    dirDeriv v (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, dirDeriv v (f i) x := by
  funext x
  simp only [dirDeriv, Finset.sum_add_distrib]

lemma dirDeriv_const_mul {V : Type*} [Add V] (v : V) (c : F2) (f : V → F2) :
    dirDeriv v (fun x => c * f x) = fun x => c * dirDeriv v f x := by
  funext x
  simp only [dirDeriv, mul_add]

/-- Indicator vector `vecOfSet S : Fin k → F2` (`1` on `S`, `0` outside `S`). -/
def vecOfSet {k : ℕ} (S : Finset (Fin k)) : Fin k → F2 :=
  fun i => if i ∈ S then 1 else 0

/-- Support of a binary vector `x : Fin k → F2`. -/
def suppVec {k : ℕ} (x : Fin k → F2) : Finset (Fin k) :=
  Finset.univ.filter fun i => x i = 1

lemma vecOfSet_suppVec {k : ℕ} (x : Fin k → F2) : vecOfSet (suppVec x) = x := by
  funext i
  simp only [vecOfSet, suppVec, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases f2_eq_zero_or_one (x i) with h | h <;> simp [h]

lemma suppVec_vecOfSet {k : ℕ} (S : Finset (Fin k)) : suppVec (vecOfSet S) = S := by
  ext i
  unfold suppVec vecOfSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h <;> simp [h]

/-- Equivalence between `Finset (Fin k)` and `Fin k → F2`. -/
def finsetEquivVec (k : ℕ) : Finset (Fin k) ≃ (Fin k → F2) where
  toFun := vecOfSet
  invFun := suppVec
  left_inv := suppVec_vecOfSet
  right_inv := vecOfSet_suppVec

/-- Multilinear monomial `∏ i ∈ S, x i` on `Fin k → F2`. -/
def monom {k : ℕ} (S : Finset (Fin k)) (x : Fin k → F2) : F2 :=
  ∏ i ∈ S, x i

lemma monom_vecOfSet {k : ℕ} (S T : Finset (Fin k)) :
    monom S (vecOfSet T) = if S ⊆ T then 1 else 0 := by
  unfold monom vecOfSet
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => if_pos (h hi)
  · rw [Finset.not_subset] at h
    rcases h with ⟨i, hiS, hiT⟩
    exact Finset.prod_eq_zero hiS (if_neg hiT)

/-- Exact ANF (Möbius) coefficient of monomial `S` in `f : (Fin k → F2) → F2`. -/
def anfCoeff {k : ℕ} (f : (Fin k → F2) → F2) (S : Finset (Fin k)) : F2 :=
  ∑ T ∈ S.powerset, f (vecOfSet T)

/-- Fundamental Möbius inversion over `F2`: every `f : (Fin k → F2) → F2` equals its ANF expansion. -/
theorem anf_expansion {k : ℕ} (f : (Fin k → F2) → F2) (x : Fin k → F2) :
    f x = ∑ S : Finset (Fin k), anfCoeff f S * monom S x := by
  set U := suppVec x
  have hx : x = vecOfSet U := (vecOfSet_suppVec x).symm
  rw [hx]
  have h1 :
      (∑ S : Finset (Fin k), anfCoeff f S * monom S (vecOfSet U)) =
      ∑ S ∈ U.powerset, anfCoeff f S := by
    have hstep :
        (∑ S : Finset (Fin k), anfCoeff f S * monom S (vecOfSet U)) =
        ∑ S : Finset (Fin k), if S ⊆ U then anfCoeff f S else 0 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [monom_vecOfSet]
      split_ifs <;> simp
    rw [hstep, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S; simp [Finset.mem_powerset]
  rw [h1]
  unfold anfCoeff
  rw [Finset.sum_sigma']
  -- Regroup by T ⊆ U: each T appears for every S with T ⊆ S ⊆ U.
  have h2 :
      (∑ p ∈ U.powerset.sigma (fun S => S.powerset), f (vecOfSet p.2)) =
      ∑ T ∈ U.powerset,
        (∑ _S ∈ U.powerset.filter (fun S => T ⊆ S), f (vecOfSet T)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
      exact ⟨hp.2.trans hp.1, hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      cases h.1; cases h.2; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hq
      exact ⟨⟨q.2, q.1⟩, by simp [Finset.mem_sigma, Finset.mem_powerset, hq.2.1, hq.2.2], rfl⟩
    · intro _ _; rfl
  rw [h2]
  have hinner : ∀ T ∈ U.powerset,
      (∑ _S ∈ U.powerset.filter (fun S => T ⊆ S), f (vecOfSet T)) =
      if T = U then f (vecOfSet U) else 0 := by
    intro T hT
    simp only [Finset.mem_powerset] at hT
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (U.powerset.filter (fun S => T ⊆ S)).card = 2 ^ (U \ T).card := by
      have hbij : (U.powerset.filter (fun S => T ⊆ S)).card = (U \ T).powerset.card := by
        refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          exact Finset.sdiff_subset_sdiff hS.1 subset_rfl
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
          rw [← Finset.union_sdiff_of_subset hS₁.2, ← Finset.union_sdiff_of_subset hS₂.2, heq]
        · intro R hR
          simp only [Finset.mem_powerset] at hR
          refine ⟨T ∪ R, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.union_subset hT (hR.trans Finset.sdiff_subset), Finset.subset_union_left⟩
          · ext a
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨haT | haR, hnaT⟩
              · exact absurd haT hnaT
              · exact haR
            · intro haR
              have h := hR haR
              simp only [Finset.mem_sdiff] at h
              exact ⟨Or.inr haR, h.2⟩
      rw [hbij, Finset.card_powerset]
    rw [hcard]
    by_cases hTU : T = U
    · subst hTU
      simp
    · rw [if_neg hTU]
      have hne : (U \ T).Nonempty := Finset.sdiff_nonempty.mpr fun hUT => hTU (Finset.Subset.antisymm hT hUT)
      have hpos : 0 < (U \ T).card := Finset.card_pos.mpr hne
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hd, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      have h2zero : (2 : F2) = 0 := by decide
      simp [h2zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp

/-- Uniqueness of ANF coefficients: any multilinear representation has coefficients equal to `anfCoeff`. -/
theorem anf_unique {k : ℕ} (c : Finset (Fin k) → F2) (S : Finset (Fin k)) :
    anfCoeff (fun x => ∑ R : Finset (Fin k), c R * monom R x) S = c S := by
  unfold anfCoeff
  rw [Finset.sum_comm]
  have hinner : ∀ R : Finset (Fin k),
      (∑ T ∈ S.powerset, c R * monom R (vecOfSet T)) = if R = S then c S else 0 := by
    intro R
    have h1 :
        (∑ T ∈ S.powerset, c R * monom R (vecOfSet T)) =
        ∑ _T ∈ S.powerset.filter (fun T => R ⊆ T), c R := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [monom_vecOfSet]
      split_ifs <;> simp
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    by_cases hRS : R = S
    · subst hRS
      have hfilt : R.powerset.filter (fun T => R ⊆ T) = {R} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨subset_rfl, subset_rfl⟩⟩
      rw [hfilt, Finset.card_singleton]
      simp
    · rw [if_neg hRS]
      by_cases hsub : R ⊆ S
      · have hcard : (S.powerset.filter (fun T => R ⊆ T)).card = 2 ^ (S \ R).card := by
          have hbij : (S.powerset.filter (fun T => R ⊆ T)).card = (S \ R).powerset.card := by
            refine Finset.card_bij (fun T _ => T \ R) ?_ ?_ ?_
            · intro T hT
              simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
              exact Finset.sdiff_subset_sdiff hT.1 subset_rfl
            · intro T₁ hT₁ T₂ hT₂ heq
              simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
              rw [← Finset.union_sdiff_of_subset hT₁.2, ← Finset.union_sdiff_of_subset hT₂.2, heq]
            · intro Q hQ
              simp only [Finset.mem_powerset] at hQ
              refine ⟨R ∪ Q, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_powerset]
                exact ⟨Finset.union_subset hsub (hQ.trans Finset.sdiff_subset), Finset.subset_union_left⟩
              · ext a
                simp only [Finset.mem_sdiff, Finset.mem_union]
                constructor
                · rintro ⟨haR | haQ, hnaR⟩
                  · exact absurd haR hnaR
                  · exact haQ
                · intro haQ
                  have h := hQ haQ
                  simp only [Finset.mem_sdiff] at h
                  exact ⟨Or.inr haQ, h.2⟩
          rw [hbij, Finset.card_powerset]
        rw [hcard]
        have hne : (S \ R).Nonempty := Finset.sdiff_nonempty.mpr fun hSR => hRS (Finset.Subset.antisymm hsub hSR)
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hne))
        rw [hd, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
        have h2zero : (2 : F2) = 0 := by decide
        simp [h2zero]
      · have hemp : S.powerset.filter (fun T => R ⊆ T) = ∅ := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
          intro hTS hRT
          exact hsub (hRT.trans hTS)
        rw [hemp, Finset.card_empty]
        simp
  rw [Finset.sum_congr rfl fun R _ => hinner R]
  simp

lemma anfCoeff_add {k : ℕ} (f g : (Fin k → F2) → F2) (S : Finset (Fin k)) :
    anfCoeff (fun x => f x + g x) S = anfCoeff f S + anfCoeff g S := by
  simp [anfCoeff, Finset.sum_add_distrib]

lemma anfCoeff_sum {k ι : ℕ} (s : Finset (Fin ι)) (f : Fin ι → (Fin k → F2) → F2) (S : Finset (Fin k)) :
    anfCoeff (fun x => ∑ i ∈ s, f i x) S = ∑ i ∈ s, anfCoeff (f i) S := by
  unfold anfCoeff
  rw [Finset.sum_comm]

lemma anfCoeff_sum_gen {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin k → F2) → F2) (S : Finset (Fin k)) :
    anfCoeff (fun x => ∑ i ∈ s, f i x) S = ∑ i ∈ s, anfCoeff (f i) S := by
  unfold anfCoeff
  rw [Finset.sum_comm]

lemma anfCoeff_const_mul {k : ℕ} (c : F2) (f : (Fin k → F2) → F2) (S : Finset (Fin k)) :
    anfCoeff (fun x => c * f x) S = c * anfCoeff f S := by
  simp [anfCoeff, Finset.mul_sum]

/-- Algebraic degree bound `deg(f) ≤ d`: all ANF monomials of cardinality `> d` vanish. -/
def DegLe {k : ℕ} (f : (Fin k → F2) → F2) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin k), d < S.card → anfCoeff f S = 0

lemma degLe_mono {k : ℕ} {f : (Fin k → F2) → F2} {d₁ d₂ : ℕ}
    (h : DegLe f d₁) (hle : d₁ ≤ d₂) : DegLe f d₂ :=
  fun S hS => h S (lt_of_le_of_lt hle hS)

lemma degLe_add {k : ℕ} {f g : (Fin k → F2) → F2} {d : ℕ}
    (hf : DegLe f d) (hg : DegLe g d) : DegLe (fun x => f x + g x) d := by
  intro S hS
  rw [anfCoeff_add, hf S hS, hg S hS, add_zero]

lemma degLe_mul {k : ℕ} {f g : (Fin k → F2) → F2} {d₁ d₂ : ℕ}
    (hf : DegLe f d₁) (hg : DegLe g d₂) : DegLe (fun x => f x * g x) (d₁ + d₂) := by
  intro S hS
  have hprod : (fun x => f x * g x) =
      fun x => ∑ A : Finset (Fin k), ∑ B : Finset (Fin k),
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
        exact Finset.prod_congr rfl fun i _ => f2_mul_self (x i)
      -- Simpler: split A ∪ B into (A \ B), (B \ A), (A ∩ B)
      have hmul : (∏ i ∈ A ∪ B, x i) * (∏ i ∈ A ∩ B, x i) = ∏ i ∈ A ∪ B, x i := by
        have hsub : A ∩ B ⊆ A ∪ B := Finset.inter_subset_left.trans Finset.subset_union_left
        rw [← Finset.prod_sdiff hsub]
        rw [mul_assoc, hinter]
      exact hmul
    calc
      anfCoeff f A * monom A x * (anfCoeff g B * monom B x)
          = anfCoeff f A * anfCoeff g B * (monom A x * monom B x) := by ring
      _ = anfCoeff f A * anfCoeff g B * monom (A ∪ B) x := by rw [hmon]
  rw [hprod]
  rw [anfCoeff_sum_gen]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [anfCoeff_sum_gen]
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [anfCoeff_const_mul]
  have hmon_anf : anfCoeff (monom (A ∪ B)) S = if A ∪ B = S then 1 else 0 := by
    have h := anf_unique (fun R => if R = A ∪ B then (1 : F2) else 0) S
    have hfn : (fun x => ∑ R : Finset (Fin k), (if R = A ∪ B then (1 : F2) else 0) * monom R x) =
        monom (A ∪ B) := by
      funext x; simp
    rw [hfn] at h
    rw [h]
    by_cases heq : S = A ∪ B <;> simp [heq, eq_comm]
  rw [hmon_anf]
  split_ifs with heq
  · have hcard : S.card ≤ A.card + B.card := by
      rw [← heq]; exact Finset.card_union_le A B
    by_cases hA : d₁ < A.card
    · rw [hf A hA, zero_mul, zero_mul]
    · have hB : d₂ < B.card := by omega
      rw [hg B hB, mul_zero, zero_mul]
  · simp

/-- Exact formula for shifting a single monomial `monom R (x + v)`. -/
lemma monom_add {k : ℕ} (R : Finset (Fin k)) (x v : Fin k → F2) :
    monom R (x + v) = ∑ S ∈ R.powerset, (∏ i ∈ R \ S, v i) * monom S x := by
  unfold monom
  induction R using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton]
    simp
  | insert a R ha ih =>
    rw [Finset.prod_insert ha, Pi.add_apply, ih, add_mul]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro S₁ hS₁ S₂ hS₂ h
        simp only [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
        have h1 : a ∉ S₁ := fun hm => ha (hS₁ hm)
        have h2 : a ∉ S₂ := fun hm => ha (hS₂ hm)
        have := congrArg (fun T => T.erase a) h
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
      rw [Finset.mul_sum, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        simp only [Finset.mem_powerset] at hS
        have haS : a ∉ S := fun hm => ha (hS hm)
        have hsdiff : insert a R \ S = insert a (R \ S) := by
          ext b; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hbR, hnbS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hbR, hnbS⟩
          · rintro (rfl | ⟨hbR, hnbS⟩)
            · exact ⟨Or.inl rfl, haS⟩
            · exact ⟨Or.inr hbR, hnbS⟩
        rw [hsdiff, Finset.prod_insert (by simp [ha])]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        simp only [Finset.mem_powerset] at hS
        have haS : a ∉ S := fun hm => ha (hS hm)
        have hsdiff : insert a R \ insert a S = R \ S := by
          ext b; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hbR, hnb⟩
            · exact absurd (Or.inl rfl) hnb
            · exact ⟨hbR, fun hbS => hnb (Or.inr hbS)⟩
          · rintro ⟨hbR, hnbS⟩
            refine ⟨Or.inr hbR, ?_⟩
            rintro (rfl | hbS)
            · exact ha hbR
            · exact hnbS hbS
        rw [hsdiff, Finset.prod_insert haS]
        ring
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      simp only [Finset.mem_powerset] at hT1
      simp only [Finset.mem_image, Finset.mem_powerset] at hT2
      rcases hT2 with ⟨S, _, rfl⟩
      exact ha (hT1 (Finset.mem_insert_self a S))

/-- Exact ANF coefficient of `dirDeriv v (monom R)`. -/
lemma anfCoeff_dirDeriv_monom {k : ℕ} (v : Fin k → F2) (R S : Finset (Fin k)) :
    anfCoeff (dirDeriv v (monom R)) S =
      if S ⊂ R then ∏ i ∈ R \ S, v i else 0 := by
  have hfn : dirDeriv v (monom R) =
      fun x => ∑ T : Finset (Fin k),
        (if T ⊂ R then ∏ i ∈ R \ T, v i else 0) * monom T x := by
    funext x
    unfold dirDeriv
    rw [monom_add]
    have hsplit : R.powerset = insert R (R.powerset.filter (· ⊂ R)) := by
      ext T
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset, Finset.ssubset_iff_subset_ne]
      constructor
      · intro hTR
        by_cases hEq : T = R
        · exact Or.inl hEq
        · exact Or.inr ⟨hTR, hTR, hEq⟩
      · rintro (rfl | ⟨hTR, _⟩)
        · exact subset_rfl
        · exact hTR
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Finset.sdiff_self, Finset.prod_empty, one_mul]
    have hcancel : monom R x + (∑ T ∈ R.powerset.filter (· ⊂ R), (∏ i ∈ R \ T, v i) * monom T x) + monom R x =
        ∑ T ∈ R.powerset.filter (· ⊂ R), (∏ i ∈ R \ T, v i) * monom T x := by
      have := f2_add_self (monom R x)
      linear_combination this
    rw [hcancel]
    symm
    have hstep :
        (∑ T : Finset (Fin k), (if T ⊂ R then ∏ i ∈ R \ T, v i else 0) * monom T x) =
        ∑ T : Finset (Fin k), if T ⊂ R then (∏ i ∈ R \ T, v i) * monom T x else 0 := by
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> simp
    rw [hstep, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, Finset.ssubset_iff_subset_ne]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1, h2⟩
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  rw [hfn]
  exact anf_unique (fun T => if T ⊂ R then ∏ i ∈ R \ T, v i else 0) S

/-- Key Monomial Second-Derivative Drop Lemma:
Applying TWO arbitrary directional derivatives `dirDeriv v₁ (dirDeriv v₂ (monom R))`
to a monomial `monom R` can only produce monomials `S ⊆ R` with `(R \ S).card ≥ 2`! -/
theorem anfCoeff_dirDeriv₂_monom_eq_zero_of_card_lt_two
    {k : ℕ} (v₁ v₂ : Fin k → F2) (R S : Finset (Fin k))
    (h : ¬(S ⊆ R ∧ 2 ≤ (R \ S).card)) :
    anfCoeff (dirDeriv v₁ (dirDeriv v₂ (monom R))) S = 0 := by
  have hfn : dirDeriv v₁ (dirDeriv v₂ (monom R)) =
      fun x => ∑ T : Finset (Fin k),
        (if T ⊆ R then
          (∏ i ∈ R \ T, (v₁ i + v₂ i)) + (∏ i ∈ R \ T, v₁ i) + (∏ i ∈ R \ T, v₂ i) +
            (if R = T then 1 else 0)
        else 0) * monom T x := by
    funext x
    simp only [dirDeriv]
    have hx12 : x + v₁ + v₂ = x + (v₁ + v₂) := add_assoc x v₁ v₂
    rw [hx12, monom_add R x (v₁ + v₂), monom_add R x v₁, monom_add R x v₂]
    have hmon0 : monom R x = ∑ T ∈ R.powerset, (if R = T then (1 : F2) else 0) * monom T x := by
      simp
    conv_lhs =>
      arg 2; arg 2; rw [hmon0]
    simp only [← Finset.sum_add_distrib]
    symm
    have hstep :
        (∑ T : Finset (Fin k),
          (if T ⊆ R then
            (∏ i ∈ R \ T, (v₁ i + v₂ i)) + (∏ i ∈ R \ T, v₁ i) + (∏ i ∈ R \ T, v₂ i) +
              (if R = T then 1 else 0)
          else 0) * monom T x) =
        ∑ T : Finset (Fin k),
          if T ⊆ R then
            ((∏ i ∈ R \ T, (v₁ i + v₂ i)) + (∏ i ∈ R \ T, v₁ i) + (∏ i ∈ R \ T, v₂ i) +
              (if R = T then 1 else 0)) * monom T x
          else 0 := by
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> simp
    rw [hstep, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun T : Finset (Fin k) => T ⊆ R) = R.powerset := by
      ext T; simp [Finset.mem_powerset]
    rw [hfilt]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hpi : ∀ i, (v₁ + v₂) i = v₁ i + v₂ i := fun _ => rfl
    simp only [hpi]
    ring
  rw [hfn, anf_unique]
  by_cases hsub : S ⊆ R
  · rw [if_pos hsub]
    have hlt : (R \ S).card < 2 := by
      by_contra hge
      exact h ⟨hsub, Nat.le_of_not_lt hge⟩
    have hcases : (R \ S).card = 0 ∨ (R \ S).card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      have hRS : R = S := Finset.Subset.antisymm h0 hsub
      subst hRS
      simp only [Finset.sdiff_self, Finset.prod_empty, ↓reduceIte]
      decide
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have hne : R ≠ S := by
        intro hEq; subst hEq; simp at ha
      rw [ha, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton, if_neg hne]
      have := f2_add_self (v₁ a + v₂ a)
      linear_combination this
  · rw [if_neg hsub]

/-- Standard coordinate directional derivative lowers degree by at least 1 (in general for any `v`). -/
lemma degLe_dirDeriv {k : ℕ} {f : (Fin k → F2) → F2} {d : ℕ}
    (v : Fin k → F2) (hf : DegLe f (d + 1)) : DegLe (dirDeriv v f) d := by
  intro S hS
  have hexp : dirDeriv v f =
      fun x => ∑ R : Finset (Fin k), anfCoeff f R * dirDeriv v (monom R) x := by
    funext x
    have h1 : f = fun y => ∑ R : Finset (Fin k), anfCoeff f R * monom R y :=
      funext (anf_expansion f)
    conv_lhs => rw [h1]
    rw [dirDeriv_sum]
    exact Finset.sum_congr rfl fun R _ => congrFun (dirDeriv_const_mul v (anfCoeff f R) (monom R)) x
  rw [hexp, anfCoeff_sum_gen]
  refine Finset.sum_eq_zero fun R _ => ?_
  rw [anfCoeff_const_mul, anfCoeff_dirDeriv_monom]
  split_ifs with hss
  · have hlt : d + 1 < R.card := by
      have := Finset.card_lt_card hss; omega
    rw [hf R hlt, zero_mul]
  · simp

/-- Coordinate shift `e_g` on ANF: `anfCoeff (dirDeriv (Pi.single g 1) f) S` equals
`anfCoeff f (insert g S)` when `g ∉ S`, and `0` when `g ∈ S`. -/
lemma anfCoeff_dirDeriv_single {k : ℕ} (g : Fin k) (f : (Fin k → F2) → F2) (S : Finset (Fin k)) :
    anfCoeff (dirDeriv (Pi.single g (1 : F2)) f) S =
      if g ∉ S then anfCoeff f (insert g S) else 0 := by
  have hexp : dirDeriv (Pi.single g (1 : F2)) f =
      fun x => ∑ R : Finset (Fin k), anfCoeff f R * dirDeriv (Pi.single g (1 : F2)) (monom R) x := by
    funext x
    have h1 : f = fun y => ∑ R : Finset (Fin k), anfCoeff f R * monom R y :=
      funext (anf_expansion f)
    conv_lhs => rw [h1]
    rw [dirDeriv_sum]
    exact Finset.sum_congr rfl fun R _ => congrFun (dirDeriv_const_mul _ _ _) x
  rw [hexp, anfCoeff_sum_gen]
  have hterm : ∀ R : Finset (Fin k),
      anfCoeff (fun x => anfCoeff f R * dirDeriv (Pi.single g (1 : F2)) (monom R) x) S =
      if g ∉ S ∧ R = insert g S then anfCoeff f (insert g S) else 0 := by
    intro R
    rw [anfCoeff_const_mul, anfCoeff_dirDeriv_monom]
    by_cases hcond : g ∉ S ∧ R = insert g S
    · rcases hcond with ⟨hgS, rfl⟩
      have hss : S ⊂ insert g S := Finset.ssubset_insert hgS
      have hsdiff : insert g S \ S = {g} := by
        ext a; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ha, hna⟩
          · rfl
          · exact absurd ha hna
        · rintro rfl; exact ⟨Or.inl rfl, hgS⟩
      rw [if_pos hss, if_pos ⟨hgS, rfl⟩, hsdiff, Finset.prod_singleton, Pi.single_eq_same, mul_one]
    · rw [if_neg hcond]
      split_ifs with hss
      · have hne : (R \ S).Nonempty := Finset.sdiff_nonempty.mpr hss.2
        have hzero : ∏ i ∈ R \ S, (Pi.single g (1 : F2) : Fin k → F2) i = 0 := by
          by_cases hother : ∃ a ∈ R \ S, a ≠ g
          · rcases hother with ⟨a, ha, hag⟩
            exact Finset.prod_eq_zero ha (Pi.single_eq_of_ne hag _)
          · push Not at hother
            have hsub : R \ S ⊆ {g} := fun a ha => Finset.mem_singleton.mpr (hother a ha)
            have heq : R \ S = {g} := by
              rcases hne with ⟨a, ha⟩
              have hag : a = g := hother a ha
              subst hag
              exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr ha)
            have hgS : g ∉ S := by
              have : g ∈ R \ S := heq ▸ Finset.mem_singleton_self g
              exact (Finset.mem_sdiff.mp this).2
            have hR : R = insert g S := by
              rw [← Finset.union_sdiff_of_subset hss.1, heq, Finset.union_comm, Finset.singleton_union]
            exact absurd ⟨hgS, hR⟩ hcond
        rw [hzero, mul_zero]
      · simp
  rw [Finset.sum_congr rfl fun R _ => hterm R]
  by_cases hgS : g ∉ S
  · simp [hgS]
  · simp [hgS]

end CircuitDiffFourier
