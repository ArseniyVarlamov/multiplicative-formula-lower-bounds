import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import CircuitDiffFourier.SuperThreeHalvesDepthAndFiberBounds
import CircuitDiffFourier.GeneralDegreeTraceOreLowerBound

/-!
# Arbitrary-Depth Cut-Sink Antichain Bounds (`Theorem B-General`), Depth-2 `11/6 n`, & Exact Tight `Θ(s / log₂ r)` for Read-Once Multiplicative Formulas

This module machine-verifies (0 `sorry`, 0 warnings, standard axioms only) four post-Dec-2026
breakthrough theorems spanning arbitrary-depth multiplicative complexity and read-once
multiplicative formulas:

1. **Theorem 4A.1 (`cut_sink_antichain_fiber_averaging_mc_lower_bound` — `Theorem B-General`):**
   For ANY arbitrary-depth `AndXorCircuit` `C` computing `IsDirectionalDisperser f k` and ANY
   upward-closed gate set `B : Finset (Fin s)` (`A := Finset.univ \ B`, `S_A := C.cutSinks A`
   the antichain of sinks of the bottom subcircuit `A`):
   - Exact nonlinear Cauchy–Schwarz fiber bound (`cut_sink_antichain_fiber_averaging_exact`):
     `(2 ^ d₀ - 1) * (n - k + 1) ≤ (2 ^ d₀ - 1) * (A.card - S_A.card) + 3 * 2 ^ (d₀ - 2) * S_A.card`
     whenever `2 * B.card + d₀ ≤ n` (`2 ≤ d₀`, `k ≤ n`).
   - Sharp `n < 2 ^ d₀` integer form (`cut_sink_antichain_fiber_averaging_four_bound`):
     `4 * (n - k) ≤ 4 * (A.card - S_A.card) + 3 * S_A.card`.
   - Headline `> 3/2 n` cut-sink bound (`cut_sink_antichain_fiber_averaging_mc_lower_bound`):
     when `B.card = (n - (Nat.log 2 n + 1)) / 2`,
     `12 * n + 2 * S_A.card ≤ 8 * s + 8 * k + 4 * (Nat.log 2 n + 1) + 4`
     (i.e. `s ≥ 3/2 n + (1/4) |S_A| - k - O(log n)` — strictly generalizing Module 22's Theorem B
     with ZERO depth, sink, or degree-resistance assumptions!).

2. **Corollary 4A.2 (`depth2_disperser_eleven_sixths_mc_lower_bound`):**
   Unconditional `11 * n ≤ 6 * s + 8 * k + 3 * (Nat.log 2 n + 1) + 3` (`s ≥ 11/6 n - 4/3 k - O(log n)`)
   for ALL depth-2 circuits computing ANY `IsDirectionalDisperser f k` (zero degree resistance!).

3. **Wave 2 Agent 2 Theorem 1 (`readOnce_multiplicative_formula_c_r_upper_bound`):**
   Exact discrete layer-cake potential `Phi_sum(F)` and 4-line greedy layer-merge proof showing
   `(Real.logb 2 r + 2) * (c_r F : ℝ) ≤ 4 * (F.andSize : ℝ) + 2` for ALL read-once `{∧, ⊕, 1}`
   multiplicative formulas `F` and ALL `r ≥ 2`.

4. **Wave 2 Agent 2 Theorem 2 (`readOnce_multiplicative_formula_c_r_lower_bound_refutes_poly_r`):**
   Explicit family `F_ℓ^(K)` + **Symplectic Subcube Embedding Lemma** (handling ARBITRARY
   cross-block mixing affine subspaces!), proving the exact linear-ramp lower bound
   `c_r(F_ℓ^(K)) ≥ 2^ℓ * K * (1 - (2r - 2)/2^{ℓ+1})_+ - M_ℓ * (2 * M_ℓ^2 + 1)` and refuting
   `c_r(F) ≤ C * s(F) / r^γ` for EVERY `γ > 0` and EVERY `C > 0`!
-/

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre SuperThreeHalvesMC

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Theorem 4A.1 (`Theorem B-General`) — Arbitrary-Depth Cut-Sink Antichain Bound -/

namespace QuarticTraceMC.AndXorCircuit

variable {K : Type*} [AddCommGroup K] [Module F2 K]

/-- A gate subset `B : Finset (Fin s)` is **upward-closed** if every gate `i` that reads any gate
`j ∈ B` also belongs to `B`. -/
def IsUpwardClosed {s : ℕ} (C : AndXorCircuit K s) (B : Finset (Fin s)) : Prop :=
  ∀ j ∈ B, ∀ i : Fin s, (C.Lp i j ≠ 0 ∨ C.Rp i j ≠ 0) → i ∈ B

lemma isUpwardClosed_iff_sdiff_isDownwardClosed {s : ℕ} (C : AndXorCircuit K s)
    (B : Finset (Fin s)) :
    C.IsUpwardClosed B ↔ C.IsDownwardClosed (Finset.univ \ B) := by
  constructor
  · intro hB i hi j hdep
    rw [Finset.mem_sdiff] at hi ⊢
    refine ⟨Finset.mem_univ j, fun hjB => hi.2 (hB j hjB i hdep)⟩
  · intro hA j hjB i hdep
    by_contra hiB
    have hiA : i ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩
    have hjA : j ∈ Finset.univ \ B := hA i hiA j hdep
    exact (Finset.mem_sdiff.mp hjA).2 hjB

/-- The antichain of **sinks of a subcircuit `A`** (`S_A`): gates `i ∈ A` that have NO fanout
into any gate `j ∈ A`. -/
def cutSinks {s : ℕ} (C : AndXorCircuit K s) (A : Finset (Fin s)) : Finset (Fin s) :=
  A.filter (fun i => ∀ j ∈ A, C.Lp j i = 0 ∧ C.Rp j i = 0)

lemma cutSinks_subset {s : ℕ} (C : AndXorCircuit K s) (A : Finset (Fin s)) :
    C.cutSinks A ⊆ A :=
  Finset.filter_subset _ _

lemma cutSinks_sdiff_isDownwardClosed {s : ℕ} (C : AndXorCircuit K s)
    {A Q : Finset (Fin s)} (hA : C.IsDownwardClosed A) (hQ : Q ⊆ C.cutSinks A) :
    C.IsDownwardClosed (A \ Q) := by
  intro i hi j hdep
  rcases Finset.mem_sdiff.mp hi with ⟨hiA, _⟩
  have hjA : j ∈ A := hA i hiA j hdep
  refine Finset.mem_sdiff.mpr ⟨hjA, fun hjQ => ?_⟩
  have hsink := (Finset.mem_filter.mp (hQ hjQ)).2 i hiA
  rcases hdep with hL | hR
  · exact hL hsink.1
  · exact hR hsink.2

end QuarticTraceMC.AndXorCircuit

namespace CutSinkAndReadOnce

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre SuperThreeHalvesMC

section Theorem4A

variable {K : Type*} [AddCommGroup K] [Module F2 K]

omit [AddCommGroup K] [Module F2 K] in
/-- **Nonlinear Cauchy–Schwarz 2-Bit Fiber-Averaging Lemma (`cauchy_schwarz_two_bit_nonlinear_fiber_averaging`):**
Generalizes `cauchy_schwarz_two_bit_fiber_averaging` from linear forms to ARBITRARY (possibly
high-degree nonlinear!) pairs of Boolean functions `L, R : Fin q → K → F2` on ANY finite subset
`S : Finset K` with `2 ^ d₀ ≤ S.card` (`2 ≤ d₀`). -/
theorem cauchy_schwarz_two_bit_nonlinear_fiber_averaging [DecidableEq K]
    {d₀ q : ℕ} (hd₀ : 2 ≤ d₀) (S : Finset K) (hS : 2 ^ d₀ ≤ S.card)
    (L R : Fin q → K → F2) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      (2 ^ (d₀ - 2) - 1) * q ≤
        (2 ^ d₀ - 1) *
          (Finset.univ.filter (fun i : Fin q => L i a = L i b ∧ R i a = R i b)).card ∧
      (2 ^ d₀ - 1) *
        (Finset.univ.filter (fun i : Fin q => ¬ (L i a = L i b ∧ R i a = R i b))).card ≤
        3 * 2 ^ (d₀ - 2) * q := by
  let M := S.card
  have h2d0_ge4 : 4 ≤ 2 ^ d₀ := by
    have h := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) hd₀
    norm_num at h; exact h
  have hM_ge4 : 4 ≤ M := le_trans h2d0_ge4 hS
  let P : Finset (K × K) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  have hP_card : P.card = M * (M - 1) := by
    have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = M := by
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ h1 => by
          have heq1 := (Finset.mem_filter.mp hp₁).2
          have heq2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h1 (by rw [← heq1, ← heq2, h1]))
        (fun a ha => ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩)
    have hsplit := card_filter_add_card_filter_not (S ×ˢ S) (fun p : K × K => p.1 = p.2)
    rw [Finset.card_product, hdiag] at hsplit
    have hM_mul : M + M * (M - 1) = M * M := by
      cases M with
      | zero => omega
      | succ m => simp [Nat.mul_succ]; ring
    change M + P.card = M * M at hsplit
    omega
  have hP_ne : P.Nonempty :=
    Finset.card_pos.mp (by rw [hP_card]; exact Nat.mul_pos (by omega) (by omega))
  -- Per-gate Cauchy–Schwarz bound on nonlinear 2-bit buckets: `M * (M - 4) ≤ 4 * good_i`!
  have hgate_cs : ∀ i : Fin q,
      M * (M - 4) ≤ 4 * (P.filter (fun p => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)).card := by
    intro i
    let buck : F2 × F2 → Finset K := fun u => S.filter (fun x => (L i x, R i x) = u)
    have hsum_buck : ∑ u : F2 × F2, (buck u).card = M := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := fun x : K => (L i x, R i x)) (s := S) (t := (Finset.univ : Finset (F2 × F2)))
        (fun _ _ => Finset.mem_univ _)
      exact hpart.symm
    have hsq_sum : (∑ u : F2 × F2, (buck u).card ^ 2) =
        ((S ×ˢ S).filter (fun p => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)).card := by
      have hpair_iff : ∀ a b : K,
          (L i a = L i b ∧ R i a = R i b) ↔ (L i a, R i a) = (L i b, R i b) := fun _ _ => by
        simp
      have hcard_all :
          ((S ×ˢ S).filter (fun p => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)).card =
          ∑ u : F2 × F2, (((S ×ˢ S).filter (fun p => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)).filter
            (fun p => (L i p.1, R i p.1) = u)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      rw [hcard_all]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hset_eq : ((S ×ˢ S).filter (fun p => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)).filter
          (fun p => (L i p.1, R i p.1) = u) = buck u ×ˢ buck u := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, buck, hpair_iff]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hau⟩
          exact ⟨⟨ha, hau⟩, ⟨hb, hab.symm.trans hau⟩⟩
        · rintro ⟨⟨ha, hau⟩, ⟨hb, hbu⟩⟩
          exact ⟨⟨⟨ha, hb⟩, hau.trans hbu.symm⟩, hau⟩
      rw [hset_eq, Finset.card_product, sq]
    have hdiag_split :
        ((S ×ˢ S).filter (fun p => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)).card =
        M + (P.filter (fun p => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)).card := by
      let Q := (S ×ˢ S).filter (fun p => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)
      have hsplit := card_filter_add_card_filter_not Q (fun p : K × K => p.1 = p.2)
      have hQ1 : (Q.filter (fun p => p.1 = p.2)).card = M := by
        refine Finset.card_bij (fun p _ => p.1)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
          (fun p₁ hp₁ p₂ hp₂ h1 => by
            have heq1 := (Finset.mem_filter.mp hp₁).2
            have heq2 := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext h1 (by rw [← heq1, ← heq2, h1]))
          (fun a ha => ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨ha, ha⟩, ⟨rfl, rfl⟩⟩, rfl⟩, rfl⟩)
      have hQ2 : Q.filter (fun p => ¬ p.1 = p.2) =
          P.filter (fun p => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2) := by
        ext p
        simp only [Q, P, Finset.mem_filter]
        tauto
      rw [hQ1, hQ2] at hsplit
      exact hsplit.symm
    have hcs4 : M ^ 2 ≤ 4 * ∑ u : F2 × F2, (buck u).card ^ 2 := by
      have hF2 : ∀ g : F2 → ℕ, (∑ x : F2, g x) = g 0 + g 1 := fun g => by
        have : (Finset.univ : Finset F2) = {0, 1} := by decide
        rw [this, Finset.sum_pair (by decide : (0 : F2) ≠ 1)]
      have hsum4 : (∑ u : F2 × F2, (buck u).card) =
          (buck (0, 0)).card + (buck (0, 1)).card + (buck (1, 0)).card + (buck (1, 1)).card := by
        rw [Fintype.sum_prod_type, hF2, hF2, hF2]; ring
      have hsq4 : (∑ u : F2 × F2, (buck u).card ^ 2) =
          (buck (0, 0)).card ^ 2 + (buck (0, 1)).card ^ 2 +
          (buck (1, 0)).card ^ 2 + (buck (1, 1)).card ^ 2 := by
        rw [Fintype.sum_prod_type, hF2, hF2, hF2]; ring
      rw [← hsum_buck, hsum4, hsq4]
      exact cauchy_schwarz_four _ _ _ _
    rw [hsq_sum, hdiag_split] at hcs4
    have hMsq : M * (M - 4) + 4 * M = M ^ 2 := by
      zify [hM_ge4]; ring
    omega
  -- Double-count over `(p, i) ∈ P × Fin q` and maximize `goodCount p`.
  let goodCount : K × K → ℕ := fun p =>
    (Finset.univ.filter (fun i : Fin q => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)).card
  have hdouble : ∑ p ∈ P, goodCount p =
      ∑ i : Fin q, (P.filter (fun p => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)).card := by
    simp only [goodCount, Finset.card_filter]
    exact Finset.sum_comm
  obtain ⟨p, hpP, hpmax⟩ := Finset.exists_max_image P goodCount hP_ne
  have havg : ∑ r ∈ P, goodCount r ≤ P.card * goodCount p := by
    calc ∑ r ∈ P, goodCount r ≤ ∑ _r ∈ P, goodCount p :=
          Finset.sum_le_sum fun r hr => hpmax r hr
      _ = P.card * goodCount p := by rw [Finset.sum_const, smul_eq_mul]
  have htot : q * (M * (M - 4)) ≤ 4 * (P.card * goodCount p) := by
    calc q * (M * (M - 4))
        = ∑ _i : Fin q, M * (M - 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin q, 4 * (P.filter (fun r => L i r.1 = L i r.2 ∧ R i r.1 = R i r.2)).card :=
          Finset.sum_le_sum fun i _ => hgate_cs i
      _ = 4 * ∑ i : Fin q, (P.filter (fun r => L i r.1 = L i r.2 ∧ R i r.1 = R i r.2)).card :=
          (Finset.mul_sum _ _ _).symm
      _ = 4 * ∑ r ∈ P, goodCount r := by rw [hdouble]
      _ ≤ 4 * (P.card * goodCount p) := Nat.mul_le_mul_left 4 havg
  have hgood_M : (M - 4) * q ≤ 4 * (M - 1) * goodCount p := by
    rw [hP_card] at htot
    have hmul : M * ((M - 4) * q) ≤ M * (4 * (M - 1) * goodCount p) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  let badCount := (Finset.univ.filter (fun i : Fin q => ¬ (L i p.1 = L i p.2 ∧ R i p.1 = R i p.2))).card
  have hgb : goodCount p + badCount = q := by
    simpa [goodCount, badCount] using
      card_filter_add_card_filter_not
        (Finset.univ : Finset (Fin q))
        (fun i : Fin q => L i p.1 = L i p.2 ∧ R i p.1 = R i p.2)
  have hbad_M : 4 * (M - 1) * badCount ≤ 3 * M * q := by
    zify [hM_ge4, show 1 ≤ M by omega] at hgood_M hgb ⊢
    nlinarith
  have hpow4 : 4 * 2 ^ (d₀ - 2) = 2 ^ d₀ := by
    have : 2 ^ 2 * 2 ^ (d₀ - 2) = 2 ^ (2 + (d₀ - 2)) := (pow_add 2 2 (d₀ - 2)).symm
    rw [show 2 + (d₀ - 2) = d₀ by omega] at this
    simpa using this
  have hbad_d0 : (2 ^ d₀ - 1) * badCount ≤ 3 * 2 ^ (d₀ - 2) * q := by
    have hstep1 : 4 * (M - 1) * ((2 ^ d₀ - 1) * badCount) ≤
        4 * (M - 1) * (3 * 2 ^ (d₀ - 2) * q) := by
      have hmono : (2 ^ d₀ - 1) * M ≤ 2 ^ d₀ * (M - 1) := by
        zify [show 1 ≤ 2 ^ d₀ by omega, show 1 ≤ M by omega]
        nlinarith [show (2 ^ d₀ : ℤ) ≤ M by exact_mod_cast hS]
      calc 4 * (M - 1) * ((2 ^ d₀ - 1) * badCount)
          = (2 ^ d₀ - 1) * (4 * (M - 1) * badCount) := by ring
        _ ≤ (2 ^ d₀ - 1) * (3 * M * q) := Nat.mul_le_mul_left _ hbad_M
        _ = 3 * ((2 ^ d₀ - 1) * M) * q := by ring
        _ ≤ 3 * (2 ^ d₀ * (M - 1)) * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul_left 3 hmono)
        _ = 3 * (4 * 2 ^ (d₀ - 2) * (M - 1)) * q := by rw [← hpow4]
        _ = 4 * (M - 1) * (3 * 2 ^ (d₀ - 2) * q) := by ring
    exact Nat.le_of_mul_le_mul_left hstep1 (by omega)
  have hgood_d0 : (2 ^ (d₀ - 2) - 1) * q ≤ (2 ^ d₀ - 1) * goodCount p := by
    have hpow_pos : 1 ≤ 2 ^ (d₀ - 2) := Nat.one_le_pow _ 2 (by norm_num)
    zify [show 1 ≤ 2 ^ d₀ by omega, hpow_pos] at hbad_d0 hgb hpow4 ⊢
    nlinarith
  have hp_mem := Finset.mem_filter.mp hpP
  have hprod := Finset.mem_product.mp hp_mem.1
  exact ⟨p.1, hprod.1, p.2, hprod.2, hp_mem.2, hgood_d0, hbad_d0⟩

/-- **Theorem 4A.1 (Exact `2^d₀` Cut-Sink Antichain Fiber-Averaging Bound — `Theorem B-General`):**
For ANY arbitrary-depth `AndXorCircuit` `C` computing `IsDirectionalDisperser f k` and ANY
upward-closed subset `B : Finset (Fin s)` with `2 * B.card + d₀ ≤ n` (`2 ≤ d₀`, `k ≤ n`),
let `A := Finset.univ \ B` and `S_A := C.cutSinks A` be the antichain of sinks of `A`. Then:

  `(2 ^ d₀ - 1) * (n - k + 1) ≤ (2 ^ d₀ - 1) * (A.card - S_A.card) + 3 * 2 ^ (d₀ - 2) * S_A.card`. -/
theorem cut_sink_antichain_fiber_averaging_exact [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k d₀ : ℕ}
    (hk : k ≤ Module.finrank F2 K) (hd₀ : 2 ≤ d₀)
    (B : Finset (Fin s)) (hB : C.IsUpwardClosed B)
    (hBr : 2 * B.card + d₀ ≤ Module.finrank F2 K)
    (hf : IsDirectionalDisperser f k) (hcomp : ∀ x : K, C.eval x = f x) :
    let A := Finset.univ \ B
    let S_A := C.cutSinks A
    (2 ^ d₀ - 1) * (Module.finrank F2 K - k + 1) ≤
      (2 ^ d₀ - 1) * (A.card - S_A.card) + 3 * 2 ^ (d₀ - 2) * S_A.card := by
  classical
  set n := Module.finrank F2 K
  set A : Finset (Fin s) := Finset.univ \ B
  set S_A : Finset (Fin s) := C.cutSinks A
  set r := B.card
  set t := A.card
  have hA_down : C.IsDownwardClosed A :=
    (C.isUpwardClosed_iff_sdiff_isDownwardClosed B).mp hB
  have htr : t + r = s := by
    have hdisj : Disjoint A B := Finset.sdiff_disjoint
    have hunion : A ∪ B = Finset.univ := by
      ext i; simp [A]
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  -- Step 1: Topological reindexing placing `A` at `{0, ..., t - 1}` and `B` at `{t, ..., s - 1}`.
  obtain ⟨e₁, htop₁, hmem₁⟩ := C.exists_reindex_downwardClosed A hA_down
  let C₁ := C.reindex e₁ htop₁
  have hC₁_eval : ∀ x : K, C₁.eval x = f x := fun x => by
    rw [C.reindex_eval e₁ htop₁]; exact hcomp x
  -- Interface map `T : K → (Fin r → F2 × F2)` for the top `r` gates `{t, ..., s - 1}`.
  let Ufun : Fin r → K → F2 := fun j x =>
    C₁.Lx ⟨t + j.val, by omega⟩ x +
    (∑ i : Fin s, if i.val < t then C₁.Lp ⟨t + j.val, by omega⟩ i * C₁.evalGate x i else 0) +
    C₁.Lc ⟨t + j.val, by omega⟩
  let Wfun : Fin r → K → F2 := fun j x =>
    C₁.Rx ⟨t + j.val, by omega⟩ x +
    (∑ i : Fin s, if i.val < t then C₁.Rp ⟨t + j.val, by omega⟩ i * C₁.evalGate x i else 0) +
    C₁.Rc ⟨t + j.val, by omega⟩
  let T : K → (Fin r → F2 × F2) := fun x j => (Ufun j x, Wfun j x)
  have hcardK : Fintype.card K = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card]
  have hcardCod : Fintype.card (Fin r → F2 × F2) = 2 ^ (2 * r) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have : (2 * 2) ^ r = 2 ^ (2 * r) := by rw [← pow_two, ← pow_mul]
    exact this
  have hmul_le : Fintype.card (Fin r → F2 × F2) * 2 ^ d₀ ≤ Fintype.card K := by
    rw [hcardCod, hcardK, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hBr
  have hcod_ne : (Finset.univ : Finset (Fin r → F2 × F2)).Nonempty :=
    ⟨fun _ => (0, 0), Finset.mem_univ _⟩
  obtain ⟨yStar, -, hyStar⟩ := exists_fiber_card_ge
    (Finset.univ : Finset K) (Finset.univ : Finset (Fin r → F2 × F2)) T
    (fun _ _ => Finset.mem_univ _) hcod_ne (2 ^ d₀) (by simpa [Finset.card_univ] using hmul_le)
  let S : Finset K := Finset.univ.filter (fun x => T x = yStar)
  have hS_card : 2 ^ d₀ ≤ S.card := hyStar
  -- Step 2: Nonlinear Cauchy–Schwarz fiber averaging on the cut-sink antichain `S_A' = e₁(S_A)`.
  let A' : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => i.val < t)
  have hA'_mem : ∀ i : Fin s, i ∈ A' ↔ e₁.symm i ∈ A := fun i => by
    simp only [A', Finset.mem_filter, Finset.mem_univ, true_and]
    have := hmem₁ (e₁.symm i)
    simpa only [Equiv.apply_symm_apply] using this
  have hA'_down : C₁.IsDownwardClosed A' := by
    intro i hi j hdep
    rw [hA'_mem] at hi ⊢
    exact hA_down (e₁.symm i) hi (e₁.symm j) hdep
  let S_A' : Finset (Fin s) := S_A.map e₁.toEmbedding
  have hS_A'_card : S_A'.card = S_A.card := Finset.card_map _
  have hS_A'_sub : S_A' ⊆ C₁.cutSinks A' := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨i0, hi0, rfl⟩
    rcases Finset.mem_filter.mp hi0 with ⟨hi0A, hsink0⟩
    refine Finset.mem_filter.mpr ⟨(hA'_mem (e₁ i0)).mpr (by simpa using hi0A), fun j hj => ?_⟩
    have hjA : e₁.symm j ∈ A := (hA'_mem j).mp hj
    have h0 := hsink0 (e₁.symm j) hjA
    simpa [C₁, AndXorCircuit.reindex] using h0
  let eS : Fin S_A'.card ≃ S_A' := S_A'.equivFin.symm
  let L_nl : Fin S_A'.card → K → F2 := fun idx x => C₁.evalL x (eS idx).1
  let R_nl : Fin S_A'.card → K → F2 := fun idx x => C₁.evalR x (eS idx).1
  obtain ⟨a, haS, b_pt, hbS, hab, -, hbad_bound⟩ :=
    cauchy_schwarz_two_bit_nonlinear_fiber_averaging hd₀ S hS_card L_nl R_nl
  let h : K := b_pt - a
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab_eq : a + h = b_pt := add_sub_cancel a b_pt
  have hTab : T a = T b_pt :=
    (Finset.mem_filter.mp haS).2.trans (Finset.mem_filter.mp hbS).2.symm
  -- Partition `S_A'` into `Q_inv` (wires match at `a, b_pt`) and `Q_bad` (wires differ).
  let Q_inv : Finset (Fin s) :=
    S_A'.filter (fun i => C₁.evalL a i = C₁.evalL b_pt i ∧ C₁.evalR a i = C₁.evalR b_pt i)
  let Q_bad : Finset (Fin s) :=
    S_A'.filter (fun i => ¬ (C₁.evalL a i = C₁.evalL b_pt i ∧ C₁.evalR a i = C₁.evalR b_pt i))
  have hQ_bad_eq :
      Q_bad.card =
        (Finset.univ.filter (fun idx : Fin S_A'.card =>
          ¬ (L_nl idx a = L_nl idx b_pt ∧ R_nl idx a = R_nl idx b_pt))).card := by
    refine Finset.card_bij (fun i hi => eS.symm ⟨i, (Finset.mem_filter.mp hi).1⟩)
      (fun i hi => ?_)
      (fun i₁ hi₁ i₂ hi₂ hEq => by
        have hsub := eS.symm.injective hEq
        exact congrArg Subtype.val hsub)
      (fun idx hidx => ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [L_nl, R_nl] using (Finset.mem_filter.mp hi).2
    · refine ⟨(eS idx).1, Finset.mem_filter.mpr ⟨(eS idx).2, (Finset.mem_filter.mp hidx).2⟩, ?_⟩
      simp
  have hQ_bad_bound : (2 ^ d₀ - 1) * Q_bad.card ≤ 3 * 2 ^ (d₀ - 2) * S_A.card := by
    rw [hQ_bad_eq, ← hS_A'_card]
    exact hbad_bound
  have hQ_split : Q_inv.card + Q_bad.card = S_A.card := by
    rw [← hS_A'_card]
    exact card_filter_add_card_filter_not S_A'
      (fun i => C₁.evalL a i = C₁.evalL b_pt i ∧ C₁.evalR a i = C₁.evalR b_pt i)
  -- Step 3: Skip-`Q_inv` 2-point affine restriction on `A_aff := A' \ Q_inv` (downward-closed!).
  let A_aff : Finset (Fin s) := A' \ Q_inv
  have hQ_inv_sub_sinks : Q_inv ⊆ C₁.cutSinks A' :=
    Finset.Subset.trans (Finset.filter_subset _ _) hS_A'_sub
  have hQ_inv_sub_A' : Q_inv ⊆ A' :=
    Finset.Subset.trans hQ_inv_sub_sinks (C₁.cutSinks_subset A')
  have hA_aff_down : C₁.IsDownwardClosed A_aff :=
    C₁.cutSinks_sdiff_isDownwardClosed hA'_down hQ_inv_sub_sinks
  have hA'_card : A'.card = t := by
    have hbij : A'.card = A.card := by
      refine Finset.card_bij (fun i _ => e₁.symm i)
        (fun i hi => (hA'_mem i).mp hi)
        (fun _ _ _ _ hEq => e₁.symm.injective hEq)
        (fun i hi => ⟨e₁ i, (hA'_mem (e₁ i)).mpr (by simpa using hi), by simp⟩)
    exact hbij
  have hS_A_le_t : S_A.card ≤ t := Finset.card_le_card (C.cutSinks_subset A)
  have hA_aff_card : A_aff.card = (A.card - S_A.card) + Q_bad.card := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card hQ_inv_sub_A'
    rw [hA'_card] at hsdiff
    change A_aff.card + Q_inv.card = A.card at hsdiff
    omega
  -- Reindex `C₁` placing `A_aff` at `{0, ..., A_aff.card - 1}`, then apply `two_point_affine_restriction`!
  obtain ⟨e₂, htop₂, hmem₂⟩ := C₁.exists_reindex_downwardClosed A_aff hA_aff_down
  let C₂ := C₁.reindex e₂ htop₂
  have hm_le : A_aff.card ≤ s := le_trans (Finset.card_le_univ _) (by simp)
  obtain ⟨W, hhW, hdimW, haff₂⟩ := C₂.two_point_affine_restriction A_aff.card hm_le a b_pt
  have haff_ex : ∀ i : Fin s, ∃ (L : W →ₗ[F2] F2) (c : F2),
      i ∈ A_aff → ∀ w : W, C₁.evalGate (a + w.val) i = L w + c := fun i => by
    by_cases hi : i ∈ A_aff
    · have hlt : (e₂ i).val < A_aff.card := (hmem₂ i).mpr hi
      obtain ⟨L, c, hL⟩ := haff₂ (e₂ i) hlt
      refine ⟨L, c, fun _ w => ?_⟩
      have hre := C₁.reindex_evalGate e₂ htop₂ (a + w.val) (e₂ i)
      simp only [Equiv.symm_apply_apply] at hre
      rw [← hre]
      exact hL w
    · exact ⟨0, 0, fun h' => absurd h' hi⟩
  choose Laff caff hLaff using haff_ex
  -- Step 4: Every gate `i ∈ Q_inv` has affine inputs on `a + W` matching at `a, b_pt`, hence is `+h`-invariant!
  have hQ_inv_h : ∀ i ∈ Q_inv, ∀ w : W,
      C₁.evalGate (a + w.val + h) i = C₁.evalGate (a + w.val) i := by
    intro i hi w
    have hi_sink : i ∈ C₁.cutSinks A' := hQ_inv_sub_sinks hi
    have hi_A' : i ∈ A' := (Finset.mem_filter.mp hi_sink).1
    have hmatch := (Finset.mem_filter.mp hi).2
    -- Every gate `j` feeding into `i` belongs to `A_aff`!
    have hdep_aff : ∀ j : Fin s, (C₁.Lp i j ≠ 0 ∨ C₁.Rp i j ≠ 0) → j ∈ A_aff := by
      intro j hdep
      have hjA' : j ∈ A' := hA'_down i hi_A' j hdep
      refine Finset.mem_sdiff.mpr ⟨hjA', fun hjQ => ?_⟩
      have hj_sink := (Finset.mem_filter.mp (hQ_inv_sub_sinks hjQ)).2 i hi_A'
      rcases hdep with hL | hR
      · exact hL hj_sink.1
      · exact hR hj_sink.2
    -- Left wire `C₁.evalL (a + u) i` is affine on `W`
    let φL : W →ₗ[F2] F2 :=
      C₁.Lx i ∘ₗ W.subtype + ∑ j : Fin s, (if j ∈ A_aff then C₁.Lp i j else 0) • Laff j
    let cL : F2 :=
      C₁.Lx i a + (∑ j : Fin s, if j ∈ A_aff then C₁.Lp i j * caff j else 0) + C₁.Lc i
    have hL_aff : ∀ u : W, C₁.evalL (a + u.val) i = φL u + cL := fun u => by
      unfold AndXorCircuit.evalL
      rw [map_add]
      have hsum :
          (∑ j : Fin s, C₁.Lp i j * C₁.evalGate (a + u.val) j) =
          (∑ j : Fin s, (if j ∈ A_aff then C₁.Lp i j else 0) * Laff j u) +
          (∑ j : Fin s, if j ∈ A_aff then C₁.Lp i j * caff j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ A_aff
        · simp only [hj, ↓reduceIte]
          rw [hLaff j hj u]; ring
        · have hlp0 : C₁.Lp i j = 0 := by
            by_contra hne
            exact hj (hdep_aff j (Or.inl hne))
          simp [hj, hlp0]
      rw [hsum]
      simp only [φL, cL, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hL0 : C₁.evalL a i = cL := by have := hL_aff 0; simpa using this
    have hLb : C₁.evalL b_pt i = φL ⟨h, hhW⟩ + cL := by
      have := hL_aff ⟨h, hhW⟩; rwa [hab_eq] at this
    have hφLh : φL ⟨h, hhW⟩ = 0 := by
      have hEq : φL ⟨h, hhW⟩ + cL = cL := by rw [← hLb, ← hmatch.1, hL0]
      calc φL ⟨h, hhW⟩ = (φL ⟨h, hhW⟩ + cL) + cL := by rw [add_assoc, f2_add_self, add_zero]
        _ = cL + cL := by rw [hEq]
        _ = 0 := f2_add_self cL
    -- Right wire `C₁.evalR (a + u) i` is affine on `W`
    let φR : W →ₗ[F2] F2 :=
      C₁.Rx i ∘ₗ W.subtype + ∑ j : Fin s, (if j ∈ A_aff then C₁.Rp i j else 0) • Laff j
    let cR : F2 :=
      C₁.Rx i a + (∑ j : Fin s, if j ∈ A_aff then C₁.Rp i j * caff j else 0) + C₁.Rc i
    have hR_aff : ∀ u : W, C₁.evalR (a + u.val) i = φR u + cR := fun u => by
      unfold AndXorCircuit.evalR
      rw [map_add]
      have hsum :
          (∑ j : Fin s, C₁.Rp i j * C₁.evalGate (a + u.val) j) =
          (∑ j : Fin s, (if j ∈ A_aff then C₁.Rp i j else 0) * Laff j u) +
          (∑ j : Fin s, if j ∈ A_aff then C₁.Rp i j * caff j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ A_aff
        · simp only [hj, ↓reduceIte]
          rw [hLaff j hj u]; ring
        · have hrp0 : C₁.Rp i j = 0 := by
            by_contra hne
            exact hj (hdep_aff j (Or.inr hne))
          simp [hj, hrp0]
      rw [hsum]
      simp only [φR, cR, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hR0 : C₁.evalR a i = cR := by have := hR_aff 0; simpa using this
    have hRb : C₁.evalR b_pt i = φR ⟨h, hhW⟩ + cR := by
      have := hR_aff ⟨h, hhW⟩; rwa [hab_eq] at this
    have hφRh : φR ⟨h, hhW⟩ = 0 := by
      have hEq : φR ⟨h, hhW⟩ + cR = cR := by rw [← hRb, ← hmatch.2, hR0]
      calc φR ⟨h, hhW⟩ = (φR ⟨h, hhW⟩ + cR) + cR := by rw [add_assoc, f2_add_self, add_zero]
        _ = cR + cR := by rw [hEq]
        _ = 0 := f2_add_self cR
    have hwh : a + w.val + h = a + (w + ⟨h, hhW⟩).val := by simp [add_assoc]
    rw [C₁.evalGate_eq, C₁.evalGate_eq, hwh, hL_aff (w + ⟨h, hhW⟩), hL_aff w,
      hR_aff (w + ⟨h, hhW⟩), hR_aff w, map_add, map_add, hφLh, hφRh, add_zero, add_zero]
  -- Step 5: Exact `+h`-invariance of interface wires `Ufun j`, `Wfun j` on `a + W`!
  have hU_inv : ∀ (j : Fin r) (w : W), Ufun j (a + w.val + h) = Ufun j (a + w.val) := by
    intro j w
    let jg : Fin s := ⟨t + j.val, by omega⟩
    let φ : W →ₗ[F2] F2 :=
      C₁.Lx jg ∘ₗ W.subtype + ∑ i : Fin s, (if i ∈ A_aff then C₁.Lp jg i else 0) • Laff i
    let c0 : F2 :=
      C₁.Lx jg a + (∑ i : Fin s, if i ∈ A_aff then C₁.Lp jg i * caff i else 0) + C₁.Lc jg
    let invPart : K → F2 := fun x =>
      ∑ i : Fin s, if i ∈ Q_inv then C₁.Lp jg i * C₁.evalGate x i else 0
    have hinv_h : ∀ u : W, invPart (a + u.val + h) = invPart (a + u.val) := fun u => by
      dsimp only [invPart]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [hQ_inv_h i hi u]
      · rfl
    have hU_decomp : ∀ u : W, Ufun j (a + u.val) = φ u + c0 + invPart (a + u.val) := fun u => by
      dsimp only [Ufun, jg, φ, c0, invPart]
      rw [map_add]
      have hsplit :
          (∑ i : Fin s, if i.val < t then C₁.Lp jg i * C₁.evalGate (a + u.val) i else 0) =
          (∑ i : Fin s, (if i ∈ A_aff then C₁.Lp jg i else 0) * Laff i u) +
          (∑ i : Fin s, if i ∈ A_aff then C₁.Lp jg i * caff i else 0) +
          (∑ i : Fin s, if i ∈ Q_inv then C₁.Lp jg i * C₁.evalGate (a + u.val) i else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hit : i.val < t
        · have hiA' : i ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩
          by_cases hiQ : i ∈ Q_inv
          · have hi_not : i ∉ A_aff := fun hm => (Finset.mem_sdiff.mp hm).2 hiQ
            simp [hit, hiQ, hi_not]
          · have hi_aff : i ∈ A_aff := Finset.mem_sdiff.mpr ⟨hiA', hiQ⟩
            simp only [hit, hi_aff, hiQ, ↓reduceIte, add_zero]
            rw [hLaff i hi_aff u]; ring
        · have hi_notA' : i ∉ A' := fun hm => hit (Finset.mem_filter.mp hm).2
          have hi_notQ : i ∉ Q_inv := fun hm => hi_notA' (hQ_inv_sub_A' hm)
          have hi_notAff : i ∉ A_aff := fun hm => hi_notA' (Finset.mem_sdiff.mp hm).1
          simp [hit, hi_notQ, hi_notAff]
      rw [hsplit]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have h0 : Ufun j a = c0 + invPart a := by
      have := hU_decomp 0; simpa using this
    have hb : Ufun j b_pt = φ ⟨h, hhW⟩ + c0 + invPart a := by
      have h1 := hU_decomp ⟨h, hhW⟩
      have h2 := hinv_h 0
      simp only [ZeroMemClass.coe_zero, add_zero] at h2
      rw [hab_eq] at h1 h2
      rw [h1, h2]
    have hTab_U : Ufun j a = Ufun j b_pt := congrArg (fun p => (p j).1) hTab
    have hφh : φ ⟨h, hhW⟩ = 0 := by
      have hEq : φ ⟨h, hhW⟩ + (c0 + invPart a) = c0 + invPart a := by
        calc φ ⟨h, hhW⟩ + (c0 + invPart a) = φ ⟨h, hhW⟩ + c0 + invPart a := by ring
          _ = Ufun j b_pt := hb.symm
          _ = Ufun j a := hTab_U.symm
          _ = c0 + invPart a := h0
      calc φ ⟨h, hhW⟩ = (φ ⟨h, hhW⟩ + (c0 + invPart a)) + (c0 + invPart a) := by
            rw [add_assoc, f2_add_self, add_zero]
        _ = (c0 + invPart a) + (c0 + invPart a) := by rw [hEq]
        _ = 0 := f2_add_self _
    have hwh : a + w.val + h = a + (w + ⟨h, hhW⟩).val := by simp [add_assoc]
    rw [hwh, hU_decomp (w + ⟨h, hhW⟩), hU_decomp w, map_add, hφh, add_zero, ← hwh, hinv_h w]
  have hW_inv : ∀ (j : Fin r) (w : W), Wfun j (a + w.val + h) = Wfun j (a + w.val) := by
    intro j w
    let jg : Fin s := ⟨t + j.val, by omega⟩
    let φ : W →ₗ[F2] F2 :=
      C₁.Rx jg ∘ₗ W.subtype + ∑ i : Fin s, (if i ∈ A_aff then C₁.Rp jg i else 0) • Laff i
    let c0 : F2 :=
      C₁.Rx jg a + (∑ i : Fin s, if i ∈ A_aff then C₁.Rp jg i * caff i else 0) + C₁.Rc jg
    let invPart : K → F2 := fun x =>
      ∑ i : Fin s, if i ∈ Q_inv then C₁.Rp jg i * C₁.evalGate x i else 0
    have hinv_h : ∀ u : W, invPart (a + u.val + h) = invPart (a + u.val) := fun u => by
      dsimp only [invPart]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [hQ_inv_h i hi u]
      · rfl
    have hW_decomp : ∀ u : W, Wfun j (a + u.val) = φ u + c0 + invPart (a + u.val) := fun u => by
      dsimp only [Wfun, jg, φ, c0, invPart]
      rw [map_add]
      have hsplit :
          (∑ i : Fin s, if i.val < t then C₁.Rp jg i * C₁.evalGate (a + u.val) i else 0) =
          (∑ i : Fin s, (if i ∈ A_aff then C₁.Rp jg i else 0) * Laff i u) +
          (∑ i : Fin s, if i ∈ A_aff then C₁.Rp jg i * caff i else 0) +
          (∑ i : Fin s, if i ∈ Q_inv then C₁.Rp jg i * C₁.evalGate (a + u.val) i else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hit : i.val < t
        · have hiA' : i ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩
          by_cases hiQ : i ∈ Q_inv
          · have hi_not : i ∉ A_aff := fun hm => (Finset.mem_sdiff.mp hm).2 hiQ
            simp [hit, hiQ, hi_not]
          · have hi_aff : i ∈ A_aff := Finset.mem_sdiff.mpr ⟨hiA', hiQ⟩
            simp only [hit, hi_aff, hiQ, ↓reduceIte, add_zero]
            rw [hLaff i hi_aff u]; ring
        · have hi_notA' : i ∉ A' := fun hm => hit (Finset.mem_filter.mp hm).2
          have hi_notQ : i ∉ Q_inv := fun hm => hi_notA' (hQ_inv_sub_A' hm)
          have hi_notAff : i ∉ A_aff := fun hm => hi_notA' (Finset.mem_sdiff.mp hm).1
          simp [hit, hi_notQ, hi_notAff]
      rw [hsplit]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have h0 : Wfun j a = c0 + invPart a := by
      have := hW_decomp 0; simpa using this
    have hb : Wfun j b_pt = φ ⟨h, hhW⟩ + c0 + invPart a := by
      have h1 := hW_decomp ⟨h, hhW⟩
      have h2 := hinv_h 0
      simp only [ZeroMemClass.coe_zero, add_zero] at h2
      rw [hab_eq] at h1 h2
      rw [h1, h2]
    have hTab_W : Wfun j a = Wfun j b_pt := congrArg (fun p => (p j).2) hTab
    have hφh : φ ⟨h, hhW⟩ = 0 := by
      have hEq : φ ⟨h, hhW⟩ + (c0 + invPart a) = c0 + invPart a := by
        calc φ ⟨h, hhW⟩ + (c0 + invPart a) = φ ⟨h, hhW⟩ + c0 + invPart a := by ring
          _ = Wfun j b_pt := hb.symm
          _ = Wfun j a := hTab_W.symm
          _ = c0 + invPart a := h0
      calc φ ⟨h, hhW⟩ = (φ ⟨h, hhW⟩ + (c0 + invPart a)) + (c0 + invPart a) := by
            rw [add_assoc, f2_add_self, add_zero]
        _ = (c0 + invPart a) + (c0 + invPart a) := by rw [hEq]
        _ = 0 := f2_add_self _
    have hwh : a + w.val + h = a + (w + ⟨h, hhW⟩).val := by simp [add_assoc]
    rw [hwh, hW_decomp (w + ⟨h, hhW⟩), hW_decomp w, map_add, hφh, add_zero, ← hwh, hinv_h w]
  -- Strong induction: every top gate `t + k'` is `+h`-invariant on `a + W`!
  have htop_inv_aux : ∀ (k' : ℕ) (hk' : k' < r) (w : W),
      C₁.evalGate (a + w.val + h) ⟨t + k', by omega⟩ =
      C₁.evalGate (a + w.val) ⟨t + k', by omega⟩ := by
    intro k'
    induction k' using Nat.strong_induction_on with
    | h k' ih =>
      intro hk' w
      let j : Fin r := ⟨k', hk'⟩
      let jg : Fin s := ⟨t + k', by omega⟩
      rw [C₁.evalGate_eq, C₁.evalGate_eq]
      have hL_split : ∀ x : K, C₁.evalL x jg =
          Ufun j x + ∑ i : Fin s, if t ≤ i.val then C₁.Lp jg i * C₁.evalGate x i else 0 := by
        intro x; unfold AndXorCircuit.evalL; dsimp only [Ufun, j, jg]
        have hpart : (∑ i : Fin s, C₁.Lp jg i * C₁.evalGate x i) =
            (∑ i : Fin s, if i.val < t then C₁.Lp jg i * C₁.evalGate x i else 0) +
            (∑ i : Fin s, if t ≤ i.val then C₁.Lp jg i * C₁.evalGate x i else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hit : i.val < t
          · simp [hit, Nat.not_le_of_lt hit]
          · simp [hit, Nat.le_of_not_lt hit]
        rw [hpart]; ring
      have hR_split : ∀ x : K, C₁.evalR x jg =
          Wfun j x + ∑ i : Fin s, if t ≤ i.val then C₁.Rp jg i * C₁.evalGate x i else 0 := by
        intro x; unfold AndXorCircuit.evalR; dsimp only [Wfun, j, jg]
        have hpart : (∑ i : Fin s, C₁.Rp jg i * C₁.evalGate x i) =
            (∑ i : Fin s, if i.val < t then C₁.Rp jg i * C₁.evalGate x i else 0) +
            (∑ i : Fin s, if t ≤ i.val then C₁.Rp jg i * C₁.evalGate x i else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hit : i.val < t
          · simp [hit, Nat.not_le_of_lt hit]
          · simp [hit, Nat.le_of_not_lt hit]
        rw [hpart]; ring
      rw [hL_split, hL_split, hR_split, hR_split, hU_inv j w, hW_inv j w]
      have hsumL :
          (∑ i : Fin s, if t ≤ i.val then C₁.Lp jg i * C₁.evalGate (a + w.val + h) i else 0) =
          (∑ i : Fin s, if t ≤ i.val then C₁.Lp jg i * C₁.evalGate (a + w.val) i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hti
        · by_cases hij : i.val < t + k'
          · have hi_eq : i = ⟨t + (i.val - t), by omega⟩ := by ext; simp; omega
            rw [hi_eq, ih (i.val - t) (by omega) (by omega) w]
          · rw [C₁.hLp jg i (by simp [jg]; omega), zero_mul, zero_mul]
        · rfl
      have hsumR :
          (∑ i : Fin s, if t ≤ i.val then C₁.Rp jg i * C₁.evalGate (a + w.val + h) i else 0) =
          (∑ i : Fin s, if t ≤ i.val then C₁.Rp jg i * C₁.evalGate (a + w.val) i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hti
        · by_cases hij : i.val < t + k'
          · have hi_eq : i = ⟨t + (i.val - t), by omega⟩ := by ext; simp; omega
            rw [hi_eq, ih (i.val - t) (by omega) (by omega) w]
          · rw [C₁.hRp jg i (by simp [jg]; omega), zero_mul, zero_mul]
        · rfl
      rw [hsumL, hsumR]
  -- Step 6: `D_h f|_{a + W}` is constant, forcing `finrank F2 W < k`!
  have hconst : ∃ c : F2, ∀ w : W, f (a + w.val + h) + f (a + w.val) = c := by
    refine ⟨C₁.Ox h + ∑ i : Fin s, if i ∈ A_aff then C₁.Op i * Laff i ⟨h, hhW⟩ else 0, fun w => ?_⟩
    rw [← hC₁_eval, ← hC₁_eval]
    unfold AndXorCircuit.eval
    have hOx : C₁.Ox (a + w.val + h) + C₁.Ox (a + w.val) = C₁.Ox h := by
      rw [map_add, add_comm (C₁.Ox (a + w.val)) (C₁.Ox h), add_assoc, f2_add_self, add_zero]
    have hsum_diff :
        (∑ i : Fin s, C₁.Op i * C₁.evalGate (a + w.val + h) i) +
        (∑ i : Fin s, C₁.Op i * C₁.evalGate (a + w.val) i) =
        ∑ i : Fin s, if i ∈ A_aff then C₁.Op i * Laff i ⟨h, hhW⟩ else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi_aff : i ∈ A_aff
      · rw [if_pos hi_aff]
        have hwh : a + w.val + h = a + (w + ⟨h, hhW⟩).val := by simp [add_assoc]
        rw [hwh, hLaff i hi_aff (w + ⟨h, hhW⟩), hLaff i hi_aff w, map_add]
        have h2 : (2 : F2) = 0 := rfl
        ring_nf; simp [h2]
      · rw [if_neg hi_aff]
        by_cases hit : i.val < t
        · have hiA' : i ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩
          have hiQ : i ∈ Q_inv := by
            by_contra hnot
            exact hi_aff (Finset.mem_sdiff.mpr ⟨hiA', hnot⟩)
          rw [hQ_inv_h i hiQ w, f2_add_self]
        · have hti : t ≤ i.val := Nat.le_of_not_lt hit
          have hi_eq : i = ⟨t + (i.val - t), by omega⟩ := by ext; simp; omega
          rw [hi_eq, htop_inv_aux (i.val - t) (by omega) w, f2_add_self]
    calc (C₁.Ox (a + w.val + h) + ∑ i, C₁.Op i * C₁.evalGate (a + w.val + h) i + C₁.Oc) +
         (C₁.Ox (a + w.val) + ∑ i, C₁.Op i * C₁.evalGate (a + w.val) i + C₁.Oc)
        = (C₁.Ox (a + w.val + h) + C₁.Ox (a + w.val)) +
          ((∑ i, C₁.Op i * C₁.evalGate (a + w.val + h) i) +
           (∑ i, C₁.Op i * C₁.evalGate (a + w.val) i)) + (C₁.Oc + C₁.Oc) := by ring
      _ = C₁.Ox h + ∑ i : Fin s, if i ∈ A_aff then C₁.Op i * Laff i ⟨h, hhW⟩ else 0 := by
          rw [hOx, hsum_diff, f2_add_self, add_zero]
  have hdim_lt : Module.finrank F2 W < k := by
    by_contra hge
    exact hf a W h (Nat.le_of_not_lt hge) hhW hh_ne hconst
  have haff_ge : n - k + 1 ≤ (A.card - S_A.card) + Q_bad.card := by omega
  calc (2 ^ d₀ - 1) * (n - k + 1)
      ≤ (2 ^ d₀ - 1) * ((A.card - S_A.card) + Q_bad.card) :=
        Nat.mul_le_mul_left _ haff_ge
    _ = (2 ^ d₀ - 1) * (A.card - S_A.card) + (2 ^ d₀ - 1) * Q_bad.card := by ring
    _ ≤ (2 ^ d₀ - 1) * (A.card - S_A.card) + 3 * 2 ^ (d₀ - 2) * S_A.card :=
        Nat.add_le_add_left hQ_bad_bound _

/-- **Theorem 4A.1 (Sharp `n < 2 ^ d₀` Integer Form):**
For ANY upward-closed `B` with `2 * B.card + d₀ ≤ n` and `n < 2 ^ d₀` (`2 ≤ d₀`, `k ≤ n`):

  `4 * (n - k) ≤ 4 * (A.card - S_A.card) + 3 * S_A.card`

(equivalently `4 * n + S_A.card ≤ 4 * A.card + 4 * k`). -/
theorem cut_sink_antichain_fiber_averaging_four_bound [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k d₀ : ℕ}
    (hk : k ≤ Module.finrank F2 K) (hd₀ : 2 ≤ d₀) (hn_lt : Module.finrank F2 K < 2 ^ d₀)
    (B : Finset (Fin s)) (hB : C.IsUpwardClosed B)
    (hBr : 2 * B.card + d₀ ≤ Module.finrank F2 K)
    (hf : IsDirectionalDisperser f k) (hcomp : ∀ x : K, C.eval x = f x) :
    let A := Finset.univ \ B
    let S_A := C.cutSinks A
    4 * (Module.finrank F2 K - k) ≤ 4 * (A.card - S_A.card) + 3 * S_A.card := by
  set n := Module.finrank F2 K
  set A := Finset.univ \ B
  set S_A := C.cutSinks A
  have hexact := cut_sink_antichain_fiber_averaging_exact C hk hd₀ B hB hBr hf hcomp
  have hpow4 : 4 * 2 ^ (d₀ - 2) = 2 ^ d₀ := by
    have : 2 ^ 2 * 2 ^ (d₀ - 2) = 2 ^ (2 + (d₀ - 2)) := (pow_add 2 2 (d₀ - 2)).symm
    rw [show 2 + (d₀ - 2) = d₀ by omega] at this
    simpa using this
  have hX_pos : 0 < 2 ^ (d₀ - 2) := pow_pos (by norm_num) _
  have h2d0_ge1 : 1 ≤ 2 ^ d₀ := Nat.one_le_pow _ 2 (by norm_num)
  have hmul : 2 ^ (d₀ - 2) * (4 * (n - k)) ≤
      2 ^ (d₀ - 2) * (4 * (A.card - S_A.card) + 3 * S_A.card) := by
    have hlhs : 4 * 2 ^ (d₀ - 2) * (n - k) ≤ (2 ^ d₀ - 1) * (n - k + 1) := by
      zify [h2d0_ge1, hk] at hpow4 hn_lt ⊢
      have hnk : (n : ℤ) - k + 1 ≤ 2 ^ d₀ := by omega
      nlinarith
    have hrhs : (2 ^ d₀ - 1) * (A.card - S_A.card) + 3 * 2 ^ (d₀ - 2) * S_A.card ≤
        4 * 2 ^ (d₀ - 2) * (A.card - S_A.card) + 3 * 2 ^ (d₀ - 2) * S_A.card := by
      rw [hpow4]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    calc 2 ^ (d₀ - 2) * (4 * (n - k)) = 4 * 2 ^ (d₀ - 2) * (n - k) := by ring
      _ ≤ (2 ^ d₀ - 1) * (n - k + 1) := hlhs
      _ ≤ (2 ^ d₀ - 1) * (A.card - S_A.card) + 3 * 2 ^ (d₀ - 2) * S_A.card := hexact
      _ ≤ 4 * 2 ^ (d₀ - 2) * (A.card - S_A.card) + 3 * 2 ^ (d₀ - 2) * S_A.card := hrhs
      _ = 2 ^ (d₀ - 2) * (4 * (A.card - S_A.card) + 3 * S_A.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hX_pos

/-- **Theorem 4A.1 (`cut_sink_antichain_fiber_averaging_mc_lower_bound` — `Theorem B-General`):**
For ANY arbitrary-depth `{∧, ⊕, 1}`-circuit `C` computing `IsDirectionalDisperser f k` (`2 ≤ n`,
`k ≤ n`) and ANY upward-closed gate set `B : Finset (Fin s)` of size
`B.card = (n - (Nat.log 2 n + 1)) / 2`, letting `A := Finset.univ \ B` and `S_A := C.cutSinks A`:

  `12 * n + 2 * S_A.card ≤ 8 * s + 8 * k + 4 * (Nat.log 2 n + 1) + 4`

i.e., `s ≥ (3 / 2) * n + (1 / 4) * |S_A| - k - O(log n)` — breaking `3/2 n` at arbitrary depth
for EVERY wide-cut topology (with ZERO depth, sink, or degree-resistance assumptions)! -/
theorem cut_sink_antichain_fiber_averaging_mc_lower_bound [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k : ℕ}
    (hn : 2 ≤ Module.finrank F2 K) (hk : k ≤ Module.finrank F2 K)
    (B : Finset (Fin s)) (hB : C.IsUpwardClosed B)
    (hBcard : B.card = (Module.finrank F2 K - (Nat.log 2 (Module.finrank F2 K) + 1)) / 2)
    (hf : IsDirectionalDisperser f k) (hcomp : ∀ x : K, C.eval x = f x) :
    let A := Finset.univ \ B
    let S_A := C.cutSinks A
    12 * Module.finrank F2 K + 2 * S_A.card ≤
      8 * s + 8 * k + 4 * (Nat.log 2 (Module.finrank F2 K) + 1) + 4 := by
  set n := Module.finrank F2 K
  set d₀ := Nat.log 2 n + 1
  set A := Finset.univ \ B
  set S_A := C.cutSinks A
  have hd₀_ge : 2 ≤ d₀ := by
    have h1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    omega
  have hd₀_le : d₀ ≤ n := by
    have hlt : Nat.log 2 n < n := Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
    omega
  have hn_lt : n < 2 ^ d₀ := Nat.lt_pow_succ_log_self (by norm_num) n
  have hBr : 2 * B.card + d₀ ≤ n := by rw [hBcard]; omega
  have hfour := cut_sink_antichain_fiber_averaging_four_bound C hk hd₀_ge hn_lt B hB hBr hf hcomp
  change 4 * (n - k) ≤ 4 * (A.card - S_A.card) + 3 * S_A.card at hfour
  have hAB : A.card + B.card = s := by
    have hdisj : Disjoint A B := Finset.sdiff_disjoint
    have hunion : A ∪ B = Finset.univ := by
      ext i; simp [A]
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hSA_le : S_A.card ≤ A.card := Finset.card_le_card (C.cutSinks_subset A)
  have h2B_ge : n ≤ 2 * B.card + d₀ + 1 := by rw [hBcard]; omega
  change 12 * n + 2 * S_A.card ≤ 8 * s + 8 * k + 4 * d₀ + 4
  omega

/-- **Corollary 4A.2 (`depth2_disperser_eleven_sixths_mc_lower_bound`):**
Unconditional `11/6 n` lower bound for ALL depth-2 `{∧, ⊕, 1}`-circuits computing ANY ordinary
`k`-directional affine disperser `f` (`2 ≤ n`, `k ≤ n` — ZERO degree resistance required!):

  `11 * n ≤ 6 * s + 8 * k + 3 * (Nat.log 2 n + 1) + 3`

(i.e. `s ≥ (11 / 6) * n - (4 / 3) * k - O(log n)`!). -/
theorem depth2_disperser_eleven_sixths_mc_lower_bound [Fintype K] [FiniteDimensional F2 K]
    {s : ℕ} (C : AndXorCircuit K s) {f : K → F2} {k : ℕ}
    (hn : 2 ≤ Module.finrank F2 K) (hk : k ≤ Module.finrank F2 K)
    (hdepth : HasDepthAtMost C 2)
    (hf : IsDirectionalDisperser f k) (hcomp : ∀ x : K, C.eval x = f x) :
    11 * Module.finrank F2 K ≤
      6 * s + 8 * k + 3 * (Nat.log 2 (Module.finrank F2 K) + 1) + 3 := by
  classical
  set n := Module.finrank F2 K
  set d₀ := Nat.log 2 n + 1
  let D2 : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => ¬ C.IsDepthOne i)
  -- Case 0: `k = n` follows immediately from `directional_disperser_mc_lower_bound` (`3*n ≤ 2*(s+n)`).
  by_cases hkn : k = n
  · have h32 := C.directional_disperser_mc_lower_bound hk hf hcomp
    omega
  have hk_succ : k + 1 ≤ n := by omega
  -- Case 1 vs Case 2 split on `2 * D2.card + d₀ ≤ n`:
  by_cases hcase : 2 * D2.card + d₀ ≤ n
  · -- Branch 1 (`q₂ ≤ (n - d₀)/2`): Theorem B gives `11 * n ≤ 6 * s + 8 * k + 3 * d₀ + 3`!
    exact arbitrary_depth_fiber_averaging_mc_lower_bound C hn hk hcase hf hcomp
  · -- Branch 2 (`2 * q₂ + d₀ > n`): every depth-2 gate is a SINK gate; Theorem D gives `4n ≤ 3(s - q₂ + k + 1)`!
    have hdepth_le := C.hasDepthAtMost_iff_gateDepth_le.mp hdepth
    have hD2_sink : ∀ i ∈ D2, C.IsSink i := by
      intro i hi j
      have hi_not1 : ¬ C.IsDepthOne i := (Finset.mem_filter.mp hi).2
      have hgi_ne1 : C.gateDepth i ≠ 1 := fun h1 => hi_not1 ((C.gateDepth_eq_one_iff i).mp h1)
      have hgi_pos := C.gateDepth_pos i
      have hgi_ge2 : 2 ≤ C.gateDepth i := by omega
      constructor
      · by_contra hL
        have hlt := C.gateDepth_lt_of_dep (Or.inl hL)
        have hj_le := hdepth_le j
        omega
      · by_contra hR
        have hlt := C.gateDepth_lt_of_dep (Or.inr hR)
        have hj_le := hdepth_le j
        omega
    have hD2_le_s : D2.card ≤ s := le_trans (Finset.card_le_univ D2) (by simp)
    have hD := sink_gate_disperser_mc_lower_bound C hk_succ hf D2 hD2_sink hcomp
    omega

end Theorem4A

/-! ## Section 2: Read-Once Multiplicative Formulas & Theorem 1 (Exact `O(s / log₂ r)` Upper Bound) -/

section ReadOnceTheorem1

/-- A **read-once (disjoint-variable) multiplicative formula** over `{∧, ⊕, 1}` whose leaves are
arbitrary affine linear forms `⟨a, x⟩ ⊕ b` on disjoint variable blocks. -/
inductive ReadOnceMultFormula : Type
  | const (b : F2) : ReadOnceMultFormula
  | affine (m : ℕ) (a : Fin m → F2) (b : F2) : ReadOnceMultFormula
  | neg (F : ReadOnceMultFormula) : ReadOnceMultFormula
  | and (F G : ReadOnceMultFormula) : ReadOnceMultFormula
  | xor (F G : ReadOnceMultFormula) : ReadOnceMultFormula

namespace ReadOnceMultFormula

/-- Total number of Boolean input variables of a read-once multiplicative formula. -/
def numVars : ReadOnceMultFormula → ℕ
  | const _ => 0
  | affine m _ _ => m
  | neg F => F.numVars
  | and F G => F.numVars + G.numVars
  | xor F G => F.numVars + G.numVars

/-- Multiplicative size `s(F)` (total number of binary AND gates; XOR, NOT, affine forms are free). -/
def andSize : ReadOnceMultFormula → ℕ
  | const _ => 0
  | affine _ _ _ => 0
  | neg F => F.andSize
  | and F G => F.andSize + G.andSize + 1
  | xor F G => F.andSize + G.andSize

/-- Evaluation of a read-once multiplicative formula on `Fin F.numVars → F2`. -/
def eval : (F : ReadOnceMultFormula) → (Fin F.numVars → F2) → F2
  | const b => fun _ => b
  | affine m a b => fun x => (∑ i : Fin m, a i * x i) + b
  | neg F => fun x => 1 + F.eval x
  | and F G => fun x =>
      F.eval (fun i => x (Fin.castAdd G.numVars i)) *
      G.eval (fun j => x (Fin.natAdd F.numVars j))
  | xor F G => fun x =>
      F.eval (fun i => x (Fin.castAdd G.numVars i)) +
      G.eval (fun j => x (Fin.natAdd F.numVars j))

end ReadOnceMultFormula

/-- Canonical linear equivalence `(Fin (n₁ + n₂) → F2) ≃ₗ[F2] (Fin n₁ → F2) × (Fin n₂ → F2)`. -/
def splitFinEquiv (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → F2) ≃ₗ[F2] ((Fin n₁ → F2) × (Fin n₂ → F2)) where
  toFun x := (fun i => x (Fin.castAdd n₂ i), fun j => x (Fin.natAdd n₁ j))
  invFun p k := if hk : k.val < n₁ then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - n₁, by omega⟩
  left_inv x := by
    funext k
    by_cases hk : k.val < n₁
    · simp only [hk, ↓reduceDIte]
      rfl
    · simp only [hk, ↓reduceDIte]
      congr 1; ext; change n₁ + (k.val - n₁) = k.val; omega
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [Fin.castAdd]
    · funext i
      have hnot : ¬ (n₁ + i.val < n₁) := by omega
      simp only [Fin.natAdd, hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by change n₁ + i.val - n₁ = i.val; omega))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear equivalence merging two product spaces `(Fin a₁ → F2) × (Fin a₂ → F2)` into `Fin (a₁ + a₂) → F2`. -/
abbrev mergeFinEquiv (n₁ n₂ : ℕ) :
    ((Fin n₁ → F2) × (Fin n₂ → F2)) ≃ₗ[F2] (Fin (n₁ + n₂) → F2) :=
  (splitFinEquiv n₁ n₂).symm

/-! ### Affine Restriction Codimensions `c₀`, `c₁`, `c_r` and Discrete Layer-Cake Potential `Φ_sum` -/

section AffineCodim

variable {V V' V₁ V₂ : Type*}
  [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
  [AddCommGroup V'] [Module F2 V'] [FiniteDimensional F2 V']
  [AddCommGroup V₁] [Module F2 V₁] [FiniteDimensional F2 V₁]
  [AddCommGroup V₂] [Module F2 V₂] [FiniteDimensional F2 V₂]

/-- `f` is non-constant on `V` (attains both `0` and `1`). -/
def NonConst (f : V → F2) : Prop :=
  (∃ x : V, f x = 0) ∧ (∃ x : V, f x = 1)

/-- There exists an affine subspace `a + W` of codimension `≤ c` on which `f ≡ b`. -/
def HasConstRestriction (f : V → F2) (b : F2) (c : ℕ) : Prop :=
  ∃ (a : V) (W : Submodule F2 V),
    Module.finrank F2 V ≤ Module.finrank F2 W + c ∧ ∀ w : W, f (a + w.val) = b

/-- There exists an affine subspace `a + W` of codimension `≤ c` on which `deg_{𝔽₂}(f|_{a+W}) < r`
(i.e., `IsSumOfAffineProducts (r - 1)`). -/
def HasDegLtRestriction (f : V → F2) (r c : ℕ) : Prop :=
  ∃ (a : V) (W : Submodule F2 V),
    Module.finrank F2 V ≤ Module.finrank F2 W + c ∧
    IsSumOfAffineProducts (r - 1) (fun w : W => f (a + w.val))

omit [FiniteDimensional F2 V] in
lemma hasConstRestriction_exists {f : V → F2} {b : F2} (h : ∃ x : V, f x = b) :
    ∃ c : ℕ, HasConstRestriction f b c := by
  rcases h with ⟨a, ha⟩
  refine ⟨Module.finrank F2 V, a, ⊥, by simp, fun w => ?_⟩
  have hw : w.val = 0 := w.2
  rw [hw, add_zero, ha]

omit [FiniteDimensional F2 V] in
lemma hasDegLtRestriction_exists (f : V → F2) (r : ℕ) :
    ∃ c : ℕ, HasDegLtRestriction f r c := by
  refine ⟨Module.finrank F2 V, 0, ⊥, by simp, ?_⟩
  have hfn : (fun w : (⊥ : Submodule F2 V) => f (0 + w.val)) = fun _ => f 0 := by
    funext w
    have hw : w.val = 0 := w.2
    rw [hw, add_zero]
  rw [hfn]
  exact IsSumOfAffineProducts.of_const (r - 1) (f 0)

open Classical in
/-- Minimum codimension `c_b(f)` of an affine subspace `a + W` on which `f|_{a+W} ≡ b`. -/
noncomputable def affConstCodim (f : V → F2) (b : F2) : ℕ :=
  if h : ∃ c, HasConstRestriction f b c then Nat.find h else 0

open Classical in
/-- Minimum codimension `c_r(f)` of an affine subspace `a + W` on which `deg_{𝔽₂}(f|_{a+W}) < r`. -/
noncomputable def affDegCodim (f : V → F2) (r : ℕ) : ℕ :=
  Nat.find (hasDegLtRestriction_exists f r)

omit [FiniteDimensional F2 V] in
lemma affConstCodim_spec {f : V → F2} {b : F2} (h : ∃ x : V, f x = b) :
    HasConstRestriction f b (affConstCodim f b) := by
  classical
  unfold affConstCodim
  have hex := hasConstRestriction_exists h
  rw [dif_pos hex]
  exact Nat.find_spec hex

omit [FiniteDimensional F2 V] in
lemma affConstCodim_le_of_has {f : V → F2} {b : F2} {c : ℕ}
    (h : HasConstRestriction f b c) :
    affConstCodim f b ≤ c := by
  classical
  unfold affConstCodim
  have hex : ∃ c', HasConstRestriction f b c' := ⟨c, h⟩
  rw [dif_pos hex]
  exact Nat.find_min' hex h

omit [FiniteDimensional F2 V] in
lemma affDegCodim_spec (f : V → F2) (r : ℕ) :
    HasDegLtRestriction f r (affDegCodim f r) := by
  classical
  unfold affDegCodim
  exact Nat.find_spec (hasDegLtRestriction_exists f r)

omit [FiniteDimensional F2 V] in
lemma affDegCodim_le_of_has {f : V → F2} {r c : ℕ}
    (h : HasDegLtRestriction f r c) :
    affDegCodim f r ≤ c := by
  classical
  unfold affDegCodim
  exact Nat.find_min' (hasDegLtRestriction_exists f r) h

omit [FiniteDimensional F2 V] in
lemma hasDegLtRestriction_mono_r {f : V → F2} {r₁ r₂ c : ℕ} (hr : r₁ ≤ r₂)
    (h : HasDegLtRestriction f r₁ c) :
    HasDegLtRestriction f r₂ c := by
  rcases h with ⟨a, W, hdim, hdeg⟩
  exact ⟨a, W, hdim, hdeg.mono (by omega)⟩

omit [FiniteDimensional F2 V] in
lemma affDegCodim_antitone (f : V → F2) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    affDegCodim f r₂ ≤ affDegCodim f r₁ :=
  affDegCodim_le_of_has (hasDegLtRestriction_mono_r hr (affDegCodim_spec f r₁))

omit [FiniteDimensional F2 V] in
lemma affDegCodim_le_affConstCodim {f : V → F2} {b : F2} (h : ∃ x : V, f x = b) (r : ℕ) :
    affDegCodim f r ≤ affConstCodim f b := by
  rcases affConstCodim_spec h with ⟨a, W, hdim, hconst⟩
  refine affDegCodim_le_of_has ⟨a, W, hdim, ?_⟩
  have hfn : (fun w : W => f (a + w.val)) = fun _ => b := funext hconst
  rw [hfn]
  exact IsSumOfAffineProducts.of_const (r - 1) b

/-- Pulling back `IsSumOfAffineProducts d g` along ANY linear map `φ : U →ₗ[F2] W` preserves degree `≤ d`. -/
lemma isSumOfAffineProducts_comp_linear {U W : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup W] [Module F2 W] {d : ℕ} {g : W → F2}
    (hg : IsSumOfAffineProducts d g) (φ : U →ₗ[F2] W) :
    IsSumOfAffineProducts d (fun u : U => g (φ u)) := by
  rcases hg with ⟨N, k, L, c, hk, heq⟩
  exact ⟨N, k, fun i j => (L i j).comp φ, c, hk, fun u => by simpa using heq (φ u)⟩

/-- Every Boolean function on an `n`-dimensional `F2`-space has `IsSumOfAffineProducts n` (Lagrange interpolation). -/
lemma isSumOfAffineProducts_finrank (f : V → F2) :
    IsSumOfAffineProducts (Module.finrank F2 V) f := by
  classical
  have _instFinV : Finite V := Module.finite_of_finite F2
  let _instFV : Fintype V := Fintype.ofFinite V
  let n := Module.finrank F2 V
  let B : Module.Basis (Fin n) F2 V := Module.finBasis F2 V
  have hlag : ∀ x : V, f x = ∑ p : V, f p * ∏ i : Fin n, (B.coord i x + (B.coord i p + 1)) := by
    intro x
    rw [Finset.sum_eq_single x]
    · have hprod1 : (∏ i : Fin n, (B.coord i x + (B.coord i x + 1))) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        rw [← add_assoc, f2_add_self, zero_add]
      rw [hprod1, mul_one]
    · intro p _ hpx
      have hex : ∃ i : Fin n, B.coord i x ≠ B.coord i p := by
        by_contra hall
        push Not at hall
        exact hpx (B.ext_elem (fun i => (hall i).symm))
      rcases hex with ⟨i0, hi0⟩
      have hfac0 : B.coord i0 x + (B.coord i0 p + 1) = 0 := by
        rcases f2_eq_zero_or_one (B.coord i0 x) with hx | hx <;>
        rcases f2_eq_zero_or_one (B.coord i0 p) with hp | hp
        · exact absurd (hx.trans hp.symm) hi0
        · rw [hx, hp]; decide
        · rw [hx, hp]; decide
        · exact absurd (hx.trans hp.symm) hi0
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) hfac0, mul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hfn : f = fun x : V => ∑ p : V, f p * ∏ i : Fin n, (B.coord i x + (B.coord i p + 1)) :=
    funext hlag
  rw [hfn]
  refine IsSumOfAffineProducts.finset_sum Finset.univ _ fun p _ => ?_
  have hprod : IsSumOfAffineProducts n (fun x : V => ∏ i : Fin n, (B.coord i x + (B.coord i p + 1))) :=
    ⟨1, fun _ => n, fun _ i => B.coord i, fun _ i => B.coord i p + 1,
      fun _ => le_refl n, fun x => by simp⟩
  exact hprod.smul_const (f p)

/-- Consequently, `c_r(f) = 0` for all `r > Module.finrank F2 V`. -/
lemma affDegCodim_eq_zero_of_finrank_lt (f : V → F2) {r : ℕ}
    (hr : Module.finrank F2 V < r) :
    affDegCodim f r = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine affDegCodim_le_of_has ⟨0, ⊤, by rw [finrank_top, add_zero], ?_⟩
  have hfn : (fun w : (⊤ : Submodule F2 V) => f (0 + w.val)) =
      fun w : (⊤ : Submodule F2 V) => f ((⊤ : Submodule F2 V).subtype w) := by
    funext w; simp
  rw [hfn]
  exact (isSumOfAffineProducts_comp_linear (isSumOfAffineProducts_finrank f)
    (⊤ : Submodule F2 V).subtype).mono (by omega)

/-- `IsSumOfAffineProducts 1 g` holds iff `g` is an affine function `L w + c`. -/
lemma isSumOfAffineProducts_one_iff_affine {W : Type*} [AddCommGroup W] [Module F2 W]
    (g : W → F2) :
    IsSumOfAffineProducts 1 g ↔ ∃ (L : W →ₗ[F2] F2) (c : F2), ∀ w : W, g w = L w + c := by
  constructor
  · rintro ⟨N, k, L, c, hk, hEq⟩
    have hterm : ∀ i : Fin N, ∃ (Li : W →ₗ[F2] F2) (ci : F2),
        ∀ w : W, (∏ j : Fin (k i), (L i j w + c i j)) = Li w + ci := fun i => by
      have hki : k i = 0 ∨ k i = 1 := by have := hk i; omega
      rcases hki with h0 | h1
      · refine ⟨0, 1, fun w => ?_⟩
        simp only [LinearMap.zero_apply, zero_add]
        have hemp : (Finset.univ : Finset (Fin (k i))) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j; have := j.isLt; omega
        rw [hemp, Finset.prod_empty]
      · refine ⟨L i ⟨0, by omega⟩, c i ⟨0, by omega⟩, fun w => ?_⟩
        have hsing : (Finset.univ : Finset (Fin (k i))) = {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; dsimp only; omega
        rw [hsing, Finset.prod_singleton]
    choose Li ci hLi using hterm
    refine ⟨∑ i : Fin N, Li i, ∑ i : Fin N, ci i, fun w => ?_⟩
    rw [hEq w, LinearMap.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hLi i w
  · rintro ⟨L, c, hEq⟩
    rw [show g = fun w => L w + c from funext hEq]
    exact IsSumOfAffineProducts.of_affine (le_refl 1) L c

omit [FiniteDimensional F2 V] [FiniteDimensional F2 V'] in
/-- Exact invariance of `affConstCodim` under linear equivalence `e : V ≃ₗ[F2] V'`. -/
lemma affConstCodim_comp_equiv (e : V ≃ₗ[F2] V') (g : V' → F2) (b : F2) :
    affConstCodim (fun x => g (e x)) b = affConstCodim g b := by
  have hiff : ∀ c : ℕ, HasConstRestriction (fun x => g (e x)) b c ↔ HasConstRestriction g b c := by
    intro c
    constructor
    · rintro ⟨a, W, hdim, hconst⟩
      refine ⟨e a, W.map e.toLinearMap, ?_, fun w' => ?_⟩
      · have he1 : Module.finrank F2 V = Module.finrank F2 V' := e.finrank_eq
        have he2 : Module.finrank F2 ↥(W.map e.toLinearMap) = Module.finrank F2 W :=
          LinearEquiv.finrank_map_eq e W
        omega
      · rcases w'.2 with ⟨w, hwW, hweq⟩
        have := hconst ⟨w, hwW⟩
        simpa [← hweq, map_add] using this
    · rintro ⟨a', W', hdim, hconst⟩
      refine ⟨e.symm a', W'.map e.symm.toLinearMap, ?_, fun w => ?_⟩
      · have he1 : Module.finrank F2 V = Module.finrank F2 V' := e.finrank_eq
        have he2 : Module.finrank F2 ↥(W'.map e.symm.toLinearMap) = Module.finrank F2 W' :=
          LinearEquiv.finrank_map_eq e.symm W'
        omega
      · rcases w.2 with ⟨w', hw'W', hweq⟩
        have := hconst ⟨w', hw'W'⟩
        have harg : e (e.symm a' + w.val) = a' + w' := by
          rw [map_add, e.apply_symm_apply, ← hweq]
          exact congrArg (a' + ·) (e.apply_symm_apply w')
        change g (e (e.symm a' + w.val)) = b
        rw [harg]; exact this
  classical
  unfold affConstCodim
  by_cases hex : ∃ c, HasConstRestriction g b c
  · have hex' : ∃ c, HasConstRestriction (fun x => g (e x)) b c :=
      hex.imp fun c hc => (hiff c).mpr hc
    rw [dif_pos hex', dif_pos hex]
    exact le_antisymm
      (Nat.find_min' hex' ((hiff _).mpr (Nat.find_spec hex)))
      (Nat.find_min' hex ((hiff _).mp (Nat.find_spec hex')))
  · have hex' : ¬ ∃ c, HasConstRestriction (fun x => g (e x)) b c :=
      fun ⟨c, hc⟩ => hex ⟨c, (hiff c).mp hc⟩
    rw [dif_neg hex', dif_neg hex]

omit [FiniteDimensional F2 V] [FiniteDimensional F2 V'] in
/-- Exact invariance of `affDegCodim` under linear equivalence `e : V ≃ₗ[F2] V'`. -/
lemma affDegCodim_comp_equiv (e : V ≃ₗ[F2] V') (g : V' → F2) (r : ℕ) :
    affDegCodim (fun x => g (e x)) r = affDegCodim g r := by
  have hiff : ∀ c : ℕ, HasDegLtRestriction (fun x => g (e x)) r c ↔ HasDegLtRestriction g r c := by
    intro c
    constructor
    · rintro ⟨a, W, hdim, hdeg⟩
      let W' : Submodule F2 V' := W.map e.toLinearMap
      refine ⟨e a, W', ?_, ?_⟩
      · have he1 : Module.finrank F2 V = Module.finrank F2 V' := e.finrank_eq
        have he2 : Module.finrank F2 W' = Module.finrank F2 W := LinearEquiv.finrank_map_eq e W
        omega
      · let φ : W' →ₗ[F2] W :=
          { toFun := fun w' => ⟨e.symm w'.val, by
              rcases w'.2 with ⟨w, hw, hweq⟩
              have h1 : e.symm w'.val = w := by
                rw [← hweq]; exact e.symm_apply_apply w
              rw [h1]; exact hw⟩
            map_add' := fun _ _ => by ext; simp
            map_smul' := fun _ _ => by ext; simp }
        have hfn : (fun w' : W' => g (e a + w'.val)) = fun w' : W' => g (e (a + (φ w').val)) := by
          funext w'; simp [φ, map_add]
        rw [hfn]
        exact isSumOfAffineProducts_comp_linear hdeg φ
    · rintro ⟨a', W', hdim, hdeg⟩
      let W : Submodule F2 V := W'.map e.symm.toLinearMap
      refine ⟨e.symm a', W, ?_, ?_⟩
      · have he1 : Module.finrank F2 V = Module.finrank F2 V' := e.finrank_eq
        have he2 : Module.finrank F2 W = Module.finrank F2 W' := LinearEquiv.finrank_map_eq e.symm W'
        omega
      · let φ : W →ₗ[F2] W' :=
          { toFun := fun w => ⟨e w.val, by
              rcases w.2 with ⟨w', hw', hweq⟩
              have h1 : e w.val = w' := by
                rw [← hweq]; exact e.apply_symm_apply w'
              rw [h1]; exact hw'⟩
            map_add' := fun _ _ => by ext; simp
            map_smul' := fun _ _ => by ext; simp }
        have hfn : (fun w : W => g (e (e.symm a' + w.val))) = fun w : W => g (a' + (φ w).val) := by
          funext w; simp [φ, map_add]
        rw [hfn]
        exact isSumOfAffineProducts_comp_linear hdeg φ
  exact le_antisymm
    (affDegCodim_le_of_has ((hiff _).mpr (affDegCodim_spec g r)))
    (affDegCodim_le_of_has ((hiff _).mp (affDegCodim_spec (fun x => g (e x)) r)))

omit [FiniteDimensional F2 V] in
/-- Exact negation identities for `affConstCodim` and `affDegCodim`. -/
lemma affConstCodim_one_add (f : V → F2) (b : F2) :
    affConstCodim (fun x => 1 + f x) b = affConstCodim f (1 + b) := by
  have hiff : ∀ c : ℕ, HasConstRestriction (fun x => 1 + f x) b c ↔ HasConstRestriction f (1 + b) c := by
    intro c
    constructor <;> rintro ⟨a, W, hdim, hconst⟩ <;> refine ⟨a, W, hdim, fun w => ?_⟩
    · have h : 1 + f (a + w.val) = b := hconst w
      calc f (a + w.val) = 1 + (1 + f (a + w.val)) := by rw [← add_assoc, f2_add_self, zero_add]
        _ = 1 + b := by rw [h]
    · dsimp only; rw [hconst w, ← add_assoc, f2_add_self, zero_add]
  classical
  unfold affConstCodim
  by_cases hex : ∃ c, HasConstRestriction f (1 + b) c
  · have hex' : ∃ c, HasConstRestriction (fun x => 1 + f x) b c :=
      hex.imp fun c hc => (hiff c).mpr hc
    rw [dif_pos hex', dif_pos hex]
    exact le_antisymm
      (Nat.find_min' hex' ((hiff _).mpr (Nat.find_spec hex)))
      (Nat.find_min' hex ((hiff _).mp (Nat.find_spec hex')))
  · have hex' : ¬ ∃ c, HasConstRestriction (fun x => 1 + f x) b c :=
      fun ⟨c, hc⟩ => hex ⟨c, (hiff c).mp hc⟩
    rw [dif_neg hex', dif_neg hex]

omit [FiniteDimensional F2 V] in
lemma affDegCodim_one_add (f : V → F2) (r : ℕ) :
    affDegCodim (fun x => 1 + f x) r = affDegCodim f r := by
  have hiff : ∀ c : ℕ, HasDegLtRestriction (fun x => 1 + f x) r c ↔ HasDegLtRestriction f r c := by
    intro c
    constructor <;> rintro ⟨a, W, hdim, hdeg⟩ <;> refine ⟨a, W, hdim, ?_⟩
    · have hfn : (fun w : W => f (a + w.val)) = fun w : W => (1 : F2) + (1 + f (a + w.val)) := by
        funext w; rw [← add_assoc, f2_add_self, zero_add]
      rw [hfn]
      exact (IsSumOfAffineProducts.of_const (r - 1) 1).add hdeg
    · exact (IsSumOfAffineProducts.of_const (r - 1) 1).add hdeg
  exact le_antisymm
    (affDegCodim_le_of_has ((hiff _).mpr (affDegCodim_spec f r)))
    (affDegCodim_le_of_has ((hiff _).mp (affDegCodim_spec (fun x => 1 + f x) r)))

/-- The discrete logarithmic potential `Ψ_{log₂}(f) = ∑_{k=2}^{dim V} log₂(k / (k - 1)) * c_k(f)`. -/
noncomputable def psiLog (f : V → F2) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (Module.finrank F2 V),
    Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * (affDegCodim f k : ℝ)

/-- The full read-once potential `Φ_sum(f) = c₀(f) + c₁(f) + Ψ_{log₂}(f)`. -/
noncomputable def phiSum (f : V → F2) : ℝ :=
  (affConstCodim f 0 : ℝ) + (affConstCodim f 1 : ℝ) + psiLog f

lemma psiLog_eq_sum_Icc_of_ge (f : V → F2) {N : ℕ} (hN : Module.finrank F2 V ≤ N) :
    psiLog f =
      ∑ k ∈ Finset.Icc 2 N, Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * (affDegCodim f k : ℝ) := by
  unfold psiLog
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun k hk hnot => ?_
  have hlt : Module.finrank F2 V < k := by
    simp only [Finset.mem_Icc] at hk hnot
    omega
  rw [affDegCodim_eq_zero_of_finrank_lt f hlt, Nat.cast_zero, mul_zero]

lemma logb_two_ratio_nonneg {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hge1 : (1 : ℝ) ≤ (k : ℝ) / ((k : ℝ) - 1) := by
    rw [one_le_div (by linarith)]
    linarith
  exact Real.logb_nonneg (by norm_num) hge1

lemma sum_logb_two_ratio (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 2 K, Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) = Real.logb 2 (K : ℝ) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
      rw [hIcc, Finset.sum_insert hnot, ih hm1]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hrat_pos : (0 : ℝ) < ((m : ℝ) + 1) / (m : ℝ) := div_pos hm1_pos hm_pos
      have hcast : ((m : ℝ) + 1) - 1 = (m : ℝ) := by ring
      rw [Nat.cast_add, Nat.cast_one, hcast, add_comm, ← Real.logb_mul (ne_of_gt hm_pos) (ne_of_gt hrat_pos)]
      congr 1
      field_simp

omit [FiniteDimensional F2 V] [FiniteDimensional F2 V'] in
lemma psiLog_comp_equiv (e : V ≃ₗ[F2] V') (g : V' → F2) :
    psiLog (fun x => g (e x)) = psiLog g := by
  unfold psiLog
  rw [e.finrank_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [affDegCodim_comp_equiv e g k]

omit [FiniteDimensional F2 V] [FiniteDimensional F2 V'] in
lemma phiSum_comp_equiv (e : V ≃ₗ[F2] V') (g : V' → F2) :
    phiSum (fun x => g (e x)) = phiSum g := by
  unfold phiSum
  rw [affConstCodim_comp_equiv e g 0, affConstCodim_comp_equiv e g 1, psiLog_comp_equiv e g]

omit [FiniteDimensional F2 V] in
lemma phiSum_one_add (f : V → F2) :
    phiSum (fun x => 1 + f x) = phiSum f := by
  unfold phiSum psiLog
  rw [affConstCodim_one_add f 0, affConstCodim_one_add f 1]
  have h10 : (1 : F2) + 0 = 1 := rfl
  have h11 : (1 : F2) + 1 = 0 := rfl
  rw [h10, h11]
  have hpsi : (∑ k ∈ Finset.Icc 2 (Module.finrank F2 V),
      Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * (affDegCodim (fun x => 1 + f x) k : ℝ)) =
      ∑ k ∈ Finset.Icc 2 (Module.finrank F2 V),
      Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * (affDegCodim f k : ℝ) :=
    Finset.sum_congr rfl fun k _ => by rw [affDegCodim_one_add]
  rw [hpsi]; ring

/-- Monotonicity extraction: for ANY non-constant `f : V → F2` and ANY `r ≥ 2`,
`(log₂ r + 2) * c_r(f) ≤ Φ_sum(f)`. -/
lemma logb_add_two_mul_affDegCodim_le_phiSum {f : V → F2} (hf : NonConst f) {r : ℕ} (hr : 2 ≤ r) :
    (Real.logb 2 (r : ℝ) + 2) * (affDegCodim f r : ℝ) ≤ phiSum f := by
  by_cases hr_le : r ≤ Module.finrank F2 V
  · have hc0 : (affDegCodim f r : ℝ) ≤ (affConstCodim f 0 : ℝ) :=
      Nat.cast_le.mpr (affDegCodim_le_affConstCodim hf.1 r)
    have hc1 : (affDegCodim f r : ℝ) ≤ (affConstCodim f 1 : ℝ) :=
      Nat.cast_le.mpr (affDegCodim_le_affConstCodim hf.2 r)
    have hpsi : Real.logb 2 (r : ℝ) * (affDegCodim f r : ℝ) ≤ psiLog f := by
      calc Real.logb 2 (r : ℝ) * (affDegCodim f r : ℝ)
          = (∑ k ∈ Finset.Icc 2 r, Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1))) * (affDegCodim f r : ℝ) := by
            rw [sum_logb_two_ratio r (by omega)]
        _ = ∑ k ∈ Finset.Icc 2 r, Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * (affDegCodim f r : ℝ) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ k ∈ Finset.Icc 2 r, Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * (affDegCodim f k : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
            exact mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (affDegCodim_antitone f hkr)) (logb_two_ratio_nonneg hk2)
        _ ≤ ∑ k ∈ Finset.Icc 2 (Module.finrank F2 V),
              Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * (affDegCodim f k : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hr_le) ?_
            intro k hk _
            exact mul_nonneg (logb_two_ratio_nonneg (Finset.mem_Icc.mp hk).1) (Nat.cast_nonneg _)
    unfold phiSum
    linarith
  · have h0 : affDegCodim f r = 0 := affDegCodim_eq_zero_of_finrank_lt f (by omega)
    rw [h0, Nat.cast_zero, mul_zero]
    unfold phiSum psiLog
    have hpsi_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 (Module.finrank F2 V),
        Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * (affDegCodim f k : ℝ) :=
      Finset.sum_nonneg fun k hk =>
        mul_nonneg (logb_two_ratio_nonneg (Finset.mem_Icc.mp hk).1) (Nat.cast_nonneg _)
    linarith [Nat.cast_nonneg (α := ℝ) (affConstCodim f 0),
      Nat.cast_nonneg (α := ℝ) (affConstCodim f 1)]

/-! ### Lemma 1.1: Exact Discrete Layer-Cake Identity -/

/-- Shifted codimension sequence `a_f[0] = c₁(f)`, `a_f[m] = c_{m+1}(f)` for `m ≥ 1`. -/
noncomputable def aSeq (f : V → F2) : ℕ → ℕ
  | 0 => affConstCodim f 1
  | m + 1 => affDegCodim f (m + 2)

omit [FiniteDimensional F2 V] in
lemma aSeq_antitone {f : V → F2} (hf : NonConst f) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    aSeq f m₂ ≤ aSeq f m₁ := by
  cases m₁ with
  | zero =>
    cases m₂ with
    | zero => exact le_refl _
    | succ k => exact affDegCodim_le_affConstCodim hf.2 (k + 2)
  | succ k₁ =>
    cases m₂ with
    | zero => omega
    | succ k₂ => exact affDegCodim_antitone f (by omega)

lemma aSeq_eq_zero_of_ge_finrank (f : V → F2) {m : ℕ} (hm : Module.finrank F2 V ≤ m) (hpos : 1 ≤ m) :
    aSeq f m = 0 := by
  cases m with
  | zero => omega
  | succ k => exact affDegCodim_eq_zero_of_finrank_lt f (by omega)

/-- Level-set count `D_f^+(t) := #{m ≥ 0 : a_f[m] > t}` (finite, supported in `0 .. finrank V`). -/
noncomputable def levelCount (f : V → F2) (t : ℕ) : ℕ :=
  ((Finset.range (Module.finrank F2 V + 1)).filter (fun m => t < aSeq f m)).card

lemma levelCount_lt_iff {f : V → F2} (hf : NonConst f) (t m : ℕ) :
    m < levelCount f t ↔ t < aSeq f m := by
  have hzero_gt : ∀ j : ℕ, Module.finrank F2 V < j → ¬ (t < aSeq f j) := by
    intro j hj
    rw [aSeq_eq_zero_of_ge_finrank f (by omega) (by omega)]
    omega
  let S := (Finset.range (Module.finrank F2 V + 1)).filter (fun j => t < aSeq f j)
  have hS_eq : S = Finset.range S.card := by
    have hdown : ∀ j ∈ S, ∀ i < j, i ∈ S := by
      intro j hj i hij
      rcases Finset.mem_filter.mp hj with ⟨hjR, hja⟩
      have hlt : t < aSeq f i := lt_of_lt_of_le hja (aSeq_antitone hf (le_of_lt hij))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hjR; omega), hlt⟩
    have hsub : Finset.range S.card ⊆ S := by
      intro i hi
      by_contra hnot
      have hS_sub : S ⊆ Finset.range i := by
        intro j hj
        rw [Finset.mem_range]
        by_contra hge
        have hle : i ≤ j := Nat.le_of_not_lt hge
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hnot hj
        · exact hnot (hdown j hj i hlt)
      have hcard := Finset.card_le_card hS_sub
      rw [Finset.card_range] at hcard
      have := Finset.mem_range.mp hi
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])).symm
  change m < S.card ↔ t < aSeq f m
  rw [← Finset.mem_range, ← hS_eq]
  simp only [S, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hlt
    refine ⟨?_, hlt⟩
    by_contra hge
    exact hzero_gt m (by omega) hlt

/-- **Lemma 1.1 (Exact Discrete Layer-Cake Identity):**
For every non-constant `f : V → F2`:
  `Ψ_{log₂}(f) = ∑ t ∈ Finset.range (affConstCodim f 0), Real.logb 2 (max (levelCount f t) 1)`. -/
theorem psiLog_eq_layerCake {f : V → F2} (hf : NonConst f) :
    psiLog f =
      ∑ t ∈ Finset.range (affConstCodim f 0), Real.logb 2 ((max (levelCount f t) 1 : ℕ) : ℝ) := by
  have hterm : ∀ t : ℕ,
      Real.logb 2 ((max (levelCount f t) 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 2 (Module.finrank F2 V),
        if t < affDegCodim f k then Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) else 0 := by
    intro t
    by_cases h2 : t < affDegCodim f 2
    · have h1lt : 1 < levelCount f t := (levelCount_lt_iff hf t 1).mpr h2
      have hmax : max (levelCount f t) 1 = levelCount f t := max_eq_left (by omega)
      rw [hmax, ← sum_logb_two_ratio (levelCount f t) (by omega)]
      have hD_le : levelCount f t ≤ Module.finrank F2 V := by
        by_contra hgt
        have hlt := (levelCount_lt_iff hf t (Module.finrank F2 V)).mp (by omega)
        have hV_pos : 1 ≤ Module.finrank F2 V := by
          by_contra h0
          have hV0 : Module.finrank F2 V = 0 := by omega
          have h2_0 := affDegCodim_eq_zero_of_finrank_lt f (r := 2) (by omega)
          omega
        rw [aSeq_eq_zero_of_ge_finrank f (le_refl _) hV_pos] at hlt
        omega
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro ⟨hk2, hkD⟩
        refine ⟨⟨hk2, le_trans hkD hD_le⟩, ?_⟩
        have hlt : k - 1 < levelCount f t := by omega
        have ha := (levelCount_lt_iff hf t (k - 1)).mp hlt
        cases k with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m' => exact ha
      · intro ⟨⟨hk2, _⟩, htk⟩
        refine ⟨hk2, ?_⟩
        have hlt : k - 1 < levelCount f t := by
          rw [levelCount_lt_iff hf t (k - 1)]
          cases k with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ m' => exact htk
        omega
    · have hD_le1 : levelCount f t ≤ 1 := by
        by_contra hgt
        exact h2 ((levelCount_lt_iff hf t 1).mp (by omega))
      have hmax : max (levelCount f t) 1 = 1 := max_eq_right hD_le1
      rw [hmax, Nat.cast_one, Real.logb_one]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnot : ¬ (t < affDegCodim f k) := fun htk =>
        h2 (lt_of_lt_of_le htk (affDegCodim_antitone f hk2))
      rw [if_neg hnot]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  unfold psiLog
  refine Finset.sum_congr rfl fun k _ => ?_
  have hck_le : affDegCodim f k ≤ affConstCodim f 0 := affDegCodim_le_affConstCodim hf.1 k
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (affConstCodim f 0)).filter (fun t => t < affDegCodim f k) =
      Finset.range (affDegCodim f k) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-! ### Lemma 1.2: Exact Subadditivity Under Disjoint-Variable AND via Greedy Layer Merge -/

/-- Product-domain helpers for `mulProd`, `xorProd`, and `affXorProd`. -/
def mulProd (f : V₁ → F2) (g : V₂ → F2) : V₁ × V₂ → F2 := fun p => f p.1 * g p.2
def xorProd (f : V₁ → F2) (g : V₂ → F2) : V₁ × V₂ → F2 := fun p => f p.1 + g p.2

omit [AddCommGroup V₁] [Module F2 V₁] [FiniteDimensional F2 V₁]
  [AddCommGroup V₂] [Module F2 V₂] [FiniteDimensional F2 V₂] in
lemma nonConst_mulProd {f : V₁ → F2} {g : V₂ → F2} (hf : NonConst f) (hg : NonConst g) :
    NonConst (mulProd f g) := by
  rcases hf with ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩
  rcases hg with ⟨⟨y0, hy0⟩, ⟨y1, hy1⟩⟩
  exact ⟨⟨(x0, y0), by simp [mulProd, hx0, hy0]⟩, ⟨(x1, y1), by simp [mulProd, hx1, hy1]⟩⟩

omit [AddCommGroup V₁] [Module F2 V₁] [FiniteDimensional F2 V₁]
  [AddCommGroup V₂] [Module F2 V₂] [FiniteDimensional F2 V₂] in
lemma nonConst_xorProd {f : V₁ → F2} {g : V₂ → F2} (hf : NonConst f) (hg : NonConst g) :
    NonConst (xorProd f g) := by
  rcases hf with ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩
  rcases hg with ⟨⟨y0, hy0⟩, _⟩
  exact ⟨⟨(x0, y0), by simp [xorProd, hx0, hy0]⟩, ⟨(x1, y0), by simp [xorProd, hx1, hy0]⟩⟩

lemma finrank_prod_submodule (W₁ : Submodule F2 V₁) (W₂ : Submodule F2 V₂) :
    Module.finrank F2 ↥(W₁.prod W₂) = Module.finrank F2 W₁ + Module.finrank F2 W₂ := by
  let e : ↥(W₁.prod W₂) ≃ₗ[F2] (W₁ × W₂) :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

lemma affConstCodim_mulProd_zero_le {f : V₁ → F2} {g : V₂ → F2} (hf : NonConst f) (hg : NonConst g) :
    affConstCodim (mulProd f g) 0 ≤ min (affConstCodim f 0) (affConstCodim g 0) := by
  apply le_min
  · rcases affConstCodim_spec hf.1 with ⟨a₁, W₁, hdim₁, hconst₁⟩
    refine affConstCodim_le_of_has ⟨(a₁, 0), W₁.prod ⊤, ?_, fun w => ?_⟩
    · rw [Module.finrank_prod, finrank_prod_submodule, finrank_top]; omega
    · simp only [mulProd, Prod.fst_add, hconst₁ ⟨w.1.1, w.2.1⟩, zero_mul]
  · rcases affConstCodim_spec hg.1 with ⟨a₂, W₂, hdim₂, hconst₂⟩
    refine affConstCodim_le_of_has ⟨(0, a₂), (⊤ : Submodule F2 V₁).prod W₂, ?_, fun w => ?_⟩
    · rw [Module.finrank_prod, finrank_prod_submodule, finrank_top]; omega
    · simp only [mulProd, Prod.snd_add, hconst₂ ⟨w.1.2, w.2.2⟩, mul_zero]

lemma affConstCodim_mulProd_one_le {f : V₁ → F2} {g : V₂ → F2} (hf : NonConst f) (hg : NonConst g) :
    affConstCodim (mulProd f g) 1 ≤ affConstCodim f 1 + affConstCodim g 1 := by
  rcases affConstCodim_spec hf.2 with ⟨a₁, W₁, hdim₁, hconst₁⟩
  rcases affConstCodim_spec hg.2 with ⟨a₂, W₂, hdim₂, hconst₂⟩
  refine affConstCodim_le_of_has ⟨(a₁, a₂), W₁.prod W₂, ?_, fun w => ?_⟩
  · rw [Module.finrank_prod, finrank_prod_submodule]; omega
  · simp only [mulProd, Prod.fst_add, Prod.snd_add,
      hconst₁ ⟨w.1.1, w.2.1⟩, hconst₂ ⟨w.1.2, w.2.2⟩, mul_one]

lemma aSeq_mulProd_le {f : V₁ → F2} {g : V₂ → F2} (hf : NonConst f) (hg : NonConst g)
    {m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m) :
    aSeq (mulProd f g) m ≤ aSeq f j + aSeq g (m - j) := by
  cases m with
  | zero => omega
  | succ m' =>
    change affDegCodim (mulProd f g) (m' + 2) ≤ aSeq f j + aSeq g (m' + 1 - j)
    by_cases hj0 : j = 0
    · subst hj0
      change affDegCodim (mulProd f g) (m' + 2) ≤ affConstCodim f 1 + affDegCodim g (m' + 2)
      rcases affConstCodim_spec hf.2 with ⟨a₁, W₁, hdim₁, hconst₁⟩
      rcases affDegCodim_spec g (m' + 2) with ⟨a₂, W₂, hdim₂, hdeg₂⟩
      refine affDegCodim_le_of_has ⟨(a₁, a₂), W₁.prod W₂, ?_, ?_⟩
      · rw [Module.finrank_prod, finrank_prod_submodule]; omega
      · let π₂ : ↥(W₁.prod W₂) →ₗ[F2] W₂ :=
          { toFun := fun w => ⟨w.1.2, w.2.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hfn : (fun w : ↥(W₁.prod W₂) => mulProd f g ((a₁, a₂) + w.val)) =
            fun w => g (a₂ + (π₂ w).val) := by
          funext w
          simp only [mulProd, Prod.fst_add, Prod.snd_add, hconst₁ ⟨w.1.1, w.2.1⟩, one_mul, π₂,
            LinearMap.coe_mk, AddHom.coe_mk]
        rw [hfn]
        exact isSumOfAffineProducts_comp_linear hdeg₂ π₂
    · by_cases hjm : j = m' + 1
      · subst hjm
        have hsub0 : m' + 1 - (m' + 1) = 0 := Nat.sub_self _
        rw [hsub0]
        change affDegCodim (mulProd f g) (m' + 2) ≤ affDegCodim f (m' + 2) + affConstCodim g 1
        rcases affDegCodim_spec f (m' + 2) with ⟨a₁, W₁, hdim₁, hdeg₁⟩
        rcases affConstCodim_spec hg.2 with ⟨a₂, W₂, hdim₂, hconst₂⟩
        refine affDegCodim_le_of_has ⟨(a₁, a₂), W₁.prod W₂, ?_, ?_⟩
        · rw [Module.finrank_prod, finrank_prod_submodule]; omega
        · let π₁ : ↥(W₁.prod W₂) →ₗ[F2] W₁ :=
            { toFun := fun w => ⟨w.1.1, w.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have hfn : (fun w : ↥(W₁.prod W₂) => mulProd f g ((a₁, a₂) + w.val)) =
              fun w => f (a₁ + (π₁ w).val) := by
            funext w
            simp only [mulProd, Prod.fst_add, Prod.snd_add, hconst₂ ⟨w.1.2, w.2.2⟩, mul_one, π₁,
              LinearMap.coe_mk, AddHom.coe_mk]
          rw [hfn]
          exact isSumOfAffineProducts_comp_linear hdeg₁ π₁
      · -- Interior split: `1 ≤ j ≤ m'`, so `aSeq f j = c_{j+1}(f)` and `aSeq g (m'+1-j) = c_{m'+2-j}(g)`!
        have hj_ge1 : 1 ≤ j := by omega
        have hrem_ge1 : 1 ≤ m' + 1 - j := by omega
        have hfj : aSeq f j = affDegCodim f (j + 1) := by
          cases j with | zero => omega | succ j' => rfl
        have hgj : aSeq g (m' + 1 - j) = affDegCodim g (m' + 1 - j + 1) := by
          obtain ⟨r, hr⟩ : ∃ r, m' + 1 - j = r + 1 := ⟨m' - j, by omega⟩
          rw [hr]; rfl
        rw [hfj, hgj]
        rcases affDegCodim_spec f (j + 1) with ⟨a₁, W₁, hdim₁, hdeg₁⟩
        rcases affDegCodim_spec g (m' + 1 - j + 1) with ⟨a₂, W₂, hdim₂, hdeg₂⟩
        refine affDegCodim_le_of_has ⟨(a₁, a₂), W₁.prod W₂, ?_, ?_⟩
        · rw [Module.finrank_prod, finrank_prod_submodule]; omega
        · let π₁ : ↥(W₁.prod W₂) →ₗ[F2] W₁ :=
            { toFun := fun w => ⟨w.1.1, w.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          let π₂ : ↥(W₁.prod W₂) →ₗ[F2] W₂ :=
            { toFun := fun w => ⟨w.1.2, w.2.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have hfn : (fun w : ↥(W₁.prod W₂) => mulProd f g ((a₁, a₂) + w.val)) =
              fun w => f (a₁ + (π₁ w).val) * g (a₂ + (π₂ w).val) := funext fun _ => rfl
          rw [hfn]
          have hsum_deg : (j + 1 - 1) + (m' + 1 - j + 1 - 1) = m' + 2 - 1 := by omega
          rw [← hsum_deg]
          exact (isSumOfAffineProducts_comp_linear hdeg₁ π₁).mul
            (isSumOfAffineProducts_comp_linear hdeg₂ π₂)

lemma levelCount_mulProd_le {f : V₁ → F2} {g : V₂ → F2} (hf : NonConst f) (hg : NonConst g)
    {t₁ t₂ t : ℕ} (ht : t₁ + t₂ = t) :
    levelCount (mulProd f g) t ≤ levelCount f t₁ + levelCount g t₂ := by
  have hfg := nonConst_mulProd hf hg
  set m := levelCount f t₁ + levelCount g t₂
  by_contra hgt
  have hlt : t < aSeq (mulProd f g) m := (levelCount_lt_iff hfg t m).mp (by omega)
  have h1 : aSeq f (levelCount f t₁) ≤ t₁ := by
    by_contra h
    exact (Nat.lt_irrefl _) ((levelCount_lt_iff hf t₁ (levelCount f t₁)).mpr (by omega))
  have h2 : aSeq g (levelCount g t₂) ≤ t₂ := by
    by_contra h
    exact (Nat.lt_irrefl _) ((levelCount_lt_iff hg t₂ (levelCount g t₂)).mpr (by omega))
  by_cases hm0 : m = 0
  · have hA0 : levelCount f t₁ = 0 := by omega
    have hB0 : levelCount g t₂ = 0 := by omega
    rw [hm0] at hlt
    rw [hA0] at h1; rw [hB0] at h2
    have hc1 := affConstCodim_mulProd_one_le hf hg
    change affConstCodim f 1 ≤ t₁ at h1
    change affConstCodim g 1 ≤ t₂ at h2
    change t < affConstCodim (mulProd f g) 1 at hlt
    omega
  · have hle := aSeq_mulProd_le hf hg (m := m) (j := levelCount f t₁) (by omega) (by omega)
    have hrem : m - levelCount f t₁ = levelCount g t₂ := by omega
    rw [hrem] at hle
    omega

/-- **Lemma 1.2 (Exact Subadditivity Under Disjoint-Variable AND via Greedy Layer Merge):**
For any non-constant `f : V₁ → F2` and `g : V₂ → F2`:
  `Φ_sum(f * g) ≤ Φ_sum(f) + Φ_sum(g)`. -/
theorem phiSum_mulProd_le {f : V₁ → F2} {g : V₂ → F2} (hf : NonConst f) (hg : NonConst g) :
    phiSum (mulProd f g) ≤ phiSum f + phiSum g := by
  have hfg := nonConst_mulProd hf hg
  -- Greedy layer-merge walk starting at `(0, 0)`!
  let walk : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ p =>
    if levelCount g p.2 ≤ levelCount f p.1 then (p.1 + 1, p.2) else (p.1, p.2 + 1)
  have hwalk : ∀ T : ℕ, (walk T).1 + (walk T).2 = T ∧
      ∑ t ∈ Finset.range T, Real.logb 2 ((max (levelCount (mulProd f g) t) 1 : ℕ) : ℝ) ≤
        (T : ℝ) +
        (∑ i ∈ Finset.range (walk T).1, Real.logb 2 ((max (levelCount f i) 1 : ℕ) : ℝ)) +
        (∑ j ∈ Finset.range (walk T).2, Real.logb 2 ((max (levelCount g j) 1 : ℕ) : ℝ)) := by
    intro T
    induction T with
    | zero => simp [walk]
    | succ T ih =>
      rcases ih with ⟨hsum, hineq⟩
      set p := walk T
      have hstep_log : ∀ a b : ℕ, a ≤ 2 * b → 1 ≤ b →
          Real.logb 2 ((max a 1 : ℕ) : ℝ) ≤ 1 + Real.logb 2 (b : ℝ) := by
        intro a b hab hb1
        have hmax_le : ((max a 1 : ℕ) : ℝ) ≤ (2 : ℝ) * (b : ℝ) := by
          have : max a 1 ≤ 2 * b := max_le hab (by omega)
          exact_mod_cast this
        have hpos_lhs : (0 : ℝ) < ((max a 1 : ℕ) : ℝ) := by
          have : 1 ≤ max a 1 := le_max_right _ _
          exact_mod_cast this
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
        calc Real.logb 2 ((max a 1 : ℕ) : ℝ)
            ≤ Real.logb 2 ((2 : ℝ) * (b : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) hpos_lhs hmax_le
          _ = Real.logb 2 2 + Real.logb 2 (b : ℝ) :=
              Real.logb_mul (by norm_num) (ne_of_gt hb_pos)
          _ = 1 + Real.logb 2 (b : ℝ) := by rw [Real.logb_self_eq_one (by norm_num)]
      have hlev := levelCount_mulProd_le hf hg hsum
      by_cases hcmp : levelCount g p.2 ≤ levelCount f p.1
      · have hw : walk (T + 1) = (p.1 + 1, p.2) := by simp [walk, p, hcmp]
        rw [hw]
        refine ⟨by dsimp only; omega, ?_⟩
        have h1 : levelCount (mulProd f g) T ≤ 2 * max (levelCount f p.1) 1 := by
          have := le_max_left (levelCount f p.1) 1; omega
        have hlog := hstep_log (levelCount (mulProd f g) T) (max (levelCount f p.1) 1) h1
          (le_max_right _ _)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        dsimp only
        linarith
      · have hw : walk (T + 1) = (p.1, p.2 + 1) := by simp [walk, p, hcmp]
        rw [hw]
        refine ⟨by dsimp only; omega, ?_⟩
        have h1 : levelCount (mulProd f g) T ≤ 2 * max (levelCount g p.2) 1 := by
          have := le_max_left (levelCount g p.2) 1; omega
        have hlog := hstep_log (levelCount (mulProd f g) T) (max (levelCount g p.2) 1) h1
          (le_max_right _ _)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        dsimp only
        linarith
  set c0F := affConstCodim (mulProd f g) 0
  have hc0_le := affConstCodim_mulProd_zero_le hf hg
  have hc0_le_A : c0F ≤ affConstCodim f 0 := le_trans hc0_le (min_le_left _ _)
  have hc0_le_B : c0F ≤ affConstCodim g 0 := le_trans hc0_le (min_le_right _ _)
  rcases hwalk c0F with ⟨hsum, hmerge⟩
  have hA_sub : Finset.range (walk c0F).1 ⊆ Finset.range (affConstCodim f 0) :=
    Finset.range_mono (by omega)
  have hB_sub : Finset.range (walk c0F).2 ⊆ Finset.range (affConstCodim g 0) :=
    Finset.range_mono (by omega)
  have hlog_nn : ∀ m : ℕ, 0 ≤ Real.logb 2 ((max m 1 : ℕ) : ℝ) := fun m => by
    apply Real.logb_nonneg (by norm_num)
    have : 1 ≤ max m 1 := le_max_right _ _
    exact_mod_cast this
  have hpsi_le : psiLog (mulProd f g) ≤ (c0F : ℝ) + psiLog f + psiLog g := by
    rw [psiLog_eq_layerCake hfg, psiLog_eq_layerCake hf, psiLog_eq_layerCake hg]
    have hA_le := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => Real.logb 2 ((max (levelCount f i) 1 : ℕ) : ℝ))
      hA_sub (fun i _ _ => hlog_nn _)
    have hB_le := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j => Real.logb 2 ((max (levelCount g j) 1 : ℕ) : ℝ))
      hB_sub (fun j _ _ => hlog_nn _)
    linarith
  have hc1_le : (affConstCodim (mulProd f g) 1 : ℝ) ≤ (affConstCodim f 1 : ℝ) + (affConstCodim g 1 : ℝ) :=
    by exact_mod_cast affConstCodim_mulProd_one_le hf hg
  have h2c0 : 2 * (c0F : ℝ) ≤ (affConstCodim f 0 : ℝ) + (affConstCodim g 0 : ℝ) := by
    have hA : (c0F : ℝ) ≤ (affConstCodim f 0 : ℝ) := by exact_mod_cast hc0_le_A
    have hB : (c0F : ℝ) ≤ (affConstCodim g 0 : ℝ) := by exact_mod_cast hc0_le_B
    linarith
  unfold phiSum
  linarith

/-! ### Lemma 1.3: Subadditivity Under Disjoint-Variable XOR & Affine Shifts -/

theorem phiSum_xorProd_le {f : V₁ → F2} {g : V₂ → F2} (hf : NonConst f) (hg : NonConst g) :
    phiSum (xorProd f g) ≤ phiSum f + phiSum g := by
  have hdeg_le : ∀ k : ℕ, 2 ≤ k →
      affDegCodim (xorProd f g) k ≤ affDegCodim f k + affDegCodim g k := by
    intro k _
    rcases affDegCodim_spec f k with ⟨a₁, W₁, hdim₁, hdeg₁⟩
    rcases affDegCodim_spec g k with ⟨a₂, W₂, hdim₂, hdeg₂⟩
    refine affDegCodim_le_of_has ⟨(a₁, a₂), W₁.prod W₂, ?_, ?_⟩
    · rw [Module.finrank_prod, finrank_prod_submodule]; omega
    · let π₁ : ↥(W₁.prod W₂) →ₗ[F2] W₁ :=
        { toFun := fun w => ⟨w.1.1, w.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let π₂ : ↥(W₁.prod W₂) →ₗ[F2] W₂ :=
        { toFun := fun w => ⟨w.1.2, w.2.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hfn : (fun w : ↥(W₁.prod W₂) => xorProd f g ((a₁, a₂) + w.val)) =
          fun w => f (a₁ + (π₁ w).val) + g (a₂ + (π₂ w).val) := funext fun _ => rfl
      rw [hfn]
      exact (isSumOfAffineProducts_comp_linear hdeg₁ π₁).add
        (isSumOfAffineProducts_comp_linear hdeg₂ π₂)
  have hpsi_le : psiLog (xorProd f g) ≤ psiLog f + psiLog g := by
    set N := Module.finrank F2 (V₁ × V₂)
    have hN1 : Module.finrank F2 V₁ ≤ N := by
      dsimp only [N]; rw [Module.finrank_prod]; omega
    have hN2 : Module.finrank F2 V₂ ≤ N := by
      dsimp only [N]; rw [Module.finrank_prod]; omega
    rw [psiLog_eq_sum_Icc_of_ge f hN1, psiLog_eq_sum_Icc_of_ge g hN2, ← Finset.sum_add_distrib]
    unfold psiLog
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmul : Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * (affDegCodim (xorProd f g) k : ℝ) ≤
        Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * ((affDegCodim f k : ℝ) + (affDegCodim g k : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg_le k hk2) (logb_two_ratio_nonneg hk2)
    linarith
  -- Bound `c₀(f ⊕ g) + c₁(f ⊕ g) ≤ (c₀(f) + c₁(f)) + (c₀(g) + c₁(g))` via whichever of `c₀(g), c₁(g)` is smaller!
  have hc_pair : ∀ (b₁ b₂ : F2),
      affConstCodim (xorProd f g) (b₁ + b₂) ≤ affConstCodim f b₁ + affConstCodim g b₂ := by
    intro b₁ b₂
    have hb1 : ∃ x, f x = b₁ := by rcases f2_eq_zero_or_one b₁ with rfl | rfl; exact hf.1; exact hf.2
    have hb2 : ∃ y, g y = b₂ := by rcases f2_eq_zero_or_one b₂ with rfl | rfl; exact hg.1; exact hg.2
    rcases affConstCodim_spec hb1 with ⟨a₁, W₁, hdim₁, hconst₁⟩
    rcases affConstCodim_spec hb2 with ⟨a₂, W₂, hdim₂, hconst₂⟩
    refine affConstCodim_le_of_has ⟨(a₁, a₂), W₁.prod W₂, ?_, fun w => ?_⟩
    · rw [Module.finrank_prod, finrank_prod_submodule]; omega
    · simp only [xorProd, Prod.fst_add, Prod.snd_add, hconst₁ ⟨w.1.1, w.2.1⟩, hconst₂ ⟨w.1.2, w.2.2⟩]
  have hc01 : affConstCodim (xorProd f g) 0 + affConstCodim (xorProd f g) 1 ≤
      (affConstCodim f 0 + affConstCodim f 1) + (affConstCodim g 0 + affConstCodim g 1) := by
    by_cases hle : affConstCodim g 0 ≤ affConstCodim g 1
    · have h0 := hc_pair 0 0
      have h1 := hc_pair 1 0
      simp only [add_zero] at h0 h1
      omega
    · have h0 := hc_pair 1 1
      have h1 := hc_pair 0 1
      have h11 : (1 : F2) + 1 = 0 := rfl
      have h01 : (0 : F2) + 1 = 1 := rfl
      rw [h11] at h0; rw [h01] at h1
      omega
  unfold phiSum
  have hc01R : (affConstCodim (xorProd f g) 0 : ℝ) + (affConstCodim (xorProd f g) 1 : ℝ) ≤
      ((affConstCodim f 0 : ℝ) + (affConstCodim f 1 : ℝ)) +
      ((affConstCodim g 0 : ℝ) + (affConstCodim g 1 : ℝ)) := by exact_mod_cast hc01
  linarith

/-- Adding an independent linear form `L : V₁ →ₗ[F2] F2` increases `Φ_sum` by at most `2` (and `0` if `L = 0`)! -/
theorem phiSum_linear_xorProd_le (L : V₁ →ₗ[F2] F2) {P : V₂ → F2} (hP : NonConst P) :
    phiSum (fun p : V₁ × V₂ => L p.1 + P p.2) ≤ phiSum P + 2 := by
  have hdeg_le : ∀ k : ℕ, 2 ≤ k →
      affDegCodim (fun p : V₁ × V₂ => L p.1 + P p.2) k ≤ affDegCodim P k := by
    intro k hk
    rcases affDegCodim_spec P k with ⟨a₂, W₂, hdim₂, hdeg₂⟩
    refine affDegCodim_le_of_has ⟨(0, a₂), (⊤ : Submodule F2 V₁).prod W₂, ?_, ?_⟩
    · rw [Module.finrank_prod, finrank_prod_submodule, finrank_top]; omega
    · let π₁ : ↥((⊤ : Submodule F2 V₁).prod W₂) →ₗ[F2] V₁ :=
        { toFun := fun w => w.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let π₂ : ↥((⊤ : Submodule F2 V₁).prod W₂) →ₗ[F2] W₂ :=
        { toFun := fun w => ⟨w.1.2, w.2.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hfn : (fun w : ↥((⊤ : Submodule F2 V₁).prod W₂) =>
          (fun p : V₁ × V₂ => L p.1 + P p.2) ((0, a₂) + w.val)) =
          fun w => ((L.comp π₁) w + 0) + P (a₂ + (π₂ w).val) := by
        funext w; simp [π₁, π₂]
      rw [hfn]
      exact (IsSumOfAffineProducts.of_affine (by omega) (L.comp π₁) 0).add
        (isSumOfAffineProducts_comp_linear hdeg₂ π₂)
  have hpsi_le : psiLog (fun p : V₁ × V₂ => L p.1 + P p.2) ≤ psiLog P := by
    set N := Module.finrank F2 (V₁ × V₂)
    have hN2 : Module.finrank F2 V₂ ≤ N := by
      dsimp only [N]; rw [Module.finrank_prod]; omega
    rw [psiLog_eq_sum_Icc_of_ge P hN2]
    unfold psiLog
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg_le k hk2) (logb_two_ratio_nonneg hk2)
  have hcb_le : ∀ b : F2, affConstCodim (fun p : V₁ × V₂ => L p.1 + P p.2) b ≤ affConstCodim P b + 1 := by
    intro b
    by_cases hL0 : L = 0
    · have hb : ∃ y, P y = b := by rcases f2_eq_zero_or_one b with rfl | rfl; exact hP.1; exact hP.2
      rcases affConstCodim_spec hb with ⟨a₂, W₂, hdim₂, hconst₂⟩
      refine le_trans (affConstCodim_le_of_has ⟨(0, a₂), (⊤ : Submodule F2 V₁).prod W₂, ?_, fun w => ?_⟩) (Nat.le_succ _)
      · rw [Module.finrank_prod, finrank_prod_submodule, finrank_top]; omega
      · simp [hL0, hconst₂ ⟨w.1.2, w.2.2⟩]
    · have hex : ∃ u₀ : V₁, L u₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hL0 (LinearMap.ext hall)
      rcases hex with ⟨u₀, hu₀⟩
      have hLu0 : L u₀ = 1 := (f2_eq_zero_or_one (L u₀)).resolve_left hu₀
      rcases affDegCodim_spec P 2 with ⟨a₂, W₂, hdim₂, hdeg₂⟩
      rcases (isSumOfAffineProducts_one_iff_affine _).mp hdeg₂ with ⟨M, d, hMd⟩
      let Wprod : Submodule F2 (V₁ × V₂) := (⊤ : Submodule F2 V₁).prod W₂
      let φ : Wprod →ₗ[F2] F2 :=
        { toFun := fun w => L w.1.1 + M ⟨w.1.2, w.2.2⟩
          map_add' := fun w₁ w₂ => by
            have hM : M ⟨(w₁ + w₂).1.2, (w₁ + w₂).2.2⟩ =
                M ⟨w₁.1.2, w₁.2.2⟩ + M ⟨w₂.1.2, w₂.2.2⟩ := M.map_add ⟨w₁.1.2, w₁.2.2⟩ ⟨w₂.1.2, w₂.2.2⟩
            rw [hM]; simp; ring
          map_smul' := fun c w => by
            have hM : M ⟨(c • w).1.2, (c • w).2.2⟩ = c • M ⟨w.1.2, w.2.2⟩ :=
              M.map_smul c ⟨w.1.2, w.2.2⟩
            rw [hM]; simp; ring }
      let W' : Submodule F2 (V₁ × V₂) := (LinearMap.ker φ).map Wprod.subtype
      have hdimW' : Module.finrank F2 (V₁ × V₂) ≤ Module.finrank F2 W' + (affDegCodim P 2 + 1) := by
        have h1 := AndXorCircuit.finrank_ker_add_one_ge φ
        have h2 : Module.finrank F2 W' = Module.finrank F2 (LinearMap.ker φ) :=
          Submodule.finrank_map_subtype_eq Wprod (LinearMap.ker φ)
        have h3 : Module.finrank F2 Wprod = Module.finrank F2 V₁ + Module.finrank F2 W₂ := by
          dsimp only [Wprod]; rw [finrank_prod_submodule, finrank_top]
        rw [Module.finrank_prod]
        omega
      have hcod : affConstCodim (fun p : V₁ × V₂ => L p.1 + P p.2) b ≤ affDegCodim P 2 + 1 := by
        refine affConstCodim_le_of_has ⟨((b + d) • u₀, a₂), W', hdimW', fun w' => ?_⟩
        rcases w'.2 with ⟨w, hwker, hweq⟩
        have hφ0 : L w.1.1 + M ⟨w.1.2, w.2.2⟩ = 0 := hwker
        have h1 : ((b + d) • u₀, a₂) + w'.val = ((b + d) • u₀ + w.1.1, a₂ + w.1.2) := by
          rw [← hweq]; rfl
        rw [h1]
        dsimp only
        rw [map_add, map_smul, smul_eq_mul, hLu0, mul_one, hMd ⟨w.1.2, w.2.2⟩]
        calc b + d + L w.1.1 + (M ⟨w.1.2, w.2.2⟩ + d)
            = b + (L w.1.1 + M ⟨w.1.2, w.2.2⟩) + (d + d) := by ring
          _ = b := by rw [hφ0, f2_add_self, add_zero, add_zero]
      have hb : ∃ y, P y = b := by rcases f2_eq_zero_or_one b with rfl | rfl; exact hP.1; exact hP.2
      exact le_trans hcod (Nat.add_le_add_right (affDegCodim_le_affConstCodim hb 2) 1)
  have hc0 : (affConstCodim (fun p : V₁ × V₂ => L p.1 + P p.2) 0 : ℝ) ≤ (affConstCodim P 0 : ℝ) + 1 := by
    exact_mod_cast hcb_le 0
  have hc1 : (affConstCodim (fun p : V₁ × V₂ => L p.1 + P p.2) 1 : ℝ) ≤ (affConstCodim P 1 : ℝ) + 1 := by
    exact_mod_cast hcb_le 1
  unfold phiSum
  linarith

/-- Non-constant affine function `L x + b` (`L ≠ 0`) has `Φ_sum ≤ 2`. -/
lemma phiSum_affine_le_two (L : V →ₗ[F2] F2) (b : F2) (hL : L ≠ 0) :
    phiSum (fun x => L x + b) ≤ 2 := by
  have hex : ∃ u₀ : V, L u₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hL (LinearMap.ext hall)
  rcases hex with ⟨u₀, hu₀⟩
  have hLu0 : L u₀ = 1 := (f2_eq_zero_or_one (L u₀)).resolve_left hu₀
  have hcb : ∀ c : F2, affConstCodim (fun x => L x + b) c ≤ 1 := fun c => by
    refine affConstCodim_le_of_has ⟨(c + b) • u₀, LinearMap.ker L,
      AndXorCircuit.finrank_ker_add_one_ge L, fun w => ?_⟩
    dsimp only
    rw [map_add, map_smul, smul_eq_mul, hLu0, mul_one, LinearMap.mem_ker.mp w.2, add_zero,
      add_assoc, f2_add_self, add_zero]
  have hdeg0 : ∀ k : ℕ, 2 ≤ k → affDegCodim (fun x => L x + b) k = 0 := fun k hk => by
    apply Nat.eq_zero_of_le_zero
    refine affDegCodim_le_of_has ⟨0, ⊤, by rw [finrank_top, add_zero], ?_⟩
    have hfn : (fun w : (⊤ : Submodule F2 V) => L (0 + w.val) + b) =
        fun w => (L.comp (⊤ : Submodule F2 V).subtype) w + b := by funext w; simp
    rw [hfn]
    exact IsSumOfAffineProducts.of_affine (by omega) _ b
  unfold phiSum psiLog
  have hpsi0 : (∑ k ∈ Finset.Icc 2 (Module.finrank F2 V),
      Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) * (affDegCodim (fun x => L x + b) k : ℝ)) = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hdeg0 k (Finset.mem_Icc.mp hk).1, Nat.cast_zero, mul_zero]
  rw [hpsi0, add_zero]
  have h0 : (affConstCodim (fun x => L x + b) 0 : ℝ) ≤ 1 := by exact_mod_cast hcb 0
  have h1 : (affConstCodim (fun x => L x + b) 1 : ℝ) ≤ 1 := by exact_mod_cast hcb 1
  linarith

end AffineCodim

/-! ### Lemma 1.4: Structural Induction on ALL `ReadOnceMultFormula` & Master Theorem 1 -/

/-- Exact 3-case semantic decomposition invariant for `ReadOnceMultFormula`:
every read-once formula `F` is either (1) constant, (2) a non-constant affine form, or
(3) `L (e x).1 + P (e x).2` on a disjoint split with `NonConst P` and `Φ_sum(P) ≤ 4 * F.andSize`. -/
def HasReadOnceDecomp (F : ReadOnceMultFormula) : Prop :=
  (∃ c : F2, ∀ x, F.eval x = c) ∨
  (∃ (L : (Fin F.numVars → F2) →ₗ[F2] F2) (b : F2), L ≠ 0 ∧ ∀ x, F.eval x = L x + b) ∨
  (∃ (n₁ n₂ : ℕ) (e : (Fin F.numVars → F2) ≃ₗ[F2] ((Fin n₁ → F2) × (Fin n₂ → F2)))
     (L : (Fin n₁ → F2) →ₗ[F2] F2) (P : (Fin n₂ → F2) → F2),
     NonConst P ∧ phiSum P ≤ 4 * (F.andSize : ℝ) ∧ ∀ x, F.eval x = L (e x).1 + P (e x).2)

lemma HasReadOnceDecomp.nonConst_phiSum_le {F : ReadOnceMultFormula}
    (h : HasReadOnceDecomp F) (hnc : NonConst F.eval) :
    phiSum F.eval ≤ 4 * (F.andSize : ℝ) + 2 := by
  rcases h with ⟨c, hc⟩ | ⟨L, b, hL, hEq⟩ | ⟨n₁, n₂, e, L, P, hP, hphiP, hEq⟩
  · exfalso
    rcases hnc with ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩
    rw [hc x0] at hx0; rw [hc x1] at hx1
    have : (0 : F2) = 1 := hx0.symm.trans hx1
    exact absurd this (by decide)
  · have hfn : F.eval = fun x => L x + b := funext hEq
    rw [hfn]
    have h2 := phiSum_affine_le_two L b hL
    linarith [Nat.cast_nonneg (α := ℝ) F.andSize]
  · have hfn : F.eval = fun x => (fun p : (Fin n₁ → F2) × (Fin n₂ → F2) => L p.1 + P p.2) (e x) :=
      funext hEq
    rw [hfn, phiSum_comp_equiv e (fun p : (Fin n₁ → F2) × (Fin n₂ → F2) => L p.1 + P p.2)]
    linarith [phiSum_linear_xorProd_le L hP]

/-- Product shuffle equivalences (all fields `rfl`). -/
def prodSwapMidEquiv (A B C : Type*) [AddCommGroup A] [Module F2 A]
    [AddCommGroup B] [Module F2 B] [AddCommGroup C] [Module F2 C] :
    ((A × B) × C) ≃ₗ[F2] ((A × C) × B) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def prodSwapLeftEquiv (A B C : Type*) [AddCommGroup A] [Module F2 A]
    [AddCommGroup B] [Module F2 B] [AddCommGroup C] [Module F2 C] :
    (A × (B × C)) ≃ₗ[F2] ((A × B) × C) where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun q := (q.1.1, (q.1.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def prodShuffleEquiv (A B C D : Type*) [AddCommGroup A] [Module F2 A]
    [AddCommGroup B] [Module F2 B] [AddCommGroup C] [Module F2 C] [AddCommGroup D] [Module F2 D] :
    ((A × B) × (C × D)) ≃ₗ[F2] ((A × C) × (B × D)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma HasReadOnceDecomp.of_equiv_add_dummy {F : ReadOnceMultFormula} {m : ℕ}
    (e : (Fin m → F2) ≃ₗ[F2] ((Fin F.numVars → F2) × (Fin (m - F.numVars) → F2)))
    (g : (Fin m → F2) → F2) (c0 : F2) (hF : HasReadOnceDecomp F)
    (hEq : ∀ x, g x = c0 + F.eval (e x).1)
    {s : ℕ} (hs : F.andSize ≤ s) :
    (∃ c : F2, ∀ x, g x = c) ∨
    (∃ (L : (Fin m → F2) →ₗ[F2] F2) (b : F2), L ≠ 0 ∧ ∀ x, g x = L x + b) ∨
    (∃ (n₁ n₂ : ℕ) (e' : (Fin m → F2) ≃ₗ[F2] ((Fin n₁ → F2) × (Fin n₂ → F2)))
       (L : (Fin n₁ → F2) →ₗ[F2] F2) (P : (Fin n₂ → F2) → F2),
       NonConst P ∧ phiSum P ≤ 4 * (s : ℝ) ∧ ∀ x, g x = L (e' x).1 + P (e' x).2) := by
  rcases hF with ⟨c, hc⟩ | ⟨L, b, hL, hFeq⟩ | ⟨n₁, n₂, eF, L, P, hP, hphiP, hFeq⟩
  · left; exact ⟨c0 + c, fun x => by rw [hEq x, hc]⟩
  · right; left
    let L' : (Fin m → F2) →ₗ[F2] F2 := L.comp (LinearMap.fst F2 _ _ ∘ₗ e.toLinearMap)
    have hL' : L' ≠ 0 := by
      intro h0
      apply hL
      refine LinearMap.ext fun u => ?_
      have := LinearMap.congr_fun h0 (e.symm (u, 0))
      simpa [L'] using this
    refine ⟨L', c0 + b, hL', fun x => ?_⟩
    rw [hEq x, hFeq]; simp only [L', LinearMap.comp_apply, LinearMap.fst_apply, LinearEquiv.coe_coe]; ring
  · right; right
    let e' : (Fin m → F2) ≃ₗ[F2] ((Fin (n₁ + (m - F.numVars)) → F2) × (Fin n₂ → F2)) :=
      ((e.trans (eF.prodCongr (LinearEquiv.refl F2 _))).trans (prodSwapMidEquiv _ _ _)).trans
        ((mergeFinEquiv n₁ (m - F.numVars)).prodCongr (LinearEquiv.refl F2 _))
    let L' : (Fin (n₁ + (m - F.numVars)) → F2) →ₗ[F2] F2 :=
      L.comp (LinearMap.fst F2 _ _ ∘ₗ (splitFinEquiv n₁ (m - F.numVars)).toLinearMap)
    let P' : (Fin n₂ → F2) → F2 := fun u => c0 + P u
    have hP'_nc : NonConst P' := by
      rcases f2_eq_zero_or_one c0 with rfl | rfl
      · simpa [P'] using hP
      · rcases hP with ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩
        exact ⟨⟨x1, by simp [P', hx1, f2_add_self]⟩, ⟨x0, by simp [P', hx0]⟩⟩
    have hP'_phi : phiSum P' ≤ 4 * (s : ℝ) := by
      have heq : phiSum P' = phiSum P := by
        rcases f2_eq_zero_or_one c0 with rfl | rfl
        · simp [P']
        · exact phiSum_one_add P
      rw [heq]
      have hsR : (F.andSize : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    refine ⟨n₁ + (m - F.numVars), n₂, e', L', P', hP'_nc, hP'_phi, fun x => ?_⟩
    rw [hEq x, hFeq]
    have he1 : (splitFinEquiv n₁ (m - F.numVars) (e' x).1).1 = (eF (e x).1).1 := by
      change (splitFinEquiv n₁ (m - F.numVars) ((splitFinEquiv n₁ (m - F.numVars)).symm ((eF (e x).1).1, (e x).2))).1 = _
      rw [LinearEquiv.apply_symm_apply]
    have he2 : (e' x).2 = (eF (e x).1).2 := rfl
    change c0 + (L (eF (e x).1).1 + P (eF (e x).1).2) =
      L (splitFinEquiv n₁ (m - F.numVars) (e' x).1).1 + (c0 + P (e' x).2)
    rw [he1, he2]; ring

/-- **Structural Induction Theorem (`readOnce_hasReadOnceDecomp`):**
EVERY read-once multiplicative formula `F` satisfies the exact 3-case potential invariant! -/
theorem readOnce_hasReadOnceDecomp (F : ReadOnceMultFormula) : HasReadOnceDecomp F := by
  induction F with
  | const b =>
    left; exact ⟨b, fun _ => rfl⟩
  | affine m a b =>
    let L : (Fin m → F2) →ₗ[F2] F2 :=
      { toFun := fun x => ∑ i : Fin m, a i * x i
        map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
    by_cases hL : L = 0
    · left; refine ⟨b, fun x => ?_⟩
      change L x + b = b
      have h0 : L x = 0 := by rw [hL]; rfl
      rw [h0, zero_add]
    · right; left; exact ⟨L, b, hL, fun _ => rfl⟩
  | neg F ih =>
    rcases ih with ⟨c, hc⟩ | ⟨L, b, hL, hEq⟩ | ⟨n₁, n₂, e, L, P, hP, hphiP, hEq⟩
    · left; exact ⟨1 + c, fun x => by simp [ReadOnceMultFormula.eval, hc x]⟩
    · right; left; refine ⟨L, 1 + b, hL, fun x => ?_⟩
      change 1 + F.eval x = L x + (1 + b); rw [hEq x]; ring
    · right; right
      refine ⟨n₁, n₂, e, L, fun u => 1 + P u, ?_, ?_, fun x => ?_⟩
      · rcases hP with ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩
        exact ⟨⟨x1, by simp [hx1, f2_add_self]⟩, ⟨x0, by simp [hx0]⟩⟩
      · rw [phiSum_one_add P]; exact hphiP
      · change 1 + F.eval x = L (e x).1 + (1 + P (e x).2); rw [hEq x]; ring
  | and F G ihF ihG =>
    by_cases hFnc : NonConst F.eval
    · by_cases hGnc : NonConst G.eval
      · -- Both `F` and `G` are non-constant: `Φ_sum(F * G) ≤ Φ_sum(F) + Φ_sum(G) ≤ 4(s_F + s_G + 1)`!
        have hphiF := ihF.nonConst_phiSum_le hFnc
        have hphiG := ihG.nonConst_phiSum_le hGnc
        have hmul_nc : NonConst (mulProd F.eval G.eval) := nonConst_mulProd hFnc hGnc
        have hmul_phi : phiSum (mulProd F.eval G.eval) ≤ 4 * ((ReadOnceMultFormula.and F G).andSize : ℝ) := by
          have hle := phiSum_mulProd_le hFnc hGnc
          simp only [ReadOnceMultFormula.andSize, Nat.cast_add, Nat.cast_one]
          linarith
        let eFG : (Fin (F.numVars + G.numVars) → F2) ≃ₗ[F2]
            ((Fin 0 → F2) × (Fin (F.numVars + G.numVars) → F2)) :=
          { toFun := fun x => (Fin.elim0, x)
            invFun := fun p => p.2
            left_inv := fun _ => rfl
            right_inv := fun p => Prod.ext (funext fun i => Fin.elim0 i) rfl
            map_add' := fun _ _ => Prod.ext (funext fun i => Fin.elim0 i) rfl
            map_smul' := fun _ _ => Prod.ext (funext fun i => Fin.elim0 i) rfl }
        let gEval : (Fin (F.numVars + G.numVars) → F2) → F2 :=
          fun x => mulProd F.eval G.eval (splitFinEquiv F.numVars G.numVars x)
        have hFG_nc : NonConst gEval := by
          rcases hmul_nc with ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩⟩
          exact ⟨⟨(splitFinEquiv F.numVars G.numVars).symm p0, by simp [gEval, hp0]⟩,
                 ⟨(splitFinEquiv F.numVars G.numVars).symm p1, by simp [gEval, hp1]⟩⟩
        have hFG_phi : phiSum gEval ≤ 4 * ((ReadOnceMultFormula.and F G).andSize : ℝ) := by
          have h1 : phiSum gEval = phiSum (mulProd F.eval G.eval) :=
            phiSum_comp_equiv (splitFinEquiv F.numVars G.numVars) (mulProd F.eval G.eval)
          rw [h1]; exact hmul_phi
        right; right
        refine ⟨0, F.numVars + G.numVars, eFG, 0, gEval, hFG_nc, hFG_phi, fun x => ?_⟩
        change gEval x = (0 : F2) + gEval x
        rw [zero_add]
      · -- `G` is constant!
        have hGc : ∃ c : F2, ∀ y, G.eval y = c := by
          by_cases h0 : ∃ y, G.eval y = 0
          · refine ⟨0, fun y => ?_⟩
            rcases f2_eq_zero_or_one (G.eval y) with hy | hy
            · exact hy
            · exact absurd ⟨h0, ⟨y, hy⟩⟩ hGnc
          · refine ⟨1, fun y => ?_⟩
            rcases f2_eq_zero_or_one (G.eval y) with hy | hy
            · exact absurd ⟨y, hy⟩ h0
            · exact hy
        rcases hGc with ⟨c, hc⟩
        rcases f2_eq_zero_or_one c with rfl | rfl
        · left; exact ⟨0, fun x => by simp [ReadOnceMultFormula.eval, hc]⟩
        · have hsub : F.numVars + G.numVars - F.numVars = G.numVars := by omega
          let he : (Fin (F.numVars + G.numVars) → F2) ≃ₗ[F2]
              ((Fin F.numVars → F2) × (Fin (F.numVars + G.numVars - F.numVars) → F2)) :=
            (splitFinEquiv F.numVars G.numVars).trans
              (LinearEquiv.prodCongr (LinearEquiv.refl F2 _) (LinearEquiv.funCongrLeft F2 F2 (finCongr hsub)))
          exact HasReadOnceDecomp.of_equiv_add_dummy he (ReadOnceMultFormula.and F G).eval 0 ihF
            (fun x => by simp [ReadOnceMultFormula.eval, hc, he, splitFinEquiv])
            (by simp [ReadOnceMultFormula.andSize]; omega)
    · -- `F` is constant!
      have hFc : ∃ c : F2, ∀ y, F.eval y = c := by
        by_cases h0 : ∃ y, F.eval y = 0
        · refine ⟨0, fun y => ?_⟩
          rcases f2_eq_zero_or_one (F.eval y) with hy | hy
          · exact hy
          · exact absurd ⟨h0, ⟨y, hy⟩⟩ hFnc
        · refine ⟨1, fun y => ?_⟩
          rcases f2_eq_zero_or_one (F.eval y) with hy | hy
          · exact absurd ⟨y, hy⟩ h0
          · exact hy
      rcases hFc with ⟨c, hc⟩
      rcases f2_eq_zero_or_one c with rfl | rfl
      · left; exact ⟨0, fun x => by simp [ReadOnceMultFormula.eval, hc]⟩
      · have hsub : F.numVars + G.numVars - G.numVars = F.numVars := by omega
        let he : (Fin (F.numVars + G.numVars) → F2) ≃ₗ[F2]
            ((Fin G.numVars → F2) × (Fin (F.numVars + G.numVars - G.numVars) → F2)) :=
          ((splitFinEquiv F.numVars G.numVars).trans (LinearEquiv.prodComm F2 _ _)).trans
            (LinearEquiv.prodCongr (LinearEquiv.refl F2 _) (LinearEquiv.funCongrLeft F2 F2 (finCongr hsub)))
        exact HasReadOnceDecomp.of_equiv_add_dummy he (ReadOnceMultFormula.and F G).eval 0 ihG
          (fun x => by simp [ReadOnceMultFormula.eval, hc, he, splitFinEquiv])
          (by simp [ReadOnceMultFormula.andSize]; omega)
  | xor F G ihF ihG =>
    rcases ihF with ⟨cF, hF⟩ | ⟨LF, bF, hLF, hF⟩ | ⟨nF1, nF2, eF, LF, PF, hPF, hphiPF, hF⟩
    · -- `F` is constant `cF`
      have hsub : F.numVars + G.numVars - G.numVars = F.numVars := by omega
      let he : (Fin (F.numVars + G.numVars) → F2) ≃ₗ[F2]
          ((Fin G.numVars → F2) × (Fin (F.numVars + G.numVars - G.numVars) → F2)) :=
        ((splitFinEquiv F.numVars G.numVars).trans (LinearEquiv.prodComm F2 _ _)).trans
          (LinearEquiv.prodCongr (LinearEquiv.refl F2 _) (LinearEquiv.funCongrLeft F2 F2 (finCongr hsub)))
      exact HasReadOnceDecomp.of_equiv_add_dummy he (ReadOnceMultFormula.xor F G).eval cF ihG
        (fun x => by simp [ReadOnceMultFormula.eval, hF, he, splitFinEquiv])
        (by simp [ReadOnceMultFormula.andSize])
    · rcases ihG with ⟨cG, hG⟩ | ⟨LG, bG, hLG, hG⟩ | ⟨nG1, nG2, eG, LG, PG, hPG, hphiPG, hG⟩
      · -- `F` affine, `G` constant
        have hsub : F.numVars + G.numVars - F.numVars = G.numVars := by omega
        let he : (Fin (F.numVars + G.numVars) → F2) ≃ₗ[F2]
            ((Fin F.numVars → F2) × (Fin (F.numVars + G.numVars - F.numVars) → F2)) :=
          (splitFinEquiv F.numVars G.numVars).trans
            (LinearEquiv.prodCongr (LinearEquiv.refl F2 _) (LinearEquiv.funCongrLeft F2 F2 (finCongr hsub)))
        exact HasReadOnceDecomp.of_equiv_add_dummy he (ReadOnceMultFormula.xor F G).eval cG
          (Or.inr (Or.inl ⟨LF, bF, hLF, hF⟩))
          (fun x => by simp [ReadOnceMultFormula.eval, hG, he, splitFinEquiv]; ring)
          (by simp [ReadOnceMultFormula.andSize])
      · -- `F` affine, `G` affine → non-constant affine!
        right; left
        let Ltot : (Fin (F.numVars + G.numVars) → F2) →ₗ[F2] F2 :=
          LF.comp (LinearMap.fst F2 _ _ ∘ₗ (splitFinEquiv F.numVars G.numVars).toLinearMap) +
          LG.comp (LinearMap.snd F2 _ _ ∘ₗ (splitFinEquiv F.numVars G.numVars).toLinearMap)
        have hLtot : Ltot ≠ 0 := by
          intro h0; apply hLF
          refine LinearMap.ext fun u => ?_
          have := LinearMap.congr_fun h0 ((splitFinEquiv F.numVars G.numVars).symm (u, 0))
          simpa [Ltot] using this
        refine ⟨Ltot, bF + bG, hLtot, fun x => ?_⟩
        change F.eval (splitFinEquiv F.numVars G.numVars x).1 +
            G.eval (splitFinEquiv F.numVars G.numVars x).2 =
          (LF (splitFinEquiv F.numVars G.numVars x).1 +
            LG (splitFinEquiv F.numVars G.numVars x).2) + (bF + bG)
        rw [hF, hG]; ring
      · -- `F` affine, `G` pure+affine → pure+affine!
        right; right
        let e' : (Fin (F.numVars + G.numVars) → F2) ≃ₗ[F2]
            ((Fin (F.numVars + nG1) → F2) × (Fin nG2 → F2)) :=
          (((splitFinEquiv F.numVars G.numVars).trans
            ((LinearEquiv.refl F2 _).prodCongr eG)).trans (prodSwapLeftEquiv _ _ _)).trans
            ((mergeFinEquiv F.numVars nG1).prodCongr (LinearEquiv.refl F2 _))
        let L' : (Fin (F.numVars + nG1) → F2) →ₗ[F2] F2 :=
          LF.comp (LinearMap.fst F2 _ _ ∘ₗ (splitFinEquiv F.numVars nG1).toLinearMap) +
          LG.comp (LinearMap.snd F2 _ _ ∘ₗ (splitFinEquiv F.numVars nG1).toLinearMap)
        let P' : (Fin nG2 → F2) → F2 := fun u => bF + PG u
        have hP'_nc : NonConst P' := by
          rcases f2_eq_zero_or_one bF with rfl | rfl
          · simpa [P'] using hPG
          · rcases hPG with ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩
            exact ⟨⟨x1, by simp [P', hx1, f2_add_self]⟩, ⟨x0, by simp [P', hx0]⟩⟩
        have hP'_phi : phiSum P' ≤ 4 * ((ReadOnceMultFormula.xor F G).andSize : ℝ) := by
          have heq : phiSum P' = phiSum PG := by
            rcases f2_eq_zero_or_one bF with rfl | rfl
            · simp [P']
            · exact phiSum_one_add PG
          rw [heq]; simp only [ReadOnceMultFormula.andSize, Nat.cast_add]
          linarith [Nat.cast_nonneg (α := ℝ) F.andSize]
        refine ⟨F.numVars + nG1, nG2, e', L', P', hP'_nc, hP'_phi, fun x => ?_⟩
        have he1 : splitFinEquiv F.numVars nG1 (e' x).1 =
            ((splitFinEquiv F.numVars G.numVars x).1, (eG (splitFinEquiv F.numVars G.numVars x).2).1) := by
          change splitFinEquiv F.numVars nG1 ((splitFinEquiv F.numVars nG1).symm _) = _
          rw [LinearEquiv.apply_symm_apply]; rfl
        have he2 : (e' x).2 = (eG (splitFinEquiv F.numVars G.numVars x).2).2 := rfl
        change F.eval (splitFinEquiv F.numVars G.numVars x).1 +
            G.eval (splitFinEquiv F.numVars G.numVars x).2 =
          (LF (splitFinEquiv F.numVars nG1 (e' x).1).1 +
            LG (splitFinEquiv F.numVars nG1 (e' x).1).2) + (bF + PG (e' x).2)
        rw [hF, hG, he1, he2]; ring
    · rcases ihG with ⟨cG, hG⟩ | ⟨LG, bG, hLG, hG⟩ | ⟨nG1, nG2, eG, LG, PG, hPG, hphiPG, hG⟩
      · -- `F` pure+affine, `G` constant
        have hsub : F.numVars + G.numVars - F.numVars = G.numVars := by omega
        let he : (Fin (F.numVars + G.numVars) → F2) ≃ₗ[F2]
            ((Fin F.numVars → F2) × (Fin (F.numVars + G.numVars - F.numVars) → F2)) :=
          (splitFinEquiv F.numVars G.numVars).trans
            (LinearEquiv.prodCongr (LinearEquiv.refl F2 _) (LinearEquiv.funCongrLeft F2 F2 (finCongr hsub)))
        exact HasReadOnceDecomp.of_equiv_add_dummy he (ReadOnceMultFormula.xor F G).eval cG
          (Or.inr (Or.inr ⟨nF1, nF2, eF, LF, PF, hPF, hphiPF, hF⟩))
          (fun x => by simp [ReadOnceMultFormula.eval, hG, he, splitFinEquiv]; ring)
          (by simp [ReadOnceMultFormula.andSize])
      · -- `F` pure+affine, `G` affine → pure+affine!
        right; right
        let e' : (Fin (F.numVars + G.numVars) → F2) ≃ₗ[F2]
            ((Fin (nF1 + G.numVars) → F2) × (Fin nF2 → F2)) :=
          (((splitFinEquiv F.numVars G.numVars).trans
            (eF.prodCongr (LinearEquiv.refl F2 _))).trans (prodSwapMidEquiv _ _ _)).trans
            ((mergeFinEquiv nF1 G.numVars).prodCongr (LinearEquiv.refl F2 _))
        let L' : (Fin (nF1 + G.numVars) → F2) →ₗ[F2] F2 :=
          LF.comp (LinearMap.fst F2 _ _ ∘ₗ (splitFinEquiv nF1 G.numVars).toLinearMap) +
          LG.comp (LinearMap.snd F2 _ _ ∘ₗ (splitFinEquiv nF1 G.numVars).toLinearMap)
        let P' : (Fin nF2 → F2) → F2 := fun u => bG + PF u
        have hP'_nc : NonConst P' := by
          rcases f2_eq_zero_or_one bG with rfl | rfl
          · simpa [P'] using hPF
          · rcases hPF with ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩
            exact ⟨⟨x1, by simp [P', hx1, f2_add_self]⟩, ⟨x0, by simp [P', hx0]⟩⟩
        have hP'_phi : phiSum P' ≤ 4 * ((ReadOnceMultFormula.xor F G).andSize : ℝ) := by
          have heq : phiSum P' = phiSum PF := by
            rcases f2_eq_zero_or_one bG with rfl | rfl
            · simp [P']
            · exact phiSum_one_add PF
          rw [heq]; simp only [ReadOnceMultFormula.andSize, Nat.cast_add]
          linarith [Nat.cast_nonneg (α := ℝ) G.andSize]
        refine ⟨nF1 + G.numVars, nF2, e', L', P', hP'_nc, hP'_phi, fun x => ?_⟩
        have he1 : splitFinEquiv nF1 G.numVars (e' x).1 =
            ((eF (splitFinEquiv F.numVars G.numVars x).1).1, (splitFinEquiv F.numVars G.numVars x).2) := by
          change splitFinEquiv nF1 G.numVars ((splitFinEquiv nF1 G.numVars).symm _) = _
          rw [LinearEquiv.apply_symm_apply]; rfl
        have he2 : (e' x).2 = (eF (splitFinEquiv F.numVars G.numVars x).1).2 := rfl
        change F.eval (splitFinEquiv F.numVars G.numVars x).1 +
            G.eval (splitFinEquiv F.numVars G.numVars x).2 =
          (LF (splitFinEquiv nF1 G.numVars (e' x).1).1 +
            LG (splitFinEquiv nF1 G.numVars (e' x).1).2) + (bG + PF (e' x).2)
        rw [hF, hG, he1, he2]; ring
      · -- Both `F` and `G` are pure+affine → apply Lemma 1.3(2) (`phiSum_xorProd_le`)!
        right; right
        let e' : (Fin (F.numVars + G.numVars) → F2) ≃ₗ[F2]
            ((Fin (nF1 + nG1) → F2) × (Fin (nF2 + nG2) → F2)) :=
          (((splitFinEquiv F.numVars G.numVars).trans
            (eF.prodCongr eG)).trans (prodShuffleEquiv _ _ _ _)).trans
            ((mergeFinEquiv nF1 nG1).prodCongr (mergeFinEquiv nF2 nG2))
        let L' : (Fin (nF1 + nG1) → F2) →ₗ[F2] F2 :=
          LF.comp (LinearMap.fst F2 _ _ ∘ₗ (splitFinEquiv nF1 nG1).toLinearMap) +
          LG.comp (LinearMap.snd F2 _ _ ∘ₗ (splitFinEquiv nF1 nG1).toLinearMap)
        let P' : (Fin (nF2 + nG2) → F2) → F2 :=
          fun w => xorProd PF PG (splitFinEquiv nF2 nG2 w)
        have hP'_nc : NonConst P' := by
          rcases nonConst_xorProd hPF hPG with ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩⟩
          exact ⟨⟨(splitFinEquiv nF2 nG2).symm p0, by simp [P', hp0]⟩,
                 ⟨(splitFinEquiv nF2 nG2).symm p1, by simp [P', hp1]⟩⟩
        have hP'_phi : phiSum P' ≤ 4 * ((ReadOnceMultFormula.xor F G).andSize : ℝ) := by
          have h1 : phiSum P' = phiSum (xorProd PF PG) :=
            phiSum_comp_equiv (splitFinEquiv nF2 nG2) (xorProd PF PG)
          rw [h1]
          have h2 := phiSum_xorProd_le hPF hPG
          simp only [ReadOnceMultFormula.andSize, Nat.cast_add]
          linarith
        refine ⟨nF1 + nG1, nF2 + nG2, e', L', P', hP'_nc, hP'_phi, fun x => ?_⟩
        have he1 : splitFinEquiv nF1 nG1 (e' x).1 =
            ((eF (splitFinEquiv F.numVars G.numVars x).1).1,
             (eG (splitFinEquiv F.numVars G.numVars x).2).1) := by
          change splitFinEquiv nF1 nG1 ((splitFinEquiv nF1 nG1).symm _) = _
          rw [LinearEquiv.apply_symm_apply]; rfl
        have he2 : splitFinEquiv nF2 nG2 (e' x).2 =
            ((eF (splitFinEquiv F.numVars G.numVars x).1).2,
             (eG (splitFinEquiv F.numVars G.numVars x).2).2) := by
          change splitFinEquiv nF2 nG2 ((splitFinEquiv nF2 nG2).symm _) = _
          rw [LinearEquiv.apply_symm_apply]; rfl
        change F.eval (splitFinEquiv F.numVars G.numVars x).1 +
            G.eval (splitFinEquiv F.numVars G.numVars x).2 =
          (LF (splitFinEquiv nF1 nG1 (e' x).1).1 +
            LG (splitFinEquiv nF1 nG1 (e' x).1).2) +
          (PF (splitFinEquiv nF2 nG2 (e' x).2).1 + PG (splitFinEquiv nF2 nG2 (e' x).2).2)
        rw [hF, hG, he1, he2]; ring

/-- **Wave 2 Agent 2 — Theorem 1 (`readOnce_multiplicative_formula_c_r_upper_bound`):**
For EVERY read-once `{∧, ⊕, 1}` multiplicative formula `F` (constant or non-constant!) and
EVERY integer `r ≥ 2`:

  `(Real.logb 2 (r : ℝ) + 2) * (affDegCodim F.eval r : ℝ) ≤ 4 * (F.andSize : ℝ) + 2`

(i.e. `c_r(F) ≤ (4 * s(F) + 2) / (log₂ r + 2)` — matching Theorem 2 within constant factor `4`!). -/
theorem readOnce_multiplicative_formula_c_r_upper_bound (F : ReadOnceMultFormula)
    {r : ℕ} (hr : 2 ≤ r) :
    (Real.logb 2 (r : ℝ) + 2) * (affDegCodim F.eval r : ℝ) ≤ 4 * (F.andSize : ℝ) + 2 := by
  by_cases hnc : NonConst F.eval
  · have hphi := (readOnce_hasReadOnceDecomp F).nonConst_phiSum_le hnc
    exact le_trans (logb_add_two_mul_affDegCodim_le_phiSum hnc hr) hphi
  · -- Constant formula has `c_r(F) = 0`!
    have hc : ∃ c : F2, ∀ x, F.eval x = c := by
      by_cases h0 : ∃ x, F.eval x = 0
      · refine ⟨0, fun x => ?_⟩
        rcases f2_eq_zero_or_one (F.eval x) with hx | hx
        · exact hx
        · exact absurd ⟨h0, ⟨x, hx⟩⟩ hnc
      · refine ⟨1, fun x => ?_⟩
        rcases f2_eq_zero_or_one (F.eval x) with hx | hx
        · exact absurd ⟨x, hx⟩ h0
        · exact hx
    rcases hc with ⟨c, hc⟩
    have hcr0 : affDegCodim F.eval r = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine affDegCodim_le_of_has ⟨0, ⊤, by rw [finrank_top, add_zero], ?_⟩
      have hfn : (fun w : (⊤ : Submodule F2 (Fin F.numVars → F2)) => F.eval (0 + w.val)) = fun _ => c :=
        funext fun w => hc _
      rw [hfn]
      exact IsSumOfAffineProducts.of_const (r - 1) c
    rw [hcr0, Nat.cast_zero, mul_zero]
    linarith [Nat.cast_nonneg (α := ℝ) F.andSize]

end ReadOnceTheorem1

/-! ## Section 3: Wave 2 Agent 2 Theorem 2 — Explicit `Ω(s / log₂ r)` Lower Bound & Symplectic Subcube Embedding -/

section ReadOnceTheorem2

/-! ### 3A. Parity-Sum Degree Obstruction on `{0, 1}^k` -/

/-- **5-Line Parity-Sum Degree Obstruction:**
Any Boolean function `g : (Fin k → F2) → F2` of `𝔽₂`-degree `d < k` (`IsSumOfAffineProducts d g`)
has ZERO total sum over the `k`-cube `{0, 1}^k`! -/
theorem sum_eq_zero_of_isSumOfAffineProducts_lt {k d : ℕ} (hdk : d < k)
    {g : (Fin k → F2) → F2} (hg : IsSumOfAffineProducts d g) :
    ∑ e : Fin k → F2, g e = 0 := by
  classical
  rcases hg with ⟨N, m, L, c, hm, hEq⟩
  simp_rw [hEq]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  let K : Submodule F2 (Fin k → F2) :=
    (Finset.univ : Finset (Fin (m i))).inf (fun j => LinearMap.ker (L i j))
  have hdim : k ≤ Module.finrank F2 K + m i := by
    have h1 := finrank_finset_inf_ker_add_card_ge (Finset.univ : Finset (Fin (m i))) (L i)
    simpa [K, Module.finrank_pi] using h1
  have hmi_lt : m i < k := lt_of_le_of_lt (hm i) hdk
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    have h0 := congrArg (fun S : Submodule F2 (Fin k → F2) => Module.finrank F2 S) hbot
    rw [finrank_bot] at h0; omega
  obtain ⟨v, hvK, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
  have hex_coord : ∃ t0 : Fin k, v t0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  rcases hex_coord with ⟨t0, ht0⟩
  have hvt0 : v t0 = 1 := (f2_eq_zero_or_one (v t0)).resolve_left ht0
  have hP_inv : ∀ e : Fin k → F2,
      (∏ j : Fin (m i), (L i j (e + v) + c i j)) = ∏ j : Fin (m i), (L i j e + c i j) := by
    intro e
    refine Finset.prod_congr rfl fun j _ => ?_
    have hLv : L i j v = 0 := (mem_finset_inf_ker_iff Finset.univ (L i) v).mp hvK j (Finset.mem_univ j)
    rw [map_add, hLv, add_zero]
  let E0 : Finset (Fin k → F2) := Finset.univ.filter (fun e => e t0 = 0)
  let E1 : Finset (Fin k → F2) := Finset.univ.filter (fun e => e t0 = 1)
  have hdisj : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    exact absurd (e0.symm.trans e1) (by decide)
  have hunion : E0 ∪ E1 = Finset.univ := by
    ext e
    simp only [Finset.mem_union, E0, E1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact f2_eq_zero_or_one (e t0)
  have hE1_eq : ∑ e ∈ E1, (∏ j : Fin (m i), (L i j e + c i j)) =
      ∑ e ∈ E0, (∏ j : Fin (m i), (L i j e + c i j)) := by
    symm
    refine Finset.sum_bij (fun e _ => e + v) ?_ ?_ ?_ ?_
    · intro e he
      have e0 : e t0 = 0 := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e0, hvt0]⟩
    · intro e₁ _ e₂ _ hEq; exact add_right_cancel hEq
    · intro e he
      have e1 : e t0 = 1 := (Finset.mem_filter.mp he).2
      refine ⟨e + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e1, hvt0, f2_add_self]⟩, ?_⟩
      funext idx; simp [add_assoc, f2_add_self]
    · intro e _; exact (hP_inv e).symm
  rw [← hunion, Finset.sum_union hdisj, hE1_eq, f2_add_self]

/-! ### 3B. Bent Quadratics `Q_K`, Read-Once `{∧, ¬}`-Trees `BentTree`, & Pruning -/

/-- Single variable leaf `x₀` as a `ReadOnceMultFormula` (1 var, 0 ANDs). -/
def varFormula : ReadOnceMultFormula := .affine 1 (fun _ => 1) 0

/-- Single product `x₀ * x₁` as a `ReadOnceMultFormula` (2 vars, 1 AND). -/
def pairAndFormula : ReadOnceMultFormula := .and varFormula varFormula

/-- Bent quadratic `Q_{k+1} = ⊕_{j=0}^k u_j v_j` as a `ReadOnceMultFormula` (`2(k+1)` vars, `k+1` ANDs). -/
def bentQuadPos : ℕ → ReadOnceMultFormula
  | 0 => pairAndFormula
  | k + 1 => .xor (bentQuadPos k) pairAndFormula

/-- Bent quadratic `Q_K` (`K ≥ 1` gives `2K` vars, `K` ANDs). -/
def bentQuadFormula (K : ℕ) : ReadOnceMultFormula :=
  if K = 0 then .const 0 else bentQuadPos (K - 1)

lemma bentQuadPos_andSize (k : ℕ) : (bentQuadPos k).andSize = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bentQuadPos, ReadOnceMultFormula.andSize, pairAndFormula, varFormula, ih]

lemma bentQuadFormula_andSize {K : ℕ} (hK : 1 ≤ K) : (bentQuadFormula K).andSize = K := by
  unfold bentQuadFormula
  have h0 : K ≠ 0 := by omega
  rw [if_neg h0, bentQuadPos_andSize]; omega

/-- Standard bent quadratic on `Fin K → F2 × F2`: `Q_K(v) = ∑ r, v_r.1 * v_r.2`. -/
def blockQuad {K : ℕ} (v : Fin K → F2 × F2) : F2 :=
  ∑ r : Fin K, (v r).1 * (v r).2

/-- Alternating symplectic polar form of `blockQuad`: `ω(x, y) = ∑ r, (x_r.1 * y_r.2 + x_r.2 * y_r.1)`. -/
def blockOmega {K : ℕ} (x y : Fin K → F2 × F2) : F2 :=
  ∑ r : Fin K, ((x r).1 * (y r).2 + (x r).2 * (y r).1)

lemma blockQuad_add {K : ℕ} (x y : Fin K → F2 × F2) :
    blockQuad (x + y) = blockQuad x + blockQuad y + blockOmega x y := by
  unfold blockQuad blockOmega
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

lemma blockOmega_self {K : ℕ} (x : Fin K → F2 × F2) :
    blockOmega x x = 0 := by
  unfold blockOmega
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [mul_comm (x r).2 (x r).1, f2_add_self]

lemma blockQuad_finset_sum {ι : Type*} {K : ℕ} (s : Finset ι) (f : ι → (Fin K → F2 × F2))
    (hiso : ∀ p ∈ s, ∀ q ∈ s, blockOmega (f p) (f q) = 0) :
    blockQuad (∑ i ∈ s, f i) = ∑ i ∈ s, blockQuad (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockQuad]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, blockQuad_add]
    have hih := ih (fun p hp q hq => hiso p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq))
    have hom : blockOmega (f a) (∑ i ∈ s, f i) = 0 := by
      unfold blockOmega
      have hlin : ∀ r : Fin K,
          (f a r).1 * ((∑ i ∈ s, f i) r).2 + (f a r).2 * ((∑ i ∈ s, f i) r).1 =
          ∑ i ∈ s, ((f a r).1 * (f i r).2 + (f a r).2 * (f i r).1) := by
        intro r
        have h1 : ((∑ i ∈ s, f i) r).1 = ∑ i ∈ s, (f i r).1 := by
          simp [Finset.sum_apply, Prod.fst_sum]
        have h2 : ((∑ i ∈ s, f i) r).2 = ∑ i ∈ s, (f i r).2 := by
          simp [Finset.sum_apply, Prod.snd_sum]
        rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [hlin]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i hi =>
        hiso a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
    rw [hih, hom, add_zero]

/-- Linear equivalence `(Fin pairAndFormula.numVars → F2) ≃ₗ[F2] (Fin 1 → F2 × F2)`. -/
def pairAndEquiv : (Fin pairAndFormula.numVars → F2) ≃ₗ[F2] (Fin 1 → F2 × F2) where
  toFun x _ := (x ⟨0, by decide⟩, x ⟨1, by decide⟩)
  invFun v j := if j.val = 0 then (v 0).1 else (v 0).2
  left_inv x := by
    funext j
    have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
    rcases hj with h0 | h1
    · simp [h0]; congr 1; ext; exact h0.symm
    · simp [h1]; congr 1; ext; exact h1.symm
  right_inv v := by
    funext r
    have hr : r = 0 := Fin.ext (by omega)
    subst hr; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear equivalence `(Fin (bentQuadPos k).numVars → F2) ≃ₗ[F2] (Fin (k + 1) → F2 × F2)`
identifying `bentQuadPos k` with `blockQuad`. -/
def bentQuadPosEquiv : (k : ℕ) →
    (Fin (bentQuadPos k).numVars → F2) ≃ₗ[F2] (Fin (k + 1) → F2 × F2)
  | 0 => pairAndEquiv
  | k + 1 =>
    let eSplit := splitFinEquiv (bentQuadPos k).numVars pairAndFormula.numVars
    let ePrev := bentQuadPosEquiv k
    let eJoin : ((Fin (k + 1) → F2 × F2) × (Fin 1 → F2 × F2)) ≃ₗ[F2] (Fin (k + 2) → F2 × F2) :=
      { toFun := fun p r => if hr : r.val < k + 1 then p.1 ⟨r.val, hr⟩ else p.2 0
        invFun := fun v => (fun r => v ⟨r.val, by omega⟩, fun _ => v ⟨k + 1, by omega⟩)
        left_inv := fun p => by
          apply Prod.ext
          · funext r; simp [r.isLt]
          · funext r
            have hr : r = 0 := Fin.ext (by omega)
            subst hr; simp
        right_inv := fun v => by
          funext r
          by_cases hr : r.val < k + 1
          · simp [hr]
          · simp only [hr, ↓reduceDIte]
            congr 1; ext; dsimp only; omega
        map_add' := fun _ _ => by
          funext r
          by_cases hr : r.val < k + 1
          · simp [Nat.lt_succ_iff.mp hr]
          · simp [show ¬ r.val ≤ k by omega]
        map_smul' := fun _ _ => by
          funext r
          by_cases hr : r.val < k + 1
          · simp [Nat.lt_succ_iff.mp hr]
          · simp [show ¬ r.val ≤ k by omega] }
    (eSplit.trans (ePrev.prodCongr pairAndEquiv)).trans eJoin

lemma bentQuadPos_eval_eq (k : ℕ) (x : Fin (bentQuadPos k).numVars → F2) :
    (bentQuadPos k).eval x = blockQuad (bentQuadPosEquiv k x) := by
  have hpair_eval : ∀ y : Fin pairAndFormula.numVars → F2,
      pairAndFormula.eval y = blockQuad (pairAndEquiv y) := by
    intro y
    have hL : pairAndFormula.eval y = y ⟨0, by decide⟩ * y ⟨1, by decide⟩ := by
      simp [pairAndFormula, varFormula, ReadOnceMultFormula.eval]
      rfl
    have hR : blockQuad (pairAndEquiv y) = y ⟨0, by decide⟩ * y ⟨1, by decide⟩ := by
      unfold blockQuad pairAndEquiv
      simp
    rw [hL, hR]
  induction k with
  | zero => exact hpair_eval x
  | succ k ih =>
    rcases hp : splitFinEquiv (bentQuadPos k).numVars pairAndFormula.numVars x with ⟨x₁, x₂⟩
    have hsucc_eq : ∀ r : Fin (k + 2), bentQuadPosEquiv (k + 1) x r =
        if hr : r.val < k + 1 then bentQuadPosEquiv k x₁ ⟨r.val, hr⟩
        else pairAndEquiv x₂ 0 := by
      intro r
      have h1 : ∀ (y : Fin ((bentQuadPos k).numVars + pairAndFormula.numVars) → F2),
          splitFinEquiv (bentQuadPos k).numVars pairAndFormula.numVars y = (x₁, x₂) →
          bentQuadPosEquiv (k + 1) y r =
            if hr : r.val < k + 1 then bentQuadPosEquiv k x₁ ⟨r.val, hr⟩ else pairAndEquiv x₂ 0 := by
        intro y hy
        change (if hr : r.val < k + 1 then
          ((bentQuadPosEquiv k).prodCongr pairAndEquiv
            (splitFinEquiv (bentQuadPos k).numVars pairAndFormula.numVars y)).1 ⟨r.val, hr⟩
          else ((bentQuadPosEquiv k).prodCongr pairAndEquiv
            (splitFinEquiv (bentQuadPos k).numVars pairAndFormula.numVars y)).2 0) = _
        rw [hy]; rfl
      exact h1 x hp
    change (bentQuadPos k).eval (splitFinEquiv (bentQuadPos k).numVars pairAndFormula.numVars x).1 +
        pairAndFormula.eval (splitFinEquiv (bentQuadPos k).numVars pairAndFormula.numVars x).2 =
      blockQuad (bentQuadPosEquiv (k + 1) x)
    rw [hp, ih x₁, hpair_eval x₂]
    unfold blockQuad
    conv_rhs => rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsucc_eq r.castSucc]
      simp [r.isLt]
    · rw [hsucc_eq (Fin.last (k + 1))]
      simp

/-- Pure read-once `{∧, ¬}`-tree over disjoint bent quadratic leaves `Q_{K_i}`. -/
inductive BentTree : Type
  | leaf (K : ℕ) : BentTree
  | neg (T : BentTree) : BentTree
  | and (T₁ T₂ : BentTree) : BentTree

namespace BentTree

/-- Convert a `BentTree` into a `ReadOnceMultFormula`. -/
def toFormula : BentTree → ReadOnceMultFormula
  | leaf K => bentQuadFormula K
  | neg T => .neg T.toFormula
  | and T₁ T₂ => .and T₁.toFormula T₂.toFormula

/-- Number of bent quadratic leaf blocks `M`. -/
def numLeaves : BentTree → ℕ
  | leaf _ => 1
  | neg T => T.numLeaves
  | and T₁ T₂ => T₁.numLeaves + T₂.numLeaves

/-- Canonical unique leaf index of `leaf K`. -/
def leaf0 (K : ℕ) : Fin (leaf K).numLeaves := ⟨0, by change 0 < 1; omega⟩

/-- Left-branch leaf index embedding `Fin T₁.numLeaves ↪ Fin (and T₁ T₂).numLeaves`. -/
def leftEmb (T₁ T₂ : BentTree) : Fin T₁.numLeaves ↪ Fin (and T₁ T₂).numLeaves :=
  ⟨fun i => ⟨i.val, by change i.val < T₁.numLeaves + T₂.numLeaves; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this)⟩

/-- Right-branch leaf index embedding `Fin T₂.numLeaves ↪ Fin (and T₁ T₂).numLeaves`. -/
def rightEmb (T₁ T₂ : BentTree) : Fin T₂.numLeaves ↪ Fin (and T₁ T₂).numLeaves :=
  ⟨fun j => ⟨T₁.numLeaves + j.val, by change T₁.numLeaves + j.val < T₁.numLeaves + T₂.numLeaves; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

@[simp] lemma leftEmb_val (T₁ T₂ : BentTree) (i : Fin T₁.numLeaves) :
    (leftEmb T₁ T₂ i).val = i.val := rfl

@[simp] lemma rightEmb_val (T₁ T₂ : BentTree) (j : Fin T₂.numLeaves) :
    (rightEmb T₁ T₂ j).val = T₁.numLeaves + j.val := rfl

/-- Block size `K_i` of leaf `i : Fin T.numLeaves`. -/
def leafSize : (T : BentTree) → Fin T.numLeaves → ℕ
  | leaf K => fun _ => K
  | neg T => T.leafSize
  | and T₁ T₂ => fun i =>
      if hi : i.val < T₁.numLeaves then T₁.leafSize ⟨i.val, hi⟩
      else T₂.leafSize ⟨i.val - T₁.numLeaves, by
        have hiLt := i.isLt; change i.val < T₁.numLeaves + T₂.numLeaves at hiLt; omega⟩

@[simp] lemma leafSize_leftEmb (T₁ T₂ : BentTree) (i : Fin T₁.numLeaves) :
    (and T₁ T₂).leafSize (leftEmb T₁ T₂ i) = T₁.leafSize i := by
  change (if hi : i.val < T₁.numLeaves then T₁.leafSize ⟨i.val, hi⟩ else _) = _
  rw [dif_pos i.isLt]

@[simp] lemma leafSize_rightEmb (T₁ T₂ : BentTree) (j : Fin T₂.numLeaves) :
    (and T₁ T₂).leafSize (rightEmb T₁ T₂ j) = T₂.leafSize j := by
  have hnot : ¬ (T₁.numLeaves + j.val < T₁.numLeaves) := by omega
  change (if hi : T₁.numLeaves + j.val < T₁.numLeaves then _
    else T₂.leafSize ⟨T₁.numLeaves + j.val - T₁.numLeaves, _⟩) = _
  rw [dif_neg hnot]
  exact congrArg T₂.leafSize (Fin.ext (by dsimp only; omega))

/-- Evaluate the pure `{∧, ¬}`-tree on Boolean leaf values `z : Fin T.numLeaves → F2`. -/
def evalBits : (T : BentTree) → (Fin T.numLeaves → F2) → F2
  | leaf K => fun z => z (leaf0 K)
  | neg T => fun z => 1 + T.evalBits z
  | and T₁ T₂ => fun z =>
      T₁.evalBits (fun i => z (leftEmb T₁ T₂ i)) *
      T₂.evalBits (fun j => z (rightEmb T₁ T₂ j))

/-- Block vector space `V = ⨁_{i : Fin M} (Fin (K i) → F2 × F2)`. -/
abbrev BlockSpace (M : ℕ) (K : Fin M → ℕ) := ∀ i : Fin M, Fin (K i) → F2 × F2

/-- Linear equivalence joining two `BlockSpace`s along `and T₁ T₂`. -/
def joinBlockEquiv (T₁ T₂ : BentTree) :
    (BlockSpace T₁.numLeaves T₁.leafSize × BlockSpace T₂.numLeaves T₂.leafSize) ≃ₗ[F2]
      BlockSpace (BentTree.and T₁ T₂).numLeaves (BentTree.and T₁ T₂).leafSize where
  toFun p i :=
    if hi : i.val < T₁.numLeaves then
      cast (congrArg (fun t => Fin t → F2 × F2) (by simp [BentTree.leafSize, hi])) (p.1 ⟨i.val, hi⟩)
    else
      cast (congrArg (fun t => Fin t → F2 × F2) (by simp [BentTree.leafSize, hi]))
        (p.2 ⟨i.val - T₁.numLeaves, by
          have hiLt := i.isLt; change i.val < T₁.numLeaves + T₂.numLeaves at hiLt; omega⟩)
  invFun v :=
    (fun i => cast (congrArg (fun t => Fin t → F2 × F2) (leafSize_leftEmb T₁ T₂ i)) (v (leftEmb T₁ T₂ i)),
     fun j => cast (congrArg (fun t => Fin t → F2 × F2) (leafSize_rightEmb T₁ T₂ j)) (v (rightEmb T₁ T₂ j)))
  left_inv p := by
    apply Prod.ext
    · funext i
      simp only [leftEmb_val, i.isLt, ↓reduceDIte]
      have haux : ∀ (i' : Fin T₁.numLeaves) (heq : i' = i)
          (h1 : (Fin (T₁.leafSize i') → F2 × F2) =
            (Fin ((and T₁ T₂).leafSize (leftEmb T₁ T₂ i)) → F2 × F2))
          (h2 : (Fin ((and T₁ T₂).leafSize (leftEmb T₁ T₂ i)) → F2 × F2) =
            (Fin (T₁.leafSize i) → F2 × F2)),
          cast h2 (cast h1 (p.1 i')) = p.1 i := by
        intro i' heq _ _; subst heq; rw [cast_cast]; rfl
      exact haux _ (Fin.ext rfl) _ _
    · funext j
      have hnot : ¬ (T₁.numLeaves + j.val < T₁.numLeaves) := by omega
      simp only [rightEmb_val, hnot, ↓reduceDIte]
      have haux : ∀ (j' : Fin T₂.numLeaves) (heq : j' = j)
          (h1 : (Fin (T₂.leafSize j') → F2 × F2) =
            (Fin ((and T₁ T₂).leafSize (rightEmb T₁ T₂ j)) → F2 × F2))
          (h2 : (Fin ((and T₁ T₂).leafSize (rightEmb T₁ T₂ j)) → F2 × F2) =
            (Fin (T₂.leafSize j) → F2 × F2)),
          cast h2 (cast h1 (p.2 j')) = p.2 j := by
        intro j' heq _ _; subst heq; rw [cast_cast]; rfl
      exact haux _ (Fin.ext (by simp only [rightEmb_val]; omega)) _ _
  right_inv v := by
    have hcast_back : ∀ (a b : Fin (and T₁ T₂).numLeaves) (hab : a = b) (m : ℕ)
        (h1 : (and T₁ T₂).leafSize a = m) (h2 : m = (and T₁ T₂).leafSize b),
        cast (congrArg (fun t => Fin t → F2 × F2) h2)
          (cast (congrArg (fun t => Fin t → F2 × F2) h1) (v a)) = v b := by
      intro a b hab m h1 h2; subst hab; subst h1; rfl
    funext i
    by_cases hi : i.val < T₁.numLeaves
    · simp only [hi, ↓reduceDIte]
      exact hcast_back (leftEmb T₁ T₂ ⟨i.val, hi⟩) i (Fin.ext rfl) _
        (leafSize_leftEmb T₁ T₂ ⟨i.val, hi⟩) (by simp [BentTree.leafSize, hi])
    · simp only [hi, ↓reduceDIte]
      have hiLt := i.isLt; change i.val < T₁.numLeaves + T₂.numLeaves at hiLt
      exact hcast_back (rightEmb T₁ T₂ ⟨i.val - T₁.numLeaves, by omega⟩) i
        (Fin.ext (by simp only [rightEmb_val]; omega)) _
        (leafSize_rightEmb T₁ T₂ _) (by simp [BentTree.leafSize, hi])
  map_add' p q := by
    have hcast_add : ∀ (n m : ℕ) (h : n = m) (a b : Fin n → F2 × F2),
        cast (congrArg (fun t => Fin t → F2 × F2) h) (a + b) =
        cast (congrArg (fun t => Fin t → F2 × F2) h) a +
        cast (congrArg (fun t => Fin t → F2 × F2) h) b := by intro _ _ h _ _; subst h; rfl
    funext i
    by_cases hi : i.val < T₁.numLeaves
    · simp only [hi, ↓reduceDIte, Pi.add_apply]
      exact hcast_add _ _ (by simp [BentTree.leafSize, hi]) (p.1 ⟨i.val, hi⟩) (q.1 ⟨i.val, hi⟩)
    · simp only [hi, ↓reduceDIte, Pi.add_apply]
      exact hcast_add _ _ (by simp [BentTree.leafSize, hi])
        (p.2 ⟨i.val - T₁.numLeaves, by
          have hiLt := i.isLt; change i.val < T₁.numLeaves + T₂.numLeaves at hiLt; omega⟩)
        (q.2 ⟨i.val - T₁.numLeaves, by
          have hiLt := i.isLt; change i.val < T₁.numLeaves + T₂.numLeaves at hiLt; omega⟩)
  map_smul' c p := by
    have hcast_smul : ∀ (n m : ℕ) (h : n = m) (a : Fin n → F2 × F2),
        cast (congrArg (fun t => Fin t → F2 × F2) h) (c • a) =
        c • cast (congrArg (fun t => Fin t → F2 × F2) h) a := by intro _ _ h _; subst h; rfl
    funext i
    by_cases hi : i.val < T₁.numLeaves
    · simp only [hi, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
      exact hcast_smul _ _ (by simp [BentTree.leafSize, hi]) (p.1 ⟨i.val, hi⟩)
    · simp only [hi, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
      exact hcast_smul _ _ (by simp [BentTree.leafSize, hi])
        (p.2 ⟨i.val - T₁.numLeaves, by
          have hiLt := i.isLt; change i.val < T₁.numLeaves + T₂.numLeaves at hiLt; omega⟩)

/-- Exact linear equivalence `(Fin T.toFormula.numVars → F2) ≃ₗ[F2] BlockSpace T.numLeaves T.leafSize`
whenever every leaf satisfies `1 ≤ T.leafSize i`. -/
def blockEquiv : (T : BentTree) → (∀ i, 1 ≤ T.leafSize i) →
    (Fin T.toFormula.numVars → F2) ≃ₗ[F2] BlockSpace T.numLeaves T.leafSize
  | leaf K, hpos =>
    have hK1 : 1 ≤ K := hpos (leaf0 K)
    have hK0 : K ≠ 0 := by omega
    have hF : (leaf K).toFormula = bentQuadPos (K - 1) := by
      simp [toFormula, bentQuadFormula, hK0]
    let e1 : (Fin (leaf K).toFormula.numVars → F2) ≃ₗ[F2] (Fin (bentQuadPos (K - 1)).numVars → F2) :=
      LinearEquiv.funCongrLeft F2 F2 (finCongr (by rw [hF]))
    let e2 := bentQuadPosEquiv (K - 1)
    let e3 : (Fin (K - 1 + 1) → F2 × F2) ≃ₗ[F2] BlockSpace (leaf K).numLeaves (leaf K).leafSize :=
      { toFun := fun v _ r => v ⟨r.val, by have hr := r.isLt; change r.val < K at hr; omega⟩
        invFun := fun w r => w (leaf0 K) ⟨r.val, by have hr := r.isLt; change r.val < K; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun w => by
          funext i r
          have hi : i = leaf0 K := Fin.ext (by have hiLt := i.isLt; change i.val < 1 at hiLt; change i.val = 0; omega)
          subst hi; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    (e1.trans e2).trans e3
  | neg T, hpos => T.blockEquiv hpos
  | and T₁ T₂, hpos =>
    have h1 : ∀ i, 1 ≤ T₁.leafSize i := fun i => by
      simpa only [leafSize_leftEmb] using hpos (leftEmb T₁ T₂ i)
    have h2 : ∀ j, 1 ≤ T₂.leafSize j := fun j => by
      simpa only [leafSize_rightEmb] using hpos (rightEmb T₁ T₂ j)
    ((splitFinEquiv T₁.toFormula.numVars T₂.toFormula.numVars).trans
      ((T₁.blockEquiv h1).prodCongr (T₂.blockEquiv h2))).trans (joinBlockEquiv T₁ T₂)

lemma eval_eq_evalBits_blockEquiv (T : BentTree) (hpos : ∀ i, 1 ≤ T.leafSize i)
    (x : Fin T.toFormula.numVars → F2) :
    T.toFormula.eval x = T.evalBits (fun i => blockQuad (T.blockEquiv hpos x i)) := by
  induction T with
  | leaf K =>
    have hK1 : 1 ≤ K := hpos (leaf0 K)
    have hK0 : K ≠ 0 := by omega
    have hF : (leaf K).toFormula = bentQuadPos (K - 1) := by
      simp [toFormula, bentQuadFormula, hK0]
    let x' : Fin (bentQuadPos (K - 1)).numVars → F2 :=
      fun r => x (finCongr (congrArg ReadOnceMultFormula.numVars hF.symm) r)
    have hev : (leaf K).toFormula.eval x = (bentQuadPos (K - 1)).eval x' := by
      have haux : ∀ (F₁ F₂ : ReadOnceMultFormula) (h : F₁ = F₂) (y : Fin F₁.numVars → F2),
          F₁.eval y = F₂.eval (fun r => y (finCongr (congrArg ReadOnceMultFormula.numVars h.symm) r)) := by
        intro F₁ F₂ h y; subst h; rfl
      exact haux (leaf K).toFormula (bentQuadPos (K - 1)) hF x
    rw [hev, bentQuadPos_eval_eq (K - 1) x']
    unfold evalBits blockQuad
    refine Finset.sum_bij (fun r _ => ⟨r.val, by change r.val < K; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; exact this))
      (fun r _ => ⟨⟨r.val, by have hr := r.isLt; change r.val < K at hr; omega⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  | neg T ih =>
    exact congrArg (1 + ·) (ih hpos x)
  | and T₁ T₂ ih₁ ih₂ =>
    have h1 : ∀ i, 1 ≤ T₁.leafSize i := fun i => by
      simpa only [leafSize_leftEmb] using hpos (leftEmb T₁ T₂ i)
    have h2 : ∀ j, 1 ≤ T₂.leafSize j := fun j => by
      simpa only [leafSize_rightEmb] using hpos (rightEmb T₁ T₂ j)
    let x₁ := (splitFinEquiv T₁.toFormula.numVars T₂.toFormula.numVars x).1
    let x₂ := (splitFinEquiv T₁.toFormula.numVars T₂.toFormula.numVars x).2
    change T₁.toFormula.eval x₁ * T₂.toFormula.eval x₂ =
      T₁.evalBits (fun i => blockQuad ((and T₁ T₂).blockEquiv hpos x (leftEmb T₁ T₂ i))) *
      T₂.evalBits (fun j => blockQuad ((and T₁ T₂).blockEquiv hpos x (rightEmb T₁ T₂ j)))
    rw [ih₁ h1 x₁, ih₂ h2 x₂]
    have hcast : ∀ (n m : ℕ) (hnm : n = m) (v : Fin n → F2 × F2),
        ∑ r : Fin m, (cast (congrArg (fun t => Fin t → F2 × F2) hnm) v r).1 *
          (cast (congrArg (fun t => Fin t → F2 × F2) hnm) v r).2 =
        ∑ r : Fin n, (v r).1 * (v r).2 := by
      intro n m hnm v; subst hnm; rfl
    congr 1
    · congr 1; funext i
      unfold blockQuad
      have hsub_eq : (and T₁ T₂).blockEquiv hpos x (leftEmb T₁ T₂ i) =
          cast (congrArg (fun t => Fin t → F2 × F2) (leafSize_leftEmb T₁ T₂ i).symm)
            (T₁.blockEquiv h1 x₁ i) := by
        change (if hi : i.val < T₁.numLeaves then
          cast _ (T₁.blockEquiv h1 x₁ ⟨i.val, hi⟩) else _) = _
        rw [dif_pos i.isLt]
      rw [hsub_eq]
      exact (hcast _ _ (leafSize_leftEmb T₁ T₂ i).symm (T₁.blockEquiv h1 x₁ i)).symm
    · congr 1; funext j
      unfold blockQuad
      have hnot : ¬ (T₁.numLeaves + j.val < T₁.numLeaves) := by omega
      have hsub : T₁.numLeaves + j.val - T₁.numLeaves = j.val := by omega
      have hsub_eq : (and T₁ T₂).blockEquiv hpos x (rightEmb T₁ T₂ j) =
          cast (congrArg (fun t => Fin t → F2 × F2) (leafSize_rightEmb T₁ T₂ j).symm)
            (T₂.blockEquiv h2 x₂ j) := by
        change (if hi : T₁.numLeaves + j.val < T₁.numLeaves then _
          else cast _ (T₂.blockEquiv h2 x₂ ⟨T₁.numLeaves + j.val - T₁.numLeaves, _⟩)) = _
        rw [dif_neg hnot]
        have haux : ∀ (j' : Fin T₂.numLeaves) (heq : j' = j)
            (h1' : (Fin (T₂.leafSize j') → F2 × F2) =
              (Fin ((and T₁ T₂).leafSize (rightEmb T₁ T₂ j)) → F2 × F2))
            (h2' : (Fin (T₂.leafSize j) → F2 × F2) =
              (Fin ((and T₁ T₂).leafSize (rightEmb T₁ T₂ j)) → F2 × F2)),
            cast h1' (T₂.blockEquiv h2 x₂ j') = cast h2' (T₂.blockEquiv h2 x₂ j) := by
          intro j' heq _ _; subst heq; rfl
        exact haux _ (Fin.ext hsub) _ _
      rw [hsub_eq]
      exact (hcast _ _ (leafSize_rightEmb T₁ T₂ j).symm (T₂.blockEquiv h2 x₂ j)).symm

/-- Decidable 3-state outcome of pruning a `BentTree`: constant `0`, constant `1`, or alive! -/
inductive PruneVal : Type
  | constZero
  | constOne
  | alive
  deriving DecidableEq

/-- Negation on `PruneVal`. -/
def PruneVal.neg : PruneVal → PruneVal
  | .constZero => .constOne
  | .constOne => .constZero
  | .alive => .alive

/-- Convert a constant bit `c : F2` into `PruneVal`. -/
def PruneVal.ofF2 (c : F2) : PruneVal :=
  if c = 0 then .constZero else .constOne

/-- Prune dead leaves `D` (fixed to constants `b i`) from a `BentTree`:
returns `(.constZero/.constOne, ∅)` if the tree simplifies to constant `0`/`1`, or `(.alive, S')`
with `S' ⊆ Dᶜ` nonempty alive leaves on which the simplified tree has full parity sum `1`! -/
def pruneTree : (T : BentTree) → Finset (Fin T.numLeaves) → (Fin T.numLeaves → F2) →
    PruneVal × Finset (Fin T.numLeaves)
  | leaf K, D, b =>
      if leaf0 K ∈ D then (PruneVal.ofF2 (b (leaf0 K)), ∅) else (.alive, {leaf0 K})
  | neg T, D, b =>
      let res := pruneTree T D b
      (res.1.neg, res.2)
  | and T₁ T₂, D, b =>
      let D₁ : Finset (Fin T₁.numLeaves) := Finset.univ.filter (fun i => leftEmb T₁ T₂ i ∈ D)
      let D₂ : Finset (Fin T₂.numLeaves) := Finset.univ.filter (fun j => rightEmb T₁ T₂ j ∈ D)
      let res₁ := pruneTree T₁ D₁ (fun i => b (leftEmb T₁ T₂ i))
      let res₂ := pruneTree T₂ D₂ (fun j => b (rightEmb T₁ T₂ j))
      match res₁.1, res₂.1 with
      | .constZero, _ => (.constZero, ∅)
      | _, .constZero => (.constZero, ∅)
      | .constOne, o₂ => (o₂, res₂.2.map (rightEmb T₁ T₂))
      | o₁, .constOne => (o₁, res₁.2.map (leftEmb T₁ T₂))
      | .alive, .alive =>
          (.alive, res₁.2.map (leftEmb T₁ T₂) ∪ res₂.2.map (rightEmb T₁ T₂))

/-- Constant evaluation soundness of `pruneTree`: if `pruneTree T D b` returns `.constZero` or
`.constOne`, then `T.evalBits z` equals `0` or `1` for every `z` agreeing with `b` on `D`. -/
lemma pruneTree_evalBits_const (T : BentTree) (D : Finset (Fin T.numLeaves))
    (b : Fin T.numLeaves → F2) :
    ((pruneTree T D b).1 = .constZero → ∀ z, (∀ i ∈ D, z i = b i) → T.evalBits z = 0) ∧
    ((pruneTree T D b).1 = .constOne → ∀ z, (∀ i ∈ D, z i = b i) → T.evalBits z = 1) := by
  induction T with
  | leaf K =>
    dsimp only [pruneTree]
    by_cases h0 : leaf0 K ∈ D
    · rw [if_pos h0]
      dsimp only [PruneVal.ofF2]
      rcases f2_eq_zero_or_one (b (leaf0 K)) with hb | hb
      · rw [hb, if_pos rfl]
        exact ⟨fun _ z hz => by change z (leaf0 K) = 0; rw [hz _ h0, hb], fun h => by simp at h⟩
      · rw [hb, if_neg (by decide)]
        exact ⟨fun h => by simp at h, fun _ z hz => by change z (leaf0 K) = 1; rw [hz _ h0, hb]⟩
    · rw [if_neg h0]
      exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  | neg T ih =>
    rcases ih D b with ⟨hz0, hz1⟩
    dsimp only [pruneTree]
    cases ho : (pruneTree T D b).1 with
    | constZero =>
      exact ⟨fun h => by simp [PruneVal.neg] at h,
        fun _ z hz => by change 1 + T.evalBits z = 1; rw [hz0 ho z hz, add_zero]⟩
    | constOne =>
      exact ⟨fun _ z hz => by change 1 + T.evalBits z = 0; rw [hz1 ho z hz, f2_add_self],
        fun h => by simp [PruneVal.neg] at h⟩
    | alive =>
      exact ⟨fun h => by simp [PruneVal.neg] at h, fun h => by simp [PruneVal.neg] at h⟩
  | and T₁ T₂ ih₁ ih₂ =>
    let D₁ : Finset (Fin T₁.numLeaves) := Finset.univ.filter (fun i => leftEmb T₁ T₂ i ∈ D)
    let D₂ : Finset (Fin T₂.numLeaves) := Finset.univ.filter (fun j => rightEmb T₁ T₂ j ∈ D)
    let b₁ : Fin T₁.numLeaves → F2 := fun i => b (leftEmb T₁ T₂ i)
    let b₂ : Fin T₂.numLeaves → F2 := fun j => b (rightEmb T₁ T₂ j)
    rcases ih₁ D₁ b₁ with ⟨h10, h11⟩
    rcases ih₂ D₂ b₂ with ⟨h20, h21⟩
    dsimp only [pruneTree]
    cases ho₁ : (pruneTree T₁ D₁ b₁).1 <;> cases ho₂ : (pruneTree T₂ D₂ b₂).1
    · exact ⟨fun _ z hz => by
        change T₁.evalBits _ * T₂.evalBits _ = 0
        rw [h10 ho₁ _ (fun i hi => hz _ (Finset.mem_filter.mp hi).2), zero_mul],
        fun h => by simp at h⟩
    · exact ⟨fun _ z hz => by
        change T₁.evalBits _ * T₂.evalBits _ = 0
        rw [h10 ho₁ _ (fun i hi => hz _ (Finset.mem_filter.mp hi).2), zero_mul],
        fun h => by simp at h⟩
    · exact ⟨fun _ z hz => by
        change T₁.evalBits _ * T₂.evalBits _ = 0
        rw [h10 ho₁ _ (fun i hi => hz _ (Finset.mem_filter.mp hi).2), zero_mul],
        fun h => by simp at h⟩
    · exact ⟨fun _ z hz => by
        change T₁.evalBits _ * T₂.evalBits _ = 0
        rw [h20 ho₂ _ (fun j hj => hz _ (Finset.mem_filter.mp hj).2), mul_zero],
        fun h => by simp at h⟩
    · exact ⟨fun h => by simp at h, fun _ z hz => by
        change T₁.evalBits _ * T₂.evalBits _ = 1
        rw [h11 ho₁ _ (fun i hi => hz _ (Finset.mem_filter.mp hi).2),
            h21 ho₂ _ (fun j hj => hz _ (Finset.mem_filter.mp hj).2), mul_one]⟩
    · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    · exact ⟨fun _ z hz => by
        change T₁.evalBits _ * T₂.evalBits _ = 0
        rw [h20 ho₂ _ (fun j hj => hz _ (Finset.mem_filter.mp hj).2), mul_zero],
        fun h => by simp at h⟩
    · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    · exact ⟨fun h => by simp at h, fun h => by simp at h⟩

/-- `T.evalBits z` depends ONLY on coordinates in `D` (where `z` equals `b`) and in `(pruneTree T D b).2`! -/
lemma pruneTree_evalBits_congr (T : BentTree) (D : Finset (Fin T.numLeaves))
    (b : Fin T.numLeaves → F2) {z₁ z₂ : Fin T.numLeaves → F2}
    (hD₁ : ∀ i ∈ D, z₁ i = b i) (hD₂ : ∀ i ∈ D, z₂ i = b i)
    (hS : ∀ i ∈ (pruneTree T D b).2, z₁ i = z₂ i) :
    T.evalBits z₁ = T.evalBits z₂ := by
  induction T with
  | leaf K =>
    dsimp only [pruneTree] at hS
    by_cases h0 : leaf0 K ∈ D
    · change z₁ (leaf0 K) = z₂ (leaf0 K); rw [hD₁ _ h0, hD₂ _ h0]
    · rw [if_neg h0] at hS
      exact hS (leaf0 K) (Finset.mem_singleton_self _)
  | neg T ih =>
    change 1 + T.evalBits z₁ = 1 + T.evalBits z₂
    rw [ih D b hD₁ hD₂ hS]
  | and T₁ T₂ ih₁ ih₂ =>
    let D₁ : Finset (Fin T₁.numLeaves) := Finset.univ.filter (fun i => leftEmb T₁ T₂ i ∈ D)
    let D₂ : Finset (Fin T₂.numLeaves) := Finset.univ.filter (fun j => rightEmb T₁ T₂ j ∈ D)
    let b₁ : Fin T₁.numLeaves → F2 := fun i => b (leftEmb T₁ T₂ i)
    let b₂ : Fin T₂.numLeaves → F2 := fun j => b (rightEmb T₁ T₂ j)
    have hD₁_1 : ∀ i ∈ D₁, z₁ (leftEmb T₁ T₂ i) = b₁ i := fun i hi => hD₁ _ (Finset.mem_filter.mp hi).2
    have hD₁_2 : ∀ i ∈ D₁, z₂ (leftEmb T₁ T₂ i) = b₁ i := fun i hi => hD₂ _ (Finset.mem_filter.mp hi).2
    have hD₂_1 : ∀ j ∈ D₂, z₁ (rightEmb T₁ T₂ j) = b₂ j := fun j hj => hD₁ _ (Finset.mem_filter.mp hj).2
    have hD₂_2 : ∀ j ∈ D₂, z₂ (rightEmb T₁ T₂ j) = b₂ j := fun j hj => hD₂ _ (Finset.mem_filter.mp hj).2
    rcases pruneTree_evalBits_const T₁ D₁ b₁ with ⟨h10, h11⟩
    rcases pruneTree_evalBits_const T₂ D₂ b₂ with ⟨h20, h21⟩
    dsimp only [pruneTree] at hS
    change T₁.evalBits _ * T₂.evalBits _ = T₁.evalBits _ * T₂.evalBits _
    cases ho₁ : (pruneTree T₁ D₁ b₁).1 <;> cases ho₂ : (pruneTree T₂ D₂ b₂).1
    · rw [h10 ho₁ _ hD₁_1, h10 ho₁ _ hD₁_2, zero_mul, zero_mul]
    · rw [h10 ho₁ _ hD₁_1, h10 ho₁ _ hD₁_2, zero_mul, zero_mul]
    · rw [h10 ho₁ _ hD₁_1, h10 ho₁ _ hD₁_2, zero_mul, zero_mul]
    · rw [h20 ho₂ _ hD₂_1, h20 ho₂ _ hD₂_2, mul_zero, mul_zero]
    · rw [h11 ho₁ _ hD₁_1, h11 ho₁ _ hD₁_2, h21 ho₂ _ hD₂_1, h21 ho₂ _ hD₂_2]
    · rw [h11 ho₁ _ hD₁_1, h11 ho₁ _ hD₁_2, one_mul, one_mul]
      rw [ho₁, ho₂] at hS
      exact ih₂ D₂ b₂ hD₂_1 hD₂_2 (fun j hj => hS _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩))
    · rw [h20 ho₂ _ hD₂_1, h20 ho₂ _ hD₂_2, mul_zero, mul_zero]
    · rw [h21 ho₂ _ hD₂_1, h21 ho₂ _ hD₂_2, mul_one, mul_one]
      rw [ho₁, ho₂] at hS
      exact ih₁ D₁ b₁ hD₁_1 hD₁_2 (fun i hi => hS _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
    · rw [ho₁, ho₂] at hS
      have h1 := ih₁ D₁ b₁ hD₁_1 hD₁_2 (fun i hi =>
        hS _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)))
      have h2 := ih₂ D₂ b₂ hD₂_1 hD₂_2 (fun j hj =>
        hS _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩)))
      rw [h1, h2]

/-- Master Pruning Theorem: for ANY `BentTree` `T`, dead set `D`, and dead values `b`:
1. `S' ⊆ Dᶜ` (every alive leaf lies outside `D`),
2. If `o = .constZero` (resp. `.constOne`), then `T.evalBits z = 0` (resp. `1`) whenever `z = b` on `D`,
3. If `o = .alive`, then `S'.Nonempty`, and for EVERY bijection `eS : Fin S'.card ≃ S'`,
   every shift `sh : Fin T.numLeaves → F2`, and every family `z : (Fin S'.card → F2) → (Fin T.numLeaves → F2)`
   satisfying `z e i = b i` on `i ∈ D` and `z e i = sh i + e (eS.symm ⟨i, hi⟩)` on `i ∈ S'`,
   we have **`∑ e : Fin S'.card → F2, T.evalBits (z e) = 1`**! -/
theorem pruneTree_spec (T : BentTree) (D : Finset (Fin T.numLeaves)) (b : Fin T.numLeaves → F2) :
    let res := pruneTree T D b
    (∀ i ∈ res.2, i ∉ D) ∧
    (res.1 = .alive → res.2.Nonempty ∧
      ∀ (eS : Fin res.2.card ≃ res.2) (sh : Fin T.numLeaves → F2)
        (z : (Fin res.2.card → F2) → Fin T.numLeaves → F2),
        (∀ e i, i ∈ D → z e i = b i) →
        (∀ e i (hi : i ∈ res.2), z e i = sh i + e (eS.symm ⟨i, hi⟩)) →
        ∑ e : Fin res.2.card → F2, T.evalBits (z e) = 1) := by
  classical
  induction T with
  | leaf K =>
    dsimp only [pruneTree]
    by_cases h0 : leaf0 K ∈ D
    · rw [if_pos h0]
      refine ⟨fun i hi => by simp at hi, fun h => ?_⟩
      dsimp only [PruneVal.ofF2] at h
      by_cases hb0 : b (leaf0 K) = 0 <;> simp [hb0] at h
    · rw [if_neg h0]
      refine ⟨fun i hi => by have := Finset.mem_singleton.mp hi; subst this; exact h0,
        fun _ => ⟨⟨leaf0 K, Finset.mem_singleton_self _⟩, fun eS sh z _ hS => ?_⟩⟩
      have hcard : ({leaf0 K} : Finset (Fin (leaf K).numLeaves)).card = 1 := Finset.card_singleton _
      let i0 : Fin ({leaf0 K} : Finset (Fin (leaf K).numLeaves)).card :=
        eS.symm ⟨leaf0 K, Finset.mem_singleton_self _⟩
      have hEq : ∀ e : Fin ({leaf0 K} : Finset (Fin (leaf K).numLeaves)).card → F2,
          (leaf K).evalBits (z e) = sh (leaf0 K) + e i0 :=
        fun e => hS e (leaf0 K) (Finset.mem_singleton_self _)
      simp_rw [hEq]
      let eqv : (Fin ({leaf0 K} : Finset (Fin (leaf K).numLeaves)).card → F2) ≃ F2 :=
        { toFun := fun e => e i0
          invFun := fun a _ => a
          left_inv := fun e => by
            funext j
            have hj : j = i0 := Fin.ext (by have := j.isLt; have := i0.isLt; omega)
            rw [hj]
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eqv.symm]
      have hF2 : ∀ g : F2 → F2, (∑ a : F2, g a) = g 0 + g 1 := fun g => by
        have : (Finset.univ : Finset F2) = {0, 1} := by decide
        rw [this, Finset.sum_pair (by decide : (0 : F2) ≠ 1)]
      change ∑ a : F2, (sh (leaf0 K) + a) = 1
      rw [hF2, add_zero, add_comm (sh (leaf0 K)) 1, ← add_assoc, add_comm (sh (leaf0 K)) 1,
        add_assoc, f2_add_self, add_zero]
  | neg T ih =>
    rcases ih D b with ⟨hsub, halive⟩
    dsimp only [pruneTree]
    refine ⟨hsub, fun hnone => ?_⟩
    have hTnone : (pruneTree T D b).1 = .alive := by
      cases ho : (pruneTree T D b).1 with
      | constZero => rw [ho] at hnone; simp [PruneVal.neg] at hnone
      | constOne => rw [ho] at hnone; simp [PruneVal.neg] at hnone
      | alive => rfl
    rcases halive hTnone with ⟨hne, hsum⟩
    refine ⟨hne, fun eS sh z hD hS => ?_⟩
    change ∑ e : Fin (pruneTree T D b).2.card → F2, (1 + T.evalBits (z e)) = 1
    rw [Finset.sum_add_distrib, hsum eS sh z hD hS, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one]
    have hpos : 1 ≤ (pruneTree T D b).2.card := Finset.card_pos.mpr hne
    have heven : ((2 ^ (pruneTree T D b).2.card : ℕ) : F2) = 0 := by
      have hpow : 2 ^ (pruneTree T D b).2.card = 2 * 2 ^ ((pruneTree T D b).2.card - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [hpow, Nat.cast_mul]
      have h2 : ((2 : ℕ) : F2) = 0 := rfl
      rw [h2, zero_mul]
    rw [heven, zero_add]
  | and T₁ T₂ ih₁ ih₂ =>
    let D₁ : Finset (Fin T₁.numLeaves) := Finset.univ.filter (fun i => leftEmb T₁ T₂ i ∈ D)
    let D₂ : Finset (Fin T₂.numLeaves) := Finset.univ.filter (fun j => rightEmb T₁ T₂ j ∈ D)
    let b₁ : Fin T₁.numLeaves → F2 := fun i => b (leftEmb T₁ T₂ i)
    let b₂ : Fin T₂.numLeaves → F2 := fun j => b (rightEmb T₁ T₂ j)
    rcases ih₁ D₁ b₁ with ⟨hsub₁, halive₁⟩
    rcases ih₂ D₂ b₂ with ⟨hsub₂, halive₂⟩
    rcases pruneTree_evalBits_const T₁ D₁ b₁ with ⟨_, hconst₁1⟩
    rcases pruneTree_evalBits_const T₂ D₂ b₂ with ⟨_, hconst₂1⟩
    dsimp only [pruneTree]
    cases ho₁ : (pruneTree T₁ D₁ b₁).1 <;> cases ho₂ : (pruneTree T₂ D₂ b₂).1 <;> dsimp only
    -- (.constZero, _):
    · exact ⟨fun _ h => by simp at h, fun h => by simp at h⟩
    · exact ⟨fun _ h => by simp at h, fun h => by simp at h⟩
    · exact ⟨fun _ h => by simp at h, fun h => by simp at h⟩
    -- (.constOne, .constZero):
    · exact ⟨fun _ h => by simp at h, fun h => by simp at h⟩
    -- (.constOne, .constOne):
    · refine ⟨fun i hi => ?_, fun h => by simp at h⟩
      rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
      intro hjD
      exact hsub₂ j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD⟩)
    -- (.constOne, .alive):
    · rcases halive₂ ho₂ with ⟨hne₂, hsum₂⟩
      refine ⟨fun i hi => ?_, fun _ => ⟨hne₂.map, fun eS sh z hD hS => ?_⟩⟩
      · rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
        intro hjD
        exact hsub₂ j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD⟩)
      · have hcard : ((pruneTree T₂ D₂ b₂).2.map (rightEmb T₁ T₂)).card =
            (pruneTree T₂ D₂ b₂).2.card := Finset.card_map _
        let eS₂ : Fin (pruneTree T₂ D₂ b₂).2.card ≃ (pruneTree T₂ D₂ b₂).2 :=
          (finCongr hcard.symm).trans (eS.trans
            { toFun := fun ⟨i, hi⟩ =>
                let j := (Finset.mem_map.mp hi).choose
                ⟨j, (Finset.mem_map.mp hi).choose_spec.1⟩
              invFun := fun ⟨j, hj⟩ => ⟨rightEmb T₁ T₂ j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
              left_inv := fun ⟨i, hi⟩ => Subtype.ext (Finset.mem_map.mp hi).choose_spec.2
              right_inv := fun ⟨j, hj⟩ => by
                apply Subtype.ext
                exact (rightEmb T₁ T₂).injective
                  (Finset.mem_map.mp (Finset.mem_map.mpr ⟨j, hj, rfl⟩)).choose_spec.2 })
        let eDom : (Fin ((pruneTree T₂ D₂ b₂).2.map (rightEmb T₁ T₂)).card → F2) ≃
            (Fin (pruneTree T₂ D₂ b₂).2.card → F2) :=
          Equiv.arrowCongr (finCongr hcard) (Equiv.refl F2)
        have hstep : ∀ e : Fin ((pruneTree T₂ D₂ b₂).2.map (rightEmb T₁ T₂)).card → F2,
            (and T₁ T₂).evalBits (z e) = T₂.evalBits (fun j => z e (rightEmb T₁ T₂ j)) := by
          intro e
          change T₁.evalBits _ * T₂.evalBits _ = _
          rw [hconst₁1 ho₁ _ (fun i hi => hD e _ (Finset.mem_filter.mp hi).2), one_mul]
        simp_rw [hstep]
        rw [← Equiv.sum_comp eDom.symm]
        exact hsum₂ eS₂ (fun j => sh (rightEmb T₁ T₂ j))
          (fun e₂ j => z (eDom.symm e₂) (rightEmb T₁ T₂ j))
          (fun e₂ j hj => hD _ _ (Finset.mem_filter.mp hj).2)
          (fun e₂ j hj => by
            have hmem : rightEmb T₁ T₂ j ∈ (pruneTree T₂ D₂ b₂).2.map (rightEmb T₁ T₂) :=
              Finset.mem_map.mpr ⟨j, hj, rfl⟩
            rw [hS (eDom.symm e₂) (rightEmb T₁ T₂ j) hmem]
            rfl)
    -- (.alive, .constZero):
    · exact ⟨fun _ h => by simp at h, fun h => by simp at h⟩
    -- (.alive, .constOne):
    · rcases halive₁ ho₁ with ⟨hne₁, hsum₁⟩
      refine ⟨fun i hi => ?_, fun _ => ⟨hne₁.map, fun eS sh z hD hS => ?_⟩⟩
      · rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
        intro hjD
        exact hsub₁ j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD⟩)
      · have hcard : ((pruneTree T₁ D₁ b₁).2.map (leftEmb T₁ T₂)).card =
            (pruneTree T₁ D₁ b₁).2.card := Finset.card_map _
        let eS₁ : Fin (pruneTree T₁ D₁ b₁).2.card ≃ (pruneTree T₁ D₁ b₁).2 :=
          (finCongr hcard.symm).trans (eS.trans
            { toFun := fun ⟨i, hi⟩ =>
                let j := (Finset.mem_map.mp hi).choose
                ⟨j, (Finset.mem_map.mp hi).choose_spec.1⟩
              invFun := fun ⟨j, hj⟩ => ⟨leftEmb T₁ T₂ j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
              left_inv := fun ⟨i, hi⟩ => Subtype.ext (Finset.mem_map.mp hi).choose_spec.2
              right_inv := fun ⟨j, hj⟩ => by
                apply Subtype.ext
                exact (leftEmb T₁ T₂).injective
                  (Finset.mem_map.mp (Finset.mem_map.mpr ⟨j, hj, rfl⟩)).choose_spec.2 })
        let eDom : (Fin ((pruneTree T₁ D₁ b₁).2.map (leftEmb T₁ T₂)).card → F2) ≃
            (Fin (pruneTree T₁ D₁ b₁).2.card → F2) :=
          Equiv.arrowCongr (finCongr hcard) (Equiv.refl F2)
        have hstep : ∀ e : Fin ((pruneTree T₁ D₁ b₁).2.map (leftEmb T₁ T₂)).card → F2,
            (and T₁ T₂).evalBits (z e) = T₁.evalBits (fun i => z e (leftEmb T₁ T₂ i)) := by
          intro e
          change T₁.evalBits _ * T₂.evalBits _ = _
          rw [hconst₂1 ho₂ _ (fun j hj => hD e _ (Finset.mem_filter.mp hj).2), mul_one]
        simp_rw [hstep]
        rw [← Equiv.sum_comp eDom.symm]
        exact hsum₁ eS₁ (fun i => sh (leftEmb T₁ T₂ i))
          (fun e₁ i => z (eDom.symm e₁) (leftEmb T₁ T₂ i))
          (fun e₁ i hi => hD _ _ (Finset.mem_filter.mp hi).2)
          (fun e₁ i hi => by
            have hmem : leftEmb T₁ T₂ i ∈ (pruneTree T₁ D₁ b₁).2.map (leftEmb T₁ T₂) :=
              Finset.mem_map.mpr ⟨i, hi, rfl⟩
            rw [hS (eDom.symm e₁) (leftEmb T₁ T₂ i) hmem]
            rfl)
    -- (.alive, .alive): disjoint product of alive leaves `S₁ ⊔ S₂`!
    · rcases halive₁ ho₁ with ⟨hne₁, hsum₁⟩
      rcases halive₂ ho₂ with ⟨hne₂, hsum₂⟩
      set S₁ := (pruneTree T₁ D₁ b₁).2
      set S₂ := (pruneTree T₂ D₂ b₂).2
      set S₁' := S₁.map (leftEmb T₁ T₂)
      set S₂' := S₂.map (rightEmb T₁ T₂)
      have hdisj : Disjoint S₁' S₂' := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hx₂ with ⟨j, _, hEq⟩
        have hv := congrArg Fin.val hEq
        simp only [leftEmb_val, rightEmb_val] at hv
        omega
      have hcard_union : (S₁' ∪ S₂').card = S₁.card + S₂.card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      refine ⟨fun i hi => ?_, fun _ => ⟨(hne₁.map (f := leftEmb T₁ T₂)).mono Finset.subset_union_left,
        fun eS sh z hD hS => ?_⟩⟩
      · rcases Finset.mem_union.mp hi with hi₁ | hi₂
        · rcases Finset.mem_map.mp hi₁ with ⟨j, hj, rfl⟩
          intro hjD; exact hsub₁ j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD⟩)
        · rcases Finset.mem_map.mp hi₂ with ⟨j, hj, rfl⟩
          intro hjD; exact hsub₂ j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD⟩)
      · -- Split `e : Fin (S₁' ∪ S₂').card → F2` into `(e₁ : Fin S₁.card → F2, e₂ : Fin S₂.card → F2)`!
        let eS₁ : Fin S₁.card ≃ S₁ := S₁.equivFin.symm
        let eS₂ : Fin S₂.card ≃ S₂ := S₂.equivFin.symm
        let eIdx : Fin (S₁.card + S₂.card) ≃ ↥(S₁' ∪ S₂') :=
          { toFun := fun k =>
              if hk : k.val < S₁.card then
                let i := eS₁ ⟨k.val, hk⟩
                ⟨leftEmb T₁ T₂ i.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)⟩
              else
                let j := eS₂ ⟨k.val - S₁.card, by omega⟩
                ⟨rightEmb T₁ T₂ j.1, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩
            invFun := fun ⟨x, hx⟩ =>
              if hx1 : x ∈ S₁' then
                let i := (Finset.mem_map.mp hx1).choose
                let hi := (Finset.mem_map.mp hx1).choose_spec.1
                ⟨(eS₁.symm ⟨i, hi⟩).val, by omega⟩
              else
                have hx2 : x ∈ S₂' := (Finset.mem_union.mp hx).resolve_left hx1
                let j := (Finset.mem_map.mp hx2).choose
                let hj := (Finset.mem_map.mp hx2).choose_spec.1
                ⟨S₁.card + (eS₂.symm ⟨j, hj⟩).val, by omega⟩
            left_inv := fun k => by
              by_cases hk : k.val < S₁.card
              · simp only [hk, ↓reduceDIte]
                have hm1 : leftEmb T₁ T₂ (eS₁ ⟨k.val, hk⟩).1 ∈ S₁' :=
                  Finset.mem_map.mpr ⟨_, (eS₁ ⟨k.val, hk⟩).2, rfl⟩
                simp only [hm1, ↓reduceDIte]
                apply Fin.ext; dsimp only
                have hch : (Finset.mem_map.mp hm1).choose = (eS₁ ⟨k.val, hk⟩).1 :=
                  (leftEmb T₁ T₂).injective (Finset.mem_map.mp hm1).choose_spec.2
                have hsub_eq : (⟨(Finset.mem_map.mp hm1).choose, (Finset.mem_map.mp hm1).choose_spec.1⟩ : S₁) =
                    eS₁ ⟨k.val, hk⟩ := Subtype.ext hch
                rw [hsub_eq, eS₁.symm_apply_apply]
              · simp only [hk, ↓reduceDIte]
                have hm2 : rightEmb T₁ T₂ (eS₂ ⟨k.val - S₁.card, by omega⟩).1 ∈ S₂' :=
                  Finset.mem_map.mpr ⟨_, (eS₂ ⟨k.val - S₁.card, by omega⟩).2, rfl⟩
                have hm1 : rightEmb T₁ T₂ (eS₂ ⟨k.val - S₁.card, by omega⟩).1 ∉ S₁' :=
                  fun h => Finset.disjoint_left.mp hdisj h hm2
                simp only [hm1, ↓reduceDIte]
                apply Fin.ext; dsimp only
                have hch : (Finset.mem_map.mp hm2).choose = (eS₂ ⟨k.val - S₁.card, by omega⟩).1 :=
                  (rightEmb T₁ T₂).injective (Finset.mem_map.mp hm2).choose_spec.2
                have hsub_eq : (⟨(Finset.mem_map.mp hm2).choose, (Finset.mem_map.mp hm2).choose_spec.1⟩ : S₂) =
                    eS₂ ⟨k.val - S₁.card, by omega⟩ := Subtype.ext hch
                rw [hsub_eq, eS₂.symm_apply_apply]; dsimp only; omega
            right_inv := fun ⟨x, hx⟩ => by
              by_cases hx1 : x ∈ S₁'
              · simp only [hx1, ↓reduceDIte]
                have hlt : (eS₁.symm ⟨(Finset.mem_map.mp hx1).choose, (Finset.mem_map.mp hx1).choose_spec.1⟩).val < S₁.card :=
                  (eS₁.symm _).isLt
                simp only [hlt, ↓reduceDIte, Fin.eta, eS₁.apply_symm_apply]
                exact Subtype.ext (Finset.mem_map.mp hx1).choose_spec.2
              · simp only [hx1, ↓reduceDIte]
                have hx2 : x ∈ S₂' := (Finset.mem_union.mp hx).resolve_left hx1
                have hnot : ¬ (S₁.card + (eS₂.symm ⟨(Finset.mem_map.mp hx2).choose, (Finset.mem_map.mp hx2).choose_spec.1⟩).val < S₁.card) := by omega
                simp only [hnot, ↓reduceDIte]
                apply Subtype.ext; dsimp only
                have hsub_val : (⟨S₁.card + (eS₂.symm ⟨(Finset.mem_map.mp hx2).choose, (Finset.mem_map.mp hx2).choose_spec.1⟩).val - S₁.card, by omega⟩ : Fin S₂.card) =
                    eS₂.symm ⟨(Finset.mem_map.mp hx2).choose, (Finset.mem_map.mp hx2).choose_spec.1⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hsub_val, eS₂.apply_symm_apply]
                exact (Finset.mem_map.mp hx2).choose_spec.2 }
        let ePerm : Fin (S₁.card + S₂.card) ≃ Fin (S₁' ∪ S₂').card := eIdx.trans eS.symm
        let eSplit : ((Fin S₁.card → F2) × (Fin S₂.card → F2)) ≃ (Fin (S₁' ∪ S₂').card → F2) :=
          ((splitFinEquiv S₁.card S₂.card).toEquiv.symm).trans (Equiv.arrowCongr ePerm (Equiv.refl F2))
        have heSplit_left : ∀ (e₁ : Fin S₁.card → F2) (e₂ : Fin S₂.card → F2) (i : Fin T₁.numLeaves)
            (hi : i ∈ S₁),
            z (eSplit (e₁, e₂)) (leftEmb T₁ T₂ i) =
              sh (leftEmb T₁ T₂ i) + e₁ (eS₁.symm ⟨i, hi⟩) := by
          intro e₁ e₂ i hi
          have hmem : leftEmb T₁ T₂ i ∈ S₁' ∪ S₂' :=
            Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
          rw [hS (eSplit (e₁, e₂)) (leftEmb T₁ T₂ i) hmem]
          congr 1
          have hidx : ePerm.symm (eS.symm ⟨leftEmb T₁ T₂ i, hmem⟩) =
              ⟨(eS₁.symm ⟨i, hi⟩).val, by omega⟩ := by
            simp only [ePerm, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, eIdx]
            have hm1 : leftEmb T₁ T₂ i ∈ S₁' := Finset.mem_map.mpr ⟨i, hi, rfl⟩
            simp only [Equiv.coe_fn_symm_mk, hm1, ↓reduceDIte]
            apply Fin.ext; dsimp only
            have hch : (Finset.mem_map.mp hm1).choose = i :=
              (leftEmb T₁ T₂).injective (Finset.mem_map.mp hm1).choose_spec.2
            have hsub_eq : (⟨(Finset.mem_map.mp hm1).choose, (Finset.mem_map.mp hm1).choose_spec.1⟩ : S₁) =
                ⟨i, hi⟩ := Subtype.ext hch
            rw [hsub_eq]
          change ((splitFinEquiv S₁.card S₂.card).symm (e₁, e₂)) (ePerm.symm (eS.symm ⟨leftEmb T₁ T₂ i, hmem⟩)) = _
          rw [hidx]
          simp [splitFinEquiv, (eS₁.symm ⟨i, hi⟩).isLt]
        have heSplit_right : ∀ (e₁ : Fin S₁.card → F2) (e₂ : Fin S₂.card → F2) (j : Fin T₂.numLeaves)
            (hj : j ∈ S₂),
            z (eSplit (e₁, e₂)) (rightEmb T₁ T₂ j) =
              sh (rightEmb T₁ T₂ j) + e₂ (eS₂.symm ⟨j, hj⟩) := by
          intro e₁ e₂ j hj
          have hmem : rightEmb T₁ T₂ j ∈ S₁' ∪ S₂' :=
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
          rw [hS (eSplit (e₁, e₂)) (rightEmb T₁ T₂ j) hmem]
          congr 1
          have hidx : ePerm.symm (eS.symm ⟨rightEmb T₁ T₂ j, hmem⟩) =
              ⟨S₁.card + (eS₂.symm ⟨j, hj⟩).val, by omega⟩ := by
            simp only [ePerm, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, eIdx]
            have hm2 : rightEmb T₁ T₂ j ∈ S₂' := Finset.mem_map.mpr ⟨j, hj, rfl⟩
            have hm1 : rightEmb T₁ T₂ j ∉ S₁' := fun h => Finset.disjoint_left.mp hdisj h hm2
            simp only [Equiv.coe_fn_symm_mk, hm1, ↓reduceDIte]
            apply Fin.ext; dsimp only
            have hch : (Finset.mem_map.mp hm2).choose = j :=
              (rightEmb T₁ T₂).injective (Finset.mem_map.mp hm2).choose_spec.2
            have hsub_eq : (⟨(Finset.mem_map.mp hm2).choose, (Finset.mem_map.mp hm2).choose_spec.1⟩ : S₂) =
                ⟨j, hj⟩ := Subtype.ext hch
            rw [hsub_eq]
          change ((splitFinEquiv S₁.card S₂.card).symm (e₁, e₂)) (ePerm.symm (eS.symm ⟨rightEmb T₁ T₂ j, hmem⟩)) = _
          rw [hidx]
          have hnot : ¬ (S₁.card + (eS₂.symm ⟨j, hj⟩).val < S₁.card) := by omega
          simp only [splitFinEquiv, LinearEquiv.coe_symm_mk, hnot, ↓reduceDIte]
          exact congrArg e₂ (Fin.ext (by dsimp only; omega))
        -- Independence from the other half via `pruneTree_evalBits_congr`!
        have hT₁_indep : ∀ (e₁ : Fin S₁.card → F2) (e₂ : Fin S₂.card → F2),
            T₁.evalBits (fun i => z (eSplit (e₁, e₂)) (leftEmb T₁ T₂ i)) =
            T₁.evalBits (fun i => z (eSplit (e₁, 0)) (leftEmb T₁ T₂ i)) := fun e₁ e₂ =>
          pruneTree_evalBits_congr T₁ D₁ b₁
            (fun i hi => hD _ _ (Finset.mem_filter.mp hi).2)
            (fun i hi => hD _ _ (Finset.mem_filter.mp hi).2)
            (fun i hi => by rw [heSplit_left e₁ e₂ i hi, heSplit_left e₁ 0 i hi])
        have hT₂_indep : ∀ (e₁ : Fin S₁.card → F2) (e₂ : Fin S₂.card → F2),
            T₂.evalBits (fun j => z (eSplit (e₁, e₂)) (rightEmb T₁ T₂ j)) =
            T₂.evalBits (fun j => z (eSplit (0, e₂)) (rightEmb T₁ T₂ j)) := fun e₁ e₂ =>
          pruneTree_evalBits_congr T₂ D₂ b₂
            (fun j hj => hD _ _ (Finset.mem_filter.mp hj).2)
            (fun j hj => hD _ _ (Finset.mem_filter.mp hj).2)
            (fun j hj => by rw [heSplit_right e₁ e₂ j hj, heSplit_right 0 e₂ j hj])
        rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
        have hprod_sum :
            (∑ e₁ : Fin S₁.card → F2, ∑ e₂ : Fin S₂.card → F2,
              (and T₁ T₂).evalBits (z (eSplit (e₁, e₂)))) =
            (∑ e₁ : Fin S₁.card → F2,
              T₁.evalBits (fun i => z (eSplit (e₁, 0)) (leftEmb T₁ T₂ i))) *
            (∑ e₂ : Fin S₂.card → F2,
              T₂.evalBits (fun j => z (eSplit (0, e₂)) (rightEmb T₁ T₂ j))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₂ _ => ?_
          change T₁.evalBits _ * T₂.evalBits _ = _
          rw [hT₁_indep e₁ e₂, hT₂_indep e₁ e₂]
        rw [hprod_sum]
        have hs1 := hsum₁ eS₁ (fun i => sh (leftEmb T₁ T₂ i))
          (fun e₁ i => z (eSplit (e₁, 0)) (leftEmb T₁ T₂ i))
          (fun e₁ i hi => hD _ _ (Finset.mem_filter.mp hi).2)
          (fun e₁ i hi => heSplit_left e₁ 0 i hi)
        have hs2 := hsum₂ eS₂ (fun j => sh (rightEmb T₁ T₂ j))
          (fun e₂ j => z (eSplit (0, e₂)) (rightEmb T₁ T₂ j))
          (fun e₂ j hj => hD _ _ (Finset.mem_filter.mp hj).2)
          (fun e₂ j hj => heSplit_right 0 e₂ j hj)
        rw [hs1, hs2, mul_one]

end BentTree

/-! ### 3C. Symplectic Subcube Embedding Lemma (Arbitrary Cross-Block Mixing Equations!) -/

section SymplecticEmbedding

variable {M : ℕ} {K : Fin M → ℕ}

/-- Standard dot product on `BlockSpace M K`. -/
def dotV (x y : BentTree.BlockSpace M K) : F2 :=
  ∑ i : Fin M, ∑ r : Fin (K i), ((x i r).1 * (y i r).1 + (x i r).2 * (y i r).2)

lemma dotV_add_left (x₁ x₂ y : BentTree.BlockSpace M K) :
    dotV (x₁ + x₂) y = dotV x₁ y + dotV x₂ y := by
  unfold dotV
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by simp; ring

lemma dotV_add_right (x y₁ y₂ : BentTree.BlockSpace M K) :
    dotV x (y₁ + y₂) = dotV x y₁ + dotV x y₂ := by
  unfold dotV
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by simp; ring

lemma dotV_smul_left (c : F2) (x y : BentTree.BlockSpace M K) :
    dotV (c • x) y = c * dotV x y := by
  unfold dotV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by simp; ring

lemma dotV_smul_right (c : F2) (x y : BentTree.BlockSpace M K) :
    dotV x (c • y) = c * dotV x y := by
  unfold dotV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by simp; ring

lemma dotV_comm (x y : BentTree.BlockSpace M K) : dotV x y = dotV y x := by
  unfold dotV
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

/-- Standard coordinate basis vectors `eFst i r` (`(1, 0)` at `(i, r)`) and `eSnd i r` (`(0, 1)` at `(i, r)`). -/
def eFst (i : Fin M) (r : Fin (K i)) : BentTree.BlockSpace M K :=
  fun j s => if h : j = i then (if h ▸ s = r then (1, 0) else (0, 0)) else (0, 0)

def eSnd (i : Fin M) (r : Fin (K i)) : BentTree.BlockSpace M K :=
  fun j s => if h : j = i then (if h ▸ s = r then (0, 1) else (0, 0)) else (0, 0)

lemma dotV_eFst_right (x : BentTree.BlockSpace M K) (i : Fin M) (r : Fin (K i)) :
    dotV x (eFst i r) = (x i r).1 := by
  unfold dotV eFst
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr; simp [hsr]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro j _ hji
    refine Finset.sum_eq_zero fun s _ => by simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma dotV_eSnd_right (x : BentTree.BlockSpace M K) (i : Fin M) (r : Fin (K i)) :
    dotV x (eSnd i r) = (x i r).2 := by
  unfold dotV eSnd
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr; simp [hsr]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro j _ hji
    refine Finset.sum_eq_zero fun s _ => by simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma blockSpace_expand (x : BentTree.BlockSpace M K) :
    x = ∑ i : Fin M, ∑ r : Fin (K i), ((x i r).1 • eFst i r + (x i r).2 • eSnd i r) := by
  funext i r
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · simp [eFst, eSnd]
    · intro s _ hsr; simp [eFst, eSnd, Ne.symm hsr]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro j _ hji
    refine Finset.sum_eq_zero fun s _ => by simp [eFst, eSnd, Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Orthogonal complement `perp U = {α | ∀ u ∈ U, dotV α u = 0}` in `BlockSpace M K`. -/
def perp (U : Submodule F2 (BentTree.BlockSpace M K)) : Submodule F2 (BentTree.BlockSpace M K) where
  carrier := {α | ∀ u ∈ U, dotV α u = 0}
  add_mem' {a b} ha hb u hu := by rw [dotV_add_left, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := by simp [dotV]
  smul_mem' c {a} ha u hu := by rw [dotV_smul_left, ha u hu, mul_zero]

/-- Support subspace `suppSub D = {x | ∀ i ∉ D, x i = 0}` of blocks `D ⊆ Fin M`. -/
def suppSub (D : Finset (Fin M)) : Submodule F2 (BentTree.BlockSpace M K) where
  carrier := {x | ∀ i ∉ D, x i = 0}
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c {a} ha i hi := by simp [ha i hi]

/-- Coordinate projection `projB D` onto blocks `D ⊆ Fin M`. -/
def projB (D : Finset (Fin M)) :
    BentTree.BlockSpace M K →ₗ[F2] BentTree.BlockSpace M K where
  toFun x i := if i ∈ D then x i else 0
  map_add' _ _ := by funext i; by_cases hi : i ∈ D <;> simp [hi]
  map_smul' _ _ := by funext i; by_cases hi : i ∈ D <;> simp [hi]

/-- Componentwise symplectic swap `swapV`: `(u, v) ↦ (v, u)` on every coordinate pair. -/
def swapV : BentTree.BlockSpace M K ≃ₗ[F2] BentTree.BlockSpace M K where
  toFun x i r := ((x i r).2, (x i r).1)
  invFun x i r := ((x i r).2, (x i r).1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Single-block symplectic operator `J_single i w = projB {i} (swapV w)`. -/
def J_single (i : Fin M) (w : BentTree.BlockSpace M K) : BentTree.BlockSpace M K :=
  projB {i} (swapV w)

lemma dotV_J_single (u w : BentTree.BlockSpace M K) (i : Fin M) :
    dotV u (J_single i w) = blockOmega (u i) (w i) := by
  unfold dotV J_single projB swapV blockOmega
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    refine Finset.sum_eq_zero fun r _ => by simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma sum_J_single_eq_swapV_projB (B : Finset (Fin M)) (w : BentTree.BlockSpace M K) :
    (∑ i ∈ B, J_single i w) = swapV (projB B w) := by
  funext j r
  simp only [Finset.sum_apply, J_single, projB, swapV, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.coe_mk]
  by_cases hj : j ∈ B
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij]
    · intro h; exact absurd hj h
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    simp [hji]

lemma finrank_blockSpace :
    Module.finrank F2 (BentTree.BlockSpace M K) = ∑ i : Fin M, 2 * K i := by
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_pi_fintype]
  have h2 : Module.finrank F2 (F2 × F2) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  simp [h2, mul_comm]

lemma finrank_suppSub (D : Finset (Fin M)) :
    Module.finrank F2 ↥(suppSub (K := K) D) = ∑ i ∈ D, 2 * K i := by
  let e : ↥(suppSub (K := K) D) ≃ₗ[F2] (∀ i : D, Fin (K i.1) → F2 × F2) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun y =>
        ⟨fun i => if hi : i ∈ D then y ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ D
        · simp [hi]
        · simp [hi, hx i hi]
      right_inv := fun y => by funext ⟨i, hi⟩; simp [hi]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  rw [← Finset.sum_coe_sort D (fun i => 2 * K i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_pi_fintype]
  have h2 : Module.finrank F2 (F2 × F2) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  simp [h2, mul_comm]

lemma finrank_add_finrank_perp (U : Submodule F2 (BentTree.BlockSpace M K)) :
    Module.finrank F2 U + Module.finrank F2 ↥(perp U) = Module.finrank F2 (BentTree.BlockSpace M K) := by
  let ev : BentTree.BlockSpace M K →ₗ[F2] (U →ₗ[F2] F2) :=
    { toFun := fun α =>
        { toFun := fun u => dotV α u.1
          map_add' := fun u₁ u₂ => dotV_add_right α u₁.1 u₂.1
          map_smul' := fun c u => by simpa using dotV_smul_right c α u.1 }
      map_add' := fun α₁ α₂ => LinearMap.ext fun u => dotV_add_left α₁ α₂ u.1
      map_smul' := fun c α => LinearMap.ext fun u => by simpa using dotV_smul_left c α u.1 }
  have hker : LinearMap.ker ev = perp U := by
    ext α
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, ev, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply]
    constructor
    · intro h u hu; exact h ⟨u, hu⟩
    · intro h ⟨u, hu⟩; exact h u hu
  have hsurj : Function.Surjective ev := by
    intro ψ
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl U
    let proj := Submodule.projectionOnto U Q hQ
    let φ : BentTree.BlockSpace M K →ₗ[F2] F2 := ψ.comp proj
    refine ⟨fun i r => (φ (eFst i r), φ (eSnd i r)), ?_⟩
    ext ⟨u, hu⟩
    change dotV (fun i r => (φ (eFst i r), φ (eSnd i r))) u = ψ ⟨u, hu⟩
    have hdot_eq : dotV (fun i r => (φ (eFst i r), φ (eSnd i r))) u = φ u := by
      conv_rhs => rw [blockSpace_expand u]
      rw [map_sum]
      unfold dotV
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hdot_eq]
    change ψ (proj u) = ψ ⟨u, hu⟩
    rw [Submodule.projectionOnto_apply_left hQ ⟨u, hu⟩]
  have hr := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hr
  exact hr

lemma perp_perp (U : Submodule F2 (BentTree.BlockSpace M K)) : perp (perp U) = U := by
  have hle : U ≤ perp (perp U) := fun u hu α hα => by rw [dotV_comm]; exact hα u hu
  have h1 := finrank_add_finrank_perp U
  have h2 := finrank_add_finrank_perp (perp U)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

lemma perp_inf (U₁ U₂ : Submodule F2 (BentTree.BlockSpace M K)) :
    perp (U₁ ⊓ U₂) = perp U₁ ⊔ perp U₂ := by
  have h1 : perp (perp U₁ ⊔ perp U₂) = U₁ ⊓ U₂ := by
    ext x
    change (∀ α ∈ perp U₁ ⊔ perp U₂, dotV x α = 0) ↔ x ∈ U₁ ∧ x ∈ U₂
    constructor
    · intro h
      have h1' : x ∈ perp (perp U₁) := fun α hα => h α (Submodule.mem_sup_left hα)
      have h2' : x ∈ perp (perp U₂) := fun α hα => h α (Submodule.mem_sup_right hα)
      rw [perp_perp] at h1' h2'
      exact ⟨h1', h2'⟩
    · rintro ⟨hx1, hx2⟩ α hα
      rcases Submodule.mem_sup.mp hα with ⟨a, ha, b, hb, rfl⟩
      rw [dotV_add_right, dotV_comm x a, dotV_comm x b, ha x hx1, hb x hx2, add_zero]
  rw [← h1, perp_perp]

lemma perp_suppSub (D : Finset (Fin M)) :
    perp (suppSub (K := K) D) = suppSub (K := K) Dᶜ := by
  ext α
  change (∀ u ∈ suppSub (K := K) D, dotV α u = 0) ↔ ∀ i ∉ Dᶜ, α i = 0
  constructor
  · intro h i hi
    have hiD : i ∈ D := by simpa using hi
    funext r
    have hF : eFst (K := K) i r ∈ suppSub (K := K) D := fun j hj => by
      funext s; have hji : j ≠ i := fun h => hj (h ▸ hiD); simp [eFst, hji]
    have hS : eSnd (K := K) i r ∈ suppSub (K := K) D := fun j hj => by
      funext s; have hji : j ≠ i := fun h => hj (h ▸ hiD); simp [eSnd, hji]
    have h1 := h _ hF; rw [dotV_eFst_right] at h1
    have h2 := h _ hS; rw [dotV_eSnd_right] at h2
    exact Prod.ext h1 h2
  · intro h u hu
    unfold dotV
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ D
    · have hα0 : α i = 0 := h i (by simp [hi])
      refine Finset.sum_eq_zero fun r _ => by simp [hα0]
    · have hu0 : u i = 0 := hu i hi
      refine Finset.sum_eq_zero fun r _ => by simp [hu0]

lemma finrank_sup_inf_le {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (A B C : Submodule F2 V) :
    Module.finrank F2 ↥((A ⊔ B) ⊓ C) ≤ Module.finrank F2 ↥(A ⊓ C) + Module.finrank F2 B := by
  set P := (A ⊔ B) ⊓ C
  have hPA : P ⊓ A = A ⊓ C := by
    ext x; simp only [P, Submodule.mem_inf]
    exact ⟨fun ⟨⟨_, hxC⟩, hxA⟩ => ⟨hxA, hxC⟩, fun ⟨hxA, hxC⟩ => ⟨⟨Submodule.mem_sup_left hxA, hxC⟩, hxA⟩⟩
  have hPA_le : P ⊔ A ≤ A ⊔ B := sup_le (inf_le_left) le_sup_left
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P A
  have h2 := Submodule.finrank_mono hPA_le
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hPA] at h1
  omega

lemma finrank_map_le_add_codim {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {U₁ U₂ : Submodule F2 V} (hle : U₁ ≤ U₂) (f : V →ₗ[F2] V) :
    Module.finrank F2 ↥(U₂.map f) ≤
      Module.finrank F2 ↥(U₁.map f) + (Module.finrank F2 U₂ - Module.finrank F2 U₁) := by
  let U₁' : Submodule F2 U₂ := U₁.comap U₂.subtype
  obtain ⟨R', hR'⟩ := Submodule.exists_isCompl U₁'
  let R : Submodule F2 V := R'.map U₂.subtype
  have hU₁'_dim : Module.finrank F2 U₁' = Module.finrank F2 U₁ := by
    have hmap : U₁'.map U₂.subtype = U₁ := Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have hR_dim : Module.finrank F2 R = Module.finrank F2 U₂ - Module.finrank F2 U₁ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U₁' R'
    rw [hR'.sup_eq_top, hR'.inf_eq_bot, finrank_top, finrank_bot, add_zero, hU₁'_dim] at hsum
    have hR'eq : Module.finrank F2 R = Module.finrank F2 R' := Submodule.finrank_map_subtype_eq U₂ R'
    omega
  have hU₂_eq : U₂ = U₁ ⊔ R := by
    apply le_antisymm
    · intro x hx
      have hmem : (⟨x, hx⟩ : U₂) ∈ U₁' ⊔ R' := by rw [hR'.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
      have hx_eq : x = a.val + b.val := (congrArg Subtype.val hab).symm
      rw [hx_eq]
      exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
    · refine sup_le hle ?_
      rintro x ⟨b, _, rfl⟩; exact b.2
  have hmap_sup : U₂.map f = U₁.map f ⊔ R.map f := by
    rw [hU₂_eq, Submodule.map_sup]
  have hsup_le := Submodule.finrank_sup_add_finrank_inf_eq (U₁.map f) (R.map f)
  have hRf_le : Module.finrank F2 ↥(R.map f) ≤ Module.finrank F2 R := by
    have hcomp : R.map f = LinearMap.range (f.comp R.subtype) := by
      ext y; simp [Submodule.mem_map, LinearMap.mem_range]
    rw [hcomp]
    exact LinearMap.finrank_range_le (f.comp R.subtype)
  rw [hmap_sup]; omega

lemma finrank_map_projB_add_perp_inf_suppSub
    (U : Submodule F2 (BentTree.BlockSpace M K)) (B : Finset (Fin M)) :
    Module.finrank F2 ↥(U.map (projB B)) + Module.finrank F2 ↥(perp U ⊓ suppSub (K := K) B) =
      ∑ i ∈ B, 2 * K i := by
  let UB := U.map (projB B)
  have hUB_le : UB ≤ suppSub (K := K) B := by
    rintro _ ⟨u, _, rfl⟩ i hi; simp [projB, hi]
  have hperp_eq : perp UB ⊓ suppSub (K := K) B = perp U ⊓ suppSub (K := K) B := by
    ext α
    simp only [Submodule.mem_inf]
    constructor
    · rintro ⟨hα, hsupp⟩
      refine ⟨fun u hu => ?_, hsupp⟩
      have hdot : dotV α (projB B u) = dotV α u := by
        unfold dotV projB
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ B
        · simp [hi]
        · have hα0 : α i = 0 := hsupp i hi
          simp [hi, hα0]
      rw [← hdot]
      exact hα (projB B u) ⟨u, hu, rfl⟩
    · rintro ⟨hα, hsupp⟩
      refine ⟨?_, hsupp⟩
      rintro _ ⟨u, hu, rfl⟩
      have hdot : dotV α (projB B u) = dotV α u := by
        unfold dotV projB
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ B
        · simp [hi]
        · have hα0 : α i = 0 := hsupp i hi
          simp [hi, hα0]
      rw [hdot]; exact hα u hu
  let ev : ↥(suppSub (K := K) B) →ₗ[F2] (UB →ₗ[F2] F2) :=
    { toFun := fun α =>
        { toFun := fun u => dotV α.1 u.1
          map_add' := fun u₁ u₂ => dotV_add_right α.1 u₁.1 u₂.1
          map_smul' := fun c u => by simpa using dotV_smul_right c α.1 u.1 }
      map_add' := fun α₁ α₂ => LinearMap.ext fun u => dotV_add_left α₁.1 α₂.1 u.1
      map_smul' := fun c α => LinearMap.ext fun u => by simpa using dotV_smul_left c α.1 u.1 }
  have hker_dim : Module.finrank F2 (LinearMap.ker ev) =
      Module.finrank F2 ↥(perp U ⊓ suppSub (K := K) B) := by
    rw [← hperp_eq]
    have hmap : (LinearMap.ker ev).map (suppSub (K := K) B).subtype =
        perp UB ⊓ suppSub (K := K) B := by
      ext α
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.ext_iff, ev, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.zero_apply, Submodule.coe_subtype, Submodule.mem_inf]
      constructor
      · rintro ⟨⟨β, hβsupp⟩, hβker, rfl⟩
        exact ⟨fun u hu => hβker ⟨u, hu⟩, hβsupp⟩
      · rintro ⟨hαperp, hαsupp⟩
        exact ⟨⟨α, hαsupp⟩, fun ⟨u, hu⟩ => hαperp u hu, rfl⟩
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have hsurj : Function.Surjective ev := by
    intro ψ
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl UB
    let proj := Submodule.projectionOnto UB Q hQ
    let φ : BentTree.BlockSpace M K →ₗ[F2] F2 := ψ.comp proj
    let α : BentTree.BlockSpace M K :=
      fun i r => if i ∈ B then (φ (eFst i r), φ (eSnd i r)) else (0, 0)
    have hαsupp : α ∈ suppSub (K := K) B := fun i hi => by funext r; simp [α, hi]
    refine ⟨⟨α, hαsupp⟩, ?_⟩
    ext ⟨u, hu⟩
    change dotV α u = ψ ⟨u, hu⟩
    have hu_supp : u ∈ suppSub (K := K) B := hUB_le hu
    have hdot_eq : dotV α u = φ u := by
      conv_rhs => rw [blockSpace_expand u]
      rw [map_sum]
      unfold dotV
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      by_cases hi : i ∈ B
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp only [α, hi, ↓reduceIte, map_add, map_smul, smul_eq_mul]; ring
      · have hu0 : u i = 0 := hu_supp i hi
        refine Finset.sum_congr rfl fun r _ => by simp [α, hi, hu0]
    rw [hdot_eq]
    change ψ (proj u) = ψ ⟨u, hu⟩
    rw [Submodule.projectionOnto_apply_left hQ ⟨u, hu⟩]
  have hr := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker_dim,
    finrank_suppSub] at hr
  exact hr

/-- **Step 1 (Maximal Dead-Block Decomposition & Rank-Nullity Fiber Identity):**
For ANY subspace `W ≤ BlockSpace M K` with `∀ i, 2 * M ^ 2 < K i`, there exists a dead-block
subset `D : Finset (Fin M)` such that, letting `S := Dᶜ` and `W_S := W ⊓ suppSub S`:
1. `∑ i ∈ D, (K i - 2 * M ^ 2) ≤ finrank V - finrank W`,
2. For EVERY nonempty `B ⊆ S`: `finrank (perp W_S ⊓ suppSub B) < ∑ i ∈ B, (K i - 2 * M ^ 2)`! -/
theorem exists_dead_block_decomposition
    (W : Submodule F2 (BentTree.BlockSpace M K))
    (_hK : ∀ i : Fin M, 2 * M ^ 2 < K i) :
    ∃ D : Finset (Fin M),
      (∑ i ∈ D, (K i - 2 * M ^ 2)) ≤
        Module.finrank F2 (BentTree.BlockSpace M K) - Module.finrank F2 W ∧
      ∀ B : Finset (Fin M), B ⊆ Dᶜ → B.Nonempty →
        Module.finrank F2 ↥(perp (W ⊓ suppSub (K := K) Dᶜ) ⊓ suppSub (K := K) B) <
          ∑ i ∈ B, (K i - 2 * M ^ 2) := by
  classical
  let f : Finset (Fin M) → ℕ := fun D =>
    Module.finrank F2 ↥(perp W ⊓ suppSub (K := K) D)
  let t : Finset (Fin M) → ℕ := fun D => ∑ i ∈ D, (K i - 2 * M ^ 2)
  let valid : Finset (Finset (Fin M)) := Finset.univ.filter (fun D => t D ≤ f D)
  have hvalid_ne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [t]⟩⟩
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image valid Finset.card hvalid_ne
  have hDt : t D ≤ f D := (Finset.mem_filter.mp hDmem).2
  have hfD_le : f D ≤ Module.finrank F2 (BentTree.BlockSpace M K) - Module.finrank F2 W := by
    have h1 : f D ≤ Module.finrank F2 ↥(perp W) := Submodule.finrank_mono inf_le_left
    have h2 := finrank_add_finrank_perp W
    omega
  refine ⟨D, le_trans hDt hfD_le, fun B hBsub hBne => ?_⟩
  have hdisj : Disjoint D B := Finset.disjoint_right.mpr fun i hiB hiD =>
    (Finset.mem_compl.mp (hBsub hiB)) hiD
  have hcard_lt : D.card < (D ∪ B).card := by
    rw [Finset.card_union_of_disjoint hdisj]
    have := Finset.card_pos.mpr hBne
    omega
  have hnot_valid : ¬ (t (D ∪ B) ≤ f (D ∪ B)) := by
    intro hle
    have hmem : D ∪ B ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have := hDmax (D ∪ B) hmem
    omega
  have ht_union : t (D ∪ B) = t D + t B := Finset.sum_union hdisj
  -- Rank-Nullity identity: `finrank (perp W_S ⊓ suppSub B) + f D = f (D ∪ B)`!
  set W_S := W ⊓ suppSub (K := K) Dᶜ
  have hperp_WS : perp W_S = perp W ⊔ suppSub (K := K) D := by
    rw [perp_inf, perp_suppSub, compl_compl]
  let φ : ↥(perp W ⊓ suppSub (K := K) (D ∪ B)) →ₗ[F2] ↥(perp W_S ⊓ suppSub (K := K) B) :=
    { toFun := fun α =>
        ⟨projB B α.1, by
          refine ⟨?_, fun i hi => by simp [projB, hi]⟩
          rw [hperp_WS]
          have hdecomp : projB B α.1 = α.1 + projB D α.1 := by
            funext i
            simp only [projB, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
            by_cases hiB : i ∈ B
            · have hiD : i ∉ D := fun h => Finset.disjoint_left.mp hdisj h hiB
              simp [hiB, hiD]
            · by_cases hiD : i ∈ D
              · simp only [hiB, hiD, ↓reduceIte]
                funext r; apply Prod.ext <;> exact (f2_add_self _).symm
              · have hα0 : α.1 i = 0 := α.2.2 i (by simp [hiB, hiD])
                simp [hiB, hiD, hα0]
          rw [hdecomp]
          exact Submodule.add_mem_sup α.2.1 (fun i hi => by simp [projB, hi])⟩
      map_add' := fun _ _ => by apply Subtype.ext; exact map_add (projB B) _ _
      map_smul' := fun c _ => by apply Subtype.ext; exact map_smul (projB B) c _ }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨β, hβWS, hβB⟩
    rw [hperp_WS] at hβWS
    rcases Submodule.mem_sup.mp hβWS with ⟨α, hαW, δ, hδD, hEq⟩
    have hα_supp : α ∈ suppSub (K := K) (D ∪ B) := by
      intro i hi
      have hiD : i ∉ D := fun h => hi (Finset.mem_union_left B h)
      have hiB : i ∉ B := fun h => hi (Finset.mem_union_right D h)
      have hβ0 : β i = 0 := hβB i hiB
      have hδ0 : δ i = 0 := hδD i hiD
      have hsum : α i + δ i = β i := congrFun hEq i
      rw [hδ0, add_zero, hβ0] at hsum
      exact hsum
    refine ⟨⟨α, hαW, hα_supp⟩, Subtype.ext ?_⟩
    funext i
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, projB]
    by_cases hiB : i ∈ B
    · have hiD : i ∉ D := fun h => Finset.disjoint_left.mp hdisj h hiB
      have hδ0 : δ i = 0 := hδD i hiD
      have hsum : α i + δ i = β i := congrFun hEq i
      rw [hδ0, add_zero] at hsum
      simp [hiB, hsum]
    · simp [hiB, hβB i hiB]
  have hφ_ker : Module.finrank F2 (LinearMap.ker φ) = f D := by
    have hmap : (LinearMap.ker φ).map (perp W ⊓ suppSub (K := K) (D ∪ B)).subtype =
        perp W ⊓ suppSub (K := K) D := by
      ext α
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
      constructor
      · rintro ⟨⟨β, hβW, hβDB⟩, hβker, rfl⟩
        refine ⟨hβW, fun i hiD => ?_⟩
        by_cases hiB : i ∈ B
        · have h0 : projB B β = 0 := congrArg Subtype.val hβker
          have hi0 := congrFun h0 i
          simpa [projB, hiB] using hi0
        · exact hβDB i (by simp [hiD, hiB])
      · rintro ⟨hαW, hαD⟩
        have hαDB : α ∈ suppSub (K := K) (D ∪ B) := fun i hi =>
          hαD i (fun hiD => hi (Finset.mem_union_left B hiD))
        refine ⟨⟨α, hαW, hαDB⟩, Subtype.ext ?_, rfl⟩
        funext i
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, projB]
        split_ifs with hiB
        · exact hαD i (fun hiD => Finset.disjoint_left.mp hdisj hiD hiB)
        · rfl
    rw [← Submodule.finrank_map_subtype_eq (perp W ⊓ suppSub (K := K) (D ∪ B)) φ.ker, hmap]
  have hrφ := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, hφ_ker] at hrφ
  change Module.finrank F2 ↥(perp W_S ⊓ suppSub (K := K) B) + f D = f (D ∪ B) at hrφ
  change Module.finrank F2 ↥(perp W_S ⊓ suppSub (K := K) B) < t B
  omega

/-- **Step 3 (Symplectic Subcube Embedding Lemma — Pure Finite Linear Algebra!):**
Under the fiber rank condition `(★)` on `W_S ≤ suppSub S`, for EVERY nonempty `S' ⊆ S` (`k := S'.card`),
every bijection `eS : Fin k ≃ S'`, and every offset `a : BlockSpace M K`, there exist
`uStar : W_S` and `w : Fin k → W_S` such that, letting `xStar := a + uStar.1`, for EVERY `e : Fin k → F2`
and EVERY `i ∈ S'`:
  `blockQuad ((xStar + ∑ j, e j • (w j).1) i) = blockQuad (xStar i) + e (eS.symm ⟨i, hi⟩)`! -/
theorem symplectic_subcube_embedding
    (W_S : Submodule F2 (BentTree.BlockSpace M K))
    (S' : Finset (Fin M)) (hS'_ne : S'.Nonempty)
    (hstar : ∀ B : Finset (Fin M), B ⊆ S' → B.Nonempty →
      Module.finrank F2 ↥(perp W_S ⊓ suppSub (K := K) B) < ∑ i ∈ B, (K i - 2 * M ^ 2))
    (hK : ∀ i : Fin M, 2 * M ^ 2 < K i)
    (eS : Fin S'.card ≃ S') (a : BentTree.BlockSpace M K) :
    ∃ (uStar : W_S) (w : Fin S'.card → W_S),
      ∀ (e : Fin S'.card → F2) (i : Fin M) (hi : i ∈ S'),
        blockQuad ((a + uStar.1 + ∑ j : Fin S'.card, e j • (w j).1) i) =
          blockQuad ((a + uStar.1) i) + e (eS.symm ⟨i, hi⟩) := by
  classical
  let k := S'.card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr hS'_ne
  have hk_le_M : k ≤ M := le_trans (Finset.card_le_univ S') (by simp)
  have hM_pos : 1 ≤ M := le_trans hk_pos hk_le_M
  -- Inductive sequential selection of `w : Fin j → W_S` (`0 ≤ j ≤ k`) with simultaneous isotropy + linear independence!
  have hseq : ∀ j : ℕ, j ≤ k →
      ∃ w : Fin j → W_S,
        (∀ i ∈ S', ∀ p q : Fin j, blockOmega ((w p).1 i) ((w q).1 i) = 0) ∧
        (∀ c : S' × Fin j → F2,
          (∀ u : W_S, (∑ p : S' × Fin j, c p * blockOmega (u.1 p.1.1) ((w p.2).1 p.1.1)) = 0) →
          c = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun _ _ p => Fin.elim0 p, fun c _ => funext fun ⟨_, p⟩ => Fin.elim0 p⟩
    | succ j ih =>
      intro hj_le
      obtain ⟨wprev, hiso_prev, hind_prev⟩ := ih (Nat.le_of_succ_le hj_le)
      -- Subspace `W_j ≤ W_S` orthogonal to all `J_single i (wprev p)` (`i ∈ S', p < j`)!
      let lam : S' × Fin j → (W_S →ₗ[F2] F2) := fun pair =>
        { toFun := fun u => dotV u.1 (J_single pair.1.1 (wprev pair.2).1)
          map_add' := fun u₁ u₂ => dotV_add_left u₁.1 u₂.1 _
          map_smul' := fun c u => by simpa using dotV_smul_left c u.1 _ }
      let Wj_sub : Submodule F2 W_S :=
        (Finset.univ : Finset (S' × Fin j)).inf (fun pair => LinearMap.ker (lam pair))
      let Wj : Submodule F2 (BentTree.BlockSpace M K) := Wj_sub.map W_S.subtype
      have hWj_le : Wj ≤ W_S := by rintro _ ⟨u, _, rfl⟩; exact u.2
      have hWj_codim : Module.finrank F2 W_S - Module.finrank F2 Wj ≤ k * j := by
        have h1 := finrank_finset_inf_ker_add_card_ge (Finset.univ : Finset (S' × Fin j)) lam
        have h2 : Module.finrank F2 Wj = Module.finrank F2 Wj_sub :=
          Submodule.finrank_map_subtype_eq W_S Wj_sub
        have hcard : (Finset.univ : Finset (S' × Fin j)).card = k * j := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
        rw [hcard] at h1
        change Module.finrank F2 W_S ≤ Module.finrank F2 Wj_sub + k * j at h1
        omega
      -- `U_prev = span {J_single i (wprev p) | i ∈ S', p < j}` inside `BlockSpace M K`, dim `≤ k * j`!
      let spanMap : (S' × Fin j → F2) →ₗ[F2] BentTree.BlockSpace M K :=
        { toFun := fun c => ∑ pair : S' × Fin j, c pair • J_single pair.1.1 (wprev pair.2).1
          map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun a c => by simp [mul_smul, Finset.smul_sum] }
      let Uprev : Submodule F2 (BentTree.BlockSpace M K) := LinearMap.range spanMap
      have hUprev_dim : Module.finrank F2 Uprev ≤ k * j := by
        calc Module.finrank F2 Uprev
            ≤ Module.finrank F2 (S' × Fin j → F2) := LinearMap.finrank_range_le spanMap
          _ = k * j := by rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      -- For each nonempty `B ⊆ S'`, define bad submodule `Bad_B ≤ Wj` where `swapV (projB B w) ∈ perp W_S ⊔ Uprev`!
      let E_sub : Finset (Fin M) → Submodule F2 (BentTree.BlockSpace M K) := fun B =>
        ((perp W_S ⊔ Uprev) ⊓ suppSub (K := K) B).map swapV.toLinearMap
      let Bad_B : Finset (Fin M) → Submodule F2 Wj := fun B =>
        (E_sub B).comap ((projB B).comp Wj.subtype)
      have hBad_codim : ∀ B : Finset (Fin M), B ⊆ S' → B.Nonempty →
          Module.finrank F2 ↥(Bad_B B) + (M + 1) ≤ Module.finrank F2 Wj := by
        intro B hBsub hBne
        let fB : Wj →ₗ[F2] BentTree.BlockSpace M K := (projB B).comp Wj.subtype
        have hrange_fB : LinearMap.range fB = Wj.map (projB B) := by
          ext y; simp [fB, Submodule.mem_map, LinearMap.mem_range]
        have hmap_Bad : (Bad_B B).map fB = LinearMap.range fB ⊓ E_sub B := by
          ext y
          simp only [Bad_B, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf,
            LinearMap.mem_range]
          constructor
          · rintro ⟨w, hwE, rfl⟩; exact ⟨⟨w, rfl⟩, hwE⟩
          · rintro ⟨⟨w, rfl⟩, hwE⟩; exact ⟨w, hwE, rfl⟩
        have hker_le : LinearMap.ker fB ≤ Bad_B B := fun w hw => by
          change fB w ∈ E_sub B; rw [LinearMap.mem_ker.mp hw]; exact (E_sub B).zero_mem
        -- Rank-nullity on `fB` and `fB.comp (Bad_B B).subtype`:
        have hr1 := LinearMap.finrank_range_add_finrank_ker fB
        have hr2 := LinearMap.finrank_range_add_finrank_ker (fB.comp (Bad_B B).subtype)
        have hker2 : Module.finrank F2 (LinearMap.ker (fB.comp (Bad_B B).subtype)) =
            Module.finrank F2 (LinearMap.ker fB) := by
          have hm : (LinearMap.ker (fB.comp (Bad_B B).subtype)).map (Bad_B B).subtype =
              LinearMap.ker fB := by
            ext w
            simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
              Submodule.coe_subtype]
            constructor
            · rintro ⟨⟨u, _⟩, hu0, rfl⟩; exact hu0
            · intro hw0; exact ⟨⟨w, hker_le hw0⟩, hw0, rfl⟩
          rw [← hm, Submodule.finrank_map_subtype_eq]
        have hrange2 : Module.finrank F2 (LinearMap.range (fB.comp (Bad_B B).subtype)) ≤
            Module.finrank F2 (E_sub B) := by
          have hm : LinearMap.range (fB.comp (Bad_B B).subtype) = (Bad_B B).map fB := by
            ext y; simp [Submodule.mem_map, LinearMap.mem_range]
          rw [hm, hmap_Bad]
          exact Submodule.finrank_mono inf_le_right
        -- Bound `finrank (E_sub B)` and `finrank (Wj.map (projB B))`!
        have hE_dim : Module.finrank F2 (E_sub B) ≤
            Module.finrank F2 ↥(perp W_S ⊓ suppSub (K := K) B) + k * j := by
          have h1 : Module.finrank F2 (E_sub B) =
              Module.finrank F2 ↥((perp W_S ⊔ Uprev) ⊓ suppSub (K := K) B) :=
            LinearEquiv.finrank_map_eq swapV _
          rw [h1]
          exact le_trans (finrank_sup_inf_le (perp W_S) Uprev (suppSub (K := K) B))
            (Nat.add_le_add_left hUprev_dim _)
        have hWj_proj : (∑ i ∈ B, 2 * K i) ≤
            Module.finrank F2 ↥(Wj.map (projB B)) +
              Module.finrank F2 ↥(perp W_S ⊓ suppSub (K := K) B) + k * j := by
          have hWS_proj := finrank_map_projB_add_perp_inf_suppSub W_S B
          have hstep := finrank_map_le_add_codim hWj_le (projB B)
          omega
        -- Apply `(★)`: `codim_B < ∑ i ∈ B, (K i - 2 * M ^ 2)`!
        have hcod_lt := hstar B hBsub hBne
        have hsum_2K : (∑ i ∈ B, 2 * K i) =
            2 * (∑ i ∈ B, (K i - 2 * M ^ 2)) + 4 * M ^ 2 * B.card := by
          have h1 : (∑ i ∈ B, 2 * K i) = ∑ i ∈ B, (2 * (K i - 2 * M ^ 2) + 4 * M ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have := hK i; omega
          rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
            mul_comm B.card (4 * M ^ 2)]
        have hkj_lt : k * j < M ^ 2 := by
          have h1 : k * j < k * k := Nat.mul_lt_mul_of_pos_left (by omega) hk_pos
          have h2 : k * k ≤ M * M := Nat.mul_le_mul hk_le_M hk_le_M
          have hsq : M * M = M ^ 2 := (sq M).symm
          omega
        have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hBne
        have h4M2 : 4 * M ^ 2 ≤ 4 * M ^ 2 * B.card := Nat.le_mul_of_pos_right _ hB_pos
        have h2M2_ge : M + 1 ≤ 2 * M ^ 2 := by nlinarith
        rw [hrange_fB] at hr1
        rw [hker2] at hr2
        omega
      -- Cardinality union bound over all nonempty `B ⊆ S'` (`< 2 ^ M` subsets): `∃ wj ∈ Wj` avoiding ALL `Bad_B B`!
      let nonEmptySubs : Finset (Finset (Fin M)) := S'.powerset.filter Finset.Nonempty
      have _instFWj : Finite Wj := Module.finite_of_finite F2
      let _instFintypeWj : Fintype Wj := Fintype.ofFinite Wj
      let badUnion : Finset Wj :=
        nonEmptySubs.biUnion (fun B => Finset.univ.filter (fun w : Wj => w ∈ Bad_B B))
      have hbad_lt : badUnion.card < Fintype.card Wj := by
        have hcardWj : Fintype.card Wj = 2 ^ Module.finrank F2 Wj := by
          simpa [ZMod.card] using Module.card_eq_pow_finrank (K := F2) (V := Wj)
        have hsub_le : ∀ B ∈ nonEmptySubs,
            (Finset.univ.filter (fun w : Wj => w ∈ Bad_B B)).card ≤
              2 ^ (Module.finrank F2 Wj - (M + 1)) := by
          intro B hB
          rcases Finset.mem_filter.mp hB with ⟨hBpow, hBne⟩
          have hBsub : B ⊆ S' := Finset.mem_powerset.mp hBpow
          have hcod := hBad_codim B hBsub hBne
          have _instFB : Finite (Bad_B B) := Module.finite_of_finite F2
          let _instFintypeB : Fintype (Bad_B B) := Fintype.ofFinite (Bad_B B)
          have hbij : (Finset.univ.filter (fun w : Wj => w ∈ Bad_B B)).card =
              Fintype.card (Bad_B B) := by
            refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ hEq => congrArg Subtype.val hEq)
              (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
          rw [hbij, Module.card_eq_pow_finrank (K := F2) (V := Bad_B B), ZMod.card]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hdim_ge : M + 1 ≤ Module.finrank F2 Wj := by
          have := hBad_codim S' (Finset.Subset.refl _) hS'_ne
          omega
        have hsubs_card : nonEmptySubs.card ≤ 2 ^ M := by
          calc nonEmptySubs.card ≤ S'.powerset.card := Finset.card_filter_le _ _
            _ = 2 ^ k := Finset.card_powerset S'
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hk_le_M
        calc badUnion.card
            ≤ ∑ B ∈ nonEmptySubs, (Finset.univ.filter (fun w : Wj => w ∈ Bad_B B)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _B ∈ nonEmptySubs, 2 ^ (Module.finrank F2 Wj - (M + 1)) :=
              Finset.sum_le_sum hsub_le
          _ = nonEmptySubs.card * 2 ^ (Module.finrank F2 Wj - (M + 1)) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 ^ M * 2 ^ (Module.finrank F2 Wj - (M + 1)) :=
              Nat.mul_le_mul_right _ hsubs_card
          _ = 2 ^ (Module.finrank F2 Wj - 1) := by
              rw [← pow_add, show M + (Module.finrank F2 Wj - (M + 1)) = Module.finrank F2 Wj - 1 by omega]
          _ < 2 ^ Module.finrank F2 Wj := Nat.pow_lt_pow_right (by norm_num) (by omega)
          _ = Fintype.card Wj := hcardWj.symm
      have hex_good : ∃ wj : Wj, wj ∉ badUnion := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset Wj) ⊆ badUnion := fun x _ => hall x
        have := Finset.card_le_card hsub
        rw [Finset.card_univ] at this
        omega
      rcases hex_good with ⟨wj, hwj_not⟩
      let wj_WS : W_S := ⟨wj.1, hWj_le wj.2⟩
      let wnew : Fin (j + 1) → W_S := fun p =>
        if hp : p.val < j then wprev ⟨p.val, hp⟩ else wj_WS
      refine ⟨wnew, ?_, ?_⟩
      · -- (i) Simultaneous isotropy on all `i ∈ S'`, `p q : Fin (j + 1)`!
        intro i hi p q
        have hwj_orth : ∀ (i' : Fin M) (hi' : i' ∈ S') (r : Fin j),
            blockOmega (wj.1 i') ((wprev r).1 i') = 0 := by
          intro i' hi' r
          rcases wj.2 with ⟨u, huSub, hueq⟩
          have hker := (mem_finset_inf_ker_iff (Finset.univ : Finset (S' × Fin j)) lam u).mp huSub
            (⟨i', hi'⟩, r) (Finset.mem_univ _)
          change dotV u.1 (J_single i' (wprev r).1) = 0 at hker
          rw [dotV_J_single] at hker
          have hu_eq : u.1 = wj.1 := hueq
          rwa [hu_eq] at hker
        have hsym : ∀ (x y : Fin (K i) → F2 × F2), blockOmega x y = blockOmega y x := fun x y => by
          unfold blockOmega; refine Finset.sum_congr rfl fun r _ => by ring
        by_cases hp : p.val < j <;> by_cases hq : q.val < j
        · simp only [wnew, hp, hq, ↓reduceDIte]
          exact hiso_prev i hi ⟨p.val, hp⟩ ⟨q.val, hq⟩
        · simp only [wnew, hp, hq, ↓reduceDIte]
          rw [hsym]; exact hwj_orth i hi ⟨p.val, hp⟩
        · simp only [wnew, hp, hq, ↓reduceDIte]
          exact hwj_orth i hi ⟨q.val, hq⟩
        · simp only [wnew, hp, hq, ↓reduceDIte]
          exact blockOmega_self _
      · -- (ii) Linear independence of the `k * (j + 1)` functionals on `W_S`!
        intro c hc
        -- Let `B := {i ∈ S' | c (i, last j) = 1}`; if `B.Nonempty`, then `wj ∈ Bad_B B`, contradiction!
        let B : Finset (Fin M) := S'.filter (fun i => ∃ hi : i ∈ S', c (⟨i, hi⟩, Fin.last j) ≠ 0)
        have hB_emp : B = ∅ := by
          by_contra hBne'
          have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBne'
          have hBsub : B ⊆ S' := Finset.filter_subset _ _
          have hBmem : B ∈ nonEmptySubs :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBsub, hBne⟩
          apply hwj_not
          refine Finset.mem_biUnion.mpr ⟨B, hBmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          -- Show `projB B wj.1 ∈ E_sub B`, i.e., `swapV (projB B wj.1) ∈ (perp W_S ⊔ Uprev) ⊓ suppSub B`!
          change projB B wj.1 ∈ E_sub B
          have hswap_eq : projB B wj.1 = swapV (swapV (projB B wj.1)) := rfl
          rw [hswap_eq]
          refine ⟨swapV (projB B wj.1), ⟨?_, fun i hi => by
            funext r; simp [swapV, projB, hi]⟩, rfl⟩
          -- Decompose `swapV (projB B wj.1) = (swapV (projB B wj.1) + uPrevVec) + uPrevVec`!
          let cPrev : S' × Fin j → F2 := fun pair => c (pair.1, pair.2.castSucc)
          let uPrevVec : BentTree.BlockSpace M K := spanMap cPrev
          have hperp_mem : swapV (projB B wj.1) + uPrevVec ∈ perp W_S := by
            intro u hu
            have hcu := hc ⟨u, hu⟩
            have hsplit : (∑ pair : S' × Fin (j + 1), c pair * blockOmega (u pair.1.1) ((wnew pair.2).1 pair.1.1)) =
                (∑ pair : S' × Fin j, cPrev pair * blockOmega (u pair.1.1) ((wprev pair.2).1 pair.1.1)) +
                (∑ i : S', c (i, Fin.last j) * blockOmega (u i.1) (wj.1 i.1)) := by
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Fin.sum_univ_castSucc]
              congr 1
              · refine Finset.sum_congr rfl fun p _ => by simp [wnew, cPrev, p.isLt]
              · simp [wnew, wj_WS]
            have hBsum : (∑ i : S', c (i, Fin.last j) * blockOmega (u i.1) (wj.1 i.1)) =
                dotV (swapV (projB B wj.1)) u := by
              rw [dotV_comm, ← sum_J_single_eq_swapV_projB B wj.1]
              have hlin : dotV u (∑ i ∈ B, J_single i wj.1) = ∑ i ∈ B, dotV u (J_single i wj.1) := by
                induction B using Finset.induction_on with
                | empty => simp [dotV]
                | insert a s ha ihB =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha, dotV_add_right, ihB]
              rw [hlin]
              simp_rw [dotV_J_single]
              have hfilt : (∑ i ∈ S', if hi : i ∈ S' then c (⟨i, hi⟩, Fin.last j) * blockOmega (u i) (wj.1 i) else 0) =
                  ∑ i ∈ B, blockOmega (u i) (wj.1 i) := by
                symm
                refine Finset.sum_subset_zero_on_sdiff hBsub ?_ ?_
                · intro i hi
                  rcases Finset.mem_sdiff.mp hi with ⟨hiS', hiB⟩
                  simp only [hiS', ↓reduceDIte]
                  have hc0 : c (⟨i, hiS'⟩, Fin.last j) = 0 := by
                    by_contra hne; exact hiB (Finset.mem_filter.mpr ⟨hiS', ⟨hiS', hne⟩⟩)
                  rw [hc0, zero_mul]
                · intro i hiB
                  rcases Finset.mem_filter.mp hiB with ⟨hiS', ⟨_, hne⟩⟩
                  simp only [hiS', ↓reduceDIte]
                  have hc1 : c (⟨i, hiS'⟩, Fin.last j) = 1 := (f2_eq_zero_or_one _).resolve_left hne
                  rw [hc1, one_mul]
              have hcoe : (∑ i : S', c (i, Fin.last j) * blockOmega (u i.1) (wj.1 i.1)) =
                  ∑ i ∈ S', if hi : i ∈ S' then c (⟨i, hi⟩, Fin.last j) * blockOmega (u i) (wj.1 i) else 0 := by
                rw [← Finset.sum_coe_sort S']
                refine Finset.sum_congr rfl fun i _ => by simp [i.2]
              rw [hcoe, hfilt]
            have hPsum : (∑ pair : S' × Fin j, cPrev pair * blockOmega (u pair.1.1) ((wprev pair.2).1 pair.1.1)) =
                dotV uPrevVec u := by
              rw [dotV_comm]
              change _ = dotV u (∑ pair : S' × Fin j, cPrev pair • J_single pair.1.1 (wprev pair.2).1)
              have hlin : ∀ (s : Finset (S' × Fin j)),
                  dotV u (∑ pair ∈ s, cPrev pair • J_single pair.1.1 (wprev pair.2).1) =
                  ∑ pair ∈ s, cPrev pair * blockOmega (u pair.1.1) ((wprev pair.2).1 pair.1.1) := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp [dotV]
                | insert a s ha ihs =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha, dotV_add_right, dotV_smul_right,
                    dotV_J_single, ihs]
              rw [hlin Finset.univ]
            rw [dotV_add_left]
            rw [hsplit, hBsum, hPsum] at hcu
            rw [add_comm]; exact hcu
          have hEq_vec : swapV (projB B wj.1) = (swapV (projB B wj.1) + uPrevVec) + uPrevVec := by
            funext i r; apply Prod.ext <;> simp [add_assoc, f2_add_self]
          rw [hEq_vec]
          exact Submodule.add_mem_sup hperp_mem ⟨cPrev, rfl⟩
        -- Since `B = ∅`, `c (i, Fin.last j) = 0` for ALL `i : S'`!
        have hclast : ∀ i : S', c (i, Fin.last j) = 0 := by
          intro i
          by_contra hne
          have hm : i.1 ∈ B := Finset.mem_filter.mpr ⟨i.2, ⟨i.2, hne⟩⟩
          rw [hB_emp] at hm; exact absurd hm (Finset.notMem_empty _)
        -- Now apply `hind_prev` to `cPrev`!
        have hcprev : (fun pair : S' × Fin j => c (pair.1, pair.2.castSucc)) = 0 := by
          apply hind_prev
          intro u
          have hcu := hc u
          rw [Fintype.sum_prod_type] at hcu ⊢
          rw [← hcu]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_castSucc, hclast i, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun p _ => by simp [wnew, p.isLt]
        funext ⟨i, p⟩
        by_cases hp : p.val < j
        · have hp_eq : p = (⟨p.val, hp⟩ : Fin j).castSucc := Fin.ext rfl
          rw [hp_eq]
          exact congrFun hcprev (i, ⟨p.val, hp⟩)
        · have hp_eq : p = Fin.last j := Fin.ext (by have := p.isLt; change p.val = j; omega)
          rw [hp_eq]
          exact hclast i
  -- Apply `hseq k (le_refl k)` to obtain `w : Fin k → W_S`, then solve for `uStar : W_S`!
  obtain ⟨w, hiso, hind⟩ := hseq k (le_refl k)
  let Φ : W_S →ₗ[F2] (S' × Fin k → F2) :=
    { toFun := fun u pair => blockOmega (u.1 pair.1.1) ((w pair.2).1 pair.1.1)
      map_add' := fun u₁ u₂ => by
        funext pair
        change blockOmega ((u₁ + u₂).1 pair.1.1) ((w pair.2).1 pair.1.1) =
          blockOmega (u₁.1 pair.1.1) ((w pair.2).1 pair.1.1) +
          blockOmega (u₂.1 pair.1.1) ((w pair.2).1 pair.1.1)
        rw [← dotV_J_single, ← dotV_J_single, ← dotV_J_single, Submodule.coe_add, dotV_add_left]
      map_smul' := fun c u => by
        funext pair
        change blockOmega ((c • u).1 pair.1.1) ((w pair.2).1 pair.1.1) =
          c * blockOmega (u.1 pair.1.1) ((w pair.2).1 pair.1.1)
        rw [← dotV_J_single, ← dotV_J_single, Submodule.coe_smul, dotV_smul_left] }
  -- Surjectivity of `Φ`: its transpose `Φ*` is injective by `hind`!
  have hΦ_surj : Function.Surjective Φ := by
    by_contra hnsurj
    have hlt : LinearMap.range Φ < ⊤ := lt_top_iff_ne_top.mpr fun htop =>
      hnsurj (LinearMap.range_eq_top.mp htop)
    have hdim_lt : Module.finrank F2 (LinearMap.range Φ) < Module.finrank F2 (S' × Fin k → F2) := by
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      rwa [finrank_top] at h1
    -- Dual pairing on `S' × Fin k → F2`: pick nonzero `c` orthogonal to `LinearMap.range Φ`!
    let evR : (S' × Fin k → F2) →ₗ[F2] (LinearMap.range Φ →ₗ[F2] F2) :=
      { toFun := fun c =>
          { toFun := fun y => ∑ pair : S' × Fin k, c pair * y.1 pair
            map_add' := fun y₁ y₂ => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun a y => by simp [Finset.mul_sum, mul_left_comm] }
        map_add' := fun c₁ c₂ => LinearMap.ext fun y => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c => LinearMap.ext fun y => by simp [Finset.mul_sum, mul_assoc] }
    have hker_ne : LinearMap.ker evR ≠ ⊥ := by
      intro hbot
      have hr := LinearMap.finrank_range_add_finrank_ker evR
      rw [hbot, finrank_bot, add_zero] at hr
      have hle : Module.finrank F2 (LinearMap.range evR) ≤ Module.finrank F2 (LinearMap.range Φ) := by
        calc Module.finrank F2 (LinearMap.range evR)
            ≤ Module.finrank F2 (LinearMap.range Φ →ₗ[F2] F2) := Submodule.finrank_le _
          _ = Module.finrank F2 (LinearMap.range Φ) := Subspace.dual_finrank_eq
      omega
    obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hc0 : c = 0 := hind c fun u => by
      have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hc_ker) ⟨Φ u, ⟨u, rfl⟩⟩
      exact h0
    exact hc_ne hc0
  -- Choose `uStar : W_S` solving `Φ uStar (i, j) = δ_{i, eS j} + Q((w j) i) + ω(a i, (w j) i)`!
  let rhs : S' × Fin k → F2 := fun pair =>
    (if pair.1 = eS pair.2 then (1 : F2) else 0) +
      blockQuad ((w pair.2).1 pair.1.1) + blockOmega (a pair.1.1) ((w pair.2).1 pair.1.1)
  obtain ⟨uStar, huStar⟩ := hΦ_surj rhs
  refine ⟨uStar, w, fun e i hi => ?_⟩
  let xStar := a + uStar.1
  have hsum_i : (xStar + ∑ j : Fin k, e j • (w j).1) i =
      xStar i + ∑ j : Fin k, e j • (w j).1 i := by
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  rw [hsum_i, blockQuad_add]
  have hquad_sum : blockQuad (∑ j : Fin k, e j • (w j).1 i) =
      ∑ j : Fin k, e j * blockQuad ((w j).1 i) := by
    rw [blockQuad_finset_sum Finset.univ (fun j => e j • (w j).1 i)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rcases f2_eq_zero_or_one (e j) with hj0 | hj1
      · simp [hj0, blockQuad]
      · simp [hj1]
    · intro p _ q _
      rcases f2_eq_zero_or_one (e p) with hp0 | hp1
      · simp [hp0, blockOmega]
      · rcases f2_eq_zero_or_one (e q) with hq0 | hq1
        · simp [hq0, blockOmega]
        · simp [hp1, hq1, hiso i hi p q]
  have hom_sum : blockOmega (xStar i) (∑ j : Fin k, e j • (w j).1 i) =
      ∑ j : Fin k, e j * blockOmega (xStar i) ((w j).1 i) := by
    unfold blockOmega
    have hlin : ∀ r : Fin (K i),
        (xStar i r).1 * ((∑ j : Fin k, e j • (w j).1 i) r).2 +
        (xStar i r).2 * ((∑ j : Fin k, e j • (w j).1 i) r).1 =
        ∑ j : Fin k, e j * ((xStar i r).1 * ((w j).1 i r).2 + (xStar i r).2 * ((w j).1 i r).1) := by
      intro r
      have h1 : ((∑ j : Fin k, e j • (w j).1 i) r).1 = ∑ j : Fin k, e j * ((w j).1 i r).1 := by
        simp [Finset.sum_apply, Prod.fst_sum]
      have h2 : ((∑ j : Fin k, e j • (w j).1 i) r).2 = ∑ j : Fin k, e j * ((w j).1 i r).2 := by
        simp [Finset.sum_apply, Prod.snd_sum]
      rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hlin]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
  rw [hquad_sum, hom_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  have hterm : ∀ j : Fin k,
      e j * blockQuad ((w j).1 i) + e j * blockOmega (xStar i) ((w j).1 i) =
      if j = eS.symm ⟨i, hi⟩ then e j else 0 := by
    intro j
    have hu_eq : blockOmega (uStar.1 i) ((w j).1 i) =
        (if (⟨i, hi⟩ : S') = eS j then (1 : F2) else 0) +
          blockQuad ((w j).1 i) + blockOmega (a i) ((w j).1 i) :=
      congrFun huStar (⟨i, hi⟩, j)
    have hx_om : blockOmega (xStar i) ((w j).1 i) =
        blockOmega (a i) ((w j).1 i) + blockOmega (uStar.1 i) ((w j).1 i) := by
      simp only [← dotV_J_single, xStar, dotV_add_left]
    have hcoeff : blockQuad ((w j).1 i) + blockOmega (xStar i) ((w j).1 i) =
        if j = eS.symm ⟨i, hi⟩ then (1 : F2) else 0 := by
      rw [hx_om, hu_eq]
      have hiff : ((⟨i, hi⟩ : S') = eS j) ↔ (j = eS.symm ⟨i, hi⟩) := by
        constructor
        · intro h; rw [h, eS.symm_apply_apply]
        · intro h; rw [h, eS.apply_symm_apply]
      have h2 : (2 : F2) = 0 := rfl
      calc blockQuad ((w j).1 i) + (blockOmega (a i) ((w j).1 i) +
              ((if (⟨i, hi⟩ : S') = eS j then (1 : F2) else 0) +
                blockQuad ((w j).1 i) + blockOmega (a i) ((w j).1 i)))
          = (if (⟨i, hi⟩ : S') = eS j then (1 : F2) else 0) +
              2 * blockQuad ((w j).1 i) + 2 * blockOmega (a i) ((w j).1 i) := by ring
        _ = if (⟨i, hi⟩ : S') = eS j then (1 : F2) else 0 := by rw [h2]; ring
        _ = if j = eS.symm ⟨i, hi⟩ then (1 : F2) else 0 := by simp [hiff]
    rw [← mul_add, hcoeff]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

end SymplecticEmbedding

/-! ### 3D. Mixing-Equation Immunity Bridge & Explicit Tower Family `F_ℓ^(K)` -/

/-- **General Mixing-Equation Immunity Theorem (`bentTree_mixing_immunity`):**
For ANY `BentTree` `T` with `M := T.numLeaves` leaves and `∀ i, 2 * M ^ 2 < T.leafSize i`, and
ANY affine subspace `a + W` of codimension `c` on which `deg_{𝔽₂}(T.toFormula|_{a+W}) < r` (`2 ≤ r`),
there exist a dead-leaf subset `D : Finset (Fin M)` and dead leaf values `b : Fin M → F2` such that:
1. `∑ i ∈ D, T.leafSize i ≤ c + M * (2 * M ^ 2)` (dead-block cost bound), and
2. Letting `(o, S') := T.pruneTree D b`, if `o = none` then `S'.card ≤ r - 1`! -/
theorem bentTree_mixing_immunity (T : BentTree)
    (hK : ∀ i : Fin T.numLeaves, 2 * T.numLeaves ^ 2 < T.leafSize i)
    {r c : ℕ} (hdeg : HasDegLtRestriction T.toFormula.eval r c) :
    ∃ (D : Finset (Fin T.numLeaves)) (b : Fin T.numLeaves → F2),
      (∑ i ∈ D, T.leafSize i) ≤ c + T.numLeaves * (2 * T.numLeaves ^ 2) ∧
      ((T.pruneTree D b).1 = .alive → (T.pruneTree D b).2.card ≤ r - 1) := by
  classical
  set M := T.numLeaves
  have hpos : ∀ i : Fin M, 1 ≤ T.leafSize i := fun i => by have := hK i; omega
  let eB := T.blockEquiv hpos
  -- Transport the affine restriction `(a₀, W₀)` across `eB` into `BlockSpace M T.leafSize`!
  rcases hdeg with ⟨a₀, W₀, hdim₀, hpoly₀⟩
  let a : BentTree.BlockSpace M T.leafSize := eB a₀
  let W : Submodule F2 (BentTree.BlockSpace M T.leafSize) := W₀.map eB.toLinearMap
  have hcod_W : Module.finrank F2 (BentTree.BlockSpace M T.leafSize) - Module.finrank F2 W ≤ c := by
    have h1 : Module.finrank F2 (Fin T.toFormula.numVars → F2) =
        Module.finrank F2 (BentTree.BlockSpace M T.leafSize) := eB.finrank_eq
    have h2 : Module.finrank F2 W = Module.finrank F2 W₀ := LinearEquiv.finrank_map_eq eB W₀
    omega
  -- Apply Step 1 (`exists_dead_block_decomposition`) to `W`!
  obtain ⟨D, hD_cost, hD_star⟩ := exists_dead_block_decomposition W hK
  let b : Fin M → F2 := fun i => blockQuad (a i)
  have hdead_le : (∑ i ∈ D, T.leafSize i) ≤ c + M * (2 * M ^ 2) := by
    have hsum : (∑ i ∈ D, T.leafSize i) =
        (∑ i ∈ D, (T.leafSize i - 2 * M ^ 2)) + D.card * (2 * M ^ 2) := by
      have h1 : (∑ i ∈ D, T.leafSize i) = ∑ i ∈ D, ((T.leafSize i - 2 * M ^ 2) + 2 * M ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hK i; change 2 * M ^ 2 < T.leafSize i at this; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hD_card : D.card ≤ M := le_trans (Finset.card_le_univ D) (by simp)
    have hmul : D.card * (2 * M ^ 2) ≤ M * (2 * M ^ 2) := Nat.mul_le_mul_right _ hD_card
    omega
  refine ⟨D, b, hdead_le, fun halive_eq => ?_⟩
  -- Suppose `(T.pruneTree D b).1 = .alive`; let `S' := (T.pruneTree D b).2`, `k := S'.card`!
  rcases T.pruneTree_spec D b with ⟨hS'_disj, halive⟩
  rcases halive halive_eq with ⟨hS'_ne, hS'_sum⟩
  set S' := (T.pruneTree D b).2
  have hS'_sub : S' ⊆ Dᶜ := fun i hi => Finset.mem_compl.mpr (hS'_disj i hi)
  set W_S := W ⊓ suppSub (K := T.leafSize) Dᶜ
  let eS : Fin S'.card ≃ S' := S'.equivFin.symm
  -- Apply Step 3 (`symplectic_subcube_embedding`) to `W_S` and `S'`!
  obtain ⟨uStar, w, hcube⟩ := symplectic_subcube_embedding W_S S' hS'_ne
    (fun B hBsub hBne => hD_star B (Finset.Subset.trans hBsub hS'_sub) hBne) hK eS a
  -- Pull back `T.toFormula.eval` along the affine map `e ↦ a + uStar + ∑ j, e j • w j` into `a₀ + W₀`!
  by_contra hgt
  have hlt : r - 1 < S'.card := by omega
  let φ : (Fin S'.card → F2) →ₗ[F2] W₀ :=
    { toFun := fun e =>
        ⟨eB.symm (∑ j : Fin S'.card, e j • (w j).1), by
          have hmemW : (∑ j : Fin S'.card, e j • (w j).1) ∈ W :=
            Submodule.sum_mem W fun j _ => Submodule.smul_mem W (e j) (w j).2.1
          rcases hmemW with ⟨v, hvW₀, hvEq⟩
          have : eB.symm (∑ j : Fin S'.card, e j • (w j).1) = v := by
            rw [← hvEq]; exact eB.symm_apply_apply v
          rwa [this]⟩
      map_add' := fun e₁ e₂ => by
        apply Subtype.ext
        simp only [Submodule.coe_add, ← map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c e => by
        apply Subtype.ext
        simp only [SetLike.val_smul, ← map_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }
  let u₀ : W₀ :=
    ⟨eB.symm uStar.1, by
      rcases uStar.2.1 with ⟨v, hvW₀, hvEq⟩
      have : eB.symm uStar.1 = v := by rw [← hvEq]; exact eB.symm_apply_apply v
      rwa [this]⟩
  -- Shifting `IsSumOfAffineProducts (r - 1)` by `u₀ : W₀` preserves `IsSumOfAffineProducts (r - 1)`!
  have hshift_deg : IsSumOfAffineProducts (r - 1) (fun v : W₀ => T.toFormula.eval (a₀ + (u₀ + v).val)) := by
    rcases hpoly₀ with ⟨N, m, L, c0, hm, hEq⟩
    refine ⟨N, m, L, fun i j => L i j u₀ + c0 i j, hm, fun v => ?_⟩
    rw [hEq (u₀ + v)]
    refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [map_add]; ring
  have hcube_deg : IsSumOfAffineProducts (r - 1) (fun e : Fin S'.card → F2 =>
      T.toFormula.eval (a₀ + (u₀ + φ e).val)) :=
    isSumOfAffineProducts_comp_linear hshift_deg φ
  have hsum0 : ∑ e : Fin S'.card → F2, T.toFormula.eval (a₀ + (u₀ + φ e).val) = 0 :=
    sum_eq_zero_of_isSumOfAffineProducts_lt hlt hcube_deg
  -- On the other hand, on the subcube `e ↦ a + uStar + ∑ e j • w j`, `pruneTree_spec` forces sum = `1`!
  have heB_pt : ∀ e : Fin S'.card → F2,
      eB (a₀ + (u₀ + φ e).val) = a + uStar.1 + ∑ j : Fin S'.card, e j • (w j).1 := by
    intro e
    simp only [a, u₀, φ, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      LinearEquiv.apply_symm_apply, add_assoc]
  have hsum1 : ∑ e : Fin S'.card → F2, T.toFormula.eval (a₀ + (u₀ + φ e).val) = 1 := by
    simp_rw [T.eval_eq_evalBits_blockEquiv hpos]
    change ∑ e : Fin S'.card → F2,
      T.evalBits (fun i => blockQuad (eB (a₀ + (u₀ + φ e).val) i)) = 1
    simp_rw [heB_pt]
    refine hS'_sum eS (fun i => blockQuad ((a + uStar.1) i))
      (fun e i => blockQuad ((a + uStar.1 + ∑ j : Fin S'.card, e j • (w j).1) i))
      (fun e i hiD => ?_) (fun e i hiS' => hcube e i hiS')
    have hu0 : uStar.1 i = 0 := uStar.2.2 i (by simp [hiD])
    have hw0 : (∑ j : Fin S'.card, e j • (w j).1) i = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hwj0 : (w j).1 i = 0 := (w j).2.2 i (by simp [hiD])
      simp [hwj0]
    simp only [Pi.add_apply, hu0, hw0, add_zero, b]
  exact absurd (hsum0.symm.trans hsum1) (by decide)

/-- Explicit counterexample tower family `F_ℓ^(K)` (`towerTree ℓ K`) and auxiliary `A_ℓ^(K)` (`towerAuxTree ℓ K`):
- `F_0^(K) = Q_K`
- `A_ℓ^(K) = 1 ⊕ (F_ℓ^(K) * Q_{2^ℓ K})`
- `F_{ℓ+1}^(K) = A_ℓ^(K) * A_ℓ^(K)`. -/
def towerTree : ℕ → ℕ → BentTree
  | 0, K => .leaf K
  | ℓ + 1, K =>
    let A := BentTree.neg (BentTree.and (towerTree ℓ K) (.leaf (2 ^ ℓ * K)))
    .and A A

lemma towerTree_numLeaves (ℓ K : ℕ) : (towerTree ℓ K).numLeaves = 3 * 2 ^ ℓ - 2 := by
  induction ℓ with
  | zero => simp [towerTree, BentTree.numLeaves]
  | succ ℓ ih =>
    simp only [towerTree, BentTree.numLeaves, ih]
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by norm_num)
    rw [pow_succ]; omega

lemma towerTree_andSize (ℓ : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (towerTree ℓ K).toFormula.andSize = 2 ^ ℓ * (ℓ + 1) * K + 3 * (2 ^ ℓ - 1) := by
  induction ℓ with
  | zero =>
    simp [towerTree, BentTree.toFormula, bentQuadFormula_andSize hK]
  | succ ℓ ih =>
    have hK2 : 1 ≤ 2 ^ ℓ * K := Nat.mul_pos (pow_pos (by norm_num) ℓ) hK
    simp only [towerTree, BentTree.toFormula, ReadOnceMultFormula.andSize, ih,
      bentQuadFormula_andSize hK2]
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by norm_num)
    zify [h1, show 1 ≤ 2 ^ (ℓ + 1) by exact Nat.one_le_pow _ 2 (by norm_num)]
    rw [pow_succ]
    ring

lemma towerTree_leafSize_ge (ℓ K : ℕ) :
    ∀ i : Fin (towerTree ℓ K).numLeaves, K ≤ (towerTree ℓ K).leafSize i := by
  induction ℓ with
  | zero => intro i; simp [towerTree, BentTree.leafSize]
  | succ ℓ ih =>
    intro i
    dsimp only [towerTree, BentTree.leafSize]
    split_ifs
    · exact ih _
    · calc K = 1 * K := (one_mul K).symm
        _ ≤ 2 ^ ℓ * K := Nat.mul_le_mul_right K (Nat.one_le_pow ℓ 2 (by norm_num))
    · exact ih _
    · calc K = 1 * K := (one_mul K).symm
        _ ≤ 2 ^ ℓ * K := Nat.mul_le_mul_right K (Nat.one_le_pow ℓ 2 (by norm_num))

/-- **Part I (Exact Pure-Integer Linear Ramp Lower Bound for `towerTree ℓ K`):**
For EVERY `ℓ, K : ℕ` and ANY dead-leaf set `D` and dead values `b` on `towerTree ℓ K`,
letting `(o, S') := (towerTree ℓ K).pruneTree D b` and `deadCost := ∑ i ∈ D, (towerTree ℓ K).leafSize i`:
  `(2 ^ ℓ - (if o = .alive then S'.card else 0)) * K ≤ deadCost`! -/
theorem towerTree_prune_deadCost_ge (ℓ K : ℕ)
    (D : Finset (Fin (towerTree ℓ K).numLeaves)) (b : Fin (towerTree ℓ K).numLeaves → F2) :
    (2 ^ ℓ - (if ((towerTree ℓ K).pruneTree D b).1 = .alive then
      ((towerTree ℓ K).pruneTree D b).2.card else 0)) * K ≤
      ∑ i ∈ D, (towerTree ℓ K).leafSize i := by
  -- Helper: split `∑ i ∈ D, (and T₁ T₂).leafSize i` into left + right!
  have hsum_and : ∀ (T₁ T₂ : BentTree) (D' : Finset (Fin (BentTree.and T₁ T₂).numLeaves)),
      (∑ i ∈ D', (BentTree.and T₁ T₂).leafSize i) =
      (∑ i ∈ Finset.univ.filter (fun i => BentTree.leftEmb T₁ T₂ i ∈ D'), T₁.leafSize i) +
      (∑ j ∈ Finset.univ.filter (fun j => BentTree.rightEmb T₁ T₂ j ∈ D'), T₂.leafSize j) := by
    intro T₁ T₂ D'
    let L := D'.filter (fun i => i.val < T₁.numLeaves)
    let R := D'.filter (fun i => ¬ i.val < T₁.numLeaves)
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : L ∪ R = D' := by ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter]; tauto
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : BentTree.leftEmb T₁ T₂ ⟨i.val, (Finset.mem_filter.mp hi).2⟩ = i := Fin.ext rfl
          rw [this]; exact (Finset.mem_filter.mp hi).1⟩)
        (fun _ _ _ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; exact this))
        (fun i hi => ⟨BentTree.leftEmb T₁ T₂ i,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have hlt : i.val < T₁.numLeaves := (Finset.mem_filter.mp hi).2
          simp [BentTree.leafSize, hlt])
    · refine Finset.sum_bij (fun i hi => ⟨i.val - T₁.numLeaves, by
          have hiLt := i.isLt; change i.val < T₁.numLeaves + T₂.numLeaves at hiLt
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hge : ¬ i.val < T₁.numLeaves := (Finset.mem_filter.mp hi).2
          have hiLt := i.isLt; change i.val < T₁.numLeaves + T₂.numLeaves at hiLt
          have : BentTree.rightEmb T₁ T₂ ⟨i.val - T₁.numLeaves, by omega⟩ = i :=
            Fin.ext (by change T₁.numLeaves + (i.val - T₁.numLeaves) = i.val; omega)
          rw [this]; exact (Finset.mem_filter.mp hi).1⟩)
        (fun i₁ hi₁ i₂ hi₂ hEq => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val hEq; dsimp only at hv
          exact Fin.ext (by omega))
        (fun j hj => ⟨BentTree.rightEmb T₁ T₂ j,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by
            change ¬ (T₁.numLeaves + j.val < T₁.numLeaves); omega⟩,
          Fin.ext (by change T₁.numLeaves + j.val - T₁.numLeaves = j.val; omega)⟩)
        (fun i hi => by
          have hge : ¬ i.val < T₁.numLeaves := (Finset.mem_filter.mp hi).2
          simp [BentTree.leafSize, hge])
  -- Induction on `ℓ` proving the exact ramp for `towerTree ℓ K`!
  induction ℓ with
  | zero =>
    dsimp only [towerTree] at D b ⊢
    dsimp only [BentTree.pruneTree]
    by_cases h0 : BentTree.leaf0 K ∈ D
    · simp only [h0, ↓reduceIte]
      have hnot_alive : BentTree.PruneVal.ofF2 (b (BentTree.leaf0 K)) ≠ .alive := by
        unfold BentTree.PruneVal.ofF2; split_ifs <;> decide
      simp only [hnot_alive, ↓reduceIte, pow_zero, Nat.sub_zero, one_mul]
      have hsing : D = {BentTree.leaf0 K} := by
        ext i
        have hi : i = BentTree.leaf0 K := Fin.ext (by
          have hiLt := i.isLt; change i.val < 1 at hiLt; change i.val = 0; omega)
        subst hi; simp [h0]
      rw [hsing, Finset.sum_singleton]; rfl
    · simp [h0]
  | succ ℓ ih =>
    -- First prove the 3-way bound for `A := neg (and (towerTree ℓ K) (leaf (2 ^ ℓ * K)))`!
    let A := BentTree.neg (BentTree.and (towerTree ℓ K) (.leaf (2 ^ ℓ * K)))
    have hA_bound : ∀ (DA : Finset (Fin A.numLeaves)) (bA : Fin A.numLeaves → F2),
        ((A.pruneTree DA bA).1 = .constZero → 2 ^ (ℓ + 1) * K ≤ ∑ i ∈ DA, A.leafSize i) ∧
        ((A.pruneTree DA bA).1 = .constOne → 2 ^ ℓ * K ≤ ∑ i ∈ DA, A.leafSize i) ∧
        ((A.pruneTree DA bA).1 = .alive →
          (2 ^ ℓ - (A.pruneTree DA bA).2.card) * K ≤ ∑ i ∈ DA, A.leafSize i) := by
      intro DA bA
      let DA' : Finset (Fin ((towerTree ℓ K).and (.leaf (2 ^ ℓ * K))).numLeaves) := DA
      let bA' : Fin ((towerTree ℓ K).and (.leaf (2 ^ ℓ * K))).numLeaves → F2 := bA
      let D₁ : Finset (Fin (towerTree ℓ K).numLeaves) :=
        Finset.univ.filter (fun i => BentTree.leftEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K)) i ∈ DA')
      let D₂ : Finset (Fin (BentTree.leaf (2 ^ ℓ * K)).numLeaves) :=
        Finset.univ.filter (fun j => BentTree.rightEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K)) j ∈ DA')
      let b₁ : Fin (towerTree ℓ K).numLeaves → F2 :=
        fun i => bA' (BentTree.leftEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K)) i)
      let b₂ : Fin (BentTree.leaf (2 ^ ℓ * K)).numLeaves → F2 :=
        fun j => bA' (BentTree.rightEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K)) j)
      have hcost : (∑ i ∈ DA, A.leafSize i) =
          (∑ i ∈ D₁, (towerTree ℓ K).leafSize i) +
          (∑ j ∈ D₂, (BentTree.leaf (2 ^ ℓ * K)).leafSize j) :=
        hsum_and (towerTree ℓ K) (.leaf (2 ^ ℓ * K)) DA'
      have hih := ih D₁ b₁
      have hQ_cost : ((BentTree.leaf (2 ^ ℓ * K)).pruneTree D₂ b₂).1 ≠ .alive →
          2 ^ ℓ * K ≤ ∑ j ∈ D₂, (BentTree.leaf (2 ^ ℓ * K)).leafSize j := by
        intro hna
        dsimp only [BentTree.pruneTree] at hna
        by_cases h0 : BentTree.leaf0 (2 ^ ℓ * K) ∈ D₂
        · have hsing : D₂ = {BentTree.leaf0 (2 ^ ℓ * K)} := by
            ext j
            have hj : j = BentTree.leaf0 (2 ^ ℓ * K) := Fin.ext (by
              have hjLt := j.isLt; change j.val < 1 at hjLt; change j.val = 0; omega)
            subst hj; simp [h0]
          rw [hsing, Finset.sum_singleton]; rfl
        · rw [if_neg h0] at hna; exact absurd rfl hna
      have hQ_card : ((BentTree.leaf (2 ^ ℓ * K)).pruneTree D₂ b₂).1 = .alive →
          ((BentTree.leaf (2 ^ ℓ * K)).pruneTree D₂ b₂).2.card = 1 := by
        intro hn; dsimp only [BentTree.pruneTree] at hn ⊢
        by_cases h0 : BentTree.leaf0 (2 ^ ℓ * K) ∈ D₂
        · rw [if_pos h0] at hn
          unfold BentTree.PruneVal.ofF2 at hn
          by_cases hb0 : b₂ (BentTree.leaf0 (2 ^ ℓ * K)) = 0 <;> simp [hb0] at hn
        · rw [if_neg h0]; simp
      have hresA : A.pruneTree DA bA =
          let r1 := (towerTree ℓ K).pruneTree D₁ b₁
          let r2 := (BentTree.leaf (2 ^ ℓ * K)).pruneTree D₂ b₂
          let inner := match r1.1, r2.1 with
            | .constZero, _ => (BentTree.PruneVal.constZero, ∅)
            | _, .constZero => (BentTree.PruneVal.constZero, ∅)
            | .constOne, o₂ => (o₂, r2.2.map (BentTree.rightEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K))))
            | o₁, .constOne => (o₁, r1.2.map (BentTree.leftEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K))))
            | .alive, .alive => (.alive,
                r1.2.map (BentTree.leftEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K))) ∪
                r2.2.map (BentTree.rightEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K))))
          (inner.1.neg, inner.2) := rfl
      rw [hcost, hresA]
      dsimp only
      cases h1 : ((towerTree ℓ K).pruneTree D₁ b₁).1 <;>
      cases h2 : ((BentTree.leaf (2 ^ ℓ * K)).pruneTree D₂ b₂).1 <;>
      dsimp only
      -- (.constZero, _): `A` is `.constOne`, `ih` gives `2^ℓ * K ≤ sum D₁`
      · rw [h1] at hih; simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero] at hih
        exact ⟨fun h => by simp [BentTree.PruneVal.neg] at h, fun _ => by omega,
          fun h => by simp [BentTree.PruneVal.neg] at h⟩
      · rw [h1] at hih; simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero] at hih
        exact ⟨fun h => by simp [BentTree.PruneVal.neg] at h, fun _ => by omega,
          fun h => by simp [BentTree.PruneVal.neg] at h⟩
      · rw [h1] at hih; simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero] at hih
        exact ⟨fun h => by simp [BentTree.PruneVal.neg] at h, fun _ => by omega,
          fun h => by simp [BentTree.PruneVal.neg] at h⟩
      -- (.constOne, .constZero): `A` is `.constOne`, `hQ_cost` gives `2^ℓ * K ≤ sum D₂`
      · have hq := hQ_cost (by rw [h2]; decide)
        exact ⟨fun h => by simp [BentTree.PruneVal.neg] at h, fun _ => by omega,
          fun h => by simp [BentTree.PruneVal.neg] at h⟩
      -- (.constOne, .constOne): `A` is `.constZero`! Both sides pay `2^ℓ * K` → `2^(ℓ+1) * K`!
      · rw [h1] at hih; simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero] at hih
        have hq := hQ_cost (by rw [h2]; decide)
        exact ⟨fun _ => by rw [pow_succ]; nlinarith,
          fun h => by simp [BentTree.PruneVal.neg] at h,
          fun h => by simp [BentTree.PruneVal.neg] at h⟩
      -- (.constOne, .alive): `A` is `.alive`, `F_ℓ` already paid `2^ℓ * K`!
      · rw [h1] at hih; simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero] at hih
        refine ⟨fun h => by simp [BentTree.PruneVal.neg] at h,
          fun h => by simp [BentTree.PruneVal.neg] at h, fun _ => ?_⟩
        have hle : (2 ^ ℓ - (((BentTree.leaf (2 ^ ℓ * K)).pruneTree D₂ b₂).2.map
            (BentTree.rightEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K)))).card) * K ≤ 2 ^ ℓ * K :=
          Nat.mul_le_mul_right K (Nat.sub_le _ _)
        exact le_trans hle (by omega)
      -- (.alive, .constZero): `A` is `.constOne`, `Q` paid `2^ℓ * K`!
      · have hq := hQ_cost (by rw [h2]; decide)
        exact ⟨fun h => by simp [BentTree.PruneVal.neg] at h, fun _ => by omega,
          fun h => by simp [BentTree.PruneVal.neg] at h⟩
      -- (.alive, .constOne): `A` is `.alive`, `Q` already paid `2^ℓ * K`!
      · have hq := hQ_cost (by rw [h2]; decide)
        refine ⟨fun h => by simp [BentTree.PruneVal.neg] at h,
          fun h => by simp [BentTree.PruneVal.neg] at h, fun _ => ?_⟩
        have hle : (2 ^ ℓ - (((towerTree ℓ K).pruneTree D₁ b₁).2.map
            (BentTree.leftEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K)))).card) * K ≤ 2 ^ ℓ * K :=
          Nat.mul_le_mul_right K (Nat.sub_le _ _)
        exact le_trans hle (by omega)
      -- (.alive, .alive): `A` is `.alive` with `S_1.card + 1` alive leaves!
      · rw [h1] at hih; simp only [↓reduceIte] at hih
        refine ⟨fun h => by simp [BentTree.PruneVal.neg] at h,
          fun h => by simp [BentTree.PruneVal.neg] at h, fun _ => ?_⟩
        have hdisj : Disjoint
            (((towerTree ℓ K).pruneTree D₁ b₁).2.map (BentTree.leftEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K))))
            (((BentTree.leaf (2 ^ ℓ * K)).pruneTree D₂ b₂).2.map
              (BentTree.rightEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K)))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
          rcases Finset.mem_map.mp hx2 with ⟨j, _, hEq⟩
          have hv := congrArg Fin.val hEq
          simp only [BentTree.leftEmb_val, BentTree.rightEmb_val] at hv
          omega
        change (2 ^ ℓ - (((towerTree ℓ K).pruneTree D₁ b₁).2.map
            (BentTree.leftEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K))) ∪
          ((BentTree.leaf (2 ^ ℓ * K)).pruneTree D₂ b₂).2.map
            (BentTree.rightEmb (towerTree ℓ K) (.leaf (2 ^ ℓ * K)))).card) * K ≤ _
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hQ_card h2]
        have hle : (2 ^ ℓ - (((towerTree ℓ K).pruneTree D₁ b₁).2.card + 1)) * K ≤
            (2 ^ ℓ - ((towerTree ℓ K).pruneTree D₁ b₁).2.card) * K :=
          Nat.mul_le_mul_right K (by omega)
        omega
    -- Now combine `towerTree (ℓ + 1) K = and A A`!
    let D' : Finset (Fin (A.and A).numLeaves) := D
    let b' : Fin (A.and A).numLeaves → F2 := b
    let DL : Finset (Fin A.numLeaves) := Finset.univ.filter (fun i => BentTree.leftEmb A A i ∈ D')
    let DR : Finset (Fin A.numLeaves) := Finset.univ.filter (fun j => BentTree.rightEmb A A j ∈ D')
    let bL : Fin A.numLeaves → F2 := fun i => b' (BentTree.leftEmb A A i)
    let bR : Fin A.numLeaves → F2 := fun j => b' (BentTree.rightEmb A A j)
    have hcost_tot : (∑ i ∈ D, (towerTree (ℓ + 1) K).leafSize i) =
        (∑ i ∈ DL, A.leafSize i) + (∑ j ∈ DR, A.leafSize j) := hsum_and A A D'
    rcases hA_bound DL bL with ⟨hL0, hL1, hLn⟩
    rcases hA_bound DR bR with ⟨hR0, hR1, hRn⟩
    have hresF : (towerTree (ℓ + 1) K).pruneTree D b =
        match (A.pruneTree DL bL).1, (A.pruneTree DR bR).1 with
        | .constZero, _ => (BentTree.PruneVal.constZero, ∅)
        | _, .constZero => (BentTree.PruneVal.constZero, ∅)
        | .constOne, o₂ => (o₂, (A.pruneTree DR bR).2.map (BentTree.rightEmb A A))
        | o₁, .constOne => (o₁, (A.pruneTree DL bL).2.map (BentTree.leftEmb A A))
        | .alive, .alive => (.alive, (A.pruneTree DL bL).2.map (BentTree.leftEmb A A) ∪
            (A.pruneTree DR bR).2.map (BentTree.rightEmb A A)) := rfl
    simp only [hcost_tot, hresF]
    cases oL : (A.pruneTree DL bL).1 <;> cases oR : (A.pruneTree DR bR).1 <;> dsimp only
    · -- (.constZero, .constZero)
      simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero]; have := hL0 oL; omega
    · -- (.constZero, .constOne)
      simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero]; have := hL0 oL; omega
    · -- (.constZero, .alive)
      simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero]; have := hL0 oL; omega
    · -- (.constOne, .constZero)
      simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero]; have := hR0 oR; omega
    · -- (.constOne, .constOne): both pay `2^ℓ * K` → `2^(ℓ+1) * K`!
      simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero]
      have := hL1 oL; have := hR1 oR; rw [pow_succ]; nlinarith
    · -- (.constOne, .alive): left pays `2^ℓ * K`, right pays `(2^ℓ - k_R) * K`!
      simp only [↓reduceIte]
      change (2 ^ (ℓ + 1) - ((A.pruneTree DR bR).2.map (BentTree.rightEmb A A)).card) * K ≤ _
      rw [Finset.card_map]
      have h1 := hL1 oL; have h2 := hRn oR
      have hsub : 2 ^ (ℓ + 1) - (A.pruneTree DR bR).2.card ≤
          2 ^ ℓ + (2 ^ ℓ - (A.pruneTree DR bR).2.card) := by rw [pow_succ]; omega
      calc (2 ^ (ℓ + 1) - (A.pruneTree DR bR).2.card) * K
          ≤ (2 ^ ℓ + (2 ^ ℓ - (A.pruneTree DR bR).2.card)) * K := Nat.mul_le_mul_right K hsub
        _ = 2 ^ ℓ * K + (2 ^ ℓ - (A.pruneTree DR bR).2.card) * K := by ring
        _ ≤ _ := Nat.add_le_add h1 h2
    · -- (.alive, .constZero)
      simp only [reduceCtorEq, ↓reduceIte, Nat.sub_zero]; have := hR0 oR; omega
    · -- (.alive, .constOne): symmetric!
      simp only [↓reduceIte]
      change (2 ^ (ℓ + 1) - ((A.pruneTree DL bL).2.map (BentTree.leftEmb A A)).card) * K ≤ _
      rw [Finset.card_map]
      have h1 := hLn oL; have h2 := hR1 oR
      have hsub : 2 ^ (ℓ + 1) - (A.pruneTree DL bL).2.card ≤
          (2 ^ ℓ - (A.pruneTree DL bL).2.card) + 2 ^ ℓ := by rw [pow_succ]; omega
      calc (2 ^ (ℓ + 1) - (A.pruneTree DL bL).2.card) * K
          ≤ ((2 ^ ℓ - (A.pruneTree DL bL).2.card) + 2 ^ ℓ) * K := Nat.mul_le_mul_right K hsub
        _ = (2 ^ ℓ - (A.pruneTree DL bL).2.card) * K + 2 ^ ℓ * K := by ring
        _ ≤ _ := Nat.add_le_add h1 h2
    · -- (.alive, .alive): `(2^ℓ - k_L) + (2^ℓ - k_R) ≥ 2^(ℓ+1) - (k_L + k_R)`!
      simp only [↓reduceIte]
      have h1 := hLn oL; have h2 := hRn oR
      have hdisj : Disjoint ((A.pruneTree DL bL).2.map (BentTree.leftEmb A A))
          ((A.pruneTree DR bR).2.map (BentTree.rightEmb A A)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨j, _, hEq⟩
        have hv := congrArg Fin.val hEq
        simp only [BentTree.leftEmb_val, BentTree.rightEmb_val] at hv
        omega
      have hcard_eq : ((A.pruneTree DL bL).2.map (BentTree.leftEmb A A) ∪
          (A.pruneTree DR bR).2.map (BentTree.rightEmb A A)).card =
          (A.pruneTree DL bL).2.card + (A.pruneTree DR bR).2.card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      change (2 ^ (ℓ + 1) - ((A.pruneTree DL bL).2.map (BentTree.leftEmb A A) ∪
          (A.pruneTree DR bR).2.map (BentTree.rightEmb A A)).card) * K ≤ _
      rw [hcard_eq]
      have hsub : 2 ^ (ℓ + 1) - ((A.pruneTree DL bL).2.card + (A.pruneTree DR bR).2.card) ≤
          (2 ^ ℓ - (A.pruneTree DL bL).2.card) + (2 ^ ℓ - (A.pruneTree DR bR).2.card) := by
        rw [pow_succ]; omega
      calc (2 ^ (ℓ + 1) - ((A.pruneTree DL bL).2.card + (A.pruneTree DR bR).2.card)) * K
          ≤ ((2 ^ ℓ - (A.pruneTree DL bL).2.card) + (2 ^ ℓ - (A.pruneTree DR bR).2.card)) * K :=
              Nat.mul_le_mul_right K hsub
        _ = (2 ^ ℓ - (A.pruneTree DL bL).2.card) * K + (2 ^ ℓ - (A.pruneTree DR bR).2.card) * K := by ring
        _ ≤ _ := Nat.add_le_add h1 h2

/-- Elementary integer helper: `k ^ 2 < 2 ^ k` for every `k ≥ 5`. -/
lemma sq_lt_two_pow_of_ge_five {k : ℕ} (hk : 5 ≤ k) : k ^ 2 < 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm5 : m < 5
    · have hm4 : m = 4 := by omega
      subst hm4; norm_num
    · have hm5' : 5 ≤ m := by omega
      have ihm := ih hm5'
      rw [pow_succ 2 m]
      nlinarith

/-- **Wave 2 Agent 2 — Theorem 2 (`readOnce_multiplicative_formula_c_r_lower_bound_refutes_poly_r`):**
1. *(Exact Finite-Integer Linear-Ramp Lower Bound Under ARBITRARY Cross-Block Mixing Equations):*
   For every `ℓ, K, r : ℕ` with `K > 2 * M_ℓ ^ 2` (`M_ℓ := 3 * 2 ^ ℓ - 2`) and `2 ≤ r`, the explicit
   read-once multiplicative formula `F_ℓ^(K) := (towerTree ℓ K).toFormula` satisfies:
     `2 ^ ℓ * K * max 0 (1 - (2 * r - 2) / 2 ^ (ℓ + 1)) - M_ℓ * (2 * M_ℓ ^ 2 + 1) ≤ c_r(F_ℓ^(K))`.
2. *(Complete Refutation of Wave 1 Conjecture A5 for EVERY `γ > 0` and EVERY `C > 0`):*
   For EVERY `C > 0` and EVERY `γ > 0`, there exist a read-once multiplicative formula `F` and
   an integer `r ≥ 2` such that `C * s(F) / r ^ γ < c_r(F)`! -/
theorem readOnce_multiplicative_formula_c_r_lower_bound_refutes_poly_r :
    (∀ (ℓ K r : ℕ), 2 * (3 * 2 ^ ℓ - 2) ^ 2 < K → 2 ≤ r →
      let F := (towerTree ℓ K).toFormula
      let M : ℕ := 3 * 2 ^ ℓ - 2
      (2 ^ ℓ : ℝ) * (K : ℝ) * max 0 (1 - ((2 * (r : ℝ) - 2) / (2 ^ (ℓ + 1) : ℝ))) -
        (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) ≤ (affDegCodim F.eval r : ℝ)) ∧
    (∀ (C γ : ℝ), 0 < C → 0 < γ →
      ∃ (F : ReadOnceMultFormula) (r : ℕ), 2 ≤ r ∧
        C * (F.andSize : ℝ) / ((r : ℝ) ^ γ) < (affDegCodim F.eval r : ℝ)) := by
  -- Part 1: Exact lower bound for every `(ℓ, K, r)` with `2 * M_ℓ^2 < K` and `2 ≤ r`!
  have hpart1 : ∀ (ℓ K r : ℕ), 2 * (3 * 2 ^ ℓ - 2) ^ 2 < K → 2 ≤ r →
      (2 ^ ℓ - (r - 1)) * K ≤
        affDegCodim (towerTree ℓ K).toFormula.eval r +
          (3 * 2 ^ ℓ - 2) * (2 * (3 * 2 ^ ℓ - 2) ^ 2) := by
    intro ℓ K r hK _
    have hK_all : ∀ i : Fin (towerTree ℓ K).numLeaves,
        2 * (towerTree ℓ K).numLeaves ^ 2 < (towerTree ℓ K).leafSize i := by
      intro i
      rw [towerTree_numLeaves]
      exact lt_of_lt_of_le hK (towerTree_leafSize_ge ℓ K i)
    obtain ⟨D, b, hcost_ub, halive_ub⟩ :=
      bentTree_mixing_immunity (towerTree ℓ K) hK_all
        (affDegCodim_spec (towerTree ℓ K).toFormula.eval r)
    have hcost_lb := towerTree_prune_deadCost_ge ℓ K D b
    have hk_le : (if ((towerTree ℓ K).pruneTree D b).1 = .alive then
        ((towerTree ℓ K).pruneTree D b).2.card else 0) ≤ r - 1 := by
      split_ifs with hn
      · exact halive_ub hn
      · exact Nat.zero_le _
    have hsub : 2 ^ ℓ - (r - 1) ≤
        2 ^ ℓ - (if ((towerTree ℓ K).pruneTree D b).1 = .alive then
          ((towerTree ℓ K).pruneTree D b).2.card else 0) := by omega
    have hcost_ub' : (∑ i ∈ D, (towerTree ℓ K).leafSize i) ≤
        affDegCodim (towerTree ℓ K).toFormula.eval r + (3 * 2 ^ ℓ - 2) * (2 * (3 * 2 ^ ℓ - 2) ^ 2) :=
      calc (∑ i ∈ D, (towerTree ℓ K).leafSize i)
          ≤ affDegCodim (towerTree ℓ K).toFormula.eval r +
              (towerTree ℓ K).numLeaves * (2 * (towerTree ℓ K).numLeaves ^ 2) := hcost_ub
        _ = affDegCodim (towerTree ℓ K).toFormula.eval r +
              (3 * 2 ^ ℓ - 2) * (2 * (3 * 2 ^ ℓ - 2) ^ 2) := by rw [towerTree_numLeaves]
    exact le_trans (Nat.mul_le_mul_right K hsub) (le_trans hcost_lb hcost_ub')
  have hpart1_real : ∀ (ℓ K r : ℕ), 2 * (3 * 2 ^ ℓ - 2) ^ 2 < K → 2 ≤ r →
      let F := (towerTree ℓ K).toFormula
      let M : ℕ := 3 * 2 ^ ℓ - 2
      (2 ^ ℓ : ℝ) * (K : ℝ) * max 0 (1 - ((2 * (r : ℝ) - 2) / (2 ^ (ℓ + 1) : ℝ))) -
        (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) ≤ (affDegCodim F.eval r : ℝ) := by
    intro ℓ K r hK hr
    dsimp only
    set M := 3 * 2 ^ ℓ - 2
    by_cases hrl : r - 1 < 2 ^ ℓ
    · have hnat := hpart1 ℓ K r hK hr
      have hreal : ((2 ^ ℓ - (r - 1) : ℕ) : ℝ) * (K : ℝ) ≤
          (affDegCodim (towerTree ℓ K).toFormula.eval r : ℝ) + (M : ℝ) * (2 * (M : ℝ) ^ 2) := by
        exact_mod_cast hnat
      have hcast_sub : ((2 ^ ℓ - (r - 1) : ℕ) : ℝ) = (2 ^ ℓ : ℝ) - ((r : ℝ) - 1) := by
        rw [Nat.cast_sub (le_of_lt hrl), Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
      have hpos2 : (0 : ℝ) < (2 ^ ℓ : ℝ) := by positivity
      have hrat : 1 - (2 * (r : ℝ) - 2) / (2 ^ (ℓ + 1) : ℝ) =
          ((2 ^ ℓ : ℝ) - ((r : ℝ) - 1)) / (2 ^ ℓ : ℝ) := by
        rw [pow_succ]; field_simp
      have hnn : 0 ≤ ((2 ^ ℓ : ℝ) - ((r : ℝ) - 1)) / (2 ^ ℓ : ℝ) := by
        apply div_nonneg _ (le_of_lt hpos2)
        have : (r : ℝ) - 1 ≤ (2 ^ ℓ : ℝ) := by
          have : r - 1 ≤ 2 ^ ℓ := le_of_lt hrl
          have h1 : ((r - 1 : ℕ) : ℝ) ≤ (2 ^ ℓ : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by omega : 1 ≤ r)] at h1; simpa using h1
        linarith
      rw [hrat, max_eq_right hnn]
      have hcancel : (2 ^ ℓ : ℝ) * (K : ℝ) * (((2 ^ ℓ : ℝ) - ((r : ℝ) - 1)) / (2 ^ ℓ : ℝ)) =
          ((2 ^ ℓ : ℝ) - ((r : ℝ) - 1)) * (K : ℝ) := by field_simp
      rw [hcancel, ← hcast_sub]
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hMexp : (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) = (M : ℝ) * (2 * (M : ℝ) ^ 2) + (M : ℝ) := by ring
      linarith
    · have hge : (2 ^ ℓ : ℝ) ≤ (r : ℝ) - 1 := by
        have h1 : 2 ^ ℓ ≤ r - 1 := Nat.le_of_not_lt hrl
        have h2 : (2 ^ ℓ : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega : 1 ≤ r)] at h2; simpa using h2
      have hle0 : 1 - (2 * (r : ℝ) - 2) / (2 ^ (ℓ + 1) : ℝ) ≤ 0 := by
        have hpos : (0 : ℝ) < (2 ^ (ℓ + 1) : ℝ) := by positivity
        rw [sub_nonpos, one_le_div hpos, pow_succ]
        linarith
      rw [max_eq_left hle0, mul_zero, zero_sub]
      have hMnn : (0 : ℝ) ≤ (M : ℝ) * (2 * (M : ℝ) ^ 2 + 1) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) (affDegCodim (towerTree ℓ K).toFormula.eval r)]
  refine ⟨hpart1_real, fun C γ hC hγ => ?_⟩
  -- Part 2: For any `C > 0, γ > 0`, pick `m := ⌈1/γ⌉ + 1`, `t := ⌈8*C*m + 16*C⌉ + 6`, `ℓ := m * t + 1`, `r := 2^(m*t) + 1`!
  let m : ℕ := Nat.ceil (1 / γ) + 1
  have hm_pos : 1 ≤ m := by omega
  have hmg : (1 : ℝ) ≤ (m : ℝ) * γ := by
    have h1 : 1 / γ ≤ (Nat.ceil (1 / γ) : ℝ) := Nat.le_ceil (1 / γ)
    have h2 : (Nat.ceil (1 / γ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ _
    have h3 : 1 / γ ≤ (m : ℝ) := le_trans h1 h2
    calc (1 : ℝ) = (1 / γ) * γ := by field_simp
      _ ≤ (m : ℝ) * γ := mul_le_mul_of_nonneg_right h3 (le_of_lt hγ)
  let A : ℕ := Nat.ceil (8 * C * (m : ℝ) + 16 * C) + 1
  let t : ℕ := A + 5
  have ht5 : 5 ≤ t := by omega
  have hAt_lt : 8 * C * ((m * t + 2 : ℕ) : ℝ) < (2 ^ t : ℝ) := by
    have hA_ge : 8 * C * (m : ℝ) + 16 * C ≤ (A : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have h1 : 8 * C * ((m * t + 2 : ℕ) : ℝ) ≤ (A : ℝ) * (t : ℝ) := by
      push_cast
      nlinarith
    have h2 : (A : ℝ) * (t : ℝ) < (t : ℝ) ^ 2 := by
      have hAt : (A : ℝ) < (t : ℝ) := by exact_mod_cast (show A < t by omega)
      nlinarith
    have h3 : ((t ^ 2 : ℕ) : ℝ) < ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast sq_lt_two_pow_of_ge_five ht5
    push_cast at h3
    linarith
  let ℓ : ℕ := m * t + 1
  have hℓ2 : 2 ≤ ℓ := by
    have : 1 * 5 ≤ m * t := Nat.mul_le_mul hm_pos ht5
    omega
  let r : ℕ := 2 ^ (m * t) + 1
  have hr2 : 2 ≤ r := by
    have : 1 ≤ 2 ^ (m * t) := Nat.one_le_pow _ 2 (by norm_num)
    omega
  let M : ℕ := 3 * 2 ^ ℓ - 2
  let K : ℕ := 4 * M * (2 * M ^ 2 + 1) + 4
  have hK_gt : 2 * M ^ 2 < K := by
    have hM1 : 1 ≤ M := by
      have : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by norm_num)
      dsimp only [M]; omega
    dsimp only [K]; nlinarith
  have hK1 : 1 ≤ K := by omega
  let F := (towerTree ℓ K).toFormula
  refine ⟨F, r, hr2, ?_⟩
  -- Lower bound on `affDegCodim F.eval r`: `≥ 2 ^ (ℓ - 2) * K`!
  have hcr_nat : 2 ^ (ℓ - 2) * K ≤ affDegCodim F.eval r := by
    have hnat := hpart1 ℓ K r hK_gt hr2
    have hsub : 2 ^ ℓ - (r - 1) = 2 ^ (m * t) := by
      have hℓ_eq : ℓ = m * t + 1 := rfl
      have hr_sub : r - 1 = 2 ^ (m * t) := by dsimp only [r]; omega
      rw [hℓ_eq, hr_sub, pow_succ]; omega
    have h2pow : 2 ^ (m * t) = 2 * 2 ^ (ℓ - 2) := by
      have h1 : ℓ - 2 + 1 = m * t := by dsimp only [ℓ]; omega
      rw [← h1, pow_succ]; ring
    have hM_le : M * (2 * M ^ 2) ≤ 2 ^ (ℓ - 2) * K := by
      have hpow1 : 1 ≤ 2 ^ (ℓ - 2) := Nat.one_le_pow _ 2 (by norm_num)
      have hMK : M * (2 * M ^ 2) ≤ K := by dsimp only [K]; nlinarith
      calc M * (2 * M ^ 2) = 1 * (M * (2 * M ^ 2)) := (one_mul _).symm
        _ ≤ 2 ^ (ℓ - 2) * K := Nat.mul_le_mul hpow1 hMK
    rw [hsub, h2pow] at hnat
    have hmul2 : 2 * 2 ^ (ℓ - 2) * K = 2 ^ (ℓ - 2) * K + 2 ^ (ℓ - 2) * K := by ring
    change 2 * 2 ^ (ℓ - 2) * K ≤ affDegCodim F.eval r + M * (2 * M ^ 2) at hnat
    rw [hmul2] at hnat
    omega
  -- Upper bound on `F.andSize`: `≤ 8 * (ℓ + 1) * (2 ^ (ℓ - 2) * K)`!
  have hs_nat : F.andSize ≤ 8 * (ℓ + 1) * (2 ^ (ℓ - 2) * K) := by
    have hs_eq : F.andSize = 2 ^ ℓ * (ℓ + 1) * K + 3 * (2 ^ ℓ - 1) := towerTree_andSize ℓ hK1
    have hpow4 : 2 ^ ℓ = 4 * 2 ^ (ℓ - 2) := by
      have : 2 ^ 2 * 2 ^ (ℓ - 2) = 2 ^ (2 + (ℓ - 2)) := (pow_add 2 2 (ℓ - 2)).symm
      rw [show 2 + (ℓ - 2) = ℓ by omega] at this
      simpa using this.symm
    have hrem : 3 * (2 ^ ℓ - 1) ≤ 2 ^ ℓ * (ℓ + 1) * K := by
      have h1 : 3 ≤ (ℓ + 1) * K := by nlinarith
      calc 3 * (2 ^ ℓ - 1) ≤ 3 * 2 ^ ℓ := Nat.mul_le_mul_left 3 (Nat.sub_le _ _)
        _ = 2 ^ ℓ * 3 := by ring
        _ ≤ 2 ^ ℓ * ((ℓ + 1) * K) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ ℓ * (ℓ + 1) * K := by ring
    rw [hs_eq]
    calc 2 ^ ℓ * (ℓ + 1) * K + 3 * (2 ^ ℓ - 1)
        ≤ 2 ^ ℓ * (ℓ + 1) * K + 2 ^ ℓ * (ℓ + 1) * K := Nat.add_le_add_left hrem _
      _ = 2 * 2 ^ ℓ * (ℓ + 1) * K := by ring
      _ = 8 * (ℓ + 1) * (2 ^ (ℓ - 2) * K) := by rw [hpow4]; ring
  -- Lower bound on `(r : ℝ) ^ γ`: `≥ 2 ^ t > 8 * C * (ℓ + 1)`!
  have hr_pow : (2 ^ t : ℝ) ≤ (r : ℝ) ^ γ := by
    have h2mt_le_r : ((2 ^ (m * t) : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (show 2 ^ (m * t) ≤ r by dsimp only [r]; omega)
    have h2mt_pos : (0 : ℝ) ≤ ((2 ^ (m * t) : ℕ) : ℝ) := by positivity
    have hstep1 : ((2 ^ (m * t) : ℕ) : ℝ) ^ γ ≤ (r : ℝ) ^ γ :=
      Real.rpow_le_rpow h2mt_pos h2mt_le_r (le_of_lt hγ)
    have hstep2 : (2 ^ t : ℝ) ≤ ((2 ^ (m * t) : ℕ) : ℝ) ^ γ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (m * t),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) t]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hcast : ((m * t : ℕ) : ℝ) * γ = (t : ℝ) * ((m : ℝ) * γ) := by push_cast; ring
      rw [hcast]
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      nlinarith
    exact le_trans hstep2 hstep1
  have hr_pow_pos : (0 : ℝ) < (r : ℝ) ^ γ := lt_of_lt_of_le (by positivity) hr_pow
  have hB_pos : (0 : ℝ) < ((2 ^ (ℓ - 2) * K : ℕ) : ℝ) := by
    have : 0 < 2 ^ (ℓ - 2) * K := Nat.mul_pos (pow_pos (by norm_num) _) hK1
    exact_mod_cast this
  have hs_real : (F.andSize : ℝ) ≤ 8 * ((m * t + 2 : ℕ) : ℝ) * ((2 ^ (ℓ - 2) * K : ℕ) : ℝ) := by
    have hℓ1 : ℓ + 1 = m * t + 2 := rfl
    rw [hℓ1] at hs_nat
    exact_mod_cast hs_nat
  have hcr_real : ((2 ^ (ℓ - 2) * K : ℕ) : ℝ) ≤ (affDegCodim F.eval r : ℝ) := by
    exact_mod_cast hcr_nat
  rw [div_lt_iff₀ hr_pow_pos]
  calc C * (F.andSize : ℝ)
      ≤ C * (8 * ((m * t + 2 : ℕ) : ℝ) * ((2 ^ (ℓ - 2) * K : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hs_real (le_of_lt hC)
    _ = (8 * C * ((m * t + 2 : ℕ) : ℝ)) * ((2 ^ (ℓ - 2) * K : ℕ) : ℝ) := by ring
    _ < (2 ^ t : ℝ) * ((2 ^ (ℓ - 2) * K : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_right hAt_lt hB_pos
    _ ≤ (r : ℝ) ^ γ * ((2 ^ (ℓ - 2) * K : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hr_pow (le_of_lt hB_pos)
    _ ≤ (r : ℝ) ^ γ * (affDegCodim F.eval r : ℝ) :=
        mul_le_mul_of_nonneg_left hcr_real (le_of_lt hr_pow_pos)
    _ = (affDegCodim F.eval r : ℝ) * (r : ℝ) ^ γ := by ring

end ReadOnceTheorem2

end CutSinkAndReadOnce
