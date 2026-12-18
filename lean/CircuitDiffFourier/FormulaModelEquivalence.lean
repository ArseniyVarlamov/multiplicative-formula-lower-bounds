import Mathlib.Tactic
import CircuitDiffFourier.PureBinaryEntropySqrtLogAndMooreDetMultiOutputBounds

/-!
# Track 15 Publication Polish: `B_2-Formula ∘ XOR` Model Equivalence, Fan-Out-1 Circuit Equivalence, and Exact `L^∧(IP_{2m}) ≤ m`

This module formalizes three clean publication-grade model bridges for Track 15's
multiplicative formula lower bounds (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats` overrides, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Textbook `B_2-Formula ∘ XOR` (`B2XorFormula`) ↔ `SharedMultFormula`:**
   - Every binary Boolean gate `b : Bool → Bool → Bool` decomposes over `𝔽₂` into an
     affine combination plus at most one AND gate (`isMultGate b`).
   - Every `B2XorFormula` compiles to an equivalent `SharedMultFormula` with
     `andSize ≤ multSize ≤ gateSize = leafSize - 1`.
   - Conversely, every `SharedMultFormula` compiles to an equivalent `B2XorFormula` with
     **exact** `multSize = andSize`, total binary gate count `gateSize ≤ 2 * andSize`,
     and affine leaf count `leafSize ≤ 2 * andSize + 1`.
   - Direct lift `b2XorFormula_elemSymm_sqrt_log_no_loglog` of Module 36's
     `Ω(n √(log n))` lower bound to standard `B_2-Formula ∘ XOR`.
2. **Fan-Out-1 `AndXorCircuit` ↔ `SharedMultFormula`:**
   - Exact equivalence between `SharedMultFormula` of `andSize = s` and `AndXorCircuit K s`
     whose every AND gate has total out-degree (fan-out) at most `1`.
3. **Exact Upper Bound `L^∧(IP_{2m}) ≤ m` (`innerProduct_formula_multSize_le`):**
   - Explicit `SharedMultFormula` and `B2XorFormula` computing `IP_{2m}(z) = ∑_{i < m} z_{2i} z_{2i+1}`
     using exactly `m = (2m) / 2` AND gates (and `2m` leaves for `m ≥ 1`), formally separating
     `B_2-Formula ∘ XOR` (free internal XORs at every depth) from Tal's `U_2-Formula ∘ XOR`
     (STOC 2017), where `IP_{2m}` requires `Ω(m² / log² m)` leaves.
-/

namespace FormulaModelEquivalence

open scoped BigOperators
open Finset QuarticTraceMC SharedFormulaAndTwoCNF HeavyLightSqrtLogAndPfaffian
  PureBinaryEntropyAndMooreDet

universe u

/-! ============================================================================
    PART 1: EXPLICIT `B2XorFormula` (`B_2-Formula ∘ XOR`) & EXACT EQUIVALENCE
    ============================================================================ -/

section Part1_B2XorFormula

/-- Convert an element of `𝔽₂ = ZMod 2` to `Bool` (`1 ↦ true`, `0 ↦ false`). -/
def f2ToBool (x : F2) : Bool := decide (x = 1)

/-- Convert `Bool` to `𝔽₂ = ZMod 2` (`true ↦ 1`, `false ↦ 0`). -/
def boolToF2 (b : Bool) : F2 := if b then 1 else 0

@[simp] lemma boolToF2_f2ToBool (x : F2) : boolToF2 (f2ToBool x) = x := by
  rcases f2_eq_zero_or_one x with rfl | rfl <;> decide

@[simp] lemma f2ToBool_boolToF2 (b : Bool) : f2ToBool (boolToF2 b) = b := by
  cases b <;> decide

/-- Constant term `c₀ = b(0, 0)` in the `𝔽₂`-ANF of a binary Boolean connective `b`. -/
def b2Const (b : Bool → Bool → Bool) : F2 :=
  boolToF2 (b false false)

/-- Linear `x`-coefficient `c₁ = b(1, 0) + b(0, 0)` in the `𝔽₂`-ANF of `b`. -/
def b2CoeffX (b : Bool → Bool → Bool) : F2 :=
  boolToF2 (b true false) + b2Const b

/-- Linear `y`-coefficient `c₂ = b(0, 1) + b(0, 0)` in the `𝔽₂`-ANF of `b`. -/
def b2CoeffY (b : Bool → Bool → Bool) : F2 :=
  boolToF2 (b false true) + b2Const b

/-- Quadratic `xy`-coefficient `c₃ = b(0, 0) + b(1, 0) + b(0, 1) + b(1, 1)` in the `𝔽₂`-ANF of `b`. -/
def b2CoeffXY (b : Bool → Bool → Bool) : F2 :=
  boolToF2 (b true true) + boolToF2 (b true false) +
    boolToF2 (b false true) + boolToF2 (b false false)

/-- Whether a binary Boolean gate `b ∈ B_2` is non-affine (multiplicative), i.e. has `xy`-term `1`. -/
def isMultGate (b : Bool → Bool → Bool) : Bool :=
  decide (b2CoeffXY b = 1)

lemma isMultGate_and : isMultGate and = true := by decide
lemma isMultGate_xor : isMultGate xor = false := by decide

/-- Exact algebraic normal form (ANF) identity for every binary Boolean gate `b : Bool → Bool → Bool`. -/
lemma b2_anf_eval (b : Bool → Bool → Bool) (x y : F2) :
    boolToF2 (b (f2ToBool x) (f2ToBool y)) =
      b2Const b + b2CoeffX b * x + b2CoeffY b * y + b2CoeffXY b * (x * y) := by
  rcases f2_eq_zero_or_one x with rfl | rfl <;>
  rcases f2_eq_zero_or_one y with rfl | rfl
  · simp [f2ToBool, b2Const]
  · change boolToF2 (b false true) =
      b2Const b + b2CoeffX b * 0 + b2CoeffY b * 1 + b2CoeffXY b * (0 * 1)
    simp only [mul_zero, mul_one, add_zero, b2CoeffY, b2Const]
    have h0 := f2_add_self (boolToF2 (b false false))
    calc boolToF2 (b false true)
        = boolToF2 (b false true) + (boolToF2 (b false false) + boolToF2 (b false false)) := by
            rw [h0, add_zero]
      _ = boolToF2 (b false false) + (boolToF2 (b false true) + boolToF2 (b false false)) := by ring
  · change boolToF2 (b true false) =
      b2Const b + b2CoeffX b * 1 + b2CoeffY b * 0 + b2CoeffXY b * (1 * 0)
    simp only [mul_zero, mul_one, add_zero, b2CoeffX, b2Const]
    have h0 := f2_add_self (boolToF2 (b false false))
    calc boolToF2 (b true false)
        = boolToF2 (b true false) + (boolToF2 (b false false) + boolToF2 (b false false)) := by
            rw [h0, add_zero]
      _ = boolToF2 (b false false) + (boolToF2 (b true false) + boolToF2 (b false false)) := by ring
  · change boolToF2 (b true true) =
      b2Const b + b2CoeffX b * 1 + b2CoeffY b * 1 + b2CoeffXY b * (1 * 1)
    simp only [mul_one, b2Const, b2CoeffX, b2CoeffY, b2CoeffXY]
    have h00 := f2_add_self (boolToF2 (b false false))
    have h10 := f2_add_self (boolToF2 (b true false))
    have h01 := f2_add_self (boolToF2 (b false true))
    calc boolToF2 (b true true)
        = boolToF2 (b true true) +
            (boolToF2 (b false false) + boolToF2 (b false false)) +
            (boolToF2 (b false false) + boolToF2 (b false false)) +
            (boolToF2 (b true false) + boolToF2 (b true false)) +
            (boolToF2 (b false true) + boolToF2 (b false true)) := by
              rw [h00, h10, h01]; ring
      _ = boolToF2 (b false false) + (boolToF2 (b true false) + boolToF2 (b false false)) +
            (boolToF2 (b false true) + boolToF2 (b false false)) +
            (boolToF2 (b true true) + boolToF2 (b true false) +
              boolToF2 (b false true) + boolToF2 (b false false)) := by ring

/-- Every non-affine binary gate `b ∈ B_2` factors as a single product of shifted inputs plus a constant. -/
lemma b2_mult_factorization (b : Bool → Bool → Bool) (h : b2CoeffXY b = 1) (x y : F2) :
    boolToF2 (b (f2ToBool x) (f2ToBool y)) =
      (b2Const b + b2CoeffX b * b2CoeffY b) + (x + b2CoeffY b) * (y + b2CoeffX b) := by
  rw [b2_anf_eval b x y, h, one_mul]
  have hcc := f2_add_self (b2CoeffX b * b2CoeffY b)
  calc b2Const b + b2CoeffX b * x + b2CoeffY b * y + x * y
      = b2Const b + b2CoeffX b * x + b2CoeffY b * y + x * y +
          (b2CoeffX b * b2CoeffY b + b2CoeffX b * b2CoeffY b) := by rw [hcc, add_zero]
    _ = (b2Const b + b2CoeffX b * b2CoeffY b) + (x + b2CoeffY b) * (y + b2CoeffX b) := by ring

/-- Standard textbook `B_2-Formula ∘ XOR` over an `𝔽₂`-vector space `K`:
leaves are arbitrary affine functionals `L x + c` (parity gates over all variables plus constants),
and internal nodes are arbitrary binary Boolean gates `b : Bool → Bool → Bool` in the full binary basis `B_2`. -/
inductive B2XorFormula (K : Type u) [AddCommGroup K] [Module F2 K] : Type u
  | aff (L : K →ₗ[F2] F2) (c : F2) : B2XorFormula K
  | gate (b : Bool → Bool → Bool) (F₁ F₂ : B2XorFormula K) : B2XorFormula K

namespace B2XorFormula

variable {K : Type u} [AddCommGroup K] [Module F2 K]

/-- Boolean evaluation `K → 𝔽₂` of a `B_2-Formula ∘ XOR`. -/
def eval : B2XorFormula K → K → F2
  | .aff L c, x => L x + c
  | .gate b F₁ F₂, x => boolToF2 (b (f2ToBool (F₁.eval x)) (f2ToBool (F₂.eval x)))

/-- Multiplicative size of a `B2XorFormula`: number of non-affine (multiplicative) `B_2`-gates.
Affine leaves and all 8 affine binary connectives (including `XOR` and `XNOR`) have cost `0`;
all 8 non-affine binary connectives (including `AND`, `OR`, `NAND`, `NOR`) have cost `1`. -/
def multSize : B2XorFormula K → ℕ
  | .aff _ _ => 0
  | .gate b F₁ F₂ => F₁.multSize + F₂.multSize + (if isMultGate b then 1 else 0)

/-- Total number of internal binary `B_2`-gates (counting both multiplicative and affine gates). -/
def gateSize : B2XorFormula K → ℕ
  | .aff _ _ => 0
  | .gate _ F₁ F₂ => F₁.gateSize + F₂.gateSize + 1

/-- Textbook formula leaf size: total number of affine (parity) leaves. -/
def leafSize : B2XorFormula K → ℕ
  | .aff _ _ => 1
  | .gate _ F₁ F₂ => F₁.leafSize + F₂.leafSize

lemma leafSize_eq_gateSize_add_one (F : B2XorFormula K) :
    F.leafSize = F.gateSize + 1 := by
  induction F with
  | aff _ _ => rfl
  | gate _ _ _ ih₁ ih₂ => simp only [leafSize, gateSize, ih₁, ih₂]; omega

lemma multSize_le_gateSize (F : B2XorFormula K) :
    F.multSize ≤ F.gateSize := by
  induction F with
  | aff _ _ => exact le_rfl
  | gate b _ _ ih₁ ih₂ =>
    simp only [multSize, gateSize]
    cases isMultGate b <;> simp <;> omega

/-- Compile any `B2XorFormula K` into an equivalent `SharedMultFormula K` without increasing
multiplicative gate count. -/
def toShared : B2XorFormula K → SharedMultFormula K
  | .aff L c => .aff L c
  | .gate b F₁ F₂ =>
    let S₁ := F₁.toShared
    let S₂ := F₂.toShared
    let c₀ := b2Const b
    let c₁ := b2CoeffX b
    let c₂ := b2CoeffY b
    if isMultGate b then
      .xor (.aff 0 (c₀ + c₁ * c₂)) (.mul (.xor S₁ (.aff 0 c₂)) (.xor S₂ (.aff 0 c₁)))
    else if c₁ = 1 then
      if c₂ = 1 then .xor (.aff 0 c₀) (.xor S₁ S₂)
      else .xor (.aff 0 c₀) S₁
    else
      if c₂ = 1 then .xor (.aff 0 c₀) S₂
      else .aff 0 c₀

lemma toShared_eval (F : B2XorFormula K) (x : K) :
    F.toShared.eval x = F.eval x := by
  induction F with
  | aff L c => rfl
  | gate b F₁ F₂ ih₁ ih₂ =>
    simp only [toShared, eval]
    split_ifs with hm hc1 hc2 hc2
    · have hxy : b2CoeffXY b = 1 := of_decide_eq_true hm
      simp only [SharedMultFormula.eval, LinearMap.zero_apply, zero_add, ih₁, ih₂]
      exact (b2_mult_factorization b hxy (F₁.eval x) (F₂.eval x)).symm
    · have hxy : b2CoeffXY b = 0 :=
        (f2_eq_zero_or_one _).resolve_right (of_decide_eq_false (Bool.eq_false_iff.mpr hm))
      simp only [SharedMultFormula.eval, LinearMap.zero_apply, zero_add, ih₁, ih₂]
      rw [b2_anf_eval b (F₁.eval x) (F₂.eval x), hxy, hc1, hc2]; ring
    · have hxy : b2CoeffXY b = 0 :=
        (f2_eq_zero_or_one _).resolve_right (of_decide_eq_false (Bool.eq_false_iff.mpr hm))
      have hc2' : b2CoeffY b = 0 := (f2_eq_zero_or_one _).resolve_right hc2
      simp only [SharedMultFormula.eval, LinearMap.zero_apply, zero_add, ih₁]
      rw [b2_anf_eval b (F₁.eval x) (F₂.eval x), hxy, hc1, hc2']; ring
    · have hxy : b2CoeffXY b = 0 :=
        (f2_eq_zero_or_one _).resolve_right (of_decide_eq_false (Bool.eq_false_iff.mpr hm))
      have hc1' : b2CoeffX b = 0 := (f2_eq_zero_or_one _).resolve_right hc1
      simp only [SharedMultFormula.eval, LinearMap.zero_apply, zero_add, ih₂]
      rw [b2_anf_eval b (F₁.eval x) (F₂.eval x), hxy, hc1', hc2]; ring
    · have hxy : b2CoeffXY b = 0 :=
        (f2_eq_zero_or_one _).resolve_right (of_decide_eq_false (Bool.eq_false_iff.mpr hm))
      have hc1' : b2CoeffX b = 0 := (f2_eq_zero_or_one _).resolve_right hc1
      have hc2' : b2CoeffY b = 0 := (f2_eq_zero_or_one _).resolve_right hc2
      simp only [SharedMultFormula.eval, LinearMap.zero_apply, zero_add]
      rw [b2_anf_eval b (F₁.eval x) (F₂.eval x), hxy, hc1', hc2']; ring

lemma toShared_andSize_le (F : B2XorFormula K) :
    F.toShared.andSize ≤ F.multSize := by
  induction F with
  | aff _ _ => exact le_rfl
  | gate b F₁ F₂ ih₁ ih₂ =>
    simp only [toShared, multSize]
    split_ifs <;> simp [SharedMultFormula.andSize] <;> omega

lemma toShared_andSize_le_gateSize (F : B2XorFormula K) :
    F.toShared.andSize ≤ F.gateSize :=
  le_trans F.toShared_andSize_le F.multSize_le_gateSize

lemma toShared_andSize_add_one_le_leafSize (F : B2XorFormula K) :
    F.toShared.andSize + 1 ≤ F.leafSize := by
  rw [F.leafSize_eq_gateSize_add_one]
  exact Nat.add_le_add_right F.toShared_andSize_le_gateSize 1

/-- Predicate stating that every internal gate of `F` lies in `{AND, XOR}`. -/
def IsAndXorOnly : B2XorFormula K → Prop
  | .aff _ _ => True
  | .gate b F₁ F₂ => (b = and ∨ b = xor) ∧ F₁.IsAndXorOnly ∧ F₂.IsAndXorOnly

lemma toShared_andSize_eq_of_isAndXorOnly {F : B2XorFormula K} (h : F.IsAndXorOnly) :
    F.toShared.andSize = F.multSize := by
  induction F with
  | aff _ _ => rfl
  | gate b F₁ F₂ ih₁ ih₂ =>
    rcases h with ⟨hb, h1, h2⟩
    rcases hb with rfl | rfl
    · simp [toShared, multSize, isMultGate_and, SharedMultFormula.andSize, ih₁ h1, ih₂ h2]
    · have hcx : b2CoeffX xor = 1 := by decide
      have hcy : b2CoeffY xor = 1 := by decide
      simp [toShared, multSize, isMultGate_xor, hcx, hcy, SharedMultFormula.andSize,
        ih₁ h1, ih₂ h2]

end B2XorFormula

/-- Direct embedding of `SharedMultFormula K` into `B2XorFormula K` using only `{AND, XOR}` gates,
preserving evaluation and exact multiplicative size. -/
def sharedToB2XorRaw {K : Type u} [AddCommGroup K] [Module F2 K] :
    SharedMultFormula K → B2XorFormula K
  | .aff L c => .aff L c
  | .xor F₁ F₂ => .gate xor (sharedToB2XorRaw F₁) (sharedToB2XorRaw F₂)
  | .mul F₁ F₂ => .gate and (sharedToB2XorRaw F₁) (sharedToB2XorRaw F₂)

lemma sharedToB2XorRaw_eval {K : Type u} [AddCommGroup K] [Module F2 K]
    (F : SharedMultFormula K) (x : K) :
    (sharedToB2XorRaw F).eval x = F.eval x := by
  induction F with
  | aff _ _ => rfl
  | xor F₁ F₂ ih₁ ih₂ =>
    simp only [sharedToB2XorRaw, B2XorFormula.eval, SharedMultFormula.eval, ih₁, ih₂]
    rcases f2_eq_zero_or_one (F₁.eval x) with h1 | h1 <;>
    rcases f2_eq_zero_or_one (F₂.eval x) with h2 | h2 <;>
    rw [h1, h2] <;> decide
  | mul F₁ F₂ ih₁ ih₂ =>
    simp only [sharedToB2XorRaw, B2XorFormula.eval, SharedMultFormula.eval, ih₁, ih₂]
    rcases f2_eq_zero_or_one (F₁.eval x) with h1 | h1 <;>
    rcases f2_eq_zero_or_one (F₂.eval x) with h2 | h2 <;>
    rw [h1, h2] <;> decide

lemma sharedToB2XorRaw_multSize {K : Type u} [AddCommGroup K] [Module F2 K]
    (F : SharedMultFormula K) :
    (sharedToB2XorRaw F).multSize = F.andSize := by
  induction F with
  | aff _ _ => rfl
  | xor _ _ ih₁ ih₂ =>
    simp [sharedToB2XorRaw, B2XorFormula.multSize, isMultGate_xor, SharedMultFormula.andSize, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ =>
    simp [sharedToB2XorRaw, B2XorFormula.multSize, isMultGate_and, SharedMultFormula.andSize, ih₁, ih₂]

lemma sharedToB2XorRaw_isAndXorOnly {K : Type u} [AddCommGroup K] [Module F2 K]
    (F : SharedMultFormula K) :
    (sharedToB2XorRaw F).IsAndXorOnly := by
  induction F with
  | aff _ _ => trivial
  | xor _ _ ih₁ ih₂ => exact ⟨Or.inr rfl, ih₁, ih₂⟩
  | mul _ _ ih₁ ih₂ => exact ⟨Or.inl rfl, ih₁, ih₂⟩

private lemma b2_xor_eval {K : Type u} [AddCommGroup K] [Module F2 K]
    (G₁ G₂ : B2XorFormula K) (x : K) :
    (B2XorFormula.gate xor G₁ G₂).eval x = G₁.eval x + G₂.eval x := by
  simp only [B2XorFormula.eval]
  rcases f2_eq_zero_or_one (G₁.eval x) with h1 | h1 <;>
  rcases f2_eq_zero_or_one (G₂.eval x) with h2 | h2 <;>
  rw [h1, h2] <;> decide

private lemma b2_and_eval {K : Type u} [AddCommGroup K] [Module F2 K]
    (G₁ G₂ : B2XorFormula K) (x : K) :
    (B2XorFormula.gate and G₁ G₂).eval x = G₁.eval x * G₂.eval x := by
  simp only [B2XorFormula.eval]
  rcases f2_eq_zero_or_one (G₁.eval x) with h1 | h1 <;>
  rcases f2_eq_zero_or_one (G₂.eval x) with h2 | h2 <;>
  rw [h1, h2] <;> decide

private lemma exists_compact_b2Xor_pairList {K : Type u} [AddCommGroup K] [Module F2 K] :
    ∀ (ts : List (SharedMultFormula K × SharedMultFormula K)),
      (∀ p ∈ ts, ∃ G : B2XorFormula K,
        (∀ x, G.eval x = p.1.eval x * p.2.eval x) ∧
        G.multSize = SharedMultFormula.pairSize p ∧
        G.leafSize ≤ 2 * SharedMultFormula.pairSize p ∧
        G.IsAndXorOnly) →
      ts ≠ [] →
      ∃ G : B2XorFormula K,
        (∀ x, G.eval x = SharedMultFormula.evalPairList ts x) ∧
        G.multSize = SharedMultFormula.sumPairSize ts ∧
        G.leafSize ≤ 2 * SharedMultFormula.sumPairSize ts ∧
        G.IsAndXorOnly := by
  intro ts
  induction ts with
  | nil => intro _ hne; exact absurd rfl hne
  | cons p rest ih =>
    intro hmem _
    obtain ⟨Gp, hp_ev, hp_ms, hp_ls, hp_ax⟩ := hmem p (List.mem_cons_self ..)
    cases rest with
    | nil =>
      refine ⟨Gp, fun x => ?_, ?_, ?_, hp_ax⟩
      · simp [SharedMultFormula.evalPairList, hp_ev]
      · simp [SharedMultFormula.sumPairSize, hp_ms]
      · simpa [SharedMultFormula.sumPairSize] using hp_ls
    | cons q tl =>
      obtain ⟨Gr, hr_ev, hr_ms, hr_ls, hr_ax⟩ :=
        ih (fun r hr => hmem r (List.mem_cons_of_mem p hr)) (List.cons_ne_nil q tl)
      refine ⟨.gate xor Gp Gr, fun x => ?_, ?_, ?_, ⟨Or.inr rfl, hp_ax, hr_ax⟩⟩
      · rw [b2_xor_eval, hp_ev, hr_ev]
        simp [SharedMultFormula.evalPairList]
      · simp [B2XorFormula.multSize, isMultGate_xor, SharedMultFormula.sumPairSize, hp_ms, hr_ms]
      · simp only [B2XorFormula.leafSize, SharedMultFormula.sumPairSize, List.map_cons, List.sum_cons] at hr_ls ⊢
        omega

/-- **Compact `B_2-Formula ∘ XOR` Normal Form (`sharedFormula_to_compact_b2XorFormula`):**
Every `SharedMultFormula K` of multiplicative size `s` compiles (by collapsing adjacent affine XORs)
into an equivalent `{AND, XOR}`-only `B2XorFormula K` with:
- **exact** multiplicative size `G.multSize = F.andSize`,
- total binary gate count `G.gateSize ≤ 2 * F.andSize`, and
- affine leaf count `G.leafSize ≤ 2 * F.andSize + 1`! -/
theorem sharedFormula_to_compact_b2XorFormula {K : Type u} [AddCommGroup K] [Module F2 K] :
    ∀ (F : SharedMultFormula K),
      ∃ G : B2XorFormula K,
        (∀ x, G.eval x = F.eval x) ∧
        G.multSize = F.andSize ∧
        G.gateSize ≤ 2 * F.andSize ∧
        G.leafSize ≤ 2 * F.andSize + 1 ∧
        G.IsAndXorOnly := by
  suffices h : ∀ (sz : ℕ) (F : SharedMultFormula K), F.andSize = sz →
      ∃ G : B2XorFormula K,
        (∀ x, G.eval x = F.eval x) ∧
        G.multSize = F.andSize ∧
        G.gateSize ≤ 2 * F.andSize ∧
        G.leafSize ≤ 2 * F.andSize + 1 ∧
        G.IsAndXorOnly by
    intro F; exact h F.andSize F rfl
  intro sz
  induction sz using Nat.strong_induction_on with
  | h sz ih =>
    intro F hsz
    let fl := F.flattenXor
    set L := fl.1
    set c := fl.2.1
    set ts := fl.2.2
    have hfev : ∀ x, L x + c + SharedMultFormula.evalPairList ts x = F.eval x :=
      SharedMultFormula.flattenXor_eval F
    have hfsz : SharedMultFormula.sumPairSize ts = F.andSize :=
      SharedMultFormula.flattenXor_andSize F
    cases hts : ts with
    | nil =>
      have hF0 : F.andSize = 0 := by rw [← hfsz, hts]; rfl
      refine ⟨.aff L c, fun x => ?_, by simp [B2XorFormula.multSize, hF0],
        by simp [B2XorFormula.gateSize], by simp [B2XorFormula.leafSize], trivial⟩
      have hx := hfev x
      rw [hts] at hx
      simpa [SharedMultFormula.evalPairList, B2XorFormula.eval] using hx
    | cons p rest =>
      have hpair : ∀ q ∈ p :: rest,
          ∃ G : B2XorFormula K,
            (∀ x, G.eval x = q.1.eval x * q.2.eval x) ∧
            G.multSize = SharedMultFormula.pairSize q ∧
            G.leafSize ≤ 2 * SharedMultFormula.pairSize q ∧
            G.IsAndXorOnly := by
        intro q hq
        have hq_le : SharedMultFormula.pairSize q ≤ SharedMultFormula.sumPairSize (p :: rest) := by
          have hmem : SharedMultFormula.pairSize q ∈ (p :: rest).map SharedMultFormula.pairSize :=
            List.mem_map.mpr ⟨q, hq, rfl⟩
          exact List.le_sum_of_mem hmem
        have hq_sz : q.1.andSize + q.2.andSize + 1 ≤ sz := by
          have h1 : SharedMultFormula.sumPairSize (p :: rest) = sz := by rw [← hts, hfsz, hsz]
          simpa [SharedMultFormula.pairSize] using le_trans hq_le (le_of_eq h1)
        obtain ⟨G₁, h1_ev, h1_ms, _, h1_ls, h1_ax⟩ := ih q.1.andSize (by omega) q.1 rfl
        obtain ⟨G₂, h2_ev, h2_ms, _, h2_ls, h2_ax⟩ := ih q.2.andSize (by omega) q.2 rfl
        refine ⟨.gate and G₁ G₂, fun x => ?_, ?_, ?_, ⟨Or.inl rfl, h1_ax, h2_ax⟩⟩
        · rw [b2_and_eval, h1_ev, h2_ev]
        · simp [B2XorFormula.multSize, isMultGate_and, SharedMultFormula.pairSize, h1_ms, h2_ms]
        · simp only [B2XorFormula.leafSize, SharedMultFormula.pairSize]
          omega
      obtain ⟨S, hS_ev, hS_ms, hS_ls, hS_ax⟩ :=
        exists_compact_b2Xor_pairList (p :: rest) hpair (List.cons_ne_nil p rest)
      have hS_ms' : S.multSize = F.andSize := by rw [hS_ms, ← hts, hfsz]
      have hS_ls' : S.leafSize ≤ 2 * F.andSize := by rw [← hts, hfsz] at hS_ls; exact hS_ls
      let G : B2XorFormula K := .gate xor (.aff L c) S
      have hG_ls : G.leafSize ≤ 2 * F.andSize + 1 := by
        simp only [G, B2XorFormula.leafSize]; omega
      have hG_gs : G.gateSize ≤ 2 * F.andSize := by
        have hrel := G.leafSize_eq_gateSize_add_one; omega
      refine ⟨G, fun x => ?_, ?_, hG_gs, hG_ls, ⟨Or.inr rfl, trivial, hS_ax⟩⟩
      · dsimp only [G]
        rw [b2_xor_eval, hS_ev]
        have hx := hfev x
        rw [hts] at hx
        simpa [B2XorFormula.eval] using hx
      · simp [G, B2XorFormula.multSize, isMultGate_xor, hS_ms']

/-- **Two-Way Exact Equivalence Between `B_2-Formula ∘ XOR` and `SharedMultFormula`:**
For EVERY Boolean function `f : K → 𝔽₂`:
1. Every `B2XorFormula` computing `f` yields a `SharedMultFormula` computing `f` with
   `andSize ≤ multSize ≤ gateSize = leafSize - 1`.
2. Every `SharedMultFormula` computing `f` yields an `{AND, XOR}`-only `B2XorFormula` computing `f`
   with **exact** `multSize = andSize`, `gateSize ≤ 2 * andSize`, and `leafSize ≤ 2 * andSize + 1`. -/
theorem b2XorFormula_sharedMultFormula_equiv {K : Type u} [AddCommGroup K] [Module F2 K]
    (f : K → F2) :
    (∀ G : B2XorFormula K, (∀ x, G.eval x = f x) →
      ∃ F : SharedMultFormula K, (∀ x, F.eval x = f x) ∧
        F.andSize ≤ G.multSize ∧ F.andSize ≤ G.gateSize ∧ F.andSize + 1 ≤ G.leafSize) ∧
    (∀ F : SharedMultFormula K, (∀ x, F.eval x = f x) →
      ∃ G : B2XorFormula K, (∀ x, G.eval x = f x) ∧
        G.multSize = F.andSize ∧ G.gateSize ≤ 2 * F.andSize ∧ G.leafSize ≤ 2 * F.andSize + 1) := by
  constructor
  · intro G hG
    exact ⟨G.toShared, fun x => (G.toShared_eval x).trans (hG x),
      G.toShared_andSize_le, G.toShared_andSize_le_gateSize, G.toShared_andSize_add_one_le_leafSize⟩
  · intro F hF
    obtain ⟨G, hG_ev, hG_ms, hG_gs, hG_ls, _⟩ := sharedFormula_to_compact_b2XorFormula F
    exact ⟨G, fun x => (hG_ev x).trans (hF x), hG_ms, hG_gs, hG_ls⟩

/-- **Direct Lift of Module 36's `Ω(n √(log n))` Bound to Standard Textbook `B_2-Formula ∘ XOR`:**
For EVERY integer `n ≥ N₀_bin`, setting `d := 2 ^ (Nat.log 2 (n / 4))`, EVERY `B2XorFormula` `G`
computing `elemSymm n d` satisfies the log-free `Ω(n √(log n))` lower bound simultaneously on
`G.multSize`, `G.gateSize`, and `G.leafSize`! -/
theorem b2XorFormula_elemSymm_sqrt_log_no_loglog
    {n : ℕ} (hn : N₀_bin ≤ n)
    (G : B2XorFormula (Fin n → F2))
    (hcomp : ∀ x : Fin n → F2, G.eval x = elemSymm n (2 ^ (Nat.log 2 (n / 4))) x) :
    (1 / 2500 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (G.multSize : ℝ) ∧
    (1 / 4000 : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) ≤ (G.multSize : ℝ) ∧
    (1 / 2500 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (G.gateSize : ℝ) ∧
    (1 / 2500 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (G.leafSize : ℝ) := by
  have hmain := (shared_formula_elemSymm_sqrt_log_no_loglog hn).1 G.toShared
    (fun x => (G.toShared_eval x).trans (hcomp x))
  have hms : (G.toShared.andSize : ℝ) ≤ (G.multSize : ℝ) := by exact_mod_cast G.toShared_andSize_le
  have hgs : (G.multSize : ℝ) ≤ (G.gateSize : ℝ) := by exact_mod_cast G.multSize_le_gateSize
  have hls : (G.gateSize : ℝ) ≤ (G.leafSize : ℝ) := by
    have := G.leafSize_eq_gateSize_add_one
    exact_mod_cast (show G.gateSize ≤ G.leafSize by omega)
  exact ⟨le_trans hmain.1 hms, le_trans hmain.2 hms,
    le_trans hmain.1 (le_trans hms hgs), le_trans hmain.1 (le_trans hms (le_trans hgs hls))⟩

end Part1_B2XorFormula

/-! ============================================================================
    PART 2: EXACT EQUIVALENCE WITH FAN-OUT-1 `AndXorCircuit`
    ============================================================================ -/

section Part2_FanOutOneCircuitEquiv

variable {K : Type u} [AddCommGroup K] [Module F2 K]

/-- Total out-degree (fan-out) of AND gate `j : Fin s` in `C : AndXorCircuit K s`, counting
left-wire reads, right-wire reads, and output-wire reads. -/
def gateFanOut {s : ℕ} (C : AndXorCircuit K s) (j : Fin s) : ℕ :=
  (Finset.univ.filter fun i : Fin s => C.Lp i j ≠ 0).card +
  (Finset.univ.filter fun i : Fin s => C.Rp i j ≠ 0).card +
  (if C.Op j ≠ 0 then 1 else 0)

/-- Fan-out-1 (formula-like) `AndXorCircuit`: every AND gate is read at most once across all
later gates and the output wire. -/
def IsFanOutAtMostOne {s : ℕ} (C : AndXorCircuit K s) : Prop :=
  ∀ j : Fin s, gateFanOut C j ≤ 1

/-- Sum a list of `SharedMultFormula`s with `.xor`. -/
private def xorListFormula : List (SharedMultFormula K) → SharedMultFormula K
  | [] => .aff 0 0
  | F :: rest => .xor F (xorListFormula rest)

private lemma xorListFormula_eval (ls : List (SharedMultFormula K)) (x : K) :
    (xorListFormula ls).eval x = (ls.map fun F => F.eval x).sum := by
  induction ls with
  | nil => simp [xorListFormula, SharedMultFormula.eval]
  | cons F rest ih => simp [xorListFormula, SharedMultFormula.eval, ih]

private lemma xorListFormula_andSize (ls : List (SharedMultFormula K)) :
    (xorListFormula ls).andSize = (ls.map SharedMultFormula.andSize).sum := by
  induction ls with
  | nil => rfl
  | cons F rest ih => simp [xorListFormula, SharedMultFormula.andSize, ih]

/-- Unfold gate `i : ℕ` (`i < s`) of `C : AndXorCircuit K s` into a `SharedMultFormula K`. -/
private def unfoldGateNat {s : ℕ} (C : AndXorCircuit K s) : ℕ → SharedMultFormula K
  | i =>
    if hi : i < s then
      let ifin : Fin s := ⟨i, hi⟩
      let leftTerms := (List.finRange s).filterMap fun j =>
        if j.val < i ∧ C.Lp ifin j ≠ 0 then some (unfoldGateNat C j.val) else none
      let rightTerms := (List.finRange s).filterMap fun j =>
        if j.val < i ∧ C.Rp ifin j ≠ 0 then some (unfoldGateNat C j.val) else none
      .mul (.xor (.aff (C.Lx ifin) (C.Lc ifin)) (xorListFormula leftTerms))
           (.xor (.aff (C.Rx ifin) (C.Rc ifin)) (xorListFormula rightTerms))
    else .aff 0 0
termination_by i => i

private def unfoldGate {s : ℕ} (C : AndXorCircuit K s) (i : Fin s) : SharedMultFormula K :=
  unfoldGateNat C i.val

private def unfoldCircuit {s : ℕ} (C : AndXorCircuit K s) : SharedMultFormula K :=
  .xor (.aff C.Ox C.Oc)
    (xorListFormula ((List.finRange s).filterMap fun j =>
      if C.Op j ≠ 0 then some (unfoldGate C j) else none))

private lemma list_sum_filterMap_ite_finRange {α : Type*} [AddCommMonoid α] {s : ℕ}
    (P : Fin s → Prop) [DecidablePred P] (f : Fin s → α) :
    (((List.finRange s).filterMap fun j => if P j then some (f j) else none).sum) =
      ∑ j : Fin s, if P j then f j else 0 := by
  have hmap : ∀ (l : List (Fin s)),
      (l.filterMap fun j => if P j then some (f j) else none).sum =
        (l.map fun j => if P j then f j else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      split_ifs <;> simp [ih]
  rw [hmap, ← Fin.sum_univ_def]

private lemma list_map_filterMap_ite {α β : Type*} (l : List α)
    (P : α → Prop) [DecidablePred P] (g : α → β) {γ : Type*} (h : β → γ) :
    (l.filterMap fun a => if P a then some (g a) else none).map h =
      l.filterMap fun a => if P a then some (h (g a)) else none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons]
    split_ifs <;> simp [ih]

private lemma unfoldGateNat_eval {s : ℕ} (C : AndXorCircuit K s) (x : K) :
    ∀ i : ℕ, i < s → (unfoldGateNat C i).eval x = C.evalGateNat x i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rw [unfoldGateNat, AndXorCircuit.evalGateNat]
    simp only [hi, ↓reduceDIte, SharedMultFormula.eval, xorListFormula_eval]
    rw [list_map_filterMap_ite, list_map_filterMap_ite,
      list_sum_filterMap_ite_finRange, list_sum_filterMap_ite_finRange]
    have hL : (∑ j : Fin s, if j.val < i ∧ C.Lp ⟨i, hi⟩ j ≠ 0
          then (unfoldGateNat C j.val).eval x else 0) =
        ∑ j : Fin s, if j.val < i then C.Lp ⟨i, hi⟩ j * C.evalGateNat x j.val else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : j.val < i
      · rcases f2_eq_zero_or_one (C.Lp ⟨i, hi⟩ j) with h0 | h1
        · simp [hlt, h0]
        · simp [hlt, h1, ih j.val hlt j.isLt]
      · simp [hlt]
    have hR : (∑ j : Fin s, if j.val < i ∧ C.Rp ⟨i, hi⟩ j ≠ 0
          then (unfoldGateNat C j.val).eval x else 0) =
        ∑ j : Fin s, if j.val < i then C.Rp ⟨i, hi⟩ j * C.evalGateNat x j.val else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : j.val < i
      · rcases f2_eq_zero_or_one (C.Rp ⟨i, hi⟩ j) with h0 | h1
        · simp [hlt, h0]
        · simp [hlt, h1, ih j.val hlt j.isLt]
      · simp [hlt]
    rw [hL, hR]; ring

private lemma unfoldCircuit_eval {s : ℕ} (C : AndXorCircuit K s) (x : K) :
    (unfoldCircuit C).eval x = C.eval x := by
  simp only [unfoldCircuit, SharedMultFormula.eval, xorListFormula_eval,
    list_map_filterMap_ite, list_sum_filterMap_ite_finRange, AndXorCircuit.eval]
  have hO : (∑ j : Fin s, if C.Op j ≠ 0 then (unfoldGate C j).eval x else 0) =
      ∑ j : Fin s, C.Op j * C.evalGate x j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases f2_eq_zero_or_one (C.Op j) with h0 | h1
    · simp [h0]
    · simp [h1, unfoldGate, AndXorCircuit.evalGate, unfoldGateNat_eval C x j.val j.isLt]
  rw [hO]; ring

private lemma unfoldGate_andSize_eq {s : ℕ} (C : AndXorCircuit K s) (i : Fin s) :
    (unfoldGate C i).andSize =
      1 + (∑ j : Fin s, (if C.Lp i j ≠ 0 then (unfoldGate C j).andSize else 0)) +
          (∑ j : Fin s, (if C.Rp i j ≠ 0 then (unfoldGate C j).andSize else 0)) := by
  unfold unfoldGate
  conv_lhs => rw [unfoldGateNat]
  simp only [i.isLt, ↓reduceDIte, Fin.eta, SharedMultFormula.andSize, xorListFormula_andSize,
    list_map_filterMap_ite, list_sum_filterMap_ite_finRange, zero_add]
  have hL : (∑ j : Fin s, if j.val < i.val ∧ C.Lp i j ≠ 0 then (unfoldGateNat C j.val).andSize else 0) =
      ∑ j : Fin s, if C.Lp i j ≠ 0 then (unfoldGateNat C j.val).andSize else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hne : C.Lp i j ≠ 0
    · have hlt : j.val < i.val := by
        by_contra hge; exact hne (C.hLp i j (Nat.le_of_not_lt hge))
      simp [hlt, hne]
    · simp [hne]
  have hR : (∑ j : Fin s, if j.val < i.val ∧ C.Rp i j ≠ 0 then (unfoldGateNat C j.val).andSize else 0) =
      ∑ j : Fin s, if C.Rp i j ≠ 0 then (unfoldGateNat C j.val).andSize else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hne : C.Rp i j ≠ 0
    · have hlt : j.val < i.val := by
        by_contra hge; exact hne (C.hRp i j (Nat.le_of_not_lt hge))
      simp [hlt, hne]
    · simp [hne]
  rw [hL, hR]; omega

private lemma unfoldCircuit_andSize_eq {s : ℕ} (C : AndXorCircuit K s) :
    (unfoldCircuit C).andSize =
      ∑ j : Fin s, if C.Op j ≠ 0 then (unfoldGate C j).andSize else 0 := by
  simp only [unfoldCircuit, SharedMultFormula.andSize, xorListFormula_andSize,
    list_map_filterMap_ite, list_sum_filterMap_ite_finRange, zero_add]

/-- Number of directed paths from gate `j : Fin s` to the output wire in `C : AndXorCircuit K s`,
defined by downward recursion on `s - j`. -/
private def pathCountNat {s : ℕ} (C : AndXorCircuit K s) : ℕ → ℕ
  | j =>
    if hj : j < s then
      let jfin : Fin s := ⟨j, hj⟩
      (if C.Op jfin ≠ 0 then 1 else 0) +
      (∑ i : Fin s, if j < i.val ∧ C.Lp i jfin ≠ 0 then pathCountNat C i.val else 0) +
      (∑ i : Fin s, if j < i.val ∧ C.Rp i jfin ≠ 0 then pathCountNat C i.val else 0)
    else 0
termination_by j => s - j

private def pathCount {s : ℕ} (C : AndXorCircuit K s) (j : Fin s) : ℕ :=
  pathCountNat C j.val

private lemma pathCount_eq {s : ℕ} (C : AndXorCircuit K s) (j : Fin s) :
    pathCount C j =
      (if C.Op j ≠ 0 then 1 else 0) +
      (∑ i : Fin s, if C.Lp i j ≠ 0 then pathCount C i else 0) +
      (∑ i : Fin s, if C.Rp i j ≠ 0 then pathCount C i else 0) := by
  unfold pathCount
  conv_lhs => rw [pathCountNat]
  simp only [j.isLt, ↓reduceDIte, Fin.eta]
  have hL : (∑ i : Fin s, if j.val < i.val ∧ C.Lp i j ≠ 0 then pathCountNat C i.val else 0) =
      ∑ i : Fin s, if C.Lp i j ≠ 0 then pathCountNat C i.val else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hne : C.Lp i j ≠ 0
    · have hlt : j.val < i.val := by
        by_contra hge; exact hne (C.hLp i j (Nat.le_of_not_lt hge))
      simp [hlt, hne]
    · simp [hne]
  have hR : (∑ i : Fin s, if j.val < i.val ∧ C.Rp i j ≠ 0 then pathCountNat C i.val else 0) =
      ∑ i : Fin s, if C.Rp i j ≠ 0 then pathCountNat C i.val else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hne : C.Rp i j ≠ 0
    · have hlt : j.val < i.val := by
        by_contra hge; exact hne (C.hRp i j (Nat.le_of_not_lt hge))
      simp [hlt, hne]
    · simp [hne]
  rw [hL, hR]

private lemma unfoldCircuit_andSize_eq_sum_pathCount {s : ℕ} (C : AndXorCircuit K s) :
    (unfoldCircuit C).andSize = ∑ j : Fin s, pathCount C j := by
  let sz : Fin s → ℕ := fun i => (unfoldGate C i).andSize
  let u : Fin s → ℕ := fun j => pathCount C j
  let M : Fin s → Fin s → ℕ := fun i j =>
    (if C.Lp i j ≠ 0 then 1 else 0) + (if C.Rp i j ≠ 0 then 1 else 0)
  have hsz_rec : ∀ i : Fin s, sz i = 1 + ∑ j : Fin s, M i j * sz j := by
    intro i
    have h1 := unfoldGate_andSize_eq C i
    have h2 : (∑ j : Fin s, M i j * sz j) =
        (∑ j : Fin s, if C.Lp i j ≠ 0 then sz j else 0) +
        (∑ j : Fin s, if C.Rp i j ≠ 0 then sz j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [M]; split_ifs <;> ring
    dsimp only [sz] at h2 ⊢; omega
  have hu_rec : ∀ j : Fin s, u j = (if C.Op j ≠ 0 then 1 else 0) + ∑ i : Fin s, M i j * u i := by
    intro j
    have h1 := pathCount_eq C j
    have h2 : (∑ i : Fin s, M i j * u i) =
        (∑ i : Fin s, if C.Lp i j ≠ 0 then u i else 0) +
        (∑ i : Fin s, if C.Rp i j ≠ 0 then u i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [M]; split_ifs <;> ring
    dsimp only [u] at h2 ⊢; omega
  have hLHS : (∑ i : Fin s, u i * sz i) =
      (∑ i : Fin s, u i) + ∑ i : Fin s, ∑ j : Fin s, M i j * u i * sz j := by
    calc (∑ i : Fin s, u i * sz i)
        = ∑ i : Fin s, (u i + ∑ j : Fin s, u i * (M i j * sz j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsz_rec i, mul_add, mul_one, Finset.mul_sum]
      _ = (∑ i : Fin s, u i) + ∑ i : Fin s, ∑ j : Fin s, u i * (M i j * sz j) :=
            Finset.sum_add_distrib
      _ = (∑ i : Fin s, u i) + ∑ i : Fin s, ∑ j : Fin s, M i j * u i * sz j := by
            congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hRHS : (∑ j : Fin s, u j * sz j) =
      (∑ j : Fin s, if C.Op j ≠ 0 then sz j else 0) +
      ∑ j : Fin s, ∑ i : Fin s, M i j * u i * sz j := by
    calc (∑ j : Fin s, u j * sz j)
        = ∑ j : Fin s, ((if C.Op j ≠ 0 then sz j else 0) +
            ∑ i : Fin s, M i j * u i * sz j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hu_rec j, add_mul, Finset.sum_mul]
            congr 1; split_ifs <;> simp
      _ = (∑ j : Fin s, if C.Op j ≠ 0 then sz j else 0) +
          ∑ j : Fin s, ∑ i : Fin s, M i j * u i * sz j := Finset.sum_add_distrib
  have hswap : (∑ i : Fin s, ∑ j : Fin s, M i j * u i * sz j) =
      ∑ j : Fin s, ∑ i : Fin s, M i j * u i * sz j := Finset.sum_comm
  rw [unfoldCircuit_andSize_eq]
  change (∑ j : Fin s, if C.Op j ≠ 0 then sz j else 0) = ∑ j : Fin s, u j
  omega

private lemma pathCount_le_one_of_fanOutOne {s : ℕ} (C : AndXorCircuit K s)
    (hfo : IsFanOutAtMostOne C) :
    ∀ j : Fin s, pathCount C j ≤ 1 := by
  suffices h : ∀ d : ℕ, ∀ j : Fin s, s - j.val ≤ d → pathCount C j ≤ 1 by
    intro j; exact h (s - j.val) j le_rfl
  intro d
  induction d with
  | zero => intro j hj; omega
  | succ d ih =>
    intro j hj
    rw [pathCount_eq C j]
    have hL : (∑ i : Fin s, if C.Lp i j ≠ 0 then pathCount C i else 0) ≤
        (Finset.univ.filter fun i : Fin s => C.Lp i j ≠ 0).card := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hne
      · have hlt : j.val < i.val := by
          by_contra hge; exact hne (C.hLp i j (Nat.le_of_not_lt hge))
        exact ih i (by omega)
      · exact le_rfl
    have hR : (∑ i : Fin s, if C.Rp i j ≠ 0 then pathCount C i else 0) ≤
        (Finset.univ.filter fun i : Fin s => C.Rp i j ≠ 0).card := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hne
      · have hlt : j.val < i.val := by
          by_contra hge; exact hne (C.hRp i j (Nat.le_of_not_lt hge))
        exact ih i (by omega)
      · exact le_rfl
    have hfo_j := hfo j
    unfold gateFanOut at hfo_j
    omega

/-- **Direction 1 (`fanOutOne_circuit_to_sharedFormula`):**
Every fan-out-1 `AndXorCircuit K s` unfolds to a `SharedMultFormula K` of `andSize ≤ s`
computing the exact same Boolean function. -/
theorem fanOutOne_circuit_to_sharedFormula {s : ℕ} (C : AndXorCircuit K s)
    (hfo : IsFanOutAtMostOne C) :
    ∃ F : SharedMultFormula K, (∀ x, F.eval x = C.eval x) ∧ F.andSize ≤ s := by
  refine ⟨unfoldCircuit C, unfoldCircuit_eval C, ?_⟩
  rw [unfoldCircuit_andSize_eq_sum_pathCount]
  calc (∑ j : Fin s, pathCount C j) ≤ ∑ _j : Fin s, 1 :=
        Finset.sum_le_sum fun j _ => pathCount_le_one_of_fanOutOne C hfo j
    _ = s := by simp

private def emptyCircuit (L : K →ₗ[F2] F2) (c : F2) : AndXorCircuit K 0 where
  Lx := Fin.elim0
  Lp := fun i => i.elim0
  Lc := Fin.elim0
  Rx := Fin.elim0
  Rp := fun i => i.elim0
  Rc := Fin.elim0
  Ox := L
  Op := Fin.elim0
  Oc := c
  hLp := fun i => i.elim0
  hRp := fun i => i.elim0

/-- Disjoint sum of two circuits `C₁` (size `s₁`) and `C₂` (size `s₂`) computing `C₁.eval + C₂.eval`. -/
private def xorCombineCircuit {s₁ s₂ : ℕ} (C₁ : AndXorCircuit K s₁) (C₂ : AndXorCircuit K s₂) :
    AndXorCircuit K (s₁ + s₂) where
  Lx i := if hi : i.val < s₁ then C₁.Lx ⟨i.val, hi⟩ else C₂.Lx ⟨i.val - s₁, by omega⟩
  Lp i j :=
    if hi : i.val < s₁ then
      if hj : j.val < s₁ then C₁.Lp ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < s₁ then 0 else C₂.Lp ⟨i.val - s₁, by omega⟩ ⟨j.val - s₁, by omega⟩
  Lc i := if hi : i.val < s₁ then C₁.Lc ⟨i.val, hi⟩ else C₂.Lc ⟨i.val - s₁, by omega⟩
  Rx i := if hi : i.val < s₁ then C₁.Rx ⟨i.val, hi⟩ else C₂.Rx ⟨i.val - s₁, by omega⟩
  Rp i j :=
    if hi : i.val < s₁ then
      if hj : j.val < s₁ then C₁.Rp ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < s₁ then 0 else C₂.Rp ⟨i.val - s₁, by omega⟩ ⟨j.val - s₁, by omega⟩
  Rc i := if hi : i.val < s₁ then C₁.Rc ⟨i.val, hi⟩ else C₂.Rc ⟨i.val - s₁, by omega⟩
  Ox := C₁.Ox + C₂.Ox
  Op j := if hj : j.val < s₁ then C₁.Op ⟨j.val, hj⟩ else C₂.Op ⟨j.val - s₁, by omega⟩
  Oc := C₁.Oc + C₂.Oc
  hLp i j hij := by
    split_ifs with hi hj hj
    · exact C₁.hLp ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · rfl
    · rfl
    · exact C₂.hLp ⟨i.val - s₁, by omega⟩ ⟨j.val - s₁, by omega⟩ (show i.val - s₁ ≤ j.val - s₁ by omega)
  hRp i j hij := by
    split_ifs with hi hj hj
    · exact C₁.hRp ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · rfl
    · rfl
    · exact C₂.hRp ⟨i.val - s₁, by omega⟩ ⟨j.val - s₁, by omega⟩ (show i.val - s₁ ≤ j.val - s₁ by omega)

/-- Disjoint product of two circuits `C₁` (size `s₁`) and `C₂` (size `s₂`) with one new top AND gate. -/
private def mulCombineCircuit {s₁ s₂ : ℕ} (C₁ : AndXorCircuit K s₁) (C₂ : AndXorCircuit K s₂) :
    AndXorCircuit K (s₁ + s₂ + 1) where
  Lx i :=
    if hi : i.val < s₁ then C₁.Lx ⟨i.val, hi⟩
    else if hi2 : i.val < s₁ + s₂ then C₂.Lx ⟨i.val - s₁, by omega⟩
    else C₁.Ox
  Lp i j :=
    if hi : i.val < s₁ then
      if hj : j.val < s₁ then C₁.Lp ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if hi2 : i.val < s₁ + s₂ then
      if hj : j.val < s₁ then 0
      else if hj2 : j.val < s₁ + s₂ then C₂.Lp ⟨i.val - s₁, by omega⟩ ⟨j.val - s₁, by omega⟩
      else 0
    else
      if hj : j.val < s₁ then C₁.Op ⟨j.val, hj⟩ else 0
  Lc i :=
    if hi : i.val < s₁ then C₁.Lc ⟨i.val, hi⟩
    else if hi2 : i.val < s₁ + s₂ then C₂.Lc ⟨i.val - s₁, by omega⟩
    else C₁.Oc
  Rx i :=
    if hi : i.val < s₁ then C₁.Rx ⟨i.val, hi⟩
    else if hi2 : i.val < s₁ + s₂ then C₂.Rx ⟨i.val - s₁, by omega⟩
    else C₂.Ox
  Rp i j :=
    if hi : i.val < s₁ then
      if hj : j.val < s₁ then C₁.Rp ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if hi2 : i.val < s₁ + s₂ then
      if hj : j.val < s₁ then 0
      else if hj2 : j.val < s₁ + s₂ then C₂.Rp ⟨i.val - s₁, by omega⟩ ⟨j.val - s₁, by omega⟩
      else 0
    else
      if hj : j.val < s₁ then 0
      else if hj2 : j.val < s₁ + s₂ then C₂.Op ⟨j.val - s₁, by omega⟩
      else 0
  Rc i :=
    if hi : i.val < s₁ then C₁.Rc ⟨i.val, hi⟩
    else if hi2 : i.val < s₁ + s₂ then C₂.Rc ⟨i.val - s₁, by omega⟩
    else C₂.Oc
  Ox := 0
  Op j := if j.val = s₁ + s₂ then 1 else 0
  Oc := 0
  hLp i j hij := by
    split_ifs with hi hj hi2 hj hj2 hj
    · exact C₁.hLp ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · rfl
    · rfl
    · exact C₂.hLp ⟨i.val - s₁, by omega⟩ ⟨j.val - s₁, by omega⟩ (show i.val - s₁ ≤ j.val - s₁ by omega)
    · rfl
    · omega
    · rfl
  hRp i j hij := by
    split_ifs with hi hj hi2 hj hj2 hj hj2
    · exact C₁.hRp ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · rfl
    · rfl
    · exact C₂.hRp ⟨i.val - s₁, by omega⟩ ⟨j.val - s₁, by omega⟩ (show i.val - s₁ ≤ j.val - s₁ by omega)
    · rfl
    · rfl
    · omega
    · rfl

private lemma fin_sum_add_split {α : Type*} [AddCommMonoid α] {s₁ s₂ : ℕ} (f : Fin (s₁ + s₂) → α) :
    (∑ i : Fin (s₁ + s₂), f i) =
      (∑ i : Fin s₁, f ⟨i.val, by omega⟩) + (∑ i : Fin s₂, f ⟨s₁ + i.val, by omega⟩) := by
  rw [Fin.sum_univ_add]
  congr 1

private lemma xorCombineCircuit_evalGate {s₁ s₂ : ℕ} (C₁ : AndXorCircuit K s₁)
    (C₂ : AndXorCircuit K s₂) (x : K) :
    ∀ k : ℕ, k < s₁ + s₂ →
      (xorCombineCircuit C₁ C₂).evalGateNat x k =
        if _ : k < s₁ then C₁.evalGateNat x k else C₂.evalGateNat x (k - s₁) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [AndXorCircuit.evalGateNat]
    simp only [hk, ↓reduceDIte]
    by_cases hk1 : k < s₁
    · simp only [hk1, ↓reduceDIte]
      rw [AndXorCircuit.evalGateNat]
      simp only [hk1, ↓reduceDIte]
      have hL : (∑ j : Fin (s₁ + s₂),
            if j.val < k then (xorCombineCircuit C₁ C₂).Lp ⟨k, hk⟩ j *
              (xorCombineCircuit C₁ C₂).evalGateNat x j.val else 0) =
          ∑ j : Fin s₁, if j.val < k then C₁.Lp ⟨k, hk1⟩ j * C₁.evalGateNat x j.val else 0 := by
        rw [fin_sum_add_split]
        have h2 : (∑ j : Fin s₂,
            if s₁ + j.val < k then (xorCombineCircuit C₁ C₂).Lp ⟨k, hk⟩ ⟨s₁ + j.val, by omega⟩ *
              (xorCombineCircuit C₁ C₂).evalGateNat x (s₁ + j.val) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        rw [h2, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjk : j.val < k
        · rw [if_pos hjk, if_pos hjk, ih j.val hjk (by omega), dif_pos j.isLt]
          simp [xorCombineCircuit, hk1, j.isLt]
        · simp [hjk]
      have hR : (∑ j : Fin (s₁ + s₂),
            if j.val < k then (xorCombineCircuit C₁ C₂).Rp ⟨k, hk⟩ j *
              (xorCombineCircuit C₁ C₂).evalGateNat x j.val else 0) =
          ∑ j : Fin s₁, if j.val < k then C₁.Rp ⟨k, hk1⟩ j * C₁.evalGateNat x j.val else 0 := by
        rw [fin_sum_add_split]
        have h2 : (∑ j : Fin s₂,
            if s₁ + j.val < k then (xorCombineCircuit C₁ C₂).Rp ⟨k, hk⟩ ⟨s₁ + j.val, by omega⟩ *
              (xorCombineCircuit C₁ C₂).evalGateNat x (s₁ + j.val) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        rw [h2, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjk : j.val < k
        · rw [if_pos hjk, if_pos hjk, ih j.val hjk (by omega), dif_pos j.isLt]
          simp [xorCombineCircuit, hk1, j.isLt]
        · simp [hjk]
      rw [hL, hR]; simp [xorCombineCircuit, hk1]
    · simp only [hk1, ↓reduceDIte]
      have hk2 : k - s₁ < s₂ := by omega
      rw [AndXorCircuit.evalGateNat]
      simp only [hk2, ↓reduceDIte]
      have hL : (∑ j : Fin (s₁ + s₂),
            if j.val < k then (xorCombineCircuit C₁ C₂).Lp ⟨k, hk⟩ j *
              (xorCombineCircuit C₁ C₂).evalGateNat x j.val else 0) =
          ∑ j : Fin s₂, if j.val < k - s₁ then C₂.Lp ⟨k - s₁, hk2⟩ j * C₂.evalGateNat x j.val else 0 := by
        rw [fin_sum_add_split]
        have h1 : (∑ j : Fin s₁,
            if j.val < k then (xorCombineCircuit C₁ C₂).Lp ⟨k, hk⟩ ⟨j.val, by omega⟩ *
              (xorCombineCircuit C₁ C₂).evalGateNat x j.val else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            split_ifs <;> simp [xorCombineCircuit, hk1, j.isLt]
        rw [h1, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : s₁ + j.val < k ↔ j.val < k - s₁ := by omega
        by_cases hjk : j.val < k - s₁
        · have hjk' : s₁ + j.val < k := hiff.mpr hjk
          have hnot : ¬ s₁ + j.val < s₁ := by omega
          have hsub : s₁ + j.val - s₁ = j.val := by omega
          rw [if_pos hjk', if_pos hjk, ih (s₁ + j.val) hjk' (by omega), dif_neg hnot, hsub]
          simp [xorCombineCircuit, hk1, hnot, hsub]
        · have hjk' : ¬ s₁ + j.val < k := mt hiff.mp hjk
          simp [hjk, hjk']
      have hR : (∑ j : Fin (s₁ + s₂),
            if j.val < k then (xorCombineCircuit C₁ C₂).Rp ⟨k, hk⟩ j *
              (xorCombineCircuit C₁ C₂).evalGateNat x j.val else 0) =
          ∑ j : Fin s₂, if j.val < k - s₁ then C₂.Rp ⟨k - s₁, hk2⟩ j * C₂.evalGateNat x j.val else 0 := by
        rw [fin_sum_add_split]
        have h1 : (∑ j : Fin s₁,
            if j.val < k then (xorCombineCircuit C₁ C₂).Rp ⟨k, hk⟩ ⟨j.val, by omega⟩ *
              (xorCombineCircuit C₁ C₂).evalGateNat x j.val else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            split_ifs <;> simp [xorCombineCircuit, hk1, j.isLt]
        rw [h1, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : s₁ + j.val < k ↔ j.val < k - s₁ := by omega
        by_cases hjk : j.val < k - s₁
        · have hjk' : s₁ + j.val < k := hiff.mpr hjk
          have hnot : ¬ s₁ + j.val < s₁ := by omega
          have hsub : s₁ + j.val - s₁ = j.val := by omega
          rw [if_pos hjk', if_pos hjk, ih (s₁ + j.val) hjk' (by omega), dif_neg hnot, hsub]
          simp [xorCombineCircuit, hk1, hnot, hsub]
        · have hjk' : ¬ s₁ + j.val < k := mt hiff.mp hjk
          simp [hjk, hjk']
      rw [hL, hR]; simp [xorCombineCircuit, hk1]

private lemma xorCombineCircuit_eval {s₁ s₂ : ℕ} (C₁ : AndXorCircuit K s₁)
    (C₂ : AndXorCircuit K s₂) (x : K) :
    (xorCombineCircuit C₁ C₂).eval x = C₁.eval x + C₂.eval x := by
  unfold AndXorCircuit.eval
  rw [fin_sum_add_split]
  have h1 : (∑ i : Fin s₁, (xorCombineCircuit C₁ C₂).Op ⟨i.val, by omega⟩ *
        (xorCombineCircuit C₁ C₂).evalGate x ⟨i.val, by omega⟩) =
      ∑ i : Fin s₁, C₁.Op i * C₁.evalGate x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold AndXorCircuit.evalGate
    rw [xorCombineCircuit_evalGate C₁ C₂ x i.val (by omega), dif_pos i.isLt]
    simp [xorCombineCircuit, i.isLt]
  have h2 : (∑ i : Fin s₂, (xorCombineCircuit C₁ C₂).Op ⟨s₁ + i.val, by omega⟩ *
        (xorCombineCircuit C₁ C₂).evalGate x ⟨s₁ + i.val, by omega⟩) =
      ∑ i : Fin s₂, C₂.Op i * C₂.evalGate x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnot : ¬ s₁ + i.val < s₁ := by omega
    have hsub : s₁ + i.val - s₁ = i.val := by omega
    unfold AndXorCircuit.evalGate
    rw [xorCombineCircuit_evalGate C₁ C₂ x (s₁ + i.val) (by omega), dif_neg hnot, hsub]
    simp [xorCombineCircuit, hnot, hsub]
  rw [h1, h2]
  simp only [xorCombineCircuit, LinearMap.add_apply]; ring

private lemma xorCombineCircuit_fanOutOne {s₁ s₂ : ℕ} {C₁ : AndXorCircuit K s₁}
    {C₂ : AndXorCircuit K s₂} (h1 : IsFanOutAtMostOne C₁) (h2 : IsFanOutAtMostOne C₂) :
    IsFanOutAtMostOne (xorCombineCircuit C₁ C₂) := by
  intro j
  unfold gateFanOut
  rw [Finset.card_filter, Finset.card_filter, fin_sum_add_split, fin_sum_add_split]
  by_cases hj : j.val < s₁
  · have hL1 : (∑ i : Fin s₁, if (xorCombineCircuit C₁ C₂).Lp ⟨i.val, by omega⟩ j ≠ 0 then 1 else 0) =
        (Finset.univ.filter fun i : Fin s₁ => C₁.Lp i ⟨j.val, hj⟩ ≠ 0).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => by simp [xorCombineCircuit, i.isLt, hj]
    have hL2 : (∑ i : Fin s₂, if (xorCombineCircuit C₁ C₂).Lp ⟨s₁ + i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hnot : ¬ s₁ + i.val < s₁ := by omega
        simp [xorCombineCircuit, hnot, hj]
    have hR1 : (∑ i : Fin s₁, if (xorCombineCircuit C₁ C₂).Rp ⟨i.val, by omega⟩ j ≠ 0 then 1 else 0) =
        (Finset.univ.filter fun i : Fin s₁ => C₁.Rp i ⟨j.val, hj⟩ ≠ 0).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => by simp [xorCombineCircuit, i.isLt, hj]
    have hR2 : (∑ i : Fin s₂, if (xorCombineCircuit C₁ C₂).Rp ⟨s₁ + i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hnot : ¬ s₁ + i.val < s₁ := by omega
        simp [xorCombineCircuit, hnot, hj]
    have hO : (if (xorCombineCircuit C₁ C₂).Op j ≠ 0 then 1 else 0) =
        (if C₁.Op ⟨j.val, hj⟩ ≠ 0 then 1 else 0) := by simp [xorCombineCircuit, hj]
    rw [hL1, hL2, hR1, hR2, hO, add_zero, add_zero]
    exact h1 ⟨j.val, hj⟩
  · have hL1 : (∑ i : Fin s₁, if (xorCombineCircuit C₁ C₂).Lp ⟨i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [xorCombineCircuit, i.isLt, hj]
    have hL2 : (∑ i : Fin s₂, if (xorCombineCircuit C₁ C₂).Lp ⟨s₁ + i.val, by omega⟩ j ≠ 0 then 1 else 0) =
        (Finset.univ.filter fun i : Fin s₂ => C₂.Lp i ⟨j.val - s₁, by omega⟩ ≠ 0).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ s₁ + i.val < s₁ := by omega
      have hsub : s₁ + i.val - s₁ = i.val := by omega
      simp [xorCombineCircuit, hnot, hj, hsub]
    have hR1 : (∑ i : Fin s₁, if (xorCombineCircuit C₁ C₂).Rp ⟨i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [xorCombineCircuit, i.isLt, hj]
    have hR2 : (∑ i : Fin s₂, if (xorCombineCircuit C₁ C₂).Rp ⟨s₁ + i.val, by omega⟩ j ≠ 0 then 1 else 0) =
        (Finset.univ.filter fun i : Fin s₂ => C₂.Rp i ⟨j.val - s₁, by omega⟩ ≠ 0).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ s₁ + i.val < s₁ := by omega
      have hsub : s₁ + i.val - s₁ = i.val := by omega
      simp [xorCombineCircuit, hnot, hj, hsub]
    have hO : (if (xorCombineCircuit C₁ C₂).Op j ≠ 0 then 1 else 0) =
        (if C₂.Op ⟨j.val - s₁, by omega⟩ ≠ 0 then 1 else 0) := by simp [xorCombineCircuit, hj]
    rw [hL1, hL2, hR1, hR2, hO, zero_add, zero_add]
    exact h2 ⟨j.val - s₁, by omega⟩

private lemma mulCombineCircuit_evalGate_lt {s₁ s₂ : ℕ} (C₁ : AndXorCircuit K s₁)
    (C₂ : AndXorCircuit K s₂) (x : K) :
    ∀ k : ℕ, k < s₁ + s₂ →
      (mulCombineCircuit C₁ C₂).evalGateNat x k =
        if _ : k < s₁ then C₁.evalGateNat x k else C₂.evalGateNat x (k - s₁) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hk_tot : k < s₁ + s₂ + 1 := by omega
    rw [AndXorCircuit.evalGateNat]
    simp only [hk_tot, ↓reduceDIte]
    by_cases hk1 : k < s₁
    · simp only [hk1, ↓reduceDIte]
      rw [AndXorCircuit.evalGateNat]
      simp only [hk1, ↓reduceDIte]
      have hL : (∑ j : Fin (s₁ + s₂ + 1),
            if j.val < k then (mulCombineCircuit C₁ C₂).Lp ⟨k, hk_tot⟩ j *
              (mulCombineCircuit C₁ C₂).evalGateNat x j.val else 0) =
          ∑ j : Fin s₁, if j.val < k then C₁.Lp ⟨k, hk1⟩ j * C₁.evalGateNat x j.val else 0 := by
        rw [Fin.sum_univ_castSucc, fin_sum_add_split]
        simp only [Fin.val_last, Fin.castSucc_mk]
        have h3 : (if s₁ + s₂ < k then (mulCombineCircuit C₁ C₂).Lp ⟨k, hk_tot⟩ (Fin.last (s₁ + s₂)) *
            (mulCombineCircuit C₁ C₂).evalGateNat x (s₁ + s₂) else 0) = 0 := by rw [if_neg (by omega)]
        have h2 : (∑ j : Fin s₂,
            if s₁ + j.val < k then (mulCombineCircuit C₁ C₂).Lp ⟨k, hk_tot⟩ ⟨s₁ + j.val, by omega⟩ *
              (mulCombineCircuit C₁ C₂).evalGateNat x (s₁ + j.val) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        rw [h3, h2, add_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjk : j.val < k
        · rw [if_pos hjk, if_pos hjk, ih j.val hjk (by omega), dif_pos j.isLt]
          simp [mulCombineCircuit, hk1, j.isLt]
        · simp [hjk]
      have hR : (∑ j : Fin (s₁ + s₂ + 1),
            if j.val < k then (mulCombineCircuit C₁ C₂).Rp ⟨k, hk_tot⟩ j *
              (mulCombineCircuit C₁ C₂).evalGateNat x j.val else 0) =
          ∑ j : Fin s₁, if j.val < k then C₁.Rp ⟨k, hk1⟩ j * C₁.evalGateNat x j.val else 0 := by
        rw [Fin.sum_univ_castSucc, fin_sum_add_split]
        simp only [Fin.val_last, Fin.castSucc_mk]
        have h3 : (if s₁ + s₂ < k then (mulCombineCircuit C₁ C₂).Rp ⟨k, hk_tot⟩ (Fin.last (s₁ + s₂)) *
            (mulCombineCircuit C₁ C₂).evalGateNat x (s₁ + s₂) else 0) = 0 := by rw [if_neg (by omega)]
        have h2 : (∑ j : Fin s₂,
            if s₁ + j.val < k then (mulCombineCircuit C₁ C₂).Rp ⟨k, hk_tot⟩ ⟨s₁ + j.val, by omega⟩ *
              (mulCombineCircuit C₁ C₂).evalGateNat x (s₁ + j.val) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        rw [h3, h2, add_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjk : j.val < k
        · rw [if_pos hjk, if_pos hjk, ih j.val hjk (by omega), dif_pos j.isLt]
          simp [mulCombineCircuit, hk1, j.isLt]
        · simp [hjk]
      rw [hL, hR]; simp [mulCombineCircuit, hk1]
    · simp only [hk1, ↓reduceDIte]
      have hk2 : k - s₁ < s₂ := by omega
      rw [AndXorCircuit.evalGateNat]
      simp only [hk2, ↓reduceDIte]
      have hL : (∑ j : Fin (s₁ + s₂ + 1),
            if j.val < k then (mulCombineCircuit C₁ C₂).Lp ⟨k, hk_tot⟩ j *
              (mulCombineCircuit C₁ C₂).evalGateNat x j.val else 0) =
          ∑ j : Fin s₂, if j.val < k - s₁ then C₂.Lp ⟨k - s₁, hk2⟩ j * C₂.evalGateNat x j.val else 0 := by
        rw [Fin.sum_univ_castSucc, fin_sum_add_split]
        simp only [Fin.val_last, Fin.castSucc_mk]
        have h3 : (if s₁ + s₂ < k then (mulCombineCircuit C₁ C₂).Lp ⟨k, hk_tot⟩ (Fin.last (s₁ + s₂)) *
            (mulCombineCircuit C₁ C₂).evalGateNat x (s₁ + s₂) else 0) = 0 := by rw [if_neg (by omega)]
        have h1 : (∑ j : Fin s₁,
            if j.val < k then (mulCombineCircuit C₁ C₂).Lp ⟨k, hk_tot⟩ ⟨j.val, by omega⟩ *
              (mulCombineCircuit C₁ C₂).evalGateNat x j.val else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            split_ifs <;> simp [mulCombineCircuit, hk1, hk, j.isLt]
        rw [h3, h1, add_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : s₁ + j.val < k ↔ j.val < k - s₁ := by omega
        by_cases hjk : j.val < k - s₁
        · have hjk' : s₁ + j.val < k := hiff.mpr hjk
          have hnot : ¬ s₁ + j.val < s₁ := by omega
          have hlt2 : s₁ + j.val < s₁ + s₂ := by omega
          have hsub : s₁ + j.val - s₁ = j.val := by omega
          rw [if_pos hjk', if_pos hjk, ih (s₁ + j.val) hjk' hlt2, dif_neg hnot, hsub]
          simp [mulCombineCircuit, hk1, hk, hnot, hlt2, hsub]
        · have hjk' : ¬ s₁ + j.val < k := mt hiff.mp hjk
          simp [hjk, hjk']
      have hR : (∑ j : Fin (s₁ + s₂ + 1),
            if j.val < k then (mulCombineCircuit C₁ C₂).Rp ⟨k, hk_tot⟩ j *
              (mulCombineCircuit C₁ C₂).evalGateNat x j.val else 0) =
          ∑ j : Fin s₂, if j.val < k - s₁ then C₂.Rp ⟨k - s₁, hk2⟩ j * C₂.evalGateNat x j.val else 0 := by
        rw [Fin.sum_univ_castSucc, fin_sum_add_split]
        simp only [Fin.val_last, Fin.castSucc_mk]
        have h3 : (if s₁ + s₂ < k then (mulCombineCircuit C₁ C₂).Rp ⟨k, hk_tot⟩ (Fin.last (s₁ + s₂)) *
            (mulCombineCircuit C₁ C₂).evalGateNat x (s₁ + s₂) else 0) = 0 := by rw [if_neg (by omega)]
        have h1 : (∑ j : Fin s₁,
            if j.val < k then (mulCombineCircuit C₁ C₂).Rp ⟨k, hk_tot⟩ ⟨j.val, by omega⟩ *
              (mulCombineCircuit C₁ C₂).evalGateNat x j.val else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            split_ifs <;> simp [mulCombineCircuit, hk1, hk, j.isLt]
        rw [h3, h1, add_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : s₁ + j.val < k ↔ j.val < k - s₁ := by omega
        by_cases hjk : j.val < k - s₁
        · have hjk' : s₁ + j.val < k := hiff.mpr hjk
          have hnot : ¬ s₁ + j.val < s₁ := by omega
          have hlt2 : s₁ + j.val < s₁ + s₂ := by omega
          have hsub : s₁ + j.val - s₁ = j.val := by omega
          rw [if_pos hjk', if_pos hjk, ih (s₁ + j.val) hjk' hlt2, dif_neg hnot, hsub]
          simp [mulCombineCircuit, hk1, hk, hnot, hlt2, hsub]
        · have hjk' : ¬ s₁ + j.val < k := mt hiff.mp hjk
          simp [hjk, hjk']
      rw [hL, hR]; simp [mulCombineCircuit, hk1, hk]

private lemma mulCombineCircuit_eval {s₁ s₂ : ℕ} (C₁ : AndXorCircuit K s₁)
    (C₂ : AndXorCircuit K s₂) (x : K) :
    (mulCombineCircuit C₁ C₂).eval x = C₁.eval x * C₂.eval x := by
  unfold AndXorCircuit.eval
  rw [Fin.sum_univ_castSucc]
  have hpref : (∑ i : Fin (s₁ + s₂),
      (mulCombineCircuit C₁ C₂).Op i.castSucc *
        (mulCombineCircuit C₁ C₂).evalGate x i.castSucc) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hne : i.val ≠ s₁ + s₂ := by omega
      simp [mulCombineCircuit, hne]
  rw [hpref, zero_add]
  have htop : (mulCombineCircuit C₁ C₂).Op (Fin.last (s₁ + s₂)) = 1 := by simp [mulCombineCircuit]
  rw [htop, one_mul]
  have hOx : (mulCombineCircuit C₁ C₂).Ox = 0 := rfl
  have hOc : (mulCombineCircuit C₁ C₂).Oc = 0 := rfl
  rw [hOx, hOc, LinearMap.zero_apply, zero_add, add_zero]
  rw [AndXorCircuit.evalGate_eq]
  unfold AndXorCircuit.evalL AndXorCircuit.evalR
  rw [Fin.sum_univ_castSucc, fin_sum_add_split, Fin.sum_univ_castSucc, fin_sum_add_split]
  have hnot1 : ¬ s₁ + s₂ < s₁ := by omega
  have hL1 : (∑ j : Fin s₁, (mulCombineCircuit C₁ C₂).Lp (Fin.last (s₁ + s₂)) ⟨j.val, by omega⟩ *
        (mulCombineCircuit C₁ C₂).evalGate x ⟨j.val, by omega⟩) =
      ∑ j : Fin s₁, C₁.Op j * C₁.evalGate x j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold AndXorCircuit.evalGate
    rw [mulCombineCircuit_evalGate_lt C₁ C₂ x j.val (by omega), dif_pos j.isLt]
    simp [mulCombineCircuit, hnot1, j.isLt]
  have hL2 : (∑ j : Fin s₂, (mulCombineCircuit C₁ C₂).Lp (Fin.last (s₁ + s₂)) ⟨s₁ + j.val, by omega⟩ *
        (mulCombineCircuit C₁ C₂).evalGate x ⟨s₁ + j.val, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hnj : ¬ s₁ + j.val < s₁ := by omega
      simp [mulCombineCircuit, hnot1, hnj]
  have hL3 : (mulCombineCircuit C₁ C₂).Lp (Fin.last (s₁ + s₂)) (Fin.last (s₁ + s₂)) *
      (mulCombineCircuit C₁ C₂).evalGate x (Fin.last (s₁ + s₂)) = 0 := by
    simp [mulCombineCircuit, hnot1]
  have hR1 : (∑ j : Fin s₁, (mulCombineCircuit C₁ C₂).Rp (Fin.last (s₁ + s₂)) ⟨j.val, by omega⟩ *
        (mulCombineCircuit C₁ C₂).evalGate x ⟨j.val, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [mulCombineCircuit, hnot1, j.isLt]
  have hR2 : (∑ j : Fin s₂, (mulCombineCircuit C₁ C₂).Rp (Fin.last (s₁ + s₂)) ⟨s₁ + j.val, by omega⟩ *
        (mulCombineCircuit C₁ C₂).evalGate x ⟨s₁ + j.val, by omega⟩) =
      ∑ j : Fin s₂, C₂.Op j * C₂.evalGate x j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnj : ¬ s₁ + j.val < s₁ := by omega
    have hlt2 : s₁ + j.val < s₁ + s₂ := by omega
    have hsub : s₁ + j.val - s₁ = j.val := by omega
    unfold AndXorCircuit.evalGate
    rw [mulCombineCircuit_evalGate_lt C₁ C₂ x (s₁ + j.val) hlt2, dif_neg hnj, hsub]
    simp [mulCombineCircuit, hnot1, hnj, hlt2, hsub]
  have hR3 : (mulCombineCircuit C₁ C₂).Rp (Fin.last (s₁ + s₂)) (Fin.last (s₁ + s₂)) *
      (mulCombineCircuit C₁ C₂).evalGate x (Fin.last (s₁ + s₂)) = 0 := by
    simp [mulCombineCircuit, hnot1]
  simp only [Fin.castSucc_mk]
  rw [hL1, hL2, hL3, hR1, hR2, hR3]
  simp [mulCombineCircuit, hnot1]

private lemma mulCombineCircuit_fanOutOne {s₁ s₂ : ℕ} {C₁ : AndXorCircuit K s₁}
    {C₂ : AndXorCircuit K s₂} (h1 : IsFanOutAtMostOne C₁) (h2 : IsFanOutAtMostOne C₂) :
    IsFanOutAtMostOne (mulCombineCircuit C₁ C₂) := by
  intro j
  unfold gateFanOut
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc, fin_sum_add_split, Fin.sum_univ_castSucc, fin_sum_add_split]
  have hnot1 : ¬ s₁ + s₂ < s₁ := by omega
  by_cases hj1 : j.val < s₁
  · have hne : j.val ≠ s₁ + s₂ := by omega
    have hL1 : (∑ i : Fin s₁, if (mulCombineCircuit C₁ C₂).Lp ⟨i.val, by omega⟩ j ≠ 0 then 1 else 0) =
        (Finset.univ.filter fun i : Fin s₁ => C₁.Lp i ⟨j.val, hj1⟩ ≠ 0).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => by simp [mulCombineCircuit, i.isLt, hj1]
    have hL2 : (∑ i : Fin s₂, if (mulCombineCircuit C₁ C₂).Lp ⟨s₁ + i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hni : ¬ s₁ + i.val < s₁ := by omega
        have hlt2 : s₁ + i.val < s₁ + s₂ := by omega
        simp [mulCombineCircuit, hni, hlt2, hj1]
    have hL3 : (if (mulCombineCircuit C₁ C₂).Lp (Fin.last (s₁ + s₂)) j ≠ 0 then 1 else 0) =
        (if C₁.Op ⟨j.val, hj1⟩ ≠ 0 then 1 else 0) := by
      simp [mulCombineCircuit, hnot1, hj1]
    have hR1 : (∑ i : Fin s₁, if (mulCombineCircuit C₁ C₂).Rp ⟨i.val, by omega⟩ j ≠ 0 then 1 else 0) =
        (Finset.univ.filter fun i : Fin s₁ => C₁.Rp i ⟨j.val, hj1⟩ ≠ 0).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => by simp [mulCombineCircuit, i.isLt, hj1]
    have hR2 : (∑ i : Fin s₂, if (mulCombineCircuit C₁ C₂).Rp ⟨s₁ + i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hni : ¬ s₁ + i.val < s₁ := by omega
        have hlt2 : s₁ + i.val < s₁ + s₂ := by omega
        simp [mulCombineCircuit, hni, hlt2, hj1]
    have hR3 : (if (mulCombineCircuit C₁ C₂).Rp (Fin.last (s₁ + s₂)) j ≠ 0 then 1 else 0) = 0 := by
      simp [mulCombineCircuit, hnot1, hj1]
    have hO : (if (mulCombineCircuit C₁ C₂).Op j ≠ 0 then 1 else 0) = 0 := by
      simp [mulCombineCircuit, hne]
    simp only [Fin.castSucc_mk]
    rw [hL1, hL2, hL3, hR1, hR2, hR3, hO]
    have hfo1 := h1 ⟨j.val, hj1⟩
    unfold gateFanOut at hfo1
    omega
  · by_cases hj2 : j.val < s₁ + s₂
    · have hne : j.val ≠ s₁ + s₂ := by omega
      have hL1 : (∑ i : Fin s₁, if (mulCombineCircuit C₁ C₂).Lp ⟨i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [mulCombineCircuit, i.isLt, hj1]
      have hL2 : (∑ i : Fin s₂, if (mulCombineCircuit C₁ C₂).Lp ⟨s₁ + i.val, by omega⟩ j ≠ 0 then 1 else 0) =
          (Finset.univ.filter fun i : Fin s₂ => C₂.Lp i ⟨j.val - s₁, by omega⟩ ≠ 0).card := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => ?_
        have hni : ¬ s₁ + i.val < s₁ := by omega
        have hlt2 : s₁ + i.val < s₁ + s₂ := by omega
        have hsub : s₁ + i.val - s₁ = i.val := by omega
        simp [mulCombineCircuit, hni, hlt2, hj1, hj2, hsub]
      have hL3 : (if (mulCombineCircuit C₁ C₂).Lp (Fin.last (s₁ + s₂)) j ≠ 0 then 1 else 0) = 0 := by
        simp [mulCombineCircuit, hnot1, hj1]
      have hR1 : (∑ i : Fin s₁, if (mulCombineCircuit C₁ C₂).Rp ⟨i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [mulCombineCircuit, i.isLt, hj1]
      have hR2 : (∑ i : Fin s₂, if (mulCombineCircuit C₁ C₂).Rp ⟨s₁ + i.val, by omega⟩ j ≠ 0 then 1 else 0) =
          (Finset.univ.filter fun i : Fin s₂ => C₂.Rp i ⟨j.val - s₁, by omega⟩ ≠ 0).card := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => ?_
        have hni : ¬ s₁ + i.val < s₁ := by omega
        have hlt2 : s₁ + i.val < s₁ + s₂ := by omega
        have hsub : s₁ + i.val - s₁ = i.val := by omega
        simp [mulCombineCircuit, hni, hlt2, hj1, hj2, hsub]
      have hR3 : (if (mulCombineCircuit C₁ C₂).Rp (Fin.last (s₁ + s₂)) j ≠ 0 then 1 else 0) =
          (if C₂.Op ⟨j.val - s₁, by omega⟩ ≠ 0 then 1 else 0) := by
        simp [mulCombineCircuit, hnot1, hj1, hj2]
      have hO : (if (mulCombineCircuit C₁ C₂).Op j ≠ 0 then 1 else 0) = 0 := by
        simp [mulCombineCircuit, hne]
      simp only [Fin.castSucc_mk]
      rw [hL1, hL2, hL3, hR1, hR2, hR3, hO]
      have hfo2 := h2 ⟨j.val - s₁, by omega⟩
      unfold gateFanOut at hfo2
      omega
    · have hj_eq : j.val = s₁ + s₂ := by omega
      have hL1 : (∑ i : Fin s₁, if (mulCombineCircuit C₁ C₂).Lp ⟨i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [mulCombineCircuit, i.isLt, hj1]
      have hL2 : (∑ i : Fin s₂, if (mulCombineCircuit C₁ C₂).Lp ⟨s₁ + i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hni : ¬ s₁ + i.val < s₁ := by omega
          have hlt2 : s₁ + i.val < s₁ + s₂ := by omega
          simp [mulCombineCircuit, hni, hlt2, hj1, hj2]
      have hL3 : (if (mulCombineCircuit C₁ C₂).Lp (Fin.last (s₁ + s₂)) j ≠ 0 then 1 else 0) = 0 := by
        simp [mulCombineCircuit, hnot1, hj1]
      have hR1 : (∑ i : Fin s₁, if (mulCombineCircuit C₁ C₂).Rp ⟨i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [mulCombineCircuit, i.isLt, hj1]
      have hR2 : (∑ i : Fin s₂, if (mulCombineCircuit C₁ C₂).Rp ⟨s₁ + i.val, by omega⟩ j ≠ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hni : ¬ s₁ + i.val < s₁ := by omega
          have hlt2 : s₁ + i.val < s₁ + s₂ := by omega
          simp [mulCombineCircuit, hni, hlt2, hj1, hj2]
      have hR3 : (if (mulCombineCircuit C₁ C₂).Rp (Fin.last (s₁ + s₂)) j ≠ 0 then 1 else 0) = 0 := by
        simp [mulCombineCircuit, hnot1, hj1, hj2]
      have hO : (if (mulCombineCircuit C₁ C₂).Op j ≠ 0 then 1 else 0) = 1 := by
        simp [mulCombineCircuit, hj_eq]
      simp only [Fin.castSucc_mk]
      rw [hL1, hL2, hL3, hR1, hR2, hR3, hO]
      omega

/-- **Direction 2 (`sharedFormula_to_fanOutOne_circuit`):**
Every `SharedMultFormula K` of multiplicative size `s` compiles into an exact fan-out-1
`AndXorCircuit K s` computing the exact same Boolean function. -/
theorem sharedFormula_to_fanOutOne_circuit (F : SharedMultFormula K) :
    ∃ C : AndXorCircuit K F.andSize, IsFanOutAtMostOne C ∧ (∀ x, C.eval x = F.eval x) := by
  induction F with
  | aff L c =>
    refine ⟨emptyCircuit L c, fun j => j.elim0, fun x => ?_⟩
    change (emptyCircuit L c).eval x = L x + c
    simp [emptyCircuit, AndXorCircuit.eval]
  | xor F₁ F₂ ih₁ ih₂ =>
    obtain ⟨C₁, hfo₁, hev₁⟩ := ih₁
    obtain ⟨C₂, hfo₂, hev₂⟩ := ih₂
    refine ⟨xorCombineCircuit C₁ C₂, xorCombineCircuit_fanOutOne hfo₁ hfo₂, fun x => ?_⟩
    change (xorCombineCircuit C₁ C₂).eval x = F₁.eval x + F₂.eval x
    rw [xorCombineCircuit_eval, hev₁, hev₂]
  | mul F₁ F₂ ih₁ ih₂ =>
    obtain ⟨C₁, hfo₁, hev₁⟩ := ih₁
    obtain ⟨C₂, hfo₂, hev₂⟩ := ih₂
    refine ⟨mulCombineCircuit C₁ C₂, mulCombineCircuit_fanOutOne hfo₁ hfo₂, fun x => ?_⟩
    change (mulCombineCircuit C₁ C₂).eval x = F₁.eval x * F₂.eval x
    rw [mulCombineCircuit_eval, hev₁, hev₂]

end Part2_FanOutOneCircuitEquiv

/-! ============================================================================
    PART 3: EXPLICIT `L^∧(IP_{2m}) ≤ m` SEPARATING `B_2-Formula ∘ XOR`
            FROM TAL (STOC 2017)'S `U_2-Formula ∘ XOR`
    ============================================================================ -/

section Part3_InnerProductUpperBound

/-- Inner product modulo 2 on `2m` variables:
`IP_{2m}(z) = ⨁_{i = 0}^{m - 1} z_{2i} · z_{2i + 1}`. -/
def innerProduct (m : ℕ) (z : Fin (2 * m) → F2) : F2 :=
  ∑ i : Fin m, z ⟨2 * i.val, by omega⟩ * z ⟨2 * i.val + 1, by omega⟩

/-- Coordinate projection linear functional `z ↦ z k` on `Fin n → 𝔽₂`. -/
def coordProj {n : ℕ} (k : Fin n) : (Fin n → F2) →ₗ[F2] F2 where
  toFun z := z k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def innerProductSharedPrefix {m : ℕ} :
    ∀ k : ℕ, k ≤ m → SharedMultFormula (Fin (2 * m) → F2)
  | 0, _ => .aff 0 0
  | k + 1, hk =>
    let term : SharedMultFormula (Fin (2 * m) → F2) :=
      .mul (.aff (coordProj ⟨2 * k, by omega⟩) 0) (.aff (coordProj ⟨2 * k + 1, by omega⟩) 0)
    .xor (innerProductSharedPrefix k (Nat.le_of_succ_le hk)) term

private lemma innerProductSharedPrefix_andSize {m : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ m), (innerProductSharedPrefix k hk).andSize = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [innerProductSharedPrefix, SharedMultFormula.andSize,
      innerProductSharedPrefix_andSize k (Nat.le_of_succ_le hk)]

private lemma innerProductSharedPrefix_eval {m : ℕ} (z : Fin (2 * m) → F2) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (innerProductSharedPrefix k hk).eval z =
        ∑ i : Fin k, z ⟨2 * i.val, by omega⟩ * z ⟨2 * i.val + 1, by omega⟩
  | 0, _ => by simp [innerProductSharedPrefix, SharedMultFormula.eval]
  | k + 1, hk => by
    rw [Fin.sum_univ_castSucc]
    simp [innerProductSharedPrefix, SharedMultFormula.eval, coordProj,
      innerProductSharedPrefix_eval z k (Nat.le_of_succ_le hk)]

/-- Explicit `SharedMultFormula` computing `IP_{2m}` with exactly `m` AND gates. -/
def innerProductSharedFormula (m : ℕ) : SharedMultFormula (Fin (2 * m) → F2) :=
  innerProductSharedPrefix m le_rfl

private def innerProductB2Prefix {m : ℕ} :
    ∀ k : ℕ, 1 ≤ k → k ≤ m → B2XorFormula (Fin (2 * m) → F2)
  | 0, h1, _ => absurd h1 (by omega)
  | 1, _, hk =>
    .gate and (.aff (coordProj ⟨0, by omega⟩) 0) (.aff (coordProj ⟨1, by omega⟩) 0)
  | k + 2, _, hk =>
    let term : B2XorFormula (Fin (2 * m) → F2) :=
      .gate and (.aff (coordProj ⟨2 * (k + 1), by omega⟩) 0)
                (.aff (coordProj ⟨2 * (k + 1) + 1, by omega⟩) 0)
    .gate xor (innerProductB2Prefix (k + 1) (by omega) (Nat.le_of_succ_le hk)) term

private lemma innerProductB2Prefix_multSize {m : ℕ} :
    ∀ (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ m), (innerProductB2Prefix k h1 hk).multSize = k
  | 0, h1, _ => absurd h1 (by omega)
  | 1, _, _ => by simp [innerProductB2Prefix, B2XorFormula.multSize, isMultGate_and]
  | k + 2, _, hk => by
    simp [innerProductB2Prefix, B2XorFormula.multSize, isMultGate_xor, isMultGate_and,
      innerProductB2Prefix_multSize (k + 1) (by omega) (Nat.le_of_succ_le hk)]

private lemma innerProductB2Prefix_leafSize {m : ℕ} :
    ∀ (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ m), (innerProductB2Prefix k h1 hk).leafSize = 2 * k
  | 0, h1, _ => absurd h1 (by omega)
  | 1, _, _ => by simp [innerProductB2Prefix, B2XorFormula.leafSize]
  | k + 2, _, hk => by
    simp [innerProductB2Prefix, B2XorFormula.leafSize,
      innerProductB2Prefix_leafSize (k + 1) (by omega) (Nat.le_of_succ_le hk)]
    omega

private lemma innerProductB2Prefix_eval {m : ℕ} (z : Fin (2 * m) → F2) :
    ∀ (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ m),
      (innerProductB2Prefix k h1 hk).eval z =
        ∑ i : Fin k, z ⟨2 * i.val, by omega⟩ * z ⟨2 * i.val + 1, by omega⟩
  | 0, h1, _ => absurd h1 (by omega)
  | 1, _, _ => by
    rw [Fin.sum_univ_one]
    dsimp only [innerProductB2Prefix]
    rw [b2_and_eval]
    simp [B2XorFormula.eval, coordProj]
  | k + 2, _, hk => by
    rw [Fin.sum_univ_castSucc]
    dsimp only [innerProductB2Prefix]
    rw [b2_xor_eval, b2_and_eval,
      innerProductB2Prefix_eval z (k + 1) (by omega) (Nat.le_of_succ_le hk)]
    simp [B2XorFormula.eval, coordProj]

/-- Explicit `B2XorFormula` computing `IP_{2m}` with exactly `m` multiplicative gates
(and exact textbook leaf size `2m` and total gate size `2m - 1` for every `m ≥ 1`). -/
def innerProductB2XorFormula : (m : ℕ) → B2XorFormula (Fin (2 * m) → F2)
  | 0 => .aff 0 0
  | m + 1 => innerProductB2Prefix (m + 1) (by omega) le_rfl

/-- **Exact Linear Upper Bound `L^∧(IP_{2m}) ≤ m` (`innerProduct_formula_multSize_le`):**
For EVERY `m : ℕ` (on `n = 2m` variables), `IP_{2m}` is computed identically by both:
1. `innerProductSharedFormula m : SharedMultFormula (Fin (2 * m) → F2)` with `andSize = m = (2 * m) / 2`, AND
2. `innerProductB2XorFormula m : B2XorFormula (Fin (2 * m) → F2)` with `multSize = m = (2 * m) / 2`,
   and for `m ≥ 1`, total leaf size `leafSize = 2 * m` and total gate size `gateSize = 2 * m - 1`!
This formally separates `B_2-Formula ∘ XOR` (free internal XORs at every depth) from
`U_2-Formula ∘ XOR` (Tal, STOC 2017), where `IP_{2m}` requires `Ω(m² / log² m)` leaves. -/
theorem innerProduct_formula_multSize_le (m : ℕ) :
    (innerProductSharedFormula m).andSize = m ∧
    (innerProductSharedFormula m).andSize ≤ (2 * m) / 2 ∧
    (∀ z : Fin (2 * m) → F2, (innerProductSharedFormula m).eval z = innerProduct m z) ∧
    (innerProductB2XorFormula m).multSize = m ∧
    (innerProductB2XorFormula m).multSize ≤ (2 * m) / 2 ∧
    (∀ z : Fin (2 * m) → F2, (innerProductB2XorFormula m).eval z = innerProduct m z) ∧
    (1 ≤ m → (innerProductB2XorFormula m).leafSize = 2 * m ∧
             (innerProductB2XorFormula m).gateSize = 2 * m - 1) := by
  have hsh_sz : (innerProductSharedFormula m).andSize = m :=
    innerProductSharedPrefix_andSize m le_rfl
  have hsh_ev : ∀ z : Fin (2 * m) → F2, (innerProductSharedFormula m).eval z = innerProduct m z :=
    fun z => innerProductSharedPrefix_eval z m le_rfl
  cases m with
  | zero =>
    refine ⟨hsh_sz, by omega, hsh_ev, rfl, by simp [innerProductB2XorFormula, B2XorFormula.multSize],
      fun z => ?_, fun h1 => absurd h1 (by omega)⟩
    simp [innerProductB2XorFormula, B2XorFormula.eval, innerProduct]
  | succ m =>
    have hb2_ms : (innerProductB2XorFormula (m + 1)).multSize = m + 1 :=
      innerProductB2Prefix_multSize (m + 1) (by omega) le_rfl
    have hb2_ls : (innerProductB2XorFormula (m + 1)).leafSize = 2 * (m + 1) :=
      innerProductB2Prefix_leafSize (m + 1) (by omega) le_rfl
    have hb2_gs : (innerProductB2XorFormula (m + 1)).gateSize = 2 * (m + 1) - 1 := by
      have hrel := (innerProductB2XorFormula (m + 1)).leafSize_eq_gateSize_add_one
      omega
    have hb2_ev : ∀ z : Fin (2 * (m + 1)) → F2,
        (innerProductB2XorFormula (m + 1)).eval z = innerProduct (m + 1) z :=
      fun z => innerProductB2Prefix_eval z (m + 1) (by omega) le_rfl
    exact ⟨hsh_sz, by omega, hsh_ev, hb2_ms, by omega, hb2_ev, fun _ => ⟨hb2_ls, hb2_gs⟩⟩

end Part3_InnerProductUpperBound

end FormulaModelEquivalence
