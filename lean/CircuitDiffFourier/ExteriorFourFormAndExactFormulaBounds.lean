import Mathlib.Tactic
import CircuitDiffFourier.SuperThreeNSharedFormulaBounds
import CircuitDiffFourier.DepthDMultiLayerKrawtchoukAndDividedPowerBounds

/-!
# Track 15 Module 29: Over-Every-Field `⋀^4` Depth-2 Circuit Lower Bounds, Exact Stage-10 `3.001948 n` Shared-Formula World Record, & Random-Sharing Collapse

This module machine-verifies (0 `sorry`, 0 warnings, 0 `native_decide`, 0 `maxHeartbeats`
overrides, standard axioms `[propext, Classical.choice, Quot.sound]` only) the Wave 9 Agent 1
and Agent 3 breakthroughs across both arbitrary shared-variable `{∧, ⊕, 1}`-formulas and
over-every-field depth-2 exterior-4-form representations:

## Part 1 — Exact Stage-10 Shared-Variable Formula Record (`3.001948 n`), Exit-3 / `4n` Ceilings, & Random-Sharing Collapse

1. **Theorem 1.1 (`shared_formula_stage10_exact_record`):**
   Reusing Module 27's `split_bypass_outcome_lemma`, `super_kill_dichotomy_type_F`, and
   `promote_first_k3_outer_step` via an exact closed-form 5-exit Farkas upgrade lemma
   `super3_generic_stage_step`, iterates Stages `+2 .. +10` from Module 27's `1333 / 4000`
   (`3.000750 n`) to certify an explicit computable `R_stage10 : ℕ` such that for EVERY
   finite-dimensional `𝔽₂`-vector space `K` and EVERY `F : SharedMultFormula K` of EVERY finite
   size `s ≥ 0` (ZERO additive constant!):
     `1000000 * affDegCodim F.eval R_stage10 ≤ 333117 * F.andSize`
   (`333117 / 1000000 = 0.333117 < 1333 / 4000`, beating `3.000750 n` up to **`3.001948 n`**!).

2. **Theorem 1.2 (`prime_n_shared_formula_stage10_three_point_001948_n` & `all_n_const_deg_shared_formula_stage10`):**
   End-to-end unconditional trace-monomial lower bounds:
   - On primes `n ≥ max 1024 (R_stage10 ^ 2)`:
     `1000000 * n ≤ 333117 * F.andSize + 1000000 * k_n` (`L^AND(f_n) ≥ 3.001948 n - O(n^{3/4})`).
   - For ALL integers `n ≥ C_stage10` at explicit constant algebraic degree `D_stage10`:
     `1000000 * n ≤ 333118 * F.andSize + 1000000 * C_stage10` (`L^AND ≥ 3.001939 n - O(1)`).

3. **Theorem 1.3 (`exit3_normal_termination_ceiling` & `choice2_tight_comb2a_and_four_n_ceiling`):**
   - Exact Exit-3 ceiling `α_outer* ≥ μ₀ / (1 + μ₀ - β₀)` attained at the zero-remaining-gates
     normal-termination vertex `(f*, k*)`, and `Exit3(1/3) < 1/3 ↔ S₁₁ < 2`.
   - Exact Choice-2 per-eliminated-gate `Comb (2, *)` rate `r_{2a} = γ₂ (1 - 2 μ₀) ≤ μ₀ ↔
     γ₂ / (1 + 2 γ₂) ≤ μ₀`, proof that Choice 2 at `γ₂ = 1, μ₀ = 1/3` beats `3n` iff `β₁ < 1`,
     and exact `4.0000 n` (`α = 1/4`) `K3-Kill` outer-engine ceiling even at zero-cost freezing.

4. **Theorem 1.4 (`random_sharing_collapse_exact_counting`):**
   Exact finite-field counting proof that for EVERY `F_ro : ReadOnceMultFormula` (`m := F_ro.numVars`),
   EVERY `r ≥ 2`, and EVERY `n ≥ 1`, letting `c := affDegCodim F_ro.eval r` (already bounded by
   `(4 * F_ro.andSize + 2) / (log₂ r + 2)` via Module 23!), the number of affine pullbacks
   `(A, b) ∈ (Fin m → Fin n → F2) × (Fin m → F2)` obeying `affDegCodim (fun x => F_ro.eval (A x + b)) r ≤ c`
   satisfies `(2 ^ n - 2 ^ c) * 2 ^ (m * n + m) ≤ 2 ^ n * good.card` (and
   `2 ^ n * 2 ^ (m * n + m) ≤ 2 ^ n * good.card + (2 ^ c - 1) * 2 ^ (m * n + m)`).

## Part 2 — Over-Every-Field `⋀^4` Depth-2 Circuit Lower Bounds & Quadratic-Fiber Fourier Bound

5. **Theorem 2.1 (`depth2_layer1_derivation_identity`):**
   Over ANY commutative ring `K` (with exact ring isomorphism to Module 28's `SqFreePoly n F2`
   over `F2`), proves the exact Layer-1 Derivation Identity `ι_u ω = ∑_i (ι_u Γ_i) ∧ L_i ∧ R_i`
   for any depth-2 homogeneous 4-form `ω = ∑_{j=1}^{q₂} A_j ∧ B_j` with `A_j, B_j` in the span of
   `q₁` simple 2-forms `L_i ∧ R_i` (completely independent of `q₂`!).

6. **Theorem 2.2 (`depth2_layer1_n_two_thirds_every_field`):**
   Over EVERY field `K`, proves via the unbalanced ideal flattening `Φ₀^{X, Y} : X → ⋀^3 Y^*`
   (`dim Y = b`, `dim X = C(b, 3)`, `n = C(b, 3) + b`) that EVERY depth-2 representation of
   `ω_{X, Y}` with arbitrary `q₂` satisfies `b * (b - 1) ≤ 6 * q₁` (`q₁ ≥ (6^{-1/3} - o(1)) n^{2/3}`).

7. **Theorem 2.3 (`unbalanced_four_partite_flattening_sqrt_n_every_field`):**
   Over EVERY field `K`, proves the exact per-gate rank cap `rank(F_{12|34}(A ∧ B)) ≤ 4 * k - 2`
   on the unbalanced 4-partite split `(k^2, 1, k, k)` (`n = (k + 1)^2`), proving
   `k * k ≤ (4 * k - 2) * q₂` (`q₂ ≥ (1/4) √n - O(1)` over EVERY field!).

8. **Theorem 2.4 (`depth2_quadratic_correlation_bound`):**
   Exact quadratic-Fourier identity AND 3-line fiber-pigeonhole bound over `F2`: for ANY depth-2
   `AndXorCircuit` `C` with `q₂ := C.depthTwoGates.card` Layer-2 gates (arbitrary `q₁`!), there
   exists a degree-`≤ 2` polynomial `Q` (`IsSumOfAffineProducts 2 Q`) such that
     `2 ^ n ≤ 2 ^ q₂ * Int.natAbs (∑ x, if C.eval x = Q x then (1 : ℤ) else -1)`
   (`q₂ ≥ -log₂ corr₂(C)`!).

9. **Theorem 2.5 (`char2_matrix_completion_equivalence_and_symplectic_defect_bound`):**
   Formalizes the exact surjective projection `π : ⋀^2(⋀^2 V^*) →ₗ[F2] ⋀^4 V^*` over `F2`,
   proves `π (M_{2,2}(ω)) = ω`, `T_{A, B} ∈ ker(π)`, exact skew-rank collapse
   `wedgeSubspaceDim ω = 2 * wedge22Rank ω` via Dickson symplectic decomposition, exact symplectic
   secant defect `2 * r * (r - 1)` with thresholds `n = 16` (`1784 < 1820`) and `n = 27`
   (`17469 < 17550`), AND constructs an explicit depth-2 `AndXorCircuit` computing
   `Tr_{𝔽_{2^n}/𝔽_2}(x^{15})` with `C.depthTwoGates.card ≤ n / 2` for ALL `n ≥ 1`!
-/

namespace ExteriorFourFormAndExactFormula

open scoped BigOperators
open Finset QuarticTraceMC QuarticTraceMC.AndXorCircuit GeneralDegreeTraceOre
  SuperThreeHalvesMC CutSinkAndReadOnce SharedFormulaAndTwoCNF
  ThreeMinusEpsSharedFormula SuperThreeNSharedFormula DepthDMultiLayerBounds

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ============================================================================
    PART 1: EXACT STAGE-10 `3.001948 n` WORLD RECORD, EXIT-3 / `4n` CEILINGS,
            AND RANDOM-SHARING COLLAPSE EXACT COUNTING
    ============================================================================ -/

section Part1_Stage10ExactRecord

universe u

private lemma isSumOfAffineProducts_comp_aff' {U W : Type*} [AddCommGroup U] [Module F2 U]
    [AddCommGroup W] [Module F2 W] {d : ℕ} {g : W → F2}
    (hg : IsSumOfAffineProducts d g) (a : W) (φ : U →ₗ[F2] W) :
    IsSumOfAffineProducts d (fun u : U => g (a + φ u)) := by
  rcases hg with ⟨N, m, Lf, cf, hm, hEq⟩
  refine ⟨N, m, fun i j => (Lf i j).comp φ, fun i j => Lf i j a + cf i j, hm, fun u => ?_⟩
  dsimp only
  rw [hEq (a + φ u)]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [LinearMap.comp_apply, map_add]; ring

private lemma affConstCodim_mul_le_left'' {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (X Y : SharedMultFormula K) (hX : ∃ p : K, X.eval p = 0) :
    affConstCodim (SharedMultFormula.mul X Y).eval 0 ≤ affConstCodim X.eval 0 := by
  rcases affConstCodim_spec hX with ⟨a, W, hdim, hconst⟩
  refine affConstCodim_le_of_has ⟨a, W, hdim, fun w => ?_⟩
  simp [SharedMultFormula.eval, hconst w]

/-- Next-stage computable degree `R_next` for iterating Module 27's Split-Bypass + Promote-First
outer engine one full stage from `r_k`. -/
def nextSuper3R (M₀ q₁ M₁ q₂ M_prod r_k : ℕ) : ℕ :=
  let r_sb := (RichFormula.M_sink q₁ + 1) * max M₀ r_k
  let r_cur := 2 * r_sb - 1
  let R_out := (RichFormula.M_sink q₂ + 1) * max M₁ r_cur
  max (M_prod + 1) (max R_out (M₀ * M₀) + r_k - 1)

private lemma nextSuper3R_pos {M₀ q₁ M₁ q₂ M_prod r_k : ℕ} :
    1 ≤ nextSuper3R M₀ q₁ M₁ q₂ M_prod r_k := by
  unfold nextSuper3R
  exact le_trans (Nat.le_add_left 1 M_prod) (le_max_left _ _)

/-- **Generic Exact-Farkas Single-Stage Upgrade Theorem (`super3_generic_stage_step`):**
Reuses Module 27's `split_bypass_outcome_lemma`, `super_kill_dichotomy_type_F`, and
`promote_first_k3_outer_step` with closed-form algebraic Farkas proofs for all 5 continuous
2D-polygon exits (`hE1..hE5`), upgrading ANY `(r_k, α_k)` global bound to
`(nextSuper3R M₀ q₁ M₁ q₂ M_prod r_k, α_next)` from purely scalar inequalities! -/
theorem super3_generic_stage_step
    {r_k M₀ q₁ M₁ q₂ M₂ M_prod : ℕ}
    {α_k α_next θ lam β₁ γ₂ μ₀ β₀ c₂a c₁₂ f_cap x_cut G_cert : ℝ}
    (hr_k : 1 ≤ r_k) (hM₀ : 2 ≤ M₀) (hq₁ : 1 ≤ q₁) (hM₁ : 1 ≤ M₁)
    (hq₂ : 1 ≤ q₂) (hM₂ : 1 ≤ M₂) (hMprod : 1 ≤ M_prod)
    -- Split-Bypass scalar checks
    (hαk_pos : 0 < α_k) (hθ_pos : 0 < θ)
    (hθ_lt_p : θ < 1 / 2 - 1 / (2 * (M₀ : ℝ)))
    (hp_lam : 1 < (1 / 2 - 1 / (2 * (M₀ : ℝ))) * lam)
    (hθ_lam : θ * lam < 1)
    (hcoeff : α_k * (1 - θ) * (1 / 2 - 1 / (2 * (M₀ : ℝ))) / θ < 1 / 2 + 1 / (2 * (M₀ : ℝ)))
    (hβ₁_ub :
      max (max (θ / (1 - θ)) (α_k * lam))
        (max (α_k * (1 - θ) / θ)
          ((1 / 2 + 1 / (2 * (M₀ : ℝ))) *
            ((1 - θ * lam) / ((1 - (1 / 2 + 1 / (2 * (M₀ : ℝ)))) - θ)) +
            α_k * (1 - θ) *
            (((1 - (1 / 2 + 1 / (2 * (M₀ : ℝ)))) * lam - 1) /
              ((1 - (1 / 2 + 1 / (2 * (M₀ : ℝ)))) - θ)))) ≤ β₁)
    (hγ₂_ub : 2 * (1 / 2 + 1 / (2 * (M₀ : ℝ))) / (1 - (1 / 2 + 1 / (2 * (M₀ : ℝ)))) ≤ γ₂)
    -- Super-Kill scalar checks
    (hβ₁_pos : 0 < β₁) (hγ₂_pos : 0 < γ₂) (hmono : γ₂ ≤ β₁ * (1 + γ₂))
    (hμ₀_pos : 0 < μ₀) (hμ₀_lt : μ₀ < 1 / 2)
    (hβ₀_ub : (2 * β₁ + β₁ ^ 2) * (1 / 2 - μ₀) + (2 * β₁ + β₁ ^ 2) / (2 * (M₁ : ℝ)) ≤ β₀)
    (hc₂a_ub : γ₂ * (1 / 2 - μ₀) + 1 / (2 * (q₁ : ℝ)) + (γ₂ + 2) / (2 * (M₁ : ℝ)) ≤ c₂a)
    (hc₁₂_ub : (β₁ + γ₂ * (1 + β₁)) * (1 / 2 - μ₀) + 1 / (q₁ : ℝ) +
      (β₁ + γ₂ * (2 + β₁) + 2) / (2 * (M₁ : ℝ)) ≤ c₁₂)
    -- Outer-engine & 5-exit Farkas scalar checks (with `δ_hi := 1 - 2 * α_next + 1 / M₂`)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_le_α : β₀ ≤ α_k) (hα_le_μ₀ : α_k ≤ μ₀)
    (hc₂a_le : c₂a ≤ μ₀ ^ 2) (hc₁₂_avg : c₁₂ ≤ (μ₀ + β₀) / 2)
    (hc₂a_le_c₁₂ : c₂a ≤ c₁₂) (hc₁₂_le_α : c₁₂ ≤ α_k)
    (hf_cap_nn : 0 ≤ f_cap)
    (hE1_sc : β₀ * f_cap + μ₀ * (1 - f_cap) ≤ G_cert)
    (hE2_cf : 0 ≤ (β₀ - 2 * c₁₂ + α_k) + (1 + β₀) * (μ₀ - α_k) / (1 - μ₀))
    (hE2_sc : β₀ * f_cap + α_k * (1 - f_cap) +
      (μ₀ - α_k) * ((1 - 2 * α_next + 1 / (M₂ : ℝ)) + β₀ * f_cap + 1 / (2 * (M₂ : ℝ))) / (1 - μ₀) ≤ G_cert)
    (hE3_sc : (β₀ + (μ₀ - β₀) * (1 - 2 * α_next + 1 / (M₂ : ℝ))) / (1 - μ₀ + β₀) +
      1 / (q₂ : ℝ) + 1 / (M₂ : ℝ) ≤ G_cert)
    (hE4_num : 0 ≤ β₀ * (1 + 2 * μ₀) + μ₀ * (1 - 2 * μ₀))
    (hE4_u :
      let num_w := β₀ * (1 + 2 * μ₀) + μ₀ * (1 - 2 * μ₀)
      let w := num_w / (num_w + (μ₀ - β₀))
      0 ≤ (1 - w) * β₀ * (1 + 2 * μ₀) + w * (β₀ - α_k))
    (hE4_sc :
      let num_w := β₀ * (1 + 2 * μ₀) + μ₀ * (1 - 2 * μ₀)
      let w := num_w / (num_w + (μ₀ - β₀))
      let u := (1 - w) * β₀ * (1 + 2 * μ₀) + w * (β₀ - α_k)
      (1 - w) * μ₀ * (2 * (1 - 2 * α_next + 1 / (M₂ : ℝ)) + 1 / (M₂ : ℝ)) + w * α_k + u ≤ G_cert)
    (hE5_wC : 0 ≤ c₁₂ - β₀ / (1 - μ₀ + β₀))
    (hE5_wB : 0 ≤ (μ₀ - β₀) / (1 - μ₀ + β₀) - 2 * (c₁₂ - β₀ / (1 - μ₀ + β₀)))
    (hE5_sc : β₀ / (1 - μ₀ + β₀) +
      ((μ₀ - β₀) / (1 - μ₀ + β₀)) * (1 - 2 * α_next + 1 / (M₂ : ℝ)) +
      (c₁₂ - β₀ / (1 - μ₀ + β₀)) / (M₂ : ℝ) ≤ G_cert)
    -- Product dichotomy scalar checks
    (hα_next_pos : 0 < α_next) (hG_le_αk : G_cert ≤ α_k)
    (hx_cut_pos : 0 < x_cut) (hM₂_le_xcut : (M₂ : ℝ) ≤ x_cut * (M_prod : ℝ))
    (hg0_ge_αk : α_k ≤ ((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1) + 1 / (M₀ : ℝ))
    (hCase1_sc : (((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1) + 1 / (M₀ : ℝ)) * x_cut +
      α_k * (1 - x_cut) - (((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1)) * α_next +
      (2 * (((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1)) + 1) / (M_prod : ℝ) ≤ α_next)
    (hCase2_sc : (G_cert - α_k) * x_cut + α_k ≤ α_next)
    (hIH : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (G : SharedMultFormula V), (affDegCodim G.eval r_k : ℝ) ≤ α_k * (G.andSize : ℝ))
    {K : Type u} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
    (F : SharedMultFormula K) :
    (affDegCodim F.eval (nextSuper3R M₀ q₁ M₁ q₂ M_prod r_k) : ℝ) ≤ α_next * (F.andSize : ℝ) := by
  set r_sb : ℕ := (RichFormula.M_sink q₁ + 1) * max M₀ r_k
  set r_cur : ℕ := 2 * r_sb - 1
  set R_out : ℕ := (RichFormula.M_sink q₂ + 1) * max M₁ r_cur
  set R_next : ℕ := nextSuper3R M₀ q₁ M₁ q₂ M_prod r_k
  have hR_next_def : R_next = max (M_prod + 1) (max R_out (M₀ * M₀) + r_k - 1) := rfl
  have hr_sb_ge2 : 2 ≤ r_sb := by
    have h1 : 2 ≤ RichFormula.M_sink q₁ := RichFormula.M_sink_pos hq₁
    have h2 : 2 ≤ max M₀ r_k := le_trans hM₀ (le_max_left _ _)
    dsimp only [r_sb]; nlinarith only [h1, h2]
  have hr_k_le_rcur : r_k ≤ r_cur := by
    have h1 : 2 ≤ RichFormula.M_sink q₁ := RichFormula.M_sink_pos hq₁
    have h2 : r_k ≤ max M₀ r_k := le_max_right _ _
    have h3 : 2 * r_k ≤ 2 * r_sb := by dsimp only [r_sb]; nlinarith only [h1, h2]
    dsimp only [r_cur]; omega
  have hRout_pos : 1 ≤ R_out := by
    have h1 : 2 ≤ RichFormula.M_sink q₂ := RichFormula.M_sink_pos hq₂
    have h2 : 1 ≤ max M₁ r_cur := le_trans hM₁ (le_max_left _ _)
    dsimp only [R_out]; nlinarith only [h1, h2]
  have hμ₀_lt1 : μ₀ < 1 := by linarith only [hμ₀_lt]
  -- Step 1: Split-Bypass oracle
  have hSB : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (X : SharedMultFormula V), (∃ x₀ : V, X.eval x₀ = 0) →
      (∃ c : ℕ, HasDegLtRestriction X.eval r_sb c ∧
        (c : ℝ) ≤ β₁ * ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ)) ∨
      (∃ (b : F2) (c : ℕ), HasConstRestriction X.eval b c ∧
        (c : ℝ) ≤ γ₂ * ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) +
          (1 / (q₁ : ℝ)) * (X.andSize : ℝ) + 1) := fun V _ _ _ X hX0 => by
    have hsb := split_bypass_outcome_lemma (r_k := r_k) (M₀ := M₀) (q₁ := q₁)
      (α_k := α_k) (θ := θ) (lam := lam)
      hr_k hM₀ hq₁ hαk_pos hθ_pos hθ_lt_p hp_lam hθ_lam hcoeff hIH X hX0
    rcases hsb with ⟨c, hdeg, hc⟩ | ⟨b, c, hconst, hc⟩
    · left; exact ⟨c, hdeg, le_trans hc (mul_le_mul_of_nonneg_right hβ₁_ub (Nat.cast_nonneg _))⟩
    · right
      refine ⟨b, c, hconst, ?_⟩
      have hΔ_nn : (0 : ℝ) ≤ ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hc, hγ₂_ub, hΔ_nn]
  -- Step 2: Super-Kill oracle
  have hSK : ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
      (A B : SharedMultFormula V), NonConst A.eval → NonConst B.eval →
      M₁ ≤ A.andSize + B.andSize + 1 →
      μ₀ * ((A.andSize + B.andSize + 1 : ℕ) : ℝ) <
        (affConstCodim (SharedMultFormula.mul A B).eval 0 : ℝ) →
      SuperKillOutcome V A B r_cur μ₀ β₀ c₂a c₁₂ := fun V _ _ _ A B hA hB ht hTypeF => by
    have hsk := super_kill_dichotomy_type_F (r_sb := r_sb) (q₁ := q₁) (M₁ := M₁)
      (β₁ := β₁) (γ₂ := γ₂) (μ₀ := μ₀)
      hr_sb_ge2 hq₁ hM₁ hβ₁_pos hγ₂_pos hmono hμ₀_pos hμ₀_lt hSB A B hA hB ht hTypeF
    have ht_nn : (0 : ℝ) ≤ ((A.andSize + B.andSize + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases hsk with ⟨a, W, c, hdim, hc, hdeg⟩ | ⟨a, W, c, rem, hdim, hc, hle, hdrop, hev⟩ |
        ⟨a, W, c, frz, hdim, hc, hlt, hdeg, hev⟩
    · exact SuperKillOutcome.freeze11 a W c hdim
        (le_trans hc (mul_le_mul_of_nonneg_right hβ₀_ub ht_nn)) hdeg
    · exact SuperKillOutcome.kill2a a W c rem hdim
        (le_trans hc (mul_le_mul_of_nonneg_right hc₂a_ub ht_nn)) hle hdrop hev
    · exact SuperKillOutcome.split12 a W c frz hdim
        (le_trans hc (mul_le_mul_of_nonneg_right hc₁₂_ub ht_nn)) hlt hdeg hev
  -- Step 3: Exact closed-form Farkas proofs of all 5 continuous polygon exits!
  set δ_hi : ℝ := 1 - 2 * α_next + 1 / (M₂ : ℝ)
  have h1mμ_pos : 0 < 1 - μ₀ := by linarith only [hμ₀_lt]
  have hD_pos : 0 < 1 - μ₀ + β₀ := by linarith only [hμ₀_lt, hβ₀_nn]
  have hE1 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f → f_cap ≤ f + p →
      β₀ * (f + p) + μ₀ * k + α_k * (1 - f - p - k) ≤ G_cert := by
    intro f k p _ _ _ _ hfkp _ hfp
    have h1 : β₀ * (f + p) + μ₀ * k + α_k * (1 - f - p - k) ≤ β₀ * (f + p) + μ₀ * (1 - f - p) := by
      nlinarith only [hα_le_μ₀, hfkp]
    have h2 : β₀ * (f + p) + μ₀ * (1 - f - p) ≤ β₀ * f_cap + μ₀ * (1 - f_cap) := by
      nlinarith only [hβ₀_le_α, hα_le_μ₀, hfp]
    linarith only [h1, h2, hE1_sc]
  have hE2 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      p ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (M₂ : ℝ) →
      2 * (f_cap - f) ≤ p →
      β₀ * f + μ₀ * k + c₁₂ * p + α_k * (1 - f - k - p) ≤ G_cert := by
    intro f k p _ hfc _ _ _ _ hpdeff h2fc
    have hstep1 : β₀ * f + μ₀ * k + c₁₂ * p + α_k * (1 - f - k - p) ≤
        (β₀ - 2 * c₁₂ + α_k) * f + (μ₀ - α_k) * k + 2 * c₁₂ * f_cap + α_k * (1 - 2 * f_cap) := by
      nlinarith only [hc₁₂_le_α, h2fc]
    have hk_ub : k ≤ (δ_hi - f_cap + (1 + β₀) * f + 1 / (2 * (M₂ : ℝ))) / (1 - μ₀) := by
      rw [le_div_iff₀ h1mμ_pos]
      have hhalf : 2 * (1 / (2 * (M₂ : ℝ))) = 1 / (M₂ : ℝ) := by ring
      linarith only [hpdeff, h2fc, hhalf]
    have hstep2 : (μ₀ - α_k) * k ≤
        (μ₀ - α_k) * ((δ_hi - f_cap + (1 + β₀) * f + 1 / (2 * (M₂ : ℝ))) / (1 - μ₀)) :=
      mul_le_mul_of_nonneg_left hk_ub (by linarith only [hα_le_μ₀])
    have hsplit : (β₀ - 2 * c₁₂ + α_k) * f +
        (μ₀ - α_k) * ((δ_hi - f_cap + (1 + β₀) * f + 1 / (2 * (M₂ : ℝ))) / (1 - μ₀)) +
        2 * c₁₂ * f_cap + α_k * (1 - 2 * f_cap) =
        ((β₀ - 2 * c₁₂ + α_k) + (1 + β₀) * (μ₀ - α_k) / (1 - μ₀)) * f +
        2 * c₁₂ * f_cap + α_k * (1 - 2 * f_cap) +
        (μ₀ - α_k) * (δ_hi - f_cap + 1 / (2 * (M₂ : ℝ))) / (1 - μ₀) := by ring
    have hstep3 : ((β₀ - 2 * c₁₂ + α_k) + (1 + β₀) * (μ₀ - α_k) / (1 - μ₀)) * f ≤
        ((β₀ - 2 * c₁₂ + α_k) + (1 + β₀) * (μ₀ - α_k) / (1 - μ₀)) * f_cap :=
      mul_le_mul_of_nonneg_left hfc hE2_cf
    have hcollapse :
        ((β₀ - 2 * c₁₂ + α_k) + (1 + β₀) * (μ₀ - α_k) / (1 - μ₀)) * f_cap +
        2 * c₁₂ * f_cap + α_k * (1 - 2 * f_cap) +
        (μ₀ - α_k) * (δ_hi - f_cap + 1 / (2 * (M₂ : ℝ))) / (1 - μ₀) =
        β₀ * f_cap + α_k * (1 - f_cap) +
        (μ₀ - α_k) * (δ_hi + β₀ * f_cap + 1 / (2 * (M₂ : ℝ))) / (1 - μ₀) := by ring
    linarith only [hstep1, hstep2, hsplit, hstep3, hcollapse, hE2_sc]
  have hE3 : ∀ f k : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → f + k ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      β₀ * f + μ₀ * k + 1 / (q₂ : ℝ) + 1 / (M₂ : ℝ) ≤ G_cert := by
    intro f k _ _ _ hfk hdeff
    have hid : (1 - μ₀ + β₀) * (β₀ * f + μ₀ * k) =
        β₀ * (f + k) + (μ₀ - β₀) * ((1 - μ₀) * k - β₀ * f) := by ring
    have hmul : (1 - μ₀ + β₀) * (β₀ * f + μ₀ * k) ≤ β₀ + (μ₀ - β₀) * δ_hi := by
      rw [hid]
      have h1 : β₀ * (f + k) ≤ β₀ := by nlinarith only [hβ₀_nn, hfk]
      have h2 : (μ₀ - β₀) * ((1 - μ₀) * k - β₀ * f) ≤ (μ₀ - β₀) * δ_hi := by
        nlinarith only [hβ₀_le_α, hα_le_μ₀, hdeff]
      linarith only [h1, h2]
    have hdiv : β₀ * f + μ₀ * k ≤ (β₀ + (μ₀ - β₀) * δ_hi) / (1 - μ₀ + β₀) := by
      rw [le_div_iff₀ hD_pos]; linarith only [hmul]
    linarith only [hdiv, hE3_sc]
  have hE4 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      p ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (M₂ : ℝ) →
      min (β₀ * f + μ₀ * k + μ₀ * p) (β₀ * f + μ₀ * k + α_k * (1 - f - k)) ≤ G_cert := by
    intro f k p _ _ _ hp hfkp _ hpdeff
    set num_w : ℝ := β₀ * (1 + 2 * μ₀) + μ₀ * (1 - 2 * μ₀)
    set den_w : ℝ := num_w + (μ₀ - β₀)
    set w : ℝ := num_w / den_w
    set u : ℝ := (1 - w) * β₀ * (1 + 2 * μ₀) + w * (β₀ - α_k)
    have hμmβ_nn : 0 ≤ μ₀ - β₀ := by linarith only [hβ₀_le_α, hα_le_μ₀]
    have hden_pos : 0 < den_w := by
      have hid_d : den_w = 2 * μ₀ * (1 - μ₀ + β₀) := by dsimp only [den_w, num_w]; ring
      rw [hid_d]; nlinarith only [hμ₀_pos, hD_pos]
    have hw_nn : 0 ≤ w := div_nonneg hE4_num (le_of_lt hden_pos)
    have hw_le1 : w ≤ 1 := (div_le_one hden_pos).mpr (by dsimp only [den_w]; linarith only [hμmβ_nn])
    have h1mw_nn : 0 ≤ 1 - w := by linarith only [hw_le1]
    have hmin_le :
        min (β₀ * f + μ₀ * k + μ₀ * p) (β₀ * f + μ₀ * k + α_k * (1 - f - k)) ≤
        (1 - w) * (β₀ * f + μ₀ * k + μ₀ * p) + w * (β₀ * f + μ₀ * k + α_k * (1 - f - k)) := by
      have hA := mul_le_mul_of_nonneg_left (min_le_left (β₀ * f + μ₀ * k + μ₀ * p)
        (β₀ * f + μ₀ * k + α_k * (1 - f - k))) h1mw_nn
      have hB := mul_le_mul_of_nonneg_left (min_le_right (β₀ * f + μ₀ * k + μ₀ * p)
        (β₀ * f + μ₀ * k + α_k * (1 - f - k))) hw_nn
      linarith only [hA, hB]
    have hA_ub : β₀ * f + μ₀ * k + μ₀ * p ≤
        β₀ * (1 + 2 * μ₀) * f + μ₀ * (2 * μ₀ - 1) * k + μ₀ * (2 * δ_hi + 1 / (M₂ : ℝ)) := by
      nlinarith only [hpdeff, hμ₀_pos]
    have hcomb_le :
        (1 - w) * (β₀ * f + μ₀ * k + μ₀ * p) + w * (β₀ * f + μ₀ * k + α_k * (1 - f - k)) ≤
        (1 - w) * (β₀ * (1 + 2 * μ₀) * f + μ₀ * (2 * μ₀ - 1) * k + μ₀ * (2 * δ_hi + 1 / (M₂ : ℝ))) +
        w * (β₀ * f + μ₀ * k + α_k * (1 - f - k)) := by
      nlinarith only [hA_ub, h1mw_nn]
    have hcoeff_eq : (1 - w) * μ₀ * (2 * μ₀ - 1) + w * (μ₀ - α_k) = u := by
      have hne : den_w ≠ 0 := ne_of_gt hden_pos
      dsimp only [u, w]
      have hdiff : ((1 - num_w / den_w) * μ₀ * (2 * μ₀ - 1) + num_w / den_w * (μ₀ - α_k)) -
          ((1 - num_w / den_w) * β₀ * (1 + 2 * μ₀) + num_w / den_w * (β₀ - α_k)) =
          (num_w * (μ₀ - β₀) - (den_w - num_w) * num_w) / den_w := by
        dsimp only [num_w]; field_simp; ring
      have hnum0 : num_w * (μ₀ - β₀) - (den_w - num_w) * num_w = 0 := by
        dsimp only [den_w]; ring
      rw [hnum0, zero_div] at hdiff
      linarith only [hdiff]
    have hexpand :
        (1 - w) * (β₀ * (1 + 2 * μ₀) * f + μ₀ * (2 * μ₀ - 1) * k + μ₀ * (2 * δ_hi + 1 / (M₂ : ℝ))) +
        w * (β₀ * f + μ₀ * k + α_k * (1 - f - k)) =
        u * f + ((1 - w) * μ₀ * (2 * μ₀ - 1) + w * (μ₀ - α_k)) * k +
        (1 - w) * μ₀ * (2 * δ_hi + 1 / (M₂ : ℝ)) + w * α_k := by
      dsimp only [u]; ring
    rw [hexpand, hcoeff_eq] at hcomb_le
    have hu_fk : u * f + u * k ≤ u := by nlinarith only [hE4_u, hfkp, hp]
    linarith only [hmin_le, hcomb_le, hu_fk, hE4_sc]
  have hE5 : ∀ f k p : ℝ, 0 ≤ f → f ≤ f_cap → 0 ≤ k → 0 ≤ p → f + k + p ≤ 1 →
      (1 - μ₀) * k ≤ δ_hi + β₀ * f →
      p ≤ 2 * (δ_hi + β₀ * f - (1 - μ₀) * k) + 1 / (M₂ : ℝ) →
      β₀ * f + μ₀ * k + max c₂a c₁₂ * p ≤ G_cert := by
    intro f k p _ _ _ _ hfkp hdeff hpdeff
    rw [max_eq_right hc₂a_le_c₁₂]
    set S : ℝ := (μ₀ - β₀) / (1 - μ₀ + β₀)
    set wA : ℝ := β₀ / (1 - μ₀ + β₀)
    set wC : ℝ := c₁₂ - wA
    set wB : ℝ := S - 2 * wC
    have hwA_nn : 0 ≤ wA := div_nonneg hβ₀_nn (le_of_lt hD_pos)
    have hD_ne : 1 - μ₀ + β₀ ≠ 0 := ne_of_gt hD_pos
    have hid : β₀ * f + μ₀ * k + c₁₂ * p =
        wA * (f + k + p) + wB * ((1 - μ₀) * k - β₀ * f) +
        wC * (p + 2 * (1 - μ₀) * k - 2 * β₀ * f) := by
      dsimp only [wB, wC, wA, S]; field_simp; ring
    have h1 : wA * (f + k + p) ≤ wA := by nlinarith only [hwA_nn, hfkp]
    have h2 : wB * ((1 - μ₀) * k - β₀ * f) ≤ wB * δ_hi := by nlinarith only [hE5_wB, hdeff]
    have h3 : wC * (p + 2 * (1 - μ₀) * k - 2 * β₀ * f) ≤ wC * (2 * δ_hi + 1 / (M₂ : ℝ)) := by
      nlinarith only [hE5_wC, hpdeff]
    have hsum_eq : wA + wB * δ_hi + wC * (2 * δ_hi + 1 / (M₂ : ℝ)) =
        wA + S * δ_hi + wC / (M₂ : ℝ) := by dsimp only [wB]; ring
    linarith only [hid, h1, h2, h3, hsum_eq, hE5_sc]
  -- Step 4: Product dichotomy via `kill_or_freeze_of_product_dichotomy`
  refine kill_or_freeze_of_product_dichotomy (M := M_prod) hMprod (le_max_left _ _)
    (le_of_lt hα_next_pos) (fun U _ _ _ X₀ Y₀ hX₀_nc hY₀_nc ht_ge => ?_) F
  set H : SharedMultFormula U := .mul X₀ Y₀
  set t : ℕ := H.andSize
  by_cases hKill : (affConstCodim H.eval 0 : ℝ) ≤ α_next * (t : ℝ)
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
      rw [hHeq]; exact affConstCodim_mul_le_left'' X Y ⟨p₀, hp₀⟩
    have hc₀_X_le : affConstCodim X.eval 0 ≤ X.andSize + 1 :=
      affConstCodim_le_of_has (shared_formula_hasConstRestriction X ⟨p₀, hp₀⟩)
    have hc₀_X_gt : α_next * (t : ℝ) < (affConstCodim X.eval 0 : ℝ) :=
      lt_of_lt_of_le hKill (by exact_mod_cast hc₀_H_le_X)
    have hΔ_eq : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) =
        (X.andSize : ℝ) + 1 - (affConstCodim X.eval 0 : ℝ) := by
      have h1 : (X.andSize + 1 - affConstCodim X.eval 0) + affConstCodim X.eval 0 = X.andSize + 1 :=
        Nat.sub_add_cancel hc₀_X_le
      have h1r : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) + (affConstCodim X.eval 0 : ℝ) =
          (X.andSize : ℝ) + 1 := by exact_mod_cast h1
      linarith only [h1r]
    have hXY_sum : (X.andSize : ℝ) + (Y.andSize : ℝ) = (t : ℝ) - 1 := by
      have : (X.andSize : ℝ) + (Y.andSize : ℝ) + 1 = (t : ℝ) := by exact_mod_cast hXY_sz
      linarith only [this]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have ht_r : (M_prod : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
    have hMprod_pos : (0 : ℝ) < (M_prod : ℝ) := by exact_mod_cast (show 0 < M_prod by omega)
    have combine_XY : ∀ (r_X : ℕ), 1 ≤ r_X → r_X + r_k - 1 ≤ R_next →
        (affDegCodim H.eval R_next : ℝ) ≤
          (affDegCodim X.eval r_X : ℝ) + α_k * (Y.andSize : ℝ) := by
      intro r_X hr_X_pos hr_X
      obtain ⟨a₁, W₁, hdim₁, hX_deg⟩ := affDegCodim_spec X.eval r_X
      let Y₁ : SharedMultFormula W₁ := Y.restrictSub a₁ W₁
      have hY_ih := hIH W₁ Y₁
      rw [Y.restrictSub_andSize] at hY_ih
      obtain ⟨a₂, W₂, hdim₂, hY_deg⟩ := affDegCodim_spec Y₁.eval r_k
      have hH_degW₁ : HasDegLtRestriction (fun u : W₁ => H.eval (a₁ + u.val)) R_next
          (affDegCodim Y₁.eval r_k) := by
        refine ⟨a₂, W₂, hdim₂, ?_⟩
        have hX_W₂ := isSumOfAffineProducts_comp_aff' hX_deg a₂ W₂.subtype
        have hY_W₂ : IsSumOfAffineProducts (r_k - 1)
            (fun w : W₂ => Y.eval (a₁ + (a₂ + w.val).val)) := by
          have hfn : (fun w : W₂ => Y.eval (a₁ + (a₂ + w.val).val)) = fun w => Y₁.eval (a₂ + w.val) :=
            funext fun w => (Y.restrictSub_eval a₁ W₁ (a₂ + w.val)).symm
          rw [hfn]; exact hY_deg
        have hfn : (fun w : W₂ => H.eval (a₁ + (a₂ + w.val).val)) =
            fun w : W₂ => X.eval (a₁ + (a₂ + w.val).val) * Y.eval (a₁ + (a₂ + w.val).val) :=
          funext fun w => hH_eval _
        rw [hfn]
        exact (hX_W₂.mul hY_W₂).mono (by omega)
      have hcod_nat : affDegCodim H.eval R_next ≤ affDegCodim X.eval r_X + affDegCodim Y₁.eval r_k :=
        affDegCodim_le_of_has (hasDegLtRestriction_trans_subspace a₁ W₁ hdim₁ hH_degW₁)
      have hcod_r : (affDegCodim H.eval R_next : ℝ) ≤
          (affDegCodim X.eval r_X : ℝ) + (affDegCodim Y₁.eval r_k : ℝ) := by exact_mod_cast hcod_nat
      linarith only [hcod_r, hY_ih]
    change (affDegCodim H.eval R_next : ℝ) ≤ α_next * (t : ℝ)
    by_cases hSmallX : (X.andSize : ℝ) ≤ x_cut * (t : ℝ)
    · -- Case 1: `X.andSize ≤ x_cut * t` → Wave 5 Theorem 1 (`theorem_p_sharp`)!
      have hM0_lt_sq : M₀ < M₀ * M₀ := by nlinarith only [hM₀]
      have hPsharp := theorem_p_sharp X hp₀ hM₀ hM0_lt_sq
      have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (show 0 < M₀ by omega)
      have hM0_ratio : ((M₀ : ℝ) / ((M₀ * M₀ : ℕ) : ℝ)) = 1 / (M₀ : ℝ) := by
        push_cast; field_simp
      rw [hM0_ratio] at hPsharp
      have hcomb := combine_XY (M₀ * M₀) (by nlinarith only [hM₀]) (by
        have h1 : M₀ * M₀ ≤ max R_out (M₀ * M₀) := le_max_right _ _
        have h2 : max R_out (M₀ * M₀) + r_k - 1 ≤ R_next := by rw [hR_next_def]; exact le_max_right _ _
        omega)
      set g0 : ℝ := ((M₀ : ℝ) + 1) / ((M₀ : ℝ) - 1)
      have hg0_pos : 0 < g0 := by
        have h2 : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
        exact div_pos (by linarith only [h2]) (by linarith only [h2])
      have hΔ_lt : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) + 1 <
          (X.andSize : ℝ) + 2 - α_next * (t : ℝ) := by linarith only [hΔ_eq, hc₀_X_gt]
      have hstep1 : (affDegCodim H.eval R_next : ℝ) ≤
          (g0 + 1 / (M₀ : ℝ) - α_k) * (X.andSize : ℝ) + (α_k - g0 * α_next) * (t : ℝ) +
          (2 * g0 + 1) := by
        have h1 : g0 * (((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) + 1) ≤
            g0 * ((X.andSize : ℝ) + 2 - α_next * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hΔ_lt) (le_of_lt hg0_pos)
        nlinarith only [hcomb, hPsharp, h1, hXY_sum, hαk_pos]
      have hstep2 : (g0 + 1 / (M₀ : ℝ) - α_k) * (X.andSize : ℝ) ≤
          (g0 + 1 / (M₀ : ℝ) - α_k) * (x_cut * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hSmallX (by linarith only [hg0_ge_αk])
      have hstep3 : 2 * g0 + 1 ≤ ((2 * g0 + 1) / (M_prod : ℝ)) * (t : ℝ) := by
        have h1 : (1 : ℝ) ≤ (t : ℝ) / (M_prod : ℝ) := (one_le_div hMprod_pos).mpr ht_r
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hg0_pos] : 0 ≤ 2 * g0 + 1)
        have h3 : (2 * g0 + 1) * ((t : ℝ) / (M_prod : ℝ)) = ((2 * g0 + 1) / (M_prod : ℝ)) * (t : ℝ) := by ring
        linarith only [h2, h3]
      have hCase1_t := mul_le_mul_of_nonneg_right hCase1_sc (le_of_lt ht_pos)
      have halg : ((g0 + 1 / (M₀ : ℝ)) * x_cut + α_k * (1 - x_cut) - g0 * α_next +
          (2 * g0 + 1) / (M_prod : ℝ)) * (t : ℝ) =
          (g0 + 1 / (M₀ : ℝ) - α_k) * (x_cut * (t : ℝ)) + (α_k - g0 * α_next) * (t : ℝ) +
          ((2 * g0 + 1) / (M_prod : ℝ)) * (t : ℝ) := by ring
      linarith only [hstep1, hstep2, hstep3, hCase1_t, halg]
    · -- Case 2: `x_cut * t < X.andSize` → `promote_first_k3_outer_step`!
      push Not at hSmallX
      have hX_ge : M₂ ≤ X.andSize := by
        have h1 : (M₂ : ℝ) ≤ (X.andSize : ℝ) := by
          have hx : x_cut * (M_prod : ℝ) ≤ x_cut * (t : ℝ) :=
            mul_le_mul_of_nonneg_left ht_r (le_of_lt hx_cut_pos)
          linarith only [hM₂_le_xcut, hx, hSmallX]
        exact_mod_cast h1
      have h2X_le_t : (2 : ℝ) * (X.andSize : ℝ) + 1 ≤ (t : ℝ) := by
        have : 2 * X.andSize + 1 ≤ t := by omega
        exact_mod_cast this
      have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (show 0 < M₂ by omega)
      have hΔ_le : ((X.andSize + 1 - affConstCodim X.eval 0 : ℕ) : ℝ) ≤ δ_hi * (X.andSize : ℝ) := by
        have hX_r : (M₂ : ℝ) ≤ (X.andSize : ℝ) := by exact_mod_cast hX_ge
        have h1 : (1 : ℝ) ≤ (1 / (M₂ : ℝ)) * (X.andSize : ℝ) := by
          rw [one_div, inv_mul_eq_div, one_le_div hM₂_pos]; exact hX_r
        have h2 : (X.andSize : ℝ) + 1 - (affConstCodim X.eval 0 : ℝ) <
            (1 - 2 * α_next) * (X.andSize : ℝ) + (1 - α_next) := by
          nlinarith only [hc₀_X_gt, h2X_le_t, hα_next_pos]
        dsimp only [δ_hi]
        nlinarith only [hΔ_eq, h1, h2, hα_next_pos]
      have hout := promote_first_k3_outer_step (r_k := r_k) (M₁ := M₁) (r_cur := r_cur)
        (q₂ := q₂) (M₂ := M₂) (α_k := α_k) (μ₀ := μ₀) (β₀ := β₀) (c₂a := c₂a) (c₁₂ := c₁₂)
        (f_cap := f_cap) (δ_hi := δ_hi) (G_cert := G_cert)
        hr_k hM₁ hr_k_le_rcur hq₂ hM₂ hβ₀_nn hβ₀_le_α hα_le_μ₀ hμ₀_lt1 hc₂a_le hc₁₂_avg
        hf_cap_nn hIH hSK hE1 hE2 hE3 hE4 hE5 X ⟨p₀, hp₀⟩ hX_ge hΔ_le
      change (affDegCodim X.eval R_out : ℝ) ≤ G_cert * (X.andSize : ℝ) at hout
      have hcomb := combine_XY R_out hRout_pos (by
        have h1 : R_out ≤ max R_out (M₀ * M₀) := le_max_left _ _
        have h2 : max R_out (M₀ * M₀) + r_k - 1 ≤ R_next := by rw [hR_next_def]; exact le_max_right _ _
        omega)
      have hstep : (affDegCodim H.eval R_next : ℝ) ≤ (G_cert - α_k) * (X.andSize : ℝ) + α_k * (t : ℝ) := by
        nlinarith only [hcomb, hout, hXY_sum, hαk_pos]
      have hmonoX : (G_cert - α_k) * (X.andSize : ℝ) ≤ (G_cert - α_k) * (x_cut * (t : ℝ)) := by
        nlinarith only [hG_le_αk, hSmallX]
      have hCase2_t := mul_le_mul_of_nonneg_right hCase2_sc (le_of_lt ht_pos)
      linarith only [hstep, hmonoX, hCase2_t]

/-! ### Exact 10-Stage Computable Degree Schedule (`R_stage2 .. R_stage10`) & World-Record Theorem -/

/-- Uniform one-step degree upgrade at `M₀ = q₁ = M₁ = q₂ = 200_000_000`, `M_prod = 800_000_000`. -/
def stageStepR (r_k : ℕ) : ℕ :=
  nextSuper3R 200000000 200000000 200000000 200000000 800000000 r_k

private lemma stageStepR_pos (r_k : ℕ) : 1 ≤ stageStepR r_k := nextSuper3R_pos

/-- Explicit computable Stage-10 degree `R_stage10` (iterating `stageStepR` 9 times from
Module 27's Stage-1 degree `R_super3`). -/
def R_stage2 : ℕ := stageStepR R_super3
def R_stage3 : ℕ := stageStepR R_stage2
def R_stage4 : ℕ := stageStepR R_stage3
def R_stage5 : ℕ := stageStepR R_stage4
def R_stage6 : ℕ := stageStepR R_stage5
def R_stage7 : ℕ := stageStepR R_stage6
def R_stage8 : ℕ := stageStepR R_stage7
def R_stage9 : ℕ := stageStepR R_stage8
def R_stage10 : ℕ := stageStepR R_stage9

private lemma R_super3_pos : 1 ≤ R_super3 := by
  unfold R_super3
  exact le_trans (by norm_num : 1 ≤ 20000000 + 1) (le_max_left _ _)

private lemma stage1_bound (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (G : SharedMultFormula V) :
    (affDegCodim G.eval R_super3 : ℝ) ≤ (1333 / 4000 : ℝ) * (G.andSize : ℝ) := by
  have h : (4000 : ℝ) * (affDegCodim G.eval R_super3 : ℝ) ≤ (1333 : ℝ) * (G.andSize : ℝ) := by
    exact_mod_cast shared_formula_strictly_below_one_third G
  linarith

private lemma stage2_bound (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (G : SharedMultFormula V) :
    (affDegCodim G.eval R_stage2 : ℝ) ≤ (16659 / 50000 : ℝ) * (G.andSize : ℝ) :=
  super3_generic_stage_step (r_k := R_super3) (M₀ := 200000000) (q₁ := 200000000)
    (M₁ := 200000000) (q₂ := 200000000) (M₂ := 200000000) (M_prod := 800000000)
    (α_k := 1333 / 4000) (α_next := 16659 / 50000) (θ := 84299 / 200000) (lam := 546581 / 250000)
    (β₁ := 364297 / 500000) (γ₂ := 2000001 / 1000000) (μ₀ := 8649 / 20000)
    (β₀ := 33573 / 250000) (c₂a := 1351001 / 10000000) (c₁₂ := 1413749 / 5000000)
    (f_cap := 334 / 1000) (x_cut := 249801 / 500000) (G_cert := 3330799 / 10000000)
    R_super3_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    stage1_bound G

private lemma stage3_bound (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (G : SharedMultFormula V) :
    (affDegCodim G.eval R_stage3 : ℝ) ≤ (10411 / 31250 : ℝ) * (G.andSize : ℝ) :=
  super3_generic_stage_step (r_k := R_stage2) (M₀ := 200000000) (q₁ := 200000000)
    (M₁ := 200000000) (q₂ := 200000000) (M₂ := 200000000) (M_prod := 800000000)
    (α_k := 16659 / 50000) (α_next := 10411 / 31250) (θ := 421461 / 1000000) (lam := 2186479 / 1000000)
    (β₁ := 182123 / 250000) (γ₂ := 2000001 / 1000000) (μ₀ := 8649 / 20000)
    (β₀ := 1342681 / 10000000) (c₂a := 1351001 / 10000000) (c₁₂ := 2827291 / 10000000)
    (f_cap := 334 / 1000) (x_cut := 499571 / 1000000) (G_cert := 832731 / 2500000)
    (stageStepR_pos _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    stage2_bound G

private lemma stage4_bound (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (G : SharedMultFormula V) :
    (affDegCodim G.eval R_stage4 : ℝ) ≤ (166569 / 500000 : ℝ) * (G.andSize : ℝ) :=
  super3_generic_stage_step (r_k := R_stage3) (M₀ := 200000000) (q₁ := 200000000)
    (M₁ := 200000000) (q₂ := 200000000) (M₂ := 200000000) (M_prod := 800000000)
    (α_k := 10411 / 31250) (α_next := 166569 / 500000) (θ := 421447 / 1000000) (lam := 2186541 / 1000000)
    (β₁ := 728451 / 1000000) (γ₂ := 2000001 / 1000000) (μ₀ := 1351 / 3125)
    (β₀ := 134517 / 1000000) (c₂a := 1353601 / 10000000) (c₁₂ := 2832649 / 10000000)
    (f_cap := 334 / 1000) (x_cut := 9991 / 20000) (G_cert := 3330989 / 10000000)
    (stageStepR_pos _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    stage3_bound G

private lemma stage5_bound (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (G : SharedMultFormula V) :
    (affDegCodim G.eval R_stage5 : ℝ) ≤ (33313 / 100000 : ℝ) * (G.andSize : ℝ) :=
  super3_generic_stage_step (r_k := R_stage4) (M₀ := 200000000) (q₁ := 200000000)
    (M₁ := 200000000) (q₂ := 200000000) (M₂ := 200000000) (M_prod := 800000000)
    (α_k := 166569 / 500000) (α_next := 33313 / 100000) (θ := 1317 / 3125) (lam := 546643 / 250000)
    (β₁ := 728431 / 1000000) (γ₂ := 2000001 / 1000000) (μ₀ := 1351 / 3125)
    (β₀ := 1345123 / 10000000) (c₂a := 1353601 / 10000000) (c₁₂ := 88519 / 312500)
    (f_cap := 334 / 1000) (x_cut := 31221 / 62500) (G_cert := 666207 / 2000000)
    (stageStepR_pos _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    stage4_bound G

private lemma stage6_bound (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (G : SharedMultFormula V) :
    (affDegCodim G.eval R_stage6 : ℝ) ≤ (166563 / 500000 : ℝ) * (G.andSize : ℝ) :=
  super3_generic_stage_step (r_k := R_stage5) (M₀ := 200000000) (q₁ := 200000000)
    (M₁ := 200000000) (q₂ := 200000000) (M₂ := 200000000) (M_prod := 800000000)
    (α_k := 33313 / 100000) (α_next := 166563 / 500000) (θ := 105359 / 250000) (lam := 2186589 / 1000000)
    (β₁ := 728421 / 1000000) (γ₂ := 2000001 / 1000000) (μ₀ := 1351 / 3125)
    (β₀ := 1345099 / 10000000) (c₂a := 1353601 / 10000000) (c₁₂ := 708147 / 2500000)
    (f_cap := 334 / 1000) (x_cut := 49953 / 100000) (G_cert := 3331057 / 10000000)
    (stageStepR_pos _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    stage5_bound G

private lemma stage7_bound (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (G : SharedMultFormula V) :
    (affDegCodim G.eval R_stage7 : ℝ) ≤ (333123 / 1000000 : ℝ) * (G.andSize : ℝ) :=
  super3_generic_stage_step (r_k := R_stage6) (M₀ := 200000000) (q₁ := 200000000)
    (M₁ := 200000000) (q₂ := 200000000) (M₂ := 200000000) (M_prod := 800000000)
    (α_k := 166563 / 500000) (α_next := 333123 / 1000000) (θ := 210717 / 500000) (lam := 1093299 / 500000)
    (β₁ := 145683 / 200000) (γ₂ := 2000001 / 1000000) (μ₀ := 1351 / 3125)
    (β₀ := 269017 / 2000000) (c₂a := 1353601 / 10000000) (c₁₂ := 44259 / 156250)
    (f_cap := 334 / 1000) (x_cut := 124881 / 250000) (G_cert := 832769 / 2500000)
    (stageStepR_pos _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    stage6_bound G

private lemma stage8_bound (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (G : SharedMultFormula V) :
    (affDegCodim G.eval R_stage8 : ℝ) ≤ (1041 / 3125 : ℝ) * (G.andSize : ℝ) :=
  super3_generic_stage_step (r_k := R_stage7) (M₀ := 200000000) (q₁ := 200000000)
    (M₁ := 200000000) (q₂ := 200000000) (M₂ := 200000000) (M_prod := 800000000)
    (α_k := 333123 / 1000000) (α_next := 1041 / 3125) (θ := 421433 / 1000000) (lam := 437321 / 200000)
    (β₁ := 728409 / 1000000) (γ₂ := 2000001 / 1000000) (μ₀ := 1351 / 3125)
    (β₀ := 1345071 / 10000000) (c₂a := 1353601 / 10000000) (c₁₂ := 708141 / 2500000)
    (f_cap := 334 / 1000) (x_cut := 499517 / 1000000) (G_cert := 666219 / 2000000)
    (stageStepR_pos _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    stage7_bound G

private lemma stage9_bound (V : Type u) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (G : SharedMultFormula V) :
    (affDegCodim G.eval R_stage9 : ℝ) ≤ (166559 / 500000 : ℝ) * (G.andSize : ℝ) :=
  super3_generic_stage_step (r_k := R_stage8) (M₀ := 200000000) (q₁ := 200000000)
    (M₁ := 200000000) (q₂ := 200000000) (M₂ := 200000000) (M_prod := 800000000)
    (α_k := 1041 / 3125) (α_next := 166559 / 500000) (θ := 52679 / 125000) (lam := 2186611 / 1000000)
    (β₁ := 364203 / 500000) (γ₂ := 2000001 / 1000000) (μ₀ := 1351 / 3125)
    (β₀ := 168133 / 1250000) (c₂a := 1353601 / 10000000) (c₁₂ := 2832557 / 10000000)
    (f_cap := 334 / 1000) (x_cut := 249757 / 500000) (G_cert := 832777 / 2500000)
    (stageStepR_pos _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    stage8_bound G

/-- **Theorem 1.1 (`shared_formula_stage10_exact_record`):**
For EVERY finite-dimensional `𝔽₂`-vector space `K` and EVERY arbitrary shared-variable
`{∧, ⊕, 1}`-formula `F : SharedMultFormula K` of EVERY finite size `s ≥ 0` (ZERO additive constant!):

  `1000000 * affDegCodim F.eval R_stage10 ≤ 333117 * F.andSize`

i.e., `c_{R_stage10}(F) ≤ 0.333117 * s(F) < (1333 / 4000) * s(F)` (beating Module 27's `3.000750 n`
up to **`3.001948 n`**, within `0.000034 n` of the proven `3.001982 n` exact fixed point!). -/
theorem shared_formula_stage10_exact_record {K : Type u} [AddCommGroup K] [Module F2 K]
    [FiniteDimensional F2 K] (F : SharedMultFormula K) :
    1000000 * affDegCodim F.eval R_stage10 ≤ 333117 * F.andSize := by
  have h10 := super3_generic_stage_step (r_k := R_stage9) (M₀ := 200000000) (q₁ := 200000000)
    (M₁ := 200000000) (q₂ := 200000000) (M₂ := 200000000) (M_prod := 800000000)
    (α_k := 166559 / 500000) (α_next := 333117 / 1000000) (θ := 421431 / 1000000)
    (lam := 273327 / 125000) (β₁ := 728403 / 1000000) (γ₂ := 2000001 / 1000000)
    (μ₀ := 1351 / 3125) (β₀ := 1345057 / 10000000) (c₂a := 1353601 / 10000000)
    (c₁₂ := 2832551 / 10000000) (f_cap := 334 / 1000) (x_cut := 62439 / 125000)
    (G_cert := 1665557 / 5000000)
    (stageStepR_pos _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    stage9_bound F
  change (affDegCodim F.eval R_stage10 : ℝ) ≤ (333117 / 1000000 : ℝ) * (F.andSize : ℝ) at h10
  have hmul : (1000000 : ℝ) * (affDegCodim F.eval R_stage10 : ℝ) ≤ (333117 : ℝ) * (F.andSize : ℝ) := by
    linarith only [h10]
  exact_mod_cast hmul

/-! ### Theorem 1.2: End-to-End Prime-`n` (`3.001948 n`) & ALL-`n` Constant-Degree (`> 3.0019 n`) Trace Bounds -/

/-- **Theorem 1.2a (`prime_n_shared_formula_stage10_three_point_001948_n`):**
For EVERY prime `n ≥ max 1024 (R_stage10 ^ 2)` and EVERY arbitrary shared-variable `{∧, ⊕, 1}`-formula
`F : SharedMultFormula (GaloisField 2 n)` computing
`f_n(x) = Tr_{𝔽_{2^n}/𝔽_2}(x^{2^{⌊√n⌋ + 1} - 1})`:

  `1000000 * n ≤ 333117 * F.andSize + 1000000 * k_n`

i.e., **`L^AND(f_n) ≥ (1000000 / 333117) n - O(n^{3/4}) ≈ 3.001948 n - O(n^{3/4})`**! -/
theorem prime_n_shared_formula_stage10_three_point_001948_n
    {n : ℕ} (hn_prime : Nat.Prime n) (hn : max 1024 (R_stage10 ^ 2) ≤ n) :
    let r := Nat.sqrt n
    let w := 2 * r + 4
    let T := Nat.sqrt (n / w)
    let k_n := n / (T + 1) + T * w + r - 1
    let f_n : GaloisField 2 n → F2 :=
      fun x => Algebra.trace F2 (GaloisField 2 n) (x ^ (2 ^ (r + 1) - 1))
    k_n ≤ 2 * Nat.sqrt (n * (2 * Nat.sqrt n + 4)) + Nat.sqrt n ∧
    (∀ (F : SharedMultFormula (GaloisField 2 n)),
      (∀ x, F.eval x = f_n x) →
      1000000 * n ≤ 333117 * F.andSize + 1000000 * k_n) := by
  intro r w T k_n f_n
  have hn_1024 : 1024 ≤ n := le_trans (le_max_left _ _) hn
  have hn_sq : R_stage10 ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hk_bound, hres, _, _⟩ :=
    prime_n_single_monomial_three_halves_minus_n_three_fourths hn_prime hn_1024
  refine ⟨hk_bound, fun F hcomp => ?_⟩
  have hr_ge : R_stage10 ≤ r := Nat.le_sqrt.mpr (by simpa [sq] using hn_sq)
  have hfin : Module.finrank F2 (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hcod_lb : n ≤ affDegCodim f_n R_stage10 + k_n := by
    have h1 := finrank_le_affDegCodim_add_of_degResistant (r := R_stage10) (by omega) hres
    rwa [hfin] at h1
  have hcod_eq : affDegCodim F.eval R_stage10 = affDegCodim f_n R_stage10 := by rw [funext hcomp]
  have hcod_ub := shared_formula_stage10_exact_record F
  rw [hcod_eq] at hcod_ub
  omega

/-- Helper extracting `IsDirectionalDegResistant` for the Theorem R3.5 constant-degree family. -/
private lemma constDeg_trace_degResistant_m29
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

/-- Explicit constant Ore parameter for `all_n_const_deg_shared_formula_stage10`. -/
def M_ore_stage10 : ℕ := max 1000000000 R_stage10

/-- Explicit constant algebraic degree for ALL-`n` Stage-10 (`> 3.0019 n`) lower bound. -/
def D_stage10 : ℕ := constDegD M_ore_stage10

/-- Explicit constant dimension threshold `C_stage10` for ALL-`n` Stage-10 lower bound. -/
def C_stage10 : ℕ := constDegC0 M_ore_stage10

private lemma all_n_const_deg_shared_formula_stage10_aux
    (R M D C : ℕ) (hR_le : R ≤ M) (hM_ge : 1000000000 ≤ M)
    (hD : D = constDegD M) (hC : C = constDegC0 M)
    (hcod : ∀ {K : Type} [AddCommGroup K] [Module F2 K] [FiniteDimensional F2 K]
      (F : SharedMultFormula K), 1000000 * affDegCodim F.eval R ≤ 333117 * F.andSize)
    (n : ℕ) (hnC₀ : C ≤ n) (hidx : ∀ i : Fin (constDegN' M n), i.val < n) :
    ∃ (e : GaloisField 2 (constDegN' M n) ≃ₗ[F2] (Fin (constDegN' M n) → F2)),
      ∀ (F : SharedMultFormula (Fin n → F2)),
        (∀ x : Fin n → F2, F.eval x =
          Algebra.trace F2 (GaloisField 2 (constDegN' M n))
            ((e.symm (fun i : Fin (constDegN' M n) =>
              x ⟨i.val, hidx i⟩)) ^
              (2 ^ D - 1))) →
        1000000 * n ≤ 333118 * F.andSize + 1000000 * C := by
  subst hD; subst hC
  have hM_pos : 1 ≤ M := by omega
  obtain ⟨k', hn'_pos, _, hn_lt_n'P, hMk_ub, hres⟩ :=
    constDeg_trace_degResistant_m29 hM_pos n hnC₀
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
  have hcod_ub : 1000000 * affDegCodim F'.eval R ≤ 333117 * F.andSize := by
    rw [← hF'_sz]; exact hcod F'
  have h1M_n' : 1000000 * n' ≤ 333117 * F.andSize + 1000000 * k' := by omega
  have hmain_n' : 1000000 * n' ≤ 333118 * F.andSize + 1000001 * B := by
    have hmul : M * (1000001000000 * n') ≤
        M * (333118000000 * F.andSize) + 1000001000000 * (M * k') := by
      have hstep : 1000001000000 * n' ≤ 333118000000 * F.andSize + 1000001000000 * k' := by omega
      calc M * (1000001000000 * n')
          ≤ M * (333118000000 * F.andSize + 1000001000000 * k') := Nat.mul_le_mul_left _ hstep
        _ = M * (333118000000 * F.andSize) + 1000001000000 * (M * k') := by ring
    have hMk : 1000001000000 * (M * k') ≤
        M * (1000000 * n') + M * (1000001000000 * B) := by
      have h1 : 1000001000000 * (M * k') ≤ 1000001000000 * (n' + M * B) :=
        Nat.mul_le_mul_left _ hMk_ub
      have h2 : 1000001000000 * n' ≤ M * (1000000 * n') := by
        have hcoef : 1000001000000 ≤ M * 1000000 := by omega
        calc 1000001000000 * n' ≤ (M * 1000000) * n' := Nat.mul_le_mul_right n' hcoef
          _ = M * (1000000 * n') := by ring
      calc 1000001000000 * (M * k') ≤ 1000001000000 * n' + 1000001000000 * (M * B) := by
            rw [← Nat.mul_add]; exact h1
        _ ≤ M * (1000000 * n') + M * (1000001000000 * B) := by
            have hcomm : 1000001000000 * (M * B) = M * (1000001000000 * B) := by ring
            rw [hcomm]; exact Nat.add_le_add_right h2 _
    have hsplit : M * (1000001000000 * n') = M * (1000000000000 * n') + M * (1000000 * n') := by ring
    have hcancel : M * (1000000000000 * n') ≤
        M * (333118000000 * F.andSize + 1000001000000 * B) := by
      have hdist : M * (333118000000 * F.andSize) + M * (1000001000000 * B) =
          M * (333118000000 * F.andSize + 1000001000000 * B) := by ring
      linarith
    have h1T := Nat.le_of_mul_le_mul_left hcancel (by omega)
    omega
  have hC0_def : constDegC0 M = 10 * B + 2 * P := rfl
  omega

/-- **Theorem 1.2b (`all_n_const_deg_shared_formula_stage10`):**
For **EVERY integer `n ≥ C_stage10`** (prime, composite, even, or odd!) at explicit constant
algebraic degree `D_stage10`, there exists an explicit single trace monomial `f_n` such that EVERY
shared-variable `{∧, ⊕, 1}`-formula `F : SharedMultFormula (Fin n → F2)` computing `f_n` obeys:

  `1000000 * n ≤ 333118 * F.andSize + 1000000 * C_stage10`

i.e., **`L^AND(f_n) ≥ 3.001939 n - O(1) > 3.001 n - O(1)`** for ALL sufficiently large integers `n`! -/
theorem all_n_const_deg_shared_formula_stage10
    (n : ℕ) (hnC₀ : C_stage10 ≤ n) :
    ∃ (e : GaloisField 2 (constDegN' M_ore_stage10 n) ≃ₗ[F2] (Fin (constDegN' M_ore_stage10 n) → F2)),
      ∀ (F : SharedMultFormula (Fin n → F2)),
        (∀ x : Fin n → F2, F.eval x =
          Algebra.trace F2 (GaloisField 2 (constDegN' M_ore_stage10 n))
            ((e.symm (fun i : Fin (constDegN' M_ore_stage10 n) =>
              x ⟨i.val, constDeg_padIdx_of_le (M := M_ore_stage10) hnC₀ i⟩)) ^
              (2 ^ D_stage10 - 1))) →
        1000000 * n ≤ 333118 * F.andSize + 1000000 * C_stage10 :=
  all_n_const_deg_shared_formula_stage10_aux
    R_stage10 M_ore_stage10 D_stage10 C_stage10
    (le_max_right _ _) (le_max_left _ _) rfl rfl
    (fun F => shared_formula_stage10_exact_record F)
    n hnC₀ (fun i => constDeg_padIdx_of_le (M := M_ore_stage10) hnC₀ i)

end Part1_Stage10ExactRecord

/-! ### Theorem 1.3: Exact Exit-3 Normal-Termination Ceiling & Choice-2 / `4.0000 n` Ceilings -/

section Part1_Exit3AndFourNCeilings

/-- **Theorem 1.3a (`exit3_normal_termination_ceiling`):**
Exact closed-form Exit-3 outer ceiling on the 2D feasible polygon
`{0 ≤ f, 0 ≤ k, f + k ≤ 1, (1 - μ₀) k ≤ δ + β₀ f}`:
1. Upper bound: `β₀ * f + μ₀ * k ≤ (β₀ + (μ₀ - β₀) * δ) / (1 - μ₀ + β₀)` for ALL feasible `(f, k)`.
2. Exact attainment at the zero-remaining-gates, zero-`Δ_eff` normal-termination vertex
   `(f*, k*) := ((1 - μ₀ - δ) / (1 - μ₀ + β₀), (δ + β₀) / (1 - μ₀ + β₀))`.
3. Closed-form outer fixed-point ceiling at `δ = 1 - 2 * α`:
   `Exit3(1 - 2 * α) ≤ α ↔ μ₀ / (1 + μ₀ - β₀) ≤ α`.
4. Exact sub-`1/3` criterion at `δ = 1/3`, `μ₀ = 1/2 - ε`, `β₀ = S₁₁ * ε` (`0 < ε < 1/2`, `0 ≤ S₁₁`):
   `Exit3(1/3) < 1/3 ↔ S₁₁ < 2`. -/
theorem exit3_normal_termination_ceiling
    {μ₀ β₀ δ : ℝ} (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ μ₀) (hμ₀_lt1 : μ₀ < 1)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1 - μ₀) :
    let D := 1 - μ₀ + β₀
    let fStar := (1 - μ₀ - δ) / D
    let kStar := (δ + β₀) / D
    let exit3Val := (β₀ + (μ₀ - β₀) * δ) / D
    -- (1) Universal polygon upper bound
    (∀ f k : ℝ, 0 ≤ f → 0 ≤ k → f + k ≤ 1 → (1 - μ₀) * k ≤ δ + β₀ * f →
      β₀ * f + μ₀ * k ≤ exit3Val) ∧
    -- (2) Exact attainment at zero-remaining-gates normal-termination vertex `(f*, k*)`
    (0 ≤ fStar ∧ 0 ≤ kStar ∧ fStar + kStar = 1 ∧ (1 - μ₀) * kStar = δ + β₀ * fStar ∧
      β₀ * fStar + μ₀ * kStar = exit3Val) ∧
    -- (3) Exact closed-form outer ceiling `α_outer* ≥ μ₀ / (1 + μ₀ - β₀)` at `δ = 1 - 2 * α`
    (∀ α : ℝ, (β₀ + (μ₀ - β₀) * (1 - 2 * α)) / D ≤ α ↔ μ₀ / (1 + μ₀ - β₀) ≤ α) ∧
    -- (4) Exact `Exit3(1/3) < 1/3 ↔ S₁₁ < 2` criterion
    (∀ ε S₁₁ : ℝ, 0 < ε → ε < 1 / 2 → 0 ≤ S₁₁ →
      ((S₁₁ * ε + (1 / 2 - ε - S₁₁ * ε) * (1 / 3)) / (1 - (1 / 2 - ε) + S₁₁ * ε) < 1 / 3 ↔
        S₁₁ < 2)) := by
  intro D fStar kStar exit3Val
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have h1mμβ_pos : 0 < 1 + μ₀ - β₀ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f k _ _ hfk hdeff
    have hid : D * (β₀ * f + μ₀ * k) = β₀ * (f + k) + (μ₀ - β₀) * ((1 - μ₀) * k - β₀ * f) := by
      dsimp only [D]; ring
    have hmul : D * (β₀ * f + μ₀ * k) ≤ β₀ + (μ₀ - β₀) * δ := by
      rw [hid]
      have h1 : β₀ * (f + k) ≤ β₀ := by nlinarith only [hβ₀_nn, hfk]
      have h2 : (μ₀ - β₀) * ((1 - μ₀) * k - β₀ * f) ≤ (μ₀ - β₀) * δ := by
        nlinarith only [hβ₀_le, hdeff]
      linarith only [h1, h2]
    dsimp only [exit3Val]
    rw [le_div_iff₀ hD_pos]; linarith only [hmul]
  · refine ⟨div_nonneg (by linarith) (le_of_lt hD_pos),
      div_nonneg (by linarith) (le_of_lt hD_pos), ?_, ?_, ?_⟩
    · dsimp only [fStar, kStar]; field_simp [hD_ne]; ring
    · dsimp only [fStar, kStar]; field_simp [hD_ne]; ring
    · dsimp only [fStar, kStar, exit3Val]; field_simp [hD_ne]; ring
  · intro α
    rw [div_le_iff₀ hD_pos, div_le_iff₀ h1mμβ_pos]
    constructor <;> intro h <;> dsimp only [D] at * <;> nlinarith only [h]
  · intro ε S₁₁ hε_pos _ hS_nn
    have hden_pos : 0 < 1 - (1 / 2 - ε) + S₁₁ * ε := by nlinarith only [hε_pos, hS_nn]
    rw [div_lt_iff₀ hden_pos]
    constructor <;> intro h <;> nlinarith only [h, hε_pos]

/-- **Theorem 1.3b (`choice2_tight_comb2a_and_four_n_ceiling`):**
1. Exact tight Choice-2 per-eliminated-gate `Comb (2, *)` rate on `0 < μ₀ ≤ x ≤ 1/2`:
   `γ₂ * (x - μ₀) / x ≤ γ₂ * (1 - 2 * μ₀)` (with equality at `x = 1/2`), and
   `γ₂ * (1 - 2 * μ₀) ≤ μ₀ ↔ γ₂ / (1 + 2 * γ₂) ≤ μ₀`.
2. At `γ₂ = 1, μ₀ = 1 / 3`, Choice 2 (`β₀_C2 = (1 + β₁) / 6`) strictly breaks `3n` for EVERY
   `0 ≤ β₁ < 1`: `(1 / 3) / (1 + 1 / 3 - (1 + β₁) / 6) < 1 / 3 ↔ β₁ < 1`.
3. Exact universal `4.0000 n` (`α = 1 / 4`) `K3-Kill` outer-engine ceiling: for EVERY `0 < α ≤ 1 / 4`,
   even with magical zero-cost freezing (`β₀ = 0, μ₀ = α`), at `(f, k) = (0, 0)` with `δ = 1 - 2 * α`
   and `p = 1`, all polygon & `K3` constraints hold while
   `min (0 * 0 + α * 0 + α * 1) (0 * 0 + α * 0 + α * (1 - 0 - 0)) = α` (zero shrinkage!). -/
theorem choice2_tight_comb2a_and_four_n_ceiling :
    -- (1) Exact tight `Comb (2, *)` rate & threshold `μ₀ ≥ γ₂ / (1 + 2 * γ₂)`
    (∀ γ₂ μ₀ x : ℝ, 0 < γ₂ → 0 < μ₀ → μ₀ ≤ x → x ≤ 1 / 2 →
      γ₂ * (x - μ₀) / x ≤ γ₂ * (1 - 2 * μ₀)) ∧
    (∀ γ₂ μ₀ : ℝ, 0 < γ₂ →
      (γ₂ * (1 - 2 * μ₀) ≤ μ₀ ↔ γ₂ / (1 + 2 * γ₂) ≤ μ₀)) ∧
    -- (2) At `γ₂ = 1, μ₀ = 1/3`, Choice 2 breaks `3n` iff `β₁ < 1`
    (∀ β₁ : ℝ, 0 ≤ β₁ → β₁ < 2 →
      ((1 / 3 : ℝ) / (1 + 1 / 3 - ((1 / 3) / 2 + β₁ * (1 / 2 - 1 / 3))) < 1 / 3 ↔ β₁ < 1)) ∧
    -- (3) Hard `4.0000 n` (`α = 1 / 4`) `K3-Kill` ceiling even at zero-cost freezing
    (∀ α : ℝ, 0 < α → α ≤ 1 / 4 →
      let δ := 1 - 2 * α
      (0 : ℝ) + 0 + 1 ≤ 1 ∧
      (1 : ℝ) ≤ 2 * (δ + 0 * 0 - (1 - α) * 0) ∧
      min ((0 : ℝ) * 0 + α * 0 + α * 1) (0 * 0 + α * 0 + α * (1 - 0 - 0)) = α) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ₂ μ₀ x hγ hμ hμx hx
    have hx_pos : 0 < x := lt_of_lt_of_le hμ hμx
    rw [div_le_iff₀ hx_pos]
    have hnn : 0 ≤ γ₂ * μ₀ * (1 - 2 * x) :=
      mul_nonneg (mul_nonneg (le_of_lt hγ) (le_of_lt hμ)) (by linarith only [hx])
    linarith only [hnn]
  · intro γ₂ μ₀ hγ
    have hden : 0 < 1 + 2 * γ₂ := by linarith
    rw [div_le_iff₀ hden]
    constructor <;> intro h <;> linarith
  · intro β₁ _ hβ2
    have hden : 0 < 1 + (1 / 3 : ℝ) - ((1 / 3) / 2 + β₁ * (1 / 2 - 1 / 3)) := by linarith
    rw [div_lt_iff₀ hden]
    constructor <;> intro h <;> linarith
  · intro α _ hα4
    dsimp only
    refine ⟨by norm_num, by linarith, by simp⟩

end Part1_Exit3AndFourNCeilings

/-! ### Theorem 1.4: Random-Sharing Collapse Exact Finite-Field Counting -/

section Part1_RandomSharingCollapse

/-- Every surjective linear map between finite-dimensional `F2`-vector spaces has uniform fiber
size: `|ker Φ| * |F| = |E|` and `|{x : Φ x ∈ S}| = |ker Φ| * |S|`. -/
private lemma card_filter_surjective_linearMap {E F : Type*} [AddCommGroup E] [Module F2 E]
    [Fintype E] [DecidableEq E] [AddCommGroup F] [Module F2 F] [Fintype F] [DecidableEq F]
    (Φ : E →ₗ[F2] F) (hsurj : Function.Surjective Φ) (S : Finset F) :
    (Finset.univ.filter (fun x : E => Φ x ∈ S)).card * Fintype.card F =
      S.card * Fintype.card E := by
  classical
  have hfiber : ∀ y : F, (Finset.univ.filter (fun x : E => Φ x = y)).card =
      Fintype.card (LinearMap.ker Φ) := fun y => by
    obtain ⟨x₀, rfl⟩ := hsurj y
    refine Finset.card_bij (fun x hx => (⟨x - x₀, by
        rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, sub_self]⟩ : LinearMap.ker Φ))
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ hEq => by
        have hval : x₁ - x₀ = x₂ - x₀ := congrArg Subtype.val hEq
        exact sub_left_inj.mp hval)
      (fun k _ => ⟨x₀ + k.val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, LinearMap.mem_ker.mp k.2, add_zero]⟩,
        by ext; simp⟩)
  have hS_eq : (Finset.univ.filter (fun x : E => Φ x ∈ S)).card =
      S.card * Fintype.card (LinearMap.ker Φ) := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := Φ) (s := Finset.univ.filter (fun x : E => Φ x ∈ S)) (t := S)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [hpart]
    have hcongr : ∀ y ∈ S,
        ((Finset.univ.filter (fun x : E => Φ x ∈ S)).filter (fun x => Φ x = y)).card =
        Fintype.card (LinearMap.ker Φ) := fun y hy => by
      have hEq : (Finset.univ.filter (fun x : E => Φ x ∈ S)).filter (fun x => Φ x = y) =
          Finset.univ.filter (fun x : E => Φ x = y) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
      rw [hEq, hfiber y]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hE_eq : Fintype.card E = Fintype.card F * Fintype.card (LinearMap.ker Φ) := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := Φ) (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset F))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    rw [hpart]
    have hcongr : ∀ y ∈ (Finset.univ : Finset F),
        (Finset.univ.filter (fun x : E => Φ x = y)).card = Fintype.card (LinearMap.ker Φ) :=
      fun y _ => hfiber y
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hS_eq, hE_eq]; ring

/-- Matrix-vector evaluation over `F2`: `matVec A x i := ∑ j, A i j * x j`. -/
def matVec {m n : ℕ} (A : Fin m → Fin n → F2) : (Fin n → F2) →ₗ[F2] (Fin m → F2) where
  toFun x i := ∑ j : Fin n, A i j * x j
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by funext i; simp [Finset.mul_sum, mul_left_comm]

/-- Linear equivalence between `m × n` matrices and linear maps `(Fin n → F2) →ₗ[F2] (Fin m → F2)`. -/
private def matLinearEquiv (m n : ℕ) :
    (Fin m → Fin n → F2) ≃ₗ[F2] ((Fin n → F2) →ₗ[F2] (Fin m → F2)) where
  toFun := matVec
  invFun L i j := L (Pi.single j 1) i
  left_inv A := by
    funext i j
    change ∑ k : Fin n, A i k * (Pi.single j (1 : F2) : Fin n → F2) k = A i j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  right_inv L := by
    refine LinearMap.ext fun x => ?_
    funext i
    have hx : x = ∑ j : Fin n, x j • (Pi.single j (1 : F2) : Fin n → F2) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro h; exact absurd (Finset.mem_univ k) h
    conv_rhs => rw [hx]
    rw [map_sum]
    simp only [matVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, map_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  map_add' A B := by
    ext x i; simp [matVec, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    ext x i; simp [matVec, Finset.mul_sum, mul_assoc]

/-- Exact finite-field count of non-surjective `c' × n` matrices over `F2`:
`2^n * |{B : Fin c' → Fin n → F2 | ¬ Surjective (matVec B)}| ≤ (2^{c'} - 1) * 2^{c' * n}`. -/
private lemma card_nonSurjective_matrices_le (c' n : ℕ) :
    2 ^ n *
      (Finset.univ.filter (fun B : Fin c' → Fin n → F2 => ¬ Function.Surjective (matVec B))).card ≤
      (2 ^ c' - 1) * 2 ^ (c' * n) := by
  classical
  let Bad := Finset.univ.filter (fun B : Fin c' → Fin n → F2 => ¬ Function.Surjective (matVec B))
  let NonZeroV := (Finset.univ : Finset (Fin c' → F2)).filter (fun v => v ≠ 0)
  -- Linear map `rowComb v : (Fin c' → Fin n → F2) →ₗ[F2] (Fin n → F2)` sending `B ↦ vᵀ B`.
  let rowComb : (Fin c' → F2) → ((Fin c' → Fin n → F2) →ₗ[F2] (Fin n → F2)) := fun v =>
    { toFun := fun B j => ∑ i : Fin c', v i * B i j
      map_add' := fun B₁ B₂ => by funext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s B => by funext j; simp [Finset.mul_sum, mul_left_comm] }
  -- Every non-surjective `B` lies in `ker (rowComb v)` for some nonzero `v`!
  have hcover : Bad ⊆ NonZeroV.biUnion (fun v => Finset.univ.filter (fun B => rowComb v B = 0)) := by
    intro B hB
    have hns : ¬ Function.Surjective (matVec B) := (Finset.mem_filter.mp hB).2
    have hrng_ne : LinearMap.range (matVec B) ≠ ⊤ := by
      intro htop; exact hns (LinearMap.range_eq_top.mp htop)
    -- Quotient by `range (matVec B)` is nontrivial, so admits a nonzero functional `φ`!
    set R := LinearMap.range (matVec B)
    have hq_pos : 0 < Module.finrank F2 ((Fin c' → F2) ⧸ R) := by
      have hsum := Submodule.finrank_quotient_add_finrank R
      have hlt : Module.finrank F2 R < Module.finrank F2 (Fin c' → F2) :=
        Submodule.finrank_lt hrng_ne
      omega
    let eQ := Module.finBasis F2 ((Fin c' → F2) ⧸ R)
    let φQ : ((Fin c' → F2) ⧸ R) →ₗ[F2] F2 := eQ.coord ⟨0, hq_pos⟩
    let φ : (Fin c' → F2) →ₗ[F2] F2 := φQ.comp R.mkQ
    let v : Fin c' → F2 := fun i => φ (Pi.single i 1)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hφ0 : φ = 0 := by
        refine LinearMap.ext fun y => ?_
        have hy : y = ∑ i : Fin c', y i • (Pi.single i (1 : F2) : Fin c' → F2) := by
          funext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single k]; · simp
          · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
          · intro h; exact absurd (Finset.mem_univ k) h
        conv_lhs => rw [hy]
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, show φ (Pi.single i 1) = v i from rfl, hv0, Pi.zero_apply, smul_zero]
      have h1 : φQ (eQ ⟨0, hq_pos⟩) = 1 := by simp [φQ]
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective R (eQ ⟨0, hq_pos⟩)
      have h0 : φQ (eQ ⟨0, hq_pos⟩) = 0 := by
        rw [← hy]; exact LinearMap.congr_fun hφ0 y
      exact absurd (h1.symm.trans h0) (by decide)
    have hker : rowComb v B = 0 := by
      funext j
      have hmem : matVec B (Pi.single j 1) ∈ R := ⟨Pi.single j 1, rfl⟩
      have hφ_zero : φ (matVec B (Pi.single j 1)) = 0 := by
        dsimp only [φ]
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).mpr hmem,
          map_zero]
      have hvec : matVec B (Pi.single j 1) = ∑ i : Fin c', B i j • (Pi.single i (1 : F2) : Fin c' → F2) := by
        funext i
        simp only [matVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Pi.single_eq_of_ne (Ne.symm hki)]
        · intro h; exact absurd (Finset.mem_univ i) h
        · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hvec, map_sum] at hφ_zero
      change ∑ i : Fin c', v i * B i j = 0
      rw [← hφ_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker⟩⟩
  -- For each nonzero `v`, `rowComb v` is surjective onto `Fin n → F2`, so `2^n * |ker| = 2^{c'*n}`!
  have hfiber_v : ∀ v ∈ NonZeroV,
      2 ^ n * (Finset.univ.filter (fun B : Fin c' → Fin n → F2 => rowComb v B = 0)).card =
      2 ^ (c' * n) := fun v hv => by
    have hv_ne : v ≠ 0 := (Finset.mem_filter.mp hv).2
    have hex : ∃ i₀ : Fin c', v i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hvi0 : v i₀ = 1 := (f2_eq_zero_or_one _).resolve_left hi₀
    have hsurj_v : Function.Surjective (rowComb v) := fun w => by
      refine ⟨fun i j => if i = i₀ then w j else 0, ?_⟩
      funext j
      change ∑ i : Fin c', v i * (if i = i₀ then w j else 0) = w j
      rw [Finset.sum_eq_single i₀]
      · simp [hvi0]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hcnt := card_filter_surjective_linearMap (rowComb v) hsurj_v ({0} : Finset (Fin n → F2))
    simp only [Finset.mem_singleton, Finset.card_singleton, one_mul] at hcnt
    have hcard_cod : Fintype.card (Fin n → F2) = 2 ^ n := by simp [ZMod.card]
    have hcard_dom : Fintype.card (Fin c' → Fin n → F2) = 2 ^ (c' * n) := by
      simp [ZMod.card, ← pow_mul, mul_comm]
    rw [hcard_cod, hcard_dom, mul_comm] at hcnt
    exact hcnt
  have hcard_nz : NonZeroV.card = 2 ^ c' - 1 := by
    have h1 : NonZeroV = Finset.univ.erase (0 : Fin c' → F2) := by
      ext v; simp [NonZeroV]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [ZMod.card]
  calc 2 ^ n * Bad.card
      ≤ 2 ^ n * (NonZeroV.biUnion (fun v => Finset.univ.filter (fun B => rowComb v B = 0))).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hcover)
    _ ≤ 2 ^ n * ∑ v ∈ NonZeroV, (Finset.univ.filter (fun B => rowComb v B = 0)).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ v ∈ NonZeroV, 2 ^ n * (Finset.univ.filter (fun B => rowComb v B = 0)).card :=
        Finset.mul_sum _ _ _
    _ = ∑ _v ∈ NonZeroV, 2 ^ (c' * n) := Finset.sum_congr rfl hfiber_v
    _ = (2 ^ c' - 1) * 2 ^ (c' * n) := by rw [Finset.sum_const, smul_eq_mul, hcard_nz]

/-- **Theorem 1.4 (`random_sharing_collapse_exact_counting` — Wave 9 Agent 3 Theorem 1.1):**
For EVERY read-once multiplicative formula `F_ro : ReadOnceMultFormula` (`m := F_ro.numVars`),
EVERY `r ≥ 2`, and EVERY `n ≥ 1`, letting `c := affDegCodim F_ro.eval r` (already bounded by
`(Real.logb 2 r + 2) * c ≤ 4 * F_ro.andSize + 2` via Module 23!):
the set `Good` of affine pullbacks `(A, b) ∈ (Fin m → Fin n → F2) × (Fin m → F2)` satisfying
`affDegCodim (fun x => F_ro.eval (matVec A x + b)) r ≤ c` satisfies:
1. `(Real.logb 2 (r : ℝ) + 2) * (c : ℝ) ≤ 4 * (F_ro.andSize : ℝ) + 2`,
2. `2 ^ n * 2 ^ (m * n + m) ≤ 2 ^ n * Good.card + (2 ^ c - 1) * 2 ^ (m * n + m)`, AND
3. `(2 ^ n - 2 ^ c) * 2 ^ (m * n + m) ≤ 2 ^ n * Good.card`
(exact finite-field probability `≥ 1 - (2^c - 1) / 2^n > 1 - 2^c / 2^n` with ZERO floats!). -/
theorem random_sharing_collapse_exact_counting (F_ro : ReadOnceMultFormula)
    {r n : ℕ} (hr : 2 ≤ r) :
    let m := F_ro.numVars
    let c := affDegCodim F_ro.eval r
    let good := (Finset.univ : Finset ((Fin m → Fin n → F2) × (Fin m → F2))).filter
      (fun p => affDegCodim (fun x : Fin n → F2 => F_ro.eval (matVec p.1 x + p.2)) r ≤ c)
    (Real.logb 2 (r : ℝ) + 2) * (c : ℝ) ≤ 4 * (F_ro.andSize : ℝ) + 2 ∧
    2 ^ n * 2 ^ (m * n + m) ≤ 2 ^ n * good.card + (2 ^ c - 1) * 2 ^ (m * n + m) ∧
    (2 ^ n - 2 ^ c) * 2 ^ (m * n + m) ≤ 2 ^ n * good.card := by
  classical
  intro m c good
  have hro_ub := readOnce_multiplicative_formula_c_r_upper_bound F_ro hr
  -- Extract optimal subspace `a₀ + W` of codimension `c' ≤ c` where `deg(F_ro|_{a₀ + W}) < r`.
  obtain ⟨a₀, W, hdimW, hdegW⟩ := affDegCodim_spec F_ro.eval r
  set c' : ℕ := m - Module.finrank F2 W
  have hc'_le_c : c' ≤ c := by
    have hm : Module.finrank F2 (Fin m → F2) = m := Module.finrank_fin_fun F2
    rw [hm] at hdimW; omega
  have hfinQ : Module.finrank F2 ((Fin m → F2) ⧸ W) = Module.finrank F2 (Fin c' → F2) := by
    have hsum := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun] at hsum
    rw [Module.finrank_fin_fun]
    dsimp only [m, c']
    omega
  let eQ : ((Fin m → F2) ⧸ W) ≃ₗ[F2] (Fin c' → F2) := LinearEquiv.ofFinrankEq _ _ hfinQ
  let H : (Fin m → F2) →ₗ[F2] (Fin c' → F2) := eQ.toLinearMap.comp W.mkQ
  have hH_surj : Function.Surjective H := eQ.surjective.comp (Submodule.mkQ_surjective W)
  have hH_ker : LinearMap.ker H = W := by
    ext y
    simp only [H, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  -- Define composition map `Φ : (Fin m → Fin n → F2) →ₗ[F2] (Fin c' → Fin n → F2)`, `A ↦ H ∘ A`.
  let Φ : (Fin m → Fin n → F2) →ₗ[F2] (Fin c' → Fin n → F2) :=
    (matLinearEquiv c' n).symm.toLinearMap.comp
      ({ toFun := fun L => H.comp L
         map_add' := fun L₁ L₂ => by ext x; simp
         map_smul' := fun s L => by ext x; simp } ∘ₗ (matLinearEquiv m n).toLinearMap)
  have hΦ_eval : ∀ (A : Fin m → Fin n → F2), matVec (Φ A) = H.comp (matVec A) := fun A => by
    change matLinearEquiv c' n ((matLinearEquiv c' n).symm (H.comp (matVec A))) = H.comp (matVec A)
    exact (matLinearEquiv c' n).apply_symm_apply _
  -- Construct a right inverse `S : (Fin c' → F2) →ₗ[F2] (Fin m → F2)` of `H` to show `Φ` is surjective.
  have hS_ex : ∃ S : (Fin c' → F2) →ₗ[F2] (Fin m → F2), H.comp S = LinearMap.id := by
    have hpre : ∀ i : Fin c', ∃ y : Fin m → F2, H y = Pi.single i 1 := fun i => hH_surj _
    choose ys hys using hpre
    refine ⟨{ toFun := fun u => ∑ i : Fin c', u i • ys i
              map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun s u => by simp [Finset.smul_sum, mul_smul] }, ?_⟩
    ext u j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, hys, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ j) h
  rcases hS_ex with ⟨S, hHS⟩
  have hΦ_surj : Function.Surjective Φ := fun B => by
    refine ⟨(matLinearEquiv m n).symm (S.comp (matVec B)), ?_⟩
    apply (matLinearEquiv c' n).injective
    change matVec (Φ ((matLinearEquiv m n).symm (S.comp (matVec B)))) = matVec B
    rw [hΦ_eval]
    have h1 : matVec ((matLinearEquiv m n).symm (S.comp (matVec B))) = S.comp (matVec B) :=
      (matLinearEquiv m n).apply_symm_apply _
    rw [h1, ← LinearMap.comp_assoc, hHS, LinearMap.id_comp]
  -- Core pullback implication: if `matVec (Φ A)` is surjective, then `(A, b) ∈ good`!
  have hgood_of_surj : ∀ (A : Fin m → Fin n → F2) (b : Fin m → F2),
      Function.Surjective (matVec (Φ A)) → (A, b) ∈ good := by
    intro A b hsurjA
    rw [hΦ_eval] at hsurjA
    obtain ⟨x₀, hx₀⟩ := hsurjA (H (a₀ + b))
    let U : Submodule F2 (Fin n → F2) := LinearMap.ker (H.comp (matVec A))
    have hdimU : n ≤ Module.finrank F2 U + c' := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (H.comp (matVec A))
      have hrng : LinearMap.range (H.comp (matVec A)) = ⊤ := LinearMap.range_eq_top.mpr hsurjA
      rw [hrng, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
      dsimp only [U]
      omega
    have hw₀_mem : matVec A x₀ + b + a₀ ∈ W := by
      rw [← hH_ker, LinearMap.mem_ker]
      have h1 : H (matVec A x₀) = H a₀ + H b := by
        simpa [LinearMap.comp_apply, map_add] using hx₀
      rw [map_add, map_add, h1]
      funext i; simp only [Pi.add_apply, Pi.zero_apply]
      calc H a₀ i + H b i + H b i + H a₀ i
          = (H a₀ i + H a₀ i) + (H b i + H b i) := by ring
        _ = 0 := by rw [CircuitDiffFourier.f2_add_self, CircuitDiffFourier.f2_add_self, add_zero]
    let w₀ : W := ⟨matVec A x₀ + b + a₀, hw₀_mem⟩
    let φ : U →ₗ[F2] W :=
      { toFun := fun u => ⟨matVec A u.val, by
          rw [← hH_ker, LinearMap.mem_ker]
          exact LinearMap.mem_ker.mp u.2⟩
        map_add' := fun u v => by ext; simp
        map_smul' := fun s u => by ext; simp }
    have hdeg_pull : IsSumOfAffineProducts (r - 1)
        (fun u : U => F_ro.eval (matVec A (x₀ + u.val) + b)) := by
      have hfn : (fun u : U => F_ro.eval (matVec A (x₀ + u.val) + b)) =
          fun u : U => F_ro.eval (a₀ + (w₀ + φ u).val) := by
        funext u
        congr 1
        funext i
        simp only [w₀, φ, map_add, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.add_apply]
        calc matVec A x₀ i + matVec A u.val i + b i
            = (a₀ i + a₀ i) + (matVec A x₀ i + b i + matVec A u.val i) := by
              rw [CircuitDiffFourier.f2_add_self, zero_add]; ring
          _ = a₀ i + (matVec A x₀ i + b i + a₀ i + matVec A u.val i) := by ring
      rw [hfn]
      exact isSumOfAffineProducts_comp_aff' hdegW w₀ φ
    have hcod_le : affDegCodim (fun x : Fin n → F2 => F_ro.eval (matVec A x + b)) r ≤ c' :=
      affDegCodim_le_of_has ⟨x₀, U, by rwa [Module.finrank_fin_fun], hdeg_pull⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hcod_le hc'_le_c⟩
  -- Exact cardinality count of the bad set!
  let BadA : Finset (Fin m → Fin n → F2) :=
    Finset.univ.filter (fun A => ¬ Function.Surjective (matVec (Φ A)))
  let BadB : Finset (Fin c' → Fin n → F2) :=
    Finset.univ.filter (fun B => ¬ Function.Surjective (matVec B))
  have hBadA_eq : BadA = Finset.univ.filter (fun A => Φ A ∈ BadB) := by
    ext A; simp [BadA, BadB]
  have hBadA_cnt := card_filter_surjective_linearMap Φ hΦ_surj BadB
  rw [← hBadA_eq] at hBadA_cnt
  have hcard_dom : Fintype.card (Fin m → Fin n → F2) = 2 ^ (m * n) := by
    simp [ZMod.card, ← pow_mul, mul_comm]
  have hcard_cod : Fintype.card (Fin c' → Fin n → F2) = 2 ^ (c' * n) := by
    simp [ZMod.card, ← pow_mul, mul_comm]
  rw [hcard_dom, hcard_cod] at hBadA_cnt
  have hBadB_le := card_nonSurjective_matrices_le c' n
  have hBadA_le : 2 ^ n * BadA.card ≤ (2 ^ c' - 1) * 2 ^ (m * n) := by
    have hmul : 2 ^ (c' * n) * (2 ^ n * BadA.card) ≤ 2 ^ (c' * n) * ((2 ^ c' - 1) * 2 ^ (m * n)) := by
      calc 2 ^ (c' * n) * (2 ^ n * BadA.card)
          = 2 ^ n * (BadA.card * 2 ^ (c' * n)) := by ring
        _ = 2 ^ n * (BadB.card * 2 ^ (m * n)) := by rw [hBadA_cnt]
        _ = (2 ^ n * BadB.card) * 2 ^ (m * n) := by ring
        _ ≤ ((2 ^ c' - 1) * 2 ^ (c' * n)) * 2 ^ (m * n) := Nat.mul_le_mul_right _ hBadB_le
        _ = 2 ^ (c' * n) * ((2 ^ c' - 1) * 2 ^ (m * n)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by norm_num))
  -- Complement of `good` is contained in `BadA ×ˢ univ`!
  let BadPair : Finset ((Fin m → Fin n → F2) × (Fin m → F2)) :=
    Finset.univ.filter (fun p => p ∉ good)
  have hBadPair_sub : BadPair ⊆ BadA ×ˢ (Finset.univ : Finset (Fin m → F2)) := by
    intro p hp
    have hnotg : p ∉ good := (Finset.mem_filter.mp hp).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hsurj => ?_⟩,
      Finset.mem_univ _⟩
    exact hnotg (hgood_of_surj p.1 p.2 hsurj)
  have htot : good.card + BadPair.card = 2 ^ (m * n + m) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ((Fin m → Fin n → F2) × (Fin m → F2))))
      (p := fun p => p ∈ good)
    have hf1 : Finset.univ.filter (fun p => p ∈ good) = good := by ext p; simp
    rw [hf1] at hsplit
    have huniv : (Finset.univ : Finset ((Fin m → Fin n → F2) × (Fin m → F2))).card =
        2 ^ (m * n + m) := by
      rw [Finset.card_univ, Fintype.card_prod, hcard_dom]
      have hb : Fintype.card (Fin m → F2) = 2 ^ m := by simp [ZMod.card]
      rw [hb, pow_add]
    rw [huniv] at hsplit
    exact hsplit
  have hBadPair_le : 2 ^ n * BadPair.card ≤ (2 ^ c - 1) * 2 ^ (m * n + m) := by
    have hcard_b : (Finset.univ : Finset (Fin m → F2)).card = 2 ^ m := by
      rw [Finset.card_univ]; simp [ZMod.card]
    have hsub_card : BadPair.card ≤ BadA.card * 2 ^ m := by
      have h1 := Finset.card_le_card hBadPair_sub
      rwa [Finset.card_product, hcard_b] at h1
    have hpow_le : 2 ^ c' - 1 ≤ 2 ^ c - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hc'_le_c) 1
    calc 2 ^ n * BadPair.card
        ≤ 2 ^ n * (BadA.card * 2 ^ m) := Nat.mul_le_mul_left _ hsub_card
      _ = (2 ^ n * BadA.card) * 2 ^ m := by ring
      _ ≤ ((2 ^ c' - 1) * 2 ^ (m * n)) * 2 ^ m := Nat.mul_le_mul_right _ hBadA_le
      _ ≤ ((2 ^ c - 1) * 2 ^ (m * n)) * 2 ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_le)
      _ = (2 ^ c - 1) * 2 ^ (m * n + m) := by rw [pow_add]; ring
  have hmain1 : 2 ^ n * 2 ^ (m * n + m) ≤ 2 ^ n * good.card + (2 ^ c - 1) * 2 ^ (m * n + m) := by
    have heq : 2 ^ n * 2 ^ (m * n + m) = 2 ^ n * good.card + 2 ^ n * BadPair.card := by
      rw [← Nat.mul_add, htot]
    omega
  have hmain2 : (2 ^ n - 2 ^ c) * 2 ^ (m * n + m) ≤ 2 ^ n * good.card := by
    by_cases hcn : 2 ^ c ≤ 2 ^ n
    · have hsub : (2 ^ n - 2 ^ c) * 2 ^ (m * n + m) + 2 ^ c * 2 ^ (m * n + m) =
          2 ^ n * 2 ^ (m * n + m) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hcn]
      have h1 : (2 ^ c - 1) * 2 ^ (m * n + m) ≤ 2 ^ c * 2 ^ (m * n + m) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    · have h0 : 2 ^ n - 2 ^ c = 0 := by omega
      rw [h0, zero_mul]; exact Nat.zero_le _
  exact ⟨hro_ub, hmain1, hmain2⟩

end Part1_RandomSharingCollapse

/-! ============================================================================
    PART 2: OVER-EVERY-FIELD `⋀^4` DEPTH-2 CIRCUIT LOWER BOUNDS,
            QUADRATIC-FIBER FOURIER BOUND, & MATRIX-COMPLETION EQUIVALENCE
    ============================================================================ -/

section Part2_ExteriorAlgebraOverAnyRing

/-! ### Section 2.1: Coordinate Exterior Algebra `ExtForm n K` Over ANY Commutative Ring `K` -/

/-- Inversion count `#{(a, b) ∈ A × B : b < a}` for the graded exterior wedge product sign. -/
def invCount {n : ℕ} (A B : Finset (Fin n)) : ℕ :=
  ((A ×ˢ B).filter (fun p => p.2 < p.1)).card

/-- Exterior wedge product sign `(-1)^{invCount A B} ∈ {±1} ⊂ ℤ`. -/
def wedgeSign {n : ℕ} (A B : Finset (Fin n)) : ℤ :=
  (-1 : ℤ) ^ invCount A B

lemma invCount_empty_left {n : ℕ} (B : Finset (Fin n)) : invCount ∅ B = 0 := by
  simp [invCount]

lemma invCount_empty_right {n : ℕ} (A : Finset (Fin n)) : invCount A ∅ = 0 := by
  simp [invCount]

lemma invCount_union_left {n : ℕ} {A₁ A₂ : Finset (Fin n)} (h : Disjoint A₁ A₂) (B : Finset (Fin n)) :
    invCount (A₁ ∪ A₂) B = invCount A₁ B + invCount A₂ B := by
  unfold invCount
  rw [Finset.union_product, Finset.filter_union]
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  exact Finset.disjoint_left.mp h
    (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
    (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1

lemma invCount_union_right {n : ℕ} (A : Finset (Fin n)) {B₁ B₂ : Finset (Fin n)} (h : Disjoint B₁ B₂) :
    invCount A (B₁ ∪ B₂) = invCount A B₁ + invCount A B₂ := by
  unfold invCount
  rw [Finset.product_union, Finset.filter_union]
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  exact Finset.disjoint_left.mp h
    (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
    (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2

lemma invCount_add_swap {n : ℕ} {A B : Finset (Fin n)} (h : Disjoint A B) :
    invCount A B + invCount B A = A.card * B.card := by
  unfold invCount
  have hswap : ((B ×ˢ A).filter (fun p => p.2 < p.1)).card =
      ((A ×ˢ B).filter (fun p => ¬ p.2 < p.1)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpBA, hlt⟩
      rcases Finset.mem_product.mp hpBA with ⟨hp1, hp2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, by dsimp only; omega⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqAB, hnot⟩
      rcases Finset.mem_product.mp hqAB with ⟨hq1, hq2⟩
      have hne : q.1 ≠ q.2 := fun heq => Finset.disjoint_left.mp h hq1 (heq ▸ hq2)
      have hlt : q.1 < q.2 := lt_of_le_of_ne (not_lt.mp hnot) hne
      exact ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hlt⟩, rfl⟩
  rw [hswap, Finset.card_filter_add_card_filter_not, Finset.card_product]

lemma invCount_singleton_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    invCount {a} {b} = 0 ∧ invCount {b} {a} = 1 := by
  constructor
  · unfold invCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Finset.mem_singleton] at h1 h2
    rw [h1, h2]; exact not_lt.mpr (le_of_lt hab)
  · unfold invCount
    have hEq : (({b} ×ˢ {a} : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)) = {(b, a)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.ext_iff]
      constructor
      · exact fun h => h.1
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by rw [h1, h2]; exact hab⟩
    rw [hEq, Finset.card_singleton]

lemma invCount_image_strictMono {n m : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    (A B : Finset (Fin m)) :
    invCount (A.image f) (B.image f) = invCount A B := by
  unfold invCount
  refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_ |>.symm
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpAB, hlt⟩
    rcases Finset.mem_product.mp hpAB with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem f h1, Finset.mem_image_of_mem f h2⟩, hf hlt⟩
  · intro p₁ _ p₂ _ hEq
    exact Prod.ext (hf.injective (congrArg Prod.fst hEq)) (hf.injective (congrArg Prod.snd hEq))
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqAB, hlt⟩
    rcases Finset.mem_product.mp hqAB with ⟨h1, h2⟩
    rcases Finset.mem_image.mp h1 with ⟨a, ha, haEq⟩
    rcases Finset.mem_image.mp h2 with ⟨b, hb, hbEq⟩
    rw [← haEq, ← hbEq] at hlt
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hf.lt_iff_lt.mp hlt⟩,
      Prod.ext haEq hbEq⟩

lemma wedgeSign_cast_f2 {n : ℕ} (A B : Finset (Fin n)) :
    (wedgeSign A B : F2) = 1 := by
  unfold wedgeSign
  have hm1 : ((-1 : ℤ) : F2) = 1 := by decide
  rw [Int.cast_pow, hm1, one_pow]

/-- Coordinate exterior algebra `⋀^*(K^n)^*` over ANY commutative ring `K` (including char 2,
char `p`, and char 0!). Represented by its coefficient table `Finset (Fin n) → K` with the
exact signed exterior wedge product. Over `F2`, it is canonically ring-isomorphic to Module 28's
`SqFreePoly n F2`. -/
@[ext]
structure ExtForm (n : ℕ) (K : Type*) where
  coeff : Finset (Fin n) → K

namespace ExtForm

variable {n : ℕ} {K : Type*}

instance [Zero K] : Zero (ExtForm n K) := ⟨⟨fun _ => 0⟩⟩
instance [Zero K] [One K] : One (ExtForm n K) := ⟨⟨fun S => if S = ∅ then 1 else 0⟩⟩
instance [Add K] : Add (ExtForm n K) := ⟨fun a b => ⟨fun S => a.coeff S + b.coeff S⟩⟩
instance [Neg K] : Neg (ExtForm n K) := ⟨fun a => ⟨fun S => -a.coeff S⟩⟩
instance [Sub K] : Sub (ExtForm n K) := ⟨fun a b => ⟨fun S => a.coeff S - b.coeff S⟩⟩
instance [Mul K] : SMul K (ExtForm n K) := ⟨fun c a => ⟨fun S => c * a.coeff S⟩⟩

instance [CommRing K] : Mul (ExtForm n K) :=
  ⟨fun a b => ⟨fun S => ∑ T ∈ S.powerset, (wedgeSign T (S \ T) : K) * a.coeff T * b.coeff (S \ T)⟩⟩

@[simp] lemma zero_coeff [Zero K] (S : Finset (Fin n)) : (0 : ExtForm n K).coeff S = 0 := rfl
@[simp] lemma one_coeff [Zero K] [One K] (S : Finset (Fin n)) :
    (1 : ExtForm n K).coeff S = if S = ∅ then 1 else 0 := rfl
@[simp] lemma add_coeff [Add K] (a b : ExtForm n K) (S : Finset (Fin n)) :
    (a + b).coeff S = a.coeff S + b.coeff S := rfl
@[simp] lemma neg_coeff [Neg K] (a : ExtForm n K) (S : Finset (Fin n)) :
    (-a).coeff S = -a.coeff S := rfl
@[simp] lemma sub_coeff [Sub K] (a b : ExtForm n K) (S : Finset (Fin n)) :
    (a - b).coeff S = a.coeff S - b.coeff S := rfl
@[simp] lemma smul_coeff [Mul K] (c : K) (a : ExtForm n K) (S : Finset (Fin n)) :
    (c • a).coeff S = c * a.coeff S := rfl
@[simp] lemma mul_coeff [CommRing K] (a b : ExtForm n K) (S : Finset (Fin n)) :
    (a * b).coeff S = ∑ T ∈ S.powerset, (wedgeSign T (S \ T) : K) * a.coeff T * b.coeff (S \ T) := rfl

instance [AddCommGroup K] : AddCommGroup (ExtForm n K) where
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

instance [CommRing K] : Module K (ExtForm n K) where
  one_smul a := by ext S; exact one_mul _
  mul_smul c₁ c₂ a := by ext S; exact mul_assoc _ _ _
  smul_zero c := by ext S; exact mul_zero _
  smul_add c a b := by ext S; exact mul_add _ _ _
  add_smul c₁ c₂ a := by ext S; exact add_mul _ _ _
  zero_smul a := by ext S; exact zero_mul _

@[simp] lemma sum_coeff [AddCommGroup K] {ι : Type*} (I : Finset ι) (f : ι → ExtForm n K)
    (S : Finset (Fin n)) :
    (∑ i ∈ I, f i).coeff S = ∑ i ∈ I, (f i).coeff S := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => simp [Finset.sum_insert ha, ih]

lemma one_mul' [CommRing K] (a : ExtForm n K) : (1 : ExtForm n K) * a = a := by
  ext S
  simp only [mul_coeff, one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp [wedgeSign, invCount_empty_left]
  · intro T _ hT; simp [hT]
  · intro hnot; exact absurd (Finset.empty_mem_powerset S) hnot

lemma mul_one' [CommRing K] (a : ExtForm n K) : a * (1 : ExtForm n K) = a := by
  ext S
  simp only [mul_coeff, one_coeff]
  rw [Finset.sum_eq_single S]
  · simp [wedgeSign, invCount_empty_right]
  · intro T hT hTS
    have hne : S \ T ≠ ∅ := by
      intro h0
      have hsub : T ⊆ S := Finset.mem_powerset.mp hT
      have hSsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp h0
      exact hTS (Finset.Subset.antisymm hsub hSsub)
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_powerset.mpr subset_rfl) hnot

lemma mul_assoc' [CommRing K] (a b c : ExtForm n K) : (a * b) * c = a * (b * c) := by
  ext S
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  trans ∑ p ∈ S.powerset.sigma (fun U => U.powerset),
      (wedgeSign p.1 (S \ p.1) : K) * ((wedgeSign p.2 (p.1 \ p.2) : K) * a.coeff p.2 * b.coeff (p.1 \ p.2)) *
        c.coeff (S \ p.1)
  · trans ∑ U ∈ S.powerset, ∑ T ∈ U.powerset,
        (wedgeSign U (S \ U) : K) * ((wedgeSign T (U \ T) : K) * a.coeff T * b.coeff (U \ T)) *
          c.coeff (S \ U)
    · refine Finset.sum_congr rfl fun U _ => ?_
      refine Finset.sum_congr rfl fun T _ => by ring
    · exact (Finset.sum_sigma S.powerset (fun U => U.powerset)
        (fun p => (wedgeSign p.1 (S \ p.1) : K) *
          ((wedgeSign p.2 (p.1 \ p.2) : K) * a.coeff p.2 * b.coeff (p.1 \ p.2)) *
            c.coeff (S \ p.1))).symm
  trans ∑ q ∈ S.powerset.sigma (fun T => (S \ T).powerset),
      (wedgeSign q.1 (S \ q.1) : K) * a.coeff q.1 *
        ((wedgeSign q.2 ((S \ q.1) \ q.2) : K) * b.coeff q.2 * c.coeff ((S \ q.1) \ q.2))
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
      have hsgn : (wedgeSign p.1 (S \ p.1) : K) * (wedgeSign p.2 (p.1 \ p.2) : K) =
          (wedgeSign p.2 (S \ p.2) : K) * (wedgeSign (p.1 \ p.2) (S \ p.1) : K) := by
        have hdisj1 : Disjoint p.2 (p.1 \ p.2) := disjoint_sdiff_self_right
        have hdisj2 : Disjoint (p.1 \ p.2) (S \ p.1) :=
          Disjoint.mono_left Finset.sdiff_subset disjoint_sdiff_self_right
        have hu1 : p.2 ∪ (p.1 \ p.2) = p.1 := Finset.union_sdiff_of_subset hp.2
        have hu2 : (p.1 \ p.2) ∪ (S \ p.1) = S \ p.2 := by
          rw [hsdiff, Finset.union_sdiff_of_subset (Finset.sdiff_subset_sdiff hp.1 subset_rfl)]
        have hcnt : invCount p.1 (S \ p.1) + invCount p.2 (p.1 \ p.2) =
            invCount p.2 (S \ p.2) + invCount (p.1 \ p.2) (S \ p.1) := by
          have hL : invCount p.1 (S \ p.1) =
              invCount p.2 (S \ p.1) + invCount (p.1 \ p.2) (S \ p.1) := by
            conv_lhs => arg 1; rw [← hu1]
            exact invCount_union_left hdisj1 (S \ p.1)
          have hR : invCount p.2 (S \ p.2) =
              invCount p.2 (p.1 \ p.2) + invCount p.2 (S \ p.1) := by
            conv_lhs => rw [← hu2]
            exact invCount_union_right p.2 hdisj2
          omega
        unfold wedgeSign
        rw [← Int.cast_mul, ← Int.cast_mul, ← pow_add, ← pow_add, hcnt]
      rw [← hsdiff]
      calc (wedgeSign p.1 (S \ p.1) : K) * ((wedgeSign p.2 (p.1 \ p.2) : K) * a.coeff p.2 * b.coeff (p.1 \ p.2)) *
            c.coeff (S \ p.1)
          = ((wedgeSign p.1 (S \ p.1) : K) * (wedgeSign p.2 (p.1 \ p.2) : K)) *
              (a.coeff p.2 * b.coeff (p.1 \ p.2) * c.coeff (S \ p.1)) := by ring
        _ = ((wedgeSign p.2 (S \ p.2) : K) * (wedgeSign (p.1 \ p.2) (S \ p.1) : K)) *
              (a.coeff p.2 * b.coeff (p.1 \ p.2) * c.coeff (S \ p.1)) := by rw [hsgn]
        _ = (wedgeSign p.2 (S \ p.2) : K) * a.coeff p.2 *
              ((wedgeSign (p.1 \ p.2) (S \ p.1) : K) * b.coeff (p.1 \ p.2) * c.coeff (S \ p.1)) := by ring
  · exact Finset.sum_sigma S.powerset (fun T => (S \ T).powerset) _

instance [CommRing K] : Ring (ExtForm n K) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib a b c := by
    ext S; simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext S; simp only [mul_coeff, add_coeff, add_mul, mul_add, Finset.sum_add_distrib]
  zero_mul a := by ext S; simp [mul_coeff]
  mul_zero a := by ext S; simp [mul_coeff]

lemma smul_mul_assoc' [CommRing K] (c : K) (a b : ExtForm n K) : (c • a) * b = c • (a * b) := by
  ext S; simp [mul_coeff, Finset.mul_sum, mul_assoc, mul_left_comm]

lemma mul_smul_comm' [CommRing K] (c : K) (a b : ExtForm n K) : a * (c • b) = c • (a * b) := by
  ext S; simp [mul_coeff, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Canonical basis element `e_S ∈ ⋀^{|S|}(K^n)^*`. -/
def eSet [Zero K] [One K] (S : Finset (Fin n)) : ExtForm n K :=
  ⟨fun T => if T = S then 1 else 0⟩

@[simp] lemma eSet_coeff [Zero K] [One K] (S T : Finset (Fin n)) :
    (eSet (K := K) S).coeff T = if T = S then 1 else 0 := rfl

/-- Over `F2`, `ExtForm n F2` is canonically ring-isomorphic to Module 28's `SqFreePoly n F2`! -/
def equivSqFreePoly (n : ℕ) : ExtForm n F2 ≃+* SqFreePoly n F2 where
  toFun a := ⟨a.coeff⟩
  invFun a := ⟨a.coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by
    ext S
    simp only [SqFreePoly.mul_coeff, mul_coeff, wedgeSign_cast_f2, one_mul]
  map_add' _ _ := rfl

/-- Homogeneity of degree `d`: supported strictly on subsets `S` of cardinality `d`. -/
def IsHomog [Zero K] (d : ℕ) (ω : ExtForm n K) : Prop :=
  ∀ S : Finset (Fin n), S.card ≠ d → ω.coeff S = 0

lemma isHomog_zero [Zero K] (d : ℕ) : IsHomog d (0 : ExtForm n K) := fun _ _ => rfl

lemma isHomog_add [AddCommGroup K] {d : ℕ} {a b : ExtForm n K}
    (ha : IsHomog d a) (hb : IsHomog d b) : IsHomog d (a + b) := fun S hS => by
  simp [ha S hS, hb S hS]

lemma isHomog_smul [CommRing K] {d : ℕ} (c : K) {a : ExtForm n K} (ha : IsHomog d a) :
    IsHomog d (c • a) := fun S hS => by
  simp [ha S hS]

lemma isHomog_sum [AddCommGroup K] {ι : Type*} {I : Finset ι} {d : ℕ} {f : ι → ExtForm n K}
    (hf : ∀ i ∈ I, IsHomog d (f i)) : IsHomog d (∑ i ∈ I, f i) := fun S hS => by
  rw [sum_coeff]
  exact Finset.sum_eq_zero fun i hi => hf i hi S hS

lemma isHomog_eSet [Zero K] [One K] (S : Finset (Fin n)) :
    IsHomog S.card (eSet (K := K) S) := fun T hT => by
  simp only [eSet_coeff]
  exact if_neg (fun h => hT (by rw [h]))

lemma isHomog_mul [CommRing K] {p q : ℕ} {a b : ExtForm n K}
    (ha : IsHomog p a) (hb : IsHomog q b) : IsHomog (p + q) (a * b) := fun S hS => by
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun T hT => ?_
  by_cases hTp : T.card = p
  · have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hST : (S \ T).card ≠ q := by
      have hcard := Finset.card_sdiff_add_card_eq_card hTS
      omega
    rw [hb (S \ T) hST, mul_zero]
  · rw [ha T hTp, mul_zero, zero_mul]

/-- **Graded Commutativity (`mul_comm_of_isHomog`):**
Over ANY commutative ring `K`, `b * a = (-1)^{p * q} • (a * b)` for homogeneous `p, q`-forms. -/
lemma mul_comm_of_isHomog [CommRing K] {p q : ℕ} {a b : ExtForm n K}
    (ha : IsHomog p a) (hb : IsHomog q b) :
    b * a = (((-1 : ℤ) ^ (p * q) : ℤ) : K) • (a * b) := by
  ext S
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
  · intro T _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁),
        ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), hEq]
  · intro U hU
    exact ⟨S \ U, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)⟩
  · intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    rw [Finset.sdiff_sdiff_eq_self hTS]
    by_cases hTq : T.card = q
    · by_cases hSTp : (S \ T).card = p
      · have hdisj : Disjoint (S \ T) T := disjoint_sdiff_self_left
        have hswap := invCount_add_swap hdisj
        rw [hSTp, hTq] at hswap
        have hsgn : (wedgeSign T (S \ T) : K) =
            (((-1 : ℤ) ^ (p * q) : ℤ) : K) * (wedgeSign (S \ T) T : K) := by
          unfold wedgeSign
          rw [← Int.cast_mul, ← pow_add]
          congr 1
          have h2 : invCount (S \ T) T + invCount T (S \ T) = p * q := hswap
          have hpow : (-1 : ℤ) ^ (p * q + invCount (S \ T) T) =
              (-1 : ℤ) ^ (invCount T (S \ T) + 2 * invCount (S \ T) T) := by
            congr 1; omega
          rw [hpow, pow_add, pow_mul]
          norm_num
        rw [hsgn]; ring
      · rw [ha (S \ T) hSTp]; ring
    · rw [hb T hTq]; ring

lemma mul_comm_of_isHomog_two_left [CommRing K] {q : ℕ} {a b : ExtForm n K}
    (ha : IsHomog 2 a) (hb : IsHomog q b) : b * a = a * b := by
  rw [mul_comm_of_isHomog ha hb]
  have h1 : (((-1 : ℤ) ^ (2 * q) : ℤ) : K) = 1 := by
    rw [pow_mul]; norm_num
  rw [h1, one_smul]

/-- **Square-Zero on 1-Forms (`mul_self_eq_zero_of_isHomog_one`):**
Over EVERY commutative ring `K` (including char 2!), `L * L = 0` for every 1-form `L`. -/
lemma mul_self_eq_zero_of_isHomog_one [CommRing K] {L : ExtForm n K} (hL : IsHomog 1 L) :
    L * L = 0 := by
  ext S
  rw [zero_coeff]
  by_cases hS2 : S.card = 2
  · obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hS2
    clear hS2
    wlog hab : a < b generalizing a b
    · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hab_ne)
      rw [Finset.pair_comm]
      exact this b a (Ne.symm hab_ne) hba
    rw [mul_coeff]
    have hpow : ({a, b} : Finset (Fin n)).powerset = {∅, {a}, {b}, {a, b}} := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hT
        by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
        · right; right; right
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx => by simpa using hT hx, fun hx => by rcases hx with rfl | rfl <;> assumption⟩
        · right; left
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => (Finset.mem_insert.mp (hT hx)).resolve_right
              (fun h => hb (Finset.mem_singleton.mp h ▸ hx)),
            fun hx => hx ▸ ha⟩
        · right; right; left
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => by
              rcases Finset.mem_insert.mp (hT hx) with rfl | hx'
              · exact absurd hx ha
              · exact Finset.mem_singleton.mp hx',
            fun hx => hx ▸ hb⟩
        · left
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx
          rcases Finset.mem_insert.mp (hT hx) with rfl | hx'
          · exact ha hx
          · exact hb (Finset.mem_singleton.mp hx' ▸ hx)
      · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all
    rw [hpow]
    have hne1 : (∅ : Finset (Fin n)) ∉ ({({a} : Finset (Fin n)), {b}, {a, b}} : Finset (Finset (Fin n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.singleton_ne_empty a).symm, (Finset.singleton_ne_empty b).symm,
        (Finset.insert_ne_empty a {b}).symm⟩
    have hne2 : ({a} : Finset (Fin n)) ∉ ({({b} : Finset (Fin n)), {a, b}} : Finset (Finset (Fin n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hab_ne (Finset.singleton_injective h), fun h => by
        have : b ∈ ({a} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        exact hab_ne (Finset.mem_singleton.mp this).symm⟩
    have hne3 : ({b} : Finset (Fin n)) ∉ ({({a, b} : Finset (Fin n))} : Finset (Finset (Fin n))) := by
      simp only [Finset.mem_singleton]
      intro h
      have : a ∈ ({b} : Finset (Fin n)) := h ▸ Finset.mem_insert_self a {b}
      exact hab_ne (Finset.mem_singleton.mp this)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
    have h0 : L.coeff ∅ = 0 := hL ∅ (by simp)
    have h2 : L.coeff {a, b} = 0 := hL {a, b} (by rw [Finset.card_pair hab_ne]; omega)
    have hsdiff_a : ({a, b} : Finset (Fin n)) \ {a} = {b} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hna⟩; exact absurd rfl hna; rfl
      · rintro rfl; exact ⟨Or.inr rfl, hab_ne.symm⟩
    have hsdiff_b : ({a, b} : Finset (Fin n)) \ {b} = {a} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnb⟩; rfl; exact absurd rfl hnb
      · rintro rfl; exact ⟨Or.inl rfl, hab_ne⟩
    rw [h0, h2, hsdiff_a, hsdiff_b]
    rcases invCount_singleton_lt hab with ⟨hi1, hi2⟩
    have hs1 : (wedgeSign {a} {b} : K) = 1 := by unfold wedgeSign; rw [hi1]; simp
    have hs2 : (wedgeSign {b} {a} : K) = -1 := by unfold wedgeSign; rw [hi2]; simp
    rw [hs1, hs2]; ring
  · exact isHomog_mul hL hL S hS2

/-- Interior product (contraction / derivation) `ι_u : ⋀^*(K^n)^* →ₗ[K] ⋀^*(K^n)^*` along
direction `u : Fin n → K`, over ANY commutative ring `K`. -/
def interiorProd [CommRing K] (u : Fin n → K) : ExtForm n K →ₗ[K] ExtForm n K where
  toFun ω := ⟨fun T => ∑ j : Fin n, if j ∉ T then u j * (wedgeSign {j} T : K) * ω.coeff (insert j T) else 0⟩
  map_add' ω₁ ω₂ := by
    ext T; simp only [add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  map_smul' c ω := by
    ext T; simp only [smul_coeff, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

@[simp] lemma interiorProd_coeff [CommRing K] (u : Fin n → K) (ω : ExtForm n K) (T : Finset (Fin n)) :
    (interiorProd u ω).coeff T =
      ∑ j : Fin n, if j ∉ T then u j * (wedgeSign {j} T : K) * ω.coeff (insert j T) else 0 := rfl

lemma isHomog_interiorProd [CommRing K] (u : Fin n → K) {d : ℕ} {ω : ExtForm n K}
    (hω : IsHomog (d + 1) ω) : IsHomog d (interiorProd u ω) := fun T hT => by
  rw [interiorProd_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∉ T
  · rw [if_pos hj, hω (insert j T) (by rw [Finset.card_insert_of_notMem hj]; omega), mul_zero]
  · rw [if_neg hj]

/-- **Exact Graded Leibniz Derivation Rule (`interiorProd_mul_of_isHomog`):**
Over ANY commutative ring `K` (including char 2!), for ANY direction `u : Fin n → K`,
ANY homogeneous `p`-form `α`, and ANY form `β`:
  `ι_u (α ∧ β) = (ι_u α) ∧ β + (-1)^p • (α ∧ ι_u β)`. -/
theorem interiorProd_mul_of_isHomog [CommRing K] (u : Fin n → K) {p : ℕ}
    {α β : ExtForm n K} (hα : IsHomog p α) :
    interiorProd u (α * β) =
      interiorProd u α * β + (((-1 : ℤ) ^ p : ℤ) : K) • (α * interiorProd u β) := by
  ext S
  -- Split RHS into 4 sums: `A_out` (`j ∉ S`), `Cross1` (`j ∈ S \ T`), `B_out` (`j ∉ S`), `Cross2` (`j ∈ T`).
  have hRHS1 : (interiorProd u α * β).coeff S =
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
        ∑ T ∈ S.powerset,
          u j * (wedgeSign {j} T : K) * (wedgeSign T (S \ T) : K) *
            α.coeff (insert j T) * β.coeff (S \ T)) +
      (∑ T ∈ S.powerset, ∑ j ∈ S \ T,
        u j * (wedgeSign {j} T : K) * (wedgeSign T (S \ T) : K) *
          α.coeff (insert j T) * β.coeff (S \ T)) := by
    rw [mul_coeff]
    have hsplit : ∀ T ∈ S.powerset,
        (wedgeSign T (S \ T) : K) * (interiorProd u α).coeff T * β.coeff (S \ T) =
        (∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
          u j * (wedgeSign {j} T : K) * (wedgeSign T (S \ T) : K) *
            α.coeff (insert j T) * β.coeff (S \ T)) +
        (∑ j ∈ S \ T,
          u j * (wedgeSign {j} T : K) * (wedgeSign T (S \ T) : K) *
            α.coeff (insert j T) * β.coeff (S \ T)) := fun T hT => by
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      rw [interiorProd_coeff, Finset.mul_sum, Finset.sum_mul]
      simp_rw [mul_ite, ite_mul, mul_zero, zero_mul]
      rw [← Finset.sum_filter]
      have hunion : Finset.univ.filter (fun j : Fin n => j ∉ T) =
          Finset.univ.filter (fun j : Fin n => j ∉ S) ∪ (S \ T) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h => by by_cases hjS : j ∈ S; exact Or.inr ⟨hjS, h⟩; exact Or.inl hjS,
          fun h => by rcases h with h1 | h2; exact fun hjT => h1 (hTS hjT); exact h2.2⟩
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => j ∉ S)) (S \ T) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_sdiff.mp h2).1
      rw [hunion, Finset.sum_union hdisj]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_comm]
  have hRHS2 : ((((-1 : ℤ) ^ p : ℤ) : K) • (α * interiorProd u β)).coeff S =
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
        ∑ T ∈ S.powerset,
          (((-1 : ℤ) ^ p : ℤ) : K) * u j * (wedgeSign {j} (S \ T) : K) * (wedgeSign T (S \ T) : K) *
            α.coeff T * β.coeff (insert j (S \ T))) +
      (∑ T ∈ S.powerset, ∑ j ∈ T,
        (((-1 : ℤ) ^ p : ℤ) : K) * u j * (wedgeSign {j} (S \ T) : K) * (wedgeSign T (S \ T) : K) *
          α.coeff T * β.coeff (insert j (S \ T))) := by
    rw [smul_coeff, mul_coeff, Finset.mul_sum]
    have hsplit : ∀ T ∈ S.powerset,
        (((-1 : ℤ) ^ p : ℤ) : K) * ((wedgeSign T (S \ T) : K) * α.coeff T * (interiorProd u β).coeff (S \ T)) =
        (∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
          (((-1 : ℤ) ^ p : ℤ) : K) * u j * (wedgeSign {j} (S \ T) : K) * (wedgeSign T (S \ T) : K) *
            α.coeff T * β.coeff (insert j (S \ T))) +
        (∑ j ∈ T,
          (((-1 : ℤ) ^ p : ℤ) : K) * u j * (wedgeSign {j} (S \ T) : K) * (wedgeSign T (S \ T) : K) *
            α.coeff T * β.coeff (insert j (S \ T))) := fun T hT => by
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      rw [interiorProd_coeff, Finset.mul_sum, Finset.mul_sum]
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      have hunion : Finset.univ.filter (fun j : Fin n => j ∉ S \ T) =
          Finset.univ.filter (fun j : Fin n => j ∉ S) ∪ T := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => j ∉ S)) T := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_filter.mp h1).2 (hTS h2)
      rw [hunion, Finset.sum_union hdisj]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_comm]
  -- Cross-term cancellation: `(T', j) ↦ (insert j T', j)` cancels `Cross1 + Cross2 = 0`!
  have hCross :
      (∑ T ∈ S.powerset, ∑ j ∈ S \ T,
        u j * (wedgeSign {j} T : K) * (wedgeSign T (S \ T) : K) *
          α.coeff (insert j T) * β.coeff (S \ T)) +
      (∑ T ∈ S.powerset, ∑ j ∈ T,
        (((-1 : ℤ) ^ p : ℤ) : K) * u j * (wedgeSign {j} (S \ T) : K) * (wedgeSign T (S \ T) : K) *
          α.coeff T * β.coeff (insert j (S \ T))) = 0 := by
    have hsig1 :
        (∑ T ∈ S.powerset, ∑ j ∈ S \ T,
          u j * (wedgeSign {j} T : K) * (wedgeSign T (S \ T) : K) *
            α.coeff (insert j T) * β.coeff (S \ T)) =
        ∑ q ∈ S.powerset.sigma (fun T => S \ T),
          u q.2 * (wedgeSign {q.2} q.1 : K) * (wedgeSign q.1 (S \ q.1) : K) *
            α.coeff (insert q.2 q.1) * β.coeff (S \ q.1) :=
      (Finset.sum_sigma S.powerset (fun T => S \ T)
        (fun q : Σ _ : Finset (Fin n), Fin n =>
          u q.2 * (wedgeSign {q.2} q.1 : K) * (wedgeSign q.1 (S \ q.1) : K) *
            α.coeff (insert q.2 q.1) * β.coeff (S \ q.1))).symm
    have hsig2 :
        (∑ T ∈ S.powerset, ∑ j ∈ T,
          (((-1 : ℤ) ^ p : ℤ) : K) * u j * (wedgeSign {j} (S \ T) : K) * (wedgeSign T (S \ T) : K) *
            α.coeff T * β.coeff (insert j (S \ T))) =
        ∑ q ∈ S.powerset.sigma (fun T => T),
          (((-1 : ℤ) ^ p : ℤ) : K) * u q.2 * (wedgeSign {q.2} (S \ q.1) : K) * (wedgeSign q.1 (S \ q.1) : K) *
            α.coeff q.1 * β.coeff (insert q.2 (S \ q.1)) :=
      (Finset.sum_sigma S.powerset (fun T => T)
        (fun q : Σ _ : Finset (Fin n), Fin n =>
          (((-1 : ℤ) ^ p : ℤ) : K) * u q.2 * (wedgeSign {q.2} (S \ q.1) : K) * (wedgeSign q.1 (S \ q.1) : K) *
            α.coeff q.1 * β.coeff (insert q.2 (S \ q.1)))).symm
    rw [hsig1, hsig2]
    have hbij :
        (∑ q ∈ S.powerset.sigma (fun T => T),
          (((-1 : ℤ) ^ p : ℤ) : K) * u q.2 * (wedgeSign {q.2} (S \ q.1) : K) * (wedgeSign q.1 (S \ q.1) : K) *
            α.coeff q.1 * β.coeff (insert q.2 (S \ q.1))) =
        ∑ q ∈ S.powerset.sigma (fun T => S \ T),
          -(u q.2 * (wedgeSign {q.2} q.1 : K) * (wedgeSign q.1 (S \ q.1) : K) *
            α.coeff (insert q.2 q.1) * β.coeff (S \ q.1)) := by
      refine Finset.sum_bij (fun q _ => ⟨q.1.erase q.2, q.2⟩) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hq ⊢
        exact ⟨(Finset.erase_subset _ _).trans hq.1, hq.1 hq.2, Finset.notMem_erase _ _⟩
      · intro q₁ hq₁ q₂ hq₂ hEq
        simp only [Finset.mem_sigma] at hq₁ hq₂
        have h2 : q₁.2 = q₂.2 := by
          cases q₁; cases q₂; simp only [Sigma.mk.inj_iff] at hEq; exact eq_of_heq hEq.2
        have h1 : q₁.1.erase q₁.2 = q₂.1.erase q₂.2 := congrArg Sigma.fst hEq
        have h1' : q₁.1 = q₂.1 := by
          rw [← Finset.insert_erase hq₁.2, ← Finset.insert_erase hq₂.2, h1, h2]
        exact Sigma.ext h1' (heq_of_eq h2)
      · intro r hr
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hr
        refine ⟨⟨insert r.2 r.1, r.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_powerset]
          exact ⟨Finset.insert_subset hr.2.1 hr.1, Finset.mem_insert_self _ _⟩
        · exact Sigma.ext (Finset.erase_insert hr.2.2) (heq_of_eq rfl)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
        rcases hq with ⟨hTS, hjT⟩
        set T' := q.1.erase q.2
        have hins : insert q.2 T' = q.1 := Finset.insert_erase hjT
        have hj_notT' : q.2 ∉ T' := Finset.notMem_erase _ _
        have hsdiff_eq : insert q.2 (S \ q.1) = S \ T' := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, T', Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hxS, hnx⟩)
            · exact ⟨hTS hjT, fun h => h.1 rfl⟩
            · exact ⟨hxS, fun h => hnx h.2⟩
          · rintro ⟨hxS, hnot⟩
            by_cases hxq : x = q.2
            · exact Or.inl hxq
            · exact Or.inr ⟨hxS, fun hxT => hnot ⟨hxq, hxT⟩⟩
        rw [hins, hsdiff_eq]
        by_cases hcard : q.1.card = p
        · have hT'card : T'.card + 1 = p := by
            rw [← hcard, ← hins, Finset.card_insert_of_notMem hj_notT']
          have hdisj_jU : Disjoint ({q.2} : Finset (Fin n)) (S \ q.1) := by
            rw [Finset.disjoint_singleton_left]; intro h; exact (Finset.mem_sdiff.mp h).2 hjT
          have hdisj_jT' : Disjoint ({q.2} : Finset (Fin n)) T' :=
            Finset.disjoint_singleton_left.mpr hj_notT'
          have hdisj_T'U : Disjoint T' (S \ q.1) :=
            Disjoint.mono_left (Finset.erase_subset _ _) disjoint_sdiff_self_right
          have hdisj_T'j : Disjoint T' ({q.2} : Finset (Fin n)) := hdisj_jT'.symm
          have hu_q1 : ({q.2} : Finset (Fin n)) ∪ T' = q.1 := by
            rw [Finset.singleton_union]; exact hins
          have hu_sdiff : ({q.2} : Finset (Fin n)) ∪ (S \ q.1) = S \ T' := by
            rw [Finset.singleton_union]; exact hsdiff_eq
          have hswap : invCount {q.2} T' + invCount T' {q.2} = T'.card := by
            have := invCount_add_swap hdisj_jT'
            simpa using this
          have hcnt1 : invCount {q.2} T' + invCount T' (S \ T') = T'.card + invCount T' (S \ q.1) := by
            rw [← hu_sdiff, invCount_union_right T' hdisj_jU]; omega
          have hcnt2 : p + invCount {q.2} (S \ q.1) + invCount q.1 (S \ q.1) =
              T'.card + 1 + 2 * invCount {q.2} (S \ q.1) + invCount T' (S \ q.1) := by
            have h1 : invCount q.1 (S \ q.1) =
                invCount {q.2} (S \ q.1) + invCount T' (S \ q.1) := by
              conv_lhs => arg 1; rw [← hu_q1]
              exact invCount_union_left hdisj_jT' (S \ q.1)
            omega
          have hsgn : (((-1 : ℤ) ^ p : ℤ) : K) * (wedgeSign {q.2} (S \ q.1) : K) * (wedgeSign q.1 (S \ q.1) : K) =
              -((wedgeSign {q.2} T' : K) * (wedgeSign T' (S \ T') : K)) := by
            unfold wedgeSign
            rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_neg,
              ← pow_add, ← pow_add, ← pow_add, hcnt1, hcnt2]
            congr 1
            have hexp : T'.card + 1 + 2 * invCount {q.2} (S \ q.1) + invCount T' (S \ q.1) =
                (T'.card + invCount T' (S \ q.1)) + 2 * invCount {q.2} (S \ q.1) + 1 := by omega
            rw [hexp, pow_succ, pow_add, pow_mul]; norm_num
          calc (((-1 : ℤ) ^ p : ℤ) : K) * u q.2 * (wedgeSign {q.2} (S \ q.1) : K) *
                (wedgeSign q.1 (S \ q.1) : K) * α.coeff q.1 * β.coeff (S \ T')
              = ((((-1 : ℤ) ^ p : ℤ) : K) * (wedgeSign {q.2} (S \ q.1) : K) * (wedgeSign q.1 (S \ q.1) : K)) *
                  (u q.2 * α.coeff q.1 * β.coeff (S \ T')) := by ring
            _ = -((wedgeSign {q.2} T' : K) * (wedgeSign T' (S \ T') : K)) *
                  (u q.2 * α.coeff q.1 * β.coeff (S \ T')) := by rw [hsgn]
            _ = -(u q.2 * (wedgeSign {q.2} T' : K) * (wedgeSign T' (S \ T') : K) *
                  α.coeff q.1 * β.coeff (S \ T')) := by ring
        · rw [hα q.1 hcard]; ring
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  -- Match LHS with `A_out + B_out`!
  rw [add_coeff, hRHS1, hRHS2]
  have hrearr :
      ∀ a b c d : K, (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ => by ring
  rw [hrearr, hCross, add_zero, ← Finset.sum_add_distrib, interiorProd_coeff, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjS : j ∉ S := (Finset.mem_filter.mp hj).2
  rw [mul_coeff, Finset.mul_sum]
  -- Partition `(insert j S).powerset` into `{T | j ∈ T}` and `{T | j ∉ T}`!
  have hpart : (insert j S).powerset =
      (insert j S).powerset.filter (fun T => j ∈ T) ∪
      (insert j S).powerset.filter (fun T => j ∉ T) := by
    ext T; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_p : Disjoint ((insert j S).powerset.filter (fun T => j ∈ T))
      ((insert j S).powerset.filter (fun T => j ∉ T)) := by
    rw [Finset.disjoint_left]; intro T h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hpart, Finset.sum_union hdisj_p]
  congr 1
  · -- Case A: `j ∈ T` ↔ `T = insert j T'` for `T' ∈ S.powerset`!
    refine Finset.sum_bij (fun T _ => T.erase j) ?_ ?_ ?_ ?_
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTsub, _⟩
      exact Finset.mem_powerset.mpr fun x hx => by
        rcases Finset.mem_erase.mp hx with ⟨hxj, hxT⟩
        exact (Finset.mem_insert.mp (Finset.mem_powerset.mp hTsub hxT)).resolve_left hxj
    · intro T₁ hT₁ T₂ hT₂ hEq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, hEq]
    · intro T' hT'
      have hT'S : T' ⊆ S := Finset.mem_powerset.mp hT'
      refine ⟨insert j T', Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_insert j hT'S), Finset.mem_insert_self j T'⟩,
        Finset.erase_insert (fun h => hjS (hT'S h))⟩
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTsub, hjT⟩
      set T' := T.erase j
      have hT'S : T' ⊆ S := fun x hx =>
        (Finset.mem_insert.mp (Finset.mem_powerset.mp hTsub (Finset.mem_erase.mp hx).2)).resolve_left
          (Finset.mem_erase.mp hx).1
      have hins : insert j T' = T := Finset.insert_erase hjT
      have hsdiff : insert j S \ T = S \ T' := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, T', Finset.mem_erase]
        constructor
        · rintro ⟨rfl | hxS, hnx⟩
          · exact absurd hjT hnx
          · exact ⟨hxS, fun h => hnx h.2⟩
        · rintro ⟨hxS, hnot⟩
          have hxj : x ≠ j := fun h => hjS (h ▸ hxS)
          exact ⟨Or.inr hxS, fun hxT => hnot ⟨hxj, hxT⟩⟩
      rw [hins, hsdiff]
      have hdisj_jT' : Disjoint ({j} : Finset (Fin n)) T' :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j T)
      have hdisj_T'ST' : Disjoint T' (S \ T') := disjoint_sdiff_self_right
      have huS : T' ∪ (S \ T') = S := Finset.union_sdiff_of_subset hT'S
      have huT : ({j} : Finset (Fin n)) ∪ T' = T := by rw [Finset.singleton_union]; exact hins
      have hcnt : invCount {j} S + invCount T (S \ T') =
          invCount {j} T' + invCount T' (S \ T') + 2 * invCount {j} (S \ T') := by
        have h1 : invCount {j} S = invCount {j} T' + invCount {j} (S \ T') := by
          conv_lhs => rw [← huS]
          exact invCount_union_right {j} hdisj_T'ST'
        have h2 : invCount T (S \ T') = invCount {j} (S \ T') + invCount T' (S \ T') := by
          conv_lhs => rw [← huT]
          exact invCount_union_left hdisj_jT' (S \ T')
        omega
      have hsgn : (wedgeSign {j} S : K) * (wedgeSign T (S \ T') : K) =
          (wedgeSign {j} T' : K) * (wedgeSign T' (S \ T') : K) := by
        unfold wedgeSign
        rw [← Int.cast_mul, ← Int.cast_mul, ← pow_add, ← pow_add, hcnt, pow_add, pow_mul]
        norm_num
      calc u j * (wedgeSign {j} S : K) * ((wedgeSign T (S \ T') : K) * α.coeff T * β.coeff (S \ T'))
          = u j * ((wedgeSign {j} S : K) * (wedgeSign T (S \ T') : K)) * (α.coeff T * β.coeff (S \ T')) := by ring
        _ = u j * ((wedgeSign {j} T' : K) * (wedgeSign T' (S \ T') : K)) * (α.coeff T * β.coeff (S \ T')) := by rw [hsgn]
        _ = u j * (wedgeSign {j} T' : K) * (wedgeSign T' (S \ T') : K) * α.coeff T * β.coeff (S \ T') := by ring
  · -- Case B: `j ∉ T` ↔ `T ∈ S.powerset`!
    have hfilt_eq : (insert j S).powerset.filter (fun T => j ∉ T) = S.powerset := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hTsub, hjT⟩ x hx
        exact (Finset.mem_insert.mp (hTsub hx)).resolve_left (fun h => hjT (h ▸ hx))
      · intro hTS
        exact ⟨hTS.trans (Finset.subset_insert j S), fun h => hjS (hTS h)⟩
    rw [hfilt_eq]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hjT : j ∉ T := fun h => hjS (hTS h)
    have hsdiff : insert j S \ T = insert j (S \ T) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxS, hnx⟩; exact Or.inl rfl; exact Or.inr ⟨hxS, hnx⟩
      · rintro (rfl | ⟨hxS, hnx⟩); exact ⟨Or.inl rfl, hjT⟩; exact ⟨Or.inr hxS, hnx⟩
    rw [hsdiff]
    by_cases hTp : T.card = p
    · have hdisj_T : Disjoint T (S \ T) := disjoint_sdiff_self_right
      have hdisj_jST : Disjoint ({j} : Finset (Fin n)) (S \ T) :=
        Finset.disjoint_singleton_left.mpr (fun h => hjS (Finset.mem_sdiff.mp h).1)
      have hdisj_jT : Disjoint ({j} : Finset (Fin n)) T :=
        Finset.disjoint_singleton_left.mpr hjT
      have huS : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset hTS
      have hu_ins : ({j} : Finset (Fin n)) ∪ (S \ T) = insert j (S \ T) := Finset.singleton_union _ _
      have hswap : invCount {j} T + invCount T {j} = p := by
        have := invCount_add_swap hdisj_jT
        simpa [hTp] using this
      have hcnt : invCount {j} S + invCount T (insert j (S \ T)) =
          p + invCount {j} (S \ T) + invCount T (S \ T) := by
        have h1 : invCount {j} S = invCount {j} T + invCount {j} (S \ T) := by
          conv_lhs => rw [← huS]
          exact invCount_union_right {j} hdisj_T
        have h2 : invCount T (insert j (S \ T)) = invCount T {j} + invCount T (S \ T) := by
          conv_lhs => rw [← hu_ins]
          exact invCount_union_right T hdisj_jST
        omega
      have hsgn : (wedgeSign {j} S : K) * (wedgeSign T (insert j (S \ T)) : K) =
          (((-1 : ℤ) ^ p : ℤ) : K) * (wedgeSign {j} (S \ T) : K) * (wedgeSign T (S \ T) : K) := by
        unfold wedgeSign
        rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, ← pow_add, ← pow_add, ← pow_add, hcnt]
      calc u j * (wedgeSign {j} S : K) * ((wedgeSign T (insert j (S \ T)) : K) * α.coeff T * β.coeff (insert j (S \ T)))
          = u j * ((wedgeSign {j} S : K) * (wedgeSign T (insert j (S \ T)) : K)) *
              (α.coeff T * β.coeff (insert j (S \ T))) := by ring
        _ = u j * ((((-1 : ℤ) ^ p : ℤ) : K) * (wedgeSign {j} (S \ T) : K) * (wedgeSign T (S \ T) : K)) *
              (α.coeff T * β.coeff (insert j (S \ T))) := by rw [hsgn]
        _ = (((-1 : ℤ) ^ p : ℤ) : K) * u j * (wedgeSign {j} (S \ T) : K) * (wedgeSign T (S \ T) : K) *
              α.coeff T * β.coeff (insert j (S \ T)) := by ring
    · rw [hα T hTp]; ring

lemma interiorProd_mul_of_isHomog_two [CommRing K] (u : Fin n → K)
    {A B : ExtForm n K} (hA : IsHomog 2 A) :
    interiorProd u (A * B) = interiorProd u A * B + A * interiorProd u B := by
  rw [interiorProd_mul_of_isHomog u hA]
  have h1 : (((-1 : ℤ) ^ (2 : ℕ) : ℤ) : K) = 1 := by norm_num
  rw [h1, one_smul]

end ExtForm

/-! ### Theorem 2.1: Exact Layer-1 Derivation Identity Over ANY Commutative Ring `K` -/

/-- **Theorem 2.1 (`depth2_layer1_derivation_identity` — Wave 9 Agent 1 Theorem 3B.2):**
Over **ANY commutative ring `K`** (including `F2`, `ZMod p`, `ℚ`, `ℝ`, `ℂ`), for ANY depth-2
homogeneous 4-form `ω = ∑_{j=1}^{q₂} A_j ∧ B_j` where `A_j, B_j` are `K`-linear combinations of
`q₁` simple 2-forms `Q_i = L_i ∧ R_i` (with **ARBITRARY** `q₂`!), setting
`Γ_i := ∑_{j=1}^{q₂} (d j i • A_j + c j i • B_j)`:
for **EVERY** direction `u : Fin n → K`:

  `ι_u ω = ∑ i : Fin q₁, (ι_u (Γ i)) ∧ (L i ∧ R i)`

completely independent of `q₂`! -/
theorem depth2_layer1_derivation_identity {K : Type*} [CommRing K] {n q₁ q₂ : ℕ}
    (L R : Fin q₁ → ExtForm n K)
    (hL : ∀ i, ExtForm.IsHomog 1 (L i)) (hR : ∀ i, ExtForm.IsHomog 1 (R i))
    (c d : Fin q₂ → Fin q₁ → K) :
    let Q : Fin q₁ → ExtForm n K := fun i => L i * R i
    let A : Fin q₂ → ExtForm n K := fun j => ∑ i : Fin q₁, c j i • Q i
    let B : Fin q₂ → ExtForm n K := fun j => ∑ i : Fin q₁, d j i • Q i
    let ω : ExtForm n K := ∑ j : Fin q₂, A j * B j
    let Γ : Fin q₁ → ExtForm n K := fun i => ∑ j : Fin q₂, (d j i • A j + c j i • B j)
    ∀ u : Fin n → K,
      ExtForm.interiorProd u ω = ∑ i : Fin q₁, ExtForm.interiorProd u (Γ i) * (L i * R i) := by
  intro Q A B ω Γ u
  have hQ2 : ∀ i, ExtForm.IsHomog 2 (Q i) := fun i => ExtForm.isHomog_mul (hL i) (hR i)
  have hA2 : ∀ j, ExtForm.IsHomog 2 (A j) := fun j =>
    ExtForm.isHomog_sum fun i _ => ExtForm.isHomog_smul _ (hQ2 i)
  have hB2 : ∀ j, ExtForm.IsHomog 2 (B j) := fun j =>
    ExtForm.isHomog_sum fun i _ => ExtForm.isHomog_smul _ (hQ2 i)
  have hιA1 : ∀ j, ExtForm.IsHomog 1 (ExtForm.interiorProd u (A j)) := fun j =>
    ExtForm.isHomog_interiorProd u (hA2 j)
  have hιB1 : ∀ j, ExtForm.IsHomog 1 (ExtForm.interiorProd u (B j)) := fun j =>
    ExtForm.isHomog_interiorProd u (hB2 j)
  dsimp only [ω]
  rw [map_sum]
  have hterm : ∀ j : Fin q₂,
      ExtForm.interiorProd u (A j * B j) =
        ∑ i : Fin q₁, (d j i • ExtForm.interiorProd u (A j) + c j i • ExtForm.interiorProd u (B j)) * Q i := fun j => by
    rw [ExtForm.interiorProd_mul_of_isHomog_two u (hA2 j)]
    have hcomm : A j * ExtForm.interiorProd u (B j) = ExtForm.interiorProd u (B j) * A j :=
      (ExtForm.mul_comm_of_isHomog_two_left (hA2 j) (hιB1 j)).symm
    rw [hcomm]
    dsimp only [A, B]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ExtForm.mul_smul_comm', ExtForm.mul_smul_comm', add_mul, ExtForm.smul_mul_assoc',
      ExtForm.smul_mul_assoc']
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Γ, Q]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul]

/-! ### Section 2.2: Theorem 2.2 — Over-Every-Field `q_1 ≥ b(b - 1) / 6 = Ω(n^{2/3})` Layer-1 Lower Bound -/

section OverEveryFieldNTwoThirds

/-- Coordinate restriction `restrictSub f : ExtForm n K →ₗ[K] ExtForm m K` along any strictly
increasing index embedding `f : Fin m → Fin n`. Because `f` is order-preserving, `restrictSub f`
is an exact ring homomorphism! -/
def ExtForm.restrictStrictMono {K : Type*} [CommRing K] {n m : ℕ}
    {f : Fin m → Fin n} (_hf : StrictMono f) : ExtForm n K →ₗ[K] ExtForm m K where
  toFun ω := ⟨fun S => ω.coeff (S.image f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ExtForm.restrictStrictMono_mul {K : Type*} [CommRing K] {n m : ℕ}
    {f : Fin m → Fin n} (hf : StrictMono f) (α β : ExtForm n K) :
    ExtForm.restrictStrictMono hf (α * β) =
      ExtForm.restrictStrictMono hf α * ExtForm.restrictStrictMono hf β := by
  ext S
  change (α * β).coeff (S.image f) =
    ∑ T ∈ S.powerset, (wedgeSign T (S \ T) : K) * α.coeff (T.image f) * β.coeff ((S \ T).image f)
  rw [ExtForm.mul_coeff]
  refine Finset.sum_bij (fun T _ => T.image f) ?_ ?_ ?_ ?_ |>.symm
  · intro T hT
    exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hT))
  · intro T₁ _ T₂ _ hEq
    exact Finset.image_injective hf.injective hEq
  · intro U hU
    have hUsub : U ⊆ S.image f := Finset.mem_powerset.mp hU
    refine ⟨S.filter (fun x => f x ∈ U), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext y; simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
    · intro hyU
      rcases Finset.mem_image.mp (hUsub hyU) with ⟨x, hxS, rfl⟩
      exact ⟨x, ⟨hxS, hyU⟩, rfl⟩
  · intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hsdiff : S.image f \ T.image f = (S \ T).image f := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hxS, rfl⟩, hnot⟩
        exact ⟨x, ⟨hxS, fun hxT => hnot ⟨x, hxT, rfl⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hxS, hnxT⟩, rfl⟩
        exact ⟨⟨x, hxS, rfl⟩, fun ⟨z, hzT, hfz⟩ => hnxT (hf.injective hfz ▸ hzT)⟩
    rw [hsdiff]
    have hsgn : wedgeSign (T.image f) ((S \ T).image f) = wedgeSign T (S \ T) := by
      unfold wedgeSign; rw [invCount_image_strictMono hf]
    rw [hsgn]

lemma ExtForm.restrictStrictMono_isHomog {K : Type*} [CommRing K] {n m d : ℕ}
    {f : Fin m → Fin n} (hf : StrictMono f) {ω : ExtForm n K} (hω : ExtForm.IsHomog d ω) :
    ExtForm.IsHomog d (ExtForm.restrictStrictMono hf ω) := fun S hS => by
  change ω.coeff (S.image f) = 0
  exact hω (S.image f) (by rwa [Finset.card_image_of_injective S hf.injective])

/-- The 1-form space `⋀^1(K^b)^*` inside `ExtForm b K` is linearly equivalent to `Fin b → K`. -/
def oneFormToExt {K : Type*} [CommRing K] (b : ℕ) : (Fin b → K) →ₗ[K] ExtForm b K where
  toFun v := ∑ i : Fin b, v i • ExtForm.eSet {i}
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul]

lemma oneFormToExt_coeff {K : Type*} [CommRing K] {b : ℕ} (v : Fin b → K) (S : Finset (Fin b)) :
    (oneFormToExt b v).coeff S =
      if h : S.card = 1 then v (Finset.card_eq_one.mp h).choose else 0 := by
  simp only [oneFormToExt, LinearMap.coe_mk, AddHom.coe_mk, ExtForm.sum_coeff, ExtForm.smul_coeff,
    ExtForm.eSet_coeff]
  split_ifs with h1
  · set i₀ := (Finset.card_eq_one.mp h1).choose
    have hS : S = {i₀} := (Finset.card_eq_one.mp h1).choose_spec
    rw [Finset.sum_eq_single i₀]
    · simp [hS]
    · intro i _ hi
      have hne : S ≠ {i} := fun h => hi (Finset.singleton_injective (hS.symm.trans h)).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : S ≠ {i} := fun h => h1 (by rw [h, Finset.card_singleton])
    simp [hne]

lemma oneFormToExt_eq_of_isHomog_one {K : Type*} [CommRing K] {b : ℕ}
    {α : ExtForm b K} (hα : ExtForm.IsHomog 1 α) :
    oneFormToExt b (fun i => α.coeff {i}) = α := by
  ext S
  rw [oneFormToExt_coeff]
  split_ifs with h1
  · have hS : S = {(Finset.card_eq_one.mp h1).choose} := (Finset.card_eq_one.mp h1).choose_spec
    conv_rhs => rw [hS]
  · exact (hα S h1).symm

/-- **Exact Per-Gate Ideal Rank Cap (`rank_mul_simple_twoForm_le`):**
Over **EVERY field `K`** (char 0, char `p`, AND char 2!), for ANY 1-forms `L, R ∈ ExtForm b K`
(`2 ≤ b`), the linear map `α ↦ α * (L * R)` on 1-forms `Fin b → K` has rank at most `b - 2`! -/
lemma rank_mul_simple_twoForm_le {K : Type*} [Field K] {b : ℕ} (hb : 2 ≤ b)
    (L R : ExtForm b K) (hL : ExtForm.IsHomog 1 L) (hR : ExtForm.IsHomog 1 R) :
    let φ : (Fin b → K) →ₗ[K] ExtForm b K :=
      { toFun := fun v => oneFormToExt b v * (L * R)
        map_add' := fun u v => by rw [map_add, add_mul]
        map_smul' := fun c v => by rw [map_smul, ExtForm.smul_mul_assoc']; rfl }
    Module.finrank K (LinearMap.range φ) ≤ b - 2 := by
  intro φ
  let vL : Fin b → K := fun i => L.coeff {i}
  let vR : Fin b → K := fun i => R.coeff {i}
  have hvL_eq : oneFormToExt b vL = L := oneFormToExt_eq_of_isHomog_one hL
  have hvR_eq : oneFormToExt b vR = R := oneFormToExt_eq_of_isHomog_one hR
  -- Case split on whether `vL, vR` span a 2-dimensional subspace of `Fin b → K`!
  by_cases hdep : ∃ c : K, vL = c • vR ∨ vR = c • vL
  · -- Linearly dependent: `L * R = 0` (since `L * L = 0` and `R * R = 0`), so `φ = 0`!
    have hLR0 : L * R = 0 := by
      rcases hdep with ⟨c, h1 | h2⟩
      · have hLeq : L = c • R := by rw [← hvL_eq, h1, map_smul, hvR_eq]
        rw [hLeq, ExtForm.smul_mul_assoc', ExtForm.mul_self_eq_zero_of_isHomog_one hR, smul_zero]
      · have hReq : R = c • L := by rw [← hvR_eq, h2, map_smul, hvL_eq]
        rw [hReq, ExtForm.mul_smul_comm', ExtForm.mul_self_eq_zero_of_isHomog_one hL, smul_zero]
    have hφ0 : LinearMap.range φ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨v, rfl⟩
      change oneFormToExt b v * (L * R) = 0
      rw [hLR0, mul_zero]
    rw [hφ0, finrank_bot]; exact Nat.zero_le _
  · -- Linearly independent: BOTH `vL` and `vR` lie in `LinearMap.ker φ`, so `finrank (ker φ) ≥ 2`!
    have hvL_ker : vL ∈ LinearMap.ker φ := by
      change oneFormToExt b vL * (L * R) = 0
      rw [hvL_eq, ← mul_assoc, ExtForm.mul_self_eq_zero_of_isHomog_one hL, zero_mul]
    have hvR_ker : vR ∈ LinearMap.ker φ := by
      change oneFormToExt b vR * (L * R) = 0
      rw [hvR_eq, ← mul_assoc]
      have hcomm : R * L = - (L * R) := by
        rw [ExtForm.mul_comm_of_isHomog hL hR]; simp
      rw [hcomm, neg_mul, mul_assoc, ExtForm.mul_self_eq_zero_of_isHomog_one hR, mul_zero, neg_zero]
    have hlin : LinearIndependent K ![vL, vR] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • vL + g 1 • vR = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg0 : g 0 = 0 := by
        by_contra hne
        apply hdep
        refine ⟨-(g 0)⁻¹ * g 1, Or.inl ?_⟩
        have h1 : g 0 • vL = -(g 1 • vR) := eq_neg_of_add_eq_zero_left h0
        calc vL = (g 0)⁻¹ • (g 0 • vL) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (g 0)⁻¹ • (-(g 1 • vR)) := by rw [h1]
          _ = (-(g 0)⁻¹ * g 1) • vR := by rw [smul_neg, smul_smul]; simp [neg_mul]
      have hg1 : g 1 = 0 := by
        by_contra hne
        rw [hg0, zero_smul, zero_add] at h0
        apply hdep
        refine ⟨0, Or.inr ?_⟩
        have hR0 : vR = 0 := (smul_eq_zero.mp h0).resolve_left hne
        simp [hR0]
      intro i; fin_cases i <;> assumption
    have hspan_le : Submodule.span K (Set.range ![vL, vR]) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hvL_ker
      · exact hvR_ker
    have hker_ge2 : 2 ≤ Module.finrank K (LinearMap.ker φ) := by
      have h1 : Module.finrank K (Submodule.span K (Set.range ![vL, vR])) = 2 := by
        rw [finrank_span_eq_card hlin]; simp
      exact h1 ▸ Submodule.finrank_mono hspan_le
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fin_fun] at hrk
    omega

/-- **Theorem 2.2 (`depth2_layer1_n_two_thirds_every_field` — Wave 9 Agent 1 Theorem 3B.2(1)):**
Over **EVERY field `K`** (characteristic 0, characteristic `p`, AND `F2`!), let `b ≥ 3`,
`a := b.choose 3`, and `n := a + b` (`X ⊕ Y` with `dim X = C(b, 3), dim Y = b`).
For the explicit degree-4 exterior form
  `ω_{X, Y} := ∑_{S ∈ Powersets_3(Y)} e_{x_S} ∧ e_{y_{s_1}} ∧ e_{y_{s_2}} ∧ e_{y_{s_3}}`,
ANY depth-2 representation `ω_{X, Y} = ∑_{j=1}^{q₂} A_j ∧ B_j` where `A_j, B_j` are `K`-linear
combinations of `q₁` simple 2-forms `L_i ∧ R_i` (with **ARBITRARY `q₂`**!) satisfies:

  `b * (b - 1) ≤ 6 * q₁`   (i.e. `q₁ ≥ b * (b - 1) / 6 = (6^{-1/3} - o(1)) n^{2/3}`)! -/
theorem depth2_layer1_n_two_thirds_every_field {K : Type*} [Field K] {b : ℕ} (hb : 3 ≤ b) :
    let a := b.choose 3
    let n := a + b
    ∃ (ω_XY : ExtForm n K),
      ExtForm.IsHomog 4 ω_XY ∧
      ∀ (q₁ q₂ : ℕ) (L R : Fin q₁ → ExtForm n K),
        (∀ i, ExtForm.IsHomog 1 (L i)) → (∀ i, ExtForm.IsHomog 1 (R i)) →
        ∀ (c d : Fin q₂ → Fin q₁ → K),
          (∑ j : Fin q₂, (∑ i : Fin q₁, c j i • (L i * R i)) *
            (∑ i : Fin q₁, d j i • (L i * R i))) = ω_XY →
          b * (b - 1) ≤ 6 * q₁ ∧ b * (b - 1) / 6 ≤ q₁ := by
  classical
  intro a n
  let T3 : Finset (Finset (Fin b)) := (Finset.univ : Finset (Fin b)).powersetCard 3
  have hT3_card : T3.card = a := by simp [T3, a]
  let eT : Fin a ≃ T3 := (Fintype.equivFinOfCardEq (by simp [hT3_card])).symm
  let xIdx : Fin a → Fin n := fun p => ⟨p.val, by omega⟩
  let yIdx : Fin b → Fin n := fun j => ⟨a + j.val, by omega⟩
  have hyStrict : StrictMono yIdx := fun i j hij => by
    change a + i.val < a + j.val; omega
  let ω_XY : ExtForm n K :=
    ∑ p : Fin a, ExtForm.eSet (insert (xIdx p) ((eT p).val.image yIdx))
  have hω_homog : ExtForm.IsHomog 4 ω_XY := by
    refine ExtForm.isHomog_sum fun p _ => ?_
    have hnot : xIdx p ∉ (eT p).val.image yIdx := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hEq⟩
      have hv : a + j.val = p.val := congrArg Fin.val hEq
      have hp := p.isLt; omega
    have hcard : (insert (xIdx p) ((eT p).val.image yIdx)).card = 4 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hyStrict.injective]
      have h3 := (Finset.mem_powersetCard.mp (eT p).2).2
      omega
    rw [← hcard]
    exact ExtForm.isHomog_eSet _
  refine ⟨ω_XY, hω_homog, fun q₁ q₂ L R hL hR c d hrep => ?_⟩
  -- Unbalanced ideal flattening `Φ₀^{X, Y} : (Fin a → K) →ₗ[K] ExtForm b K`!
  let embedX : (Fin a → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun v idx => if h : idx.val < a then v ⟨idx.val, h⟩ else 0
      map_add' := fun u v => by funext idx; by_cases h : idx.val < a <;> simp [h]
      map_smul' := fun s v => by funext idx; by_cases h : idx.val < a <;> simp [h] }
  let Φ : (Fin a → K) →ₗ[K] ExtForm b K :=
    { toFun := fun v => ExtForm.restrictStrictMono hyStrict (ExtForm.interiorProd (embedX v) ω_XY)
      map_add' := fun u v => by
        rw [map_add]; ext S; simp only [ExtForm.restrictStrictMono, LinearMap.coe_mk, AddHom.coe_mk,
          ExtForm.interiorProd_coeff, ExtForm.add_coeff, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      map_smul' := fun s v => by
        rw [map_smul]; ext S; simp only [ExtForm.restrictStrictMono, LinearMap.coe_mk, AddHom.coe_mk,
          ExtForm.interiorProd_coeff, ExtForm.smul_coeff, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring }
  -- Step 1: `Φ` is injective on `Fin a → K`, so `finrank (range Φ) = a = b.choose 3`!
  have hΦ_eval : ∀ (v : Fin a → K) (p : Fin a), (Φ v).coeff (eT p).val = v p := fun v p => by
    change (ExtForm.interiorProd (embedX v) ω_XY).coeff ((eT p).val.image yIdx) = v p
    rw [ExtForm.interiorProd_coeff]
    rw [Finset.sum_eq_single (xIdx p)]
    · have hnot : xIdx p ∉ (eT p).val.image yIdx := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨j, _, hEq⟩
        have hv : a + j.val = p.val := congrArg Fin.val hEq; have := p.isLt; omega
      rw [if_pos hnot]
      have hem : embedX v (xIdx p) = v p := by simp [embedX, xIdx]
      have hinv0 : invCount {xIdx p} ((eT p).val.image yIdx) = 0 := by
        unfold invCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro q hq
        rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
        rw [Finset.mem_singleton] at h1
        rcases Finset.mem_image.mp h2 with ⟨j, _, h2eq⟩
        rw [h1, ← h2eq]; change ¬ (a + j.val < p.val); have := p.isLt; omega
      have hsgn : (wedgeSign {xIdx p} ((eT p).val.image yIdx) : K) = 1 := by
        unfold wedgeSign; rw [hinv0]; simp
      have hω_val : ω_XY.coeff (insert (xIdx p) ((eT p).val.image yIdx)) = 1 := by
        dsimp only [ω_XY]
        rw [ExtForm.sum_coeff, Finset.sum_eq_single p]
        · simp
        · intro p' _ hp'
          simp only [ExtForm.eSet_coeff]
          refine if_neg fun hEq => hp' ?_
          have hmem : xIdx p' ∈ insert (xIdx p) ((eT p).val.image yIdx) :=
            hEq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hmem with hxp | himg
          · exact Fin.ext (by simpa [xIdx] using congrArg Fin.val hxp)
          · rcases Finset.mem_image.mp himg with ⟨j, _, hj⟩
            have hv : a + j.val = p'.val := congrArg Fin.val hj
            have := p'.isLt; omega
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [hem, hsgn, hω_val, mul_one, mul_one]
    · intro idx _ hne
      by_cases hnot : idx ∉ (eT p).val.image yIdx
      · rw [if_pos hnot]
        by_cases hlt : idx.val < a
        · -- `idx = xIdx p₀` with `p₀ ≠ p`, so `insert idx (yImg p)` does NOT match any term of `ω_XY`!
          have hω0 : ω_XY.coeff (insert idx ((eT p).val.image yIdx)) = 0 := by
            dsimp only [ω_XY]
            rw [ExtForm.sum_coeff]
            refine Finset.sum_eq_zero fun p' _ => ?_
            simp only [ExtForm.eSet_coeff]
            refine if_neg fun hEq => ?_
            have hmem1 : idx ∈ insert (xIdx p') ((eT p').val.image yIdx) :=
              hEq.symm ▸ Finset.mem_insert_self _ _
            have hxp' : idx = xIdx p' := by
              rcases Finset.mem_insert.mp hmem1 with h | himg
              · exact h
              · rcases Finset.mem_image.mp himg with ⟨j, _, hj⟩
                have hv : a + j.val = idx.val := congrArg Fin.val hj; omega
            -- Then `(eT p).val.image yIdx = (eT p').val.image yIdx`, forcing `p = p'`, contradicting `hne`!
            have himg_eq : (eT p).val.image yIdx = (eT p').val.image yIdx := by
              ext z
              constructor
              · intro hz
                have hz' : z ∈ insert (xIdx p') ((eT p').val.image yIdx) :=
                  hEq.symm ▸ Finset.mem_insert_of_mem hz
                rcases Finset.mem_insert.mp hz' with hzEq | hz''
                · rcases Finset.mem_image.mp hz with ⟨j, _, hj⟩
                  have hv : a + j.val = p'.val := congrArg Fin.val (hj.trans hzEq)
                  have := p'.isLt; omega
                · exact hz''
              · intro hz
                have hz' : z ∈ insert idx ((eT p).val.image yIdx) :=
                  hEq ▸ Finset.mem_insert_of_mem hz
                rcases Finset.mem_insert.mp hz' with hzEq | hz''
                · rcases Finset.mem_image.mp hz with ⟨j, _, hj⟩
                  have hv : a + j.val = idx.val := congrArg Fin.val (hj.trans hzEq); omega
                · exact hz''
            have hpp' : p = p' := eT.injective (Subtype.ext (Finset.image_injective hyStrict.injective himg_eq))
            exact hne (hxp'.trans (congrArg xIdx hpp'.symm))
          rw [hω0, mul_zero]
        · have hem0 : embedX v idx = 0 := by simp [embedX, hlt]
          rw [hem0, zero_mul, zero_mul]
      · rw [if_neg hnot]
    · intro h; exact absurd (Finset.mem_univ (xIdx p)) h
  have hΦ_inj : Function.Injective Φ := fun u v hEq => by
    funext p
    have := congrArg (fun η : ExtForm b K => η.coeff (eT p).val) hEq
    rwa [hΦ_eval u p, hΦ_eval v p] at this
  have hrank_Φ : Module.finrank K (LinearMap.range Φ) = a := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    have hker : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot.mpr hΦ_inj
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrk
    exact hrk
  -- Step 2: By Theorem 2.1, `range Φ ≤ ⨆ i : Fin q₁, range (mulQ i)` with each `finrank ≤ b - 2`!
  let Q : Fin q₁ → ExtForm n K := fun i => L i * R i
  let A : Fin q₂ → ExtForm n K := fun j => ∑ i : Fin q₁, c j i • Q i
  let B : Fin q₂ → ExtForm n K := fun j => ∑ i : Fin q₁, d j i • Q i
  let Γ : Fin q₁ → ExtForm n K := fun i => ∑ j : Fin q₂, (d j i • A j + c j i • B j)
  have hΓ2 : ∀ i, ExtForm.IsHomog 2 (Γ i) := fun i =>
    ExtForm.isHomog_sum fun j _ =>
      ExtForm.isHomog_add
        (ExtForm.isHomog_smul _ (ExtForm.isHomog_sum fun i' _ =>
          ExtForm.isHomog_smul _ (ExtForm.isHomog_mul (hL i') (hR i'))))
        (ExtForm.isHomog_smul _ (ExtForm.isHomog_sum fun i' _ =>
          ExtForm.isHomog_smul _ (ExtForm.isHomog_mul (hL i') (hR i'))))
  let mulQ : Fin q₁ → ((Fin b → K) →ₗ[K] ExtForm b K) := fun i =>
    { toFun := fun v => oneFormToExt b v * (ExtForm.restrictStrictMono hyStrict (L i) *
        ExtForm.restrictStrictMono hyStrict (R i))
      map_add' := fun u v => by rw [map_add, add_mul]
      map_smul' := fun s v => by rw [map_smul, ExtForm.smul_mul_assoc']; rfl }
  have hrange_le : LinearMap.range Φ ≤ ⨆ i : Fin q₁, LinearMap.range (mulQ i) := by
    rintro _ ⟨v, rfl⟩
    change ExtForm.restrictStrictMono hyStrict (ExtForm.interiorProd (embedX v) ω_XY) ∈ _
    rw [← hrep, depth2_layer1_derivation_identity L R hL hR c d (embedX v), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [ExtForm.restrictStrictMono_mul, ExtForm.restrictStrictMono_mul]
    have h1 : ExtForm.IsHomog 1
        (ExtForm.restrictStrictMono hyStrict (ExtForm.interiorProd (embedX v) (Γ i))) :=
      ExtForm.restrictStrictMono_isHomog hyStrict (ExtForm.isHomog_interiorProd _ (hΓ2 i))
    refine Submodule.mem_iSup_of_mem i ⟨fun j =>
      (ExtForm.restrictStrictMono hyStrict (ExtForm.interiorProd (embedX v) (Γ i))).coeff {j}, ?_⟩
    dsimp only [mulQ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [oneFormToExt_eq_of_isHomog_one h1]
  -- Bound `finrank (⨆ i, range (mulQ i)) ≤ q₁ * (b - 2)` by Finset induction!
  have hsup_le : ∀ I : Finset (Fin q₁),
      Module.finrank K (↥(⨆ i ∈ I, LinearMap.range (mulQ i))) ≤ I.card * (b - 2) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | insert i₀ I hi₀ ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hi₀]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (mulQ i₀)) (⨆ i ∈ I, LinearMap.range (mulQ i))
      have hsingle : Module.finrank K (LinearMap.range (mulQ i₀)) ≤ b - 2 :=
        rank_mul_simple_twoForm_le (by omega)
          (ExtForm.restrictStrictMono hyStrict (L i₀))
          (ExtForm.restrictStrictMono hyStrict (R i₀))
          (ExtForm.restrictStrictMono_isHomog hyStrict (hL i₀))
          (ExtForm.restrictStrictMono_isHomog hyStrict (hR i₀))
      have hle : Module.finrank K ↥(LinearMap.range (mulQ i₀) ⊔ ⨆ i ∈ I, LinearMap.range (mulQ i)) ≤
          Module.finrank K (LinearMap.range (mulQ i₀)) +
            Module.finrank K ↥(⨆ i ∈ I, LinearMap.range (mulQ i)) := by omega
      have hmul_succ : (I.card + 1) * (b - 2) = (b - 2) + I.card * (b - 2) := by ring
      omega
  have hfin_sup : Module.finrank K (↥(⨆ i : Fin q₁, LinearMap.range (mulQ i))) ≤ q₁ * (b - 2) := by
    have hEq : (⨆ i : Fin q₁, LinearMap.range (mulQ i)) =
        ⨆ i ∈ (Finset.univ : Finset (Fin q₁)), LinearMap.range (mulQ i) := by simp
    rw [hEq]
    simpa using hsup_le Finset.univ
  have ha_le : a ≤ q₁ * (b - 2) := by
    have hmono := Submodule.finrank_mono hrange_le
    rw [hrank_Φ] at hmono
    exact le_trans hmono hfin_sup
  -- Multiply by `6`: `6 * b.choose 3 = b * (b - 1) * (b - 2)` and cancel `b - 2 ≥ 1`!
  have hchoose3 : 6 * b.choose 3 = b * (b - 1) * (b - 2) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose b 3
    have h3 : Nat.factorial 3 = 6 := by norm_num
    rw [h3] at hdesc
    have hdf : b.descFactorial 3 = b * (b - 1) * (b - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    linarith
  have hmul_b2 : b * (b - 1) * (b - 2) ≤ (6 * q₁) * (b - 2) := by
    rw [← hchoose3]
    calc 6 * b.choose 3 ≤ 6 * (q₁ * (b - 2)) := Nat.mul_le_mul_left 6 ha_le
      _ = (6 * q₁) * (b - 2) := by ring
  have hmain : b * (b - 1) ≤ 6 * q₁ := Nat.le_of_mul_le_mul_right hmul_b2 (by omega)
  exact ⟨hmain, by omega⟩

end OverEveryFieldNTwoThirds

/-! ### Section 2.3: Theorem 2.3 — Over-Every-Field Unbalanced 4-Partite `q_2 ≥ k^2 / (4k - 2) = Ω(√n)` -/

section OverEveryFieldSqrtN

/-- Exact 6-term expansion of `(A * B).coeff {x₁, x₂, x₃, x₄}` for homogeneous 2-forms `A, B`
over ANY commutative ring `K` whenever `x₁ < x₂ < x₃ < x₄`! -/
private lemma extForm_mul_twoForm_quad_coeff {K : Type*} [CommRing K] {n : ℕ}
    {A B : ExtForm n K} (hA : ExtForm.IsHomog 2 A) (_hB : ExtForm.IsHomog 2 B)
    {x₁ x₂ x₃ x₄ : Fin n} (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) :
    (A * B).coeff {x₁, x₂, x₃, x₄} =
      A.coeff {x₁, x₂} * B.coeff {x₃, x₄} + B.coeff {x₁, x₂} * A.coeff {x₃, x₄} -
      A.coeff {x₁, x₃} * B.coeff {x₂, x₄} - B.coeff {x₁, x₃} * A.coeff {x₂, x₄} +
      A.coeff {x₁, x₄} * B.coeff {x₂, x₃} + B.coeff {x₁, x₄} * A.coeff {x₂, x₃} := by
  have h13 : x₁ < x₃ := lt_trans h12 h23
  have h14 : x₁ < x₄ := lt_trans h13 h34
  have h24 : x₂ < x₄ := lt_trans h23 h34
  let S : Finset (Fin n) := {x₁, x₂, x₃, x₄}
  rw [ExtForm.mul_coeff]
  -- Restrict sum from `S.powerset` to `S.powersetCard 2`!
  have hsub : S.powersetCard 2 ⊆ S.powerset := fun T hT =>
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
  rw [← Finset.sum_subset hsub]
  · -- Enumerate the 6 pairs of `S.powersetCard 2` explicitly!
    have h6 : S.powersetCard 2 = {{x₁, x₂}, {x₃, x₄}, {x₁, x₃}, {x₂, x₄}, {x₁, x₄}, {x₂, x₃}} := by
      ext T
      simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hTS, hT2⟩
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hT2
        have hu : u ∈ S := hTS (Finset.mem_insert_self _ _)
        have hv : v ∈ S := hTS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        all_goals
          first
          | exact absurd rfl huv
          | (simp only [Finset.pair_comm]; tauto)
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        all_goals
          refine ⟨fun z hz => by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto,
            Finset.card_pair (by omega)⟩
    have hne_pair : ∀ u₁ u₂ v₁ v₂ : Fin n, u₁ < u₂ → v₁ < v₂ → (u₁ ≠ v₁ ∨ u₂ ≠ v₂) →
        ({u₁, u₂} : Finset (Fin n)) ≠ {v₁, v₂} := fun u₁ u₂ v₁ v₂ hu hv hne hEq => by
      have hm1 : u₁ ∈ ({v₁, v₂} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self _ _
      have hm2 : u₂ ∈ ({v₁, v₂} : Finset (Fin n)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      omega
    have hdisj_pairs :
        ({x₁, x₂} : Finset (Fin n)) ∉ ({{x₃, x₄}, {x₁, x₃}, {x₂, x₄}, {x₁, x₄}, {x₂, x₃}} : Finset (Finset (Fin n))) ∧
        ({x₃, x₄} : Finset (Fin n)) ∉ ({{x₁, x₃}, {x₂, x₄}, {x₁, x₄}, {x₂, x₃}} : Finset (Finset (Fin n))) ∧
        ({x₁, x₃} : Finset (Fin n)) ∉ ({{x₂, x₄}, {x₁, x₄}, {x₂, x₃}} : Finset (Finset (Fin n))) ∧
        ({x₂, x₄} : Finset (Fin n)) ∉ ({{x₁, x₄}, {x₂, x₃}} : Finset (Finset (Fin n))) ∧
        ({x₁, x₄} : Finset (Fin n)) ∉ ({{x₂, x₃}} : Finset (Finset (Fin n))) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pair _ _ _ _ h12 h34 (Or.inl (ne_of_lt h13)),
          hne_pair _ _ _ _ h12 h13 (Or.inr (ne_of_lt h23)),
          hne_pair _ _ _ _ h12 h24 (Or.inl (ne_of_lt h12)),
          hne_pair _ _ _ _ h12 h14 (Or.inr (ne_of_lt h24)),
          hne_pair _ _ _ _ h12 h23 (Or.inl (ne_of_lt h12))⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pair _ _ _ _ h34 h13 (Or.inl (ne_of_gt h13)),
          hne_pair _ _ _ _ h34 h24 (Or.inl (ne_of_gt h23)),
          hne_pair _ _ _ _ h34 h14 (Or.inl (ne_of_gt h13)),
          hne_pair _ _ _ _ h34 h23 (Or.inl (ne_of_gt h23))⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pair _ _ _ _ h13 h24 (Or.inl (ne_of_lt h12)),
          hne_pair _ _ _ _ h13 h14 (Or.inr (ne_of_lt h34)),
          hne_pair _ _ _ _ h13 h23 (Or.inl (ne_of_lt h12))⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pair _ _ _ _ h24 h14 (Or.inl (ne_of_gt h12)),
          hne_pair _ _ _ _ h24 h23 (Or.inr (ne_of_gt h34))⟩
      · simp only [Finset.mem_singleton]
        exact hne_pair _ _ _ _ h14 h23 (Or.inl (ne_of_lt h12))
    rcases hdisj_pairs with ⟨hd1, hd2, hd3, hd4, hd5⟩
    rw [h6, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
      Finset.sum_insert hd4, Finset.sum_insert hd5, Finset.sum_singleton]
    have hs1 : S \ {x₁, x₂} = {x₃, x₄} := by
      ext z; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
    have hs2 : S \ {x₃, x₄} = {x₁, x₂} := by
      ext z; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
    have hs3 : S \ {x₁, x₃} = {x₂, x₄} := by
      ext z; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
    have hs4 : S \ {x₂, x₄} = {x₁, x₃} := by
      ext z; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
    have hs5 : S \ {x₁, x₄} = {x₂, x₃} := by
      ext z; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
    have hs6 : S \ {x₂, x₃} = {x₁, x₄} := by
      ext z; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    have hinv_pair : ∀ a b c d : Fin n, a ≠ b → c ≠ d →
        invCount {a, b} {c, d} =
          invCount {a} {c} + invCount {a} {d} + invCount {b} {c} + invCount {b} {d} := fun a b c d hab hcd => by
      have h1 : ({a, b} : Finset (Fin n)) = {a} ∪ {b} := rfl
      have h2 : ({c, d} : Finset (Fin n)) = {c} ∪ {d} := rfl
      rw [h1, h2, invCount_union_left (Finset.disjoint_singleton.mpr hab),
        invCount_union_right {a} (Finset.disjoint_singleton.mpr hcd),
        invCount_union_right {b} (Finset.disjoint_singleton.mpr hcd)]
      omega
    have hc1 : invCount {x₁, x₂} {x₃, x₄} = 0 := by
      rw [hinv_pair _ _ _ _ (ne_of_lt h12) (ne_of_lt h34),
        (invCount_singleton_lt h13).1, (invCount_singleton_lt h14).1,
        (invCount_singleton_lt h23).1, (invCount_singleton_lt h24).1]
    have hc2 : invCount {x₃, x₄} {x₁, x₂} = 4 := by
      rw [hinv_pair _ _ _ _ (ne_of_lt h34) (ne_of_lt h12),
        (invCount_singleton_lt h13).2, (invCount_singleton_lt h23).2,
        (invCount_singleton_lt h14).2, (invCount_singleton_lt h24).2]
    have hc3 : invCount {x₁, x₃} {x₂, x₄} = 1 := by
      rw [hinv_pair _ _ _ _ (ne_of_lt h13) (ne_of_lt h24),
        (invCount_singleton_lt h12).1, (invCount_singleton_lt h14).1,
        (invCount_singleton_lt h23).2, (invCount_singleton_lt h34).1]
    have hc4 : invCount {x₂, x₄} {x₁, x₃} = 3 := by
      rw [hinv_pair _ _ _ _ (ne_of_lt h24) (ne_of_lt h13),
        (invCount_singleton_lt h12).2, (invCount_singleton_lt h23).1,
        (invCount_singleton_lt h14).2, (invCount_singleton_lt h34).2]
    have hc5 : invCount {x₁, x₄} {x₂, x₃} = 2 := by
      rw [hinv_pair _ _ _ _ (ne_of_lt h14) (ne_of_lt h23),
        (invCount_singleton_lt h12).1, (invCount_singleton_lt h13).1,
        (invCount_singleton_lt h24).2, (invCount_singleton_lt h34).2]
    have hc6 : invCount {x₂, x₃} {x₁, x₄} = 2 := by
      rw [hinv_pair _ _ _ _ (ne_of_lt h23) (ne_of_lt h14),
        (invCount_singleton_lt h12).2, (invCount_singleton_lt h24).1,
        (invCount_singleton_lt h13).2, (invCount_singleton_lt h34).1]
    have hws : ∀ T U : Finset (Fin n), ∀ m : ℕ, invCount T U = m →
        (wedgeSign T U : K) = ((-1 : ℤ) ^ m : ℤ) := fun T U m hm => by unfold wedgeSign; rw [hm]
    rw [hws _ _ 0 hc1, hws _ _ 4 hc2, hws _ _ 1 hc3, hws _ _ 3 hc4, hws _ _ 2 hc5, hws _ _ 2 hc6]
    norm_num; ring
  · intro T hT hnot
    have hT2 : T.card ≠ 2 := fun h2 =>
      hnot (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hT, h2⟩)
    rw [hA T hT2, mul_zero, zero_mul]

/-- Exact dimension bound on the cross-term subspace `U_cross := (⊤ ⊗ S₄) + (S₃ ⊗ ⊤)` inside
`Fin k × Fin k → K` over ANY field `K`: if `dim S₃ ≤ 2` and `dim S₄ ≤ 2` (`2 ≤ k`), then
`finrank U_cross ≤ 4 * k - 4`! Proved cleanly via a surjective projection `Ψ` onto
`(Fin (k - d₃) × Fin (k - d₄) → K)` without tensor-product boilerplate. -/
private lemma finrank_cross_subspace_le {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (a₃ b₃ a₄ b₄ : Fin k → K) :
    let U : Submodule K (Fin k × Fin k → K) :=
      Submodule.span K (
        {M | ∃ v : Fin k → K, M = fun q => v q.1 * b₄ q.2} ∪
        {M | ∃ v : Fin k → K, M = fun q => v q.1 * a₄ q.2} ∪
        {M | ∃ w : Fin k → K, M = fun q => b₃ q.1 * w q.2} ∪
        {M | ∃ w : Fin k → K, M = fun q => a₃ q.1 * w q.2})
    Module.finrank K U ≤ 4 * k - 4 := by
  classical
  intro U
  let s₃ : Finset (Fin k → K) := {a₃, b₃}
  let s₄ : Finset (Fin k → K) := {a₄, b₄}
  let S₃ : Submodule K (Fin k → K) := Submodule.span K (s₃ : Set (Fin k → K))
  let S₄ : Submodule K (Fin k → K) := Submodule.span K (s₄ : Set (Fin k → K))
  set d₃ : ℕ := Module.finrank K S₃
  set d₄ : ℕ := Module.finrank K S₄
  have hd₃_le2 : d₃ ≤ 2 := by
    have h1 := finrank_span_le_card (R := K) (s₃ : Set (Fin k → K))
    have hto : (s₃ : Set (Fin k → K)).toFinset = s₃ := by ext; simp
    rw [hto] at h1
    exact le_trans h1 Finset.card_le_two
  have hd₄_le2 : d₄ ≤ 2 := by
    have h1 := finrank_span_le_card (R := K) (s₄ : Set (Fin k → K))
    have hto : (s₄ : Set (Fin k → K)).toFinset = s₄ := by ext; simp
    rw [hto] at h1
    exact le_trans h1 Finset.card_le_two
  have hd₃_lek : d₃ ≤ k := by
    have := Submodule.finrank_le S₃; rwa [Module.finrank_fin_fun] at this
  have hd₄_lek : d₄ ≤ k := by
    have := Submodule.finrank_le S₄; rwa [Module.finrank_fin_fun] at this
  -- Build surjective quotient projections `P₃ : (Fin k → K) →ₗ[K] (Fin (k - d₃) → K)` with `ker P₃ = S₃`,
  -- and `P₄ : (Fin k → K) →ₗ[K] (Fin (k - d₄) → K)` with `ker P₄ = S₄`!
  have hq₃ : Module.finrank K ((Fin k → K) ⧸ S₃) = Module.finrank K (Fin (k - d₃) → K) := by
    have h := Submodule.finrank_quotient_add_finrank S₃
    rw [Module.finrank_fin_fun] at h; rw [Module.finrank_fin_fun]; dsimp only [d₃]; omega
  have hq₄ : Module.finrank K ((Fin k → K) ⧸ S₄) = Module.finrank K (Fin (k - d₄) → K) := by
    have h := Submodule.finrank_quotient_add_finrank S₄
    rw [Module.finrank_fin_fun] at h; rw [Module.finrank_fin_fun]; dsimp only [d₄]; omega
  let P₃ : (Fin k → K) →ₗ[K] (Fin (k - d₃) → K) :=
    (LinearEquiv.ofFinrankEq _ _ hq₃).toLinearMap.comp S₃.mkQ
  let P₄ : (Fin k → K) →ₗ[K] (Fin (k - d₄) → K) :=
    (LinearEquiv.ofFinrankEq _ _ hq₄).toLinearMap.comp S₄.mkQ
  have hP₃_surj : Function.Surjective P₃ :=
    (LinearEquiv.ofFinrankEq _ _ hq₃).surjective.comp (Submodule.mkQ_surjective S₃)
  have hP₄_surj : Function.Surjective P₄ :=
    (LinearEquiv.ofFinrankEq _ _ hq₄).surjective.comp (Submodule.mkQ_surjective S₄)
  have hP₃_ker : ∀ v ∈ S₃, P₃ v = 0 := fun v hv => by
    simp only [P₃, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S₃).mpr hv, map_zero]
  have hP₄_ker : ∀ w ∈ S₄, P₄ w = 0 := fun w hw => by
    simp only [P₄, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S₄).mpr hw, map_zero]
  -- Bilinear tensor-product projection `Ψ : (Fin k × Fin k → K) →ₗ[K] (Fin (k - d₃) × Fin (k - d₄) → K)`!
  let Ψ : (Fin k × Fin k → K) →ₗ[K] (Fin (k - d₃) × Fin (k - d₄) → K) :=
    { toFun := fun M rs =>
        ∑ i : Fin k, ∑ j : Fin k, P₃ (Pi.single i 1) rs.1 * P₄ (Pi.single j 1) rs.2 * M (i, j)
      map_add' := fun M₁ M₂ => by
        funext rs; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        funext rs; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  -- Action of `Ψ` on rank-1 matrices `v ⊗ w`: `Ψ (v ⊗ w) (r, s) = P₃ v r * P₄ w s`!
  have hΨ_outer : ∀ (v w : Fin k → K) (rs : Fin (k - d₃) × Fin (k - d₄)),
      Ψ (fun q => v q.1 * w q.2) rs = P₃ v rs.1 * P₄ w rs.2 := fun v w rs => by
    have hv : v = ∑ i : Fin k, v i • (Pi.single i (1 : K) : Fin k → K) := by
      funext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single t]; · simp
      · intro i _ hit; simp [Pi.single_eq_of_ne (Ne.symm hit)]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hw : w = ∑ j : Fin k, w j • (Pi.single j (1 : K) : Fin k → K) := by
      funext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single t]; · simp
      · intro j _ hjt; simp [Pi.single_eq_of_ne (Ne.symm hjt)]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hP3v : P₃ v rs.1 = ∑ i : Fin k, v i * P₃ (Pi.single i 1) rs.1 := by
      conv_lhs => rw [hv]
      rw [map_sum]; simp [Finset.sum_apply, map_smul, smul_eq_mul]
    have hP4w : P₄ w rs.2 = ∑ j : Fin k, w j * P₄ (Pi.single j 1) rs.2 := by
      conv_lhs => rw [hw]
      rw [map_sum]; simp [Finset.sum_apply, map_smul, smul_eq_mul]
    rw [hP3v, hP4w, Finset.sum_mul]
    change ∑ i : Fin k, ∑ j : Fin k, P₃ (Pi.single i 1) rs.1 * P₄ (Pi.single j 1) rs.2 * (v i * w j) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- (1) `U ≤ LinearMap.ker Ψ`!
  have hU_le_ker : U ≤ LinearMap.ker Ψ := by
    rw [Submodule.span_le]
    rintro M (((⟨v, rfl⟩ | ⟨v, rfl⟩) | ⟨w, rfl⟩) | ⟨w, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]; funext rs
      rw [hΨ_outer, hP₄_ker b₄ (Submodule.subset_span (by simp [s₄])), Pi.zero_apply, mul_zero]; rfl
    · rw [SetLike.mem_coe, LinearMap.mem_ker]; funext rs
      rw [hΨ_outer, hP₄_ker a₄ (Submodule.subset_span (by simp [s₄])), Pi.zero_apply, mul_zero]; rfl
    · rw [SetLike.mem_coe, LinearMap.mem_ker]; funext rs
      rw [hΨ_outer, hP₃_ker b₃ (Submodule.subset_span (by simp [s₃])), Pi.zero_apply, zero_mul]; rfl
    · rw [SetLike.mem_coe, LinearMap.mem_ker]; funext rs
      rw [hΨ_outer, hP₃_ker a₃ (Submodule.subset_span (by simp [s₃])), Pi.zero_apply, zero_mul]; rfl
  -- (2) `Ψ` is surjective!
  have hΨ_surj : Function.Surjective Ψ := by
    have hpre3 : ∀ r : Fin (k - d₃), ∃ v : Fin k → K, P₃ v = Pi.single r 1 := fun r => hP₃_surj _
    have hpre4 : ∀ s : Fin (k - d₄), ∃ w : Fin k → K, P₄ w = Pi.single s 1 := fun s => hP₄_surj _
    choose vr hvr using hpre3
    choose ws hws using hpre4
    intro Y
    refine ⟨∑ rs : Fin (k - d₃) × Fin (k - d₄), Y rs • (fun q => vr rs.1 q.1 * ws rs.2 q.2), ?_⟩
    rw [map_sum]
    funext rs₀
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hΨ_outer, hvr, hws]
    rw [Finset.sum_eq_single rs₀]
    · simp
    · intro rs _ hne
      by_cases h1 : rs₀.1 = rs.1
      · have h2 : rs₀.2 ≠ rs.2 := fun h2 => hne (Prod.ext h1.symm h2.symm)
        simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1]
    · intro h; exact absurd (Finset.mem_univ rs₀) h
  -- (3) Rank-nullity on `Ψ` gives `finrank (ker Ψ) = k^2 - (k - d₃)(k - d₄) ≤ 4k - 4`!
  have hker_dim : Module.finrank K (LinearMap.ker Ψ) + (k - d₃) * (k - d₄) = k * k := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, Module.finrank_pi, Module.finrank_pi] at hrk
    simp only [Fintype.card_prod, Fintype.card_fin] at hrk
    omega
  have hker_le : Module.finrank K (LinearMap.ker Ψ) ≤ 4 * k - 4 := by
    -- Algebraic identity: `(4k - 4) - (k*d₃ + k*d₄ - d₃*d₄) = (2 - d₃)(k - d₄) + (2 - d₄)(k - 2) ≥ 0`!
    zify [hd₃_lek, hd₄_lek, show 4 ≤ 4 * k by omega] at hker_dim ⊢
    have h1 : (0 : ℤ) ≤ (2 - (d₃ : ℤ)) * ((k : ℤ) - (d₄ : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have h2 : (0 : ℤ) ≤ (2 - (d₄ : ℤ)) * ((k : ℤ) - 2) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hker_dim, h1, h2]
  exact le_trans (Submodule.finrank_mono hU_le_ker) hker_le

/-- **Theorem 2.3 (`unbalanced_four_partite_flattening_sqrt_n_every_field` — Wave 9 Agent 1 Theorem 3B.1):**
Over **EVERY field `K`** (char 0, char `p`, AND `F2`!), for EVERY `k ≥ 1`, on the unbalanced
4-partite split `(k^2, 1, k, k)` (`n = (k + 1)^2`), the `(12 | 34)`-flattening `F_{12|34}` obeys:
1. **Exact per-gate rank cap:** For EVERY pair of homogeneous 2-forms `A, B : ExtForm ((k+1)^2) K`,
   `Module.finrank K (LinearMap.range (F_{12|34} (A * B))) ≤ 4 * k - 2`.
2. **Explicit `Ω(√n)` Layer-2 lower bound:** For the explicit 4-form
   `ω_{T₄} = ∑_{i, j < k} e_{x^{(1)}_{i, j}} ∧ e_y ∧ e_{x^{(3)}_i} ∧ e_{x^{(4)}_j}`,
   EVERY decomposition `ω_{T₄} = ∑_{j=1}^{q₂} A_j ∧ B_j` satisfies:
     `k * k ≤ (4 * k - 2) * q₂`
   (i.e. `q₂ ≥ R_{2,2}^∧(ω_{T₄}) ≥ k^2 / (4k - 2) = (1/4) √n - O(1)` over EVERY field!). -/
theorem unbalanced_four_partite_flattening_sqrt_n_every_field {K : Type*} [Field K]
    {k : ℕ} (hk : 1 ≤ k) :
    let n := (k + 1) ^ 2
    ∃ (F12_34 : ExtForm n K →ₗ[K] ((Fin k × Fin k → K) →ₗ[K] (Fin k × Fin k → K)))
      (ω_T4 : ExtForm n K),
      ExtForm.IsHomog 4 ω_T4 ∧
      (∀ (A B : ExtForm n K), ExtForm.IsHomog 2 A → ExtForm.IsHomog 2 B →
        Module.finrank K (LinearMap.range (F12_34 (A * B))) ≤ 4 * k - 2) ∧
      (∀ (q₂ : ℕ) (A B : Fin q₂ → ExtForm n K),
        (∀ j, ExtForm.IsHomog 2 (A j)) → (∀ j, ExtForm.IsHomog 2 (B j)) →
        (∑ j : Fin q₂, A j * B j) = ω_T4 →
        k * k ≤ (4 * k - 2) * q₂) := by
  classical
  intro n
  have hn_eq : n = k * k + 1 + k + k := by dsimp only [n]; ring
  let p1 : Fin k × Fin k → Fin n := fun p =>
    ⟨p.1.val * k + p.2.val, by
      have h1 : p.1.val * k + p.2.val < k * k := by nlinarith [p.1.isLt, p.2.isLt]
      omega⟩
  let p2 : Fin n := ⟨k * k, by omega⟩
  let p3 : Fin k → Fin n := fun i => ⟨k * k + 1 + i.val, by have := i.isLt; omega⟩
  let p4 : Fin k → Fin n := fun j => ⟨k * k + 1 + k + j.val, by have := j.isLt; omega⟩
  have hp_ord : ∀ (p q : Fin k × Fin k), p1 p < p2 ∧ p2 < p3 q.1 ∧ p3 q.1 < p4 q.2 := fun p q => by
    refine ⟨?_, ?_, ?_⟩
    · change p.1.val * k + p.2.val < k * k; nlinarith [p.1.isLt, p.2.isLt]
    · change k * k < k * k + 1 + q.1.val; omega
    · change k * k + 1 + q.1.val < k * k + 1 + k + q.2.val; have := q.1.isLt; omega
  have hp1_inj : Function.Injective p1 := fun a b hEq => by
    have hv : a.1.val * k + a.2.val = b.1.val * k + b.2.val := congrArg Fin.val hEq
    have h1 : a.1.val = b.1.val := by nlinarith [a.2.isLt, b.2.isLt]
    have h2 : a.2.val = b.2.val := by nlinarith
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  let F12_34 : ExtForm n K →ₗ[K] ((Fin k × Fin k → K) →ₗ[K] (Fin k × Fin k → K)) :=
    { toFun := fun ω =>
        { toFun := fun v q => ∑ p : Fin k × Fin k, v p * ω.coeff {p1 p, p2, p3 q.1, p4 q.2}
          map_add' := fun u v => by funext q; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by funext q; simp [Finset.mul_sum, mul_assoc] }
      map_add' := fun ω₁ ω₂ => by
        refine LinearMap.ext fun v => ?_; funext q
        simp [ExtForm.add_coeff, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ω => by
        refine LinearMap.ext fun v => ?_; funext q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, ExtForm.smul_coeff, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring }
  let ω_T4 : ExtForm n K := ∑ p : Fin k × Fin k, ExtForm.eSet {p1 p, p2, p3 p.1, p4 p.2}
  have hω_homog : ExtForm.IsHomog 4 ω_T4 := by
    refine ExtForm.isHomog_sum fun p _ => ?_
    rcases hp_ord p p with ⟨h12, h23, h34⟩
    have hcard : ({p1 p, p2, p3 p.1, p4 p.2} : Finset (Fin n)).card = 4 := by
      have h1 : p1 p ∉ ({p2, p3 p.1, p4 p.2} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
      have h2 : p2 ∉ ({p3 p.1, p4 p.2} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
      have h3 : p3 p.1 ∉ ({p4 p.2} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]; omega
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_singleton]
    rw [← hcard]
    exact ExtForm.isHomog_eSet _
  -- Part 1: Exact per-gate rank cap `≤ 4 * k - 2`!
  have hgate_cap : ∀ (A B : ExtForm n K), ExtForm.IsHomog 2 A → ExtForm.IsHomog 2 B →
      Module.finrank K (LinearMap.range (F12_34 (A * B))) ≤ 4 * k - 2 := fun A B hA hB => by
    by_cases hk1 : k = 1
    · subst hk1
      have hle : Module.finrank K (LinearMap.range (F12_34 (A * B))) ≤
          Module.finrank K (Fin 1 × Fin 1 → K) := Submodule.finrank_le _
      rw [Module.finrank_pi] at hle; simp at hle; omega
    · have hk2 : 2 ≤ k := by omega
      let A₃₄ : Fin k × Fin k → K := fun q => A.coeff {p3 q.1, p4 q.2}
      let B₃₄ : Fin k × Fin k → K := fun q => B.coeff {p3 q.1, p4 q.2}
      let a₃ : Fin k → K := fun i => A.coeff {p2, p3 i}
      let b₃ : Fin k → K := fun i => B.coeff {p2, p3 i}
      let a₄ : Fin k → K := fun j => A.coeff {p2, p4 j}
      let b₄ : Fin k → K := fun j => B.coeff {p2, p4 j}
      let s₂ : Finset (Fin k × Fin k → K) := {A₃₄, B₃₄}
      let U₂ : Submodule K (Fin k × Fin k → K) := Submodule.span K (s₂ : Set (Fin k × Fin k → K))
      let U_cr : Submodule K (Fin k × Fin k → K) :=
        Submodule.span K (
          {M | ∃ v : Fin k → K, M = fun q => v q.1 * b₄ q.2} ∪
          {M | ∃ v : Fin k → K, M = fun q => v q.1 * a₄ q.2} ∪
          {M | ∃ w : Fin k → K, M = fun q => b₃ q.1 * w q.2} ∪
          {M | ∃ w : Fin k → K, M = fun q => a₃ q.1 * w q.2})
      have hrange_sub : LinearMap.range (F12_34 (A * B)) ≤ U₂ ⊔ U_cr := by
        rintro _ ⟨v, rfl⟩
        have hvec : F12_34 (A * B) v =
            (∑ p : Fin k × Fin k, v p * A.coeff {p1 p, p2}) • B₃₄ +
            (∑ p : Fin k × Fin k, v p * B.coeff {p1 p, p2}) • A₃₄ +
            (fun q => (∑ p : Fin k × Fin k, -(v p * A.coeff {p1 p, p3 q.1})) * b₄ q.2) +
            (fun q => (∑ p : Fin k × Fin k, -(v p * B.coeff {p1 p, p3 q.1})) * a₄ q.2) +
            (fun q => b₃ q.1 * (∑ p : Fin k × Fin k, v p * A.coeff {p1 p, p4 q.2})) +
            (fun q => a₃ q.1 * (∑ p : Fin k × Fin k, v p * B.coeff {p1 p, p4 q.2})) := by
          funext q
          change ∑ p : Fin k × Fin k, v p * (A * B).coeff {p1 p, p2, p3 q.1, p4 q.2} = _
          have hexp : ∀ p : Fin k × Fin k,
              v p * (A * B).coeff {p1 p, p2, p3 q.1, p4 q.2} =
              (v p * A.coeff {p1 p, p2}) * B₃₄ q + (v p * B.coeff {p1 p, p2}) * A₃₄ q +
              (-(v p * A.coeff {p1 p, p3 q.1})) * b₄ q.2 + (-(v p * B.coeff {p1 p, p3 q.1})) * a₄ q.2 +
              b₃ q.1 * (v p * A.coeff {p1 p, p4 q.2}) + a₃ q.1 * (v p * B.coeff {p1 p, p4 q.2}) := fun p => by
            rcases hp_ord p q with ⟨h12, h23, h34⟩
            rw [extForm_mul_twoForm_quad_coeff hA hB h12 h23 h34]
            dsimp only [A₃₄, B₃₄, a₃, b₃, a₄, b₄]; ring
          simp_rw [hexp, Finset.sum_add_distrib]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [hvec]
        have h1 : (∑ p : Fin k × Fin k, v p * A.coeff {p1 p, p2}) • B₃₄ ∈ U₂ ⊔ U_cr :=
          Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s₂])))
        have h2 : (∑ p : Fin k × Fin k, v p * B.coeff {p1 p, p2}) • A₃₄ ∈ U₂ ⊔ U_cr :=
          Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s₂])))
        have h3 : (fun q => (∑ p : Fin k × Fin k, -(v p * A.coeff {p1 p, p3 q.1})) * b₄ q.2) ∈ U₂ ⊔ U_cr :=
          Submodule.mem_sup_right (Submodule.subset_span (Or.inl (Or.inl (Or.inl
            ⟨fun i => ∑ p : Fin k × Fin k, -(v p * A.coeff {p1 p, p3 i}), rfl⟩))))
        have h4 : (fun q => (∑ p : Fin k × Fin k, -(v p * B.coeff {p1 p, p3 q.1})) * a₄ q.2) ∈ U₂ ⊔ U_cr :=
          Submodule.mem_sup_right (Submodule.subset_span (Or.inl (Or.inl (Or.inr
            ⟨fun i => ∑ p : Fin k × Fin k, -(v p * B.coeff {p1 p, p3 i}), rfl⟩))))
        have h5 : (fun q => b₃ q.1 * (∑ p : Fin k × Fin k, v p * A.coeff {p1 p, p4 q.2})) ∈ U₂ ⊔ U_cr :=
          Submodule.mem_sup_right (Submodule.subset_span (Or.inl (Or.inr
            ⟨fun j => ∑ p : Fin k × Fin k, v p * A.coeff {p1 p, p4 j}, rfl⟩)))
        have h6 : (fun q => a₃ q.1 * (∑ p : Fin k × Fin k, v p * B.coeff {p1 p, p4 q.2})) ∈ U₂ ⊔ U_cr :=
          Submodule.mem_sup_right (Submodule.subset_span (Or.inr
            ⟨fun j => ∑ p : Fin k × Fin k, v p * B.coeff {p1 p, p4 j}, rfl⟩))
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3) h4) h5) h6
      have hU2_le : Module.finrank K U₂ ≤ 2 := by
        have h1 := finrank_span_le_card (R := K) (s₂ : Set (Fin k × Fin k → K))
        have hto : (s₂ : Set (Fin k × Fin k → K)).toFinset = s₂ := by ext; simp
        rw [hto] at h1
        exact le_trans h1 Finset.card_le_two
      have hUcr_le : Module.finrank K U_cr ≤ 4 * k - 4 := finrank_cross_subspace_le hk2 a₃ b₃ a₄ b₄
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq U₂ U_cr
      have hmono := Submodule.finrank_mono hrange_sub
      omega
  -- Part 2: `F12_34 ω_T4 = id` (rank `k^2`), so `k * k ≤ (4 * k - 2) * q₂`!
  have hF_id : F12_34 ω_T4 = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    funext q
    change ∑ p : Fin k × Fin k, v p * ω_T4.coeff {p1 p, p2, p3 q.1, p4 q.2} = v q
    rw [Finset.sum_eq_single q]
    · have hcoeff : ω_T4.coeff {p1 q, p2, p3 q.1, p4 q.2} = 1 := by
        dsimp only [ω_T4]
        rw [ExtForm.sum_coeff, Finset.sum_eq_single q]
        · simp
        · intro p' _ hp'
          simp only [ExtForm.eSet_coeff]
          refine if_neg fun hEq => hp' ?_
          have hmem : p1 p' ∈ ({p1 q, p2, p3 q.1, p4 q.2} : Finset (Fin n)) :=
            hEq.symm ▸ Finset.mem_insert_self _ _
          rcases hp_ord p' q with ⟨h12', h23', h34'⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h
          · exact hp1_inj h
          · omega
          · omega
          · omega
        · intro h; exact absurd (Finset.mem_univ q) h
      rw [hcoeff, mul_one]
    · intro p _ hpq
      have hcoeff0 : ω_T4.coeff {p1 p, p2, p3 q.1, p4 q.2} = 0 := by
        dsimp only [ω_T4]
        rw [ExtForm.sum_coeff]
        refine Finset.sum_eq_zero fun p' _ => ?_
        simp only [ExtForm.eSet_coeff]
        refine if_neg fun hEq => hpq ?_
        -- Matching `p1` forces `p = p'`, and matching `p3, p4` forces `p' = q`!
        have hm1 : p1 p ∈ ({p1 p', p2, p3 p'.1, p4 p'.2} : Finset (Fin n)) :=
          hEq ▸ Finset.mem_insert_self _ _
        rcases hp_ord p p' with ⟨h12, h23, h34⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
        have hpp' : p = p' := by
          rcases hm1 with h | h | h | h
          · exact hp1_inj h
          · omega
          · omega
          · omega
        subst hpp'
        have hm3 : p3 q.1 ∈ ({p1 p, p2, p3 p.1, p4 p.2} : Finset (Fin n)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hm4 : p4 q.2 ∈ ({p1 p, p2, p3 p.1, p4 p.2} : Finset (Fin n)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm3 hm4
        have hq1 : p.1 = q.1 := by
          rcases hm3 with h | h | h | h
          · have hv := congrArg Fin.val h; dsimp only [p1, p3] at hv; nlinarith [p.1.isLt, p.2.isLt]
          · have hv := congrArg Fin.val h; dsimp only [p2, p3] at hv; omega
          · exact (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [p3] at hv; omega)).symm
          · have hv := congrArg Fin.val h; dsimp only [p3, p4] at hv; have := q.1.isLt; omega
        have hq2 : p.2 = q.2 := by
          rcases hm4 with h | h | h | h
          · have hv := congrArg Fin.val h; dsimp only [p1, p4] at hv; nlinarith [p.1.isLt, p.2.isLt]
          · have hv := congrArg Fin.val h; dsimp only [p2, p4] at hv; omega
          · have hv := congrArg Fin.val h; dsimp only [p3, p4] at hv; have := p.1.isLt; omega
          · exact (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [p4] at hv; omega)).symm
        exact Prod.ext hq1 hq2
      rw [hcoeff0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  refine ⟨F12_34, ω_T4, hω_homog, hgate_cap, fun q₂ A B hA hB hrep => ?_⟩
  have hsup_range : LinearMap.range (F12_34 ω_T4) ≤ ⨆ j : Fin q₂, LinearMap.range (F12_34 (A j * B j)) := by
    rw [← hrep, map_sum]
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨v, rfl⟩
  have hsup_le : ∀ I : Finset (Fin q₂),
      Module.finrank K (↥(⨆ j ∈ I, LinearMap.range (F12_34 (A j * B j)))) ≤ I.card * (4 * k - 2) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | insert j₀ I hj₀ ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hj₀]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (F12_34 (A j₀ * B j₀))) (⨆ j ∈ I, LinearMap.range (F12_34 (A j * B j)))
      have hsingle := hgate_cap (A j₀) (B j₀) (hA j₀) (hB j₀)
      have hmul_succ : (I.card + 1) * (4 * k - 2) = (4 * k - 2) + I.card * (4 * k - 2) := by ring
      omega
  have hrank_id : Module.finrank K (LinearMap.range (F12_34 ω_T4)) = k * k := by
    rw [hF_id, LinearMap.range_id, finrank_top, Module.finrank_pi]
    simp
  have hfin_sup : Module.finrank K (↥(⨆ j : Fin q₂, LinearMap.range (F12_34 (A j * B j)))) ≤
      (4 * k - 2) * q₂ := by
    have hEq : (⨆ j : Fin q₂, LinearMap.range (F12_34 (A j * B j))) =
        ⨆ j ∈ (Finset.univ : Finset (Fin q₂)), LinearMap.range (F12_34 (A j * B j)) := by simp
    rw [hEq, mul_comm]
    simpa using hsup_le Finset.univ
  have hmono := Submodule.finrank_mono hsup_range
  rw [hrank_id] at hmono
  exact le_trans hmono hfin_sup

end OverEveryFieldSqrtN

/-! ### Section 2.4: Theorem 2.4 — Exact Quadratic-Fourier Identity & `q_2 ≥ -log_2 corr_2(C)` Bound -/

section DepthTwoQuadraticCorrelation

private lemma two_mul_f2Chi_mul (a b : F2) :
    2 * f2Chi (a * b) = ∑ α : F2, ∑ β : F2, f2Chi (α * β) * f2Chi (α * a + β * b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- **Exact Quadratic-Fourier Identity (`exact_quadratic_fourier_identity` — Wave 9 Agent 1 Theorem 4.2):**
For EVERY `q : ℕ`, EVERY `Q₀ : F2`, and EVERY `A, B : Fin q → F2`:

  `2^q * (-1)^{Q₀ + ∑_{j=1}^q A_j B_j} = ∑_{α, β ∈ F2^q} (-1)^{α · β} * (-1)^{Q₀ + α · A + β · B}`. -/
theorem exact_quadratic_fourier_identity {q : ℕ} (Q₀ : F2) (A B : Fin q → F2) :
    ((2 ^ q : ℕ) : ℤ) * f2Chi (Q₀ + ∑ j : Fin q, A j * B j) =
      ∑ α : Fin q → F2, ∑ β : Fin q → F2,
        f2Chi (∑ j : Fin q, α j * β j) *
          f2Chi (Q₀ + ∑ j : Fin q, (α j * A j + β j * B j)) := by
  have h2q : ((2 ^ q : ℕ) : ℤ) = ∏ _j : Fin q, (2 : ℤ) := by simp
  rw [h2q, f2Chi_add, f2Chi_sum, ← mul_assoc, mul_comm (∏ _j : Fin q, (2 : ℤ)) (f2Chi Q₀),
    mul_assoc, ← Finset.prod_mul_distrib]
  have hfac : ∀ j : Fin q,
      (2 : ℤ) * f2Chi (A j * B j) =
        ∑ p : F2 × F2, f2Chi (p.1 * p.2) * f2Chi (p.1 * A j + p.2 * B j) := fun j => by
    rw [two_mul_f2Chi_mul, Fintype.sum_prod_type]
  simp_rw [hfac]
  rw [Fintype.prod_sum, Finset.mul_sum]
  -- Reindex RHS from `(Fin q → F2) × (Fin q → F2)` to `Fin q → F2 × F2`!
  have hprod :
      (∑ α : Fin q → F2, ∑ β : Fin q → F2,
        f2Chi (∑ j : Fin q, α j * β j) * f2Chi (Q₀ + ∑ j : Fin q, (α j * A j + β j * B j))) =
      ∑ p : (Fin q → F2) × (Fin q → F2),
        f2Chi (∑ j : Fin q, p.1 j * p.2 j) *
          f2Chi (Q₀ + ∑ j : Fin q, (p.1 j * A j + p.2 j * B j)) :=
    (Fintype.sum_prod_type (fun p : (Fin q → F2) × (Fin q → F2) =>
      f2Chi (∑ j : Fin q, p.1 j * p.2 j) *
        f2Chi (Q₀ + ∑ j : Fin q, (p.1 j * A j + p.2 j * B j)))).symm
  let eAB : (Fin q → F2 × F2) ≃ (Fin q → F2) × (Fin q → F2) :=
    { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      invFun := fun p j => (p.1 j, p.2 j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hprod, ← eAB.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
  have h1 : (∏ j : Fin q, f2Chi ((f j).1 * (f j).2)) = f2Chi (∑ j : Fin q, (f j).1 * (f j).2) :=
    (f2Chi_sum Finset.univ (fun j => (f j).1 * (f j).2)).symm
  have h2 : (∏ j : Fin q, f2Chi ((f j).1 * A j + (f j).2 * B j)) =
      f2Chi (∑ j : Fin q, ((f j).1 * A j + (f j).2 * B j)) :=
    (f2Chi_sum Finset.univ (fun j => (f j).1 * A j + (f j).2 * B j)).symm
  rw [h1, h2, ← mul_assoc, mul_comm (f2Chi Q₀), mul_assoc, ← f2Chi_add]
  rfl

/-- **Theorem 2.4 (`depth2_quadratic_correlation_bound` — Wave 9 Agent 1 Theorem 4.2):**
For EVERY finite-dimensional `𝔽₂`-vector space `K` and EVERY depth-2 `AndXorCircuit K s`
(`HasDepthAtMost C 2`) with `q₂ := C.depthTwoGates.card` Layer-2 AND gates (and **ARBITRARY** `q₁`!),
there exists a degree-`≤ 2` quadratic Boolean polynomial `Q : K → F2` (`IsSumOfAffineProducts 2 Q`)
whose signed correlation with `C.eval` obeys:

  `2 ^ (dim K) ≤ 2 ^ q₂ * |∑_{x ∈ K} (-1)^{C(x) + Q(x)}|`

(i.e. `q₂ ≥ -log₂ corr₂(C)` — proved in one clean pass from `exact_quadratic_fourier_identity`!). -/
theorem depth2_quadratic_correlation_bound {K : Type*} [AddCommGroup K] [Module F2 K]
    [Fintype K] [FiniteDimensional F2 K] {s : ℕ}
    (C : AndXorCircuit K s) (hdepth : HasDepthAtMost C 2) :
    ∃ Q : K → F2,
      IsSumOfAffineProducts 2 Q ∧
      2 ^ Module.finrank F2 K ≤
        2 ^ C.depthTwoGates.card *
          Int.natAbs (∑ x : K, if C.eval x = Q x then (1 : ℤ) else -1) := by
  classical
  have hle2 : ∀ i : Fin s, C.gateDepth i ≤ 2 :=
    (C.hasDepthAtMost_iff_gateDepth_le).mp hdepth
  -- Every depth-1 gate has algebraic degree `≤ 2`.
  have hd1_deg : ∀ i : Fin s, C.gateDepth i = 1 →
      IsSumOfAffineProducts 2 (fun x : K => C.evalGate x i) := fun i hi => by
    have h1 : C.IsDepthOne i := (C.gateDepth_eq_one_iff i).mp hi
    have heq : (fun x : K => C.evalGate x i) =
        fun x => (C.Lx i x + C.Lc i) * (C.Rx i x + C.Rc i) := by
      funext x
      rw [C.evalGate_eq]
      unfold AndXorCircuit.evalL AndXorCircuit.evalR
      have hLp0 : ∑ j : Fin s, C.Lp i j * C.evalGate x j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [(h1 j).1, zero_mul]
      have hRp0 : ∑ j : Fin s, C.Rp i j * C.evalGate x j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [(h1 j).2, zero_mul]
      rw [hLp0, hRp0, add_zero, add_zero]
    rw [heq]
    exact (IsSumOfAffineProducts.of_affine (d := 1) le_rfl (C.Lx i) (C.Lc i)).mul
      (IsSumOfAffineProducts.of_affine (d := 1) le_rfl (C.Rx i) (C.Rc i))
  -- Every input wire (`evalL` / `evalR`) of a depth-2 gate has algebraic degree `≤ 2`.
  have hd2_L_deg : ∀ g : Fin s, C.gateDepth g = 2 →
      IsSumOfAffineProducts 2 (fun x : K => C.evalL x g) := fun g hg => by
    have heq : (fun x : K => C.evalL x g) =
        fun x => (C.Lx g x + C.Lc g) + ∑ j : Fin s, C.Lp g j * C.evalGate x j := by
      funext x; unfold AndXorCircuit.evalL; ring
    rw [heq]
    refine (IsSumOfAffineProducts.of_affine (d := 2) (by norm_num) (C.Lx g) (C.Lc g)).add
      (IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_)
    by_cases hlp : C.Lp g j = 0
    · simpa [hlp] using IsSumOfAffineProducts.of_const (W := K) 2 0
    · have hj_lt : C.gateDepth j < C.gateDepth g := C.gateDepth_lt_of_dep (Or.inl hlp)
      have hj_pos : 1 ≤ C.gateDepth j := C.gateDepth_pos j
      have hj1 : C.gateDepth j = 1 := by omega
      exact (hd1_deg j hj1).smul_const (C.Lp g j)
  have hd2_R_deg : ∀ g : Fin s, C.gateDepth g = 2 →
      IsSumOfAffineProducts 2 (fun x : K => C.evalR x g) := fun g hg => by
    have heq : (fun x : K => C.evalR x g) =
        fun x => (C.Rx g x + C.Rc g) + ∑ j : Fin s, C.Rp g j * C.evalGate x j := by
      funext x; unfold AndXorCircuit.evalR; ring
    rw [heq]
    refine (IsSumOfAffineProducts.of_affine (d := 2) (by norm_num) (C.Rx g) (C.Rc g)).add
      (IsSumOfAffineProducts.finset_sum Finset.univ _ fun j _ => ?_)
    by_cases hrp : C.Rp g j = 0
    · simpa [hrp] using IsSumOfAffineProducts.of_const (W := K) 2 0
    · have hj_lt : C.gateDepth j < C.gateDepth g := C.gateDepth_lt_of_dep (Or.inr hrp)
      have hj_pos : 1 ≤ C.gateDepth j := C.gateDepth_pos j
      have hj1 : C.gateDepth j = 1 := by omega
      exact (hd1_deg j hj1).smul_const (C.Rp g j)
  -- Partition `Finset.univ = C.depthOneGates ∪ C.depthTwoGates`.
  have hunion : C.depthOneGates ∪ C.depthTwoGates = Finset.univ := by
    ext i
    simp only [Finset.mem_union, AndXorCircuit.depthOneGates, AndXorCircuit.depthTwoGates,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hpos := C.gateDepth_pos i
    have hle := hle2 i
    omega
  set q₂ : ℕ := C.depthTwoGates.card
  let e₂ : Fin q₂ ≃ C.depthTwoGates := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let Q₀ : K → F2 := fun x => C.Ox x + C.Oc + ∑ i ∈ C.depthOneGates, C.Op i * C.evalGate x i
  let A : Fin q₂ → K → F2 := fun k x => C.Op (e₂ k).val * C.evalL x (e₂ k).val
  let B : Fin q₂ → K → F2 := fun k x => C.evalR x (e₂ k).val
  have hQ₀_deg : IsSumOfAffineProducts 2 Q₀ :=
    (IsSumOfAffineProducts.of_affine (d := 2) (by norm_num) C.Ox C.Oc).add
      (IsSumOfAffineProducts.finset_sum C.depthOneGates _ fun i hi =>
        (hd1_deg i (Finset.mem_filter.mp hi).2).smul_const (C.Op i))
  have hA_deg : ∀ k : Fin q₂, IsSumOfAffineProducts 2 (A k) := fun k =>
    (hd2_L_deg (e₂ k).val (Finset.mem_filter.mp (e₂ k).2).2).smul_const (C.Op (e₂ k).val)
  have hB_deg : ∀ k : Fin q₂, IsSumOfAffineProducts 2 (B k) := fun k =>
    hd2_R_deg (e₂ k).val (Finset.mem_filter.mp (e₂ k).2).2
  have hC_decomp : ∀ x : K, C.eval x = Q₀ x + ∑ k : Fin q₂, A k x * B k x := fun x => by
    unfold AndXorCircuit.eval
    rw [← hunion, Finset.sum_union C.depthOne_disjoint_depthTwo]
    have h2 : (∑ g ∈ C.depthTwoGates, C.Op g * C.evalGate x g) =
        ∑ k : Fin q₂, A k x * B k x := by
      rw [← Finset.sum_coe_sort C.depthTwoGates, ← e₂.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [A, B]
      rw [C.evalGate_eq, mul_assoc]
    rw [h2]
    dsimp only [Q₀]; ring
  -- Family of `4^{q₂}` candidate quadratic polynomials `Q_{α, β}`.
  let Q : (Fin q₂ → F2) → (Fin q₂ → F2) → K → F2 := fun α β x =>
    Q₀ x + ∑ k : Fin q₂, (α k * A k x + β k * B k x)
  have hQ_deg : ∀ α β, IsSumOfAffineProducts 2 (Q α β) := fun α β =>
    hQ₀_deg.add (IsSumOfAffineProducts.finset_sum Finset.univ _ fun k _ =>
      ((hA_deg k).smul_const (α k)).add ((hB_deg k).smul_const (β k)))
  -- Sum the exact quadratic-Fourier identity over all `x : K`!
  have hsum_id :
      ((2 ^ q₂ : ℕ) : ℤ) * ((Fintype.card K : ℕ) : ℤ) =
        ∑ p : (Fin q₂ → F2) × (Fin q₂ → F2),
          f2Chi (∑ k : Fin q₂, p.1 k * p.2 k) *
            ∑ x : K, f2Chi (C.eval x + Q p.1 p.2 x) := by
    have hpt : ∀ x : K,
        ((2 ^ q₂ : ℕ) : ℤ) =
          ∑ p : (Fin q₂ → F2) × (Fin q₂ → F2),
            f2Chi (∑ k : Fin q₂, p.1 k * p.2 k) * f2Chi (C.eval x + Q p.1 p.2 x) := fun x => by
      have hid := exact_quadratic_fourier_identity (Q₀ x) (fun k => A k x) (fun k => B k x)
      rw [← hC_decomp x] at hid
      have hmul := congrArg (fun z : ℤ => f2Chi (C.eval x) * z) hid
      have hLHS : f2Chi (C.eval x) * (((2 ^ q₂ : ℕ) : ℤ) * f2Chi (C.eval x)) = ((2 ^ q₂ : ℕ) : ℤ) := by
        calc f2Chi (C.eval x) * (((2 ^ q₂ : ℕ) : ℤ) * f2Chi (C.eval x))
            = ((2 ^ q₂ : ℕ) : ℤ) * (f2Chi (C.eval x) * f2Chi (C.eval x)) := by ring
          _ = ((2 ^ q₂ : ℕ) : ℤ) * f2Chi (C.eval x + C.eval x) := by rw [← f2Chi_add]
          _ = ((2 ^ q₂ : ℕ) : ℤ) := by rw [f2_add_self, f2Chi_zero, mul_one]
      have hprod_x :
          (∑ α : Fin q₂ → F2, ∑ β : Fin q₂ → F2,
            f2Chi (∑ k : Fin q₂, α k * β k) *
              f2Chi (Q₀ x + ∑ k : Fin q₂, (α k * A k x + β k * B k x))) =
          ∑ p : (Fin q₂ → F2) × (Fin q₂ → F2),
            f2Chi (∑ k : Fin q₂, p.1 k * p.2 k) *
              f2Chi (Q₀ x + ∑ k : Fin q₂, (p.1 k * A k x + p.2 k * B k x)) :=
        (Fintype.sum_prod_type (fun p : (Fin q₂ → F2) × (Fin q₂ → F2) =>
          f2Chi (∑ k : Fin q₂, p.1 k * p.2 k) *
            f2Chi (Q₀ x + ∑ k : Fin q₂, (p.1 k * A k x + p.2 k * B k x)))).symm
      rw [hLHS, hprod_x, Finset.mul_sum] at hmul
      rw [hmul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, mul_comm (f2Chi (C.eval x)), mul_assoc, ← f2Chi_add]
    calc ((2 ^ q₂ : ℕ) : ℤ) * ((Fintype.card K : ℕ) : ℤ)
        = ∑ _x : K, ((2 ^ q₂ : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ = ∑ x : K, ∑ p : (Fin q₂ → F2) × (Fin q₂ → F2),
            f2Chi (∑ k : Fin q₂, p.1 k * p.2 k) * f2Chi (C.eval x + Q p.1 p.2 x) := by
          refine Finset.sum_congr rfl fun x _ => hpt x
      _ = ∑ p : (Fin q₂ → F2) × (Fin q₂ → F2),
            ∑ x : K, f2Chi (∑ k : Fin q₂, p.1 k * p.2 k) * f2Chi (C.eval x + Q p.1 p.2 x) :=
          Finset.sum_comm
      _ = ∑ p : (Fin q₂ → F2) × (Fin q₂ → F2),
            f2Chi (∑ k : Fin q₂, p.1 k * p.2 k) *
              ∑ x : K, f2Chi (C.eval x + Q p.1 p.2 x) := by
          refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  -- Pick the maximizing `(α*, β*)` and cancel `2^{q₂}`!
  obtain ⟨pstar, -, hpmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ((Fin q₂ → F2) × (Fin q₂ → F2)))
      (fun p => Int.natAbs (∑ x : K, f2Chi (C.eval x + Q p.1 p.2 x))) Finset.univ_nonempty
  have hcardK : Fintype.card K = 2 ^ Module.finrank F2 K := by
    have h := Module.card_eq_pow_finrank (K := F2) (V := K)
    rw [ZMod.card] at h
    exact h
  have hcardP : Fintype.card ((Fin q₂ → F2) × (Fin q₂ → F2)) = 2 ^ q₂ * 2 ^ q₂ := by
    simp [ZMod.card]
  have hle_Z :
      ((2 ^ q₂ : ℕ) : ℤ) * ((2 ^ Module.finrank F2 K : ℕ) : ℤ) ≤
        ((2 ^ q₂ * 2 ^ q₂ : ℕ) : ℤ) *
          ((Int.natAbs (∑ x : K, f2Chi (C.eval x + Q pstar.1 pstar.2 x)) : ℕ) : ℤ) := by
    rw [← hcardK, hsum_id]
    calc ∑ p : (Fin q₂ → F2) × (Fin q₂ → F2),
            f2Chi (∑ k : Fin q₂, p.1 k * p.2 k) * ∑ x : K, f2Chi (C.eval x + Q p.1 p.2 x)
        ≤ ∑ p : (Fin q₂ → F2) × (Fin q₂ → F2),
            ((Int.natAbs (∑ x : K, f2Chi (C.eval x + Q p.1 p.2 x)) : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          calc f2Chi (∑ k : Fin q₂, p.1 k * p.2 k) * ∑ x : K, f2Chi (C.eval x + Q p.1 p.2 x)
              ≤ |f2Chi (∑ k : Fin q₂, p.1 k * p.2 k) * ∑ x : K, f2Chi (C.eval x + Q p.1 p.2 x)| :=
                le_abs_self _
            _ = |f2Chi (∑ k : Fin q₂, p.1 k * p.2 k)| * |∑ x : K, f2Chi (C.eval x + Q p.1 p.2 x)| :=
                abs_mul _ _
            _ = |∑ x : K, f2Chi (C.eval x + Q p.1 p.2 x)| := by rw [abs_f2Chi, one_mul]
            _ = ((Int.natAbs (∑ x : K, f2Chi (C.eval x + Q p.1 p.2 x)) : ℕ) : ℤ) :=
                Int.abs_eq_natAbs _
      _ ≤ ∑ _p : (Fin q₂ → F2) × (Fin q₂ → F2),
            ((Int.natAbs (∑ x : K, f2Chi (C.eval x + Q pstar.1 pstar.2 x)) : ℕ) : ℤ) :=
          Finset.sum_le_sum fun p _ => Int.ofNat_le.mpr (hpmax p (Finset.mem_univ p))
      _ = ((2 ^ q₂ * 2 ^ q₂ : ℕ) : ℤ) *
            ((Int.natAbs (∑ x : K, f2Chi (C.eval x + Q pstar.1 pstar.2 x)) : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, hcardP, nsmul_eq_mul]
  have hle_N :
      2 ^ q₂ * 2 ^ Module.finrank F2 K ≤
        2 ^ q₂ * (2 ^ q₂ * Int.natAbs (∑ x : K, f2Chi (C.eval x + Q pstar.1 pstar.2 x))) := by
    have h' : ((2 ^ q₂ * 2 ^ Module.finrank F2 K : ℕ) : ℤ) ≤
        ((2 ^ q₂ * (2 ^ q₂ * Int.natAbs (∑ x : K, f2Chi (C.eval x + Q pstar.1 pstar.2 x))) : ℕ) : ℤ) := by
      push_cast at hle_Z ⊢; linarith only [hle_Z]
    exact Int.ofNat_le.mp h'
  have hfinal :
      2 ^ Module.finrank F2 K ≤
        2 ^ q₂ * Int.natAbs (∑ x : K, f2Chi (C.eval x + Q pstar.1 pstar.2 x)) :=
    Nat.le_of_mul_le_mul_left hle_N (by positivity)
  refine ⟨Q pstar.1 pstar.2, hQ_deg pstar.1 pstar.2, ?_⟩
  have hite :
      (∑ x : K, if C.eval x = Q pstar.1 pstar.2 x then (1 : ℤ) else -1) =
        ∑ x : K, f2Chi (C.eval x + Q pstar.1 pstar.2 x) :=
    Finset.sum_congr rfl fun x _ => (f2Chi_eq_ite _ _).symm
  rw [hite]
  exact hfinal

end DepthTwoQuadraticCorrelation

/-! ### Section 2.5: Theorem 2.5 — Exact Characteristic-2 Matrix-Completion Equivalence (`dim_∧ = 2 R_{2,2}^∧`), Symplectic Secant Defect (`n = 16, 27`), & Exact Dickson `Tr(x^{15})` Circuit (`q_2 ≤ n / 2`) -/

section Char2MatrixCompletionAndDickson

/-- 2-element subsets of `Fin n`, indexing the basis of `⋀^2(F2^n)^*`. -/
abbrev Pairs (n : ℕ) := {p : Finset (Fin n) // p.card = 2}

/-- 4-element subsets of `Fin n`, indexing the basis of `⋀^4(F2^n)^*`. -/
abbrev Quads (n : ℕ) := {S : Finset (Fin n) // S.card = 4}

/-- Subspace of alternating (symmetric, zero-diagonal) matrices over `F2` indexed by `α`,
canonically representing `⋀^2(F2^α)`. -/
def SkewMat (α : Type*) : Submodule F2 (α → α → F2) where
  carrier := {M | (∀ i j, M i j = M j i) ∧ (∀ i, M i i = 0)}
  add_mem' := by
    rintro M₁ M₂ ⟨hs1, hd1⟩ ⟨hs2, hd2⟩
    exact ⟨fun i j => by simp [hs1 i j, hs2 i j], fun i => by simp [hd1 i, hd2 i]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c M ⟨hs, hd⟩
    exact ⟨fun i j => by simp [hs i j], fun i => by simp [hd i]⟩

/-- Rank-`≤ 2` alternating outer product `u ∧_U v` (`(u ∧_U v)_{i, j} = u_i v_j + v_i u_j`) inside
`SkewMat α`. -/
def wedgeU {α : Type*} (u v : α → F2) : SkewMat α :=
  ⟨fun i j => u i * v j + v i * u j,
    ⟨fun i j => by ring, fun i => by dsimp only; rw [mul_comm (v i) (u i), f2_add_self]⟩⟩

private lemma quad_pair_left_card {n : ℕ} (S : Quads n)
    {j : Fin n} (hj : j ∈ S.val.erase (S.val.min' (Finset.card_pos.mp (by omega)))) :
    ({S.val.min' (Finset.card_pos.mp (by omega)), j} : Finset (Fin n)).card = 2 := by
  have hne : S.val.min' (Finset.card_pos.mp (by omega)) ≠ j :=
    (Finset.mem_erase.mp hj).1.symm
  exact Finset.card_pair hne

private lemma quad_pair_right_card {n : ℕ} (S : Quads n)
    {j : Fin n} (hj : j ∈ S.val.erase (S.val.min' (Finset.card_pos.mp (by omega)))) :
    (S.val \ {S.val.min' (Finset.card_pos.mp (by omega)), j}).card = 2 := by
  have hm : S.val.min' (Finset.card_pos.mp (by omega)) ∈ S.val := Finset.min'_mem _ _
  have hjS : j ∈ S.val := (Finset.mem_erase.mp hj).2
  have hsub : ({S.val.min' (Finset.card_pos.mp (by omega)), j} : Finset (Fin n)) ⊆ S.val := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hm
    · exact (Finset.mem_singleton.mp hx') ▸ hjS
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have h2 := quad_pair_left_card S hj
  have h4 := S.2
  omega

/-- Canonical linear projection `π : ⋀^2(⋀^2(F2^n)^*) →ₗ[F2] ⋀^4(F2^n)^*`, summing each skew matrix
over the 3 unordered `2 + 2` partitions of every 4-element subset `S`. -/
def pi22 (n : ℕ) : SkewMat (Pairs n) →ₗ[F2] (Quads n → F2) where
  toFun M S :=
    let mS : Fin n := S.val.min' (Finset.card_pos.mp (by omega))
    ∑ j ∈ (S.val.erase mS).attach,
      M.val ⟨{mS, j.val}, quad_pair_left_card S j.2⟩
        ⟨S.val \ {mS, j.val}, quad_pair_right_card S j.2⟩
  map_add' M₁ M₂ := by
    funext S
    simp only [Pi.add_apply, Submodule.coe_add, ← Finset.sum_add_distrib]
  map_smul' c M := by
    funext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul, Finset.mul_sum]

/-- The `(2, 2)`-contraction matrix `M_{2,2}(ω) ∈ SkewMat (Pairs n)` of a 4-form `ω : Quads n → F2`. -/
def M22 (n : ℕ) (ω : Quads n → F2) : SkewMat (Pairs n) :=
  ⟨fun p q =>
    if h : Disjoint p.val q.val then
      ω ⟨p.val ∪ q.val, by rw [Finset.card_union_of_disjoint h, p.2, q.2]⟩
    else 0,
    ⟨fun p q => by
        dsimp only
        by_cases h : Disjoint p.val q.val
        · have hs : Disjoint q.val p.val := h.symm
          rw [dif_pos h, dif_pos hs]
          congr 1; exact Subtype.ext (Finset.union_comm p.val q.val)
        · have hs : ¬ Disjoint q.val p.val := fun hs => h hs.symm
          rw [dif_neg h, dif_neg hs],
      fun p => by
        dsimp only
        have hnd : ¬ Disjoint p.val p.val := by
          intro h
          have h0 : p.val = ∅ := disjoint_self.mp h
          have hcard := p.2; rw [h0] at hcard; simp at hcard
        rw [dif_neg hnd]⟩⟩

/-- Exterior wedge product `extWedge22 A B : Quads n → F2` of two 2-forms `A, B : Pairs n → F2`
over `F2`. -/
def extWedge22 {n : ℕ} (A B : Pairs n → F2) : Quads n → F2 :=
  pi22 n (wedgeU A B)

/-- Exact identity `π(M_{2,2}(ω)) = ω` for EVERY 4-form `ω` over `F2` (because `3 = 1` in `F2`!). -/
theorem pi22_M22 (n : ℕ) (ω : Quads n → F2) : pi22 n (M22 n ω) = ω := by
  funext S
  change ∑ j ∈ (S.val.erase (S.val.min' _)).attach,
      (M22 n ω).val ⟨_, _⟩ ⟨_, _⟩ = ω S
  set mS := S.val.min' (Finset.card_pos.mp (by omega))
  have hterm : ∀ j ∈ (S.val.erase mS).attach,
      (M22 n ω).val ⟨{mS, j.val}, quad_pair_left_card S j.2⟩
        ⟨S.val \ {mS, j.val}, quad_pair_right_card S j.2⟩ = ω S := fun j _ => by
    have hdisj : Disjoint ({mS, j.val} : Finset (Fin n)) (S.val \ {mS, j.val}) :=
      disjoint_sdiff_self_right
    have hmS : mS ∈ S.val := Finset.min'_mem _ _
    have hjS : j.val ∈ S.val := (Finset.mem_erase.mp j.2).2
    have hsub : ({mS, j.val} : Finset (Fin n)) ⊆ S.val := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hmS
      · exact (Finset.mem_singleton.mp hx') ▸ hjS
    change (if h : Disjoint _ _ then _ else 0) = ω S
    rw [dif_pos hdisj]
    congr 1
    exact Subtype.ext (Finset.union_sdiff_of_subset hsub)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach,
    Finset.card_erase_of_mem (Finset.min'_mem _ _), S.2]
  have h3 : (3 : ℕ) • ω S = ω S := by
    rw [nsmul_eq_mul]
    have : ((3 : ℕ) : F2) = 1 := by decide
    rw [this, one_mul]
  exact h3

/-- Surjectivity of `π : SkewMat (Pairs n) →ₗ[F2] (Quads n → F2)`. -/
theorem pi22_surjective (n : ℕ) : Function.Surjective (pi22 n) :=
  fun ω => ⟨M22 n ω, pi22_M22 n ω⟩

/-- Kulkarni–Nomizu cross-term `T_{A, B} := M_{2,2}(A ∧ B) + (A ∧_U B)` lies in `ker(π)`! -/
theorem T_AB_mem_ker_pi22 {n : ℕ} (A B : Pairs n → F2) :
    M22 n (extWedge22 A B) + wedgeU A B ∈ LinearMap.ker (pi22 n) := by
  rw [LinearMap.mem_ker, map_add, pi22_M22]
  change extWedge22 A B + extWedge22 A B = 0
  funext S; exact f2_add_self _

/-- Compatibility check: `extWedge22` coincides identically with `ExtForm.mul` on homogeneous 2-forms
over `F2`! -/
lemma extWedge22_eq_extForm_mul {n : ℕ} {A B : ExtForm n F2}
    (hA : ExtForm.IsHomog 2 A) (hB : ExtForm.IsHomog 2 B) (S : Quads n) :
    (A * B).coeff S.val = extWedge22 (fun p => A.coeff p.val) (fun p => B.coeff p.val) S := by
  let emb : Fin 4 ↪o Fin n := S.val.orderEmbOfFin S.2
  set x₁ := emb 0; set x₂ := emb 1; set x₃ := emb 2; set x₄ := emb 3
  have h12 : x₁ < x₂ := emb.strictMono (by decide)
  have h23 : x₂ < x₃ := emb.strictMono (by decide)
  have h34 : x₃ < x₄ := emb.strictMono (by decide)
  have hS_eq : S.val = {x₁, x₂, x₃, x₄} := by
    ext z
    constructor
    · intro hz
      have hmem : z ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact hz
      rcases hmem with ⟨k, rfl⟩
      fin_cases k <;> simp [x₁, x₂, x₃, x₄]
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem S.val S.2 _
  have hmin : S.val.min' (Finset.card_pos.mp (by omega)) = x₁ := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by rw [hS_eq]; simp)
    · refine Finset.le_min' _ _ _ fun z hz => ?_
      rw [hS_eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> omega
  have herase : S.val.erase (S.val.min' (Finset.card_pos.mp (by omega))) = {x₂, x₃, x₄} := by
    rw [hmin, hS_eq]
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hS_eq, extForm_mul_twoForm_quad_coeff hA hB h12 h23 h34]
  change _ = ∑ j ∈ (S.val.erase (S.val.min' _)).attach,
    (A.coeff {S.val.min' _, j.val} * B.coeff (S.val \ {S.val.min' _, j.val}) +
     B.coeff {S.val.min' _, j.val} * A.coeff (S.val \ {S.val.min' _, j.val}))
  rw [Finset.sum_attach (S.val.erase (S.val.min' _))
    (fun j => A.coeff {S.val.min' _, j} * B.coeff (S.val \ {S.val.min' _, j}) +
      B.coeff {S.val.min' _, j} * A.coeff (S.val \ {S.val.min' _, j}))]
  rw [herase, hmin, hS_eq]
  have hd2 : x₂ ∉ ({x₃, x₄} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
  have hd3 : x₃ ∉ ({x₄} : Finset (Fin n)) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton]
  have hs1 : ({x₁, x₂, x₃, x₄} : Finset (Fin n)) \ {x₁, x₂} = {x₃, x₄} := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
  have hs2 : ({x₁, x₂, x₃, x₄} : Finset (Fin n)) \ {x₁, x₃} = {x₂, x₄} := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
  have hs3 : ({x₁, x₂, x₃, x₄} : Finset (Fin n)) \ {x₁, x₄} = {x₂, x₃} := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hs1, hs2, hs3]
  have hneg : ∀ a : F2, -a = a := fun a => by rw [neg_eq_iff_add_eq_zero, f2_add_self]
  simp only [sub_eq_add_neg, hneg]
  ring

/-- **Unified Exact Dickson / Darboux Alternating Matrix Decomposition over `F2`:**
For ANY finite index type `α` and ANY alternating `F2`-matrix `M : SkewMat α`, its row space has
EVEN dimension `2 * r` (`2 * r ≤ Fintype.card α`), and `M = ∑_{k=1}^r wedgeU (u k) (v k)`!
Used simultaneously for BOTH `dim_∧(ω) = 2 * R_{2,2}^∧(ω)` AND the explicit `Tr(x^{15})` circuit! -/
theorem f2_alternating_matrix_dickson_decomp {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (rk : ℕ) (M : SkewMat α),
      Module.finrank F2 (Submodule.span F2 (Set.range M.val)) = rk →
      ∃ (r : ℕ) (u v : Fin r → α → F2),
        2 * r = rk ∧ M = ∑ k : Fin r, wedgeU (u k) (v k) := by
  intro rk
  induction rk using Nat.strong_induction_on with
  | h rk ih =>
    intro M hrk
    by_cases hM0 : M = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, ?_, by simp [hM0]⟩
      subst hM0
      have hbot : Submodule.span F2 (Set.range (0 : SkewMat α).val) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨i, rfl⟩; rfl
      rw [hbot, finrank_bot] at hrk
      omega
    · -- `M ≠ 0`, so there exist `i₀ ≠ j₀` with `M.val i₀ j₀ = 1`!
      have hex : ∃ i₀ j₀ : α, M.val i₀ j₀ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hM0; ext i j; exact hall i j
      obtain ⟨i₀, j₀, hne0⟩ := hex
      have hM1 : M.val i₀ j₀ = 1 := by
        generalize hx : M.val i₀ j₀ = x at hne0 ⊢
        fin_cases x
        · exact absurd rfl hne0
        · rfl
      have hsym : ∀ i j, M.val i j = M.val j i := M.2.1
      have hdiag : ∀ i, M.val i i = 0 := M.2.2
      have hM1' : M.val j₀ i₀ = 1 := by rw [hsym, hM1]
      let u₀ : α → F2 := M.val j₀
      let v₀ : α → F2 := M.val i₀
      let M' : SkewMat α := M + wedgeU u₀ v₀
      -- Row `i₀` and row `j₀` (and hence columns `i₀, j₀`) of `M'` vanish identically!
      have hM'_i0 : ∀ x : α, M'.val i₀ x = 0 := fun x => by
        change M.val i₀ x + (M.val j₀ i₀ * M.val i₀ x + M.val i₀ i₀ * M.val j₀ x) = 0
        rw [hM1', hdiag, one_mul, zero_mul, add_zero, f2_add_self]
      have hM'_j0 : ∀ x : α, M'.val j₀ x = 0 := fun x => by
        change M.val j₀ x + (M.val j₀ j₀ * M.val i₀ x + M.val i₀ j₀ * M.val j₀ x) = 0
        rw [hM1, hdiag, zero_mul, one_mul, zero_add, f2_add_self]
      -- Exact row-space direct sum: `span(range M) = span(range M') ⊔ span{M i₀, M j₀}` with `⊓ = ⊥`!
      let R_M : Submodule F2 (α → F2) := Submodule.span F2 (Set.range M.val)
      let R_M' : Submodule F2 (α → F2) := Submodule.span F2 (Set.range M'.val)
      let P : Submodule F2 (α → F2) := Submodule.span F2 (Set.range ![v₀, u₀])
      have hP_le : P ≤ R_M := by
        rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        fin_cases t
        · exact Submodule.subset_span ⟨i₀, rfl⟩
        · exact Submodule.subset_span ⟨j₀, rfl⟩
      have hR'_le : R_M' ≤ R_M := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hrow : M'.val i = M.val i + u₀ i • v₀ + v₀ i • u₀ := by
          funext x
          change M.val i x + (u₀ i * v₀ x + v₀ i * u₀ x) = _
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrow]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₀, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j₀, rfl⟩))
      have hsup_eq : R_M' ⊔ P = R_M := by
        apply le_antisymm (sup_le hR'_le hP_le)
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hrow : M.val i = M'.val i + (u₀ i • v₀ + v₀ i • u₀) := by
          funext x
          change M.val i x = (M.val i x + (u₀ i * v₀ x + v₀ i * u₀ x)) + (u₀ i * v₀ x + v₀ i * u₀ x)
          rw [add_assoc, f2_add_self, add_zero]
        rw [hrow]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
          (Submodule.mem_sup_right (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))))
      have hR'_zero : ∀ w ∈ R_M', w i₀ = 0 ∧ w j₀ = 0 := fun w hw => by
        refine Submodule.span_induction ?_ ⟨rfl, rfl⟩ ?_ ?_ hw
        · rintro _ ⟨i, rfl⟩
          exact ⟨by rw [M'.2.1, hM'_i0], by rw [M'.2.1, hM'_j0]⟩
        · intro x y _ _ hx hy; exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
        · intro c x _ hx; exact ⟨by simp [hx.1], by simp [hx.2]⟩
      have hP_lin : LinearIndependent F2 ![v₀, u₀] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h0 : g 0 • v₀ + g 1 • u₀ = 0 := by simpa [Fin.sum_univ_two] using hg
        have hi0 := congrFun h0 i₀
        have hj0 := congrFun h0 j₀
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v₀, u₀,
          hdiag, hM1, hM1', mul_zero, mul_one, zero_add, add_zero] at hi0 hj0
        intro t; fin_cases t <;> assumption
      have hP_dim : Module.finrank F2 P = 2 := by
        rw [finrank_span_eq_card hP_lin]; simp
      have hinf_bot : R_M' ⊓ P = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro w ⟨hw1, hw2⟩
        have hzv := hR'_zero w hw1
        have hw2' : w ∈ Submodule.span F2 (Set.range ![v₀, u₀]) := hw2
        rw [Submodule.mem_span_range_iff_exists_fun] at hw2'
        rcases hw2' with ⟨g, rfl⟩
        have hsum : (∑ t : Fin 2, g t • (![v₀, u₀] t)) = g 0 • v₀ + g 1 • u₀ := by
          simp [Fin.sum_univ_two]
        rw [hsum] at hzv ⊢
        have hg1 : g 1 = 0 := by
          have := hzv.1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₀, u₀,
            hdiag, hM1', mul_zero, mul_one, zero_add] at this
          exact this
        have hg0 : g 0 = 0 := by
          have := hzv.2
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₀, u₀,
            hdiag, hM1, mul_zero, mul_one, add_zero] at this
          exact this
        rw [hg0, hg1]; simp
      have hdrop : Module.finrank F2 R_M' + 2 = rk := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq R_M' P
        rw [hsup_eq, hinf_bot, finrank_bot, add_zero, hP_dim] at h
        dsimp only [R_M] at h; omega
      obtain ⟨r', u', v', hr', hM'_eq⟩ := ih (Module.finrank F2 R_M') (by omega) M' rfl
      refine ⟨r' + 1, Fin.cons u₀ u', Fin.cons v₀ v', by omega, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
      rw [← hM'_eq]
      ext i j
      change M.val i j = (u₀ i * v₀ j + v₀ i * u₀ j) + (M.val i j + (u₀ i * v₀ j + v₀ i * u₀ j))
      rw [add_left_comm, f2_add_self, add_zero]

/-- Exact `(2, 2)`-exterior rank `R_{2,2}^∧(ω)` of a 4-form `ω : Quads n → F2`. -/
noncomputable def wedge22Rank {n : ℕ} (ω : Quads n → F2) : ℕ :=
  sInf {r : ℕ | ∃ u v : Fin r → Pairs n → F2, ∑ k : Fin r, extWedge22 (u k) (v k) = ω}

/-- Minimum subspace dimension `dim_∧(ω) := min {dim W : W ≤ ⋀^2(F2^n)^*, ω ∈ π(⋀^2 W)}` (also equal
to the minimum skew-matrix completion rank `min {rank(Ω) : π(Ω) = ω}`) over `F2`. -/
noncomputable def wedgeSubspaceDim {n : ℕ} (ω : Quads n → F2) : ℕ :=
  sInf {d : ℕ | ∃ (W : Submodule F2 (Pairs n → F2)),
    Module.finrank F2 W = d ∧
    ∃ (M : SkewMat (Pairs n)), pi22 n M = ω ∧ Submodule.span F2 (Set.range M.val) ≤ W}

/-- Minimum skew-matrix completion rank `min {rank(Ω) : Ω ∈ ⋀^2(⋀^2 V^*), π(Ω) = ω}`. -/
noncomputable def skewCompletionRank {n : ℕ} (ω : Quads n → F2) : ℕ :=
  sInf {d : ℕ | ∃ (M : SkewMat (Pairs n)),
    pi22 n M = ω ∧ Module.finrank F2 (Submodule.span F2 (Set.range M.val)) = d}

/-- **Exact Collapse `dim_∧(ω) = skewCompletionRank(ω) = 2 * R_{2,2}^∧(ω)` Over `F2`
(Wave 9 Agent 1 Theorem 1A):**
For EVERY `n : ℕ` and EVERY 4-form `ω : Quads n → F2`:
  `wedgeSubspaceDim ω = 2 * wedge22Rank ω ∧ skewCompletionRank ω = 2 * wedge22Rank ω`. -/
theorem char2_wedgeSubspaceDim_eq_two_mul_wedge22Rank {n : ℕ} (ω : Quads n → F2) :
    wedgeSubspaceDim ω = 2 * wedge22Rank ω ∧ skewCompletionRank ω = 2 * wedge22Rank ω := by
  classical
  -- Step 1: Nonemptiness of the representation set via `pi22_M22` + `f2_alternating_matrix_dickson_decomp`!
  have hS_ne : {r : ℕ | ∃ u v : Fin r → Pairs n → F2, ∑ k : Fin r, extWedge22 (u k) (v k) = ω}.Nonempty := by
    obtain ⟨r, u, v, -, hM⟩ := f2_alternating_matrix_dickson_decomp _ (M22 n ω) rfl
    refine ⟨r, u, v, ?_⟩
    have := congrArg (pi22 n) hM
    rw [pi22_M22, map_sum] at this
    exact this.symm
  obtain ⟨u, v, huv⟩ := Nat.sInf_mem hS_ne
  set r := wedge22Rank ω
  -- Construct `M := ∑ k, wedgeU (u k) (v k)` with `pi22 n M = ω` and `finrank (rowSpan M) ≤ 2 * r`!
  let M : SkewMat (Pairs n) := ∑ k : Fin r, wedgeU (u k) (v k)
  have hpiM : pi22 n M = ω := by rw [map_sum]; exact huv
  let genSet : Finset (Pairs n → F2) :=
    Finset.univ.image u ∪ Finset.univ.image v
  let W₀ : Submodule F2 (Pairs n → F2) := Submodule.span F2 (genSet : Set (Pairs n → F2))
  have hrow_le_W₀ : Submodule.span F2 (Set.range M.val) ≤ W₀ := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    have hrow : M.val p = ∑ k : Fin r, (u k p • v k + v k p • u k) := by
      funext q
      have hval : (∑ k : Fin r, wedgeU (u k) (v k)).val p q =
          ∑ k : Fin r, (wedgeU (u k) (v k)).val p q := by
        rw [Submodule.coe_sum]
        simp [Finset.sum_apply]
      rw [hval]
      simp [wedgeU, Finset.sum_apply]
    rw [hrow]
    refine Submodule.sum_mem _ fun k _ => Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (by simp only [genSet, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_union, Set.mem_range]; exact Or.inr ⟨k, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (by simp only [genSet, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_union, Set.mem_range]; exact Or.inl ⟨k, rfl⟩)))
  have hW₀_le : Module.finrank F2 W₀ ≤ 2 * r := by
    have h1 := finrank_span_le_card (R := F2) (genSet : Set (Pairs n → F2))
    have hto : (genSet : Set (Pairs n → F2)).toFinset = genSet := by ext; simp
    rw [hto] at h1
    have hcard : genSet.card ≤ 2 * r := by
      calc genSet.card
          ≤ (Finset.univ.image u).card + (Finset.univ.image v).card := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin r)).card + (Finset.univ : Finset (Fin r)).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * r := by simp; omega
    exact le_trans h1 hcard
  have hrowM_le : Module.finrank F2 (Submodule.span F2 (Set.range M.val)) ≤ 2 * r :=
    le_trans (Submodule.finrank_mono hrow_le_W₀) hW₀_le
  -- Upper bounds: `wedgeSubspaceDim ω ≤ skewCompletionRank ω ≤ 2 * r`!
  have hsub_le_skew : wedgeSubspaceDim ω ≤ skewCompletionRank ω := by
    have hne : {d : ℕ | ∃ M' : SkewMat (Pairs n),
        pi22 n M' = ω ∧ Module.finrank F2 (Submodule.span F2 (Set.range M'.val)) = d}.Nonempty :=
      ⟨_, M, hpiM, rfl⟩
    obtain ⟨M', hpi', hdim'⟩ := Nat.sInf_mem hne
    exact Nat.sInf_le ⟨Submodule.span F2 (Set.range M'.val), hdim', M', hpi', le_rfl⟩
  have hskew_le_2r : skewCompletionRank ω ≤ 2 * r :=
    le_trans (Nat.sInf_le ⟨M, hpiM, rfl⟩) hrowM_le
  -- Lower bound: `2 * r ≤ wedgeSubspaceDim ω` via Dickson!
  have h2r_le_sub : 2 * r ≤ wedgeSubspaceDim ω := by
    have hne : {d : ℕ | ∃ W : Submodule F2 (Pairs n → F2),
        Module.finrank F2 W = d ∧
        ∃ M' : SkewMat (Pairs n), pi22 n M' = ω ∧ Submodule.span F2 (Set.range M'.val) ≤ W}.Nonempty :=
      ⟨_, W₀, rfl, M, hpiM, hrow_le_W₀⟩
    obtain ⟨W, hWdim, M', hpi', hleW⟩ := Nat.sInf_mem hne
    change Module.finrank F2 W = wedgeSubspaceDim ω at hWdim
    obtain ⟨r', u', v', hr', hM'eq⟩ := f2_alternating_matrix_dickson_decomp _ M' rfl
    have hrep : ∑ k : Fin r', extWedge22 (u' k) (v' k) = ω := by
      have := congrArg (pi22 n) hM'eq
      rw [hpi', map_sum] at this
      exact this.symm
    have hr_le_r' : r ≤ r' := Nat.sInf_le ⟨u', v', hrep⟩
    have h2r'_le : 2 * r' ≤ Module.finrank F2 W := by
      rw [hr']; exact Submodule.finrank_mono hleW
    omega
  omega

/-- Terracini secant dimension formula in characteristic 2:
`secDimChar2 n r = r * (2 * n.choose 2 - 3) - 2 * r * (r - 1)`. -/
def secDimChar2 (n r : ℕ) : ℕ :=
  r * (2 * n.choose 2 - 3) - 2 * r * (r - 1)

/-- **Exact Symplectic/Orthogonal Secant Defect & Thresholds `n = 16, 27` (Wave 9 Agent 1 Theorem 1B):**
1. Symplectic defect in char 2 (`dim Sp_{2r} - r * dim SL_2 = 2r(r - 1)`) equals orthogonal defect
   in char 0 (`dim O_{2r} - r * dim O_2 = 2r(r - 1)`), AND equals the Grassmann–skew bundle
   dimension `2r(M - 2r) + r(2r - 1) = r(2M - 3) - 2r(r - 1)` (`M = C(n, 2)`).
2. `n = 16` is the **EXACT** first dimension where `secDimChar2 n (n / 2) < n.choose 4`
   (`1784 < 1820`, while `n.choose 4 ≤ secDimChar2 n (n / 2)` for every `4 ≤ n ≤ 15`).
3. `n = 27` is the **EXACT** first dimension where `secDimChar2 n n < n.choose 4`
   (`17469 < 17550`, while `n.choose 4 ≤ secDimChar2 n n` for every `4 ≤ n ≤ 26`). -/
theorem symplectic_secant_defect_and_thresholds :
    (∀ r : ℕ, 1 ≤ r →
      r * (2 * r + 1) - 3 * r = 2 * r * (r - 1) ∧
      r * (2 * r - 1) - r = 2 * r * (r - 1)) ∧
    (∀ M r : ℕ, 1 ≤ r → 2 * r ≤ M →
      2 * r * (M - 2 * r) + r * (2 * r - 1) = r * (2 * M - 3) - 2 * r * (r - 1)) ∧
    (secDimChar2 16 8 = 1784 ∧ (16 : ℕ).choose 4 = 1820 ∧
      ∀ n ∈ Finset.Icc 4 15, n.choose 4 ≤ secDimChar2 n (n / 2)) ∧
    (secDimChar2 27 27 = 17469 ∧ (27 : ℕ).choose 4 = 17550 ∧
      ∀ n ∈ Finset.Icc 4 26, n.choose 4 ≤ secDimChar2 n n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have hge1 : 1 ≤ 2 * r - 1 := by omega
    have hr_le : r ≤ r * (2 * r - 1) := by simpa using Nat.mul_le_mul_left r hge1
    constructor
    · zify [hr, show 3 * r ≤ r * (2 * r + 1) by nlinarith]; ring
    · zify [hr, show 1 ≤ 2 * r by omega, hr_le]; ring
  · intro M r hr h2r
    have hM2 : 2 ≤ M := by omega
    have hsub1 : 3 ≤ 2 * M := by omega
    have hsub2 : 2 * r * (r - 1) ≤ r * (2 * M - 3) := by
      have : 2 * (r - 1) ≤ 2 * M - 3 := by omega
      calc 2 * r * (r - 1) = r * (2 * (r - 1)) := by ring
        _ ≤ r * (2 * M - 3) := Nat.mul_le_mul_left r this
    zify [hr, h2r, hsub1, hsub2, show 1 ≤ 2 * r by omega]
    ring
  · refine ⟨by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide⟩

/-- **Explicit Depth-2 Circuit for `Tr_{𝔽_{2^n}/𝔽_2}(x^{15})` with `q_2 ≤ n / 2` (Wave 9 Agent 1 Theorem 4.1):**
For **EVERY** integer `n ≥ 1`, there exists an explicit depth-2 `AndXorCircuit (GaloisField 2 n) s`
computing `x ↦ Algebra.trace F2 (GaloisField 2 n) (x ^ 15)` identically on ALL `2^n` inputs with
at most `n / 2` Layer-2 AND gates (`C.depthTwoGates.card ≤ n / 2`) — proving unconditionally that
NO method valid on `Tr(x^{15})` can ever exceed `q_2 = ⌊n / 2⌋`! -/
theorem tr15_depth2_circuit_q2_le_half_n {n : ℕ} (hn : 1 ≤ n) :
    ∃ (s : ℕ) (C : AndXorCircuit (GaloisField 2 n) s),
      HasDepthAtMost C 2 ∧
      C.depthTwoGates.card ≤ n / 2 ∧
      ∀ x : GaloisField 2 n, C.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ 15) := by
  classical
  let K := GaloisField 2 n
  have hfin : Module.finrank F2 K = n := GaloisField.finrank 2 (by omega)
  let b : Module.Basis (Fin n) F2 K := Module.finBasisOfFinrankEq F2 K hfin
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hsq_add : ∀ a c : K, (a + c) ^ 2 = a ^ 2 + c ^ 2 := fun a c => by
    calc (a + c) ^ 2 = a ^ 2 + (2 : K) * a * c + c ^ 2 := by ring
      _ = a ^ 2 + c ^ 2 := by rw [h2K]; ring
  have h4_add : ∀ a c : K, (a + c) ^ 4 = a ^ 4 + c ^ 4 := fun a c => by
    calc (a + c) ^ 4 = ((a + c) ^ 2) ^ 2 := by ring
      _ = (a ^ 2 + c ^ 2) ^ 2 := by rw [hsq_add]
      _ = (a ^ 2) ^ 2 + (c ^ 2) ^ 2 := hsq_add _ _
      _ = a ^ 4 + c ^ 4 := by ring
  have hsq_sum : ∀ (I : Finset (Fin n)) (f : Fin n → K),
      (∑ i ∈ I, f i) ^ 2 = ∑ i ∈ I, (f i) ^ 2 := by
    intro I f
    induction I using Finset.induction_on with
    | empty => simp
    | insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hsq_add, ih]
  have hf2_cases : ∀ c : F2, c = 0 ∨ c = 1 := fun c => by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsq_smul : ∀ (c : F2) (v : K), (c • v) ^ 2 = c • (v ^ 2) := fun c v => by
    rcases hf2_cases c with rfl | rfl <;> simp
  have h4_smul : ∀ (c : F2) (v : K), (c • v) ^ 4 = c • (v ^ 4) := fun c v => by
    rcases hf2_cases c with rfl | rfl <;> simp
  have h4_sum : ∀ (I : Finset (Fin n)) (f : Fin n → K),
      (∑ i ∈ I, f i) ^ 4 = ∑ i ∈ I, (f i) ^ 4 := by
    intro I f
    induction I using Finset.induction_on with
    | empty => simp
    | insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h4_add, ih]
  -- Step 1: Dickson decomposition of `Q₅(y) := Tr(y^5)` into `L₀(y) + ∑_{k < r} U_k(y) * V_k(y)` (`r ≤ n / 2`)!
  let Q₅ : K → F2 := fun y => Algebra.trace F2 K (y ^ 5)
  let B₅ : K → K → F2 := fun y z => Algebra.trace F2 K (y * z ^ 4 + z * y ^ 4)
  have hQ₅_polar : ∀ y z : K, Q₅ (y + z) + Q₅ y + Q₅ z = B₅ y z := fun y z => by
    dsimp only [Q₅, B₅]
    have hpow : (y + z) ^ 5 = y ^ 5 + z ^ 5 + (y * z ^ 4 + z * y ^ 4) := by
      calc (y + z) ^ 5 = (y + z) * (y + z) ^ 4 := by ring
        _ = (y + z) * (y ^ 4 + z ^ 4) := by rw [h4_add]
        _ = y ^ 5 + z ^ 5 + (y * z ^ 4 + z * y ^ 4) := by ring
    rw [hpow, map_add, map_add]
    calc Algebra.trace F2 K (y ^ 5) + Algebra.trace F2 K (z ^ 5) +
          Algebra.trace F2 K (y * z ^ 4 + z * y ^ 4) +
          Algebra.trace F2 K (y ^ 5) + Algebra.trace F2 K (z ^ 5)
        = (Algebra.trace F2 K (y ^ 5) + Algebra.trace F2 K (y ^ 5)) +
          (Algebra.trace F2 K (z ^ 5) + Algebra.trace F2 K (z ^ 5)) +
          Algebra.trace F2 K (y * z ^ 4 + z * y ^ 4) := by ring
      _ = Algebra.trace F2 K (y * z ^ 4 + z * y ^ 4) := by
          rw [f2_add_self, f2_add_self, zero_add, zero_add]
  let M₅ : SkewMat (Fin n) :=
    ⟨fun i j => B₅ (b i) (b j),
      ⟨fun i j => by dsimp only [B₅]; rw [add_comm (b i * (b j) ^ 4)],
       fun i => by
         dsimp only [B₅]
         have h0 : b i * (b i) ^ 4 + b i * (b i) ^ 4 = 0 := by
           calc b i * (b i) ^ 4 + b i * (b i) ^ 4 = (2 : K) * (b i * (b i) ^ 4) := by ring
             _ = 0 := by rw [h2K, zero_mul]
         rw [h0, map_zero]⟩⟩
  obtain ⟨r, u, v, h2r_rk, hM₅_eq⟩ := f2_alternating_matrix_dickson_decomp _ M₅ rfl
  have hr_le : r ≤ n / 2 := by
    have hle : Module.finrank F2 (Submodule.span F2 (Set.range M₅.val)) ≤ n := by
      have := Submodule.finrank_le (Submodule.span F2 (Set.range M₅.val))
      rwa [Module.finrank_fin_fun] at this
    omega
  let U : Fin r → (K →ₗ[F2] F2) := fun k => ∑ i : Fin n, u k i • b.coord i
  let V : Fin r → (K →ₗ[F2] F2) := fun k => ∑ i : Fin n, v k i • b.coord i
  have hB₅_expand : ∀ y z : K,
      B₅ y z = ∑ k : Fin r, (U k y * V k z + V k y * U k z) := fun y z => by
    have hB_bilin : B₅ y z = ∑ i : Fin n, ∑ j : Fin n, b.repr y i * b.repr z j * M₅.val i j := by
      have hy : y = ∑ i : Fin n, b.repr y i • b i := (b.sum_repr y).symm
      have hz : z = ∑ j : Fin n, b.repr z j • b j := (b.sum_repr z).symm
      have hy4 : y ^ 4 = ∑ i : Fin n, b.repr y i • (b i) ^ 4 := by
        conv_lhs => rw [hy]
        rw [h4_sum]; refine Finset.sum_congr rfl fun i _ => h4_smul _ _
      have hz4 : z ^ 4 = ∑ j : Fin n, b.repr z j • (b j) ^ 4 := by
        conv_lhs => rw [hz]
        rw [h4_sum]; refine Finset.sum_congr rfl fun j _ => h4_smul _ _
      dsimp only [B₅, M₅]
      have hterm1 : Algebra.trace F2 K (y * z ^ 4) =
          ∑ i : Fin n, ∑ j : Fin n, b.repr y i * b.repr z j * Algebra.trace F2 K (b i * (b j) ^ 4) := by
        conv_lhs => rw [hy, hz4, Finset.sum_mul]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
      have hterm2 : Algebra.trace F2 K (z * y ^ 4) =
          ∑ i : Fin n, ∑ j : Fin n, b.repr y i * b.repr z j * Algebra.trace F2 K (b j * (b i) ^ 4) := by
        conv_lhs => rw [hz, hy4, Finset.sum_mul]
        rw [map_sum]
        have h1 : (∑ j : Fin n, Algebra.trace F2 K ((b.repr z j • b j) * ∑ i : Fin n, b.repr y i • (b i) ^ 4)) =
            ∑ j : Fin n, ∑ i : Fin n, b.repr y i * b.repr z j * Algebra.trace F2 K (b j * (b i) ^ 4) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_mul_smul_comm, mul_comm (b.repr z j) (b.repr y i), map_smul, smul_eq_mul]
        rw [h1, Finset.sum_comm]
      rw [map_add, hterm1, hterm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, mul_add]
    rw [hB_bilin]
    have hM_entry : ∀ i j : Fin n, M₅.val i j = ∑ k : Fin r, (u k i * v k j + v k i * u k j) := fun i j => by
      have h1 := congrArg (fun M : SkewMat (Fin n) => M.val i j) hM₅_eq
      rw [h1, Submodule.coe_sum]
      simp [wedgeU, Finset.sum_apply]
    simp_rw [hM_entry, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin r, b.repr y i * b.repr z j * (u k i * v k j + v k i * u k j)) =
        ∑ k : Fin r, ∑ i : Fin n, ∑ j : Fin n, b.repr y i * b.repr z j * (u k i * v k j + v k i * u k j) := by
      trans ∑ j : Fin n, ∑ k : Fin r, ∑ i : Fin n, b.repr y i * b.repr z j * (u k i * v k j + v k i * u k j)
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hswap2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hUk : ∀ w : K, U k w = ∑ i : Fin n, u k i * b.repr w i := fun w => by
      simp [U, b.coord_apply]
    have hVk : ∀ w : K, V k w = ∑ j : Fin n, v k j * b.repr w j := fun w => by
      simp [V, b.coord_apply]
    rw [hUk y, hVk z, hVk y, hUk z, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Define the linear remainder `L₀(y) := Q₅(y) + ∑ k, U k y * V k y`!
  let L₀_fun : K → F2 := fun y => Q₅ y + ∑ k : Fin r, U k y * V k y
  have hL₀_zero : L₀_fun 0 = 0 := by
    dsimp only [L₀_fun, Q₅]
    have h05 : (0 : K) ^ 5 = 0 := by norm_num
    simp [h05]
  have hL₀_add : ∀ y z : K, L₀_fun (y + z) = L₀_fun y + L₀_fun z := fun y z => by
    dsimp only [L₀_fun]
    have hQ : Q₅ (y + z) = Q₅ y + Q₅ z + B₅ y z := by
      rw [← hQ₅_polar y z]
      calc Q₅ (y + z) = Q₅ (y + z) + (Q₅ y + Q₅ y) + (Q₅ z + Q₅ z) := by
            rw [f2_add_self, f2_add_self, add_zero, add_zero]
        _ = Q₅ y + Q₅ z + (Q₅ (y + z) + Q₅ y + Q₅ z) := by ring
    have hUV : (∑ k : Fin r, U k (y + z) * V k (y + z)) =
        (∑ k : Fin r, U k y * V k y) + (∑ k : Fin r, U k z * V k z) + B₅ y z := by
      rw [hB₅_expand y z, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_add, map_add]; ring
    rw [hQ, hUV]
    calc (Q₅ y + Q₅ z + B₅ y z) + ((∑ k : Fin r, U k y * V k y) + (∑ k : Fin r, U k z * V k z) + B₅ y z)
        = (Q₅ y + ∑ k : Fin r, U k y * V k y) + (Q₅ z + ∑ k : Fin r, U k z * V k z) +
            (B₅ y z + B₅ y z) := by ring
      _ = (Q₅ y + ∑ k : Fin r, U k y * V k y) + (Q₅ z + ∑ k : Fin r, U k z * V k z) := by
          rw [f2_add_self, add_zero]
  let L₀ : K →ₗ[F2] F2 :=
    { toFun := L₀_fun
      map_add' := hL₀_add
      map_smul' := fun c y => by rcases hf2_cases c with rfl | rfl <;> simp [hL₀_zero] }
  have hQ₅_eq : ∀ y : K, Q₅ y = L₀ y + ∑ k : Fin r, U k y * V k y := fun y => by
    change Q₅ y = (Q₅ y + ∑ k : Fin r, U k y * V k y) + ∑ k : Fin r, U k y * V k y
    rw [add_assoc, f2_add_self, add_zero]
  -- Step 2: Express `φ (x ^ 3)` using ONLY the fixed `C(n, 2)` depth-1 gates `x_i * x_j` (`i < j`)!
  let pairSet : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let linPart : (K →ₗ[F2] F2) → (K →ₗ[F2] F2) :=
    fun φ => ∑ i : Fin n, φ (b i * (b i) ^ 2) • b.coord i
  let pairCoeff : (K →ₗ[F2] F2) → (Fin n × Fin n) → F2 :=
    fun φ p => φ (b p.1 * (b p.2) ^ 2 + b p.2 * (b p.1) ^ 2)
  have hcube_eval : ∀ (φ : K →ₗ[F2] F2) (x : K),
      φ (x ^ 3) = linPart φ x + ∑ p ∈ pairSet, pairCoeff φ p * (b.repr x p.1 * b.repr x p.2) := fun φ x => by
    have hx : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
    have hx2 : x ^ 2 = ∑ j : Fin n, b.repr x j • (b j) ^ 2 := by
      conv_lhs => rw [hx]
      rw [hsq_sum]; refine Finset.sum_congr rfl fun j _ => hsq_smul _ _
    have hφx3 : φ (x ^ 3) = ∑ p : Fin n × Fin n,
        (b.repr x p.1 * b.repr x p.2) * φ (b p.1 * (b p.2) ^ 2) := by
      have h3 : x ^ 3 = (∑ i : Fin n, b.repr x i • b i) * (∑ j : Fin n, b.repr x j • (b j) ^ 2) := by
        calc x ^ 3 = x * x ^ 2 := by ring
          _ = (∑ i : Fin n, b.repr x i • b i) * (∑ j : Fin n, b.repr x j • (b j) ^ 2) := by
              conv_lhs => arg 1; rw [hx]
              conv_lhs => arg 2; rw [hx2]
      rw [h3, Fintype.sum_prod_type, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
    rw [hφx3]
    let D_eq : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 = p.2)
    let D_gt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
    have huniv_part : (Finset.univ : Finset (Fin n × Fin n)) = D_eq ∪ (pairSet ∪ D_gt) := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, D_eq, pairSet, D_gt, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint D_eq (pairSet ∪ D_gt) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have heq := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hlt | hgt
      · exact ne_of_lt (Finset.mem_filter.mp hlt).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp hgt).2 heq
    have hd2 : Disjoint pairSet D_gt := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [huniv_part, Finset.sum_union hd1, Finset.sum_union hd2]
    have hdiag_sum :
        (∑ p ∈ D_eq, (b.repr x p.1 * b.repr x p.2) * φ (b p.1 * (b p.2) ^ 2)) = linPart φ x := by
      have hbij :
          (∑ p ∈ D_eq, (b.repr x p.1 * b.repr x p.2) * φ (b p.1 * (b p.2) ^ 2)) =
          ∑ i : Fin n, (b.repr x i * b.repr x i) * φ (b i * (b i) ^ 2) := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h1
          have e1 := (Finset.mem_filter.mp hp₁).2
          have e2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h1 (e1.symm.trans (h1.trans e2))
        · intro i _
          exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro p hp
          have e := (Finset.mem_filter.mp hp).2
          rw [e]
      rw [hbij]
      simp only [linPart, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, b.coord_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : b.repr x i * b.repr x i = b.repr x i := by
        rcases hf2_cases (b.repr x i) with h | h <;> simp [h]
      rw [hsq, mul_comm]
    have hgt_sum :
        (∑ p ∈ D_gt, (b.repr x p.1 * b.repr x p.2) * φ (b p.1 * (b p.2) ^ 2)) =
        ∑ p ∈ pairSet, (b.repr x p.1 * b.repr x p.2) * φ (b p.2 * (b p.1) ^ 2) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ hEq
        exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
      · intro p hp
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
      · intro p _
        dsimp only; rw [mul_comm (b.repr x p.1) (b.repr x p.2)]
    rw [hdiag_sum, hgt_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [pairCoeff]
    rw [map_add]; ring
  -- Step 3: Build the explicit depth-2 `AndXorCircuit K (q₁ + r)`!
  set q₁ : ℕ := pairSet.card
  let eP : Fin q₁ ≃ pairSet := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let C : AndXorCircuit K (q₁ + r) :=
    { Lx := fun g =>
        if h : g.val < q₁ then b.coord (eP ⟨g.val, h⟩).val.1
        else linPart (U ⟨g.val - q₁, by omega⟩)
      Lp := fun g₁ g₂ =>
        if h1 : g₁.val < q₁ then 0
        else if h2 : g₂.val < q₁ then pairCoeff (U ⟨g₁.val - q₁, by omega⟩) (eP ⟨g₂.val, h2⟩).val
        else 0
      Lc := fun _ => 0
      Rx := fun g =>
        if h : g.val < q₁ then b.coord (eP ⟨g.val, h⟩).val.2
        else linPart (V ⟨g.val - q₁, by omega⟩)
      Rp := fun g₁ g₂ =>
        if h1 : g₁.val < q₁ then 0
        else if h2 : g₂.val < q₁ then pairCoeff (V ⟨g₁.val - q₁, by omega⟩) (eP ⟨g₂.val, h2⟩).val
        else 0
      Rc := fun _ => 0
      Ox := linPart L₀
      Op := fun g =>
        if h : g.val < q₁ then pairCoeff L₀ (eP ⟨g.val, h⟩).val else 1
      Oc := 0
      hLp := fun g₁ g₂ hle => by
        by_cases h1 : g₁.val < q₁
        · simp [h1]
        · have h2 : ¬ g₂.val < q₁ := by omega
          simp [h1, h2]
      hRp := fun g₁ g₂ hle => by
        by_cases h1 : g₁.val < q₁
        · simp [h1]
        · have h2 : ¬ g₂.val < q₁ := by omega
          simp [h1, h2] }
  -- Depth `≤ 2` witness and Layer-2 gate count `≤ r ≤ n / 2`!
  let depthW : Fin (q₁ + r) → ℕ := fun g => if g.val < q₁ then 1 else 2
  have hdepth_edge : ∀ i j : Fin (q₁ + r), (C.Lp i j ≠ 0 ∨ C.Rp i j ≠ 0) → depthW j < depthW i := by
    intro i j hdep
    have hi : ¬ i.val < q₁ := by
      intro hlt; rcases hdep with h | h <;> simp [C, hlt] at h
    have hj : j.val < q₁ := by
      by_contra hnot; rcases hdep with h | h <;> simp [C, hi, hnot] at h
    simp [depthW, hi, hj]
  have hdepth2 : HasDepthAtMost C 2 :=
    ⟨depthW, fun g => by by_cases h : g.val < q₁ <;> simp [depthW, h], hdepth_edge⟩
  have hcard_d2 : C.depthTwoGates.card ≤ n / 2 := by
    have hsub : C.depthTwoGates ⊆ Finset.univ.filter (fun g : Fin (q₁ + r) => q₁ ≤ g.val) := by
      intro g hg
      have hgd2 : C.gateDepth g = 2 := (Finset.mem_filter.mp hg).2
      have hleW : C.gateDepth g ≤ depthW g :=
        C.gateDepth_le_of_valid depthW (fun j => by by_cases h : j.val < q₁ <;> simp [depthW, h])
          hdepth_edge g
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
      by_contra hlt
      push Not at hlt
      simp [depthW, hlt] at hleW
      omega
    have hfilt_card : (Finset.univ.filter (fun g : Fin (q₁ + r) => q₁ ≤ g.val)).card = r := by
      have hbij : (Finset.univ.filter (fun g : Fin (q₁ + r) => q₁ ≤ g.val)).card =
          (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij
          (fun g hg => (⟨g.val - q₁, by
            have hq : q₁ ≤ g.val := (Finset.mem_filter.mp hg).2
            have hlt := g.isLt
            omega⟩ : Fin r)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro g₁ hg₁ g₂ hg₂ hEq
          have h1 : q₁ ≤ g₁.val := (Finset.mem_filter.mp hg₁).2
          have h2 : q₁ ≤ g₂.val := (Finset.mem_filter.mp hg₂).2
          have hv : g₁.val - q₁ = g₂.val - q₁ := congrArg Fin.val hEq
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨q₁ + k.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change q₁ ≤ q₁ + k.val; omega⟩, ?_⟩
          exact Fin.ext (by dsimp; omega)
      simpa using hbij
    exact le_trans (Finset.card_le_card hsub) (by rw [hfilt_card]; exact hr_le)
  -- Exact evaluation on Layer-1 gates, Layer-2 gates, and circuit output!
  have heval_L1 : ∀ (x : K) (a : Fin q₁),
      C.evalGate x ⟨a.val, by omega⟩ =
        b.repr x (eP a).val.1 * b.repr x (eP a).val.2 := fun x a => by
    rw [C.evalGate_eq]
    unfold AndXorCircuit.evalL AndXorCircuit.evalR
    have hLp0 : ∀ j : Fin (q₁ + r), C.Lp ⟨a.val, by omega⟩ j = 0 := fun j => by
      simp [C, a.isLt]
    have hRp0 : ∀ j : Fin (q₁ + r), C.Rp ⟨a.val, by omega⟩ j = 0 := fun j => by
      simp [C, a.isLt]
    simp [C, a.isLt, b.coord_apply]
  have hsum_L1 : ∀ (φ : K →ₗ[F2] F2) (x : K),
      (∑ g : Fin (q₁ + r),
        (if h : g.val < q₁ then pairCoeff φ (eP ⟨g.val, h⟩).val else 0) * C.evalGate x g) =
      ∑ p ∈ pairSet, pairCoeff φ p * (b.repr x p.1 * b.repr x p.2) := fun φ x => by
    have hsplit :
        (∑ g : Fin (q₁ + r),
          (if h : g.val < q₁ then pairCoeff φ (eP ⟨g.val, h⟩).val else 0) * C.evalGate x g) =
        ∑ a : Fin q₁, pairCoeff φ (eP a).val * C.evalGate x ⟨a.val, by omega⟩ := by
      rw [Fin.sum_univ_add]
      have hright :
          (∑ k : Fin r,
            (if h : (Fin.natAdd q₁ k).val < q₁ then pairCoeff φ (eP ⟨(Fin.natAdd q₁ k).val, h⟩).val else 0) *
              C.evalGate x (Fin.natAdd q₁ k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      rw [hright, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hcast : Fin.castAdd r a = ⟨a.val, by omega⟩ := Fin.ext rfl
      rw [hcast]
      simp [a.isLt]
    rw [hsplit]
    simp_rw [heval_L1]
    rw [← Finset.sum_coe_sort pairSet, ← eP.sum_comp]
  have heval_L2 : ∀ (x : K) (k : Fin r),
      C.evalGate x (Fin.natAdd q₁ k) = U k (x ^ 3) * V k (x ^ 3) := fun x k => by
    rw [C.evalGate_eq]
    unfold AndXorCircuit.evalL AndXorCircuit.evalR
    have hL : C.Lx (Fin.natAdd q₁ k) x +
        (∑ j : Fin (q₁ + r), C.Lp (Fin.natAdd q₁ k) j * C.evalGate x j) + C.Lc (Fin.natAdd q₁ k) =
        U k (x ^ 3) := by
      have hLx : C.Lx (Fin.natAdd q₁ k) x = linPart (U k) x := by simp [C]
      have hLc : C.Lc (Fin.natAdd q₁ k) = 0 := rfl
      have hLp : (∑ j : Fin (q₁ + r), C.Lp (Fin.natAdd q₁ k) j * C.evalGate x j) =
          ∑ p ∈ pairSet, pairCoeff (U k) p * (b.repr x p.1 * b.repr x p.2) := by
        rw [← hsum_L1 (U k) x]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < q₁ <;> simp [C, hj]
      rw [hLx, hLc, hLp, add_zero, hcube_eval]
    have hR : C.Rx (Fin.natAdd q₁ k) x +
        (∑ j : Fin (q₁ + r), C.Rp (Fin.natAdd q₁ k) j * C.evalGate x j) + C.Rc (Fin.natAdd q₁ k) =
        V k (x ^ 3) := by
      have hRx : C.Rx (Fin.natAdd q₁ k) x = linPart (V k) x := by simp [C]
      have hRc : C.Rc (Fin.natAdd q₁ k) = 0 := rfl
      have hRp : (∑ j : Fin (q₁ + r), C.Rp (Fin.natAdd q₁ k) j * C.evalGate x j) =
          ∑ p ∈ pairSet, pairCoeff (V k) p * (b.repr x p.1 * b.repr x p.2) := by
        rw [← hsum_L1 (V k) x]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < q₁ <;> simp [C, hj]
      rw [hRx, hRc, hRp, add_zero, hcube_eval]
    rw [hL, hR]
  have heval_C : ∀ x : K, C.eval x = Algebra.trace F2 K (x ^ 15) := fun x => by
    unfold AndXorCircuit.eval
    rw [Fin.sum_univ_add]
    have hleft :
        (∑ a : Fin q₁, C.Op (Fin.castAdd r a) * C.evalGate x (Fin.castAdd r a)) =
        ∑ p ∈ pairSet, pairCoeff L₀ p * (b.repr x p.1 * b.repr x p.2) := by
      have h1 : (∑ a : Fin q₁, C.Op (Fin.castAdd r a) * C.evalGate x (Fin.castAdd r a)) =
          ∑ a : Fin q₁, pairCoeff L₀ (eP a).val * (b.repr x (eP a).val.1 * b.repr x (eP a).val.2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcast : Fin.castAdd r a = ⟨a.val, by omega⟩ := Fin.ext rfl
        rw [hcast, heval_L1 x a]
        simp [C, a.isLt]
      rw [h1, ← Finset.sum_coe_sort pairSet, ← eP.sum_comp]
    have hright :
        (∑ k : Fin r, C.Op (Fin.natAdd q₁ k) * C.evalGate x (Fin.natAdd q₁ k)) =
        ∑ k : Fin r, U k (x ^ 3) * V k (x ^ 3) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [heval_L2 x k]
      simp [C]
    have hOx : C.Ox x = linPart L₀ x := rfl
    have hOc : C.Oc = 0 := rfl
    rw [hOx, hOc, hleft, hright, add_zero, ← add_assoc, ← hcube_eval L₀ x, ← hQ₅_eq (x ^ 3)]
    dsimp only [Q₅]
    have h15 : (x ^ 3) ^ 5 = x ^ 15 := by ring
    rw [h15]
  exact ⟨q₁ + r, C, hdepth2, hcard_d2, heval_C⟩

/-- **Theorem 2.5 (`char2_matrix_completion_equivalence_and_symplectic_defect_bound` — Wave 9 Agent 1 Theorems 1 & 4.1):**
Unified characteristic-2 matrix-completion, secant-defect, and `Tr(x^{15})` synthesis theorem:
1. Surjective projection `π : SkewMat (Pairs n) →ₗ[F2] (Quads n → F2)` with `π(M_{2,2}(ω)) = ω`
   and Kulkarni–Nomizu cross-term `T_{A, B} := M_{2,2}(A ∧ B) + (A ∧_U B) ∈ ker(π)`.
2. Exact collapse `wedgeSubspaceDim ω = 2 * wedge22Rank ω` and `skewCompletionRank ω = 2 * wedge22Rank ω`
   for EVERY `n` and EVERY `ω : Quads n → F2`.
3. Exact symplectic/orthogonal secant defect `2r(r - 1)` and exact first thresholds `n = 16`
   (`1784 < 1820`) for `R_{2,2}^∧ > n / 2` and `n = 27` (`17469 < 17550`) for `R_{2,2}^∧ > n`.
4. Explicit depth-2 `AndXorCircuit` for `Tr_{𝔽_{2^n}/𝔽_2}(x^{15})` achieving `q₂ ≤ n / 2` for
   EVERY `n ≥ 1`! -/
theorem char2_matrix_completion_equivalence_and_symplectic_defect_bound :
    (∀ n : ℕ, Function.Surjective (pi22 n) ∧
      (∀ ω : Quads n → F2, pi22 n (M22 n ω) = ω) ∧
      (∀ A B : Pairs n → F2, M22 n (extWedge22 A B) + wedgeU A B ∈ LinearMap.ker (pi22 n)) ∧
      (∀ ω : Quads n → F2,
        wedgeSubspaceDim ω = 2 * wedge22Rank ω ∧ skewCompletionRank ω = 2 * wedge22Rank ω)) ∧
    ((∀ r : ℕ, 1 ≤ r →
        r * (2 * r + 1) - 3 * r = 2 * r * (r - 1) ∧
        r * (2 * r - 1) - r = 2 * r * (r - 1)) ∧
      (secDimChar2 16 8 = 1784 ∧ (16 : ℕ).choose 4 = 1820 ∧
        ∀ n ∈ Finset.Icc 4 15, n.choose 4 ≤ secDimChar2 n (n / 2)) ∧
      (secDimChar2 27 27 = 17469 ∧ (27 : ℕ).choose 4 = 17550 ∧
        ∀ n ∈ Finset.Icc 4 26, n.choose 4 ≤ secDimChar2 n n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ (s : ℕ) (C : AndXorCircuit (GaloisField 2 n) s),
        HasDepthAtMost C 2 ∧
        C.depthTwoGates.card ≤ n / 2 ∧
        ∀ x : GaloisField 2 n, C.eval x = Algebra.trace F2 (GaloisField 2 n) (x ^ 15)) :=
  ⟨fun n => ⟨pi22_surjective n, pi22_M22 n, T_AB_mem_ker_pi22,
      char2_wedgeSubspaceDim_eq_two_mul_wedge22Rank⟩,
   ⟨symplectic_secant_defect_and_thresholds.1,
    symplectic_secant_defect_and_thresholds.2.2.1,
    symplectic_secant_defect_and_thresholds.2.2.2⟩,
   fun _ hn => tr15_depth2_circuit_q2_le_half_n hn⟩

end Char2MatrixCompletionAndDickson

end Part2_ExteriorAlgebraOverAnyRing

end ExteriorFourFormAndExactFormula
