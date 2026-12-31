import KnotHolonomy.ProofExecution20261113.DiracCountingFromExactFiniteRankGraphApproximation
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.SameDiracQuarticSpectralCountFromExactApproximation

universe u v

open Set
open LinearMap
open Module
open Submodule
open Complex
open scoped BigOperators
open scoped Topology
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 600000

run_cmd Lean.logInfo "B492_ACTUAL_FINITE_RANK_PARENT"

theorem original_same_dirac_spectral_band_is_finite_with_quartic_count :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (I : Type v) [DecidableEq I]
      (D : H →ₗ.[ℂ] H) (b : I → H) (ev : I → ℝ),
      Orthonormal ℂ b →
      (∀ i : I, (b i, (ev i : ℂ) • b i) ∈ D.graph) →
      let G := D.graph;
      let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL;
      ∀ (m : ℕ) (C : ℝ), 0 ≤ C →
      ∀ (A : ℕ → G →L[ℂ] H), (∀ r : ℕ, FiniteDimensional ℂ (A r).range) →
      (∀ r : ℕ, 1 ≤ r →
        Module.finrank ℂ (A r).range ≤ m * (2 * r + 1) ^ 4) →
      (∀ r : ℕ, 1 ≤ r → ∀ w : G, ‖j w - A r w‖ ≤ (C / (r : ℝ)) * ‖w‖) →
      ∀ Λ : ℝ, 0 ≤ Λ →
        let band : Set I := {i | |ev i| ≤ Λ};
        band.Finite ∧
          (band.ncard : ℝ) ≤ (m : ℝ) * (4 * C + 5) ^ 4 * (1 + Λ) ^ 4 := by
  intro H _ _ I _ D b ev hb hGraph G j m C hC A hDim hRank hApprox Λ hΛ band
  let t : ℝ := 1 + Λ
  have ht : 1 ≤ t := by
    change 1 ≤ 1 + Λ
    linarith only [hΛ]
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  let x : ℝ := 2 * C * t + 1
  have hx : 0 < x := by
    change 0 < 2 * C * t + 1
    linarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) ht0]
  let r : ℕ := Nat.ceil x
  have hr : 1 ≤ r := Nat.one_le_ceil_iff.mpr hx
  have hrPos : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_lt_of_lt hr)
  have hLower : x ≤ (r : ℝ) := Nat.le_ceil x
  have hProduct : C * t < (r : ℝ) := by
    change 2 * C * t + 1 ≤ (r : ℝ) at hLower
    linarith only [hLower, mul_nonneg hC ht0]
  have hSmall : (C / (r : ℝ)) * (1 + Λ) < 1 := by
    change C / (r : ℝ) * t < 1
    rw [div_mul_eq_mul_div]
    exact (div_lt_one hrPos).2 hProduct
  have hε : 0 ≤ C / (r : ℝ) := div_nonneg hC hrPos.le
  let countBound : ℕ := m * (2 * r + 1) ^ 4
  have hCount (V : Finset I) (hV : (V : Set I) ⊆ band) : V.card ≤ countBound := by
    have hRankV :=
      @DiracCountingFromExactFiniteRankGraphApproximation.original_same_dirac_finite_band_card_le_approximation_rank
        H _ _ I _ D b ev hb hGraph (A r) (hDim r) Λ (C / (r : ℝ)) hΛ hε hSmall (hApprox r hr) V
        (fun i hi => hV hi)
    exact hRankV.trans (hRank r hr)
  have hFinite : band.Finite := by
    by_contra hNotFinite
    have hInfinite : band.Infinite := hNotFinite
    obtain ⟨V, hV, hCardV⟩ := hInfinite.exists_subset_card_eq
      (countBound + 1)
    have hBad := hCount V hV
    rw [hCardV] at hBad
    exact (Nat.lt_succ_self countBound).not_ge hBad
  refine ⟨hFinite, ?_⟩
  have hCard : band.ncard ≤ countBound := by
    rw [Set.ncard_eq_toFinset_card band hFinite]
    exact hCount hFinite.toFinset (fun _ hi => (hFinite.mem_toFinset).mp hi)
  have hUpper : (r : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hRadius : 2 * (r : ℝ) + 1 ≤ (4 * C + 5) * t := by
    change (r : ℝ) < (2 * C * t + 1) + 1 at hUpper
    linarith only [hUpper, ht]
  have hBase : 0 ≤ 2 * (r : ℝ) + 1 := by positivity
  have hPow := pow_le_pow_left₀ hBase hRadius 4
  have hCountReal : (band.ncard : ℝ) ≤ (m : ℝ) * (2 * (r : ℝ) + 1) ^ 4 := by
    change band.ncard ≤ m * (2 * r + 1) ^ 4 at hCard
    exact_mod_cast hCard
  calc
    (band.ncard : ℝ) ≤ (m : ℝ) * (2 * (r : ℝ) + 1) ^ 4 := hCountReal
    _ ≤ (m : ℝ) * ((4 * C + 5) * t) ^ 4 := mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg m)
    _ = (m : ℝ) * (4 * C + 5) ^ 4 * (1 + Λ) ^ 4 := by
      rw [mul_pow, mul_assoc]

end KnotHolonomy.ProofExecution20261113.SameDiracQuarticSpectralCountFromExactApproximation

run_cmd Lean.logInfo "B492_SOURCE_EOF"
