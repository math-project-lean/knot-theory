import KnotHolonomy.ProofExecution20261113.OriginalMovingConcentrationUsesItsActualDeckOrbit
import KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau

noncomputable section
open Set Filter KnotHolonomy.FullContracts20261013
open scoped _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 7500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallCenteredChartsKeepTheirActualDeckDomains

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)

def ExpectedActualLocalRadiusSeparatesTheOriginalOffAxisDeckWindows : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (c : E4) (cap : ℝ), 0 < cap →
    let orbit := fun γ : ZMod ν => integerDeck ν (Int.ofNat γ.val) c
    ∃ r : ℝ, 0 < r ∧ r ≤ cap ∧
      (ASDGeometry.normalProjection c = 0 → ∀ k : ℤ, integerDeck ν k c = c) ∧
      (ASDGeometry.normalProjection c ≠ 0 →
        (∀ γ δ : ZMod ν, γ ≠ δ →
          Disjoint (Metric.closedBall (orbit γ) r) (Metric.closedBall (orbit δ) r)) ∧
        ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbit γ) r →
          ASDGeometry.normalProjection x ≠ 0)

def ExpectedActualSmallCenteredChartsTransportTheirPhysicalDeckDomains : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (x₀ z c : E4) (s r : ℝ),
    0 < s → 0 < r → ASDGeometry.normalProjection (z - x₀) = 0 →
    let ψ := fun x : E4 => z + s • x
    let orbit := fun γ : ZMod ν => integerDeck ν (Int.ofNat γ.val) c
    let orbitPhysical := fun γ : ZMod ν =>
      x₀ + integerDeck ν (Int.ofNat γ.val) (ψ c - x₀)
    (∀ γ : ZMod ν, ψ (orbit γ) = orbitPhysical γ ∧
      ψ '' Metric.closedBall (orbit γ) r = Metric.closedBall (orbitPhysical γ) (s * r)) ∧
    (∀ x : E4, ASDGeometry.normalProjection (ψ x - x₀) =
      s • ASDGeometry.normalProjection x) ∧
    (∀ γ δ : ZMod ν,
      Disjoint (Metric.closedBall (orbit γ) r) (Metric.closedBall (orbit δ) r) →
      Disjoint (Metric.closedBall (orbitPhysical γ) (s * r))
        (Metric.closedBall (orbitPhysical δ) (s * r))) ∧
    (∀ γ : ZMod ν,
      (∀ x ∈ Metric.closedBall (orbit γ) r, ASDGeometry.normalProjection x ≠ 0) →
      ∀ y ∈ Metric.closedBall (orbitPhysical γ) (s * r),
        ASDGeometry.normalProjection (y - x₀) ≠ 0)

def ExpectedActualSmallAxisLocalRescaleIntertwinesTheSameIntegerDeck : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (x₀ z c : E4) (s r : ℝ),
    ASDGeometry.normalProjection (z - x₀) = 0 →
    ASDGeometry.normalProjection c = 0 →
    let ψ := fun x : E4 => z + s • x
    let ψLocal := fun x : E4 => (z + s • c) + (s * r) • x
    (∀ x, ψ (c + r • x) = ψLocal x) ∧
    (∀ k : ℤ, integerDeck ν k (ψ c - x₀) = ψ c - x₀) ∧
    (∀ (k : ℤ) (x : E4),
      ψLocal (integerDeck ν k x) =
        x₀ + integerDeck ν k (ψLocal x - x₀))


open OriginalMovingConcentrationUsesItsActualDeckOrbit
  (the_actual_tangential_projection_gives_the_original_fixed_center
    the_same_actual_original_finite_deck_separates_its_moving_concentration)
open OriginalAxisRecenteringRetainsItsActualMovingPlateau
  (the_actual_fixed_axis_center_intertwines_its_integer_deck
    the_actual_affine_moving_plateau_ball_maps_to_its_original_ball)

private theorem deck_fixes_axis (ν : ℕ) [NeZero ν] (x : E4)
    (hx : ASDGeometry.normalProjection x = 0) :
    ∀ k : ℤ, integerDeck ν k x = x := by
  have h := the_actual_tangential_projection_gives_the_original_fixed_center ν (0 : E4) x
  have hDiff : x - ASDGeometry.tangentialProjection x =
      ASDGeometry.normalInclusion (ASDGeometry.normalProjection x) := by
    simpa only [zero_add, sub_zero] using h.2.1
  have hxTang : x = ASDGeometry.tangentialProjection x :=
    sub_eq_zero.mp (by rw [hDiff, hx, map_zero])
  intro k
  have hk : integerDeck ν k (ASDGeometry.tangentialProjection x) =
      ASDGeometry.tangentialProjection x := by
    simpa only [zero_add, sub_zero] using h.1 k
  rw [← hxTang] at hk
  exact hk

private theorem affine_normal_projection (x₀ z x : E4) (s : ℝ)
    (hz : ASDGeometry.normalProjection (z - x₀) = 0) :
    ASDGeometry.normalProjection (z + s • x - x₀) =
      s • ASDGeometry.normalProjection x := by
  have hReorder : z + s • x - x₀ = (z - x₀) + s • x := by abel
  rw [hReorder, map_add, map_smul, hz, zero_add]

theorem the_actual_local_radius_separates_the_original_off_axis_deck_windows :
    ExpectedActualLocalRadiusSeparatesTheOriginalOffAxisDeckWindows := by
  intro ν hν c cap hcap orbit
  by_cases hAxis : ASDGeometry.normalProjection c = 0
  · exact ⟨cap, hcap, le_rfl, deck_fixes_axis ν c, fun h => (h hAxis).elim⟩
  let ρ : ℕ → ℝ := fun n => cap * (1 / 2 : ℝ) ^ n
  have hρ (n : ℕ) : 0 < ρ n := mul_pos hcap (pow_pos (by norm_num) n)
  have hρcap (n : ℕ) : ρ n ≤ cap := by
    have hPow : (1 / 2 : ℝ) ^ n ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    simpa only [ρ, mul_one] using mul_le_mul_of_nonneg_left hPow hcap.le
  rcases the_same_actual_original_finite_deck_separates_its_moving_concentration
      ν (0 : E4) (fun _ => c) ρ hρ with ⟨f, C, hf, _, _, hBound⟩ | ⟨_, hSep⟩
  · have hPow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hRhoZero : Tendsto ρ atTop (𝓝 0) := by
      simpa only [ρ, mul_zero] using (tendsto_const_nhds (x := cap)).mul hPow
    have hSmall : Tendsto (fun n => C * ρ (f n)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := C)).mul (hRhoZero.comp hf.tendsto_atTop)
    obtain ⟨n, hn⟩ := (hSmall.eventually_lt_const (norm_pos_iff.mpr hAxis)).exists
    have hDist : ‖c - (0 + ASDGeometry.tangentialProjection (c - 0))‖ =
        ‖ASDGeometry.normalProjection c‖ := by
      simpa only [sub_zero] using
        (the_actual_tangential_projection_gives_the_original_fixed_center ν (0 : E4) c).2.2
    have hUpper : ‖ASDGeometry.normalProjection c‖ ≤ C * ρ (f n) := by
      rw [← hDist]
      exact hBound n
    exact (not_lt_of_ge hUpper hn).elim
  · obtain ⟨n, hn⟩ := (hSep 1 zero_le_one).exists
    refine ⟨ρ n, hρ n, hρcap n, deck_fixes_axis ν c, fun _ => ?_⟩
    simpa only [orbit, zero_add, sub_zero, one_mul] using hn

theorem the_same_actual_small_centered_charts_transport_their_physical_deck_domains :
    ExpectedActualSmallCenteredChartsTransportTheirPhysicalDeckDomains := by
  intro ν hν x₀ z c s r hs _ hz ψ orbit orbitPhysical
  have hOrbit (γ : ZMod ν) : ψ (orbit γ) = orbitPhysical γ ∧
      ψ '' Metric.closedBall (orbit γ) r = Metric.closedBall (orbitPhysical γ) (s * r) := by
    have hDeck : ψ (orbit γ) = orbitPhysical γ :=
      the_actual_fixed_axis_center_intertwines_its_integer_deck ν x₀ z s
        (deck_fixes_axis ν (z - x₀) hz) (Int.ofNat γ.val) c
    have hCenter : s⁻¹ • (ψ (orbit γ) - z) = orbit γ := by
      dsimp only [ψ]
      rw [add_comm z, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have hRadius : s * r / s = r := by
      rw [mul_comm, mul_div_cancel_right₀ _ hs.ne']
    have hImage :=
      the_actual_affine_moving_plateau_ball_maps_to_its_original_ball
        (ψ (orbit γ)) z (s * r) s hs
    change ψ '' Metric.closedBall (s⁻¹ • (ψ (orbit γ) - z)) (s * r / s) =
      Metric.closedBall (ψ (orbit γ)) (s * r) at hImage
    rw [hCenter, hRadius, hDeck] at hImage
    exact ⟨hDeck, hImage⟩
  have hNormal (x : E4) :
      ASDGeometry.normalProjection (ψ x - x₀) = s • ASDGeometry.normalProjection x :=
    affine_normal_projection x₀ z x s hz
  have hInject : Function.Injective ψ := by
    intro x y hxy
    have hScale : s • x = s • y := add_left_cancel hxy
    have hUnscale := congrArg (fun v : E4 => s⁻¹ • v) hScale
    simpa only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using hUnscale
  refine ⟨hOrbit, hNormal, ?_, ?_⟩
  · intro γ δ hDisjoint
    rw [← (hOrbit γ).2, ← (hOrbit δ).2]
    exact Set.disjoint_image_of_injective hInject hDisjoint
  · intro γ hOff y hy
    rw [← (hOrbit γ).2] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hNormal x]
    exact smul_ne_zero hs.ne' (hOff x hx)

theorem the_actual_small_axis_local_rescale_intertwines_the_same_integer_deck :
    ExpectedActualSmallAxisLocalRescaleIntertwinesTheSameIntegerDeck := by
  intro ν hν x₀ z c s r hz hc ψ ψLocal
  have hCenter : ASDGeometry.normalProjection (ψ c - x₀) = 0 := by
    rw [affine_normal_projection x₀ z c s hz, hc, smul_zero]
  have hFixed := deck_fixes_axis ν (ψ c - x₀) hCenter
  refine ⟨?_, hFixed, ?_⟩
  · intro x
    dsimp only [ψ, ψLocal]
    rw [smul_add, smul_smul, add_assoc]
  · exact the_actual_fixed_axis_center_intertwines_its_integer_deck
      ν x₀ (ψ c) (s * r) hFixed


end KnotHolonomy.ProofExecution20261113.OriginalSmallCenteredChartsKeepTheirActualDeckDomains
