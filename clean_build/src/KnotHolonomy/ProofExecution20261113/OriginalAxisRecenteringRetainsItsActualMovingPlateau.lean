import KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy
import KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombKeepsItsCommonEnergyAndW16

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology ENNReal ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)

def ExpectedActualFixedAxisCenterIntertwinesItsIntegerDeck : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (x₀ z : E4) (s : ℝ),
    (∀ k : ℤ, integerDeck ν k (z - x₀) = z - x₀) →
    ∀ (k : ℤ) (x : E4),
      z + s • integerDeck ν k x = x₀ + integerDeck ν k (z + s • x - x₀)

def ExpectedActualAffineMovingPlateauBallMapsToItsOriginalBall : Prop :=
  ∀ (y z : E4) (r s : ℝ), 0 < s →
    let ψ := fun x : E4 => z + s • x
    let u := s⁻¹ • (y - z)
    ψ '' Metric.closedBall u (r / s) = Metric.closedBall y r

def ExpectedActualAxisShiftRetainsItsOriginalPositivePlateau : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (x₀ : E4) (y z : ℕ → E4) (ρ : ℕ → ℝ)
    (e : ℕ → E4 → ℝ) (R C α : ℝ),
    0 < R → 0 ≤ C → 0 < α →
    Tendsto y atTop (𝓝 x₀) → Tendsto ρ atTop (𝓝 0) → (∀ n, 0 < ρ n) →
    (∀ n k, integerDeck ν k (z n - x₀) = z n - x₀) →
    (∀ n, ‖y n - z n‖ ≤ C * ρ n) →
    (∀ n, Integrable (e n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ e n x) →
    (∀ n, (∫ x in Metric.closedBall (y n) (ρ n), e n x) = α) →
    (∀ n (w : E4), w ∈ Metric.closedBall x₀ R → ∀ τ ≤ ρ n,
      ((volume : Measure E4).withDensity (fun a => ENNReal.ofReal (e n a)))
        (Metric.closedBall w τ) ≤ ENNReal.ofReal α) →
    let L : ℝ := 8 * (C + 1)
    let s := fun n => L * ρ n
    let u := fun n => (s n)⁻¹ • (y n - z n)
    let ψ := fun n (x : E4) => z n + s n • x
    let eStage := fun n (x : E4) => s n ^ 4 * e n (ψ n x)
    let P := fun n => Metric.closedBall (u n) L⁻¹
    Tendsto z atTop (𝓝 x₀) ∧ (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
    (∀ n k x, ψ n (integerDeck ν k x) = x₀ + integerDeck ν k (ψ n x - x₀)) ∧
    (∀ n, P n ⊆ Metric.closedBall (0 : E4) (1 / 8) ∧ P n ⊆ Ball) ∧
    (∀ n, Integrable (eStage n) (volume : Measure E4) ∧
      ∀ Q : Set E4, MeasurableSet Q →
        (∫ x in Q, eStage n x) = (∫ x in ψ n '' Q, e n x)) ∧
    (∀ n, ψ n '' P n = Metric.closedBall (y n) (ρ n) ∧
      (∫ x in P n, eStage n x) = α) ∧
    (∀ K : Set E4, IsCompact K → ∀ᶠ n in atTop, ∀ w ∈ K, ∀ τ ≤ L⁻¹,
      (∫ x in Metric.closedBall w τ, eStage n x) ≤ α) ∧
    ∃ (k : ℕ → ℕ) (uLim : E4), StrictMono k ∧
      Tendsto (u ∘ k) atTop (𝓝 uLim) ∧
      Metric.closedBall uLim L⁻¹ ⊆ Metric.closedBall (0 : E4) (1 / 8)

set_option Elab.async false

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
open private affineHomeomorph affine_distance from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

theorem the_actual_fixed_axis_center_intertwines_its_integer_deck :
    ExpectedActualFixedAxisCenterIntertwinesItsIntegerDeck := by
  intro ν hν x₀ z s hFixed k x
  obtain ⟨O, hO, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν 0
  let γ := Multiplicative.ofAdd (k : ZMod ν)
  have hRead (w : E4) : O γ w = integerDeck ν k w := hO k w
  rw [← hRead x, ← hRead (z + s • x - x₀)]
  have hReorder : z + s • x - x₀ = (z - x₀) + s • x := by abel
  rw [hReorder, map_add, map_smul, hRead (z - x₀), hFixed k]
  abel

private theorem affine_image_closedBall (z w : E4) (s r : ℝ) (hs : 0 < s) :
    let ψ := fun x : E4 => z + s • x
    ψ '' Metric.closedBall w r = Metric.closedBall (ψ w) (s * r) := by
  intro ψ
  have hSurj : Function.Surjective ψ := (affineHomeomorph z s hs.ne').surjective
  have hPreimage : ψ ⁻¹' Metric.closedBall (ψ w) (s * r) = Metric.closedBall w r := by
    ext x
    change dist (ψ x) (ψ w) ≤ s * r ↔ dist x w ≤ r
    rw [affine_distance z s hs x w]
    exact mul_le_mul_iff_of_pos_left hs
  rw [← hPreimage, Set.image_preimage_eq _ hSurj]

theorem the_actual_affine_moving_plateau_ball_maps_to_its_original_ball :
    ExpectedActualAffineMovingPlateauBallMapsToItsOriginalBall := by
  intro y z r s hs ψ u
  have hCenter : ψ u = y := by
    change z + s • (s⁻¹ • (y - z)) = y
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  have hRadius : s * (r / s) = r := by
    rw [mul_comm, div_mul_cancel₀ _ hs.ne']
  have hImage := affine_image_closedBall z u s (r / s) hs
  change ψ '' Metric.closedBall u (r / s) = Metric.closedBall (ψ u) (s * (r / s)) at hImage
  simpa only [hCenter, hRadius] using hImage

theorem the_same_actual_axis_shift_retains_its_original_positive_plateau :
    ExpectedActualAxisShiftRetainsItsOriginalPositivePlateau := by
  intro ν hν x₀ y z ρ e R C α hR hC hα hy hρ hρPos hFixed hOffset hIntegrable hNonneg
    hPlateau hSmall L s u ψ eStage P
  have hL : 0 < L := by
    change 0 < 8 * (C + 1)
    positivity
  have hScale (n : ℕ) : 0 < s n := mul_pos hL (hρPos n)
  have hScaleLim : Tendsto s atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
    simpa only [s, mul_zero] using hConst.mul hρ
  have hz : Tendsto z atTop (𝓝 x₀) := by
    have hConst : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
    have hOffsetLim : Tendsto (fun n => C * ρ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hConst.mul hρ
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hy (ε / 2) (half_pos hε),
      hOffsetLim.eventually_lt_const (half_pos hε)] with n hyn hon
    have hDisplacement : dist (z n) (y n) ≤ C * ρ n := by
      rw [dist_comm, dist_eq_norm]
      exact hOffset n
    exact (dist_triangle _ (y n) _).trans_lt (by linarith)
  have hRadius (n : ℕ) : s n * L⁻¹ = ρ n := by
    change (L * ρ n) * L⁻¹ = ρ n
    rw [mul_comm L, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
  have hOffsetScaled (n : ℕ) : ‖u n‖ ≤ C / L := by
    change ‖(s n)⁻¹ • (y n - z n)‖ ≤ C / L
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hScale n).le)]
    calc
      _ ≤ (s n)⁻¹ * (C * ρ n) := mul_le_mul_of_nonneg_left (hOffset n) (inv_nonneg.mpr (hScale n).le)
      _ = C / L := by
        apply (eq_div_iff hL.ne').2
        have hCancel : (s n)⁻¹ * s n = 1 := inv_mul_cancel₀ (hScale n).ne'
        calc
          (s n)⁻¹ * (C * ρ n) * L = C * ((s n)⁻¹ * (L * ρ n)) := by ring
          _ = C := by change C * ((s n)⁻¹ * s n) = C; rw [hCancel, mul_one]
  have hTotalRadius : C / L + L⁻¹ = 1 / 8 := by
    calc
      _ = (C + 1) / L := by ring
      _ = _ := by
        symm
        apply (eq_div_iff hL.ne').2
        change (1 / 8 : ℝ) * (8 * (C + 1)) = C + 1
        ring
  have hInner (w : E4) (hw : ‖w‖ ≤ C / L) :
      Metric.closedBall w L⁻¹ ⊆ Metric.closedBall (0 : E4) (1 / 8) := by
    intro x hx
    have hDist : dist x w ≤ L⁻¹ := Metric.mem_closedBall.1 hx
    apply Metric.mem_closedBall.2
    calc
      dist x 0 ≤ dist x w + dist w 0 := dist_triangle _ _ _
      _ ≤ L⁻¹ + C / L := add_le_add hDist (by simpa only [dist_zero_right] using hw)
      _ = 1 / 8 := (add_comm _ _).trans hTotalRadius
  have hStage (n : ℕ) :
      Integrable (eStage n) (volume : Measure E4) ∧ ∀ Q : Set E4, MeasurableSet Q →
        (∫ x in Q, eStage n x) = (∫ x in ψ n '' Q, e n x) :=
    the_actual_affine_quartic_mass_uses_its_own_image (e n) (z n) (s n) (hScale n) (hIntegrable n)
  refine ⟨hz, hScale, hScaleLim,
    fun n k x => the_actual_fixed_axis_center_intertwines_its_integer_deck
      ν x₀ (z n) (s n) (hFixed n) k x,
    fun n => ⟨hInner (u n) (hOffsetScaled n),
      (hInner (u n) (hOffsetScaled n)).trans (Metric.closedBall_subset_ball (by norm_num))⟩,
    hStage, ?_, ?_, ?_⟩
  · intro n
    have hRadius' : ρ n / s n = L⁻¹ := (div_eq_iff (hScale n).ne').2 (by
      rw [mul_comm]
      exact (hRadius n).symm)
    have hImage : ψ n '' P n = Metric.closedBall (y n) (ρ n) := by
      have hBall := the_actual_affine_moving_plateau_ball_maps_to_its_original_ball
        (y n) (z n) (ρ n) (s n) (hScale n)
      change ψ n '' Metric.closedBall (u n) (ρ n / s n) = Metric.closedBall (y n) (ρ n) at hBall
      rwa [hRadius'] at hBall
    exact ⟨hImage, ((hStage n).2 (P n) measurableSet_closedBall).trans
      (by rw [hImage]; exact hPlateau n)⟩
  · intro K hK
    obtain ⟨M, hM, hKM⟩ := hK.isBounded.subset_ball_lt (0 : ℝ) (0 : E4)
    have hMConst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
    have hProductLim : Tendsto (fun n => s n * M) atTop (𝓝 0) := by
      simpa only [zero_mul] using hScaleLim.mul hMConst
    filter_upwards [Metric.tendsto_nhds.1 hz (R / 2) (half_pos hR),
      hProductLim.eventually_lt_const (half_pos hR)] with n hnCenter hnScale
    intro w hw τ hτ
    have hwNorm : ‖w‖ ≤ M := by
      have hwDist := Metric.mem_ball.1 (hKM hw)
      simpa only [dist_zero_right] using hwDist.le
    have hCenter : ψ n w ∈ Metric.closedBall x₀ R := by
      apply Metric.mem_closedBall.2
      have hDisplacement : dist (ψ n w) (z n) ≤ s n * M := by
        have hDist : dist (ψ n w) (z n) = s n * ‖w‖ := by
          simpa only [ψ, smul_zero, add_zero, dist_zero_right] using
            affine_distance (z n) (s n) (hScale n) w (0 : E4)
        rw [hDist]
        exact mul_le_mul_of_nonneg_left hwNorm (hScale n).le
      exact (dist_triangle _ (z n) _).trans (by linarith)
    have hSmallRadius : s n * τ ≤ ρ n :=
      (mul_le_mul_of_nonneg_left hτ (hScale n).le).trans_eq (hRadius n)
    have hImage := affine_image_closedBall (z n) w (s n) τ (hScale n)
    change ψ n '' Metric.closedBall w τ = Metric.closedBall (ψ n w) (s n * τ) at hImage
    rw [(hStage n).2 _ measurableSet_closedBall, hImage]
    have hMass := hSmall n (ψ n w) hCenter (s n * τ) hSmallRadius
    rw [withDensity_apply _ measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal (hIntegrable n).integrableOn
        (Eventually.of_forall (hNonneg n))] at hMass
    exact (ENNReal.ofReal_le_ofReal_iff hα.le).1 hMass
  · have hCenters : ∀ n, u n ∈ Metric.closedBall (0 : E4) (C / L) := by
      intro n
      exact Metric.mem_closedBall.2 (by simpa only [dist_zero_right] using hOffsetScaled n)
    obtain ⟨uLim, hLim, k, hk, ht⟩ :=
      (isCompact_closedBall (0 : E4) (C / L)).tendsto_subseq hCenters
    have hLimNorm : ‖uLim‖ ≤ C / L := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hLim
    exact ⟨k, uLim, hk, ht, hInner uLim hLimNorm⟩


end KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau
