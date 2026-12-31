import KnotHolonomy.ProofExecution20261113.OriginalSmallAxisChartsDetectTheirActualPlateauMass

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)

def ExpectedActualAffineImagesEnterTheSamePhysicalNeighborhood : Prop :=
  ∀ (x₀ : E4) (U : Set E4) (R : ℝ) (Y : ℕ → E4) (r : ℕ → ℝ),
    IsOpen U → x₀ ∈ U → 0 < R →
    Tendsto Y atTop (𝓝 x₀) → Tendsto r atTop (𝓝 0) →
    ∀ (K : Set E4), IsCompact K →
      ∀ᶠ n in atTop, (fun x : E4 => Y n + r n • x) '' K ⊆ U ∩ Metric.closedBall x₀ R

def ExpectedActualSelectedRescaleKeepsItsUniformSmallBallMass : Prop :=
  ∀ (x₀ : E4) (U : Set E4) (R α : ℝ) (Y : ℕ → E4) (r ρ : ℕ → ℝ)
    (e : ℕ → E4 → ℝ) (ι : ℕ → ℕ),
    let ψ := fun n (x : E4) => Y n + r n • x
    let g := fun n x => (r n)^4 * e (ι n) (ψ n x)
    let measure := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
    IsOpen U → x₀ ∈ U → 0 < R → 0 < α →
    Tendsto Y atTop (𝓝 x₀) → Tendsto r atTop (𝓝 0) →
    (∀ n, 0 < r n ∧ r n ≤ 8 * ρ n) →
    (∀ n, Integrable (e n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ e n x) →
    (∀ n w, w ∈ Metric.closedBall x₀ R → ∀ h ≤ ρ n,
      measure (ι n) (Metric.closedBall w h) ≤ ENNReal.ofReal α) →
    (∀ n, Integrable (g n) (volume : Measure E4)) ∧
    (∀ n (Q : Set E4), MeasurableSet Q →
      (∫ x in Q, g n x) = (∫ x in ψ n '' Q, e (ι n) x)) ∧
    (∀ n c h, ψ n '' Metric.closedBall c h = Metric.closedBall (ψ n c) (r n * h)) ∧
    ∀ (K : Set E4), IsCompact K →
      ∀ᶠ n in atTop, ∀ c ∈ K, ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 8 →
        ψ n '' Metric.closedBall c h ⊆ U ∩ Metric.closedBall x₀ R ∧
        (∫ x in Metric.closedBall c h, g n x) =
          (∫ x in Metric.closedBall (ψ n c) (r n * h), e (ι n) x) ∧
        measure (ι n) (Metric.closedBall (ψ n c) (r n * h)) ≤ ENNReal.ofReal α ∧
        (∫ x in Metric.closedBall c h, g n x) ≤ α

def ExpectedActualSelectedRescaleHasItsFiniteGoodBallWindows : Prop :=
  ∀ (x₀ : E4) (U : Set E4) (R α : ℝ) (Y : ℕ → E4) (r ρ : ℕ → ℝ)
    (e : ℕ → E4 → ℝ) (ι : ℕ → ℕ),
    let ψ := fun n (x : E4) => Y n + r n • x
    let g := fun n x => (r n)^4 * e (ι n) (ψ n x)
    let measure := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
    IsOpen U → x₀ ∈ U → 0 < R → 0 < α →
    Tendsto Y atTop (𝓝 x₀) → Tendsto r atTop (𝓝 0) →
    (∀ n, 0 < r n ∧ r n ≤ 8 * ρ n) →
    (∀ n, Integrable (e n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ e n x) →
    (∀ n w, w ∈ Metric.closedBall x₀ R → ∀ h ≤ ρ n,
      measure (ι n) (Metric.closedBall w h) ≤ ENNReal.ofReal α) →
    ∀ (K : Set E4) (radius : E4 → ℝ), IsCompact K →
      (∀ c ∈ K, 0 < radius c ∧ radius c ≤ 1 / 8) →
      ∃ centers : Finset E4, (centers : Set E4) ⊆ K ∧
        (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) ∧
        K ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
        (∀ᶠ n in atTop, ∀ c ∈ centers,
          ψ n '' Metric.closedBall c (radius c) ⊆ U ∩ Metric.closedBall x₀ R ∧
          (∫ x in Metric.closedBall c (radius c), g n x) ≤ α) ∧
        (∀ᶠ n in atTop, (∫ x in K, g n x) ≤ (centers.card : ℝ) * α)

set_option Elab.async false

open OriginalSmallAxisChartsDetectTheirActualPlateauMass
  (the_actual_small_full_charts_have_a_finite_protected_core_cover)
open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
open private affine_image_closedBall from
  KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau
open private setIntegral_finset_biUnion_le_sum from
  KnotHolonomy.ProofExecution20261113.OriginalSmallAxisChartsDetectTheirActualPlateauMass

theorem the_actual_affine_images_enter_the_same_physical_neighborhood :
    ExpectedActualAffineImagesEnterTheSamePhysicalNeighborhood := by
  intro x₀ U R Y r hU hx₀ hR hY hr K hK
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let ε := min δ R
  have hε : 0 < ε := lt_min hδ hR
  obtain ⟨M, hKM⟩ := hK.isBounded.subset_ball (0 : E4)
  have hMConst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
  have hScale : Tendsto (fun n => ‖r n‖ * M) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hr.norm.mul hMConst
  filter_upwards [Metric.tendsto_nhds.1 hY (ε / 2) (half_pos hε),
    hScale.eventually_lt_const (half_pos hε)] with n hnCenter hnScale
  rintro z ⟨x, hx, rfl⟩
  have hxNorm : ‖x‖ ≤ M := by
    have hxDist := Metric.mem_ball.1 (hKM hx)
    simpa only [dist_zero_right] using hxDist.le
  have hDisplacement : dist (Y n + r n • x) (Y n) ≤ ‖r n‖ * M := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact mul_le_mul_of_nonneg_left hxNorm (norm_nonneg _)
  have hNear : dist (Y n + r n • x) x₀ < ε :=
    (dist_triangle _ (Y n) _).trans_lt (by linarith)
  exact ⟨hδU (Metric.mem_ball.2 (hNear.trans_le (min_le_left _ _))),
    Metric.mem_closedBall.2 (hNear.le.trans (min_le_right _ _))⟩

theorem the_same_actual_selected_rescale_keeps_its_uniform_small_ball_mass :
    ExpectedActualSelectedRescaleKeepsItsUniformSmallBallMass := by
  intro x₀ U R α Y r ρ e ι ψ g measure hU hx₀ hR hα hY hr hScale he hNonneg hSmall
  have hStage (n : ℕ) :
      Integrable (g n) (volume : Measure E4) ∧ ∀ Q : Set E4, MeasurableSet Q →
        (∫ x in Q, g n x) = (∫ x in ψ n '' Q, e (ι n) x) :=
    the_actual_affine_quartic_mass_uses_its_own_image
      (e (ι n)) (Y n) (r n) (hScale n).1 (he (ι n))
  have hImage (n : ℕ) (c : E4) (h : ℝ) :
      ψ n '' Metric.closedBall c h = Metric.closedBall (ψ n c) (r n * h) :=
    affine_image_closedBall (Y n) c (r n) h (hScale n).1
  refine ⟨fun n => (hStage n).1, fun n => (hStage n).2, hImage, ?_⟩
  intro K hK
  let W := (fun p : E4 × E4 => p.1 + p.2) '' (K ×ˢ Metric.closedBall (0 : E4) (1 / 8))
  have hW : IsCompact W :=
    (hK.prod (isCompact_closedBall (0 : E4) (1 / 8))).image
      (continuous_fst.add continuous_snd)
  have hSmallBall (c : E4) (hc : c ∈ K) (h : ℝ) (hh : h ≤ 1 / 8) :
      Metric.closedBall c h ⊆ W := by
    intro x hx
    have hxDist : ‖x - c‖ ≤ 1 / 8 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_closedBall.1 hx).trans hh
    refine ⟨(c, x - c), ⟨hc, Metric.mem_closedBall.2 ?_⟩, ?_⟩
    · simpa only [dist_zero_right] using hxDist
    · change c + (x - c) = x
      abel
  filter_upwards [the_actual_affine_images_enter_the_same_physical_neighborhood
    x₀ U R Y r hU hx₀ hR hY hr W hW] with n hn
  intro c hc h hPos hLe
  have hContain : ψ n '' Metric.closedBall c h ⊆ U ∩ Metric.closedBall x₀ R :=
    (Set.image_mono (hSmallBall c hc h hLe)).trans hn
  have hPhysicalCenter : ψ n c ∈ Metric.closedBall x₀ R :=
    (hContain ⟨c, Metric.mem_closedBall_self hPos, rfl⟩).2
  have hRadius : r n * h ≤ ρ n := by
    calc
      r n * h ≤ r n * (1 / 8) := mul_le_mul_of_nonneg_left hLe (hScale n).1.le
      _ ≤ ρ n := by linarith only [(hScale n).2]
  have hEq : (∫ x in Metric.closedBall c h, g n x) =
      (∫ x in Metric.closedBall (ψ n c) (r n * h), e (ι n) x) :=
    ((hStage n).2 _ measurableSet_closedBall).trans (by rw [hImage n c h])
  have hMass := hSmall n (ψ n c) hPhysicalCenter (r n * h) hRadius
  refine ⟨hContain, hEq, hMass, ?_⟩
  change (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e (ι n) x))
    (Metric.closedBall (ψ n c) (r n * h)) ≤ ENNReal.ofReal α at hMass
  rw [withDensity_apply _ measurableSet_closedBall,
    ← ofReal_integral_eq_lintegral_ofReal (he (ι n)).integrableOn
      (Eventually.of_forall (hNonneg (ι n)))] at hMass
  exact hEq.trans_le ((ENNReal.ofReal_le_ofReal_iff hα.le).1 hMass)

theorem the_same_actual_selected_rescale_has_its_finite_good_ball_windows :
    ExpectedActualSelectedRescaleHasItsFiniteGoodBallWindows := by
  intro x₀ U R α Y r ρ e ι ψ g measure hU hx₀ hR hα hY hr hScale he hNonneg hSmall
    K radius hK hRadius
  obtain ⟨hIntegrable, _, _, hBounds⟩ :=
    the_same_actual_selected_rescale_keeps_its_uniform_small_ball_mass
      x₀ U R α Y r ρ e ι hU hx₀ hR hα hY hr hScale he hNonneg hSmall
  obtain ⟨centers, hCenters, hRadii, hCover⟩ :=
    the_actual_small_full_charts_have_a_finite_protected_core_cover K radius (1 / 8) hK hRadius
  have hGood : ∀ᶠ n in atTop, ∀ c ∈ centers,
      ψ n '' Metric.closedBall c (radius c) ⊆ U ∩ Metric.closedBall x₀ R ∧
      (∫ x in Metric.closedBall c (radius c), g n x) ≤ α := by
    filter_upwards [hBounds K hK] with n hn
    intro c hc
    obtain ⟨hImage, _, _, hMass⟩ := hn c (hCenters hc) (radius c)
      (hRadii c hc).1.le (hRadii c hc).2
    exact ⟨hImage, hMass⟩
  refine ⟨centers, hCenters, hRadii, hCover, hGood, ?_⟩
  filter_upwards [hGood] with n hn
  let core := fun c => Metric.ball c (radius c / 8)
  have hNonnegStage (x : E4) : 0 ≤ g n x :=
    mul_nonneg (pow_nonneg (hScale n).1.le 4) (hNonneg (ι n) (ψ n x))
  have hCoreLe (c : E4) (hc : c ∈ centers) :
      (∫ x in core c, g n x) ≤ ∫ x in Metric.closedBall c (radius c), g n x := by
    have hRadiusLe : radius c / 8 ≤ radius c := by linarith only [(hRadii c hc).1]
    exact setIntegral_mono_set (hIntegrable n).integrableOn (Eventually.of_forall hNonnegStage)
      (Eventually.of_forall (Set.Subset.trans Metric.ball_subset_closedBall
        (Metric.closedBall_subset_closedBall hRadiusLe)))
  calc
    (∫ x in K, g n x) ≤ ∫ x in ⋃ c ∈ centers, core c, g n x :=
      setIntegral_mono_set (hIntegrable n).integrableOn (Eventually.of_forall hNonnegStage)
        (Eventually.of_forall hCover)
    _ ≤ ∑ c ∈ centers, ∫ x in core c, g n x :=
      setIntegral_finset_biUnion_le_sum (g n) (hIntegrable n) hNonnegStage core
        (fun _ => Metric.isOpen_ball.measurableSet) centers
    _ ≤ ∑ _c ∈ centers, α := Finset.sum_le_sum fun c hc => (hCoreLe c hc).trans (hn c hc).2
    _ = (centers.card : ℝ) * α := by rw [Finset.sum_const, nsmul_eq_mul]


end KnotHolonomy.ProofExecution20261113.OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow
