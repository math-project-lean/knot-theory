import KnotHolonomy.ProofExecution20261113.OriginalObservedCurvatureConcentrationProducesTheSameSmallEnergyPlateau
import KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5500000

namespace KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall

def ExpectedActualAffineQuarticMassUsesItsOwnImage : Prop :=
  let E4 := S4StereographicMetric.E4
  ∀ (f : E4 → ℝ) (y : E4) (r : ℝ), 0 < r →
    Integrable f (volume : Measure E4) →
    let ψ := fun x : E4 => y + r • x
    let scaled := fun x : E4 => r ^ 4 * f (ψ x)
    Integrable scaled (volume : Measure E4) ∧
    ∀ Q : Set E4, MeasurableSet Q →
      (∫ x in Q, scaled x) = (∫ x in ψ '' Q, f x)

def ExpectedActualPositivePlateauFitsItsActualInnerGoodBall : Prop :=
  let E4 := S4StereographicMetric.E4;
  let dχ := fun (χ : E4 → ℝ) (i : Fin 4) (x : E4) =>
    fderiv ℝ χ x (S4StereographicMetric.basis i);
  let μ := fun (e : ℕ → E4 → ℝ) n =>
    (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x));
  ∀ K₀ : Set E4, IsCompact K₀ →
    ∀ (e : ℕ → E4 → ℝ) (M : ℝ), 0 ≤ M →
      (∀ n, Integrable (e n) (volume : Measure E4)) →
      (∀ n x, 0 ≤ e n x) →
      (∀ n, ∀ᵐ x ∂(volume.restrict K₀ᶜ : Measure E4), e n x = 0) →
      (∀ n, (∫ x : E4, e n x) ≤ M) →
      ∀ (U : Set E4) (x₀ : E4) (a ε : ℝ)
        (z₀ : ℕ → E4) (r₀ : ℕ → ℝ),
        IsOpen U → x₀ ∈ U → 0 < a → 0 < ε →
        Tendsto z₀ atTop (𝓝 x₀) → Tendsto r₀ atTop (𝓝 0) →
        (∃ᶠ n in atTop, ENNReal.ofReal a ≤ μ e n (Metric.closedBall (z₀ n) (r₀ n))) →
        ∃ (s : ℕ → ℕ) (ν : Measure E4), StrictMono s ∧ IsFiniteMeasure ν ∧
          ν K₀ᶜ = 0 ∧ ν Set.univ ≤ ENNReal.ofReal M ∧ ENNReal.ofReal a ≤ ν {x₀} ∧
          (∀ φ : E4 →ᵇ ℝ,
            Tendsto (fun n => ∫ x, φ x ∂(μ e (s n))) atTop (𝓝 (∫ x, φ x ∂ν))) ∧
        let T : ℝ := 8;
        let K := Metric.closedBall (0 : E4) T;
        let O := Metric.ball (0 : E4) T;
        let P := Metric.closedBall (0 : E4) 1;
        IsCompact K ∧ IsOpen O ∧ O ⊆ K ∧ IsCompact P ∧ P ⊆ O ∧
        ∃ (centres : Finset E4) (α r : ℝ) (N : ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ),
          0 < α ∧ α < (ν {x₀}).toReal ∧ 0 < r ∧
          (centres : Set E4) ⊆ K ∧
          (∀ x ∈ K, ∃ z ∈ centres, x ∈ Metric.ball z 1) ∧
          (centres.card : ℝ) * α < ε ∧
          Tendsto y atTop (𝓝 x₀) ∧ Tendsto ρ atTop (𝓝 0) ∧
          (∀ n, y n ∈ Metric.closedBall x₀ r ∧ 0 < ρ n ∧ ρ n ≤ r ∧
            Metric.closedBall (y n) (ρ n) ⊆ U ∧
            (∫ x in Metric.closedBall (y n) (ρ n), e (s (n+N)) x) = α ∧
            ∀ z ∈ Metric.closedBall x₀ r, ∀ t ≤ ρ n,
              μ e (s (n+N)) (Metric.closedBall z t) ≤ ENNReal.ofReal α) ∧
          let ψ := fun (n : ℕ) (x : E4) => y n + ρ n • x;
          let er := fun n x => ρ n ^ 4 * e (s (n+N)) (ψ n x);
          (∀ n, Integrable (er n) (volume : Measure E4)) ∧
          (∀ n (Q : Set E4), MeasurableSet Q →
            (∫ x in Q, er n x) = (∫ x in ψ n '' Q, e (s (n+N)) x)) ∧
          (∀ n, (∫ x in P, er n x) = α) ∧
          (∀ᶠ n in atTop, ∀ x ∈ K, ψ n x ∈ Metric.closedBall x₀ r) ∧
          (∀ᶠ n in atTop, ∀ z ∈ K, ∀ s : ℝ, s ≤ 1 →
            (∫ x in Metric.closedBall z s, er n x) ≤ α) ∧
          (∀ᶠ n in atTop, (∫ x in K, er n x) ≤ (centres.card : ℝ) * α) ∧
          ∃ (χ θ : E4 → ℝ) (W : Set E4),
            ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
            IsOpen W ∧ P ⊆ W ∧ W ⊆ O ∧
            (∀ x ∈ W, χ x = 1 ∧ ∀ j : Fin 4, dχ χ j x = 0) ∧
            ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ O ∧
            (∀ x ∈ tsupport χ, θ x = 1 ∧ ∀ j : Fin 4, dχ θ j x = 0) ∧
          let stageScale := fun n => 8 * ρ n
          let stageMap := fun n (x : E4) => y n + stageScale n • x
          let stageDensity := fun n (x : E4) => stageScale n ^ 4 * e (s (n+N)) (stageMap n x)
          let Pinner := Metric.closedBall (0 : E4) (1 / 8)
          let Kinner := Metric.closedBall (0 : E4) (3 / 16)
          let Oinner := Metric.ball (0 : E4) (3 / 16)
          Tendsto stageScale atTop (𝓝 0) ∧ (∀ n, 0 < stageScale n) ∧
          IsCompact Kinner ∧ IsOpen Oinner ∧ Oinner ⊆ Kinner ∧
          Kinner ⊆ Metric.ball (0 : E4) (1 / 4) ∧ IsCompact Pinner ∧ Pinner ⊆ Oinner ∧
          (∀ n, Integrable (stageDensity n) (volume : Measure E4)) ∧
          (∀ n (Q : Set E4), MeasurableSet Q →
            (∫ x in Q, stageDensity n x) = (∫ x in stageMap n '' Q, e (s (n+N)) x)) ∧
          (∀ n, stageMap n '' Pinner = Metric.closedBall (y n) (ρ n) ∧
            (∫ x in Pinner, stageDensity n x) = α) ∧
          (∀ᶠ n in atTop, (∫ x in Metric.ball (0 : E4) 1, stageDensity n x) < ε) ∧
          ∃ η : E4 → ℝ,
            ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Oinner ∧
            ∀ x ∈ Pinner, η x = 1 ∧ ∀ j : Fin 4, dχ η j x = 0


set_option Elab.async false
set_option maxRecDepth 8192

open OriginalObservedCurvatureConcentrationProducesTheSameSmallEnergyPlateau
  (the_same_observed_curvature_concentration_has_a_positive_rescaled_plateau)
open private affineHomeomorph affine_distance map_affine_volume from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

private abbrev Coordinates := S4StereographicMetric.E4

theorem the_actual_affine_quartic_mass_uses_its_own_image :
    ExpectedActualAffineQuarticMassUsesItsOwnImage := by
  intro f y r hr hf ψ scaled
  let factor := ENNReal.ofReal ((r ^ 4)⁻¹)
  have hFactor : factor.toReal = (r ^ 4)⁻¹ :=
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le 4))
  have hEmb : MeasurableEmbedding ψ := (affineHomeomorph y r hr.ne').measurableEmbedding
  have hMap : Measure.map ψ volume = factor • (volume : Measure Coordinates) :=
    map_affine_volume y r hr
  have hComp : Integrable f (Measure.map ψ volume) := by
    rw [hMap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(hComp.comp_measurable hEmb.measurable).const_mul (r ^ 4), ?_⟩
  intro Q _
  have hRestricted : Measure.map ψ ((volume : Measure Coordinates).restrict Q) =
      factor • (volume : Measure Coordinates).restrict (ψ '' Q) := by
    calc
      _ = (Measure.map ψ volume).restrict (ψ '' Q) := by
        rw [hEmb.restrict_map, Set.preimage_image_eq Q hEmb.injective]
      _ = _ := by rw [hMap, Measure.restrict_smul]
  change (∫ x in Q, r ^ 4 * f (ψ x)) = _
  rw [integral_const_mul, ← hEmb.integral_map f, hRestricted, integral_smul_measure,
    hFactor, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hr.ne'), one_mul]

private lemma affine_ball_images (y : Coordinates) (r : ℝ) (hr : 0 < r) (R : ℝ) :
    let ψ := fun x : Coordinates => y + r • x
    ψ '' Metric.ball (0 : Coordinates) R = Metric.ball y (r * R) ∧
    ψ '' Metric.closedBall (0 : Coordinates) R = Metric.closedBall y (r * R) := by
  intro ψ
  have hSurj : Function.Surjective ψ := (affineHomeomorph y r hr.ne').surjective
  have hDist (x : Coordinates) : dist (ψ x) y = r * dist x 0 := by
    simpa only [ψ, smul_zero, add_zero] using affine_distance y r hr x 0
  have hBall : ψ ⁻¹' Metric.ball y (r * R) = Metric.ball (0 : Coordinates) R := by
    ext x
    change dist (ψ x) y < r * R ↔ dist x 0 < R
    rw [hDist]
    exact mul_lt_mul_iff_of_pos_left hr
  have hClosed : ψ ⁻¹' Metric.closedBall y (r * R) = Metric.closedBall (0 : Coordinates) R := by
    ext x
    change dist (ψ x) y ≤ r * R ↔ dist x 0 ≤ R
    rw [hDist]
    exact mul_le_mul_iff_of_pos_left hr
  constructor
  · rw [← hBall, Set.image_preimage_eq _ hSurj]
  · rw [← hClosed, Set.image_preimage_eq _ hSurj]

private lemma inner_cutoff :
    ∃ η : Coordinates → ℝ,
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Metric.ball (0 : Coordinates) (3 / 16) ∧
      ∀ x ∈ Metric.closedBall (0 : Coordinates) (1 / 8), η x = 1 ∧
        ∀ j : Fin 4, fderiv ℝ η x (S4StereographicMetric.basis j) = 0 := by
  let bump : ContDiffBump (0 : Coordinates) := ⟨5 / 32, 11 / 64, by norm_num, by norm_num⟩
  refine ⟨bump, bump.contDiff, bump.hasCompactSupport, ?_, ?_⟩
  · rw [bump.tsupport_eq]
    exact Metric.closedBall_subset_ball (by norm_num [bump])
  · intro x hx
    have hInside : x ∈ Metric.ball (0 : Coordinates) bump.rIn :=
      Metric.closedBall_subset_ball (by norm_num [bump]) hx
    have hGerm : (bump : Coordinates → ℝ) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      bump.eventuallyEq_one_of_mem_ball hInside
    refine ⟨bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hInside), fun j => ?_⟩
    rw [hGerm.fderiv_eq, fderiv_const_apply, zero_apply]

set_option maxHeartbeats 11000000 in
theorem the_same_actual_positive_plateau_fits_its_actual_inner_good_ball :
    ExpectedActualPositivePlateauFitsItsActualInnerGoodBall := by
  intro K₀ hK₀ e M hM hIntegrable hNonneg hSupport hBound
    U x₀ a ε z₀ r₀ hU hx₀ ha hε hz₀ hr₀ hFrequent
  obtain ⟨s, ν, hs, hFinite, hνSupport, hνBound, hAtom, hWeak, hK, hO, hOK, hP, hPO,
      centres, α, r, N, y, ρ, hα, hαAtom, hr, hCentres, hCover, hThreshold, hy, hρLim,
      hSetup, hOldIntegrable, hOldIntegral, hOldMass, hInside, hLocalSize, hTotal,
      χ, θ, W, hχ, hχCompact, hχSupport, hW, hPW, hWO, hχOne, hθ, hθCompact, hθSupport, hθOne⟩ :=
    the_same_observed_curvature_concentration_has_a_positive_rescaled_plateau K₀ hK₀
      e M hM hIntegrable hNonneg hSupport hBound U x₀ a ε 8 z₀ r₀
      hU hx₀ ha hε (by norm_num) hz₀ hr₀ hFrequent
  refine ⟨s, ν, hs, hFinite, hνSupport, hνBound, hAtom, hWeak, hK, hO, hOK, hP, hPO,
    centres, α, r, N, y, ρ, hα, hαAtom, hr, hCentres, hCover, hThreshold, hy, hρLim,
    hSetup, hOldIntegrable, hOldIntegral, hOldMass, hInside, hLocalSize, hTotal,
    χ, θ, W, hχ, hχCompact, hχSupport, hW, hPW, hWO, hχOne, hθ, hθCompact, hθSupport, hθOne, ?_⟩
  intro stageScale stageMap stageDensity Pinner Kinner Oinner
  have hρ (n : ℕ) : 0 < ρ n := (hSetup n).2.1
  have hScale (n : ℕ) : 0 < stageScale n := mul_pos (by norm_num : 0 < (8 : ℝ)) (hρ n)
  have hScaleLim : Tendsto stageScale atTop (𝓝 0) := by
    have hEight : Tendsto (fun _ : ℕ => (8 : ℝ)) atTop (𝓝 8) := tendsto_const_nhds
    simpa only [stageScale, mul_zero] using hEight.mul hρLim
  have hStage (n : ℕ) :=
    the_actual_affine_quartic_mass_uses_its_own_image (e (s (n + N))) (y n) (stageScale n)
      (hScale n) (hIntegrable (s (n + N)))
  refine ⟨hScaleLim, hScale, isCompact_closedBall _ _, Metric.isOpen_ball, Metric.ball_subset_closedBall,
    Metric.closedBall_subset_ball (by norm_num), isCompact_closedBall _ _,
    Metric.closedBall_subset_ball (by norm_num), fun n => (hStage n).1, fun n => (hStage n).2,
    ?_, ?_, inner_cutoff⟩
  · intro n
    have hImage : stageMap n '' Pinner = Metric.closedBall (y n) (ρ n) := by
      calc
        _ = Metric.closedBall (y n) (stageScale n * (1 / 8)) :=
          (affine_ball_images (y n) (stageScale n) (hScale n) (1 / 8)).2
        _ = _ := by
          have hRadius : stageScale n * (1 / 8) = ρ n := by dsimp [stageScale]; ring
          rw [hRadius]
    refine ⟨hImage, ?_⟩
    rw [(hStage n).2 Pinner measurableSet_closedBall, hImage]
    exact (hSetup n).2.2.2.2.1
  · let oldMap := fun (n : ℕ) (x : Coordinates) => y n + ρ n • x
    let oldDensity := fun (n : ℕ) (x : Coordinates) => ρ n ^ 4 * e (s (n + N)) (oldMap n x)
    have hSameImage (n : ℕ) :
        stageMap n '' Metric.ball (0 : Coordinates) 1 = oldMap n '' Metric.ball (0 : Coordinates) 8 := by
      calc
        _ = Metric.ball (y n) (stageScale n * 1) :=
          (affine_ball_images (y n) (stageScale n) (hScale n) 1).1
        _ = Metric.ball (y n) (ρ n * 8) := by rw [show stageScale n * 1 = ρ n * 8 by dsimp [stageScale]; ring]
        _ = _ := (affine_ball_images (y n) (ρ n) (hρ n) 8).1.symm
    have hSameIntegral (n : ℕ) :
        (∫ x in Metric.ball (0 : Coordinates) 1, stageDensity n x) =
          ∫ x in Metric.ball (0 : Coordinates) 8, oldDensity n x := by
      calc
        _ = ∫ x in stageMap n '' Metric.ball (0 : Coordinates) 1, e (s (n + N)) x :=
          (hStage n).2 _ Metric.isOpen_ball.measurableSet
        _ = ∫ x in oldMap n '' Metric.ball (0 : Coordinates) 8, e (s (n + N)) x := by rw [hSameImage]
        _ = _ := (hOldIntegral n _ Metric.isOpen_ball.measurableSet).symm
    filter_upwards [hTotal] with n hn
    rw [hSameIntegral]
    have hMono : (∫ x in Metric.ball (0 : Coordinates) 8, oldDensity n x) ≤
        ∫ x in Metric.closedBall (0 : Coordinates) 8, oldDensity n x :=
      setIntegral_mono_set (hOldIntegrable n).integrableOn
        (Eventually.of_forall fun x => mul_nonneg (pow_nonneg (hρ n).le _) (hNonneg _ _))
        (Eventually.of_forall fun _ hx => Metric.ball_subset_closedBall hx)
    exact (hMono.trans hn).trans_lt hThreshold

end KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall
