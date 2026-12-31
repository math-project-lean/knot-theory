import KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallHolderGivesItsActualStrongCurvature
import KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingHasItsActualPhysicalStageMargins

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5500000

namespace KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField Ball ClosedBall Sphere)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)

def protectedCurvatureDensity (d : ℝ) (g : MetricField) (x : E4)
    (F : Fin 4 → Fin 4 → V) : ℝ :=
  d * (Real.sqrt (metricTwoSquare (g x)⁻¹ F)) ^ 2

def ExpectedActualQuarticRescalingKeepsItsMetricCurvatureDensity : Prop :=
  ∀ (g₀ g : MetricField) (x z : E4) (d r : ℝ)
    (F : Fin 4 → Fin 4 → V),
    g x = g₀ z →
    protectedCurvatureDensity d g x (fun i j => r ^ 2 • F i j) =
      r ^ 4 * protectedCurvatureDensity d g₀ z F

def ExpectedActualAdjointGaugeKeepsTheSameMetricDensity : Prop :=
  ∀ (g : MetricField) (x : E4) (d : ℝ) (U : SU2)
    (F : Fin 4 → Fin 4 → V),
    protectedCurvatureDensity d g x (fun i j => actualAd U (F i j)) =
      protectedCurvatureDensity d g x F

def ExpectedActualNearIdentityDensityKeepsItsUniformLimit : Prop :=
  ∀ (P : Set E4) (g : ℕ → MetricField) (d : ℕ → E4 → ℝ),
    (∀ n x, x ∈ P → d n x = Real.sqrt ((g n x).det)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ P, ‖g n x - 1‖ ≤ ε) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ P, |d n x - 1| ≤ ε

def ExpectedActualProtectedAffinePlateauIsTheSameGaugedMass : Prop :=
  ∀ (y : E4) (r α : ℝ) (e : E4 → ℝ) (g₀ g G : MetricField)
    (d : E4 → ℝ) (normal : Sphere → Fin 4 → ℝ)
    (F₀ Fg : E4 → Fin 4 → Fin 4 → V)
    (F : Curvature 2) (U : E4 → SU2),
    let ψ := fun x : E4 => y + r • x
    let P := Metric.closedBall (0 : E4) (1 / 8)
    let eStage := fun x => r ^ 4 * e (ψ x)
    let ν : Measure E4 := volume.restrict Ball
    0 < r →
    0 < α →
    physicalCoefficientRows g d G normal →
    (∀ x ∈ Ball, g x = g₀ (ψ x)) →
    (∀ᵐ z ∂(volume : Measure E4).restrict (ψ '' Ball),
      e z = protectedCurvatureDensity (Real.sqrt ((g₀ z).det)) g₀ z (F₀ z)) →
    (∀ᵐ x ∂ν, ∀ i j, F i j x = r ^ 2 • F₀ (ψ x) i j) →
    (∀ᵐ x ∂ν, ∀ i j, Fg x i j = actualAd (U x) (F i j x)) →
    Integrable eStage (volume : Measure E4) →
    (∫ x in P, eStage x) = α →
    (fun x => protectedCurvatureDensity (d x) g x (Fg x)) =ᵐ[ν] eStage ∧
    (∫ x in P, protectedCurvatureDensity (d x) g x (Fg x)) = α ∧
    actualWeakBallCurvatureEnergy g d F = ENNReal.ofReal (∫ x in Ball, eStage x)


open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (weightedBallVolume)
open private metricTwoSquare_smul from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
open private metricTwoSquare_conjugate from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open private affineHomeomorph map_affine_volume from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

theorem the_actual_quartic_rescaling_keeps_its_metric_curvature_density :
    ExpectedActualQuarticRescalingKeepsItsMetricCurvatureDensity := by
  intro g₀ g x z d r F hg
  simp only [protectedCurvatureDensity, hg, metricTwoSquare_smul]
  rw [Real.sqrt_mul (by positivity : 0 ≤ r ^ 4),
    show r ^ 4 = (r ^ 2) ^ 2 from by ring, Real.sqrt_sq (sq_nonneg r)]
  ring

theorem the_actual_adjoint_gauge_keeps_the_same_metric_density :
    ExpectedActualAdjointGaugeKeepsTheSameMetricDensity := by
  intro g x d U F
  simp only [protectedCurvatureDensity, metricTwoSquare_conjugate]

theorem the_actual_near_identity_density_keeps_its_uniform_limit :
    ExpectedActualNearIdentityDensityKeepsItsUniformLimit := by
  intro P g d hDensity hUniform ε hε
  let f : Matrix (Fin 4) (Fin 4) ℝ → ℝ := fun H => Real.sqrt H.det
  have hf : Continuous f := Real.continuous_sqrt.comp continuous_id.matrix_det
  have hfOne : f 1 = 1 := by simp [f]
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 1)) ε hε
  filter_upwards [hUniform (δ / 2) (half_pos hδ)] with n hn
  intro x hx
  have hnδ : dist (g n x) 1 < δ := by
    rw [dist_eq_norm]
    exact (hn x hx).trans_lt (half_lt_self hδ)
  have hVal : d n x = f (g n x) := hDensity n x hx
  simpa only [Real.dist_eq, hfOne, ← hVal] using (hClose hnδ).le

private theorem affine_pull_actual_ae (y : E4) (r : ℝ) (hr : 0 < r) (Q : Set E4)
    (p : E4 → Prop) :
    let ψ := fun x : E4 => y + r • x
    (∀ᵐ z ∂(volume : Measure E4).restrict (ψ '' Q), p z) →
    ∀ᵐ x ∂(volume : Measure E4).restrict Q, p (ψ x) := by
  intro ψ hp
  let factor := ENNReal.ofReal ((r ^ 4)⁻¹)
  have hEmb : MeasurableEmbedding ψ := (affineHomeomorph y r hr.ne').measurableEmbedding
  have hMapAll : Measure.map ψ volume = factor • (volume : Measure E4) := map_affine_volume y r hr
  have hMap : Measure.map ψ ((volume : Measure E4).restrict Q) =
      factor • (volume : Measure E4).restrict (ψ '' Q) := by
    calc
      _ = (Measure.map ψ volume).restrict (ψ '' Q) := by
        rw [hEmb.restrict_map, Set.preimage_image_eq Q hEmb.injective]
      _ = _ := by rw [hMapAll, Measure.restrict_smul]
  apply hEmb.ae_map_iff.mp
  rw [hMap]
  exact Measure.ae_smul_measure hp factor

private theorem weak_energy_eq_integral_of_actual_density (g G : MetricField) (d : E4 → ℝ)
    (normal : Sphere → Fin 4 → ℝ) (F : Curvature 2) (eStage : E4 → ℝ)
    (hPhysical : physicalCoefficientRows g d G normal)
    (hInt : Integrable eStage (volume : Measure E4))
    (hDensity : (fun x => protectedCurvatureDensity (d x) g x (fun i j => F i j x)) =ᵐ[
      (volume : Measure E4).restrict Ball] eStage) :
    actualWeakBallCurvatureEnergy g d F = ENNReal.ofReal (∫ x in Ball, eStage x) := by
  let ν : Measure E4 := volume.restrict Ball
  have hOnBall : ∀ᵐ x ∂ν, x ∈ Ball := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hd (x : E4) (hx : x ∈ Ball) : 0 ≤ d x :=
    (hPhysical.2.2.1 x (Metric.ball_subset_closedBall hx)).1.le
  have hStage_nonneg : 0 ≤ᵐ[ν] eStage := by
    filter_upwards [hOnBall, hDensity] with x hx hxDensity
    change protectedCurvatureDensity (d x) g x (fun i j => F i j x) = eStage x at hxDensity
    rw [← hxDensity]
    exact mul_nonneg (hd x hx) (sq_nonneg _)
  have hIntBall : Integrable eStage ν := hInt.integrableOn
  rw [ofReal_integral_eq_lintegral_ofReal hIntBall hStage_nonneg]
  unfold actualWeakBallCurvatureEnergy weightedBallVolume
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable ν
    hPhysical.1.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr_ae
  filter_upwards [hOnBall, hDensity] with x hx hxDensity
  change ENNReal.ofReal (d x) *
    ENNReal.ofReal ((Real.sqrt (metricTwoSquare (g x)⁻¹ (fun i j => F i j x))) ^ 2) =
      ENNReal.ofReal (eStage x)
  rw [← ENNReal.ofReal_mul (hd x hx)]
  exact congrArg ENNReal.ofReal hxDensity

theorem the_same_actual_protected_affine_plateau_is_its_gauged_mass :
    ExpectedActualProtectedAffinePlateauIsTheSameGaugedMass := by
  intro y r α e g₀ g G d normal F₀ Fg F U ψ P eStage ν hr hα hPhysical hMetric
    hOriginal hScale hGauge hInt hPlateau
  have hOnBall : ∀ᵐ x ∂ν, x ∈ Ball := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hPull : ∀ᵐ x ∂ν,
      e (ψ x) = protectedCurvatureDensity (Real.sqrt ((g₀ (ψ x)).det)) g₀ (ψ x) (F₀ (ψ x)) :=
    affine_pull_actual_ae y r hr Ball
      (fun z => e z = protectedCurvatureDensity (Real.sqrt ((g₀ z).det)) g₀ z (F₀ z)) hOriginal
  have hDensity : (fun x => protectedCurvatureDensity (d x) g x (fun i j => F i j x)) =ᵐ[ν] eStage := by
    filter_upwards [hOnBall, hPull, hScale] with x hx hz hF
    have hCurvature : (fun i j => F i j x) = fun i j => r ^ 2 • F₀ (ψ x) i j :=
      funext fun i => funext (hF i)
    have hDet : d x = Real.sqrt ((g₀ (ψ x)).det) := by
      rw [(hPhysical.2.2.1 x (Metric.ball_subset_closedBall hx)).2.1, hMetric x hx]
    change protectedCurvatureDensity (d x) g x (fun i j => F i j x) = r ^ 4 * e (ψ x)
    rw [hCurvature, the_actual_quartic_rescaling_keeps_its_metric_curvature_density g₀ g x (ψ x)
      (d x) r (F₀ (ψ x)) (hMetric x hx), hDet, hz]
  have hFgDensity : (fun x => protectedCurvatureDensity (d x) g x (Fg x)) =ᵐ[ν] eStage := by
    filter_upwards [hGauge, hDensity] with x hxGauge hxDensity
    have hCurvature : Fg x = fun i j => actualAd (U x) (F i j x) :=
      funext fun i => funext (hxGauge i)
    change protectedCurvatureDensity (d x) g x (Fg x) = eStage x
    rw [hCurvature, the_actual_adjoint_gauge_keeps_the_same_metric_density]
    exact hxDensity
  have hPB : P ⊆ Ball := Metric.closedBall_subset_ball (by norm_num)
  have hRestrict : (volume : Measure E4).restrict P ≤ ν :=
    Measure.restrict_mono_set volume hPB
  exact ⟨hFgDensity,
    (integral_congr_ae (hFgDensity.filter_mono (ae_mono hRestrict))).trans hPlateau,
    weak_energy_eq_integral_of_actual_density g G d normal F eStage hPhysical hInt hDensity⟩

end KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy
