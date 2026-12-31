import KnotHolonomy.ProofExecution20261113.OriginalOrientedMetricHasItsActualLinearOrthonormalCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal NNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow bracket)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 6000000
open KnotHolonomy.ProofExecution20261113.OriginalOrientedMetricHasItsActualLinearOrthonormalCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricChoosesItsActualOrientedSmoothNormalizedChart

theorem the_same_original_metric_has_its_actual_smooth_normalized_linear_chart :
  ∀ (g : MetricField) (K U : Set E4) (c : E4) (σ : ℝ),
    c ∈ K → (σ = 1 ∨ σ = -1) → Measurable g →
    (∀ i j, ContinuousOn (fun x => g x i j) K) →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ K, (g x).PosDef) →
    ∃ L : E4 ≃L[ℝ] E4,
      let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
      let h := fun x : E4 => Pᵀ * (g (L x) * P)
      0 < σ * P.det ∧ P.det = LinearMap.det L.toLinearEquiv.toLinearMap ∧
      h (L.symm c) = 1 ∧ Measurable h ∧
      (∀ i j, ContinuousOn (fun x => h x i j) (L ⁻¹' K)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x => h x i j) (L ⁻¹' U)) ∧
      (∀ x ∈ L ⁻¹' K, (h x).PosDef) := by
  intro g K U c σ hc hσ hm hcont hdiff hpos
  obtain ⟨L, hL⟩ :=
    the_original_metric_has_linear_orthonormal_coordinates_of_the_required_orientation
      (g c) σ (hpos c hc) hσ
  refine ⟨L, ?_⟩
  intro P h
  have hnorm : Pᵀ * (g c * P) = 1 := hL.1
  have hor : 0 < σ * P.det := hL.2.1
  refine ⟨hor, hL.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold h
    rw [L.apply_symm_apply]
    exact hnorm
  · have hmul : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => Pᵀ * (A * P)) :=
      (continuous_const : Continuous (fun _ : Matrix (Fin 4) (Fin 4) ℝ => Pᵀ)).matrix_mul
        ((continuous_id : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A)).matrix_mul
          (continuous_const : Continuous (fun _ : Matrix (Fin 4) (Fin 4) ℝ => P)))
    exact hmul.measurable.comp (hm.comp L.continuous.measurable)
  · intro i j
    have hcL (a b : Fin 4) : ContinuousOn (fun x => g (L x) a b) (L ⁻¹' K) :=
      (hcont a b).comp L.continuous.continuousOn (fun _ hx => hx)
    simp only [h, Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun a _ => continuousOn_const.mul
      (continuousOn_finsetSum _ fun b _ => (hcL a b).mul continuousOn_const)
  · intro i j
    have hdL (a b : Fin 4) : ContDiffOn ℝ ∞ (fun x => g (L x) a b) (L ⁻¹' U) :=
      (hdiff a b).comp L.contDiff.contDiffOn (fun _ hx => hx)
    simp only [h, Matrix.mul_apply]
    exact ContDiffOn.sum fun a _ => contDiffOn_const.mul
      (ContDiffOn.sum fun b _ => (hdL a b).mul contDiffOn_const)
  · intro x hx
    have hdet : P.det ≠ 0 := fun he => by
      rw [he, mul_zero] at hor
      exact lt_irrefl _ hor
    have hinj : Function.Injective P.mulVec := Matrix.mulVec_injective_of_det_ne_zero hdet
    have hp := (hpos (L x) hx).conjTranspose_mul_mul_same hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] at hp
    exact hp

end KnotHolonomy.ProofExecution20261113.OriginalMetricChoosesItsActualOrientedSmoothNormalizedChart
