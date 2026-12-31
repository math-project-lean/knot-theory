import KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualWeakRowsAndCriticalIntegrability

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
open KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualWeakRowsAndCriticalIntegrability

namespace KnotHolonomy.ProofExecution20261113.OriginalLinearChartTransfersActualWeakRowsNullSetsAndIntegrals

theorem the_same_linear_chart_transfers_the_actual_weak_rows_null_sets_and_jacobians :
  ∀ (L : E4 ≃L[ℝ] E4) (K O : Set E4) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let Ap := fun (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A a (L x)
    let Jp := fun (i j : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • J a b (L x)
    P.det = LinearMap.det L.toLinearEquiv.toLinearMap →
    IsCompact K → IsOpen O → O ⊆ K →
    OriginalNativeAffineWeakRows K O A J →
    (∀ i, MemLp (A i) 4 ((volume : Measure E4).restrict K)) →
    OriginalNativeAffineWeakRows (L ⁻¹' K) (L ⁻¹' O) Ap Jp ∧
    (∀ i, MemLp (Ap i) 4 ((volume : Measure E4).restrict (L ⁻¹' K))) ∧
    (∀ (W : Set E4) (p : E4 → Prop),
      (∀ᵐ x ∂(volume : Measure E4).restrict W, p x) →
      ∀ᵐ x ∂(volume : Measure E4).restrict (L ⁻¹' W), p (L x)) ∧
    (∀ (W : Set E4) (d : E4 → ℝ),
      (∫ x in L ⁻¹' W, |P.det| * d (L x)) = ∫ y in W, d y) := by
  intro L K O A J P Ap Jp hdet hK hO hOK hRows hA4
  obtain ⟨hRows', hA4'⟩ :=
    the_actual_linear_pullback_preserves_all_weak_rows_and_critical_integrability
      L K O A J hK hO hOK hRows hA4
  let c := ENNReal.ofReal |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹|
  have he : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hmap : Measure.map L (volume : Measure E4) = c • (volume : Measure E4) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E4)
      (f := L.toLinearEquiv.toLinearMap) L.toLinearEquiv.isUnit_det'.ne_zero
  have hPush (W : Set E4) : MeasurePreserving L
      ((volume : Measure E4).restrict (L ⁻¹' W)) (c • (volume : Measure E4).restrict W) := by
    refine ⟨he.measurable, ?_⟩
    rw [← he.restrict_map, hmap, Measure.restrict_smul]
  refine ⟨hRows', hA4', ?_, ?_⟩
  · intro W p hp
    apply ae_of_ae_map (f := ⇑L) (p := p) he.measurable.aemeasurable
    rw [(hPush W).map_eq]
    exact Measure.ae_smul_measure hp c
  · intro W d
    have hc : |P.det| * c.toReal = 1 := by
      unfold c
      rw [hdet, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
      exact mul_inv_cancel₀ (abs_ne_zero.mpr L.toLinearEquiv.isUnit_det'.ne_zero)
    have hd : (∫ x in L ⁻¹' W, d (L x)) = c.toReal • ∫ y in W, d y := by
      exact ((hPush W).integral_comp he d).trans (integral_smul_measure d c)
    rw [integral_const_mul, hd, smul_eq_mul, ← mul_assoc, hc, one_mul]

end KnotHolonomy.ProofExecution20261113.OriginalLinearChartTransfersActualWeakRowsNullSetsAndIntegrals
