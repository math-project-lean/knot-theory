import KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualCurvatureEnergyDensity
import KnotHolonomy.ProofExecution20261113.OriginalLinearChartTransfersActualWeakRowsNullSetsAndIntegrals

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
open KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualCurvatureEnergyDensity
open KnotHolonomy.ProofExecution20261113.OriginalLinearChartTransfersActualWeakRowsNullSetsAndIntegrals

namespace KnotHolonomy.ProofExecution20261113.OriginalLinearNormalizationKeepsTheActualPhysicalMassOnEverySubregion

theorem the_same_linear_normalization_keeps_the_actual_curvature_rows_and_mass_on_every_subregion :
  ∀ (L : E4 ≃L[ℝ] E4) (g : MetricField) (K O : Set E4) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let Ap := fun (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A a (L x)
    let Jp := fun (i j : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • J a b (L x)
    let h := fun x : E4 => Pᵀ * (g (L x) * P)
    (∀ x ∈ K, (g x).PosDef) → P.det = LinearMap.det L.toLinearEquiv.toLinearMap →
    IsCompact K → IsOpen O → O ⊆ K →
    OriginalNativeAffineWeakRows K O A J →
    (∀ i, MemLp (A i) 4 ((volume : Measure E4).restrict K)) →
    OriginalNativeAffineWeakRows (L ⁻¹' K) (L ⁻¹' O) Ap Jp ∧
    (∀ i, MemLp (Ap i) 4 ((volume : Measure E4).restrict (L ⁻¹' K))) ∧
    (∀ x ∈ L ⁻¹' K, ∀ i j,
      curvatureRow (fun i => Ap i x) (fun i j => Jp i j x) i j =
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) •
        curvatureRow (fun i => A i (L x)) (fun i j => J i j (L x)) a b) ∧
    (∀ x ∈ L ⁻¹' K, nativeObservedEnergyDensity h Ap Jp x =
      |P.det| * nativeObservedEnergyDensity g A J (L x)) ∧
    (∀ W : Set E4, W ⊆ K → MeasurableSet W →
      (∫ x in L ⁻¹' W, nativeObservedEnergyDensity h Ap Jp x) =
        ∫ x in W, nativeObservedEnergyDensity g A J x) := by
  intro L g K O A J P Ap Jp h hg hdet hK hO hOK hRows hA4
  obtain ⟨hRows', hA4', _, hJac⟩ :=
    the_same_linear_chart_transfers_the_actual_weak_rows_null_sets_and_jacobians
      L K O A J hdet hK hO hOK hRows hA4
  have hP : P.det ≠ 0 := by
    rw [hdet]
    exact L.toLinearEquiv.isUnit_det'.ne_zero
  have hp (x : E4) (hx : x ∈ L ⁻¹' K) :=
    the_actual_linear_pullback_preserves_the_ordered_curvature_contraction_and_density
      (g (L x)) P (fun i => A i (L x)) (fun i j => J i j (L x)) (hg (L x) hx) hP
  have hd (x : E4) (hx : x ∈ L ⁻¹' K) :
      nativeObservedEnergyDensity h Ap Jp x =
        |P.det| * nativeObservedEnergyDensity g A J (L x) :=
    (hp x hx).2.2.2
  refine ⟨hRows', hA4', fun x hx => (hp x hx).2.1, hd, ?_⟩
  intro W hWK hW
  refine Eq.trans ?_ (hJac W (nativeObservedEnergyDensity g A J))
  apply setIntegral_congr_fun (hW.preimage L.continuous.measurable)
  intro x hx
  exact hd x (hWK hx)

end KnotHolonomy.ProofExecution20261113.OriginalLinearNormalizationKeepsTheActualPhysicalMassOnEverySubregion
