import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartInverseField
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Actual chain-rule bridge back to the original native tangent bundle,
including the one-sided time derivative at the original boundary. -/
theorem actualChart_pullback_inward_derivative (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (Z : ℝ → EuclideanSpace ℝ (Fin 4)) (s : Set ℝ) (t : ℝ),
      t ∈ s → MapsTo Z s (extChartAt I p).target →
      HasDerivWithinAt Z (actualInwardEuclideanChartVector x d n hn p (Z t)) s t →
      HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I ((extChartAt I p).symm ∘ Z) s t
        (ContinuousLinearMap.toSpanSingleton ℝ
          (actualNormalizedInwardVector x d n hn ((extChartAt I p).symm (Z t)))) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro Z s t ht hmap hZ
  have hout := (mdifferentiableWithinAt_extChartAt_symm (I := I) (hmap ht)).hasMFDerivWithinAt
  have hin := hZ.hasFDerivWithinAt.hasMFDerivWithinAt
  have hc := hout.comp t hin (by
    intro r hr
    have hpos : 0 ≤ (Z r).ofLp 0 := (hmap hr).1
    exact ⟨⟨Z r,hpos⟩,rfl⟩)
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace I ((extChartAt I p).symm (Z t)) :=
    mfderivWithin (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) I
      (extChartAt I p).symm (range I) (Z t)
  have hL : L (actualInwardEuclideanChartVector x d n hn p (Z t)) =
      actualNormalizedInwardVector x d n hn ((extChartAt I p).symm (Z t)) :=
    actualInwardEuclideanChartVector_inverse_readback x d n hn p (Z t) (hmap ht)
  have hD : L.comp (ContinuousLinearMap.toSpanSingleton ℝ
      (actualInwardEuclideanChartVector x d n hn p (Z t))) =
      ContinuousLinearMap.toSpanSingleton ℝ
        (actualNormalizedInwardVector x d n hn ((extChartAt I p).symm (Z t))) := by
    rw [ContinuousLinearMap.comp_toSpanSingleton,hL]
  exact Eq.mp (congrArg (fun D => HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I
    ((extChartAt I p).symm ∘ Z) s t D) hD) hc

#print axioms actualChart_pullback_inward_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
