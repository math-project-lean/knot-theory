import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartForwardField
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

/-- Every actual native inward integral curve becomes an actual coefficient
ODE in a chart containing its current point. Used to patch independently
constructed native local flows without assuming overlap equality. -/
theorem actualNativeCurve_chart_derivative (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (γ : ℝ → CapFilledCarrier x d n) (s : Set ℝ) (t : ℝ),
      γ t ∈ (chartAt (EuclideanHalfSpace 4) p).source →
      HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I γ s t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (γ t))) →
      HasDerivWithinAt ((extChartAt I p) ∘ γ)
        (actualInwardEuclideanChartVector x d n hn p ((extChartAt I p) (γ t))) s t := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro γ s t ht hγ
  let L : TangentSpace I (γ t) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (tangentSpaceCastModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
      ((extChartAt I p) (γ t))).toContinuousLinearMap.comp
        (mfderiv I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) (extChartAt I p) (γ t))
  let c := actualInwardEuclideanChartVector x d n hn p ((extChartAt I p) (γ t))
  have hchart : HasMFDerivAt I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
      (extChartAt I p) (γ t) L :=
    (hasMFDerivAt_extChartAt (I := I) ht).mdifferentiableAt.hasMFDerivAt
  have hL : L (actualNormalizedInwardVector x d n hn (γ t)) = c :=
    actualInwardEuclideanChartVector_forward_readback x d n hn p (γ t) ht
  have hD : L.comp (ContinuousLinearMap.toSpanSingleton ℝ
      (actualNormalizedInwardVector x d n hn (γ t))) = ContinuousLinearMap.toSpanSingleton ℝ c := by
    rw [ContinuousLinearMap.comp_toSpanSingleton,hL]
  have hc := hchart.comp_hasMFDerivWithinAt t hγ
  have hh : HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ((extChartAt I p) ∘ γ) s t
      (ContinuousLinearMap.toSpanSingleton ℝ c) :=
    Eq.mp (congrArg (fun D => HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ((extChartAt I p) ∘ γ) s t D) hD) hc
  have hF : HasFDerivWithinAt ((extChartAt I p) ∘ γ)
      (ContinuousLinearMap.toSpanSingleton ℝ c) s t := hh.hasFDerivWithinAt
  simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hF.hasDerivWithinAt

#print axioms actualNativeCurve_chart_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
