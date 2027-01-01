import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualUnitTime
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

/-- Clock law for a SPECIFIED actual Euclidean flow satisfying the already
proved native box readbacks. This allows the exact same vector-field choice
to be retained through the inverse-function construction. -/
theorem actualSpecifiedFlow_unitTime (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (K : NNReal) (hv : LipschitzWith K v) (y : EuclideanSpace ℝ (Fin 4)) (a : ℝ),
      0 < a →
      MapsTo (ODE.globalSolution v hv y) (Set.Ico 0 a) (extChartAt I p).target →
      (∀ t ∈ Set.Ico 0 a, (extChartAt I p).symm (ODE.globalSolution v hv y t)
        ∈ actualPositiveSpeedRegion x d n hn) →
      (∀ t ∈ Set.Ico 0 a, v (ODE.globalSolution v hv y t) =
        actualInwardEuclideanChartVector x d n hn p (ODE.globalSolution v hv y t)) →
      ∀ t ∈ Set.Ico 0 a,
        actualBoundaryDefiningCandidate x d n hn ((extChartAt I p).symm (ODE.globalSolution v hv y t)) =
          actualBoundaryDefiningCandidate x d n hn ((extChartAt I p).symm y) + t := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro v K hv y a ha hmap hregion hcoeff t ht
  let γ := (extChartAt I p).symm ∘ ODE.globalSolution v hv y
  have hr (s : ℝ) (hs : s ∈ Set.Ico 0 a) :
      HasDerivWithinAt (actualBoundaryDefiningCandidate x d n hn ∘ γ) 1 (Set.Ico 0 a) s := by
    have hd := (ODE.hasDerivAt_globalSolution v hv y s).hasDerivWithinAt (s := Set.Ico 0 a)
    rw [hcoeff s hs] at hd
    have hnative := actualChart_pullback_inward_derivative x d n hn p
      (ODE.globalSolution v hv y) (Set.Ico 0 a) s hs hmap hd
    exact actualDefiner_derivative_along_inward_curve x d n hn γ (Set.Ico 0 a) s
      (hregion s hs) hnative
  have hh := unitDerivative_Ico_affine ha hr t ht
  simpa only [γ,Function.comp_apply,ODE.globalSolution_zero] using hh

#print axioms actualSpecifiedFlow_unitTime
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
