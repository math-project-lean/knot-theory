import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualInwardBox
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeCurveDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DefinerDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01UnitTime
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

/-- Exact time readback for an actually constructed original native local
flow. In particular boundary initial data has defining function equal to t. -/
theorem actualBoundary_native_unitTime (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
    ∃ v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ∃ K : NNReal, ∃ hK : LipschitzWith K v, ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ range I, dist y q < δ → ∀ t ∈ Set.Ico 0 δ,
          actualBoundaryDefiningCandidate x d n hn
            ((extChartAt I p).symm (ODE.globalSolution v hK y t)) =
          actualBoundaryDefiningCandidate x d n hn ((extChartAt I p).symm y) + t := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  obtain ⟨v,K,hK,δ,hδ,hv,hc,hbox⟩ := actualInwardChart_positive_flow_box x d n hn p hp
  refine ⟨v,K,hK,δ,hδ,?_⟩
  intro y hyI hy t ht
  let γ := (extChartAt I p).symm ∘ ODE.globalSolution v hK y
  have hmap : MapsTo (ODE.globalSolution v hK y) (Set.Ico 0 δ) (extChartAt I p).target := by
    intro s hs
    have hb := hbox y hyI hy s hs.1 hs.2
    have hz0 : 0 ≤ (ODE.globalSolution v hK y s).ofLp 0 := by
      rcases hb.1 with ⟨z,hz⟩
      exact hz ▸ z.property
    exact ⟨hz0,hb.2.1.1⟩
  have hder (s : ℝ) (hs : s ∈ Set.Ico 0 δ) :
      HasDerivWithinAt (actualBoundaryDefiningCandidate x d n hn ∘ γ) 1 (Set.Ico 0 δ) s := by
    have hb := hbox y hyI hy s hs.1 hs.2
    have hd := (ODE.hasDerivAt_globalSolution v hK y s).hasDerivWithinAt (s := Set.Ico 0 δ)
    rw [hb.2.2.1] at hd
    have hnative := actualChart_pullback_inward_derivative x d n hn p (ODE.globalSolution v hK y)
      (Set.Ico 0 δ) s hs hmap hd
    exact actualDefiner_derivative_along_inward_curve x d n hn γ (Set.Ico 0 δ) s hb.2.1.2 hnative
  have htime := unitDerivative_Ico_affine hδ hder t ht
  simpa only [γ, Function.comp_apply,ODE.globalSolution_zero] using htime

#print axioms actualBoundary_native_unitTime
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
