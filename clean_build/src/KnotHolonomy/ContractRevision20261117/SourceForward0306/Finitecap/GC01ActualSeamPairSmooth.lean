import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompatibleSeamTransition
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleSeamCharts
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

theorem collarDoublePartialSeam_eqOn {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (p q : B) :
    EqOn (collarDoublePartialSeam B U ε hU e he q)
      (collarDoublePartialSeam B U ε hU e he p)
      (collarDoublePartialSeam B U ε hU e he p).source := by
  intro z hz
  change z ∈ range (doubleSubsetMap B U) at hz
  dsimp only [collarDoublePartialSeam]
  rw [openSubsetChart_apply _ _ _ _ _ _ _ z hz,
    openSubsetChart_apply _ _ _ _ _ _ _ z hz]

/-- Actual original boundary charts supply the required smooth tangential
transition. The SAME collar's signed normal coordinate is unchanged, even
though each chart has a different irrelevant off-domain default. -/
theorem actualOriginalSeamPair_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (CapFilledCarrier x d n)) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct (actualBoundary x d n hn) ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary (actualBoundary x d n hn) U ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (p q : actualBoundary x d n hn) :
    let C := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he p
      (actualBoundaryPartialChart x d n hn p)
    let D := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he q
      (actualBoundaryPartialChart x d n hn q)
    ContDiffOn ℝ ∞ (fun u => D (C.symm u)) (C.target ∩ C.symm ⁻¹' D.source) :=
  compatibleSeamTransition_smooth
    (collarDoublePartialSeam (actualBoundary x d n hn) U ε hU e he p)
    (collarDoublePartialSeam (actualBoundary x d n hn) U ε hU e he q)
    (collarDoublePartialSeam_eqOn (actualBoundary x d n hn) U ε hU e he p q)
    (actualBoundaryPartialChart x d n hn p) (actualBoundaryPartialChart x d n hn q)
    (actualBoundaryPartialChart_transition_smooth x d n hn p q)

#print axioms collarDoublePartialSeam_eqOn
#print axioms actualOriginalSeamPair_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
