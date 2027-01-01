import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30ActualBranchOverlapWithLabels
import KnotHolonomy.ContractRevision20261109.SourceCurtainPolarNeighborhood
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open SourceCurtainPolarNeighborhood
def originalWholeV (n : ℕ) : Set (CapFilledCarrier x d n) :=
  capBranchedProjection x d n ⁻¹' curtainBallNeighborhood x d

theorem originalWholeV_isOpen (n : ℕ) : IsOpen (originalWholeV x d n) :=
  (curtainBallNeighborhood_isOpen x d).preimage (capBranchedProjection_continuous x d n)

theorem originalWholeV_contains_axis (n : ℕ) (p : CapSurface x) :
    capBranchInclusion x d n p∈originalWholeV x d n :=
  curtainBallNeighborhood_contains_curtain x d _ (sourceCapDivisor_subset_curtain x d ⟨p,rfl⟩)

/-- U and V are actual open subsets of the unchanged filled carrier. V contains
all of the entire curtain, and is not substituted by a small branch tube. -/
theorem originalWholeV_cover (n : ℕ) :
    slitOpenPart x d n ∪ originalWholeV x d n=univ := by
  apply eq_univ_of_forall
  intro z
  by_cases h : (capBranchedProjection x d n z).val∈sourceRadialCurtain x d
  · exact Or.inr (curtainBallNeighborhood_contains_curtain x d _ h)
  · exact Or.inl ((slitOpenPart_iff x d n z).mpr h)

theorem originalWholeOverlap (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    (⋃ j,filledSheetPiece x d n hn j ∩ originalWholeV x d n) = slitOpenPart x d n ∩ originalWholeV x d n ∧
    Pairwise (fun j k => Disjoint (filledSheetPiece x d n hn j ∩ originalWholeV x d n) (filledSheetPiece x d n hn k ∩ originalWholeV x d n)) ∧
    ∀ j, IsOpen (filledSheetPiece x d n hn j ∩ originalWholeV x d n) ∧ (filledSheetPiece x d n hn j ∩ originalWholeV x d n).Nonempty := by
  obtain ⟨a,b,c,t,_,e⟩ := overlapNumberedPieces x d n hn p _ (originalWholeV_isOpen x d n) (originalWholeV_contains_axis x d n p)
  exact ⟨a,b,fun j => ⟨c j,_,e j⟩⟩
#print axioms originalWholeV_cover
#print axioms originalWholeOverlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
