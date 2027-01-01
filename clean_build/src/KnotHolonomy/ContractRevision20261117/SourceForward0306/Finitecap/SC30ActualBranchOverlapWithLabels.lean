import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30WholePhysicalSlitPartition
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30OriginalRadialIsWholeSheet
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30SimultaneousOriginalSlitApproach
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (hn : 0<n) (p : CapSurface x)
private abbrev hit (j : Fin n) (t : unitInterval) :=
  currentRadialFilledMap x d n hn (currentNumberedRadialSheet x d n hn j) (p,t)
theorem radial_in_correct_piece (j : Fin n) (t : unitInterval) (ht : t<1) :
    hit x d n hn p j t ∈ filledSheetPiece x d n hn j := by
  let a : Ico (0:ℝ) 1 := ⟨t.val,t.property.1,ht⟩
  refine ⟨capRadialInteriorMap x d (p,a),?_⟩
  change capCoverInclusion x d n _ = currentRadialFilled x d n _ (p,t)
  rw [currentRadialFilled_interior x d n _ (p,t) ht]
  exact congrArg (capCoverInclusion x d n) (originalRadial_is_exact_whole_sheet x d n _ p a).symm
/-- For every actual open neighborhood of this physical branch point, the overlap
splits into every numbered physical sheet; the witnesses all use the same radius. -/
theorem overlapNumberedPieces (W : Set (CapFilledCarrier x d n)) (ho : IsOpen W)
    (hp : capBranchInclusion x d n p ∈ W) :
    (⋃ j,filledSheetPiece x d n hn j ∩ W) = slitOpenPart x d n ∩ W ∧
    Pairwise (fun j k => Disjoint (filledSheetPiece x d n hn j ∩ W) (filledSheetPiece x d n hn k ∩ W)) ∧
    (∀ j,IsOpen (filledSheetPiece x d n hn j ∩ W)) ∧
    ∃ t : unitInterval,t<1 ∧ ∀ j : Fin n, hit x d n hn p j t ∈ filledSheetPiece x d n hn j ∩ W := by
  obtain ⟨t,ht,hits⟩ := trueOrderedSlitApproach x d n hn p W ho hp
  refine ⟨?_,fun j k h => (wholePiecesDisjoint x d n hn h).mono inter_subset_left inter_subset_left,
    fun j => (wholeFilledSheetOpen x d n hn j).inter ho,t,ht, fun j => ⟨radial_in_correct_piece x d n hn p j t ht,(hits j).2⟩⟩
  rw [←iUnion_inter,wholePiecesUnion]
/-- Direct unconditional instantiation in the original filled positively branched full disk chart,
not a declaration that the chart alone covers the nonaxis curtain. -/
theorem originalFullChartOverlapAll (j : Fin n) :
    IsOpen (filledSheetPiece x d n hn j ∩ range (capFullChartMap x d n p)) ∧
      (filledSheetPiece x d n hn j ∩ range (capFullChartMap x d n p)).Nonempty := by
  obtain ⟨_,_,opn,t,_,hits⟩ := overlapNumberedPieces x d n hn p _
    (SourceCapFilledChartEmbedding.capFullChartImage_isOpen x d n hn p)
    (SourceCapFilledChartEmbedding.capBranchPoint_mem_fullChart x d n p)
  exact ⟨opn j,_,hits j⟩
#print axioms overlapNumberedPieces
#print axioms originalFullChartOverlapAll
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
