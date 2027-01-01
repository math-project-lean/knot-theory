import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30WholeSlitLabelledSheets
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30ActualPhysicalSlitOpen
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
variable (hn : 0<n)
def filledSheetPiece (j : Fin n) : Set (CapFilledCarrier x d n) :=
  range (fun s => capCoverInclusion x d n (wholeSlitSheet x d n (currentNumberedRadialSheet x d n hn j) s))
theorem wholeFilledSheetOpen (j : Fin n) : IsOpen (filledSheetPiece x d n hn j) :=
  ((capCoverInclusion_isOpenEmbedding x d n).comp (wholeSlitSheet_openEmbedding x d n _)).isOpen_range
theorem wholePiecesDisjoint : Pairwise (fun j k => Disjoint (filledSheetPiece x d n hn j) (filledSheetPiece x d n hn k)) := by
  intro j k hjk
  apply disjoint_left.mpr
  rintro z ⟨a,rfl⟩ ⟨b,hab⟩
  have eq := (capCoverInclusion_isOpenEmbedding x d n).injective hab
  have hb := congrFun (wholeSlitSheet_projects x d n (currentNumberedRadialSheet x d n hn k)) b
  have ha := congrFun (wholeSlitSheet_projects x d n (currentNumberedRadialSheet x d n hn j)) a
  have eab := sourceCapSlitInclusion_injective x d (hb.symm.trans ((congrArg (capCyclicCoverProjection x d n) eq).trans ha))
  subst b
  exact hjk ((currentNumberedRadialSheet x d n hn).injective ((wholeSlitSheet_bijectiveAt x d n a).injective (Subtype.ext eq.symm)))
theorem wholePiecesUnion : (⋃ j,filledSheetPiece x d n hn j) = slitOpenPart x d n := by
  ext z;constructor
  · intro hz
    obtain ⟨j,s,rfl⟩ := mem_iUnion.mp hz
    refine ⟨⟨wholeSlitSheet x d n (currentNumberedRadialSheet x d n hn j) s,?_⟩,rfl⟩
    exact ⟨s,(congrFun (wholeSlitSheet_projects x d n _) s).symm⟩
  · rintro ⟨e,rfl⟩
    obtain ⟨s,hs⟩ := e.property
    obtain ⟨a,ha⟩ := (wholeSlitSheet_bijectiveAt x d n s).surjective ⟨e.val,hs.symm⟩
    obtain ⟨j,rfl⟩ := (currentNumberedRadialSheet x d n hn).surjective a
    exact mem_iUnion.mpr ⟨j,s,congrArg (capCoverInclusion x d n) (congrArg Subtype.val ha)⟩
#print axioms wholePiecesDisjoint
#print axioms wholePiecesUnion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
