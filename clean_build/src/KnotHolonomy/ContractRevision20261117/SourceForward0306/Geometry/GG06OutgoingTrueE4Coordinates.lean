import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OutgoingSameXOpen
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08InteriorByProjection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceCapFullDiskTransition GP02
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (G : Completion.Geometry d.disk)
open SourceActualCapInteriorModel SourceInteriorEuclideanCharts SC02 DG08 GC01
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
#print ActualCapInteriorProductForms075.ActualCapInterior

def fullPieceInTrueInterior (r : outgoingFullPiece x d n) : ActualCapInteriorProductForms075.ActualCapInterior x d n hn :=
  ⟨r.val,Classical.not_not.mp (actualInterior_of_projection_norm_lt_one x d n hn r.val (by have h : (capBranchedProjection x d n r.val).val ∈ Metric.ball (0:E4) 1 := r.property; simpa only [Metric.mem_ball,dist_zero_right] using h))⟩
theorem fullPieceInTrueInterior_open : IsOpenEmbedding (fullPieceInTrueInterior x d n hn) := by
  have h : IsEmbedding ((Subtype.val : ActualCapInteriorProductForms075.ActualCapInterior x d n hn → CapFilledCarrier x d n) ∘ fullPieceInTrueInterior x d n hn) := IsEmbedding.subtypeVal
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp h,?_⟩
  have eq : range (fullPieceInTrueInterior x d n hn) =
      (Subtype.val : ActualCapInteriorProductForms075.ActualCapInterior x d n hn → CapFilledCarrier x d n) ⁻¹' (outgoingFullPiece x d n : Set _) := by
    ext q; constructor
    · rintro ⟨r,rfl⟩; exact r.property
    · intro hq; exact ⟨⟨q.val,hq⟩,Subtype.ext rfl⟩
  rw [eq]; exact (outgoingFullPiece x d n).isOpen.preimage continuous_subtype_val
def outgoingE4Chart (r : outgoingFullPiece x d n) : OpenPartialHomeomorph (outgoingFullPiece x d n) E4 := by
  letI : Nonempty (outgoingFullPiece x d n) := ⟨r⟩
  exact ((fullPieceInTrueInterior_open x d n hn).toOpenPartialHomeomorph _).trans (sc02Chart x d n hn (fullPieceInTrueInterior x d n hn r))
theorem outgoingE4Chart_center (r : outgoingFullPiece x d n) : r ∈ (outgoingE4Chart x d n hn r).source := by
  letI : Nonempty (outgoingFullPiece x d n) := ⟨r⟩
  letI := capInteriorEuclideanChartedSpace x d n hn
  refine ⟨?_,?_⟩
  · change r ∈ ((fullPieceInTrueInterior_open x d n hn).toOpenPartialHomeomorph _).source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial
  · exact mem_chart_source E4 (fullPieceInTrueInterior x d n hn r)
def outgoingE4Project (r : outgoingFullPiece x d n) (z : (outgoingE4Chart x d n hn r).target) :
    ActualTwoCapAttachment x d G := outgoingSameXProj x d n G ((outgoingE4Chart x d n hn r).symm z.val)
theorem outgoingE4Project_range (r : outgoingFullPiece x d n) : range (outgoingE4Project x d n hn G r) =
    outgoingSameXProj x d n G '' (outgoingE4Chart x d n hn r).source := by
  let e := outgoingE4Chart x d n hn r
  ext y; constructor
  · rintro ⟨z,rfl⟩; exact ⟨e.symm z.val,e.map_target z.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨⟨e q,e.map_source hq⟩,congrArg (outgoingSameXProj x d n G) (e.left_inv hq)⟩
#print axioms outgoingE4Chart_center
#print axioms outgoingE4Project_range
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
