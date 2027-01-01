import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03PushedOutgoingSurface
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
theorem outgoingParameter_interior (p : outgoingParameterOpen x d) : boundaryModel.IsInteriorPoint p.val := by
  apply (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  intro h
  have v := ((sourceCap x d).norm_eq_one_iff p.val).mpr h
  have t : (sourceCap x d).map p.val ∈ Metric.ball (0 : V4) 1 := p.property
  rw [Metric.mem_ball,dist_zero_right,v] at t
  exact (lt_irrefl _ t)
def outgoingSubIdentification :
    outgoingSurfaceSet x d = (outgoingInclusion x d G ⁻¹' quotientPhysicalDivisor x d G : Set (capAttachmentBall x d)) := by
  ext q
  exact (physicalSource_exact x d G (Sum.inl (Sum.inl q))).symm
def outgoingSurfaceToDivisor (q : outgoingSurfaceSet x d) : quotientPhysicalDivisor x d G :=
  ⟨outgoingInclusion x d G q.val,(physicalSource_exact x d G (Sum.inl (Sum.inl q.val))).mpr q.property⟩
theorem outgoingSurfaceToDivisor_isOpenEmbedding : IsOpenEmbedding (outgoingSurfaceToDivisor x d G) := by
  let D := quotientPhysicalDivisor x d G
  let f := outgoingInclusion x d G
  have hf := outgoingInclusion_open x d G
  have h : IsOpenEmbedding (D.restrictPreimage f) := .of_continuous_injective_isOpenMap
    ((hf.continuous.comp continuous_subtype_val).subtype_mk _) (fun a b ab => Subtype.ext (hf.injective (congrArg Subtype.val ab)))
    (hf.isOpenMap.restrictPreimage D)
  exact h.comp (Homeomorph.setCongr (outgoingSubIdentification x d G)).isOpenEmbedding
def pushedOutgoingToFull : outgoingParameterOpen x d → quotientPhysicalDivisor x d G :=
  outgoingSurfaceToDivisor x d G ∘ outgoingSurfaceHomeomorph x d
theorem pushedOutgoingToFull_isOpenEmbedding : IsOpenEmbedding (pushedOutgoingToFull x d G) :=
  (outgoingSurfaceToDivisor_isOpenEmbedding x d G).comp (outgoingSurfaceHomeomorph x d).isOpenEmbedding
theorem pushedOutgoingToFull_range : range (pushedOutgoingToFull x d G) = range (outgoingSurfaceToDivisor x d G) := by
  rw [pushedOutgoingToFull,Set.range_comp,(outgoingSurfaceHomeomorph x d).surjective.range_eq,Set.image_univ]
#print axioms outgoingParameter_interior
#print axioms pushedOutgoingToFull_isOpenEmbedding
#print axioms pushedOutgoingToFull_range
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
