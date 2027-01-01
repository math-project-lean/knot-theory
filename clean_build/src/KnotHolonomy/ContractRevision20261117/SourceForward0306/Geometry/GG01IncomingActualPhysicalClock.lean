import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01LiteralPhysicalMeridianClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open GG20
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Family.KnotNormalTwoFrame
#check tubeMap_coe
#print tubeMap
#print ambientTube
#check ambientTube_hasFDerivAt_fiber_zero
#print incomingAttachmentCapPoint
#print incomingCapAmbient
#check unknotNormalReadout_position
theorem incomingPhysicalNormal_posScalar (t : capAttachmentTimeOpen x d) (v : Model 2) :
    ∃ c : ℝ,0<c ∧ unknotNormalReadout (incomingCapAmbient x d (tubeMap unknotRepresentative (1,v),t))=c • v := by
  change ∃ c : ℝ,0<c ∧ unknotNormalReadout (incomingCapPoint _ _ _).val=c • v
  rw [incomingCapPoint_value,tubeMap_coe]
  simp only [ambientTube,map_smul,map_add,unknotNormalReadout_position,unknotNormalReadout_normal,zero_add,smul_smul]
  have ht : 0<1-t.val/(2*capAttachmentWidth x d) := lt_trans (by norm_num) ((incomingRadiusClock (capAttachmentWidth x d) (capAttachmentWidth_pos x d) t).property.1)
  refine ⟨_,?_,rfl⟩
  exact mul_pos ht (scale_pos v)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingPhysicalNormal_posScalar
