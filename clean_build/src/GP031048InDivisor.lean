import GP031048Coordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "I4" => 𝓘(ℝ,V4)
local notation "I2" => 𝓡 2

local notation "V2" => EuclideanSpace ℝ (Fin 2)
theorem incoming_physical_preimage (q : incomingCapBall) :
    incomingInclusion x d G q ∈ quotientPhysicalDivisor x d G ↔ q ∈ incomingCapDivisor := by
  exact Set.ext_iff.mp (physicalDivisor_quotient_preimage x d G) (Sum.inl (Sum.inr q))
def incomingDiskInDivisor (z : physicalIncomingDisk) : quotientPhysicalDivisor x d G :=
  let q := incomingPlaneDiskHomeomorph z
  ⟨incomingInclusion x d G q.val,(incoming_physical_preimage x d G q.val).mpr q.property⟩
theorem incomingDiskInDivisor_range :
    range (incomingDiskInDivisor x d G) = Subtype.val ⁻¹' range (incomingInclusion x d G) := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(incomingPlaneDiskHomeomorph z).val,rfl⟩
  · rintro ⟨q,eq⟩
    have hq := (incoming_physical_preimage x d G q).mp (eq.symm ▸ y.property)
    let w : incomingCapDivisor := ⟨q,hq⟩
    refine ⟨incomingPlaneDiskHomeomorph.symm w,Subtype.ext ?_⟩
    change incomingInclusion x d G (incomingPlaneDiskHomeomorph (incomingPlaneDiskHomeomorph.symm w)).val = y.val
    rw [incomingPlaneDiskHomeomorph.apply_symm_apply]; exact eq
theorem incomingDiskInDivisor_isOpenEmbedding : IsOpenEmbedding (incomingDiskInDivisor x d G) := by
  let := actualAmbientTopology x d G
  have i := incomingInclusion_open x d G
  have m : IsEmbedding ((Subtype.val : quotientPhysicalDivisor x d G → ActualTwoCapAttachment x d G) ∘ incomingDiskInDivisor x d G) :=
    i.isEmbedding.comp (IsEmbedding.subtypeVal.comp incomingPlaneDiskHomeomorph.isEmbedding)
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp m,?_⟩
  rw [incomingDiskInDivisor_range]
  exact i.isOpen_range.preimage continuous_subtype_val
#print axioms incomingDiskInDivisor_isOpenEmbedding
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
