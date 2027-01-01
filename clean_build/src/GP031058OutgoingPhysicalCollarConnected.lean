import GP031058OutgoingSeamLiteralConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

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
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)

local notation "I2" => 𝓡 2

local notation "T" => capAttachmentTimeOpen x d
def physicalOutgoingOverlapParam (q : Circle × T) : outgoingMeetsRetained x d G := by
  let a := (outgoing_parameter_seam_glue x d G q.1 q.2).choose
  refine ⟨a,?_⟩
  obtain ⟨b,h₁,h₂,h₃⟩ := (outgoing_parameter_seam_glue x d G q.1 q.2).choose_spec
  exact ⟨b,Subtype.ext h₃.symm⟩
theorem physicalOutgoingOverlapParam_point (q : Circle × T) :
    (pushedOutgoing x d (physicalOutgoingOverlapParam x d G q).val).val =
      capAttachmentCapPoint x d (d.representative q.1,q.2) := by
  exact (outgoing_parameter_seam_glue x d G q.1 q.2).choose_spec.choose_spec.1
theorem physicalOutgoingOverlapParam_surj : Surjective (physicalOutgoingOverlapParam x d G) := by
  intro v
  obtain ⟨θ,t,h,_⟩ := outerSeam_everyPoint x d G v
  refine ⟨(θ,t),Subtype.ext ((pushedOutgoing_bijective x d).1 (Subtype.ext ?_))⟩
  exact (physicalOutgoingOverlapParam_point x d G (θ,t)).trans h.symm
theorem physicalOutgoingOverlapParam_cont : Continuous (physicalOutgoingOverlapParam x d G) := by
  apply Continuous.subtype_mk
  apply (outgoingSurfaceHomeomorph x d).isEmbedding.isInducing.continuous_iff.mpr
  apply Continuous.subtype_mk
  change Continuous (fun q : Circle × T => (pushedOutgoing x d (physicalOutgoingOverlapParam x d G q).val).val)
  simp_rw [physicalOutgoingOverlapParam_point]
  exact (capAttachmentCapPoint_isOpenEmbedding x d).continuous.comp
    ((d.representative.contMDiff.continuous.comp continuous_fst).prodMk continuous_snd)
theorem physicalOutgoingOverlap_preconnected : PreconnectedSpace (outgoingMeetsRetained x d G) := by
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  constructor
  have hh := isPreconnected_range (physicalOutgoingOverlapParam_cont x d G)
  rwa [(physicalOutgoingOverlapParam_surj x d G).range_eq] at hh
#print axioms physicalOutgoingOverlap_preconnected
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
