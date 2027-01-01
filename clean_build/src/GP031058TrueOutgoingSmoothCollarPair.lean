import GP031058OutgoingRetainedTangentOrientation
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
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
def physicalOuterRet (u : Circle × T) : originalSurfacePortion x d G :=
  ⟨actualOpenSurfaceEnd d.disk true (u.1,capAttachmentShift x d u.2),by
    change Completion.surfaceMap d.disk _ ∈ (capAttachmentOriginalPiece x d G : Set _)
    rw [actualOpenSurfaceEnd_ambient]
    exact (capAttachmentOriginalPoint x d G (d.representative u.1,u.2)).property⟩
theorem physicalOuter_exact (u : Circle × T) :
    pushedOutgoingToFull x d G (physicalOutgoingOverlapParam x d G u).val =
      retainedInDivisor x d G (physicalOuterRet x d G u) := by
  apply Subtype.ext
  change leftInclusion _ (Sum.inl (pushedOutgoing x d _).val) = rightInclusion _ (originalSurfacePointInPiece _ _ _ _)
  have hr : originalSurfacePointInPiece x d G (physicalOuterRet x d G u)=
      capAttachmentOriginalPoint x d G (d.representative u.1,u.2) :=
    Subtype.ext (actualOpenSurfaceEnd_ambient d.disk true _)
  rw [left_right_eq_iff,physicalOutgoingOverlapParam_point,hr]
  let v : actualTwoCapParameters x d := .inl (d.representative u.1,u.2)
  exact ⟨(actualTwoCapOverlap_source x d G ▸ mem_range_self v),actualTwoCapOverlap_on x d G v⟩
theorem physicalOuterRet_smooth :
    letI := G.surfaceCharts
    ContMDiff Completion.surfaceEndModel (𝓡 2) ∞ (physicalOuterRet x d G) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact (actualOpenSurfaceEnd_contMDiff G true).comp
    (contMDiff_fst.prodMk ((actualAttachmentShift_smooth x d).comp contMDiff_snd))
theorem physicalOutgoingOverlapParam_smooth :
    ContMDiff Completion.surfaceEndModel boundaryModel ∞ (physicalOutgoingOverlapParam x d G) := by
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  intro q
  apply outgoingSmoothRecognition x d Completion.surfaceEndModel (fun u=>(physicalOutgoingOverlapParam x d G u).val) q
    (continuous_subtype_val.comp (physicalOutgoingOverlapParam_cont x d G)).continuousAt
  have eq : (fun u=>(sourceCap x d).map (physicalOutgoingOverlapParam x d G u).val.val) =
      (fun u : Circle × T=>(capAttachmentCapPoint x d (d.representative u.1,u.2)).val) :=
    funext (fun u=>congrArg Subtype.val (physicalOutgoingOverlapParam_point x d G u))
  rw [eq]
  exact ((contMDiff_subtype_val.comp (actualOutgoingCapPoint_smooth x d)).comp
    ((d.representative.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) q
#print axioms physicalOuter_exact
#print axioms physicalOutgoingOverlapParam_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
