import GP031052OutgoingLaw
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
theorem incomingSigmaAmbient_smooth (P : GP01Data x d G) :
    letI := actualPieceChartedSpace x d G
    ContMDiff I2 I4 ∞ (incomingDiskPointInX x d G) := by
  let := actualPieceChartedSpace x d G
  have hg : ContMDiff I4 I4 ∞ (incomingInclusion x d G) :=
    contMDiff_subtype_val.comp (incomingPieceDiffeomorph x d G P).contMDiff
  exact hg.comp incomingDiskToBall_smooth
theorem retainedSigmaAmbient_smooth (P : GP01Data x d G) :
    letI := G.surfaceCharts; letI := actualPieceChartedSpace x d G
    ContMDiff I2 I4 ∞ (originalSurfacePointInX x d G) :=
  originalSurfacePointInX_smooth x d G P
variable {E Z H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (J : ModelWithCorners ℝ E H) [TopologicalSpace Z] [ChartedSpace H Z]
theorem incomingSigmaAmbient_recognition (P : GP01Data x d G) (h : Z → physicalIncomingDisk)
    (hs : letI := actualPieceChartedSpace x d G
          ContMDiff J I4 ∞ (incomingDiskPointInX x d G ∘ h)) :
    ContMDiff J I2 ∞ h := by
  let := actualPieceChartedSpace x d G
  let D := incomingPieceDiffeomorph x d G P
  let f := incomingDiskToBall ∘ h
  have ha : ContMDiff J I4 ∞ (D ∘ f) := (ContMDiff.subtypeVal_comp_iff _ _).mp hs
  have hf : ContMDiff J I4 ∞ f :=
    (D.symm.contMDiff.comp ha).congr fun y => (D.symm_apply_apply (f y)).symm
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  have smooth := physicalPlaneOut.contMDiff.comp (contMDiff_subtype_val.comp hf)
  exact smooth.congr (fun z => (physicalPlaneOut_in (h z).val).symm)
#print axioms incomingSigmaAmbient_recognition
#print axioms retainedSigmaAmbient_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
