import GP031056ActualIncomingRayAgreement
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

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
theorem retainedPiece_smooth :
    letI := G.surfaceCharts; let := G.ambientCharts
    ContMDiff I2 I4 ∞ (originalSurfacePointInPiece x d G) := by
  let := G.surfaceCharts; let := G.ambientCharts
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact G.surfaceEmbedding.contMDiff.comp contMDiff_subtype_val
def retainedIncomingBand : TopologicalSpace.Opens (originalSurfacePortion x d G) := by
  let := G.surfaceCharts; let := G.ambientCharts
  exact ⟨originalSurfacePointInPiece x d G ⁻¹' (actualOriginalSideBand x d G false : Set _),
    (actualOriginalSideBand x d G false).isOpen.preimage (retainedPiece_smooth x d G).continuous⟩
def retainedBandLift (p : retainedIncomingBand x d G) : actualOriginalSideBand x d G false :=
  ⟨originalSurfacePointInPiece x d G p.val,p.property⟩
def retainedSeamAxis (P : GP01Data x d G) (p : retainedIncomingBand x d G) : GP031042Band.actualIncomingCapBand x d :=
  let := G.ambientCharts; let := G.ambientManifold
  P.incoming.symm (retainedBandLift x d G p)
theorem retainedSeamAxis_incidence (P : GP01Data x d G) (p : retainedIncomingBand x d G) :
    incomingInclusion x d G (retainedSeamAxis x d G P p).val = originalSurfacePointInX x d G p.val := by
  let := G.ambientCharts; let := G.ambientManifold
  apply (incoming_original_incidence x d G P _ _).mpr
  exact ⟨_,rfl,congrArg Subtype.val (P.incoming.apply_symm_apply (retainedBandLift x d G p))⟩
def retainedSeamToDisk (P : GP01Data x d G) (p : retainedIncomingBand x d G) : physicalIncomingDisk :=
  incomingPlaneDiskHomeomorph.symm ⟨(retainedSeamAxis x d G P p).val,
    (incoming_physical_preimage x d G _).mp (by
      rw [retainedSeamAxis_incidence]; exact (retainedInDivisor x d G p.val).property)⟩
theorem retainedSeamToDisk_smooth (P : GP01Data x d G) :
    letI := G.surfaceCharts
    ContMDiff I2 I2 ∞ (retainedSeamToDisk x d G P) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.ambientCharts; let := G.ambientManifold
  have h : ContMDiff I2 I4 ∞ (retainedBandLift x d G) :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp ((retainedPiece_smooth x d G).comp contMDiff_subtype_val)
  have h₁ : ContMDiff I2 I4 ∞ (retainedSeamAxis x d G P) := by
    unfold retainedSeamAxis
    exact P.incoming.symm.contMDiff.comp h
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact physicalPlaneOut.contMDiff.comp (contMDiff_subtype_val.comp (contMDiff_subtype_val.comp h₁))
theorem retainedSeamToDisk_exact (P : GP01Data x d G) (p : retainedIncomingBand x d G) :
    incomingDiskInDivisor x d G (retainedSeamToDisk x d G P p) = retainedInDivisor x d G p.val := by
  apply Subtype.ext
  change incomingInclusion x d G (incomingPlaneDiskHomeomorph (incomingPlaneDiskHomeomorph.symm _)).val = _
  rw [incomingPlaneDiskHomeomorph.apply_symm_apply]
  exact retainedSeamAxis_incidence x d G P p
#print axioms retainedSeamToDisk_smooth
#print axioms retainedSeamToDisk_exact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
