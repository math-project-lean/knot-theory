import GP031061AllThreeBranchTangentIsomorphisms
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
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

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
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
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2


open KnotHolonomy.Geometry.SurfaceLocalGeometry

open Filter Topology
open scoped Topology
set_option quotPrecheck false
local notation "S" => (sourceCapSurface x).core.carrier
local notation "SC" => OpenPartialHomeomorph S HalfPlane





open SurfaceOrient
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
local notation "Y" => OriginalSigma x d G
variable (P : GP01Data x d G)
local notation "R" => actualSigmaRay x d G P
abbrev physInImage := GP031046.pieceImage (incomingDiskInDivisor_isOpenEmbedding x d G)
abbrev physOutImage := GP031046.pieceImage (pushedOutgoingToFull_isOpenEmbedding x d G)
abbrev physRetImage := GP031046.pieceImage (retainedInDivisor_open x d G)
section
theorem actualIncomingRealizedPatch (p₀ : physicalIncomingDisk)
    : letI := originalSigmaChartedSpace x d G
      ∀ (D : Diffeomorph I2 I2 physicalIncomingDisk (physInImage x d G) ∞)
    (_hD : ∀p,(D p).val=incomingDiskInDivisor x d G p),    ∃C : RealizedPatch Y R,incomingDiskInDivisor x d G p₀∈C.U := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  intro D hD
  apply patchFromActualBranch I2 (incomingDiskInDivisor_isOpenEmbedding x d G) D hD p₀ ⊤
    (Subtype.val : physicalIncomingDisk→Plane) contMDiff_subtype_val.contMDiffOn (by trivial)
    (signedPlaneOrientation 1 one_ne_zero) (fun p _=>(actualBranch_bijective x d G P).2.1 p |>.2)
  intro p _ w
  rw [show R (incomingDiskInDivisor x d G p) w ↔ inNativeRay x d G p w from
    actualSigmaRay_on_every_piece x d G P (.inl (.inr p)) w]
  unfold inNativeRay
  simp only [openModelInclusion_mfderiv_eq_id,signedPlaneOrientation,one_smul]
  rfl
theorem actualRetainedRealizedPatch (p₀ : originalSurfacePortion x d G)
    : letI := originalSigmaChartedSpace x d G
      letI := G.surfaceCharts
      ∀ (D : Diffeomorph I2 I2 (originalSurfacePortion x d G) (physRetImage x d G) ∞)
    (_hD : ∀p,(D p).val=retainedInDivisor x d G p),    ∃C : RealizedPatch Y R,retainedInDivisor x d G p₀∈C.U := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  let := G.surfaceCharts; let := G.surfaceManifold; let := G.surfaceT2
  intro D hD
  apply patchFromActualBranch I2 (retainedInDivisor_open x d G) D hD p₀ ⊤
    (Subtype.val : originalSurfacePortion x d G→Completion.Surface d.disk) contMDiff_subtype_val.contMDiffOn (by trivial)
    G.surfaceOrientation (fun p _=>(actualBranch_bijective x d G P).2.2 p |>.2)
  intro p _ w
  rw [show R (retainedInDivisor x d G p) w ↔ retNativeRay x d G p w from
    actualSigmaRay_on_every_piece x d G P (.inr p) w]
  unfold retNativeRay; simp only [openModelInclusion_mfderiv_eq_id]; rfl
theorem actualOutgoingRealizedPatch (p₀ : outgoingParameterOpen x d)
    : letI := originalSigmaChartedSpace x d G
      ∀ (D : Diffeomorph boundaryModel I2 (outgoingParameterOpen x d) (physOutImage x d G) ∞)
    (_hD : ∀p,(D p).val=pushedOutgoingToFull x d G p),    ∃C : RealizedPatch Y R,pushedOutgoingToFull x d G p₀∈C.U := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  intro D hD
  obtain ⟨e,he,hs⟩ := (sourceCapSurface x).core.orientation.covers p₀.val
  let U : TopologicalSpace.Opens (outgoingParameterOpen x d) :=
    ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtype_val⟩
  let r := outgoingSign x d G P
  have hn : r≠0 := by rcases (outgoingSign_spec x d G P).1 with h|h <;> change r=_ at h <;> rw [h] <;> norm_num
  have gs : ContMDiffOn boundaryModel I2 ∞ (capNativeChart x d e) U := by
    intro p hp; exact ((OpenPartialHomeomorph.contMDiffAt_extend ((sourceCapSurface x).core.orientation.smooth he) hp).comp p
      (f:=(Subtype.val : outgoingParameterOpen x d→S)) (contMDiff_subtype_val (n:=∞) p)).contMDiffWithinAt
  apply patchFromActualBranch boundaryModel (pushedOutgoingToFull_isOpenEmbedding x d G) D hD p₀ U
    (capNativeChart x d e) gs hs (signedPlaneOrientation r hn) (fun p _=>(actualBranch_bijective x d G P).1 p |>.2)
  intro p hp w
  rw [show R (pushedOutgoingToFull x d G p) w ↔ outNativeRay x d G (correctedOutRay x d r) p w from
    actualSigmaRay_on_every_piece x d G P (.inl (.inl p)) w]
  unfold outNativeRay
  simp only [correctedOutRay_chart x d r e he p hp,signedPlaneOrientation]
  rfl
end
#print axioms actualOutgoingRealizedPatch
#print axioms actualIncomingRealizedPatch
#print axioms actualRetainedRealizedPatch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
