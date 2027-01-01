import GP031059CorrectedActualOuterRay
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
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




def outgoingSign (P : GP01Data x d G) : ℝ := (outgoingAngleUniformSign x d G P).choose
theorem outgoingSign_spec (P : GP01Data x d G) : (outgoingSign x d G P = 1 ∨ outgoingSign x d G P = -1) ∧ ∀ (p : ℝ × capAttachmentTimeOpen x d) (e : SC), e ∈ (sourceCapSurface x).core.orientation.charts → capAngleRaw x d G p ∈ e.source → 0 < outgoingSign x d G P * angleChartDensity x d G e p :=
  (outgoingAngleUniformSign x d G P).choose_spec
theorem nativeOutgoingAgreement (P : GP01Data x d G) (u : outgoingMeetsRetained x d G) (w : SigmaFrame) :
    outNativeRay x d G (correctedOutRay x d (outgoingSign x d G P)) u.val w ↔
    retNativeRay x d G (toRetainedOuter x d G u) w := by
  obtain ⟨⟨c,t⟩,rfl⟩ := physicalOutgoingOverlapParam_surj x d G u
  obtain ⟨a,rfl⟩ := Circle.exp_surjective c
  let p : ℝ × capAttachmentTimeOpen x d := (a,t)
  let q := (Circle.exp a,t)
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  have hr : toRetainedOuter x d G (physicalOutgoingOverlapParam x d G q) = literalOuterAngleRet x d G p := by
    apply (retainedInDivisor_open x d G).injective
    exact (toRetainedOuter_eq x d G _).trans (physicalOuter_exact x d G q)
  change _ ↔ retNativeRay x d G (toRetainedOuter x d G (physicalOutgoingOverlapParam x d G q)) w
  rw [hr]
  have eq := literalOuterSigma_chain x d G P p
  have so := (literalOuterAngleCap_bijective x d G P p).2
  have sr : Surjective (mfderiv J I2 (outgoingRetainedAngleParam x d) p) := by
    apply ontoOfPositivePlaneFrame (W:=V2) (by simp) _ SourceOriginalSurfaceCollarFrame.originalSurfaceTimeAngularFrame (G.surfaceOrientation.topForm _).toAlternatingMap
    exact outgoingRetainedAngle_positive x d G p
  have H := actualOuterAllFrame x d G (outgoingSign x d G P) p ((outgoingSign_spec x d G P).2 p)
  constructor
  · rintro ⟨v,hv,hpos⟩
    choose z hz using fun i => so (v i)
    refine ⟨fun i => mfderiv J I2 (literalOuterAngleRet x d G) p (z i),fun i => (eq (z i)).symm.trans (by rw [hz];exact hv i),?_⟩
    have hp := (H z).mp (by simp_rw [hz]; exact hpos)
    simp_rw [literalOuterRetDifferential]; exact hp
  · rintro ⟨v,hv,hpos⟩
    choose z hz using fun i => sr (v i)
    have hv' (i : Fin 2) := (literalOuterRetDifferential x d G p (z i)).trans (hz i)
    refine ⟨fun i => mfderiv J boundaryModel (literalOuterAngleCap x d G) p (z i),fun i => (eq (z i)).trans (by rw [hv'];exact hv i),?_⟩
    apply (H z).mpr
    simp_rw [hz]; exact hpos
def actualSigmaRay (P : GP01Data x d G) (y : OriginalSigma x d G) (w : SigmaFrame) : Prop :=
  sigmaRayFromPieces x d G (originalBranchRay x d G (correctedOutRay x d (outgoingSign x d G P))) y w
theorem actualSigmaRay_on_every_piece (P : GP01Data x d G) (z : SurfacePiece x d G) (w : SigmaFrame) :
    actualSigmaRay x d G P (surfacePiecePoint x d G z) w ↔
      originalBranchRay x d G (correctedOutRay x d (outgoingSign x d G P)) z w :=
  originalRayOnlyOutgoing x d G P _ (nativeOutgoingAgreement x d G P) z w
#print axioms actualSigmaRay_on_every_piece
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
