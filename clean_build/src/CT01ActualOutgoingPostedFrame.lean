import CT01ActualOutgoingRetRay
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingPostedFrame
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
open SourceOriginalSurfaceSeamOrientation
open SourceOriginalSurfaceCollarFrame
open KnotHolonomy.Dots.Development.FlatCorrespondence
open GP031058 CT01ActualOutgoingNativeRetSign CT01CurrentOutgoingPhysicalProductCollar
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
local notation "T" => capAttachmentTimeOpen x d
local notation "J" => SurfaceAngleTimeModel
local notation "I2" => 𝓡 2

open CT01ActualOutgoingRetRay

/-- The actual original outgoing collar, in the literal lifted angular-time coordinates. -/
def actualPostedOutgoingAngle (p : ℝ × T) : OriginalSigma x d G :=
  ct01CurrentOutgoingPhysicalProduct x d G (Circle.exp p.1,p.2)

theorem actualPostedOutgoingAngle_smooth (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    ContMDiff J I2 ∞ (actualPostedOutgoingAngle x d G) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  have eq : actualPostedOutgoingAngle x d G =
    retainedInDivisor x d G ∘ actualOutgoingRetainedAngle x d G :=
    funext (fun p => (actualOutgoingRetainedAngle_post x d G p).symm)
  rw [eq]
  exact (retainedInSigma_smooth x d G P).comp (actualOutgoingRetainedAngle_smooth x d G)

theorem actualPostedOutgoingAngle_clock_first (P : GP01Data x d G) (p : ℝ × T) :
    letI := originalSigmaChartedSpace x d G
    retNativeRay x d G (actualOutgoingRetainedAngle x d G p)
      (fun i => mfderiv J I2 (actualPostedOutgoingAngle x d G) p
        (originalSurfaceTimeAngularFrame i)) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  have eq : actualPostedOutgoingAngle x d G =
    retainedInDivisor x d G ∘ actualOutgoingRetainedAngle x d G :=
    funext (fun p => (actualOutgoingRetainedAngle_post x d G p).symm)
  rw [eq, mfderiv_comp p ((retainedInSigma_smooth x d G P _).mdifferentiableAt (by simp))
    ((actualOutgoingRetainedAngle_smooth x d G p).mdifferentiableAt (by simp))]
  exact actualOutgoingRetainedSigmaFrame_ray x d G p
open CT01ActualRetainedClockAngleSquare CT01OriginalOutgoingPointedProduct

/-- The exact r367 puncture is the value of the positive retained angular-time collar. -/
theorem actualPostedOutgoingAngle_at_CT08_q (P : GP01Data x d G)
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    letI := originalSigmaChartedSpace x d G
    let p : ℝ × T := (Real.pi,outgoingClock x d t η hη hlt bandMidClock)
    let q := outwardBand x d G t η hη hlt (bandMidClock,bandAnglePoint)
    actualPostedOutgoingAngle x d G p = q ∧
    retNativeRay x d G (actualOutgoingRetainedAngle x d G p)
      (fun i => mfderiv J I2 (actualPostedOutgoingAngle x d G) p
        (originalSurfaceTimeAngularFrame i)) := by
  dsimp only
  exact ⟨rfl,actualPostedOutgoingAngle_clock_first x d G P _⟩
#print axioms actualPostedOutgoingAngle_at_CT08_q
#print axioms actualPostedOutgoingAngle_smooth
#print axioms actualPostedOutgoingAngle_clock_first
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingPostedFrame
