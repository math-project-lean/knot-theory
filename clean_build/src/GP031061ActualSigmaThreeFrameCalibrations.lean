import GP031061ActualPositiveSurfaceForm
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






theorem imageFrameRecognition (j : Plane → Plane) (hj : Injective j) (R : SigmaFrame → Prop) (w : SigmaFrame) :
    (∃ v : SigmaFrame, (∀ i, j (v i) = j (w i)) ∧ R v) ↔ R w := by
  constructor
  · rintro ⟨v,eq,h⟩; exact (funext fun i => hj (eq i)) ▸ h
  · exact fun h => ⟨w,fun _ => rfl,h⟩
theorem actualSigmaIncomingCalibration (P : GP01Data x d G) (z : physicalIncomingDisk) (v : SigmaFrame) :
    letI := originalSigmaChartedSpace x d G
    actualSigmaRay x d G P (incomingDiskInDivisor x d G z)
      (fun i => mfderiv I2 I2 (incomingDiskInDivisor x d G) z (v i)) ↔
      0 < cartesianArea (fun i => planeXY (v i)) := by
  let := originalSigmaChartedSpace x d G
  let j : Plane →L[ℝ] Plane := mfderiv I2 I2 (incomingDiskInDivisor x d G) z
  have eq := actualSigmaRay_on_every_piece x d G P (.inl (.inr z)) (fun i => j (v i))
  exact eq.trans (imageFrameRecognition j ((actualBranch_bijective x d G P).2.1 z).1 _ v)
theorem actualSigmaRetainedCalibration (P : GP01Data x d G) (z : originalSurfacePortion x d G) (v : SigmaFrame) :
    letI := originalSigmaChartedSpace x d G; let := G.surfaceCharts
    actualSigmaRay x d G P (retainedInDivisor x d G z)
      (fun i => mfderiv I2 I2 (retainedInDivisor x d G) z (v i)) ↔
      0 < G.surfaceOrientation.topForm z.val v := by
  let := originalSigmaChartedSpace x d G; let := G.surfaceCharts
  let j : Plane →L[ℝ] Plane := mfderiv I2 I2 (retainedInDivisor x d G) z
  have eq := actualSigmaRay_on_every_piece x d G P (.inr z) (fun i => j (v i))
  exact eq.trans (imageFrameRecognition j ((actualBranch_bijective x d G P).2.2 z).1 _ v)
theorem actualSigmaSeifertCalibration (P : GP01Data x d G) (z : outgoingParameterOpen x d) (v : SigmaFrame)
    (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts) (hs : z.val ∈ e.source) :
    letI := originalSigmaChartedSpace x d G
    actualSigmaRay x d G P (pushedOutgoingToFull x d G z)
      (fun i => mfderiv boundaryModel I2 (pushedOutgoingToFull x d G) z (v i)) ↔
      0 < outgoingSign x d G P * capNativeArea x d e z v := by
  let := originalSigmaChartedSpace x d G
  let j : Plane →L[ℝ] Plane := mfderiv boundaryModel I2 (pushedOutgoingToFull x d G) z
  have eq := actualSigmaRay_on_every_piece x d G P (.inl (.inl z)) (fun i => j (v i))
  exact (eq.trans (imageFrameRecognition j ((actualBranch_bijective x d G P).1 z).1 _ v)).trans
    (correctedOutRay_chart x d _ e he z hs v)
#print axioms actualSigmaIncomingCalibration
#print axioms actualSigmaRetainedCalibration
#print axioms actualSigmaSeifertCalibration
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
