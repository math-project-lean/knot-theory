import GP031067Joint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031067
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






open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
def PositiveOrientationLaw (n : ℕ) (R0 : ASDSetup.Raw.{u} d.disk n x.omega) : Prop :=
    letI := originalSigmaChartedSpace x d R0.completion; let := R0.completion.surfaceCharts
    ∃O : SmoothOrientation (n:=2) (OriginalSigma x d R0.completion),
    (∀ y w,0<O.topForm y w ↔ actualSigmaRay x d R0.completion (actual_same_completion x d n R0) y w) ∧
    (∀ (z : physicalIncomingDisk) (w : SigmaFrame),
      0<O.topForm (incomingDiskInDivisor x d R0.completion z) (fun i=>mfderiv I2 I2 (incomingDiskInDivisor x d R0.completion) z (w i)) ↔
        0<cartesianArea (fun i=>planeXY (w i))) ∧
    (∀ (z : originalSurfacePortion x d R0.completion) (w : SigmaFrame),
      0<O.topForm (retainedInDivisor x d R0.completion z) (fun i=>mfderiv I2 I2 (retainedInDivisor x d R0.completion) z (w i)) ↔
        0<R0.completion.surfaceOrientation.topForm z.val w) ∧
    ∀ (z : outgoingParameterOpen x d) (w : SigmaFrame) (e : SC),e∈(sourceCapSurface x).core.orientation.charts → z.val∈e.source →
      (0<O.topForm (pushedOutgoingToFull x d R0.completion z) (fun i=>mfderiv boundaryModel I2 (pushedOutgoingToFull x d R0.completion) z (w i)) ↔
        0<outgoingSign x d R0.completion (actual_same_completion x d n R0)*capNativeArea x d e z w)

theorem actual_positive_orientation_law (n : ℕ) (R0 : ASDSetup.Raw.{u} d.disk n x.omega) :
    PositiveOrientationLaw x d n R0 :=
  GP031061.actual_original_positive_surface_orientation x d n R0
#print axioms actual_positive_orientation_law
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031067
