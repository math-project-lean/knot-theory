import P019NormalBundle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalIncomingCalibration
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
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open GP041075 GP041076 GP041077 GP041078
open P019NormalBundle
variable (P : GP03Data x d n S hn D7)

/-- The selected, globally fixed physical normal area has the actual lift
calibration. No alternate orientation or alternate area form is chosen. -/
theorem actualNormalForm_lift_calibration
    (y : OriginalSigma x d S.completion)
    (b : Module.Basis (Fin 2) ℝ V2)
    (c : Module.Basis (Fin 2) ℝ (physicalNormalFiber x d n S y))
    (h : Fin 2 → V4)
    (hh : ∀ i, physicalNormalProjection x d n S y (h i) = c i) :
    (actualSurfaceOrientation x d n S hn D7 P).topForm y b *
      actualNormalForm x d n S hn D7 P y c =
      (actualAmbientOrientation x d n S hn D7 P).topForm y.val
        (ambientWithLifts x d n S hn D7 P y b h) := by
  let OX := actualAmbientOrientation x d n S hn D7 P
  let B := adaptedBasis x d n S hn D7 P y b c
  let F := ambientWithLifts x d n S hn D7 P y b h
  have he : OX.topForm y.val F = OX.topForm y.val B * B.det F :=
    congrArg (fun H : V4 [⋀^Fin 4]→ₗ[ℝ] ℝ => H F)
      ((OX.topForm y.val).toAlternatingMap.eq_smul_basis_det B)
  have hdet : B.det F = 1 := physicalLiftDet_one x d n S hn D7 P y b c h hh
  rw [hdet,mul_one] at he
  exact (actualNormalForm_calibration x d n S hn D7 P y b c).trans he.symm

/-- The original incoming native complex basis is positive for the *same*
actual normal area used by `P019NormalBundle.positiveFrameCover`. -/
theorem incoming_native_basis_positive (z : physicalIncomingDisk) :
    0 < actualNormalForm x d n S hn D7 P
      (incomingDiskInDivisor x d S.completion z)
      (incomingClockQuotientBasis x d n S z) := by
  have sp := (actualSurfaceOrientation_ray x d n S hn D7 P _ _).mpr
    (incomingSurfaceBasis_positive x d n S z)
  have ap := (actualAmbientOrientation_ray x d n S hn D7 P _ _).mpr
    (incomingActualFourFrame_positive x d n S z)
  have hc := actualNormalForm_lift_calibration x d n S hn D7 P
    (incomingDiskInDivisor x d S.completion z)
    (incomingSurfaceBasis x d n S z) (incomingClockQuotientBasis x d n S z)
    (fun i => incomingNormalFrameLift x d n S z (Complex.orthonormalBasisOneI i))
    (incomingClockQuotientBasis_lifts x d n S z)
  rw [incoming_actual_four_slot_readback] at hc
  have hp : 0 < (actualSurfaceOrientation x d n S hn D7 P).topForm
      (incomingDiskInDivisor x d S.completion z) (incomingSurfaceBasis x d n S z) *
      actualNormalForm x d n S hn D7 P (incomingDiskInDivisor x d S.completion z)
        (incomingClockQuotientBasis x d n S z) := hc.symm ▸ ap
  exact (mul_pos_iff_of_pos_left sp).mp hp

/-- The produced positive normal coordinates and the exact incoming native
clock basis have the same orientation on the same literal quotient. -/
theorem incoming_to_bundle_basis_det_positive
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : physicalIncomingDisk)
    (hz : incomingDiskInDivisor x d S.completion z ∈
      (positiveFrameCover x d n S hn D7 P).source i) :
    0 < (incomingClockQuotientBasis x d n S z).det
      (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i
        (incomingDiskInDivisor x d S.completion z))) :=
  positive_normal_basis_transition x d n S
    (incomingDiskInDivisor x d S.completion z)
    (actualNormalForm x d n S hn D7 P (incomingDiskInDivisor x d S.completion z))
    (incomingClockQuotientBasis x d n S z)
    (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i
      (incomingDiskInDivisor x d S.completion z)))
    (incoming_native_basis_positive x d n S hn D7 P z)
    (positive_normal_basis x d n S hn D7 P i
      (incomingDiskInDivisor x d S.completion z) hz)

#print axioms actualNormalForm_lift_calibration
#print axioms incoming_native_basis_positive
#print axioms incoming_to_bundle_basis_det_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalIncomingCalibration
