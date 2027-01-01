import GP031057CoverFormula
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031057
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

theorem incoming_cover_fixes_axis (n : ℕ) (v : V4)
    (hv : incomingNormalCoordinate v = 0) : incomingNativeCover n v = v := by
  simp [incomingNativeCover, incomingPlaneProjection, hv, nativeComplexCover_zero]

theorem incoming_ball_fixes_divisor (n : ℕ) (p : incomingCapBall)
    (hp : p ∈ incomingCapDivisor) : incomingNativeBallMap n p = p := by
  apply Subtype.ext
  exact incoming_cover_fixes_axis n p.val ((incomingNormalCoordinate_zero_iff p.val).mpr hp)

theorem incoming_native_axis_point (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (center : incomingCapBall) (p : physicalIncomingDisk) :
    incoming949Projection x d n S center (incomingDiskToBall p).val =
      incomingDiskPointInX x d S.completion p := by
  have h : incoming863InverseChart center (incomingDiskToBall p).val = incomingDiskToBall p := by
    apply Subtype.ext
    apply (incoming949_chart_exact center).2.2
    rw [(incoming949_chart_exact center).1]
    exact (incomingDiskToBall p).property
  unfold incoming949Projection
  rw [h]
  have hf : incomingNativeBallMap n (incomingDiskToBall p) = incomingDiskToBall p :=
    incoming_ball_fixes_divisor n (incomingDiskToBall p) (incomingPlaneDiskHomeomorph p).property
  rw [hf]
  rfl

theorem incoming_native_axis_smooth_tangent (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (center : incomingCapBall) :
    letI := actualPieceChartedSpace x d S.completion
    let F := fun p : physicalIncomingDisk => incoming949Projection x d n S center (incomingDiskToBall p).val
    ContMDiff I2 I4 ∞ F ∧ ∀p,
      mfderiv I2 I4 F p = mfderiv I2 I4 (incomingDiskPointInX x d S.completion) p := by
  have eq : (fun p : physicalIncomingDisk => incoming949Projection x d n S center (incomingDiskToBall p).val) =
    incomingDiskPointInX x d S.completion := funext (incoming_native_axis_point x d n S center)
  dsimp only
  rw [eq]
  exact ⟨incomingSigmaAmbient_smooth x d S.completion (actual_same_completion x d n S), fun _ => rfl⟩
#print axioms incoming_cover_fixes_axis
#print axioms incoming_ball_fixes_divisor
#print axioms incoming_native_axis_point
#print axioms incoming_native_axis_smooth_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031057
