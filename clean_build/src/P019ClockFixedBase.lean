import P019ClockPositiveFrame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
open GP041070 GP041071 GP041072 GP031055 GP031059
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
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

open GP031067Consumer GP041075 GP041078
open P019NormalBundle P019NormalIncomingCalibration
open TE09NormalDensity
variable (P : GP03Data x d n S hn D7)

/-- The native projection fixes the original tangential base point exactly. -/
theorem incoming_native_fixed_base (z : physicalIncomingDisk) (w : ℂ) :
    incomingNativeCover n (physicalPlaneIn z.val + incomingNormalEmbedding w) =
      physicalPlaneIn z.val + incomingNormalEmbedding (nativeComplexCover n w) := by
  have hzero : incomingNormalCoordinate (physicalPlaneIn z.val) = 0 := by
    change physicalPlaneIn z.val ∈ incomingNormalCoordinate.toLinearMap.ker
    rw [original_normal_coordinate_kernel]
    exact ⟨z.val, rfl⟩
  have hplane : incomingPlaneProjection (physicalPlaneIn z.val) = physicalPlaneIn z.val := by
    have h := incomingPlane_normal_split (physicalPlaneIn z.val)
    simpa only [hzero, map_zero, add_zero] using h
  unfold incomingNativeCover
  rw [map_add, hplane, incomingPlaneProjection_embedding, add_zero]
  rw [map_add, hzero, incomingNormalCoordinate_embedding, zero_add]

/-- The same original normal window is preserved at its original base. -/
theorem incoming_normal_window_native (z : physicalIncomingDisk) (w : ℂ)
    (hw : w ∈ incomingNormalWindow z) :
    nativeComplexCover n w ∈ incomingNormalWindow z := by
  change physicalPlaneIn z.val + incomingNormalEmbedding (nativeComplexCover n w) ∈ incomingCapBall
  rw [← incoming_native_fixed_base n z w]
  exact (incomingNativeBallMap n (incomingNormalPoint z w hw)).property

/-- Equality of the actual cap points, beyond equality of their clock readouts. -/
theorem incoming_native_point_readback (z : physicalIncomingDisk) (w : ℂ)
    (hw : w ∈ incomingNormalWindow z) :
    incomingNativeBallMap n (incomingNormalPoint z w hw) =
      incomingNormalPoint z (nativeComplexCover n w) (incoming_normal_window_native n z w hw) := by
  apply Subtype.ext
  exact incoming_native_fixed_base n z w

theorem incoming_normal_circle_window (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (c : Circle) (hw : r • (c : ℂ) ∈ incomingNormalWindow z) :
    r • (nativeCircleMap n c : ℂ) ∈ incomingNormalWindow z := by
  rw [← native_positive_radius_circle n r hr c]
  exact incoming_normal_window_native n z (r • (c : ℂ)) hw

/-- The literal D7 projection is the native circle projection in the same cap
at the same physical base point, with the same positive radius. -/
theorem same_D7_incoming_fixed_base_circle
    (i : Fin D7.charts.finite.size) (center : incomingCapBall)
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inl center))
    (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r) (c : Circle)
    (hw : r • (c : ℂ) ∈ incomingNormalWindow z) :
    D7.native.projection i (incomingNormalPoint z (r • (c : ℂ)) hw).val =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNormalPoint z (r • (nativeCircleMap n c : ℂ))
          (incoming_normal_circle_window n z r hr c hw)) := by
  rw [(same_D7_incoming_projection x d n S hn D7 i center hi
    (incomingNormalPoint z (r • (c : ℂ)) hw)).2]
  congr 1
  apply Subtype.ext
  change incomingNativeCover n (physicalPlaneIn z.val + incomingNormalEmbedding (r • (c : ℂ))) = _
  rw [incoming_native_fixed_base, native_positive_radius_circle n r hr c]
  rfl

#print axioms incoming_native_fixed_base
#print axioms incoming_normal_window_native
#print axioms same_D7_incoming_fixed_base_circle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
