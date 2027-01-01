import P019NativeClocks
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

open KnotHolonomy.Topology.CircleFundamentalGroup

/-- The target of the actual incoming positive-radius circle also lies off
the original physical divisor. -/
theorem incoming_actual_projection_not_divisor (z : physicalIncomingDisk)
    (r : ℝ) (hr : 0 < r) (c : Circle)
    (hw : r • (c : ℂ) ∈ incomingNormalWindow z) :
    incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hw) ∉ incomingCapDivisor := by
  have he : incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hw) =
      incomingNormalPoint z (r • (nativeCircleMap n c : ℂ))
        (incoming_normal_circle_window n z r hr c hw) := by
    apply Subtype.ext
    change incomingNativeCover n (physicalPlaneIn z.val + incomingNormalEmbedding (r • (c : ℂ))) = _
    rw [incoming_native_fixed_base, native_positive_radius_circle n r hr c]
    rfl
  rw [he]
  exact incoming_circle_non_axis z r hr (nativeCircleMap n c)
    (incoming_normal_circle_window n z r hr c hw)

/-- A clock relation for the given original D7 arrow itself. The arrow is not
replaced by another lift of the same pair of physical points. -/
theorem same_D7_incoming_given_arrow_clock
    (a : D7.native.Arrow) (i j : Fin D7.charts.finite.size)
    (hs : D7.native.sourceChart a = i) (ht : D7.native.targetChart a = j)
    (center center' : incomingCapBall)
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inl center))
    (hj : D7.charts.finite.index j = Sum.inr (Sum.inl center'))
    (z z' : physicalIncomingDisk) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
    (c c' : Circle) (hw : r • (c : ℂ) ∈ incomingNormalWindow z)
    (hw' : r' • (c' : ℂ) ∈ incomingNormalWindow z')
    (ha : (incomingNormalPoint z (r • (c : ℂ)) hw).val ∈ D7.native.arrowDomain a)
    (hact : D7.native.arrow a (incomingNormalPoint z (r • (c : ℂ)) hw).val =
      (incomingNormalPoint z' (r' • (c' : ℂ)) hw').val) :
    r = r' ∧ nativeCircleMap n c = nativeCircleMap n c' ∧
    0 < LinearMap.det (D7.native.derivative a
      (incomingNormalPoint z (r • (c : ℂ)) hw).val).toLinearEquiv.toLinearMap := by
  have hproj := D7.native.arrow_projection a _ ha
  rw [hs, ht, hact] at hproj
  obtain ⟨hrad, hphase, _⟩ := same_D7_incoming_arrow_clock x d n S hn D7
    i j center center' hi hj z z' r r' hr hr' c c' hw hw' hproj.symm
  exact ⟨hrad, hphase, D7.laws.arrow_orientation a _ ha⟩

/-- Exact n-multiplied angle correspondence on that given original arrow. -/
theorem same_D7_incoming_given_arrow_angle
    (a : D7.native.Arrow) (i j : Fin D7.charts.finite.size)
    (hs : D7.native.sourceChart a = i) (ht : D7.native.targetChart a = j)
    (center center' : incomingCapBall)
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inl center))
    (hj : D7.charts.finite.index j = Sum.inr (Sum.inl center'))
    (z z' : physicalIncomingDisk) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
    (theta theta' : ℝ) (hw : r • (Circle.exp theta : ℂ) ∈ incomingNormalWindow z)
    (hw' : r' • (Circle.exp theta' : ℂ) ∈ incomingNormalWindow z')
    (ha : (incomingNormalPoint z (r • (Circle.exp theta : ℂ)) hw).val ∈ D7.native.arrowDomain a)
    (hact : D7.native.arrow a (incomingNormalPoint z (r • (Circle.exp theta : ℂ)) hw).val =
      (incomingNormalPoint z' (r' • (Circle.exp theta' : ℂ)) hw').val) :
    r = r' ∧ Circle.exp ((n : ℝ) * theta) = Circle.exp ((n : ℝ) * theta') ∧
    0 < LinearMap.det (D7.native.derivative a
      (incomingNormalPoint z (r • (Circle.exp theta : ℂ)) hw).val).toLinearEquiv.toLinearMap := by
  simpa only [nativeCircleMap_exp] using
    same_D7_incoming_given_arrow_clock x d n S hn D7 a i j hs ht center center' hi hj
      z z' r r' hr hr' (Circle.exp theta) (Circle.exp theta') hw hw' ha hact

#print axioms incoming_actual_projection_not_divisor
#print axioms same_D7_incoming_given_arrow_clock
#print axioms same_D7_incoming_given_arrow_angle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
