import P019ClockOutgoingPositiveFrame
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

open P019OutgoingClock P019OutgoingClockQuotient P019NormalOutgoingCalibration
open KnotHolonomy.Dots.Development.ReferenceConnection
open SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open KnotHolonomy.Topology.CircleFundamentalGroup

theorem outgoing_positive_radius_exists :
    ∃ r : ℝ, 0 < r ∧ r < capLocalNativeRadius x d := by
  exact exists_between (capLocalNativeRadius_pos x d)

/-- Normalize only by the original strictly positive radius. -/
theorem outgoing_actual_positive_normalized (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle) :
    r⁻¹ • outgoingPositivePhysicalClock x d n S hn D7 P z p
      (projectionInTube x d n p
        (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c)) =
      (nativeCircleMap n c : ℂ) := by
  rw [outgoing_actual_positive_circle, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The actual original cap projection read in its calibrated positive normal
circle coordinates, including the required two-sided original conjugation. -/
def actualOutgoingPositiveCircleMap (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) : C(Circle, Circle) where
  toFun c := ⟨r⁻¹ • outgoingPositivePhysicalClock x d n S hn D7 P z p
    (projectionInTube x d n p
      (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c)), by
      rw [outgoing_actual_positive_normalized]
      exact (nativeCircleMap n c).property⟩
  continuous_toFun := by
    convert (nativeCircleMap n).continuous using 1
    funext c
    apply Subtype.ext
    exact outgoing_actual_positive_normalized x d n S hn D7 P p z hz r hr hR c

theorem actualOutgoingPositiveCircleMap_eq (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) :
    actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr hR = nativeCircleMap n := by
  ext c
  exact outgoing_actual_positive_normalized x d n S hn D7 P p z hz r hr hR c

theorem actualOutgoingPositiveCircleMap_one (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) :
    actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr hR 1 = 1 := by
  rw [actualOutgoingPositiveCircleMap_eq]
  exact nativeCircleMap_one n

/-- Degree n of the actual punctured outgoing projection in the tangent-first
positive quotient coordinate, for every positive n including 2. -/
theorem actual_outgoing_positive_circle_degree (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) :
    circlePi1EquivInt
      (FundamentalGroup.mapOfEq
        (actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr hR)
        (actualOutgoingPositiveCircleMap_one x d n S hn D7 P p z hz r hr hR) positiveClass) =
      Multiplicative.ofAdd (n : ℤ) := by
  simpa only [actualOutgoingPositiveCircleMap_eq, nativeCirclePi1] using nativeCircle_degree n

/-- Each original outgoing base has an actual positive-radius degree-n circle. -/
theorem actual_outgoing_positive_degree_exists (p : CapSurface x)
    (z : outgoingParameterOpen x d) (hz : z.val ∈ capSmoothSurfaceOpen x d p) :
    ∃ (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d),
      circlePi1EquivInt
        (FundamentalGroup.mapOfEq
          (actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr hR)
          (actualOutgoingPositiveCircleMap_one x d n S hn D7 P p z hz r hr hR) positiveClass) =
        Multiplicative.ofAdd (n : ℤ) := by
  obtain ⟨r, hr, hR⟩ := outgoing_positive_radius_exists x d
  exact ⟨r, hr, hR, actual_outgoing_positive_circle_degree x d n S hn D7 P p z hz r hr hR⟩

#print axioms actual_outgoing_positive_circle_degree
#print axioms actual_outgoing_positive_degree_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
