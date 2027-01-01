import P019ClockD7Coverage
import P019NormalOutgoingWindow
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

open P019NormalOutgoingWindow

/-- The outgoing native circle is a literal circle of physical points in X;
its original open-cap membership was produced from the ordinary native tube. -/
def outgoingPhysicalCirclePoint (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < outgoingPhysicalRadius x d z) (c : Circle) :
    ActualTwoCapAttachment x d S.completion :=
  outgoingPhysicalProjection x d n S p
    (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
      (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c)
    (outgoing_positive_whole_circle_in_physical_cap x d n S hn D7 P p z hz r hr hR c)

/-- The original cap source normal coordinate is punctured, with its exact
positive native radius, after the measured two-sided orientation correction. -/
theorem outgoing_positive_source_radius (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle) :
    ‖normalComplexCLM (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c).2.val‖ = r := by
  rw [outgoingPositiveCircleParameter, outgoing_positive_parameter_normal,
    nativeCorrection_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Circle.norm_coe, mul_one]

theorem outgoing_positive_source_nonzero (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle) :
    normalComplexCLM (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c).2.val ≠ 0 := by
  intro hz0
  have h := outgoing_positive_source_radius x d n S hn D7 P p z hz r hr hR c
  rw [hz0, norm_zero] at h
  exact hr.ne' h.symm

theorem outgoing_positive_source_not_branch (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle) :
    capFullChartMap x d n p
      (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c) ∉
      Set.range (capBranchInclusion x d n) := by
  have hnz : (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c).2.val ≠ 0 := by
    intro he
    apply outgoing_positive_source_nonzero x d n S hn D7 P p z hz r hr hR c
    rw [he, map_zero]
  rw [capFullChartMap, dif_neg hnz]
  rintro ⟨b, hb⟩
  exact capCoverInclusion_ne_branch x d n _ b hb.symm

/-- The projected physical point is outside the original outgoing divisor,
not merely nonzero in an independent coordinate model. -/
theorem outgoing_positive_projection_not_divisor (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle) :
    (projectionInTube x d n p
      (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c)).val.val ∉
      sourceCapDivisor x d := by
  change (capBranchedProjection x d n
    (capFullChartMap x d n p
      (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c))).val ∉ _
  rw [capBranchedProjection_divisor_iff]
  exact outgoing_positive_source_not_branch x d n S hn D7 P p z hz r hr hR c

/-- Every point of that exact physical outgoing circle has an actual D7 source
and actual positive arrows; no conditional endpoint slot is assumed. -/
theorem outgoing_physical_circle_covered (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < outgoingPhysicalRadius x d z) (c : Circle) :
    D7PhysicalPointCovered x d n S hn D7
      (outgoingPhysicalCirclePoint x d n S hn D7 P p z hz r hr hR c) ∧
    normalComplexCLM (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
      (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c).2.val ≠ 0 ∧
    ‖outgoingPositivePhysicalClock x d n S hn D7 P z p
      (projectionInTube x d n p
        (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
          (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c))‖ = r := by
  exact ⟨same_D7_physical_point_covered x d n S hn D7 _,
    outgoing_positive_source_nonzero x d n S hn D7 P p z hz r hr _ c,
    outgoing_actual_positive_radius x d n S hn D7 P p z hz r hr _ c⟩

/-- A whole original physical outgoing cap circle exists inside the original X,
is punctured, has actual degree n in the same positive coordinate, and is
covered pointwise by the unchanged D7 with its actual positive arrows. -/
theorem outgoing_physical_degree_covered (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) :
    ∃ (r : ℝ) (hr : 0 < r) (hR : r < outgoingPhysicalRadius x d z),
      circlePi1EquivInt
        (FundamentalGroup.mapOfEq
          (actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr
            (hR.trans (outgoingPhysicalRadius_lt_native x d z)))
          (actualOutgoingPositiveCircleMap_one x d n S hn D7 P p z hz r hr
            (hR.trans (outgoingPhysicalRadius_lt_native x d z))) positiveClass) =
        Multiplicative.ofAdd (n : ℤ) ∧
      ∀ c : Circle,
        D7PhysicalPointCovered x d n S hn D7
          (outgoingPhysicalCirclePoint x d n S hn D7 P p z hz r hr hR c) ∧
        normalComplexCLM (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
          (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c).2.val ≠ 0 ∧
        ‖outgoingPositivePhysicalClock x d n S hn D7 P z p
          (projectionInTube x d n p
            (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
              (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c))‖ = r := by
  obtain ⟨r, hr, hR⟩ := exists_between (outgoingPhysicalRadius_pos x d z)
  exact ⟨r, hr, hR,
    actual_outgoing_positive_circle_degree x d n S hn D7 P p z hz r hr _,
    fun c => outgoing_physical_circle_covered x d n S hn D7 P p z hz r hr hR c⟩

#print axioms outgoing_positive_projection_not_divisor
#print axioms outgoing_positive_source_nonzero
#print axioms outgoing_physical_degree_covered
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
