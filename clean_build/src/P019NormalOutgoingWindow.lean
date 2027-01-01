import P019ClockOutgoingDegree
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalOutgoingWindow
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


open P019Clock SourceCapNativeReferenceOrientation

/-- A genuine open neighborhood of the original outgoing surface point lies
inside the original cap attachment ball. The radius is independent of n. -/
theorem exists_outgoing_ordinary_radius (z : outgoingParameterOpen x d) :
    ∃ ε : ℝ, 0 < ε ∧ ε < capLocalNativeRadius x d ∧
      ∀ v : V2, ‖v‖ < ε →
        capNativeAmbientFunction x d (z.val, v) ∈ capAttachmentBall x d := by
  have hc : Continuous (fun v : V2 => capNativeAmbientFunction x d (z.val, v)) :=
    (capNativeAmbientFunction_smooth x d).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hopen : IsOpen (capAttachmentBall x d : Set V4) := (capAttachmentBall x d).isOpen
  have hzero : capNativeAmbientFunction x d (z.val, 0) ∈ capAttachmentBall x d := by
    rw [capNativeAmbientFunction_axis]
    exact z.property
  have hnhds : {v : V2 | capNativeAmbientFunction x d (z.val, v) ∈ capAttachmentBall x d}
      ∈ nhds (0 : V2) := hc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hzero)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨ε, hε, hεbound⟩ := exists_between (lt_min hδ (capLocalNativeRadius_pos x d))
  refine ⟨ε, hε, hεbound.trans_le (min_le_right _ _), ?_⟩
  intro v hv
  apply hsub
  rw [Metric.mem_ball, dist_zero_right]
  exact hv.trans (hεbound.trans_le (min_le_left _ _))

/-- Radius produced from the actual ordinary native tube and the original
physical cap open set, rather than assumed as an input window. -/
def outgoingPhysicalRadius (z : outgoingParameterOpen x d) : ℝ :=
  (exists_outgoing_ordinary_radius x d z).choose

theorem outgoingPhysicalRadius_pos (z : outgoingParameterOpen x d) :
    0 < outgoingPhysicalRadius x d z :=
  (exists_outgoing_ordinary_radius x d z).choose_spec.1

theorem outgoingPhysicalRadius_lt_native (z : outgoingParameterOpen x d) :
    outgoingPhysicalRadius x d z < capLocalNativeRadius x d :=
  (exists_outgoing_ordinary_radius x d z).choose_spec.2.1

theorem outgoingPhysicalRadius_mem_ambient (z : outgoingParameterOpen x d)
    (v : V2) (hv : ‖v‖ < outgoingPhysicalRadius x d z) :
    capNativeAmbientFunction x d (z.val, v) ∈ capAttachmentBall x d :=
  (exists_outgoing_ordinary_radius x d z).choose_spec.2.2 v hv

/-- The literal ambient value of the original cap projection for a native
normal coordinate corrected by the same measured physical orientation. -/
def outgoingPositiveAmbientProjection (z : outgoingParameterOpen x d) (w : ℂ) : V4 :=
  capNativeAmbientFunction x d (z.val, Complex.orthonormalBasisOneI.repr
    (nativeComplexCover n (nativeCorrection (outgoingConjugate x d n S hn D7 P z) w)))

theorem outgoingPositiveAmbientProjection_mem (z : outgoingParameterOpen x d)
    (w : ℂ) (hw : ‖w‖ < outgoingPhysicalRadius x d z) :
    outgoingPositiveAmbientProjection x d n S hn D7 P z w ∈ capAttachmentBall x d := by
  apply outgoingPhysicalRadius_mem_ambient
  rw [LinearIsometryEquiv.norm_map, nativeComplexCover_norm, nativeCorrection_norm]
  exact hw

/-- The computed ambient point is exactly the original local branched
projection, without changing its chart, source point, or physical inclusion. -/
theorem outgoing_positive_projection_ambient_value
    (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p)
    (w : ℂ) (hw : ‖w‖ < capLocalNativeRadius x d) :
    (projectionInTube x d n p
      (outgoingPositiveNormalParameter x d n S hn D7 P p z hz w hw)).val.val =
      outgoingPositiveAmbientProjection x d n S hn D7 P z w := by
  rw [projectionInTube_eq]
  change (capLocalNativeTube x d p
    (capFullLocalProductCover x d n p
      (outgoingPositiveNormalParameter x d n S hn D7 P p z hz w hw))).val = _
  rw [original_ordinary_tube_value]
  change capNativeAmbientFunction x d (z.val,
    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n
      (Complex.orthonormalBasisOneI.repr
        (nativeCorrection (outgoingConjugate x d n S hn D7 P z) w))) =
    capNativeAmbientFunction x d (z.val, Complex.orthonormalBasisOneI.repr
      (Complex.orthonormalBasisOneI.repr.symm
        (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n
          (Complex.orthonormalBasisOneI.repr
            (nativeCorrection (outgoingConjugate x d n S hn D7 P z) w)))))
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem outgoing_positive_projection_in_physical_cap
    (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p)
    (w : ℂ) (hw : ‖w‖ < outgoingPhysicalRadius x d z) :
    (projectionInTube x d n p
      (outgoingPositiveNormalParameter x d n S hn D7 P p z hz w
        (hw.trans (outgoingPhysicalRadius_lt_native x d z)))).val.val ∈ capAttachmentBall x d := by
  rw [outgoing_positive_projection_ambient_value]
  exact outgoingPositiveAmbientProjection_mem x d n S hn D7 P z w hw

/-- Every point of every sufficiently small positive native circle lies in
the actual outgoing cap of X, not just in its closed ambient ball. -/
theorem outgoing_positive_whole_circle_in_physical_cap
    (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < outgoingPhysicalRadius x d z) (c : Circle) :
    (projectionInTube x d n p
      (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
        (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c)).val.val ∈ capAttachmentBall x d := by
  change (projectionInTube x d n p
    (outgoingPositiveNormalParameter x d n S hn D7 P p z hz (r • (c : ℂ)) _)).val.val ∈ _
  rw [outgoing_positive_projection_ambient_value]
  apply outgoingPositiveAmbientProjection_mem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]
  exact hR

#print axioms exists_outgoing_ordinary_radius
#print axioms outgoingPositiveAmbientProjection_mem
#print axioms outgoing_positive_projection_ambient_value
#print axioms outgoing_positive_whole_circle_in_physical_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalOutgoingWindow
