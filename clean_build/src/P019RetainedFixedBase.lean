import P019RetainedNative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019RetainedFixedBase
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
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open GP041081 GP041082 GP041083 P019NormalBundle P019Clock


open P019RetainedClocks
open KnotHolonomy.Dots.Development.ReferenceConnection
open SourceNormalDeckAlgebra


open P019RetainedNative
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- The actual base in the original retained chart. -/
def retainedBaseCoordinates (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion) : V4 :=
  (S.atlas.charts p).chart.chart.symm (Completion.surfaceMap d.disk z.val)

theorem retained_base_normal_zero (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) :
    normalProjection (retainedBaseCoordinates x d n S p z) = 0 := by
  apply (Geometry.GG13.normalProjection_eq_zero_iff _).mpr
  apply ((S.atlas.charts p).chart.surface_iff _ ((S.atlas.charts p).chart.chart.map_target hz)).mp
  rw [(S.atlas.charts p).chart.chart.right_inv hz]
  exact Set.mem_range_self z.val

/-- The punctured source is explicitly based at z, with its original native
normal coordinate w and no independently chosen tangent coordinate. -/
def retainedFixedBaseParameter (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion) (w : ℂ) : V4 :=
  retainedBaseCoordinates x d n S p z + normalInclusion (Complex.orthonormalBasisOneI.repr w)

theorem retained_fixed_base_coordinate (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) (w : ℂ) :
    retainedStandardComplex (retainedFixedBaseParameter x d n S p z w) = w := by
  change normalComplexCLM (normalProjection
    (retainedBaseCoordinates x d n S p z + normalInclusion (Complex.orthonormalBasisOneI.repr w))) = w
  rw [map_add, retained_base_normal_zero x d n S p z hz, normalProjection_normalInclusion, zero_add]
  exact LinearIsometryEquiv.symm_apply_apply _ _

theorem retained_fixed_base_native (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) (w : ℂ) :
    normalUniformizingCoordinates n (retainedFixedBaseParameter x d n S p z w) =
      retainedFixedBaseParameter x d n S p z (nativeComplexCover n w) := by
  have hb := retained_base_normal_zero x d n S p z hz
  have ht : tangentialProjection (retainedBaseCoordinates x d n S p z) =
      retainedBaseCoordinates x d n S p z := by
    have h := normalUniformizingCoordinates_eq_self_of_axis n _ hb
    unfold normalUniformizingCoordinates at h
    rw [hb] at h
    simpa only [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap,
      norm_zero, zero_smul, map_zero, add_zero] using h
  unfold retainedFixedBaseParameter normalUniformizingCoordinates
  rw [map_add, ht, tangentialProjection_normalInclusion, add_zero,
    map_add, hb, normalProjection_normalInclusion, zero_add]
  change _ = retainedBaseCoordinates x d n S p z + normalInclusion
    (Complex.orthonormalBasisOneI.repr
      (Complex.orthonormalBasisOneI.repr.symm
        (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n
          (Complex.orthonormalBasisOneI.repr w))))
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Exact equality of actual ordinary chart points, not only scalar readouts. -/
theorem retained_fixed_base_projection (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) (w : ℂ) :
    uniformizingMap S.completion n (S.atlas.charts p).chart
      (retainedFixedBaseParameter x d n S p z w) =
      (S.atlas.charts p).chart.chart
        (retainedFixedBaseParameter x d n S p z (nativeComplexCover n w)) := by
  exact congrArg (S.atlas.charts p).chart.chart (retained_fixed_base_native x d n S p z hz w)

def retainedNormalWindow (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion) : Set ℂ :=
  {w | retainedFixedBaseParameter x d n S p z w ∈ retained949Domain x d n S p}

theorem retainedNormalWindow_open (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion) : IsOpen (retainedNormalWindow x d n S p z) :=
  (retained949Domain_open x d n S p).preimage
    (continuous_const.add (normalInclusion.continuous.comp Complex.orthonormalBasisOneI.repr.continuous))

theorem retainedNormalWindow_zero (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) :
    (0 : ℂ) ∈ retainedNormalWindow x d n S p z := by
  have hb := normalUniformizingCoordinates_eq_self_of_axis n _ (retained_base_normal_zero x d n S p z hz)
  change retainedFixedBaseParameter x d n S p z 0 ∈ retained949Domain x d n S p
  simp only [retainedFixedBaseParameter, map_zero, add_zero]
  constructor
  · change normalUniformizingCoordinates n (retainedBaseCoordinates x d n S p z) ∈
      (S.atlas.charts p).chart.chart.source
    rw [hb]
    exact (S.atlas.charts p).chart.chart.map_target hz
  · change (S.atlas.charts p).chart.chart
      (normalUniformizingCoordinates n (retainedBaseCoordinates x d n S p z)) ∈
      capAttachmentOriginalPiece x d S.completion
    rw [hb]
    unfold retainedBaseCoordinates
    rw [(S.atlas.charts p).chart.chart.right_inv hz]
    exact (originalSurfacePointInPiece x d S.completion z).property

theorem retained_circle_radius_exists (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : Circle, r • (c : ℂ) ∈ retainedNormalWindow x d n S p z := by
  obtain ⟨eps,heps,hball⟩ := Metric.isOpen_iff.mp (retainedNormalWindow_open x d n S p z)
    0 (retainedNormalWindow_zero x d n S p z hz)
  refine ⟨eps/2,half_pos heps,?_⟩
  intro c
  apply hball
  change dist ((eps/2 : ℝ) • (c : ℂ)) 0 < eps
  rw [dist_zero_right,norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_pos (half_pos heps)]
  linarith

/-- The same positive quotient frame reads the actual projection based at z. -/
theorem retained_fixed_base_positive_frame
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target)
    (w : ℂ) (hw : w ∈ retainedNormalWindow x d n S p z) :
    retainedFrameChange x d n S hn D7 P i (S.atlas.charts p).chart z hz
      (incomingNormalCoordinate ((S.atlas.charts p).chart.chart.symm
        (uniformizingMap S.completion n (S.atlas.charts p).chart
          (retainedFixedBaseParameter x d n S p z w)))) =
      retainedNativeFrameChange x d n S hn D7 P i p z hz (nativeComplexCover n w) := by
  rw [actual_retained_projection_positive_frame x d n S hn D7 P i p z hz _ hw,
    retained_fixed_base_coordinate x d n S p z hz w]

def retainedStandardNormalLift (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion) (w : ℂ) : V4 :=
  letI := S.completion.ambientCharts
  retainedOrdinaryTangent x d n S z
    (mfderiv I4 I4 (S.atlas.charts p).chart.chart
      (retainedBaseCoordinates x d n S p z)
      (normalInclusion (Complex.orthonormalBasisOneI.repr w)))

/-- The native source normal coordinate is represented by the actual ordinary
chart derivative in the literal quotient at the very same z. -/
theorem retained_standard_lift_positive_frame
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) (w : ℂ) :
    (positiveFrameCover x d n S hn D7 P).frame i (retainedInDivisor x d S.completion z)
      (physicalNormalProjection x d n S (retainedInDivisor x d S.completion z)
        (retainedStandardNormalLift x d n S p z w)) =
      retainedNativeFrameChange x d n S hn D7 P i p z hz w := by
  letI := S.completion.ambientCharts
  rw [← retained_frame_quotient_square x d n S hn D7 P i (S.atlas.charts p).chart z hz]
  simp only [retainedStandardNormalLift,ContinuousLinearEquiv.symm_apply_apply]
  have he := congrArg (fun L : V4 →L[ℝ] V4 => L (normalInclusion (Complex.orthonormalBasisOneI.repr w)))
    (actual_chart_inverse_derivative_identity x d S.completion (S.atlas.charts p).chart
      (Completion.surfaceMap d.disk z.val) hz)
  change retainedFrameChange x d n S hn D7 P i (S.atlas.charts p).chart z hz
    (incomingNormalCoordinate
      ((mfderiv I4 I4 (S.atlas.charts p).chart.chart.symm (Completion.surfaceMap d.disk z.val))
        (mfderiv I4 I4 (S.atlas.charts p).chart.chart
          ((S.atlas.charts p).chart.chart.symm (Completion.surfaceMap d.disk z.val))
          (normalInclusion (Complex.orthonormalBasisOneI.repr w))))) = _
  rw [show (mfderiv I4 I4 (S.atlas.charts p).chart.chart.symm (Completion.surfaceMap d.disk z.val))
        (mfderiv I4 I4 (S.atlas.charts p).chart.chart
          ((S.atlas.charts p).chart.chart.symm (Completion.surfaceMap d.disk z.val))
          (normalInclusion (Complex.orthonormalBasisOneI.repr w))) =
      normalInclusion (Complex.orthonormalBasisOneI.repr w) from he]
  rfl

/-- The original physical retained projection on an actual whole source circle. -/
theorem retained_actual_circle_clock (p : Completion.Surface d.disk)
    (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target)
    (r : ℝ) (hr : 0 < r) (c : Circle)
    (hw : r • (c : ℂ) ∈ retainedNormalWindow x d n S p z) :
    actualRetainedProjectionClock x d n S p (retainedFixedBaseParameter x d n S p z (r • (c : ℂ))) =
      r • (nativeCircleMap n c : ℂ) := by
  rw [actual_retained_projection_clock x d n S p _ hw,
    retained_fixed_base_coordinate x d n S p z hz, native_positive_radius_circle n r hr c]

#print axioms retained_fixed_base_projection
#print axioms retained_circle_radius_exists
#print axioms retained_standard_lift_positive_frame
#print axioms retained_actual_circle_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019RetainedFixedBase
