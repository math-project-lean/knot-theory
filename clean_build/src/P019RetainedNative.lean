import P019RetainedClocks
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019RetainedNative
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

/-- The original retained native chart's complex normal coordinate. -/
def retainedStandardComplex : V4 →L[ℝ] ℂ := normalComplexCLM.comp normalProjection

/-- Exact change from the standard retained normal coordinate to the existing
physical unknot-coordinate readout used in the original quotient proofs. -/
def retainedUnknotComparisonL : ℂ →L[ℝ] ℂ :=
  incomingNormalCoordinate.comp
    (normalInclusion.comp Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem retainedUnknotComparisonL_injective : Injective retainedUnknotComparisonL := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot.mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have h := (incomingNormalCoordinate_zero_iff _).mp hw
  have h0 := (Geometry.GG13.normalProjection_eq_zero_iff _).mpr h
  change normalProjection (normalInclusion (Complex.orthonormalBasisOneI.repr w)) = 0 at h0
  rw [normalProjection_normalInclusion] at h0
  exact Complex.orthonormalBasisOneI.repr.injective (h0.trans (map_zero _).symm)

def retainedUnknotComparison : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective retainedUnknotComparisonL.toLinearMap
    ⟨retainedUnknotComparisonL_injective,
      LinearMap.surjective_of_injective retainedUnknotComparisonL_injective⟩).toContinuousLinearEquiv

theorem retained_standard_physical_coordinate (v : V4) :
    incomingNormalCoordinate v = retainedUnknotComparison (retainedStandardComplex v) := by
  have h0 : incomingNormalCoordinate (v - normalInclusion (normalProjection v)) = 0 := by
    apply (incomingNormalCoordinate_zero_iff _).mpr
    apply (Geometry.GG13.normalProjection_eq_zero_iff _).mp
    rw [map_sub, normalProjection_normalInclusion, sub_self]
  rw [map_sub] at h0
  change incomingNormalCoordinate v = incomingNormalCoordinate
    (normalInclusion (Complex.orthonormalBasisOneI.repr (normalComplexCLM (normalProjection v))))
  change incomingNormalCoordinate v = incomingNormalCoordinate
    (normalInclusion (Complex.orthonormalBasisOneI.repr
      (Complex.orthonormalBasisOneI.repr.symm (normalProjection v))))
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact sub_eq_zero.mp h0

/-- The actual retained native projection, before its original ordinary chart. -/
theorem retained_standard_native_coordinate (v : V4) :
    retainedStandardComplex (normalUniformizingCoordinates n v) =
      nativeComplexCover n (retainedStandardComplex v) := by
  change normalComplexCLM (normalProjection (normalUniformizingCoordinates n v)) = _
  rw [Geometry.GG13.normalProjection_normalUniformizingCoordinates]
  change normalComplexCLM (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n (normalProjection v)) =
    normalComplexCLM (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n
      (Complex.orthonormalBasisOneI.repr
        (Complex.orthonormalBasisOneI.repr.symm (normalProjection v))))
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Read the actual original retained projection using its unchanged chart. -/
def actualRetainedProjectionClock (p : Completion.Surface d.disk) (v : V4) : ℂ :=
  retainedStandardComplex ((S.atlas.charts p).chart.chart.symm
    (uniformizingMap S.completion n (S.atlas.charts p).chart v))

theorem actual_retained_projection_clock (p : Completion.Surface d.disk) (v : V4)
    (hv : v ∈ retained949Domain x d n S p) :
    actualRetainedProjectionClock x d n S p v = nativeComplexCover n (retainedStandardComplex v) := by
  unfold actualRetainedProjectionClock
  change retainedStandardComplex ((S.atlas.charts p).chart.chart.symm
    ((S.atlas.charts p).chart.chart (normalUniformizingCoordinates n v))) = _
  rw [(S.atlas.charts p).chart.chart.left_inv hv.1]
  exact retained_standard_native_coordinate n v

/-- Undo exactly the original D7 gauge, without replacing its chart or arrow. -/
def retainedD7Source (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (v : V4) : V4 :=
  Reentry983.retained950NativeGauge (Reentry984.retained984Weight x d n S p bp.val) v

theorem same_D7_retained_projection (i : Fin D7.charts.finite.size)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p,bp⟩)))
    (v : V4) (hv : v ∈ retained949Domain x d n S p) :
    D7.native.projection i (retainedD7Source x d n S p bp v) =
      rightInclusion (actualTwoCapOverlap x d S.completion)
        ⟨uniformizingMap S.completion n (S.atlas.charts p).chart v,hv.2⟩ := by
  rw [D7.literal_projection i]
  change (normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).projection _ = _
  rw [hi]
  change retained949Projection x d n S p bp
    ((Reentry983.retained950NativeGauge (Reentry984.retained984Weight x d n S p bp.val)).symm
      ((Reentry983.retained950NativeGauge (Reentry984.retained984Weight x d n S p bp.val)) v)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  unfold retained949Projection Registry809.native949Extend
  rw [dif_pos hv]
  rfl

/-- Actual membership in the unchanged selected chart entails membership in
its original retained source, after undoing exactly its original gauge. -/
theorem same_D7_retained_domain (i : Fin D7.charts.finite.size)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p,bp⟩)))
    (v : V4) (hv : retainedD7Source x d n S p bp v ∈ D7.native.domain i) :
    v ∈ retained949Domain x d n S p := by
  rw [D7.literal_domain i] at hv
  change retainedD7Source x d n S p bp v ∈
    (normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).domain at hv
  rw [hi] at hv
  change (Reentry983.retained950NativeGauge (Reentry984.retained984Weight x d n S p bp.val)).symm
    ((Reentry983.retained950NativeGauge (Reentry984.retained984Weight x d n S p bp.val)) v) ∈
    (retained949Domain x d n S p ∩ _) at hv
  rw [ContinuousLinearEquiv.symm_apply_apply] at hv
  exact hv.1

/-- Exact retained chart/angle correspondence along an actual original D7
arrow. Normal coordinates are read after the actual ordinary chart overlap. -/
theorem same_D7_retained_arrow_clock (i j : Fin D7.charts.finite.size)
    (p p' : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (bp' : retained949Domain x d n S p')
    (hi : D7.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p,bp⟩)))
    (hj : D7.charts.finite.index j = Sum.inr (Sum.inr (Sum.inl ⟨p',bp'⟩)))
    (v v' : V4)
    (hv : retainedD7Source x d n S p bp v ∈ D7.native.domain i)
    (hv' : retainedD7Source x d n S p' bp' v' ∈ D7.native.domain j)
    (same : D7.native.projection i (retainedD7Source x d n S p bp v) =
      D7.native.projection j (retainedD7Source x d n S p' bp' v')) :
    retainedStandardComplex ((S.atlas.charts p').chart.chart.symm
      ((S.atlas.charts p).chart.chart (normalUniformizingCoordinates n v))) =
      nativeComplexCover n (retainedStandardComplex v') ∧
    ∃ a : D7.native.Arrow,
      D7.native.sourceChart a = i ∧ D7.native.targetChart a = j ∧
      retainedD7Source x d n S p bp v ∈ D7.native.arrowDomain a ∧
      D7.native.arrow a (retainedD7Source x d n S p bp v) = retainedD7Source x d n S p' bp' v' ∧
      0 < LinearMap.det (D7.native.derivative a
        (retainedD7Source x d n S p bp v)).toLinearEquiv.toLinearMap := by
  have hd := same_D7_retained_domain x d n S hn D7 i p bp hi v hv
  have hd' := same_D7_retained_domain x d n S hn D7 j p' bp' hj v' hv'
  have hp := same_D7_retained_projection x d n S hn D7 i p bp hi v hd
  have hp' := same_D7_retained_projection x d n S hn D7 j p' bp' hj v' hd'
  have he := congrArg Subtype.val
    ((rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
      (hp.symm.trans (same.trans hp')))
  constructor
  · change (S.atlas.charts p).chart.chart (normalUniformizingCoordinates n v) =
      (S.atlas.charts p').chart.chart (normalUniformizingCoordinates n v') at he
    rw [he, (S.atlas.charts p').chart.chart.left_inv hd'.1]
    exact retained_standard_native_coordinate n v'
  · apply D7.actual_positive_lift i j
      (retainedD7Source x d n S p bp v) (retainedD7Source x d n S p' bp' v')
    · simpa only [D7.literal_domain] using hv
    · simpa only [D7.literal_domain] using hv'
    · simpa only [D7.literal_projection] using same

/-- Read the clock along the supplied original arrow itself, with no choice of
a replacement arrow. The target coordinate is its exact inverse-gauge readout. -/
theorem given_D7_retained_arrow_clock (a : D7.native.Arrow)
    (p p' : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (bp' : retained949Domain x d n S p')
    (hi : D7.charts.finite.index (D7.native.sourceChart a) = Sum.inr (Sum.inr (Sum.inl ⟨p,bp⟩)))
    (hj : D7.charts.finite.index (D7.native.targetChart a) = Sum.inr (Sum.inr (Sum.inl ⟨p',bp'⟩)))
    (v : V4) (hv : retainedD7Source x d n S p bp v ∈ D7.native.arrowDomain a) :
    let v' := (Reentry983.retained950NativeGauge (Reentry984.retained984Weight x d n S p' bp'.val)).symm
      (D7.native.arrow a (retainedD7Source x d n S p bp v))
    retainedStandardComplex ((S.atlas.charts p').chart.chart.symm
      ((S.atlas.charts p).chart.chart (normalUniformizingCoordinates n v))) =
      nativeComplexCover n (retainedStandardComplex v') ∧
    0 < LinearMap.det (D7.native.derivative a
      (retainedD7Source x d n S p bp v)).toLinearEquiv.toLinearMap := by
  let v' := (Reentry983.retained950NativeGauge (Reentry984.retained984Weight x d n S p' bp'.val)).symm
    (D7.native.arrow a (retainedD7Source x d n S p bp v))
  have hit : retainedD7Source x d n S p' bp' v' =
      D7.native.arrow a (retainedD7Source x d n S p bp v) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have ht : retainedD7Source x d n S p' bp' v' ∈ D7.native.domain (D7.native.targetChart a) := by
    rw [hit]
    exact D7.native.arrow_mem a _ hv
  have he : D7.native.projection (D7.native.sourceChart a) (retainedD7Source x d n S p bp v) =
      D7.native.projection (D7.native.targetChart a) (retainedD7Source x d n S p' bp' v') := by
    rw [hit]
    exact (D7.native.arrow_projection a _ hv).symm
  exact ⟨(same_D7_retained_arrow_clock x d n S hn D7
    (D7.native.sourceChart a) (D7.native.targetChart a) p p' bp bp' hi hj v v'
    (D7.native.arrowDomain_subset a hv) ht he).1,
    D7.laws.arrow_orientation a _ hv⟩

/-- The original retained native coordinate and the same positive quotient frame. -/
def retainedNativeFrameChange
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) : ℂ ≃ₗ[ℝ] V2 :=
  retainedUnknotComparison.toLinearEquiv.trans
    (retainedFrameChange x d n S hn D7 P i (S.atlas.charts p).chart z hz)

def retainedNativeFrameRadius
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target) (v : V2) : ℝ :=
  ‖(retainedNativeFrameChange x d n S hn D7 P i p z hz).symm v‖

/-- The readout comes from the literal original physical projection, not from
an independently stipulated power map on a new normal line. -/
theorem actual_retained_projection_positive_frame
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target)
    (v : V4) (hv : v ∈ retained949Domain x d n S p) :
    retainedFrameChange x d n S hn D7 P i (S.atlas.charts p).chart z hz
      (incomingNormalCoordinate ((S.atlas.charts p).chart.chart.symm
        (uniformizingMap S.completion n (S.atlas.charts p).chart v))) =
    retainedNativeFrameChange x d n S hn D7 P i p z hz
      (nativeComplexCover n (retainedStandardComplex v)) := by
  rw [retained_standard_physical_coordinate]
  change retainedNativeFrameChange x d n S hn D7 P i p z hz
    (actualRetainedProjectionClock x d n S p v) = _
  rw [actual_retained_projection_clock x d n S p v hv]

/-- The radius is exactly the original retained normalProjection radius. -/
theorem actual_retained_projection_radius
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (p : Completion.Surface d.disk) (z : originalSurfacePortion x d S.completion)
    (hz : Completion.surfaceMap d.disk z.val ∈ (S.atlas.charts p).chart.chart.target)
    (v : V4) (hv : v ∈ retained949Domain x d n S p) :
    retainedNativeFrameRadius x d n S hn D7 P i p z hz
      (retainedNativeFrameChange x d n S hn D7 P i p z hz
        (actualRetainedProjectionClock x d n S p v)) = ‖normalProjection v‖ := by
  unfold retainedNativeFrameRadius
  rw [LinearEquiv.symm_apply_apply, actual_retained_projection_clock x d n S p v hv,
    nativeComplexCover_norm]
  change ‖Complex.orthonormalBasisOneI.repr.symm (normalProjection v)‖ = _
  exact LinearIsometryEquiv.norm_map _ _

#print axioms retained_standard_physical_coordinate
#print axioms actual_retained_projection_clock
#print axioms same_D7_retained_projection
#print axioms same_D7_retained_domain
#print axioms same_D7_retained_arrow_clock
#print axioms given_D7_retained_arrow_clock
#print axioms actual_retained_projection_positive_frame
#print axioms actual_retained_projection_radius
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019RetainedNative
