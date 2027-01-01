import P012IncomingAxisPhysicalReadback
import P012IncomingBranchFibre

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance p012Registry_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012Registry_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012Registry_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012Registry_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012Registry_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm

open TopologicalSpace
open SourceActualIncomingRadialProjection001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001


open scoped Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCollarIdentification
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapAdjointParallelGauge
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local instance p012Registry_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "P" => IncomingPuncturedCollarParameters x d

open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection
open SourceActualTwoCapAdjointParallelGauge
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
local notation "Iu" => (𝓘(ℝ,Model 4))
set_option synthInstance.maxHeartbeats 85000
variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)
variable (s : Completion.Surface d.disk)
local notation "Csel" => S.atlas.charts s

open Geometry.GG14 Geometry.GG16
local instance p012Registry_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012Registry_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace



/-- A registration consists of an actual original selected incoming chart and
an actual point in its proved full smooth window. Its equality retains the
whole filled subtype, including the native root and physical clock. -/
structure P012IncomingRegisteredChart (z : IncomingNativeFilledSeam x d n) where
  surface : Completion.Surface d.disk
  centre : axisPlane
  delta : ℝ
  lift : C(axisBox centre delta, IncomingNativeFilledSeam x d n)
  fullFrame : P012IncomingAxisFrame x d S hS theta hR hAb surface centre delta lift
  point : Model 4
  within : point ∈ Metric.ball (centre : Model 4) fullFrame.radius
  native : fullFrame.nativePoint x d S hS theta hR hAb surface point within=z

variable {z : IncomingNativeFilledSeam x d n}

def P012IncomingRegisteredChart.nativeIso
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  r.fullFrame.iso x d S hS theta hR hAb r.surface r.point r.within

theorem P012IncomingRegisteredChart.nativeIso_apply
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) (A : AdjointModel) :
    r.nativeIso x d S hS theta hR hAb A=r.fullFrame.X r.point A :=
  r.fullFrame.iso_apply x d S hS theta hR hAb r.surface r.point r.within A

/-- Quotient of genuine original chart representatives at the fixed native
physical point. The original frame normalization determines the relation. -/
def P012IncomingBranchPhysicalFibre (z : IncomingNativeFilledSeam x d n) : Type _ :=
  P012IncomingBranch.PhysicalBranchFibre
    (P012IncomingRegisteredChart.nativeIso x d S hS theta hR hAb (z:=z))

/-- The branch metric is the metric of the original representatives, descended
through the actual isometric fibre changes. -/
def p012IncomingBranchPhysicalInner (z : IncomingNativeFilledSeam x d n)
    (v w : P012IncomingBranchPhysicalFibre x d S hS theta hR hAb z) : ℝ :=
  inner ℝ
    (P012IncomingBranch.physicalValue (P012IncomingRegisteredChart.nativeIso x d S hS theta hR hAb) v)
    (P012IncomingBranch.physicalValue (P012IncomingRegisteredChart.nativeIso x d S hS theta hR hAb) w)

def P012IncomingRegisteredChart.classOf
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) (A : AdjointModel) :
    P012IncomingBranchPhysicalFibre x d S hS theta hR hAb z :=
  P012IncomingBranch.inNativeChart
    (P012IncomingRegisteredChart.nativeIso x d S hS theta hR hAb) r A

def P012IncomingRegisteredChart.branchFrame
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) :
    AdjointModel ≃ P012IncomingBranchPhysicalFibre x d S hS theta hR hAb z :=
  P012IncomingBranch.globalNativeFrame
    (P012IncomingRegisteredChart.nativeIso x d S hS theta hR hAb) r

theorem P012IncomingRegisteredChart.branch_frame_physical_isometry
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) (A B : AdjointModel) :
    p012IncomingBranchPhysicalInner x d S hS theta hR hAb z
      (r.branchFrame x d S hS theta hR hAb A) (r.branchFrame x d S hS theta hR hAb B)=
      inner ℝ A B := by
  change inner ℝ ((r.nativeIso x d S hS theta hR hAb).symm
    (r.nativeIso x d S hS theta hR hAb A))
    ((r.nativeIso x d S hS theta hR hAb).symm
    (r.nativeIso x d S hS theta hR hAb B))=inner ℝ A B
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]

theorem P012IncomingRegisteredChart.original_chart_metric
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) (A B : AdjointModel) :
    p012IncomingBranchPhysicalInner x d S hS theta hR hAb z
      (r.classOf x d S hS theta hR hAb A) (r.classOf x d S hS theta hR hAb B)=inner ℝ A B :=
  (r.nativeIso x d S hS theta hR hAb).symm.inner_map_map A B

def P012IncomingRegisteredChart.coordinates
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) :
    P012IncomingBranchPhysicalFibre x d S hS theta hR hAb z ≃ AdjointModel :=
  P012IncomingBranch.nativeChartCoordinates
    (P012IncomingRegisteredChart.nativeIso x d S hS theta hR hAb) r

theorem P012IncomingRegisteredChart.frame_independent
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z) :
    r.branchFrame x d S hS theta hR hAb=q.branchFrame x d S hS theta hR hAb :=
  P012IncomingBranch.frame_independent_of_registered_chart _ r q

theorem P012IncomingRegisteredChart.frame_original_chart_read
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z) (A : AdjointModel) :
    r.coordinates x d S hS theta hR hAb (q.branchFrame x d S hS theta hR hAb A)=
      r.fullFrame.X r.point A :=
  (P012IncomingBranch.native_frame_coordinate_read _ r q A).trans
    (r.nativeIso_apply x d S hS theta hR hAb A)

def P012IncomingRegisteredChart.transition
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  P012IncomingBranch.nativeFibreChange
    (P012IncomingRegisteredChart.nativeIso x d S hS theta hR hAb) r q

theorem P012IncomingRegisteredChart.class_eq_iff_original_transition
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z) (A B : AdjointModel) :
    r.classOf x d S hS theta hR hAb A=q.classOf x d S hS theta hR hAb B ↔
      r.transition x d S hS theta hR hAb q A=B :=
  P012IncomingBranch.native_classes_equal_iff _ r q A B

theorem P012IncomingRegisteredChart.transition_original_operators
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z) (A : AdjointModel) :
    r.transition x d S hS theta hR hAb q A=
      q.fullFrame.X q.point
        (r.fullFrame.inverseOperator x d S hS theta hR hAb r.surface r.point A) := by
  change q.nativeIso x d S hS theta hR hAb ((r.nativeIso x d S hS theta hR hAb).symm A)=_
  rw [q.nativeIso_apply x d S hS theta hR hAb,
    r.fullFrame.inverseOperator_apply x d S hS theta hR hAb r.surface r.point r.within]
  rfl

/-- Regularity refers to the same native point, not another chart lift. -/
theorem P012IncomingRegisteredChart.regular_at_own_point
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) (hz : z.val.2≠0) :
    (r.fullFrame.nativePoint x d S hS theta hR hAb r.surface r.point r.within).val.2≠0 := by
  rw [r.native]
  exact hz

def P012IncomingRegisteredChart.originalOffAxis
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) (hz : z.val.2≠0) :
    ActualOriginalOffAxis S.bundle (S.atlas.charts r.surface) :=
  r.fullFrame.offAxisPoint x d S hS theta hR hAb r.surface r.point r.within
    (r.regular_at_own_point x d S hS theta hR hAb hz)

theorem P012IncomingRegisteredChart.originalPhysicalPointEq
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) (hz : z.val.2≠0) :
    p012IncomingPhysicalPoint x d S z hz=
      coverPoint n (S.atlas.charts r.surface).chart
        (r.originalOffAxis x d S hS theta hR hAb hz) := by
  rcases r with ⟨p,a,δ,L,D,t,ht,same⟩
  cases same
  exact D.physicalPointEq x d S hS theta hR hAb p t ht hz

/-- The literal original chart fibre isometry, composed only with transport
along the proved equality of the original retained base point. -/
def P012IncomingRegisteredChart.originalPhysicalCoordinates
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) (hz : z.val.2≠0) :
    Fiber S.bundle (p012IncomingPhysicalPoint x d S z hz) ≃ AdjointModel :=
  (Equiv.cast (congrArg (fun p => Fiber S.bundle p)
      (r.originalPhysicalPointEq x d S hS theta hR hAb hz))).trans
    ((S.atlas.charts r.surface).fiberIsometry
      (r.originalOffAxis x d S hS theta hR hAb hz)).toEquiv

private theorem p012IncomingFiberCast_apply
    {p q : ASDGeometry.Complement S.completion} (h : p=q) (v : Fiber S.bundle p) :
    Equiv.cast (congrArg (fun y => Fiber S.bundle y) h) v=
      Eq.ndrec (motive := fun y => Fiber S.bundle y) v h := by
  cases h
  rfl

/-- Direct actual supplier readback; no chart-matching hypothesis is accepted. -/
theorem P012IncomingRegisteredChart.original_physical_frame_read
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) (hz : z.val.2≠0)
    (A : AdjointModel) :
    r.nativeIso x d S hS theta hR hAb A=
      r.originalPhysicalCoordinates x d S hS theta hR hAb hz
        (p012IncomingPhysicalFrame x d S hS theta hR hAb z hz A) := by
  rcases r with ⟨p,a,δ,L,D,t,ht,same⟩
  cases same
  change D.iso x d S hS theta hR hAb p t ht A=
    (S.atlas.charts p).fiberIsometry (D.offAxisPoint x d S hS theta hR hAb p t ht hz)
      (Equiv.cast (congrArg (fun y => Fiber S.bundle y)
        (D.physicalPointEq x d S hS theta hR hAb p t ht hz))
          (p012IncomingPhysicalFrame x d S hS theta hR hAb
            (D.nativePoint x d S hS theta hR hAb p t ht) hz A))
  exact (D.originalPhysicalReadback x d S hS theta hR hAb p t ht hz A).trans
    (congrArg
      ((S.atlas.charts p).fiberIsometry (D.offAxisPoint x d S hS theta hR hAb p t ht hz))
      (p012IncomingFiberCast_apply x d S
        (D.physicalPointEq x d S hS theta hR hAb p t ht hz)
        (p012IncomingPhysicalFrame x d S hS theta hR hAb
          (D.nativePoint x d S hS theta hR hAb p t ht) hz A))).symm

/-- On the regular stratum the quotient's fibre transition is exactly the
original chart transition in the same actual physical fibre. Its full-axis
formula is therefore a genuine extension of that physical chart change. -/
theorem P012IncomingRegisteredChart.transition_is_original_physical_change
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z)
    (hz : z.val.2≠0) (A : AdjointModel) :
    r.transition x d S hS theta hR hAb q A=
      q.originalPhysicalCoordinates x d S hS theta hR hAb hz
        ((r.originalPhysicalCoordinates x d S hS theta hR hAb hz).symm A) :=
  P012IncomingBranch.native_change_is_physical_equiv
    (P012IncomingRegisteredChart.nativeIso x d S hS theta hR hAb) r q
    (r.originalPhysicalCoordinates x d S hS theta hR hAb hz)
    (q.originalPhysicalCoordinates x d S hS theta hR hAb hz)
    (p012IncomingPhysicalFrame x d S hS theta hR hAb z hz).toEquiv
    (r.original_physical_frame_read x d S hS theta hR hAb hz)
    (q.original_physical_frame_read x d S hS theta hR hAb hz) A

theorem P012IncomingRegisteredChart.quotient_agrees_with_actual_physical_gauge
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z)
    (hz : z.val.2≠0) (A B : AdjointModel) :
    r.classOf x d S hS theta hR hAb A=q.classOf x d S hS theta hR hAb B ↔
      q.originalPhysicalCoordinates x d S hS theta hR hAb hz
        ((r.originalPhysicalCoordinates x d S hS theta hR hAb hz).symm A)=B := by
  rw [P012IncomingRegisteredChart.class_eq_iff_original_transition,
    P012IncomingRegisteredChart.transition_is_original_physical_change x d S hS theta hR hAb r q hz]

/-- The actual native fibre change has a joint smooth representative in the
two original chart coordinates. Any actual smooth matched native overlap
reads this same operator without an additional frame choice. -/
def P012IncomingRegisteredChart.transitionField
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z)
    (t : Model 4 × Model 4) : ActualModelEnd :=
  (q.fullFrame.X t.2).comp
    (r.fullFrame.inverseOperator x d S hS theta hR hAb r.surface t.1)

theorem P012IncomingRegisteredChart.transitionField_smooth
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z) :
    ContDiffOn ℝ ∞ (r.transitionField x d S hS theta hR hAb q)
      (Metric.ball (r.centre : Model 4) r.fullFrame.radius ×ˢ
        Metric.ball (q.centre : Model 4) q.fullFrame.radius) :=
  (q.fullFrame.smooth.comp contDiff_snd.contDiffOn (fun _ h=>h.2)).clm_comp
    ((r.fullFrame.inverse_smooth x d S hS theta hR hAb r.surface).comp
      contDiff_fst.contDiffOn (fun _ h=>h.1))

theorem P012IncomingRegisteredChart.transitionField_read
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z) (A : AdjointModel) :
    r.transitionField x d S hS theta hR hAb q (r.point,q.point) A=
      r.transition x d S hS theta hR hAb q A :=
  (r.transition_original_operators x d S hS theta hR hAb q A).symm

theorem P012IncomingRegisteredChart.transitionField_is_actual_regular_gauge
    (r q : P012IncomingRegisteredChart x d S hS theta hR hAb z)
    (hz : z.val.2≠0) (A : AdjointModel) :
    r.transitionField x d S hS theta hR hAb q (r.point,q.point) A=
      q.originalPhysicalCoordinates x d S hS theta hR hAb hz
        ((r.originalPhysicalCoordinates x d S hS theta hR hAb hz).symm A) :=
  (r.transitionField_read x d S hS theta hR hAb q A).trans
    (r.transition_is_original_physical_change x d S hS theta hR hAb q hz A)

variable {a : axisPlane} {δ : ℝ} {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS theta hR hAb s a δ L)

/-- Register the existing selected original chart; neither L nor its root,
clock, initial value, reference connection, or full frame is reselected. -/
def P012IncomingAxisFrame.registration (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    P012IncomingRegisteredChart x d S hS theta hR hAb
      (D.nativePoint x d S hS theta hR hAb s t ht) :=
  ⟨s,a,δ,L,D,t,ht,rfl⟩

theorem P012IncomingAxisFrame.registration_covers_its_native_points
    (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    Nonempty (P012IncomingRegisteredChart x d S hS theta hR hAb
      (D.nativePoint x d S hS theta hR hAb s t ht)) :=
  ⟨D.registration x d S hS theta hR hAb s t ht⟩

/-- Every registered description of the same actual native point reads the
single quotient frame as the original smooth full-axis X. -/
theorem P012IncomingAxisFrame.branch_frame_native_read
    (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb
      (D.nativePoint x d S hS theta hR hAb s t ht)) (A : AdjointModel) :
    (D.registration x d S hS theta hR hAb s t ht).coordinates x d S hS theta hR hAb
      (r.branchFrame x d S hS theta hR hAb A)=D.X t A :=
  P012IncomingRegisteredChart.frame_original_chart_read x d S hS theta hR hAb _ r A

theorem P012IncomingAxisFrame.branch_frame_smooth_native_representative (A : AdjointModel) :
    ContDiffOn ℝ ∞ (fun t => D.X t A) (Metric.ball (a : Model 4) D.radius) :=
  D.smooth.clm_apply contDiffOn_const

theorem P012IncomingAxisFrame.branch_frame_reference_all_slots
    (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (v : Model 4) (A : AdjointModel) :
    fderiv ℝ (fun p => D.X p A) t v + referenceCoverCoefficients S hS s t v (D.X t A)=0 :=
  D.referencePDE t ht v A

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingRegisteredChart.quotient_agrees_with_actual_physical_gauge
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingAxisFrame.branch_frame_reference_all_slots
