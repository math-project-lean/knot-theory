import P012IncomingBranchCoverage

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
local instance p012FullFrame_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012FullFrame_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012FullFrame_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012FullFrame_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012FullFrame_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012FullFrame_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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
local instance p012FullFrame_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012FullFrame_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace




/-- The original enlarged incoming collar, with precisely the clock bound
supplied to D5 before the late reduction input. -/
abbrev P012OriginalIncomingFullCollar (n : ℕ) (β : ℝ) :=
  {z : IncomingNativeFilledSeam x d n // z.val.1.2.val<β}

private theorem p012_cast_frame_coordinate {A B : Type*} {F G : Type u}
    (type_eq : F=G) (frame_eq : (A ≃ F)=(A ≃ G))
    (coordinate_eq : (F ≃ B)=(G ≃ B)) (e : A ≃ G) (c : G ≃ B) (v : A) :
    (coordinate_eq.mpr c) ((frame_eq.mpr e) v)=c (e v) := by
  subst F
  rfl

private theorem p012_cast_frame_metric {A : Type*} {F G : Type u}
    (type_eq : F=G) (frame_eq : (A ≃ F)=(A ≃ G))
    (metric_eq : (F → F → ℝ)=(G → G → ℝ))
    (e : A ≃ G) (metric : G → G → ℝ) (v w : A) :
    (metric_eq.mpr metric) ((frame_eq.mpr e) v) ((frame_eq.mpr e) w)=
      metric (e v) (e w) := by
  subst F
  rfl

/-- Canonical universe adjustment of the genuine quotient. The represented
physical chart class is unchanged by the mutually inverse up/down maps. -/
def p012IncomingBranchUniverseLift (z : IncomingNativeFilledSeam x d n) :
    P012IncomingBranchPhysicalFibre x d S hS theta hR hAb z ≃
      ULift.{u} (P012IncomingBranchPhysicalFibre x d S hS theta hR hAb z) where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv v := by cases v; rfl

/-- The actual original bundle fibre on the regular stratum and the quotient
of its genuine original native chart changes at the divisor. -/
def P012IncomingFullPhysicalFibre (z : IncomingNativeFilledSeam x d n) : Type u := by
  classical
  exact if hz : z.val.2≠0 then
    Fiber S.bundle (p012IncomingPhysicalPoint x d S z hz)
  else ULift.{u} (P012IncomingBranchPhysicalFibre x d S hS theta hR hAb z)

/-- The actual physical inner product in the regular bundle fibre and the
well-defined original native-chart inner product in the branch fibre. -/
def P012IncomingFullPhysicalInner (z : IncomingNativeFilledSeam x d n) :
    P012IncomingFullPhysicalFibre x d S hS theta hR hAb z →
    P012IncomingFullPhysicalFibre x d S hS theta hR hAb z → ℝ := by
  classical
  unfold P012IncomingFullPhysicalFibre
  split_ifs with hz
  · exact fun v w=>inner ℝ v w
  · exact fun v w => p012IncomingBranchPhysicalInner x d S hS theta hR hAb z v.down w.down

/-- One original physical incoming frame throughout D5's full enlarged
collar, including its divisor. Both branches use the same original gauge
normalization and the same late reduction input. -/
def P012IncomingFullFrame
    (hn : 0<n) (hPos : PositiveNormalConvention S)
    (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (z : IncomingNativeFilledSeam x d n) (below : z.val.1.2.val<β) :
    AdjointModel ≃ P012IncomingFullPhysicalFibre x d S hS theta hR hAb z := by
  classical
  unfold P012IncomingFullPhysicalFibre
  split_ifs with hz
  · exact (p012IncomingPhysicalFrame x d S hS theta hR hAb z hz).toEquiv
  · exact (p012IncomingOriginalBranchFrame x d S hS theta hR hAb hn hPos g β D5 z
      (not_ne_iff.mp hz) below).trans (p012IncomingBranchUniverseLift x d S hS theta hR hAb z)

variable {z : IncomingNativeFilledSeam x d n}

def P012IncomingRegisteredChart.fullPhysicalCoordinates
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) :
    P012IncomingFullPhysicalFibre x d S hS theta hR hAb z ≃ AdjointModel := by
  classical
  unfold P012IncomingFullPhysicalFibre
  split_ifs with hz
  · exact r.originalPhysicalCoordinates x d S hS theta hR hAb hz
  · exact (p012IncomingBranchUniverseLift x d S hS theta hR hAb z).symm.trans
      (r.coordinates x d S hS theta hR hAb)

variable (hn : 0<n) (hPos : PositiveNormalConvention S)
  (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
  (β : ℝ) (D5 : GG05Data x d n S hn g β)

theorem P012IncomingFullFrame_preserves_physical_metric
    (z : IncomingNativeFilledSeam x d n) (below : z.val.1.2.val<β)
    (A B : AdjointModel) :
    P012IncomingFullPhysicalInner x d S hS theta hR hAb z
      (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5 z below A)
      (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5 z below B)=inner ℝ A B := by
  classical
  unfold P012IncomingFullPhysicalInner P012IncomingFullFrame
  split_ifs with hz
  · simp only [id_eq]
    have type_eq : P012IncomingFullPhysicalFibre x d S hS theta hR hAb z=
        Fiber S.bundle (p012IncomingPhysicalPoint x d S z hz) := by
      simp only [P012IncomingFullPhysicalFibre,dif_pos hz]
    refine (p012_cast_frame_metric type_eq _ _ _ _ A B).trans ?_
    exact (p012IncomingPhysicalFrame x d S hS theta hR hAb z hz).inner_map_map A B
  · simp only [id_eq]
    have type_eq : P012IncomingFullPhysicalFibre x d S hS theta hR hAb z=
        ULift.{u} (P012IncomingBranchPhysicalFibre x d S hS theta hR hAb z) := by
      simp only [P012IncomingFullPhysicalFibre,dif_neg hz]
    refine (p012_cast_frame_metric type_eq _ _ _ _ A B).trans ?_
    exact (p012IncomingOriginalBranchRegistration x d S hS theta hR hAb
      hn hPos g β D5 z (not_ne_iff.mp hz) below).branch_frame_physical_isometry
        x d S hS theta hR hAb A B

/-- The same full physical frame is read by its original regular chart
isometry or its genuine native quotient chart, with one identical X. -/
theorem P012IncomingRegisteredChart.full_frame_native_read
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z)
    (below : z.val.1.2.val<β) (A : AdjointModel) :
    r.fullPhysicalCoordinates x d S hS theta hR hAb
      (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5 z below A)=
      r.nativeIso x d S hS theta hR hAb A := by
  classical
  unfold P012IncomingRegisteredChart.fullPhysicalCoordinates P012IncomingFullFrame
  split_ifs with hz
  · simp only [id_eq]
    have type_eq : P012IncomingFullPhysicalFibre x d S hS theta hR hAb z=
        Fiber S.bundle (p012IncomingPhysicalPoint x d S z hz) := by
      simp only [P012IncomingFullPhysicalFibre,dif_pos hz]
    refine (p012_cast_frame_coordinate type_eq _ _ _ _ A).trans ?_
    exact (r.original_physical_frame_read x d S hS theta hR hAb hz A).symm
  · simp only [id_eq]
    have type_eq : P012IncomingFullPhysicalFibre x d S hS theta hR hAb z=
        ULift.{u} (P012IncomingBranchPhysicalFibre x d S hS theta hR hAb z) := by
      simp only [P012IncomingFullPhysicalFibre,dif_neg hz]
    refine (p012_cast_frame_coordinate type_eq _ _ _ _ A).trans ?_
    exact (p012IncomingOriginalBranchFrame_read_every_chart x d S hS theta hR hAb
      hn hPos g β D5 z (not_ne_iff.mp hz) below r A).trans
        (r.nativeIso_apply x d S hS theta hR hAb A).symm

/-- The full frame's inverse is the inverse of the same original native X. -/
theorem P012IncomingRegisteredChart.full_inverse_native_read
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z)
    (below : z.val.1.2.val<β) (A : AdjointModel) :
    (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5 z below).symm
      ((r.fullPhysicalCoordinates x d S hS theta hR hAb).symm A)=
      (r.nativeIso x d S hS theta hR hAb).symm A := by
  apply (r.nativeIso x d S hS theta hR hAb).injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    ← r.full_frame_native_read x d S hS theta hR hAb hn hPos g β D5 below,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem P012IncomingRegisteredChart.full_frame_isometry
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z)
    (below : z.val.1.2.val<β) (A B : AdjointModel) :
    inner ℝ (r.fullPhysicalCoordinates x d S hS theta hR hAb
      (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5 z below A))
      (r.fullPhysicalCoordinates x d S hS theta hR hAb
        (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5 z below B))=
      inner ℝ A B := by
  rw [r.full_frame_native_read x d S hS theta hR hAb hn hPos g β D5 below,
    r.full_frame_native_read x d S hS theta hR hAb hn hPos g β D5 below]
  exact (r.nativeIso x d S hS theta hR hAb).inner_map_map A B

variable {a : axisPlane} {δ : ℝ} {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS theta hR hAb s a δ L)

/-- This is the original X on a full neighbourhood of the divisor, now proved
to represent the one physical frame rather than an unattached model field. -/
theorem P012IncomingAxisFrame.full_physical_frame_original_X
    (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS theta hR hAb s t ht).val.1.2.val<β)
    (A : AdjointModel) :
    (D.registration x d S hS theta hR hAb s t ht).fullPhysicalCoordinates x d S hS theta hR hAb
      (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5
        (D.nativePoint x d S hS theta hR hAb s t ht) below A)=D.X t A :=
  (P012IncomingRegisteredChart.full_frame_native_read x d S hS theta hR hAb hn hPos g β D5
    (D.registration x d S hS theta hR hAb s t ht) below A).trans
      ((D.registration x d S hS theta hR hAb s t ht).nativeIso_apply
        x d S hS theta hR hAb A)

/-- The full physical inverse has the already proved smooth adjoint
representative, including through the actual incoming axis. -/
theorem P012IncomingAxisFrame.full_physical_inverse_original_adjoint
    (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS theta hR hAb s t ht).val.1.2.val<β)
    (A : AdjointModel) :
    (P012IncomingFullFrame x d S hS theta hR hAb hn hPos g β D5
      (D.nativePoint x d S hS theta hR hAb s t ht) below).symm
      (((D.registration x d S hS theta hR hAb s t ht).fullPhysicalCoordinates
        x d S hS theta hR hAb).symm A)=
      D.inverseOperator x d S hS theta hR hAb s t A := by
  rw [D.inverseOperator_apply x d S hS theta hR hAb s t ht]
  exact P012IncomingRegisteredChart.full_inverse_native_read x d S hS theta hR hAb hn hPos g β D5
    (D.registration x d S hS theta hR hAb s t ht) below A

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingFullFrame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingRegisteredChart.full_frame_native_read
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingAxisFrame.full_physical_inverse_original_adjoint
