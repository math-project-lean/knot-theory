import P012IncomingPhysicalRegistry
import P012IncomingSelected
import P012IncomingAxisCoverage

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
local instance p012Coverage_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012Coverage_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012Coverage_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012Coverage_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012Coverage_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012Coverage_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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
local instance p012Coverage_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012Coverage_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace



section Centre
variable {a : axisPlane} {δ : ℝ} {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS theta hR hAb s a δ L)

/-- The original selected L at its axis centre is the prescribed full native
point. The proof identifies its base, normal root and physical clock. -/
theorem P012IncomingAxisFrame.nativePoint_center_equals
    (z : IncomingNativeFilledSeam x d n) (axis : z.val.2=0)
    (post : (S.atlas.charts s).chart.chart a.val=
      originalCollarAmbient x d S.completion false z.val.1) :
    D.nativePoint x d S hS theta hR hAb s a.val (Metric.mem_ball_self D.positive)=z := by
  let h : a.val∈Metric.ball a.val D.radius := Metric.mem_ball_self D.positive
  let w := D.nativePoint x d S hS theta hR hAb s a.val h
  have hp : originalCollarAmbient x d S.completion false w.val.1=
      uniformizingMap S.completion n (S.atlas.charts s).chart a.val :=
    D.nativePoint_post x d S hS theta hR hAb s a.val h
  have normal := normalUniformizingCoordinates_eq_self_of_axis n a.val a.property
  have physical : uniformizingMap S.completion n (S.atlas.charts s).chart a.val=
      originalCollarAmbient x d S.completion false z.val.1 := by
    change (S.atlas.charts s).chart.chart (normalUniformizingCoordinates n a.val)=_
    rw [normal]
    exact post
  have sameBase : w.val.1=z.val.1 :=
    (originalCollar_embedding x d S.completion false).injective (hp.trans physical)
  have nonzero : w.val.2≠0 ↔ normalProjection a.val≠0 :=
    D.normal_iff x d S hS theta hR hAb s a.val h
  have root : w.val.2=0 := by
    by_contra hn
    exact (nonzero.mp hn) a.property
  apply Subtype.ext
  exact Prod.ext sameBase (root.trans axis.symm)

end Centre

/-- The actual registration at every original incoming branch point.
The atlas centre and D5 lift are selected by formulas with no late hR input;
only the native full-axis frame is then constructed using that exact hR. -/
def p012IncomingOriginalBranchRegistration
    (hn : 0<n) (hPos : PositiveNormalConvention S)
    (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (z : IncomingNativeFilledSeam x d n) (axis : z.val.2=0)
    (below : z.val.1.2.val<β) :
    P012IncomingRegisteredChart x d S hS theta hR hAb z := by
  let centres := p012_incoming_branch_has_original_axis_chart x d S z axis
  let p := centres.choose
  let a := centres.choose_spec.choose
  have ha := centres.choose_spec.choose_spec.1
  have hp := centres.choose_spec.choose_spec.2
  let chosen := P012IncomingSelection.ofD5 x d S hn g β D5 p a ha z.val.1 hp below
  let A := P012IncomingAxisFrame.ofNative x d S hS theta hR hAb p hPos
    a chosen.radius chosen.L chosen.certificate
  let h : a.val∈Metric.ball a.val A.radius := Metric.mem_ball_self A.positive
  have same := A.nativePoint_center_equals x d S hS theta hR hAb p z axis hp
  exact ⟨p,a,chosen.radius,chosen.L,A,a.val,h,same⟩

/-- Coverage is over every branch point of D5's original beta domain, not
merely the image of an arbitrarily chosen smaller local chart. -/
theorem p012_original_incoming_branch_registry_nonempty
    (hn : 0<n) (hPos : PositiveNormalConvention S)
    (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (z : IncomingNativeFilledSeam x d n) (axis : z.val.2=0)
    (below : z.val.1.2.val<β) :
    Nonempty (P012IncomingRegisteredChart x d S hS theta hR hAb z) :=
  ⟨p012IncomingOriginalBranchRegistration x d S hS theta hR hAb hn hPos g β D5 z axis below⟩

/-- The registered chart can be chosen independently of the late reduction
input because D5 selection has no hR argument; the resulting fibre frame uses
the original common normalization and reads every other registered chart. -/
def p012IncomingOriginalBranchFrame
    (hn : 0<n) (hPos : PositiveNormalConvention S)
    (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (z : IncomingNativeFilledSeam x d n) (axis : z.val.2=0)
    (below : z.val.1.2.val<β) :
    AdjointModel ≃ P012IncomingBranchPhysicalFibre x d S hS theta hR hAb z :=
  (p012IncomingOriginalBranchRegistration x d S hS theta hR hAb
    hn hPos g β D5 z axis below).branchFrame x d S hS theta hR hAb

theorem p012IncomingOriginalBranchFrame_read_every_chart
    (hn : 0<n) (hPos : PositiveNormalConvention S)
    (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (z : IncomingNativeFilledSeam x d n) (axis : z.val.2=0)
    (below : z.val.1.2.val<β)
    (r : P012IncomingRegisteredChart x d S hS theta hR hAb z) (A : AdjointModel) :
    r.coordinates x d S hS theta hR hAb
      (p012IncomingOriginalBranchFrame x d S hS theta hR hAb hn hPos g β D5 z axis below A)=
      r.fullFrame.X r.point A :=
  P012IncomingRegisteredChart.frame_original_chart_read x d S hS theta hR hAb r _ A

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
