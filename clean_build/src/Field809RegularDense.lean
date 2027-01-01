import Field809AllAxes
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OutgoingFields809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FullFamily809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.RetainedRepair809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FieldTransport809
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
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
open KnotHolonomy.FullContracts20261013.ASDAdjoint


open SourceActualIncomingMetricDeck001 SourceActualIncomingBallCover001



theorem native949_regular_closure {M:Type*} (D:Set M) (U:Set E4) (op:IsOpen U)
 (f:E4→M) (axis:∀z∈U,f z∈D ↔ z 2=0 ∧ z 3=0) :
 U⊆closure {z:E4|z∈U ∧ f z∉D} := by
 have hset:U∩{z:E4|KnotHolonomy.FullContracts20261013.ASDGeometry.normalProjection z≠0}={z:E4|z∈U ∧ f z∉D} := by
  ext z
  by_cases hz:z∈U
  · simp only [mem_inter_iff,mem_ofPred_eq,hz,true_and]
    rw [axis z hz]
    exact not_congr (GG13.normalProjection_eq_zero_iff z)
  · simp only [mem_inter_iff,mem_ofPred_eq,hz,false_and]
 rw [←hset]
 exact Geometry.GG02.Reentry981.retained950_normal_complement_dense.open_subset_closure_inter op

theorem incoming949_original_regular_dense (hn:0<n) (center:incomingCapBall) :
 (incoming949Chart x d n S hn center).domain ⊆
 closure {z:E4|z∈(incoming949Chart x d n S hn center).domain ∧
 (incoming949Chart x d n S hn center).projection z∉actualTwoCapDivisor x d S.completion} :=
 native949_regular_closure _ _ (incoming949Chart x d n S hn center).domain_open _
  (incoming949_original_axis x d n S hn center)

theorem retained949_original_regular_dense (hn:0<n) (p:Completion.Surface d.disk)
 (b:Geometry.GG06.Rescue809.retained949Domain x d n S p) :
 (Geometry.GG06.Rescue809.retained949Chart x d n hn S p b).domain ⊆
 closure {z:E4|z∈(Geometry.GG06.Rescue809.retained949Chart x d n hn S p b).domain ∧
 (Geometry.GG06.Rescue809.retained949Chart x d n hn S p b).projection z∉actualTwoCapDivisor x d S.completion} :=
 native949_regular_closure _ _ (Geometry.GG06.Rescue809.retained949Chart x d n hn S p b).domain_open _
  (fun z hz=>Geometry.GG06.Rescue809.registry809_axis x d n hn S p b ⟨z,hz⟩)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FieldTransport809
