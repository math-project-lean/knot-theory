import P026FullArrow
import P026MixedOutgoingOrdinaryIncidence

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingOrdinary
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Window812
open GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000

open GG02.Reentry1002 GG02.Reentry1007 GG02.Outgoing809 GG02.OriginalWeight809
open GG02.Reentry1008 GG02.Reentry995 P012Original

open P026Ordinary GG06.Reentry981 GG02.Reentry1012 Filter

open P026MixedOutgoingOrdinaryIncidence

abbrev FixedArrow (hn : 0 < n) (β : ℝ) (center : actual962FullPiece x d n)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) :=
  P026FullBundle.Arrow x d n S hn β (.inl center) (.inr (.inr (.inr ⟨q,a⟩)))

namespace FixedArrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {center : actual962FullPiece x d n}
  {q : capAttachmentOriginalPiece x d S.completion}
  {a : (retained949RegularChart x d n S q).domain}
  (A : FixedArrow x d n S hn β center q a)

abbrev capGauge (_A : FixedArrow x d n S hn β center q a) : E4 ≃L[ℝ] E4 :=
  retained950NativeGauge (actual950OutgoingWeight x d n hn center (outgoing809SignData x d n S hn center).center)

def capPoint (u : E4) : CapFilledCarrier x d n := actual962Chart x d n hn center (A.capGauge.symm u)

def point (u : E4) : Complement S.completion := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact ordinaryPoint x d S q a (A.base u)

theorem point_smoothAt (u : E4) (hu : u ∈ A.base.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ A.point u := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact (ordinaryPoint_contMDiffAt x d S β q a (A.base u)
    (A.target (A.base.map_source hu))).comp u
      ((A.smooth.contDiffAt (A.base.open_source.mem_nhds hu)).contMDiffAt)

theorem capPoint_continuousAt (u : E4) (hu : u ∈ A.base.source) :
    ContinuousAt A.capPoint u := by
  have hj := GG08Reentry1031.raw1031_source x d n S hn center (A.capGauge.symm u) (A.source hu).1
  exact ((actual962Chart x d n hn center).continuousAt hj).comp A.capGauge.symm.continuous.continuousAt

theorem seam_exists (u : E4) (hu : u ∈ A.base.source) :
    ∃ b : regularInterior x d n,
      b.val.val.2 = A.capPoint u ∧
      (actualGG24FromRegularSeam x d n S.completion b).val.2.val = A.point u := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact ordinary_cap_regular_pair x d n S hn β center q a u (A.base u) (A.source hu)
    (A.target (A.base.map_source hu)) (A.projection u hu).symm

def seam (u : E4) (hu : u ∈ A.base.source) : regularInterior x d n :=
  (A.seam_exists u hu).choose

theorem seam_cap (u : E4) (hu : u ∈ A.base.source) : (A.seam u hu).val.val.2 = A.capPoint u :=
  (A.seam_exists u hu).choose_spec.1

theorem seam_point (u : E4) (hu : u ∈ A.base.source) :
    (actualGG24FromRegularSeam x d n S.completion (A.seam u hu)).val.2.val = A.point u :=
  (A.seam_exists u hu).choose_spec.2

def seamReader (z : E4) (hz : z ∈ A.base.source) (u : E4) : regularInterior x d n := by
  classical
  exact if hu : u ∈ A.base.source then A.seam u hu else A.seam z hz

theorem seamReader_on (z : E4) (hz : z ∈ A.base.source) (u : E4) (hu : u ∈ A.base.source) :
    A.seamReader z hz u = A.seam u hu := by
  simp only [seamReader, dite_eq_left hu]

theorem seamReader_continuousAt (z : E4) (hz : z ∈ A.base.source) (u : E4) (hu : u ∈ A.base.source) :
    ContinuousAt (A.seamReader z hz) u := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  apply (outgoing792_fullSeam_capComponent_openEmbedding x d n).isEmbedding.isInducing.continuousAt_iff.mpr
  have near : (fun y => (A.seamReader z hz y).val.val.2) =ᶠ[𝓝 u] A.capPoint := by
    filter_upwards [A.base.open_source.mem_nhds hu] with y hy
    rw [A.seamReader_on z hz y hy, A.seam_cap y hy]
  exact (A.capPoint_continuousAt u hu).congr_of_eventuallyEq near

def reader (z : E4) (hz : z ∈ A.base.source) : E4 → ActualPulledEndCover x d S :=
  fun u => actualGG24FromRegularSeam x d n S.completion (A.seamReader z hz u)

theorem reader_on (z : E4) (hz : z ∈ A.base.source) (u : E4) (hu : u ∈ A.base.source) :
    A.reader z hz u = actualGG24FromRegularSeam x d n S.completion (A.seam u hu) := by
  change actualGG24FromRegularSeam x d n S.completion (A.seamReader z hz u) = _
  rw [A.seamReader_on z hz u hu]

theorem reader_continuousAt (z : E4) (hz : z ∈ A.base.source) (u : E4) (hu : u ∈ A.base.source) :
    ContinuousAt (A.reader z hz) u :=
  (actualGG24FromRegularSeam_cont x d n S.completion).continuousAt.comp (A.seamReader_continuousAt z hz u hu)

theorem reader_point_germ (z : E4) (hz : z ∈ A.base.source) (u : E4) (hu : u ∈ A.base.source) :
    (fun y => (A.reader z hz y).val.2.val) =ᶠ[𝓝 u] A.point := by
  filter_upwards [A.base.open_source.mem_nhds hu] with y hy
  rw [A.reader_on z hz y hy, A.seam_point y hy]

theorem reader_point_smoothAt (z : E4) (hz : z ∈ A.base.source) (u : E4) (hu : u ∈ A.base.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun y => (A.reader z hz y).val.2.val) u := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact (A.point_smoothAt u hu).congr_of_eventuallyEq (A.reader_point_germ z hz u hu)

theorem reader_deep (z : E4) (hz : z ∈ A.base.source) (u : E4) :
    1 < actualAttachedTime d.disk (A.reader z hz u).val.2.val.val :=
  regular_seam_strict_end x d n S (A.seamReader z hz u)

end FixedArrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingOrdinary
