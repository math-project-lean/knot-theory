import P026IncomingGlobalParallel
import P026FullArrow

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096


namespace P026IncomingOrdinary
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open Geometry.GG02.Incoming809
open P026Ordinary P026IncomingCollarParameter P026MixedIncomingIncidence
open GG08Reentry1035 SourceActualIncomingRadialProjection001 Filter

structure FixedArrow (hn : 0 < n) (β : ℝ) (center : incomingCapBall)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) where
  base : OpenPartialHomeomorph E4 E4
  smooth : ContDiffOn ℝ ∞ base base.source
  smooth_inverse : ContDiffOn ℝ ∞ base.symm base.target
  source : base.source ⊆ (incoming949Chart x d n S hn center).domain
  target : base.target ⊆ (retained809OrdinaryNormalizedChart x d n S β q a).domain
  projection : ∀ u ∈ base.source,
    (retained809OrdinaryNormalizedChart x d n S β q a).projection (base u) =
      (incoming949Chart x d n S hn center).projection u

namespace FixedArrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {center : incomingCapBall}
  {q : capAttachmentOriginalPiece x d S.completion}
  {a : (retained949RegularChart x d n S q).domain}
  (A : FixedArrow x d n S hn β center q a)

/-- The literal ordinary physical point at the target of the fixed arrow. -/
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

theorem not_divisor (u : E4) (hu : u ∈ A.base.source) :
    (incoming949Chart x d n S hn center).projection u ∉ actualTwoCapDivisor x d S.completion := by
  rw [← A.projection u hu]
  let z := (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm (A.base u)
  change (retained949RegularChart x d n S q).projection z ∉ _
  exact retained949_regular_target x d n S q
    ((retained949RegularCoordinate x d n S q).map_source (A.target (A.base.map_source hu)).1)

def capPoint (u : E4) (hu : u ∈ A.base.source) : incomingComplementOpen :=
  ⟨incoming863InverseChart center u,
    incoming1035_regular_native_point x d n S hn center u (A.source hu) (A.not_divisor u hu)⟩

theorem capPoint_value (u : E4) (hu : u ∈ A.base.source) :
    (A.capPoint u hu).val.val = u := (incoming949_chart_exact center).2.2 u (A.source hu)

theorem point_incidence (u : E4) (hu : u ∈ A.base.source) :
    ∃ r : capAttachmentOriginalPiece x d S.completion,
      r.val = (A.point u).val ∧
      rightInclusion (actualTwoCapOverlap x d S.completion) r =
        (incoming949Chart x d n S hn center).projection u ∧
      rightInclusion (actualTwoCapOverlap x d S.completion) r ∈
        Geometry.GG02.G5R812.actual950RetainedBetaImage x d S.completion β := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have ht := A.target (A.base.map_source hu)
  obtain ⟨_, r, hr, hπ⟩ := retained949_ordinary_parameter_readback x d n S q
    ((retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm (A.base u)) ht.1
  have hp : (retained809OrdinaryNormalizedChart x d n S β q a).projection (A.base u) =
      rightInclusion (actualTwoCapOverlap x d S.completion) r := hπ
  refine ⟨r, ?_, hp.symm.trans (A.projection u hu), ?_⟩
  · exact hr.symm.trans (ordinaryPoint_val x d S β q a (A.base u) ht).symm
  · exact hp ▸ ht.2.1

theorem parameter_exists (u : E4) (hu : u ∈ A.base.source) :
    ∃ r : Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d,
      incomingAttachmentComplementPoint x d r = A.capPoint u hu ∧
      Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion r = A.point u := by
  obtain ⟨p,hp,hπ,inside⟩ := A.point_incidence u hu
  have same : Geometry.GP942.Rescue809.incomingInclusion x d S.completion
      (incomingNativeBallMap n (A.capPoint u hu).val) =
      rightInclusion (actualTwoCapOverlap x d S.completion) p := hπ.symm
  obtain ⟨r,hr,hv,_⟩ := incoming_incidence_parameter x d n S β (A.capPoint u hu) p inside same
  exact ⟨r, hr, Subtype.ext (hv.trans hp)⟩

theorem point_in_end (u : E4) (hu : u ∈ A.base.source) :
    (A.point u).val ∈ actualEndOpen S.completion false := by
  obtain ⟨r,_,hr⟩ := A.parameter_exists u hu
  rw [← hr]
  exact Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem x d n S.completion r

theorem parameter_cap_eq (b : incomingComplementOpen) (u : E4) (hu : u ∈ A.base.source)
    (hq : u ∈ (incoming1035RegularParameter center b).source) :
    incoming1035RegularParameter center b u = A.capPoint u hu := by
  apply Subtype.ext
  exact (incoming1035_parameter_slots center b u hq).1

/-- Actual collar parameters exist smoothly around every point of the whole
incoming/ordinary arrow; all its points are regular by the original ordinary chart. -/
theorem local_parameter_exists (z : E4) (hz : z ∈ A.base.source) :
    ∃ (U : Set E4) (R : E4 → Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d),
      IsOpen U ∧ z ∈ U ∧ ∃ hU : U ⊆ A.base.source,
      ContMDiffOn (𝓡 4) ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ R U ∧
      ∀ u (hu : u ∈ U),
        incomingAttachmentComplementPoint x d (R u) = A.capPoint u (hU hu) ∧
        Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion (R u) = A.point u := by
  classical
  obtain ⟨b,hb⟩ := incoming1035_regular_source center z (A.source hz) (A.capPoint z hz).property
  let Q := incoming1035RegularParameter center b
  let U := A.base.source ∩ Q.source
  have oU : IsOpen U := A.base.open_source.inter Q.open_source
  have zU : z ∈ U := ⟨hz,hb⟩
  have hQ : ContMDiffOn (𝓡 4) (𝓡 4) ∞ Q U := Q.contMDiffOn_toFun.mono inter_subset_right
  have hband : ∀ u ∈ U, (Q u).val ∈ actualIncomingCapBand x d := by
    intro u hu
    obtain ⟨r,hcap,_⟩ := A.parameter_exists u hu.1
    rw [A.parameter_cap_eq b u hu.1 hu.2, ← hcap]
    exact ⟨(r.1.val,r.2),rfl⟩
  obtain ⟨R,hR,hcap⟩ := smooth_parameter x d U oU Q hQ z zU hband
  refine ⟨U,R,oU,zU,inter_subset_left,hR,?_⟩
  intro u hu
  have hr := (hcap u hu).trans (A.parameter_cap_eq b u hu.1 hu.2)
  refine ⟨hr,?_⟩
  obtain ⟨r,hs,hp⟩ := A.parameter_exists u hu.1
  have he : R u = r := posting_injective x d (hr.trans hs.symm)
  exact he ▸ hp

end FixedArrow
end P026IncomingOrdinary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
