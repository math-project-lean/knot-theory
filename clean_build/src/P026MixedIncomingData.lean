import P026GG28RetainedGlobal
import P026MixedIncomingBase
import P026GG28MixedPhysicalIncoming
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingData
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

open P026MixedIncomingBase P026GG28ArrowLocality P026GG28IncomingDeck
open ASDCharacteristicNumbers Filter
open Geometry.GG02.Incoming809

open P026GG28RetainedGlobal GG08Reentry1035
open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth

structure FixedArrow (hn : 0 < n) (β : ℝ) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (center : incomingCapBall) where
  base : OpenPartialHomeomorph E4 E4
  smooth : ContDiffOn ℝ ∞ base base.source
  source : base.source ⊆ (retained809NormalizedChart x d n S hn β p bp).domain
  target : base.target ⊆ (incoming949Chart x d n S hn center).domain
  projection : ∀ u ∈ base.source,
    (incoming949Chart x d n S hn center).projection (base u) =
      (retained809NormalizedChart x d n S hn β p bp).projection u

namespace FixedArrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {center : incomingCapBall}
  (A : FixedArrow x d n S hn β p bp center)

abbrev gauge (_A : FixedArrow x d n S hn β p bp center) : E4 ≃L[ℝ] E4 := retained950NativeGauge (retained984Weight x d n S p bp.val)

def regularSet : Set E4 := {u | normalProjection (A.gauge.symm u) ≠ 0}

theorem regularSet_dense : Dense A.regularSet :=
  Geometry.GG02.Reentry981.retained950_normal_complement_dense.preimage
    A.gauge.symm.toHomeomorph.isOpenMap

theorem regular_not_divisor (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    (retained809NormalizedChart x d n S hn β p bp).projection u ∉
      actualTwoCapDivisor x d S.completion := by
  intro h
  exact hr ((GG13.normalProjection_eq_zero_iff _).mpr
    ((retained996_axis x d n S hn β p bp u (A.source hu)).mp h))

def sourcePoint (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    OffAxisSource n (S.atlas.charts p).chart :=
  ⟨A.gauge.symm u, by
    obtain ⟨hz, _hπ, _inside, _gauge⟩ := retained996_readback x d n S hn β p bp u (A.source hu)
    rw [GG13.actualOffAxisSource_eq]
    exact ⟨hz.1, hr⟩⟩

theorem sourcePoint_value (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    (A.sourcePoint u hu hr).val = A.gauge.symm u := rfl

def capPoint (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) : incomingComplementOpen :=
  ⟨incoming863InverseChart center (A.base u),
    incoming1035_regular_native_point x d n S hn center (A.base u) (A.target (A.base.map_source hu))
      (by rw [A.projection u hu]; exact A.regular_not_divisor u hu hr)⟩

theorem capPoint_value (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    (A.capPoint u hu hr).val.val = A.base u :=
  (incoming949_chart_exact center).2.2 (A.base u) (A.target (A.base.map_source hu))

/-- Actual incidence recovers the original collar parameter, including its
unchanged beta bound, from the fixed arrow projection. -/
theorem parameter_exists (u : E4) (hu : u ∈ A.base.source) :
    ∃ b : UnitS3 × capAttachmentTimeOpen x d,
      incomingNativeBallMap n (incoming863InverseChart center (A.base u)) =
        incomingAttachmentCapPoint x d b ∧
      uniformizingMap S.completion n (S.atlas.charts p).chart (A.gauge.symm u) =
        originalCollarAmbient x d S.completion false b ∧ b.2.val < β := by
  obtain ⟨hz, hπ, inside, _gauge⟩ := retained996_readback x d n S hn β p bp u (A.source hu)
  let c := incomingNativeBallMap n (incoming863InverseChart center (A.base u))
  let r : capAttachmentOriginalPiece x d S.completion :=
    ⟨uniformizingMap S.completion n (S.atlas.charts p).chart (A.gauge.symm u), hz.2⟩
  have same : Geometry.GP942.Rescue809.incomingInclusion x d S.completion c =
      rightInclusion (actualTwoCapOverlap x d S.completion) r := (A.projection u hu).trans hπ
  obtain ⟨b, hc, hb, below⟩ := actual950_incoming_cross_below_beta x d S.completion β c r inside same
  exact ⟨b, hc, congrArg Subtype.val hb, below⟩

structure RegularPair (u : E4) where
  source : OffAxisSource n (S.atlas.charts p).chart
  seam : IncomingNativeFilledSeam x d n
  regular : seam.val.2 ≠ 0
  source_value : source.val = A.gauge.symm u
  target_value : incoming773LiftPoint x d n seam = incoming863InverseChart center (A.base u)
  base_eq : p012IncomingPhysicalPoint x d S seam regular = coverPoint n (S.atlas.charts p).chart source

theorem regularPair_exists (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    Nonempty (A.RegularPair u) := by
  obtain ⟨b, hc, hb, _below⟩ := A.parameter_exists u hu
  have hw : incoming863InverseChart center (A.base u) ∈ range (incoming773LiftPoint x d n) := by
    rw [incoming800LiftPoint_range]
    exact ⟨b, hc.symm⟩
  obtain ⟨s, hs⟩ := hw
  have reg : s.val.2 ≠ 0 := by
    intro h
    have hi := (incoming815_lift_divisor_iff x d n s).mpr h
    rw [hs] at hi
    exact (A.capPoint u hu hr).property hi
  refine ⟨⟨A.sourcePoint u hu hr, s, reg, rfl, hs, ?_⟩⟩
  have param : s.val.1 = b := by
    apply (incomingAttachmentCapPoint_isOpenEmbedding x d).injective
    have h := incoming773LiftPoint_projection x d n s
    rw [hs] at h
    exact h.symm.trans hc
  apply Subtype.ext
  rw [p012IncomingPhysicalPoint_post, param]
  exact hb.symm

theorem regularPair_unique (u : E4) (r t : A.RegularPair u) : r = t := by
  cases r with
  | mk zr sr rr hzr hsr her =>
    cases t with
    | mk zt st rt hzt hst het =>
      have ez : zr = zt := Subtype.ext (hzr.trans hzt.symm)
      have es : sr = st := (incoming773LiftPoint_injective x d n) (hsr.trans hst.symm)
      subst zt
      subst st
      rfl

def regularPair (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) : A.RegularPair u :=
  Classical.choice (A.regularPair_exists u hu hr)

theorem regularPair_cap (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (r : A.RegularPair u) :
    incoming773RegularLift x d n r.seam r.regular = A.capPoint u hu hr := by
  apply Subtype.ext
  exact r.target_value

theorem sourcePoint_in_end (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    (coverPoint n (S.atlas.charts p).chart (A.sourcePoint u hu hr)).val ∈
      actualEndOpen S.completion false := by
  let r := A.regularPair u hu hr
  have ez : r.source = A.sourcePoint u hu hr := Subtype.ext r.source_value
  rw [← ez, ← r.base_eq]
  exact Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem x d n S.completion _

end FixedArrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingData
