import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualCapBandDiffeomorphs
import P026MixedIncomingData
import P026MixedIncomingOperators
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingParameter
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



open P026MixedIncomingData GG08Reentry1035
open SourceActualIncomingRadialProjection001
open Geometry.P012IncomingFrame
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {center : incomingCapBall}
  (A : FixedArrow x d n S hn β p bp center)
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "P" => Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d

def regularParameter (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) : P :=
  p012IncomingRegularParameter x d n (A.regularPair u hu hr).seam (A.regularPair u hu hr).regular

theorem regularParameter_cap (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    incomingAttachmentComplementPoint x d (regularParameter A u hu hr) = A.capPoint u hu hr :=
  (p012IncomingRegularParameter_cap x d (A.regularPair u hu hr).seam (A.regularPair u hu hr).regular).trans
    (A.regularPair_cap u hu hr (A.regularPair u hu hr))

theorem regularParameter_base (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    incomingWholePuncturedRetainedPosting x d n S.completion (regularParameter A u hu hr) =
      coverPoint n (S.atlas.charts p).chart (A.sourcePoint u hu hr) := by
  let r := A.regularPair u hu hr
  have es : r.source = A.sourcePoint u hu hr := Subtype.ext r.source_value
  exact r.base_eq.trans (congrArg (coverPoint n (S.atlas.charts p).chart) es)

theorem capPoint_band (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    (A.capPoint u hu hr).val ∈ actualIncomingCapBand x d := by
  let r := regularParameter A u hu hr
  exact ⟨(r.1.val,r.2),congrArg Subtype.val (regularParameter_cap A u hu hr)⟩

theorem regularParameter_time (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    1 < actualAttachedTime d.disk (coverPoint n (S.atlas.charts p).chart (A.sourcePoint u hu hr)).val := by
  rw [← regularParameter_base A u hu hr, ← originalLift_posting x d S]
  exact SourceActualIncomingPhysicalSeam001.actualIncomingCollarOriginalPoint_deep x d n S.completion _

/-- A genuine smooth original collar parameter on a neighborhood of every
regular source point of the fixed mixed arrow, with literal cap and bundle readings. -/
theorem local_parameter_exists (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet) :
    ∃ (U : Set E4) (R : E4 → P), IsOpen U ∧ z ∈ U ∧ U ⊆ A.base.source ∧
      U ⊆ A.regularSet ∧ ContMDiffOn (𝓡 4) Ip ∞ R U ∧
      (∀ u ∈ U, ∀ hu : u ∈ A.base.source, ∀ hreg : u ∈ A.regularSet,
        incomingAttachmentComplementPoint x d (R u) = A.capPoint u hu hreg) ∧
      (∀ u ∈ U, ∀ hu : u ∈ A.base.source, ∀ hreg : u ∈ A.regularSet,
        incomingWholePuncturedRetainedPosting x d n S.completion (R u) =
          coverPoint n (S.atlas.charts p).chart (A.sourcePoint u hu hreg)) := by
  obtain ⟨b,hb⟩ := incoming1035_regular_source center (A.base z)
    (A.target (A.base.map_source hz)) (A.capPoint z hz hr).property
  let Q := incoming1035RegularParameter center b
  have nearP : ∀ᶠ u in 𝓝 z, u ∈ A.base.source := A.base.open_source.mem_nhds hz
  have nearR : ∀ᶠ u in 𝓝 z, u ∈ A.regularSet :=
    (isOpen_ne.preimage (normalProjection.continuous.comp A.gauge.symm.continuous)).mem_nhds hr
  have nearQ : ∀ᶠ u in 𝓝 z, A.base u ∈ Q.source :=
    (A.base.continuousAt hz).preimage_mem_nhds (Q.open_source.mem_nhds hb)
  obtain ⟨U,sub,oU,zU⟩ := mem_nhds_iff.mp (nearP.and (nearR.and nearQ))
  let bz : actualIncomingCapBand x d := ⟨(A.capPoint z hz hr).val,capPoint_band A z hz hr⟩
  let J := (openInclusionPartialDiffeomorph (𝓡 4) (actualIncomingCapBand x d) bz).symm
  let R : E4 → P := fun u =>
    (incomingRadialProjection (Q (A.base u)), (incomingCapBandInverse x d (J (Q (A.base u)).val)).2)
  have qread (u : E4) (hu : u ∈ U) :
      Q (A.base u) = A.capPoint u (sub hu).1 (sub hu).2.1 := by
    apply Subtype.ext
    exact (incoming1035_parameter_slots center b (A.base u) (sub hu).2.2).1
  have jsource (u : E4) (hu : u ∈ U) : (Q (A.base u)).val ∈ J.source := by
    change (Q (A.base u)).val ∈
      (openInclusionPartialDiffeomorph (𝓡 4) (actualIncomingCapBand x d) bz).target
    rw [openInclusionPartialDiffeomorph_target, qread u hu]
    exact capPoint_band A u (sub hu).1 (sub hu).2.1
  have rread (u : E4) (hu : u ∈ U) : R u = regularParameter A u (sub hu).1 (sub hu).2.1 := by
    let r := regularParameter A u (sub hu).1 (sub hu).2.1
    have hc : incomingAttachmentComplementPoint x d r = Q (A.base u) :=
      (regularParameter_cap A u (sub hu).1 (sub hu).2.1).trans (qread u hu).symm
    have hj : (J (Q (A.base u)).val).val = (Q (A.base u)).val :=
      (openInclusionPartialDiffeomorph (𝓡 4) (actualIncomingCapBand x d) bz).right_inv (jsource u hu)
    have hi := incomingCapBandInverse_readback x d (J (Q (A.base u)).val) (r.1.val,r.2)
      ((congrArg Subtype.val hc).trans hj.symm)
    apply Prod.ext
    · change incomingRadialProjection (Q (A.base u)) = r.1
      rw [← hc, incomingRadialProjection_attachment]
    · change (incomingCapBandInverse x d (J (Q (A.base u)).val)).2 = r.2
      have hh := congrArg (fun b : UnitS3 × capAttachmentTimeOpen x d => b.2) hi
      exact hh
  have smooth : ContMDiffOn (𝓡 4) Ip ∞ R U := by
    intro u hu
    have hQ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun y => Q (A.base y)) u :=
      (Q.contMDiffOn_toFun.contMDiffAt (Q.open_source.mem_nhds (sub hu).2.2)).comp u
        ((A.smooth.contDiffAt (A.base.open_source.mem_nhds (sub hu).1)).contMDiffAt)
    have hQv := (contMDiff_subtype_val (U := incomingComplementOpen)).contMDiffAt.comp u hQ
    have hJ := (J.contMDiffOn_toFun.contMDiffAt (J.open_source.mem_nhds (jsource u hu))).comp u hQv
    have hclock := ((incomingCapBandInverse_smooth x d).contMDiffAt.comp u hJ).snd
    exact ((incomingRadialProjection_smooth.contMDiffAt.comp u hQ).prodMk hclock).contMDiffWithinAt
  refine ⟨U,R,oU,zU,fun _ hu => (sub hu).1,fun _ hu => (sub hu).2.1,smooth,?_,?_⟩
  · intro u hu hsrc hreg
    rw [rread u hu]
    exact regularParameter_cap A u hsrc hreg
  · intro u hu hsrc hreg
    rw [rread u hu]
    exact regularParameter_base A u hsrc hreg

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingParameter
