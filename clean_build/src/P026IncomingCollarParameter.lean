import P026MixedIncomingIncidence
import P026MixedIncomingOperators
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026IncomingCollarParameter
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




open SourceActualIncomingRadialProjection001
open Geometry.P012IncomingFrame
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "P" => Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d

theorem parameter_exists_of_band (q : incomingComplementOpen)
    (hq : q.val ∈ actualIncomingCapBand x d) :
    ∃ r : P, incomingAttachmentComplementPoint x d r = q := by
  obtain ⟨b,hb⟩ := hq
  have hr : b.1 ∉ range unknotRepresentative := by
    intro h
    apply q.property
    rw [← hb]
    exact (incomingCapPoint_divisor_iff (capAttachmentWidth x d) (capAttachmentWidth_pos x d) b).mpr h
  refine ⟨(⟨b.1,hr⟩,b.2),?_⟩
  apply Subtype.ext
  exact hb

theorem posting_injective : Injective (incomingAttachmentComplementPoint x d) := by
  intro a b h
  have e : (a.1.val,a.2) = (b.1.val,b.2) :=
    (incomingAttachmentCapPoint_isOpenEmbedding x d).injective (congrArg Subtype.val h)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst e
  · have he := congrArg (fun p : UnitS3 × capAttachmentTimeOpen x d => p.2) e
    exact he

/-- Any genuine smooth cap lift in the actual attachment band has a
smooth ORIGINAL product-collar parameter on the same open domain. -/
theorem smooth_parameter (U : Set E4) (oU : IsOpen U) (Q : E4 → incomingComplementOpen)
    (hQ : ContMDiffOn (𝓡 4) (𝓡 4) ∞ Q U) (z : E4) (hz : z ∈ U)
    (hband : ∀ u ∈ U, (Q u).val ∈ actualIncomingCapBand x d) :
    ∃ R : E4 → P, ContMDiffOn (𝓡 4) Ip ∞ R U ∧
      ∀ u ∈ U, incomingAttachmentComplementPoint x d (R u) = Q u := by
  let bz : actualIncomingCapBand x d := ⟨(Q z).val,hband z hz⟩
  let J := (openInclusionPartialDiffeomorph (𝓡 4) (actualIncomingCapBand x d) bz).symm
  let R : E4 → P := fun u =>
    (incomingRadialProjection (Q u), (incomingCapBandInverse x d (J (Q u).val)).2)
  have jsource (u : E4) (hu : u ∈ U) : (Q u).val ∈ J.source := by
    change (Q u).val ∈ (openInclusionPartialDiffeomorph (𝓡 4) (actualIncomingCapBand x d) bz).target
    rw [openInclusionPartialDiffeomorph_target]
    exact hband u hu
  have rread (u : E4) (hu : u ∈ U) (r : P)
      (hr : incomingAttachmentComplementPoint x d r = Q u) : R u = r := by
    have hj : (J (Q u).val).val = (Q u).val :=
      (openInclusionPartialDiffeomorph (𝓡 4) (actualIncomingCapBand x d) bz).right_inv (jsource u hu)
    have hi := incomingCapBandInverse_readback x d (J (Q u).val) (r.1.val,r.2)
      ((congrArg Subtype.val hr).trans hj.symm)
    apply Prod.ext
    · change incomingRadialProjection (Q u) = r.1
      rw [← hr,incomingRadialProjection_attachment]
    · change (incomingCapBandInverse x d (J (Q u).val)).2 = r.2
      have hh := congrArg (fun b : UnitS3 × capAttachmentTimeOpen x d => b.2) hi
      exact hh
  refine ⟨R,?_,?_⟩
  · intro u hu
    have hQu := hQ.contMDiffAt (oU.mem_nhds hu)
    have hQv := (contMDiff_subtype_val (U := incomingComplementOpen)).contMDiffAt.comp u hQu
    have hJ := (J.contMDiffOn_toFun.contMDiffAt (J.open_source.mem_nhds (jsource u hu))).comp u hQv
    have hclock := ((incomingCapBandInverse_smooth x d).contMDiffAt.comp u hJ).snd
    exact ((incomingRadialProjection_smooth.contMDiffAt.comp u hQu).prodMk hclock).contMDiffWithinAt
  · intro u hu
    obtain ⟨r,hr⟩ := parameter_exists_of_band x d (Q u) (hband u hu)
    rw [rread u hu r hr]
    exact hr

theorem posting_deep (v : P) :
    1 < actualAttachedTime d.disk
      (incomingWholePuncturedRetainedPosting x d n S.completion v).val := by
  rw [← originalLift_posting x d S]
  exact SourceActualIncomingPhysicalSeam001.actualIncomingCollarOriginalPoint_deep x d n S.completion _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026IncomingCollarParameter
