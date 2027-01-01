import P026GG28OrdinaryPair

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingOrdinaryIncidence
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

/-- Direct actual cap/ordinary incidence. No retained tubular chart is used;
the original gluing equality itself supplies the physical regular seam. -/
theorem ordinary_cap_regular_pair (hn : 0 < n) (β : ℝ)
    (q : actual962FullPiece x d n)
    (p : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S p).domain)
    (z w : E4)
    (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain)
    (hw : w ∈ (retained809OrdinaryNormalizedChart x d n S β p a).domain)
    (same : (outgoing809NormalizedChart x d n S hn q).projection z =
      (retained809OrdinaryNormalizedChart x d n S β p a).projection w) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    let gb := retained950NativeGauge
      (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)
    ∃ b : regularInterior x d n,
      b.val.val.2 = actual962Chart x d n hn q (gb.symm z) ∧
      (actualGG24FromRegularSeam x d n S.completion b).val.2.val = ordinaryPoint x d S p a w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro gb
  let ga := retained950NativeGauge (retained809OrdinaryWeight x d n S p a.val)
  obtain ⟨hs, qa, pa, πa⟩ := retained949_ordinary_parameter_readback x d n S p (ga.symm w) hw.1
  let v := actual962Chart x d n hn q (gb.symm z)
  have hd : gb.symm z ∈ (actual966ChartAt x d n S hn q).domain := hz.1
  have source := actual950_family_domain x d n S hn q (gb.symm z) hd
  let c : capAttachmentBall x d := ⟨(capBranchedProjection x d n v).val, source.2⟩
  have cap : (outgoing809NormalizedChart x d n S hn q).projection z =
      Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c := by
    change (actual966ChartAt x d n S hn q).projection (gb.symm z) = _
    rw [actual950_family_projection]
    change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
      (actual962PiecePoint x d n q v) = _
    apply congrArg _
    exact Subtype.ext (actual962_piece_point_val x d n q source.2)
  have crossing : Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c =
      rightInclusion (actualTwoCapOverlap x d S.completion) qa :=
    cap.symm.trans (same.trans πa)
  obtain ⟨b, hc, hb, _lo, _hi⟩ := actual950_outgoing_cross_parameter x d S.completion c qa crossing
  have cv : (capBranchedProjection x d n v).val = (capAttachmentCapPoint x d b).val :=
    congrArg Subtype.val hc
  have ov : (ordinaryPoint x d S p a w).val = originalCollarAmbient x d S.completion true b := by
    rw [ordinaryPoint_val x d S β p a w hw]
    exact pa.trans (congrArg Subtype.val hb)
  let t : ActualOutgoingFilledSeam x d n := ⟨(b, v), cv⟩
  have reg : b.1 ∉ range d.representative := by
    intro knot
    have branch : t.val.2 ∈ range (capBranchInclusion x d n) :=
      (capBranchedProjection_divisor_iff x d n _).mp (by
        rw [t.property]
        exact (collarKnot_divisor x d _).mpr knot)
    have old := (actualOutgoingFilledOriginal_axis_iff x d S.completion n t).mpr branch
    change originalCollarAmbient x d S.completion true b ∈ range (Completion.surfaceMap d.disk) at old
    rw [← ov] at old
    exact (ordinaryPoint x d S p a w).property old
  refine ⟨⟨t, reg⟩, rfl, ?_⟩
  apply Subtype.ext
  exact ov.symm

/-- The physical original point is in the actual strict outgoing end, as a
consequence of gluing, rather than an additional input. -/
theorem regular_seam_strict_end (b : regularInterior x d n) :
    1 < actualAttachedTime d.disk
      (actualGG24FromRegularSeam x d n S.completion b).val.2.val.val := by
  change 1 < actualAttachedTime d.disk
    (openEndMap (d := d.disk) true (b.val.val.1.1,capAttachmentShift x d b.val.val.1.2))
  rw [actualAttachedTime_openEnd_all]
  change 1 < 2 + b.val.val.1.2.val
  linarith [b.val.val.1.2.property.1]

#print axioms ordinary_cap_regular_pair
#print axioms regular_seam_strict_end
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingOrdinaryIncidence
