import Selected1029RetainedTensor
import Gauge1097VolumeV3

noncomputable section
set_option autoImplicit false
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


open Geometry.GG02.Reentry986

/-- The literal selected retained deck branch transports the restricted
Euclidean volume exactly, on the same native E4 as the Gram density. -/
theorem selected1103_retained_cp1196_deck_restrict_volume
    (hn : 0 < n) (hS : S.GeometryConditions)
    (D : GG07Data x d n S hn) (i : Fin D.charts.finite.size)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩))) :
    let C := D.charts.chart i
    ∀ (k : ZMod C.order) (T : Set E4), MeasurableSet T →
      Measure.map (C.deck k) ((volume : Measure E4).restrict T) =
        (volume : Measure E4).restrict (C.deck k '' T) := by
  intro C
  let P : Registry809.Native949ChartData (ActualTwoCapAttachment x d S.completion) → Prop :=
    fun K => ∀ k : ZMod K.order, ∃ E : E4 ≃L[ℝ] E4,
      K.deck k = (fun v : E4 => E v) ∧ MeasurePreserving E (volume : Measure E4) volume
  have ci : C = retained809NormalizedChart x d n S hn D.charts.beta p bp :=
    (selected1029_retained_full_tensor x d n S hn hS D i p bp hi).1
  have pc : P (retained809NormalizedChart x d n S hn D.charts.beta p bp) := by
    intro k
    let r := (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm
    let E := (r.trans (retained949Deck n k)).trans r.symm
    have hed : E.toLinearMap.det = 1 := by
      change (r.symm.toLinearMap.comp ((retained949Deck n k).toLinearMap.comp r.toLinearMap)).det = 1
      exact (LinearMap.det_conj (retained949Deck n k).toLinearMap r.symm.toLinearEquiv).trans
        (retained986_deck_det n k)
    have hAbs : |E.toLinearMap.det| = 1 := by rw [hed, abs_one]
    have hne : E.toLinearMap.det ≠ 0 := by rw [hed]; exact one_ne_zero
    have eq := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E4) hne
    have cf : (E : E4 → E4) = (E.toLinearMap : E4 → E4) := by funext y; rfl
    refine ⟨E,rfl,⟨E.continuous.measurable,?_⟩⟩
    rw [cf]
    simpa only [abs_inv,hAbs,inv_one,ENNReal.ofReal_one,one_smul] using eq
  have pa : P C := Eq.mpr (congrArg P ci) pc
  intro k T mT
  obtain ⟨E,he,hpres⟩ := pa k
  rw [he]
  change Measure.map E ((volume : Measure E4).restrict T) = volume.restrict (E '' T)
  have mImg : MeasurableSet (E '' T : Set E4) :=
    E.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr mT
  have pre : E ⁻¹' (E '' T) = T := by
    ext y
    constructor
    · rintro ⟨u,hu,ey⟩
      exact (E.injective ey) ▸ hu
    · exact fun hy => ⟨y, hy, rfl⟩
  have restricted : (Measure.map E (volume : Measure E4)).restrict (E '' T) =
      Measure.map E ((volume : Measure E4).restrict (E ⁻¹' (E '' T))) :=
    Measure.restrict_map hpres.measurable mImg
  rw [hpres.map_eq, pre] at restricted
  exact restricted.symm

#print axioms selected1103_retained_cp1196_deck_restrict_volume
end KnotHolonomy.ContractRevision20261117.SourceForward0306
