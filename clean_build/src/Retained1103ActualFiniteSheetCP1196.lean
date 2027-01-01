import Retained1103ActualSameWBranchTransportCP1196
import Retained1103ActualDeckDisjointCP1196
import Retained1103ActualSheetSaturationCP1196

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

open GG08Reentry1038



/-- Count the exact native deck order over the same retained window, using
its strict exact one-branch transport on each original native cut. -/
theorem selected1103_retained_cp1196_actual_finite_sheet
    (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩))) (z : E4)
    (hz : z ∈ (D.charts.chart i).domain)
    (regz : (D.charts.chart i).projection z ∉ actualTwoCapDivisor x d S.completion) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let C := D.charts.chart i
    let σ : Measure E4 := ((volume : Measure E4).restrict C.domain).withDensity
      (gg09_1048GramDensity (M.metric.tensor i))
    ∃ L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
        (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞,
      ∃ W : Set E4, IsOpen W ∧ z ∈ W ∧ W ⊆ L.source ∧ W ⊆ C.domain ∧
        InjOn L W ∧ InjOn C.projection W ∧
        (∀ t ∈ W, C.projection t ∉ actualTwoCapDivisor x d S.completion) ∧
        (∀ t ∈ W, (retainedOriginalComplementInclusion x d S.completion D.charts.beta (L t)).val =
          C.projection t) ∧
        Pairwise (fun k l : ZMod C.order => Disjoint (C.deck k '' W) (C.deck l '' W)) ∧
        (actualNormalizedChartGram x d n S hn g D M i).restrict (C.projection '' W) =
          Measure.map C.projection (σ.restrict W) := by
  classical
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let C := D.charts.chart i
  let : NeZero C.order := ⟨C.order_pos.ne'⟩
  let ρ := gg09_1048GramDensity (M.metric.tensor i)
  let σ : Measure E4 := ((volume : Measure E4).restrict C.domain).withDensity ρ
  obtain ⟨L,W,oW,zW,hL,hD,injL,injP,reg,post,dis⟩ :=
    selected1103_retained_cp1196_actual_deck_disjoint x d n S hn hS D i p bp hi z hz regz
  refine ⟨L,W,oW,zW,hL,hD,injL,injP,reg,post,dis,?_⟩
  have branches (T : Set E4) (mT : MeasurableSet T) (hTW : T ⊆ W) (k : ZMod C.order) :
      Measure.map C.projection (σ.restrict (C.deck k '' T)) =
        Measure.map C.projection (σ.restrict T) :=
    (selected1103_retained_cp1196_same_w_actual_branch_transport
      x d n S hn hS g D M i p bp hi W hD T mT hTW k).2
  let O := C.projection '' W
  have mO : MeasurableSet O := (C.projection_open W oW hD).measurableSet
  have hP : AEMeasurable C.projection σ :=
    (C.projection_continuous.aemeasurable C.domain_open.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hPr (B : Set E4) : AEMeasurable C.projection (σ.restrict B) :=
    hP.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have supported : σ.restrict C.domain = σ := by
    change (((volume : Measure E4).restrict C.domain).withDensity ρ).restrict C.domain = _
    rw [restrict_withDensity C.domain_open.measurableSet, Measure.restrict_restrict_of_subset (Subset.rfl)]
  have ci : C = retained809NormalizedChart x d n S hn D.charts.beta p bp :=
    (selected1029_retained_full_tensor x d n S hn hS D i p bp hi).1
  let P : Registry809.Native949ChartData (ActualTwoCapAttachment x d S.completion) → Prop :=
    fun J => ∀ k : ZMod J.order, ∃ E : E4 ≃L[ℝ] E4, J.deck k = (fun v : E4 => E v)
  have pc : P (retained809NormalizedChart x d n S hn D.charts.beta p bp) := by
    intro k
    let r := (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm
    exact ⟨(r.trans (retained949Deck n k)).trans r.symm,rfl⟩
  have pa : P C := Eq.mpr (congrArg P ci) pc
  apply Measure.ext
  intro A mA
  let B := A ∩ O
  have mB : MeasurableSet B := mA.inter mO
  let T := W ∩ C.projection ⁻¹' B
  have subTW : T ⊆ W := inter_subset_left
  have mT : MeasurableSet T := by
    let pr : W → ActualTwoCapAttachment x d S.completion := fun q => C.projection q.val
    have cpr : Continuous pr :=
      continuousOn_iff_continuous_domRestrict.mp (C.projection_continuous.mono hD)
    have emb : MeasurableEmbedding (Subtype.val : W → E4) :=
      MeasurableEmbedding.subtype_coe oW.measurableSet
    have eq : (Subtype.val : W → E4) '' (pr ⁻¹' B) = T := by
      ext y
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.property,hq⟩
      · intro hy
        exact ⟨⟨y,hy.1⟩,hy.2,rfl⟩
    rw [← eq]
    exact emb.measurableSet_image.mpr (cpr.measurable mB)
  have mImg (k : ZMod C.order) : MeasurableSet (C.deck k '' T : Set E4) := by
    obtain ⟨E,he⟩ := pa k
    rw [he]
    exact E.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr mT
  have disT : Pairwise (fun k l : ZMod C.order => Disjoint
      (C.deck k '' T) (C.deck l '' T)) := by
    intro k l h
    exact (dis h).mono (image_mono subTW) (image_mono subTW)
  have sat : C.domain ∩ C.projection ⁻¹' B = ⋃ k : ZMod C.order, C.deck k '' T :=
    retained1103_same_witness_sheet_saturation_cp1196 x d n S hn D i W hD B inter_subset_right
  have eqMass (k : ZMod C.order) : σ (C.deck k '' T) = σ T := by
    have hh := congrArg (fun η : Measure (ActualTwoCapAttachment x d S.completion) => η Set.univ)
      (branches T mT subTW k)
    change (Measure.map C.projection (σ.restrict (C.deck k '' T))) Set.univ =
      (Measure.map C.projection (σ.restrict T)) Set.univ at hh
    simp only [Measure.map_apply_of_aemeasurable (hPr (C.deck k '' T)) MeasurableSet.univ,
      Measure.map_apply_of_aemeasurable (hPr T) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hh
    exact hh
  have preMass : σ (C.projection ⁻¹' B) = (C.order : ℝ≥0∞) * σ T := by
    calc
      σ (C.projection ⁻¹' B) = (σ.restrict C.domain) (C.projection ⁻¹' B) :=
        congrArg (fun η : Measure E4 => η (C.projection ⁻¹' B)) supported.symm
      _ = σ (C.domain ∩ C.projection ⁻¹' B) := by
        rw [Measure.restrict_apply' C.domain_open.measurableSet, inter_comm (C.projection ⁻¹' B)]
      _ = ∑' k : ZMod C.order, σ (C.deck k '' T) := by
        rw [sat]
        exact MeasureTheory.measure_iUnion disT mImg
      _ = ∑' _k : ZMod C.order, σ T := tsum_congr eqMass
      _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have sameCut : C.projection ⁻¹' A ∩ W = T := by
    ext t
    constructor
    · rintro ⟨ht,hw⟩
      exact ⟨hw,ht,⟨t,hw,rfl⟩⟩
    · intro ht
      exact ⟨ht.2.1,ht.1⟩
  rw [Measure.restrict_apply mA, Measure.map_apply_of_aemeasurable (hPr W) mA,
    Measure.restrict_apply' oW.measurableSet, sameCut]
  change (((C.order : ℝ≥0∞)⁻¹) • Measure.map C.projection σ) B = σ T
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hP mB, preMass,
    ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast C.order_pos.ne') (by simp), one_mul]

#print axioms selected1103_retained_cp1196_actual_finite_sheet
end KnotHolonomy.ContractRevision20261117.SourceForward0306
