import Incoming809Topology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG07
import Selected1061QuotientNullV2
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
set_option autoImplicit false

open Set
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover SourceActualTwoCapMetricPieces001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306

open _root_.Topology
section OriginalPosting
attribute [local instance] _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP942.Rescue809.quotientTopology

private theorem retained1103_cp1196_internal_posted_preimage
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw d.disk n x.omega) (β : ℝ)
    (L : E4 → retainedOriginalComplementOpen x d S.completion β) (K : Set E4) :
    let J : retainedOriginalComplementOpen x d S.completion β →
        retainedOriginalOpen x d S.completion β := fun q => ⟨q.val.val, by
      have hq := q.property
      change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime
        d.disk q.val.val.val < 2 + β at hq ⊢
      exact hq⟩
    let F := fun t => (retainedOriginalComplementInclusion x d S.completion β (L t)).val
    let H := actualRetainedOriginalPoint x d n S β ∘ L
    retainedOriginalInclusion x d S.completion β ⁻¹' (F '' K) = J '' (L '' K) ∧
      retainedOriginalAmbientPoint x d S.completion β ''
          (retainedOriginalInclusion x d S.completion β ⁻¹' (F '' K)) =
        (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d.disk) '' (H '' K) := by
  intro J F H
  let I := retainedOriginalInclusion x d S.completion β
  let A := retainedOriginalAmbientPoint x d S.completion β
  have injI : Function.Injective I :=
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion β).injective
  have post (t : E4) : I (J (L t)) = F t :=
    rfl
  have pre : I ⁻¹' (F '' K) = J '' (L '' K) := by
    ext q
    constructor
    · intro hq
      obtain ⟨t, ht, eq⟩ : ∃ t ∈ K, F t = I q := hq
      exact ⟨L t, ⟨t, ht, rfl⟩, injI ((post t).trans eq)⟩
    · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, (post t).symm⟩
  refine ⟨pre, ?_⟩
  change A '' (I ⁻¹' (F '' K)) = _
  rw [pre]
  have sameVal (t : E4) : A (J (L t)) = (H t).val := by
    rfl
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    exact ⟨H t, ⟨t, ht, rfl⟩, (sameVal t).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨J (L t), ⟨L t, ⟨t, ht, rfl⟩, rfl⟩, sameVal t⟩

end OriginalPosting
end KnotHolonomy.ContractRevision20261117.SourceForward0306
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

open GG08Reentry1033 GG08Reentry1038

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩

private theorem retained1103_cp1196_internal_chart_image (hn : 0 < n)
    (D : GG07Data x d n S hn) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
      ∀ (L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
          (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞)
        (U : Set E4),
        Set.InjOn L U →
        ∀ z : E4,
          let H := actualRetainedOriginalPoint x d n S D.charts.beta ∘ L
          let a := H z
          let e := extChartAt (𝓡 4) a
          let φ : E4 → E4 := e ∘ H
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ H U →
          ∀ K : Set E4, MeasurableSet K → K ⊆ U ∩ H ⁻¹' e.source →
            MeasurableSet (φ '' K) ∧ (φ '' K ⊆ e.target) ∧
              H '' K = e ⁻¹' (φ '' K) ∩ e.source := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro _ambientCharts _ambientManifold L U injL z H a e φ hH K hK hKV
  let V : Set E4 := U ∩ H ⁻¹' e.source
  have smoothE : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e e.source := by
    change ContMDiffOn (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a) (extChartAt (𝓡 4) a).source
    simp only [extChartAt_source]
    exact contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)
  have contφ : ContinuousOn φ V :=
    smoothE.continuousOn.comp (hH.continuousOn.mono inter_subset_left) (fun _ hy => hy.2)
  have injR : Function.Injective (actualRetainedOriginalPoint x d n S D.charts.beta) := by
    intro q₁ q₂ hq
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have originalValue (q : retainedOriginalComplementOpen x d S.completion D.charts.beta) :
        (actualRetainedOriginalPoint x d n S D.charts.beta q).val = q.val.val := by
      rfl
    exact (originalValue q₁).symm.trans
      ((congrArg (fun y : ASDGeometry.Complement S.completion => y.val) hq).trans
        (originalValue q₂))
  have injφ : Set.InjOn φ V := by
    intro u hu v hv huv
    have hcoord : e (H u) = e (H v) := huv
    have hHuv : H u = H v := (e.left_inv hu.2).symm.trans
      ((congrArg (fun y : E4 => e.symm y) hcoord).trans (e.left_inv hv.2))
    exact injL hu.1 hv.1 (injR hHuv)
  refine ⟨hK.image_of_continuousOn_injOn (contφ.mono hKV) (injφ.mono hKV), ?_, ?_⟩
  · rintro y ⟨t, ht, rfl⟩
    exact e.map_source (hKV ht).2
  · ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, (hKV ht).2⟩
    · rintro ⟨⟨t, ht, heq⟩, hy⟩
      exact ⟨t, ht, (e.left_inv (hKV ht).2).symm.trans
        ((congrArg (fun w : E4 => e.symm w) heq).trans (e.left_inv hy))⟩

private theorem retained1103_cp1196_internal_ambient_image_borel (hn : 0 < n)
    (D : GG07Data x d n S hn) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
      ∀ (L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
          (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞)
        (U : Set E4),
        Set.InjOn L U →
        ∀ z : E4,
          let H := actualRetainedOriginalPoint x d n S D.charts.beta ∘ L
          let a := H z
          let e := extChartAt (𝓡 4) a
          let _φ : E4 → E4 := e ∘ H
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ H U →
          ∀ K : Set E4, MeasurableSet K → K ⊆ U ∩ H ⁻¹' e.source →
            MeasurableSet (H '' K) ∧ MeasurableSet
              ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d.disk) '' (H '' K)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro _ambientCharts _ambientManifold L U injL z H a e φ hH K hK hKV
  obtain ⟨hb, _, hp⟩ := retained1103_cp1196_internal_chart_image x d n S hn D
    L U injL z hH K hK hKV
  have hs : MeasurableSet e.source := (isOpen_extChartAt_source a).measurableSet
  have smoothE : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e e.source := by
    change ContMDiffOn (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a) (extChartAt (𝓡 4) a).source
    simp only [extChartAt_source]
    exact contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)
  let er : e.source → E4 := fun q => e q.val
  have her : Continuous er := continuousOn_iff_continuous_domRestrict.mp smoothE.continuousOn
  have het : MeasurableSet (er ⁻¹' (φ '' K)) := her.measurable hb
  have hem : MeasurableEmbedding (Subtype.val : e.source → ASDGeometry.Complement S.completion) :=
    MeasurableEmbedding.subtype_coe hs
  have hnested : (Subtype.val : e.source → ASDGeometry.Complement S.completion) ''
      (er ⁻¹' (φ '' K)) = e ⁻¹' (φ '' K) ∩ e.source := by
    ext q
    constructor
    · rintro ⟨p, hp', rfl⟩
      exact ⟨hp', p.property⟩
    · intro hq
      exact ⟨⟨q, hq.2⟩, hq.1, rfl⟩
  have hHK : MeasurableSet (H '' K) := by
    rw [hp, ← hnested]
    exact hem.measurableSet_image.mpr het
  let inc : ASDGeometry.Complement S.completion → Completion.Ambient d.disk :=
    fun q => q.val
  have incOpen : IsOpenEmbedding inc :=
    S.completion.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  have emb : @MeasurableEmbedding (ASDGeometry.Complement S.completion)
      (Completion.Ambient d.disk) (borel _) (borel _) inc := by
    apply IsOpenEmbedding.measurableEmbedding
    exact incOpen
  have selected : @MeasurableSet (ASDGeometry.Complement S.completion) (borel _) (H '' K) :=
    hHK
  have ambient : @MeasurableSet (Completion.Ambient d.disk) (borel _) (inc '' (H '' K)) :=
    emb.measurableSet_image.mpr selected
  exact ⟨hHK, ambient⟩



/-- The original posting and ambient Borel image on the input lift/window
and its actual cut. No second lift or window is selected here. -/
theorem selected1103_retained_cp1196_same_k_posted_borel (hn : 0 < n)
    (D : GG07Data x d n S hn) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    ∀ (L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
        (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞)
      (W : Set E4), W ⊆ L.source →
      ∀ z : E4,
        let β := D.charts.beta
        let H := actualRetainedOriginalPoint x d n S β ∘ L
        let e := extChartAt (𝓡 4) (H z)
        let F := fun t => (retainedOriginalComplementInclusion x d S.completion β (L t)).val
        let J : retainedOriginalComplementOpen x d S.completion β →
            retainedOriginalOpen x d S.completion β := fun q => ⟨q.val.val, by
          have hq := q.property
          change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime
            d.disk q.val.val.val < 2 + β at hq ⊢
          exact hq⟩
        ∀ K : Set E4, MeasurableSet K → K ⊆ W ∩ H ⁻¹' e.source →
          retainedOriginalInclusion x d S.completion β ⁻¹' (F '' K) = J '' (L '' K) ∧
          retainedOriginalAmbientPoint x d S.completion β ''
              (retainedOriginalInclusion x d S.completion β ⁻¹' (F '' K)) =
            (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d.disk) '' (H '' K) ∧
          MeasurableSet (H '' K) ∧ MeasurableSet
            ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d.disk) '' (H '' K)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro _ambientCharts _ambientManifold L W hW z β H e F J K mK hK
  have smoothH : ContMDiffOn (𝓡 4) (𝓡 4) ∞ H W :=
    (actualRetainedOriginalPoint_smooth x d n S β).comp_contMDiffOn
      (L.contMDiffOn_toFun.mono hW)
  have injL : InjOn L W := L.toOpenPartialHomeomorph.injOn.mono hW
  have posted := retained1103_cp1196_internal_posted_preimage x d n S β (fun t => L t) K
  have borelImage := retained1103_cp1196_internal_ambient_image_borel x d n S hn D
    L W injL z smoothH K mK hK
  exact ⟨posted.1,posted.2,borelImage.1,borelImage.2⟩

#print axioms selected1103_retained_cp1196_same_k_posted_borel
end KnotHolonomy.ContractRevision20261117.SourceForward0306
