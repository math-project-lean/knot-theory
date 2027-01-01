import Retained1103ActualSameKPhysicalGramCP1196
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Polish.Basic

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

open GG08Reentry1033 GG08Reentry1038

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The original retained physical volume of the same native cut. -/
theorem selected1103_retained_cp1196_same_k_physical_covar
    (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩))) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := capFilledChartedSpace x d n hn
    let := capFilledIsManifold x d n hn
    ∀ (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion)),
      ActualSameCapMetricRestrictions x d n S hn g D.charts.beta gX →
      ∀ z ∈ (D.charts.chart i).domain,
        (D.charts.chart i).projection z ∉ actualTwoCapDivisor x d S.completion →
        ∃ L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
            (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞,
          ∃ W : Set E4, IsOpen W ∧ z ∈ W ∧ W ⊆ L.source ∧
            W ⊆ (D.charts.chart i).domain ∧ InjOn L W ∧
            InjOn (D.charts.chart i).projection W ∧
            (∀ t ∈ W, (D.charts.chart i).projection t ∉ actualTwoCapDivisor x d S.completion) ∧
            (∀ t ∈ W, (retainedOriginalComplementInclusion x d S.completion D.charts.beta (L t)).val =
              (D.charts.chart i).projection t) ∧
            let H := actualRetainedOriginalPoint x d n S D.charts.beta ∘ L
            let e := extChartAt (𝓡 4) (H z)
            let _φ := e ∘ H
            ∀ K : Set E4, MeasurableSet K → K ⊆ W ∩ H ⁻¹' e.source →
              S.measure (H '' K) =
                ∫⁻ t in K, gg09_1048GramDensity (M.metric.tensor i) t := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  intro _ambientCharts _ambientManifold _filledCharts _filledManifold gX res z hz reg
  obtain ⟨L,W,oW,zW,hLW,hWD,injL,injP,hReg,hPost,gram⟩ :=
    selected1103_retained_cp1196_same_k_physical_gram x d n S hn hS g D M i p bp hi gX res z hz reg
  refine ⟨L,W,oW,zW,hLW,hWD,injL,injP,hReg,hPost,?_⟩
  intro H e φ K mK sub
  let a := H z
  let V := W ∩ H ⁻¹' e.source
  let B : Set E4 := φ '' K
  let density : E4 → ℝ≥0∞ := fun y => ENNReal.ofReal
    (Real.sqrt (ASDGeometry.chartMetricGram S.completion S.metricData.metric a y).det)
  have smoothH : ContMDiffOn (𝓡 4) (𝓡 4) ∞ H W :=
    (actualRetainedOriginalPoint_smooth x d n S D.charts.beta).comp_contMDiffOn
      (L.contMDiffOn_toFun.mono hLW)
  have smoothE : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e e.source := by
    change ContMDiffOn (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a) (extChartAt (𝓡 4) a).source
    simp only [extChartAt_source]
    exact contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)
  have contφ : ContinuousOn φ V :=
    smoothE.continuousOn.comp (smoothH.continuousOn.mono inter_subset_left) (fun _ hy => hy.2)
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
  have injφ : InjOn φ V := by
    intro u hu v hv huv
    have hcoord : e (H u) = e (H v) := huv
    have hHuv : H u = H v := (e.left_inv hu.2).symm.trans
      ((congrArg (fun y : E4 => e.symm y) hcoord).trans (e.left_inv hv.2))
    exact injL hu.1 hv.1 (injR hHuv)
  have mB : MeasurableSet B := mK.image_of_continuousOn_injOn (contφ.mono sub) (injφ.mono sub)
  have hBt : B ⊆ e.target := by
    rintro _ ⟨t,ht,rfl⟩
    exact e.map_source (sub ht).2
  have hPre : H '' K = e ⁻¹' B ∩ e.source := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,(sub ht).2⟩
    · rintro ⟨⟨t,ht,heq⟩,hy⟩
      exact ⟨t,ht,(e.left_inv (sub ht).2).symm.trans
        ((congrArg (fun w : E4 => e.symm w) heq).trans (e.left_inv hy))⟩
  have hs : MeasurableSet e.source := (isOpen_extChartAt_source a).measurableSet
  have he : AEMeasurable e (S.measure.restrict e.source) :=
    smoothE.continuousOn.aemeasurable hs
  have law : Measure.map e (S.measure.restrict e.source) =
      ((volume : Measure E4).withDensity density).restrict e.target :=
    retained1065_original_Gram_volume x d n S hS a
  have hd (t : E4) (ht : t ∈ K) : HasFDerivWithinAt φ (fderiv ℝ φ t) K t := by
    have h := sub ht
    have hH : MDifferentiableAt (𝓡 4) (𝓡 4) H t :=
      (smoothH.contMDiffAt (oW.mem_nhds h.1)).mdifferentiableAt (by simp)
    have hek : MDifferentiableAt (𝓡 4) (𝓡 4) e (H t) :=
      (smoothE.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds h.2)).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_iff_differentiableAt.mp (hek.comp t hH)).hasFDerivAt.hasFDerivWithinAt
  have cov : (∫⁻ y in B, density y) = ∫⁻ t in K, gg09_1048GramDensity (M.metric.tensor i) t := by
    change (∫⁻ y in φ '' K, density y) = _
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mK hd (injφ.mono sub)]
    apply setLIntegral_congr_fun mK
    intro t ht
    change ENNReal.ofReal |(fderiv ℝ φ t).det| * density (φ t) =
      gg09_1048GramDensity (M.metric.tensor i) t
    exact (gram K sub t ht).2.symm
  calc
    S.measure (H '' K) = S.measure (e ⁻¹' B ∩ e.source) := congrArg S.measure hPre
    _ = (S.measure.restrict e.source) (e ⁻¹' B) := (Measure.restrict_apply' hs).symm
    _ = (Measure.map e (S.measure.restrict e.source)) B :=
      (Measure.map_apply_of_aemeasurable he mB).symm
    _ = (((volume : Measure E4).withDensity density).restrict e.target) B :=
      congrArg (fun μ : Measure E4 => μ B) law
    _ = ∫⁻ y in B, density y := by
      rw [Measure.restrict_apply mB, inter_eq_left.mpr hBt, withDensity_apply _ mB]
    _ = _ := cov

#print axioms selected1103_retained_cp1196_same_k_physical_covar
end KnotHolonomy.ContractRevision20261117.SourceForward0306
