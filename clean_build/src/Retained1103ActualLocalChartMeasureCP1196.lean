import Retained1103ActualSameKPostedGramIntegralCP1196
import Retained1103ActualFiniteSheetSubwindowCP1196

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

open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001

theorem selected1103_retained_cp1196_local_chart_measure
    (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (μ : Measure (ActualTwoCapAttachment x d S.completion))
    (hRet : μ.restrict (Set.range (retainedOriginalInclusion x d S.completion D.charts.beta)) =
      actualRetainedOriginalMeasureOnX x d S D.charts.beta)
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
        ∃ V : Set E4, IsOpen V ∧ z ∈ V ∧ V ⊆ (D.charts.chart i).domain ∧
          (∀ t ∈ V, (D.charts.chart i).projection t ∉ actualTwoCapDivisor x d S.completion) ∧
          (actualNormalizedChartGram x d n S hn g D M i).restrict ((D.charts.chart i).projection '' V) =
            μ.restrict ((D.charts.chart i).projection '' V) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  intro _ambientCharts _ambientManifold _filledCharts _filledManifold gX res z hz reg
  let C := D.charts.chart i
  obtain ⟨L,Wp,oWp,zWp,hLW,hWD,injL,injP,hReg,hPost,physical⟩ :=
    selected1103_retained_cp1196_same_k_posted_gram_integral
      x d n S hn hS g D M μ hRet i p bp hi gX res z hz reg
  obtain ⟨_L,Wn,oWn,zWn,_hLn,hDn,_injLn,injPn,_hRegn,_hPostn,_dis,finite⟩ :=
    selected1103_retained_cp1196_actual_finite_sheet x d n S hn hS g D M i p bp hi z hz reg
  let H := actualRetainedOriginalPoint x d n S D.charts.beta ∘ L
  let e := extChartAt (𝓡 4) (H z)
  let F := fun t => (retainedOriginalComplementInclusion x d S.completion D.charts.beta (L t)).val
  let W := Wp ∩ Wn
  let V := W ∩ H ⁻¹' e.source
  have hVp : V ⊆ Wp := inter_subset_left.trans inter_subset_left
  have hVn : V ⊆ Wn := inter_subset_left.trans inter_subset_right
  have hVD : V ⊆ C.domain := hVn.trans hDn
  have smoothH : ContMDiffOn (𝓡 4) (𝓡 4) ∞ H Wp :=
    (actualRetainedOriginalPoint_smooth x d n S D.charts.beta).comp_contMDiffOn
      (L.contMDiffOn_toFun.mono hLW)
  have oV : IsOpen V :=
    (smoothH.continuousOn.mono (show W ⊆ Wp from inter_subset_left)).isOpen_inter_preimage
      (oWp.inter oWn) (isOpen_extChartAt_source (H z))
  have zV : z ∈ V := ⟨⟨zWp,zWn⟩,mem_extChartAt_source (I := 𝓡 4) (H z)⟩
  refine ⟨V,oV,zV,hVD,fun t ht => hReg t (hVp ht),?_⟩
  apply Measure.ext
  intro A mA
  let K := V ∩ C.projection ⁻¹' A
  have mK : MeasurableSet K := by
    let pr : V → ActualTwoCapAttachment x d S.completion := fun q => C.projection q.val
    have cpr : Continuous pr :=
      continuousOn_iff_continuous_domRestrict.mp (C.projection_continuous.mono hVD)
    have emb : MeasurableEmbedding (Subtype.val : V → E4) :=
      MeasurableEmbedding.subtype_coe oV.measurableSet
    have eq : (Subtype.val : V → E4) '' (pr ⁻¹' A) = K := by
      ext y
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.property,hq⟩
      · intro hy
        exact ⟨⟨y,hy.1⟩,hy.2,rfl⟩
    rw [← eq]
    exact emb.measurableSet_image.mpr (cpr.measurable mA)
  have hK : K ⊆ Wp ∩ H ⁻¹' e.source := fun t ht => ⟨hVp ht.1,ht.1.2⟩
  have imageCut : F '' K = A ∩ C.projection '' V := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      rw [show F t = C.projection t from hPost t (hVp ht.1)]
      exact ⟨ht.2,⟨t,ht.1,rfl⟩⟩
    · rintro ⟨hy,⟨t,ht,rfl⟩⟩
      exact ⟨t,⟨ht,hy⟩,hPost t (hVp ht)⟩
  rw [Measure.restrict_apply mA,Measure.restrict_apply mA]
  calc
    _ = ∫⁻ t in K, gg09_1048GramDensity (M.metric.tensor i) t :=
      retained1103_cp1196_finite_sheet_subwindow_mass x d n S hn g D M i
        Wn V oWn oV hVn hDn injPn finite A mA
    _ = μ (F '' K) := (physical K mK hK).symm
    _ = _ := congrArg μ imageCut

#print axioms selected1103_retained_cp1196_local_chart_measure
end KnotHolonomy.ContractRevision20261117.SourceForward0306
