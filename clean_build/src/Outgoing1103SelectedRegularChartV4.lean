import Original1102SameC0RegularSheet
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

/-- Only the literal selected regular normalized chart. No measure comparison. -/
def gg11_1103_selected_regular_chart_readback (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D) : Prop :=
  ∀ (i : Fin D.charts.finite.size)
    (e : SourceActualCapCyclicCover.CapCyclicComplementCover x d n)
    (hm : capCoverInclusion x d n e ∈ actual962FullPiece x d n),
    let q : actual962FullPiece x d n := ⟨capCoverInclusion x d n e, hm⟩
    D.charts.finite.index i = Sum.inl q →
    let C := D.charts.chart i
    let E := C.domain
    let r := (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983.retained950NativeGauge (actual950OutgoingWeight x d n hn q
      (outgoing809SignData x d n S hn q).center)).symm
    let A := r '' E
    let J := actual962Chart x d n hn q
    let U := J '' A
    let F := fun z => Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
      (actual962PiecePoint x d n q z)
    let O := F '' U
    C = outgoing809NormalizedChart x d n S hn q ∧
    C.projection = F ∘ J ∘ r ∧
    C.order = 1 ∧
    M.metric.tensor i = outgoing1031Tensor x d n S hn g q ∧
    IsOpen E ∧ IsOpen A ∧ IsOpen U ∧ IsOpen O ∧
    A ⊆ J.source ∧ U ⊆ J.target ∧
    U ⊆ (actual962FullPiece x d n : Set _) ∩ actual966Sheet x d n e ∧
    J.source ∩ J ⁻¹' U = A ∧
    C.projection '' E = O

theorem gg11_1103_selected_regular_chart (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D) :
    gg11_1103_selected_regular_chart_readback x d n S hn g D M := by
  unfold gg11_1103_selected_regular_chart_readback
  intro i e hm q hi C E r A J U F O
  have ci : C = outgoing809NormalizedChart x d n S hn q := by
    change D.charts.chart i = _
    simp only [GG06Data.chart, hi, Geometry.GG02.NormalizedFamily809.normalized809Family]
  have hproj : C.projection = F ∘ J ∘ r := by
    rw [ci]
    rfl
  have horder : C.order = 1 := by
    rw [ci]
    exact outgoing1100_normalized_regular_order x d n S hn e hm
  have htensor : M.metric.tensor i = outgoing1031Tensor x d n S hn g q := by
    rw [M.actualTensor]
    simp only [GG08Reentry1034.selected1034Tensor, hi]
  have hE : IsOpen E := C.domain_open
  have hA : IsOpen A := r.toHomeomorph.isOpenMap _ hE
  have hdom : A ⊆ actual966Domain x d n hn e hm := by
    rintro _ ⟨v, hv, rfl⟩
    change v ∈ C.domain at hv
    rw [ci] at hv
    exact hv.1
  have hsource : A ⊆ J.source := fun _ hz => (hdom hz).1
  have hU : IsOpen U := J.isOpen_image_of_subset_source hA hsource
  have htarget : U ⊆ J.target := by
    rintro _ ⟨v, hv, rfl⟩
    exact J.map_source (hsource hv)
  have hsheet : U ⊆ (actual962FullPiece x d n : Set _) ∩ actual966Sheet x d n e := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hdom hv).2
  have hpre : J.source ∩ J ⁻¹' U = A := by
    ext v
    constructor
    · rintro ⟨hv, w, hw, he⟩
      have hwv : w = v := J.injOn (hsource hw) hv he
      exact hwv ▸ hw
    · intro hv
      exact ⟨hsource hv, ⟨v, hv, rfl⟩⟩
  have himage : C.projection '' E = O := by
    change C.projection '' E = F '' (J '' (r '' E))
    rw [hproj, Set.image_image, Set.image_image]
    rfl
  have hO : IsOpen O := by
    rw [← himage]
    exact C.projection_open E hE (Subset.rfl)
  exact ⟨ci, hproj, horder, htensor, hE, hA, hU, hO, hsource, htarget, hsheet, hpre, himage⟩

/-- Extend the once-destructed 1102 existential with only the chart readback.
The original physical and measure witnesses, sheet law, and axis readbacks
are passed through without alteration. -/
theorem gg11_1103_same_original_C0_selected_regular_chart (hS:S.GeometryConditions) (hn:0<n)
 (hInput:SourceEndpointContracts.Task0306.Input)
 (hAb:KnotHolonomy.FullContracts20261013.EndpointIndexContracts.AbelianBoundary S)
 (pos:PositiveNormalConvention S) (k:Circle) :
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 ∃(g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
  (sigma:Measure (CapFilledCarrier x d n))(nu:Measure ClosedBall4)
  (W:TopologicalSpace.Opens (CapFilledCarrier x d n))(V:TopologicalSpace.Opens ClosedBall4)
  (beta:ℝ)(gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
  (mu:Measure (ActualTwoCapAttachment x d S.completion)),
  ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V ∧
  0<beta ∧ beta<capAttachmentWidth x d ∧ beta ≤ incomingMetricUniformWidth x d ∧
  ActualSameCapMetricRestrictions x d n S hn g beta gX ∧
  mu=actualDirectPhysicalMeasure x d S beta nu (incomingActualPhysicalMeasure x d S hn) ∧
  ∃D:GG07Data x d n S hn,D.charts.beta=beta ∧
   ∃M:GG08Data x d n S hn g D,GG08Data.actual1049RegularLaw x d n S hn g D M gX ∧
    ∃_T:GG10Data x d n S hn g sigma nu beta mu D M,
     ∃_P:Native1087Data x d n S hn D,
      (∀ (e:SourceActualCapCyclicCover.CapCyclicComplementCover x d n)
        (U:Set (CapFilledCarrier x d n)),IsOpen U → U ⊆ actual966Sheet x d n e →
       nu.restrict (capBranchedProjection x d n '' U)=
        Measure.map (capBranchedProjection x d n) (sigma.restrict U)) ∧
      (∀ (i:Fin D.charts.finite.size) (a:_)
       (hm:(Sum.inr a:CapFilledCarrier x d n)∈actual962FullPiece x d n),
       D.charts.finite.index i=Sum.inl ⟨Sum.inr a,hm⟩ →
       actualNormalizedChartGram x d n S hn g D M i=
        mu.restrict ((D.charts.chart i).projection '' (D.charts.chart i).domain)) ∧
      (∀ (i:Fin D.charts.finite.size) (a:_)
       (hm:(Sum.inr a:CapFilledCarrier x d n)∈actual962FullPiece x d n),
       D.charts.finite.index i=Sum.inl ⟨Sum.inr a,hm⟩ →
       let q:actual962FullPiece x d n:=⟨Sum.inr a,hm⟩
       actualNormalizedChartGram x d n S hn g D M i=
        (n:ℝ≥0∞)⁻¹ • Measure.map
         (fun z=>Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q z))
         (sigma.restrict (outgoing1093Region x d n S hn q))) ∧
      (∀ (a:_) (hm:(Sum.inr a:CapFilledCarrier x d n)∈actual962FullPiece x d n),
       let q:actual962FullPiece x d n:=⟨Sum.inr a,hm⟩
       sigma.restrict (outgoing1093Region x d n S hn q)=
        Measure.map (outgoing1093Physical x d n S hn q)
         ((volume.restrict (outgoing809NormalizedChart x d n S hn q).domain).withDensity
          (gg09_1048GramDensity (GG08Reentry1031.outgoing1031Tensor x d n S hn g q)))) ∧
      (∀ (q:actual962FullPiece x d n),capFilledPositiveDeck x d n q.val=q.val →
       sigma.restrict (outgoing1093Region x d n S hn q)=
        (cornerChartMeasure (𝓡∂4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q.val).restrict
         (outgoing1093Region x d n S hn q) ∧
       nu.restrict (capBranchedProjection x d n '' outgoing1093Region x d n S hn q)=
        (n:ℝ≥0∞)⁻¹ • Measure.map (capBranchedProjection x d n)
         (sigma.restrict (outgoing1093Region x d n S hn q))) ∧
      (∀ (a:_) (hm:(Sum.inr a:CapFilledCarrier x d n)∈actual962FullPiece x d n),
       let q:actual962FullPiece x d n:=⟨Sum.inr a,hm⟩
       (outgoing809NormalizedChart x d n S hn q).order=n ∧
       outgoing1093Physical x d n S hn q '' (outgoing809NormalizedChart x d n S hn q).domain=
        outgoing1093Region x d n S hn q) ∧
       gg11_1103_selected_regular_chart_readback x d n S hn g D M := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  obtain ⟨g, σ, ν, W, V, β, gX, μ, phys, hβ, hw, hb, res, meas,
    D, eq, M, slots, T, P, sheet, qmu, qread, norm, mass, images⟩ :=
    gg11_1102_same_original_C0_regular_sheet x d n S hS hn hInput hAb pos k
  exact ⟨g, σ, ν, W, V, β, gX, μ, phys, hβ, hw, hb, res, meas,
    D, eq, M, slots, T, P, sheet, qmu, qread, norm, mass, images,
    gg11_1103_selected_regular_chart x d n S hn g D M⟩

#print axioms gg11_1103_selected_regular_chart
#print axioms gg11_1103_same_original_C0_selected_regular_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306
