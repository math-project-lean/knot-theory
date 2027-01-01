import Retained1103ActualGramDensityInvariantCP1196
import Retained1103ActualDeckVolumeCP1196
import Weighted1097TransportV3
import AE1098MapCompositionV2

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



/-- Receiver for the literal retained weighted branch, conditional only on
restricted volume transport and pointwise invariance of the original Gram
density. Domain support is the actual chart domain and is not replaced. -/
private theorem retained1103_cp1196_internal_weighted_transport
    (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩))) :
    let C := D.charts.chart i
    let ρ := gg09_1048GramDensity (M.metric.tensor i)
    let σ : Measure E4 := ((volume : Measure E4).restrict C.domain).withDensity ρ
    ∀ (T : Set E4), MeasurableSet T → T ⊆ C.domain → ∀ k : ZMod C.order,
      Measure.map (C.deck k) ((volume : Measure E4).restrict T) = volume.restrict (C.deck k '' T) →
      (∀ t ∈ T, ρ (C.deck k t) = ρ t) →
      σ.restrict (C.deck k '' T) = Measure.map (C.deck k) (σ.restrict T) := by
  intro C ρ σ T mT hT k hVol hρ
  let P : Registry809.Native949ChartData (ActualTwoCapAttachment x d S.completion) → Prop :=
    fun K => ∀ l : ZMod K.order, ∃ E : E4 ≃L[ℝ] E4, K.deck l = (fun v : E4 => E v)
  have ci : C = retained809NormalizedChart x d n S hn D.charts.beta p bp :=
    (selected1029_retained_full_tensor x d n S hn hS D i p bp hi).1
  have pc : P (retained809NormalizedChart x d n S hn D.charts.beta p bp) := by
    intro l
    let r := (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm
    exact ⟨(r.trans (retained949Deck n l)).trans r.symm,rfl⟩
  have pa : P C := Eq.mpr (congrArg P ci) pc
  obtain ⟨E,he⟩ := pa k
  have hImgD : C.deck k '' T ⊆ C.domain := by
    rintro _ ⟨t,ht,rfl⟩
    exact C.deck_mem k t (hT ht)
  rw [he] at hVol hρ hImgD ⊢
  change σ.restrict (E '' T) = Measure.map E (σ.restrict T)
  have mImg : MeasurableSet (E '' T : Set E4) :=
    E.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr mT
  have hPres : MeasurePreserving E ((volume : Measure E4).restrict T)
      ((volume : Measure E4).restrict (E '' T)) :=
    ⟨E.continuous.measurable,hVol⟩
  have hEmb : MeasurableEmbedding (E : E4 → E4) :=
    E.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have source : σ.restrict T = ((volume : Measure E4).restrict T).withDensity ρ := by
    change (((volume : Measure E4).restrict C.domain).withDensity ρ).restrict T = _
    rw [restrict_withDensity mT, Measure.restrict_restrict_of_subset hT]
  have target : σ.restrict (E '' T) = ((volume : Measure E4).restrict (E '' T)).withDensity ρ := by
    change (((volume : Measure E4).restrict C.domain).withDensity ρ).restrict (E '' T) = _
    rw [restrict_withDensity mImg, Measure.restrict_restrict_of_subset hImgD]
  have den : (ρ ∘ E) =ᵐ[(volume : Measure E4).restrict T] ρ := by
    filter_upwards [ae_restrict_mem mT] with t ht
    exact hρ t ht
  have transport := weighted1097_transport hEmb hPres ρ
  have changeDensity : ((volume : Measure E4).restrict T).withDensity (ρ ∘ E) =
      ((volume : Measure E4).restrict T).withDensity ρ :=
    withDensity_congr_ae den
  rw [changeDensity] at transport
  rw [source,target]
  exact transport.symm


/-- The local covariance and its quotient pushforward on the input W.
There is no existential window choice in this receiver. -/
theorem selected1103_retained_cp1196_same_w_actual_branch_transport
    (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩))) :
    let C := D.charts.chart i
    let ρ := gg09_1048GramDensity (M.metric.tensor i)
    let σ : Measure E4 := ((volume : Measure E4).restrict C.domain).withDensity ρ
    ∀ (W : Set E4), W ⊆ C.domain →
      ∀ (T : Set E4), MeasurableSet T → T ⊆ W → ∀ k : ZMod C.order,
        σ.restrict (C.deck k '' T) = Measure.map (C.deck k) (σ.restrict T) ∧
        Measure.map C.projection (σ.restrict (C.deck k '' T)) =
          Measure.map C.projection (σ.restrict T) := by
  intro C ρ σ W hW T mT hTW k
  have sub : T ⊆ C.domain := hTW.trans hW
  have hvol : Measure.map (C.deck k) ((volume : Measure E4).restrict T) =
      volume.restrict (C.deck k '' T) :=
    selected1103_retained_cp1196_deck_restrict_volume x d n S hn hS D i p bp hi k T mT
  have hρ : ∀ t ∈ T, ρ (C.deck k t) = ρ t :=
    selected1103_retained_cp1196_deck_density_invariant x d n S hn hS g D M i p bp hi T sub k
  have cov : σ.restrict (C.deck k '' T) = Measure.map (C.deck k) (σ.restrict T) :=
    retained1103_cp1196_internal_weighted_transport
      x d n S hn hS g D M i p bp hi T mT sub k hvol hρ
  refine ⟨cov,?_⟩
  have hP : AEMeasurable C.projection σ :=
    (C.projection_continuous.aemeasurable C.domain_open.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hd : AEMeasurable (C.deck k) (σ.restrict T) :=
    ((C.deck_smooth k).continuousOn.aemeasurable C.domain_open.measurableSet).mono_ac
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
        (withDensity_absolutelyContinuous _ _))
  have hp : AEMeasurable C.projection (Measure.map (C.deck k) (σ.restrict T)) := by
    rw [← cov]
    exact hP.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have eq : C.projection ∘ C.deck k =ᵐ[σ.restrict T] C.projection := by
    filter_upwards [ae_restrict_mem mT] with t ht
    exact C.deck_projection k t (sub ht)
  rw [cov, ae1098_map_comp hd hp]
  exact Measure.map_congr eq

#print axioms selected1103_retained_cp1196_same_w_actual_branch_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306
