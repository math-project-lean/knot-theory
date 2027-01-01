import KnotHolonomy.ProofExecution20261113.OriginalShortTimeExcludesBothNormalizedCapCharts
import KnotHolonomy.ProofExecution20261113.OriginalRetainedChartsPullBackThePhysicalMetric

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

open Manifold KnotHolonomy.Unknotting.KnotType
open scoped Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis

open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open GG08Reentry1029 GG08Reentry1032

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedShortChartsArePhysicalIsometries

universe u

private theorem bijective_of_metric
    (A B : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (J : Model 4 →L[ℝ] Model 4)
    (hp : ∀ u : Model 4, u ≠ 0 → 0 < A u u)
    (h : ∀ u v : Model 4, A u v = B (J u) (J v)) :
    Bijective J := by
  have hi : Injective J := by
    intro u v huv
    by_contra hne
    have hpos := hp (u - v) (sub_ne_zero.mpr hne)
    rw [h, map_sub, huv, sub_self, map_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := J.toLinearMap) rfl).mp hi⟩

local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) :=
  originalNativeFilledAttachmentTopology x d G

section Selected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (D : GG07Data x d n S hn) (a : CapFilledCarrier x d n → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)

local notation "Y₀" => ASDGeometry.Complement S.completion
local notation "T₀" => Reentry1023.selected1023Atlas x d n S hn D.charts
local notation "K₀" => normalized809Family x d n S hn D.charts.beta
local notation "A₀" => GG08Reentry1034.selected1034Tensor x d n S hn a D

/- These equalities split the prescribed tensor using the same index
   as the domain and projection of the finite atlas. -/
private theorem selected_uniformizer
    (i : Fin D.charts.finite.size)
    (p : Completion.Surface d.disk) (b : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, b⟩))) :
    A₀ i = retained1029Tensor x d n S p (Reentry984.retained984Weight x d n S p b.val) := by
  unfold GG08Reentry1034.selected1034Tensor
  rw [hi]

private theorem selected_ordinary
    (i : Fin D.charts.finite.size)
    (q : capAttachmentOriginalPiece x d S.completion)
    (b : (retained949RegularChart x d n S q).domain)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inr ⟨q, b⟩))) :
    A₀ i = ordinary1032NormalizedTensor x d n S q b := by
  unfold GG08Reentry1034.selected1034Tensor
  rw [hi]

set_option maxHeartbeats 800000 in
private theorem selected_pullback
    (law : Retained1065NativeGramLaw x d n S)
    (i : Fin D.charts.finite.size)
    (hindex : ∃ k, D.charts.finite.index i = Sum.inr (Sum.inr k))
    (z : Model 4) (hz : z ∈ (T₀).domain i)
    (f : Model 4 → Y₀)
    (hf : ∀ᶠ y in 𝓝 z, ∃ r,
      (T₀).projection i y = retainedOriginalInclusion x d S.completion D.charts.beta r ∧
      retainedOriginalAmbientPoint x d S.completion D.charts.beta r = (f y).val) :
    letI := S.completion.ambientCharts
    ∀ u v : Model 4, A₀ i z u v =
      S.metricData.metric.tensor (f z)
        (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm u))
        (mfderiv (𝓡 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace z).symm v)) := by
  have h :=
    KnotHolonomy.ProofExecution20261113.OriginalRetainedChartsPullBackThePhysicalMetric.retainedChartsPullBackThePhysicalMetric
      x d n S hn D.charts.beta law
  change z ∈ (K₀ (D.charts.finite.index i)).domain at hz
  change ∀ᶠ y in 𝓝 z, ∃ r,
    (K₀ (D.charts.finite.index i)).projection y =
      retainedOriginalInclusion x d S.completion D.charts.beta r ∧
    retainedOriginalAmbientPoint x d S.completion D.charts.beta r = (f y).val at hf
  obtain ⟨k, hi⟩ := hindex
  rw [hi] at hz hf
  rcases k with ⟨p, b⟩ | ⟨q, b⟩
  · rw [selected_uniformizer x d n S hn D a i p b hi]
    exact h.1 p b z hz f hf
  · rw [selected_ordinary x d n S hn D a i q b hi]
    exact h.2 q b z hz f hf

/- Keep the chosen cutting parameter separate until its supplied
   equality is applied. The chart index and point remain unchanged. -/
private theorem selected_isometry
    (law : Retained1065NativeGramLaw x d n S)
    (β : ℝ) (hβ : D.charts.beta = β)
    (i : Fin D.charts.finite.size)
    (hindex : ∃ k, D.charts.finite.index i = Sum.inr (Sum.inr k))
    (z : Model 4) (hz : z ∈ (T₀).domain i)
    (f : Model 4 → Y₀)
    (hf : ∀ᶠ y in 𝓝 z, ∃ r,
      (T₀).projection i y = retainedOriginalInclusion x d S.completion β r ∧
      retainedOriginalAmbientPoint x d S.completion β r = (f y).val)
    (A : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (he : A = A₀ i z) (hp : ∀ u : Model 4, u ≠ 0 → 0 < A u u) :
    letI := S.completion.ambientCharts
    let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    (∀ u v : Model 4, A u v = S.metricData.metric.tensor (f z) (J u) (J v)) ∧
      Bijective J := by
  subst β
  subst A
  have h := selected_pullback x d n S hn D a law i hindex z hz f hf
  let := S.completion.ambientCharts
  intro J
  exact ⟨h, bijective_of_metric _ (S.metricData.metric.tensor (f z)) J hp h⟩

end Selected

/-- Every selected chart through a retained point of time at most two
    has a bijective, metric-preserving physical differential whenever
    its projection is read in the complement on a neighbourhood. -/

theorem selectedShortChartsArePhysicalIsometries :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
    letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let _X := ActualTwoCapAttachment x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    letI := S.completion.ambientCharts
    let T := CC.atlas
    let P := ASDGeometry.Complement S.completion
    ∀ (i : T.Chart) (z : Model 4), z ∈ T.domain i →
      ∀ r, T.projection i z = inc r → actualAttachedTime d.disk (g r) ≤ 2 →
      ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r', T.projection i y = inc r' ∧ g r' = (f y).val) →
        let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        (∀ u v : Model 4, CC.metric.tensor i z u v =
          S.metricData.metric.tensor (f z) (J u) (J v)) ∧ Bijective J := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu
    _X inc g CC T P i z hz r he ht f hf
  have hβ : w.Q.D7.charts.beta = w.B.gamma := w.Q.D11.betaEq.trans w.beta_eq
  have hshortβ : ∀ β : ℝ, w.Q.D7.charts.beta = β →
      ∀ r' : retainedOriginalOpen x d S.completion β,
      T.projection i z = retainedOriginalInclusion x d S.completion β r' →
      actualAttachedTime d.disk (retainedOriginalAmbientPoint x d S.completion β r') ≤ 2 →
      ∃ k, w.Q.D7.charts.finite.index i = Sum.inr (Sum.inr k) := by
    intro β h r' hp ht'
    subst β
    exact KnotHolonomy.ProofExecution20261113.OriginalShortTimeExcludesBothNormalizedCapCharts.shortTimeIndexIsRetained
      x d n S hn w.Q.D7.charts.beta r' ht' (w.Q.D7.charts.finite.index i) z hp
  have hi := hshortβ w.B.gamma hβ r he ht
  exact selected_isometry x d n S hn w.Q.D7 w.Q.g w.Q.D11.retainedTwoSlots
    w.B.gamma hβ i hi z hz f hf (CC.metric.tensor i z)
    (congrFun (congrFun w.Q.D8.actualTensor i) z) (CC.metric.positive i z hz)

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
    letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let _X := ActualTwoCapAttachment x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    letI := S.completion.ambientCharts
    let T := CC.atlas
    let P := ASDGeometry.Complement S.completion
    ∀ (i : T.Chart) (z : Model 4), z ∈ T.domain i →
      ∀ r, T.projection i z = inc r → actualAttachedTime d.disk (g r) ≤ 2 →
      ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r', T.projection i y = inc r' ∧ g r' = (f y).val) →
        let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        (∀ u v : Model 4, CC.metric.tensor i z u v =
          S.metricData.metric.tensor (f z) (J u) (J v)) ∧ Bijective J := selectedShortChartsArePhysicalIsometries.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSelectedShortChartsArePhysicalIsometries
