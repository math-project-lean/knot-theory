import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricRefinement002
import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapActualPhysicalMeasure006

/-!
Joint same-witness ordinary metric and finite physical measure. One original-S
cap tuple g,sigma,nuOut,W,V is exposed, then one positive gamma is chosen below
its metric and measure refinement widths. The metric is on the literal ordinary
divisor complement M; the physical measure is on the literal full attachment X.
This is not a full-axis orbifold metric theorem and does not identify mu with
the smooth ordinary metric volume of gX. No new SOURCE supplier premise is used.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

/-- Physical provenance tied to the EXPOSED metric and measure witnesses.
There is no hidden choice of a second g,sigma,W,V. -/
def ActualOutgoingPhysicalTuple (hn : 0 < n) (k : Circle)
    (g : ∀ z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nuOut : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (V : TopologicalSpace.Opens ClosedBall4) : Prop :=
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  (∀ z, ∀ a b : TangentSpace (𝓡∂ 4) z, g z a b = g z b a) ∧
  (∀ z, ∀ a : TangentSpace (𝓡∂ 4) z, a ≠ 0 → 0 < g z a a) ∧
  ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => g z.proj z.2 z.2) ∧
  (∀ z, ∀ a b : TangentSpace (𝓡∂ 4) z,
    g (capFilledPositiveDeck x d n z)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z a)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z b) = g z a b) ∧
    IsFiniteMeasure sigma ∧
    Measure.map (capFilledPositiveDeck x d n) sigma = sigma ∧
    (∀ p, sigma.restrict (chartAt (EuclideanHalfSpace 4) p).source =
      cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p) ∧
    nuOut = normalizedCoverMeasure n (capBranchedProjection x d n) sigma ∧
    IsFiniteMeasure nuOut ∧
    (n : ℝ≥0∞) • nuOut = Measure.map (capBranchedProjection x d n) sigma ∧
    (∀ f : ClosedBall4 → ℝ≥0∞, Measurable f →
      (n : ℝ≥0∞) * (∫⁻ y, f y ∂nuOut) = ∫⁻ z, f (capBranchedProjection x d n z) ∂sigma) ∧
      capProjectedBoundary x d n ⊆ W ∧
      (W : Set (CapFilledCarrier x d n)) ⊆ capMatchedCollarOpen x d n hn ∧
      (∀ z, capFilledPositiveDeck x d n z ∈ W ↔ z ∈ W) ∧
      (∀ y : ClosedBall4, ‖y.val‖ = 1 → y ∈ V) ∧
      capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4) ⊆ W ∧
      (∀ z ∈ W, g z = capMatchedCollarTensor x d n hn S k z)

/-- The exact three ordinary piece pullbacks, with the same exposed g. -/
def ActualSameCapMetricRestrictions (hn : 0 < n)
    (g : ∀ z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (gamma : ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion) → Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact fun gX =>
        (∀ (q : outgoingComplementOpen x d) (a b : TangentSpace (𝓡 4) q),
          gX.tensor (outgoingComplementInclusion x d S.completion q)
            (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q a)
            (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q b) =
              actualOutgoingMetricTensor x d n hn g q a b) ∧
        (∀ (q : incomingComplementOpen) (a b : TangentSpace (𝓡 4) q),
          gX.tensor (incomingComplementInclusion x d S.completion q)
            (mfderiv (𝓡 4) (𝓡 4) (incomingComplementInclusion x d S.completion) q a)
            (mfderiv (𝓡 4) (𝓡 4) (incomingComplementInclusion x d S.completion) q b) =
              incomingDownstairsTensor x d S hn q a b) ∧
        (∀ (q : retainedOriginalComplementOpen x d S.completion gamma)
            (a b : TangentSpace (𝓡 4) q),
          gX.tensor (retainedOriginalComplementInclusion x d S.completion gamma q)
            (mfderiv (𝓡 4) (𝓡 4) (retainedOriginalComplementInclusion x d S.completion gamma) q a)
            (mfderiv (𝓡 4) (𝓡 4) (retainedOriginalComplementInclusion x d S.completion gamma) q b) =
              S.metricData.metric.tensor (actualRetainedOriginalPoint x d n S gamma q)
                (mfderiv (𝓡 4) (𝓡 4) (actualRetainedOriginalPoint x d n S gamma) q a)
                (mfderiv (𝓡 4) (𝓡 4) (actualRetainedOriginalPoint x d n S gamma) q b))

/-- The metric and physical measure are constructed jointly from ONE original
cap tuple. All original-S data and all literal maps are held fixed. -/
theorem exists_actualTwoCap_metric_measure_same_witness
    (hS : S.GeometryConditions) (hn : 0 < n) (k : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (g : ∀ z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nuOut : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4) (gamma : ℝ)
      (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion))
      (mu : Measure (ActualTwoCapAttachment x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nuOut W V ∧
      0 < gamma ∧ gamma < capAttachmentWidth x d ∧
      gamma ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g gamma gX ∧
      mu = actualDirectPhysicalMeasure x d S gamma nuOut (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧
      mu.restrict (actualMeasureOutgoing x d S.completion) =
        actualOutgoingMeasureOnX x d S.completion nuOut ∧
      mu.restrict (actualMeasureIncoming x d S.completion) =
        actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn) ∧
      mu.restrict (range (retainedOriginalInclusion x d S.completion gamma)) =
        actualRetainedOriginalMeasureOnX x d S gamma := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g, hgs, hgp, hgsmooth, hgdeck, _, _, _, sigma, hsigmafinite,
    hsigmadeck, hsigma, _, nuOut, hnuOut, hnuOutfinite, hscale, hintegral,
    W, V, hboundary, hWU, hWdeck, hV, hVW, hgW, _⟩ :=
    exists_capInvariantMatchedMetric_quotient_neighborhood x d n hn S hS k
  obtain ⟨betaMetric, hbetaMetric, hbetaMetricWidth, hbetaMetricIncoming, hmetric⟩ :=
    exists_actualTwoCapSmoothMetric_same_neighborhood_refinement x d n hn S hS k
      g hgs hgp hgsmooth hgdeck W V hV hVW hgW
  obtain ⟨betaMeasure, hbetaMeasure, hbetaMeasureWidth, hseamOut⟩ :=
    exists_actualOutgoing_measure_sameV_refinement x d n hn S hS k
      g sigma hsigma W V hV hWU hVW hgW
  let gamma : ℝ := min betaMetric (min betaMeasure (incomingMetricUniformWidth x d)) / 2
  have hmin : 0 < min betaMetric (min betaMeasure (incomingMetricUniformWidth x d)) :=
    lt_min hbetaMetric (lt_min hbetaMeasure (incomingMetricUniformWidth_pos x d))
  have hgamma : 0 < gamma := div_pos hmin (by norm_num)
  have hgammaMin : gamma ≤ min betaMetric (min betaMeasure (incomingMetricUniformWidth x d)) := by
    dsimp [gamma]
    linarith
  have hgammaMetric : gamma ≤ betaMetric := hgammaMin.trans (min_le_left _ _)
  have hgammaRest : gamma ≤ min betaMeasure (incomingMetricUniformWidth x d) :=
    hgammaMin.trans (min_le_right _ _)
  have hgammaMeasure : gamma ≤ betaMeasure := hgammaRest.trans (min_le_left _ _)
  have hgammaIncoming : gamma ≤ incomingMetricUniformWidth x d :=
    hgammaRest.trans (min_le_right _ _)
  obtain ⟨gX, hgXout, hgXin, hgXoriginal⟩ := hmetric gamma hgamma hgammaMetric
  have hseamOut' : (actualOutgoingMeasureOnX x d S.completion nuOut).restrict
      (range (retainedOriginalInclusion x d S.completion gamma)) =
      (actualRetainedOriginalMeasureOnX x d S gamma).restrict
        (actualMeasureOutgoing x d S.completion) := by
    rw [hnuOut]
    exact hseamOut gamma hgamma hgammaMeasure
  have hseamIn := actualIncomingNormalizedMeasure_restrict_samePhysical x d S hS hn
    gamma hgammaIncoming
  letI : IsFiniteMeasure nuOut := hnuOutfinite
  letI : IsLocallyFiniteMeasure (incomingActualPhysicalMeasure x d S hn) :=
    incomingActualPhysicalMeasure_locallyFinite x d S hS hn
  let mu := actualDirectPhysicalMeasure x d S gamma nuOut (incomingActualPhysicalMeasure x d S hn)
  refine ⟨g, sigma, nuOut, W, V, gamma, gX, mu, ?_, hgamma,
    hgammaMetric.trans_lt hbetaMetricWidth, hgammaIncoming, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨hgs, hgp, hgsmooth, hgdeck, hsigmafinite, hsigmadeck,
      hsigma, hnuOut, hnuOutfinite, hscale, hintegral, hboundary, hWU,
      hWdeck, hV, hVW, hgW⟩
  · exact ⟨hgXout, hgXin, hgXoriginal⟩
  · exact actualDirectPhysicalMeasure_finite x d S hS gamma hgamma nuOut
      (incomingActualPhysicalMeasure x d S hn) hseamOut' hseamIn
  · exact actualDirectPhysicalMeasure_restrict_outgoing x d S gamma nuOut
      (incomingActualPhysicalMeasure x d S hn)
  · exact actualDirectPhysicalMeasure_restrict_incoming x d S gamma nuOut
      (incomingActualPhysicalMeasure x d S hn)
  · exact actualDirectPhysicalMeasure_restrict_original x d S gamma hgamma nuOut
      (incomingActualPhysicalMeasure x d S hn) hseamOut' hseamIn

#print axioms ActualOutgoingPhysicalTuple
#print axioms ActualSameCapMetricRestrictions
#print axioms exists_actualTwoCap_metric_measure_same_witness
end KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
