import KnotHolonomy.ContractRevision20261109.SourceActualCapQuotientNeighborhood
import KnotHolonomy.ContractRevision20261111.SourceActualOutgoingMeasureSeam004
import KnotHolonomy.ContractRevision20261111.SourceActualIncomingMeasureSeam005
import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapDirectFiniteMeasure001

/-!
Actual finite physical measure on the SAME compact two-cap attachment, supplied
from the original geometry and positive sheet number. The outgoing measure is
obtained by deconstructing the actual invariant cap metric/volume tuple, and
the incoming measure is the actual normalized incoming metric volume. A single
positive width satisfies both physical seam laws. No seam or metric-existence
assumption is added to the original SOURCE input. Analytic contracts remain open.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261111.SourceActualTwoCapActualPhysicalMeasure006
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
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
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)

/-- Explicit physical provenance for the outgoing cap measure: a positive smooth
invariant metric, its invariant chart volume, the literal normalized projection,
and the SAME matching neighborhoods. This rules out an arbitrary cap surrogate. -/
def ActualOutgoingPhysicalData (hn : 0 < n) (k : Circle) (nuOut : Measure ClosedBall4) : Prop :=
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  ∃ g : ∀ z : CapFilledCarrier x d n,
      TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ,
    (∀ z, ∀ a b : TangentSpace (𝓡∂ 4) z, g z a b = g z b a) ∧
    (∀ z, ∀ a : TangentSpace (𝓡∂ 4) z, a ≠ 0 → 0 < g z a a) ∧
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => g z.proj z.2 z.2) ∧
    (∀ z, ∀ a b : TangentSpace (𝓡∂ 4) z,
      g (capFilledPositiveDeck x d n z)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z a)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z b) = g z a b) ∧
    ∃ sigma : Measure (CapFilledCarrier x d n),
      IsFiniteMeasure sigma ∧
      Measure.map (capFilledPositiveDeck x d n) sigma = sigma ∧
      (∀ p, sigma.restrict (chartAt (EuclideanHalfSpace 4) p).source =
        cornerChartMeasure (𝓡∂ 4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p) ∧
      nuOut = normalizedCoverMeasure n (capBranchedProjection x d n) sigma ∧
      IsFiniteMeasure nuOut ∧
      (n : ℝ≥0∞) • nuOut = Measure.map (capBranchedProjection x d n) sigma ∧
      (∀ f : ClosedBall4 → ℝ≥0∞, Measurable f →
        (n : ℝ≥0∞) * (∫⁻ y, f y ∂nuOut) = ∫⁻ z, f (capBranchedProjection x d n z) ∂sigma) ∧
      ∃ W : TopologicalSpace.Opens (CapFilledCarrier x d n),
      ∃ V : TopologicalSpace.Opens ClosedBall4,
        capProjectedBoundary x d n ⊆ W ∧
        (W : Set (CapFilledCarrier x d n)) ⊆ capMatchedCollarOpen x d n hn ∧
        (∀ z, capFilledPositiveDeck x d n z ∈ W ↔ z ∈ W) ∧
        (∀ y : ClosedBall4, ‖y.val‖ = 1 → y ∈ V) ∧
        capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4) ⊆ W ∧
        (∀ z ∈ W, g z = capMatchedCollarTensor x d n hn S k z)

/-- One actual finite measure on the literal same X, with all three physical
restrictions. The two seams and the cap tuple are constructed, not assumed. -/
theorem exists_actualTwoCap_actualPhysicalMeasure
    (hS : S.GeometryConditions) (hn : 0 < n) (k : Circle) :
    ∃ (gamma : ℝ) (nuOut : Measure ClosedBall4)
      (mu : Measure (ActualTwoCapAttachment x d S.completion)),
      0 < gamma ∧ gamma < capAttachmentWidth x d ∧
      gamma ≤ incomingMetricUniformWidth x d ∧
      ActualOutgoingPhysicalData x d S hn k nuOut ∧
      mu = actualDirectPhysicalMeasure x d S gamma nuOut (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧
      mu.restrict (actualMeasureOutgoing x d S.completion) =
        actualOutgoingMeasureOnX x d S.completion nuOut ∧
      mu.restrict (actualMeasureIncoming x d S.completion) =
        actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn) ∧
      mu.restrict (range (retainedOriginalInclusion x d S.completion gamma)) =
        actualRetainedOriginalMeasureOnX x d S gamma := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  obtain ⟨g, hgs, hgp, hgsmooth, hgdeck, _, _, _, sigma, hsigmafinite,
    hsigmadeck, hsigma, _, nuOut, hnuOut, hnuOutfinite, hscale, hintegral,
    W, V, hboundary, hWU, hWdeck, hV, hVW, hgW, _⟩ :=
    exists_capInvariantMatchedMetric_quotient_neighborhood x d n hn S hS k
  obtain ⟨beta, hbeta, hbetawidth, hseamOut⟩ :=
    exists_actualOutgoing_measure_sameV_refinement x d n hn S hS k
      g sigma hsigma W V hV hWU hVW hgW
  let gamma : ℝ := min beta (incomingMetricUniformWidth x d) / 2
  have hmin : 0 < min beta (incomingMetricUniformWidth x d) :=
    lt_min hbeta (incomingMetricUniformWidth_pos x d)
  have hgamma : 0 < gamma := div_pos hmin (by norm_num)
  have hgammaMin : gamma ≤ min beta (incomingMetricUniformWidth x d) := by
    dsimp [gamma]
    linarith
  have hgammaBeta : gamma ≤ beta := hgammaMin.trans (min_le_left _ _)
  have hgammaIncoming : gamma ≤ incomingMetricUniformWidth x d :=
    hgammaMin.trans (min_le_right _ _)
  have hseamOut' : (actualOutgoingMeasureOnX x d S.completion nuOut).restrict
      (range (retainedOriginalInclusion x d S.completion gamma)) =
      (actualRetainedOriginalMeasureOnX x d S gamma).restrict
        (actualMeasureOutgoing x d S.completion) := by
    rw [hnuOut]
    exact hseamOut gamma hgamma hgammaBeta
  have hseamIn := actualIncomingNormalizedMeasure_restrict_samePhysical x d S hS hn
    gamma hgammaIncoming
  letI : IsFiniteMeasure nuOut := hnuOutfinite
  letI : IsLocallyFiniteMeasure (incomingActualPhysicalMeasure x d S hn) :=
    incomingActualPhysicalMeasure_locallyFinite x d S hS hn
  let mu := actualDirectPhysicalMeasure x d S gamma nuOut (incomingActualPhysicalMeasure x d S hn)
  refine ⟨gamma, nuOut, mu, hgamma, hgammaBeta.trans_lt hbetawidth,
    hgammaIncoming, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨g, hgs, hgp, hgsmooth, hgdeck, sigma, hsigmafinite, hsigmadeck,
      hsigma, hnuOut, hnuOutfinite, hscale, hintegral, W, V, hboundary, hWU,
      hWdeck, hV, hVW, hgW⟩
  · exact actualDirectPhysicalMeasure_finite x d S hS gamma hgamma nuOut
      (incomingActualPhysicalMeasure x d S hn) hseamOut' hseamIn
  · exact actualDirectPhysicalMeasure_restrict_outgoing x d S gamma nuOut
      (incomingActualPhysicalMeasure x d S hn)
  · exact actualDirectPhysicalMeasure_restrict_incoming x d S gamma nuOut
      (incomingActualPhysicalMeasure x d S hn)
  · exact actualDirectPhysicalMeasure_restrict_original x d S gamma hgamma nuOut
      (incomingActualPhysicalMeasure x d S hn) hseamOut' hseamIn

#print axioms ActualOutgoingPhysicalData
#print axioms exists_actualTwoCap_actualPhysicalMeasure
end KnotHolonomy.ContractRevision20261111.SourceActualTwoCapActualPhysicalMeasure006
