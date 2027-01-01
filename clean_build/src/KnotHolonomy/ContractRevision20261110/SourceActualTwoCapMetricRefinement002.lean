import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapIncomingMetricGlue001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapOutgoingMetricGlue001

/-!
Fixed-cap metric refinement for EVERY sufficiently
small auxiliary collar width. The same g is held fixed throughout; no
measure supplier or full SOURCE obligation is added as an assumption.
The historical draft and original CP003 source are preserved unchanged. The proof only moves
an existing forall-gamma outgoing compatibility through the actual incoming
agreement and existing three-piece assembly. SOURCE epsilon is not changed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricRefinement002
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledDeckSmooth
open SourceCapFullDiskTransition SourceCapMetricBoundaryCoverage SourceCapMatchedCollarMetric
open SourceActualCapInvariantMetric SourceCapProjectionMatchingNeighborhood
open SourceActualCapQuotientMeasure
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open SourceActualTwoCapMetricPieces001 SourceActualTwoCapMetricAssembly001
open SourceActualCapOrdinaryMetric001 SourceActualTwoCapOutgoingMetricGlue001
open SourceActualIncomingMetricDescent001 SourceActualIncomingMetricWindows001
open SourceActualTwoCapIncomingMetricGlue001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)

include hS in
theorem exists_actualTwoCapSmoothMetric_same_cap_refinement (anchor : Circle)
    (g : ∀ z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (hsym : ∀ z u v, g z u v = g z v u)
      (hpos : ∀ z u, u ≠ 0 → 0 < g z u u)
      (hsmooth : ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => g z.proj z.2 z.2))
      (hdeck : ∀ z, ∀ u v : TangentSpace (𝓡∂ 4) z,
        g (capFilledPositiveDeck x d n z)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v) = g z u v)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (hBW : capProjectedBoundary x d n ⊆ W)
      (hmatch : ∀ z ∈ W, g z = capMatchedCollarTensor x d n hn S anchor z),
    ∃ beta : ℝ, 0 < beta ∧ beta < SourceActualCapAttachment.capAttachmentWidth x d ∧
      beta ≤ incomingMetricUniformWidth x d ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ beta →
      ∃ gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion),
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
                (mfderiv (𝓡 4) (𝓡 4) (actualRetainedOriginalPoint x d n S gamma) q b)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hsym hpos hsmooth hdeck W hBW hmatch
  obtain ⟨V, hVboundary, hVW⟩ := capDownstairsMatchingSet_exists x d n hn W hBW
  obtain ⟨betaOut, hbetaOut, hbetaOutWidth, hOutFamily⟩ :=
    exists_actualOutgoingInverseMetric_refinement x d n S hn g hS anchor hdeck W V
      hmatch hVW hVboundary
  let beta : ℝ := min betaOut (incomingMetricUniformWidth x d)
  have hbeta : 0 < beta :=
    lt_min hbetaOut (incomingMetricUniformWidth_pos x d)
  have hbetaOutLe : beta ≤ betaOut := min_le_left _ _
  have hbetaInLe : beta ≤ incomingMetricUniformWidth x d := min_le_right _ _
  have hbetaWidth : beta < SourceActualCapAttachment.capAttachmentWidth x d :=
    lt_of_le_of_lt hbetaOutLe hbetaOutWidth
  refine ⟨beta, hbeta, hbetaWidth, hbetaInLe, ?_⟩
  intro gamma hgamma hgammaBeta
  have hgammaOut : gamma ≤ betaOut := hgammaBeta.trans hbetaOutLe
  have hgammaIn : gamma ≤ incomingMetricUniformWidth x d := hgammaBeta.trans hbetaInLe
  let gOut := actualOutgoingSmoothMetric x d n hn g hdeck hsmooth hsym hpos
  let gIn := incomingDownstairsMetric x d S hS hn
  have hOut : OutgoingRetainedMetricAgreement x d n S gamma gOut :=
    hOutFamily gamma hgamma hgammaOut
  have hIn : IncomingRetainedMetricAgreement x d n S gamma gIn :=
    incomingDownstairsMetric_retained_agreement x d n S hS hn gamma hgammaIn
  let gX := actualTwoCapSmoothMetric x d n S gamma gOut gIn hOut hIn hgamma
  refine ⟨gX, ?_, ?_, ?_⟩
  · exact actualTwoCapSmoothMetric_outgoing x d n S gamma gOut gIn hOut hIn hgamma
  · exact actualTwoCapSmoothMetric_incoming x d n S gamma gOut gIn hOut hIn hgamma
  · exact actualTwoCapSmoothMetric_original x d n S gamma gOut gIn hOut hIn hgamma


/- The same family using the exposed original matching neighborhoods W,V. -/
include hS in
theorem exists_actualTwoCapSmoothMetric_same_neighborhood_refinement (anchor : Circle)
    (g : ∀ z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (hsym : ∀ z u v, g z u v = g z v u)
      (hpos : ∀ z u, u ≠ 0 → 0 < g z u u)
      (hsmooth : ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => g z.proj z.2 z.2))
      (hdeck : ∀ z, ∀ u v : TangentSpace (𝓡∂ 4) z,
        g (capFilledPositiveDeck x d n z)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v) = g z u v)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4)
      (hVboundary : ∀ y : KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4, ‖y.val‖ = 1 → y ∈ V)
      (hVW : capBranchedProjection x d n ⁻¹' (V : Set _) ⊆ W)
      (hmatch : ∀ z ∈ W, g z = capMatchedCollarTensor x d n hn S anchor z),
    ∃ beta : ℝ, 0 < beta ∧ beta < SourceActualCapAttachment.capAttachmentWidth x d ∧
      beta ≤ incomingMetricUniformWidth x d ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ beta →
      ∃ gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion),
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
                (mfderiv (𝓡 4) (𝓡 4) (actualRetainedOriginalPoint x d n S gamma) q b)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hsym hpos hsmooth hdeck W V hVboundary hVW hmatch
  obtain ⟨betaOut, hbetaOut, hbetaOutWidth, hOutFamily⟩ :=
    exists_actualOutgoingInverseMetric_refinement x d n S hn g hS anchor hdeck W V
      hmatch hVW hVboundary
  let beta : ℝ := min betaOut (incomingMetricUniformWidth x d)
  have hbeta : 0 < beta :=
    lt_min hbetaOut (incomingMetricUniformWidth_pos x d)
  have hbetaOutLe : beta ≤ betaOut := min_le_left _ _
  have hbetaInLe : beta ≤ incomingMetricUniformWidth x d := min_le_right _ _
  have hbetaWidth : beta < SourceActualCapAttachment.capAttachmentWidth x d :=
    lt_of_le_of_lt hbetaOutLe hbetaOutWidth
  refine ⟨beta, hbeta, hbetaWidth, hbetaInLe, ?_⟩
  intro gamma hgamma hgammaBeta
  have hgammaOut : gamma ≤ betaOut := hgammaBeta.trans hbetaOutLe
  have hgammaIn : gamma ≤ incomingMetricUniformWidth x d := hgammaBeta.trans hbetaInLe
  let gOut := actualOutgoingSmoothMetric x d n hn g hdeck hsmooth hsym hpos
  let gIn := incomingDownstairsMetric x d S hS hn
  have hOut : OutgoingRetainedMetricAgreement x d n S gamma gOut :=
    hOutFamily gamma hgamma hgammaOut
  have hIn : IncomingRetainedMetricAgreement x d n S gamma gIn :=
    incomingDownstairsMetric_retained_agreement x d n S hS hn gamma hgammaIn
  let gX := actualTwoCapSmoothMetric x d n S gamma gOut gIn hOut hIn hgamma
  refine ⟨gX, ?_, ?_, ?_⟩
  · exact actualTwoCapSmoothMetric_outgoing x d n S gamma gOut gIn hOut hIn hgamma
  · exact actualTwoCapSmoothMetric_incoming x d n S gamma gOut gIn hOut hIn hgamma
  · exact actualTwoCapSmoothMetric_original x d n S gamma gOut gIn hOut hIn hgamma

#print axioms exists_actualTwoCapSmoothMetric_same_cap_refinement
#print axioms exists_actualTwoCapSmoothMetric_same_neighborhood_refinement
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricRefinement002
