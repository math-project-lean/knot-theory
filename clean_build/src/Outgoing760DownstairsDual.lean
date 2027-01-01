import Outgoing760DownstairsSmooth
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001

open KnotHolonomy.ContractRevision20261109
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledCompact SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod

open SourceCapPuncturedProjection SourceActualCapEvenlyCovered SourceActualCapCyclicCover
open SourceActualCapProjectionMetric001 SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement


theorem outgoing760_downstairs_dual (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (F : CapFilledCarrier x d n → ℝ) (f : ClosedBall4 → ℝ)
    (g : ∀ _q : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (K : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (_sF : ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ F)
      (_pull : ∀ q,f (capBranchedProjection x d n q)=F q)
      (_deck : ∀ z u v,g (capFilledPositiveDeck x d n z)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v)=g z u v)
      (_bd : ∀ q v,abs (α:=ℝ) (mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) F q v) ≤ K*Real.sqrt (g q v v))
      (q : CapCyclicComplementCover x d n) (v : E4),
      abs (α:=ℝ) (mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) f (capBranchedProjection x d n (capCoverInclusion x d n q)) v) ≤
        K*Real.sqrt (capDownstairsMetric x d n hn g (capBranchedProjection x d n (capCoverInclusion x d n q)) v v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro sF pull deck bd q v
  let a := capCoverInclusion x d n q
  have sf := outgoing760_downstairs_smoothAt x d n hn F f sF pull q
  obtain ⟨u,hu⟩ := (capProjectionTangentEquiv x d n hn q).surjective v
  rw [capProjectionTangentEquiv_apply] at hu
  have eq : f ∘ capBranchedProjection x d n=F := funext pull
  have der := mfderiv_comp a (sf.mdifferentiableAt (by simp))
    ((capBranchedProjection_smoothAt_cover x d n hn q).mdifferentiableAt (by simp))
  rw [eq] at der
  have ev := congrArg (fun L=>L u) der
  change @Eq ℝ (mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) F a u)
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) f (capBranchedProjection x d n a)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) a u)) at ev
  rw [hu] at ev
  have metric := capDownstairsMetric_actual_pullback x d n hn g deck q u u
  rw [hu] at metric
  rw [←ev,metric]
  exact bd a u
#print axioms outgoing760_downstairs_dual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
