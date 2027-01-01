import Outgoing760DownstairsDual
import Outgoing760OrdinaryFibre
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


theorem outgoing760_ordinary_dual (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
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
      , ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (f ∘ actualOutgoingClosedBallPoint x d) ∧
      ∀ q v, abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (f ∘ actualOutgoingClosedBallPoint x d) q v) ≤
        K*Real.sqrt (actualOutgoingMetricTensor x d n hn g q v v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro sF pull deck bd
  have loc (y : outgoingComplementOpen x d) :
      ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ f (actualOutgoingClosedBallPoint x d y) ∧
      ∀ v,abs (α:=ℝ) (mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) f (actualOutgoingClosedBallPoint x d y) v) ≤
        K*Real.sqrt (capDownstairsMetric x d n hn g (actualOutgoingClosedBallPoint x d y) v v) := by
    obtain ⟨q,hq⟩ := outgoing760_ordinary_fibre x d n y
    rw [←hq]
    exact ⟨outgoing760_downstairs_smoothAt x d n hn F f sF pull q,
      outgoing760_downstairs_dual x d n hn F f g K sF pull deck bd q⟩
  refine ⟨fun y=>(loc y).1.comp y (actualOutgoingClosedBallPoint_smooth x d y),?_⟩
  intro y v
  have der := mfderiv_comp y ((loc y).1.mdifferentiableAt (by simp))
    ((actualOutgoingClosedBallPoint_smooth x d y).mdifferentiableAt (by simp))
  have ev := congrArg (fun L=>L v) der
  rw [ev,actualOutgoingMetricTensor_apply]
  exact (loc y).2 _
#print axioms outgoing760_ordinary_dual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
