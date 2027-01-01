import Incoming738OrdinaryDual
noncomputable section
set_option autoImplicit false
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
universe u

theorem incoming738_actual_separator_complete (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)
    (hS : S.GeometryConditions) (hn : 0<n) (a b : incomingCapBall)
    (different : incomingNativeBallMap n a ≠ incomingNativeBallMap n b) :
    ∃ (D : MetricSpace incomingCapBall) (F f : incomingCapBall → ℝ) (C : Set incomingCapBall) (K : ℝ),
      D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace incomingCapBall) ∧
      (∀ u v,D.toEMetricSpace.edist (incomingNativeBallMap n u) (incomingNativeBallMap n v)=
        finiteDeckDistance n (incomingMetricDeck n 1) (ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) univ) u v) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧ Continuous f ∧
      (∀ q,f (incomingNativeBallMap n q)=F q) ∧
      (∀ q,F (incomingMetricDeck n 1 q)=F q) ∧
      f (incomingNativeBallMap n a)=0 ∧ f (incomingNativeBallMap n b)=1 ∧
      IsCompact C ∧ (∀ q∉C,f q=1) ∧ 0<K ∧
      (∀ q v, abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F q v) ≤ K*Real.sqrt (incomingGlobalTensor x d S hn q v v)) ∧
      0 < ENNReal.ofReal (1/K) ∧
      ENNReal.ofReal (1/K) ≤ D.toEMetricSpace.edist (incomingNativeBallMap n a) (incomingNativeBallMap n b) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : SourceActualTwoCapComplement.incomingComplementOpen => f q.val) ∧
      ∀ q v, abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ)
        (fun q : SourceActualTwoCapComplement.incomingComplementOpen => f q.val) q v) ≤
        K*Real.sqrt (SourceActualIncomingMetricDescent001.incomingDownstairsTensor x d S hn q v v) := by
  obtain ⟨D,F,f,C,K,top,metric,sF,cf,pull,inv,fa,fb,hC,out,hK,bd,pos,lower⟩ :=
    incoming738_actual_metric_separator x d S hS hn a b different
  obtain ⟨sm,down⟩ := incoming738_ordinary_dual_transfer x d S hn F f sF pull K bd
  exact ⟨D,F,f,C,K,top,metric,sF,cf,pull,inv,fa,fb,hC,out,hK,bd,pos,lower,sm,down⟩
#print axioms incoming738_actual_separator_complete
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
