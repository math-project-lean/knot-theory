import Incoming738DownstairsSeparator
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

theorem incoming738_separator_orbit_lower (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)
    (hS : S.GeometryConditions) (hn : 0<n) (a b : incomingCapBall)
    (F : incomingCapBall → ℝ) (sF : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F)
    (inv : ∀ q,F (incomingMetricDeck n 1 q)=F q) (fa : F a=0) (fb : F b=1)
    (K : ℝ) (hK : 0<K)
    (bd : ∀ q v, abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F q v) ≤ K*Real.sqrt (incomingGlobalTensor x d S hn q v v)) :
    ENNReal.ofReal (1/K) ≤ finiteDeckDistance n (incomingMetricDeck n 1)
      (ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) univ) a b := by
  unfold finiteDeckDistance
  apply le_iInf
  intro j
  unfold ambientIntrinsic
  apply le_iInf
  intro l
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hK).mpr
  have h := (ambientPath_scalar_budget (𝓡 4)
    (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous F (sF.of_le (by simp)) K hK.le bd univ
    (fun q hq=>False.elim (hq (mem_univ q))) l.property).1
  rw [incoming738_invariant_iterate n F inv j.val b,fa,fb] at h
  nlinarith

theorem incoming738_actual_metric_separator (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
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
      ENNReal.ofReal (1/K) ≤ D.toEMetricSpace.edist (incomingNativeBallMap n a) (incomingNativeBallMap n b) := by
  obtain ⟨F,f,sF,cf,pull,inv,fa,fb,C,hC,out,K,hK,bd⟩ := incoming738_downstairs_separator x d S hS hn a b different
  obtain ⟨D,metric,top,_⟩ := originalIncomingOrbitMetricRealization x d S hS hn
  refine ⟨D,F,f,C,K,top,metric,sF,cf,pull,inv,fa,fb,hC,out,hK,bd,
    ENNReal.ofReal_pos.mpr (one_div_pos.mpr hK),?_⟩
  rw [metric]
  apply incoming738_separator_orbit_lower x d S hS hn a b F sF inv _ _ K hK bd
  · rw [←pull,fa]
  · rw [←pull,fb]
#print axioms incoming738_separator_orbit_lower
#print axioms incoming738_actual_metric_separator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
