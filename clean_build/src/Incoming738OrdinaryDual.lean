import Incoming738MetricLowerBound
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
open SourceActualTwoCapComplement SourceActualIncomingNativeCapGauge001 SourceActualIncomingOrdinaryCover001
open SourceActualIncomingMetricRestriction001 SourceActualIncomingMetricDescent001 SourcePartialMetricPullback001
universe u

theorem incoming738_ordinary_dual_transfer (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hn : 0<n)
    (F f : incomingCapBall → ℝ) (sF : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F)
    (pull : ∀ q,f (incomingNativeBallMap n q)=F q) (K : ℝ)
    (bd : ∀ q v, abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F q v) ≤
      K*Real.sqrt (incomingGlobalTensor x d S hn q v v)) :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : incomingComplementOpen => f q.val) ∧
    ∀ q v, abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (fun q : incomingComplementOpen => f q.val) q v) ≤
      K*Real.sqrt (incomingDownstairsTensor x d S hn q v v) := by
  let Fu := fun q : incomingComplementOpen => F q.val
  let fd := fun q : incomingComplementOpen => f q.val
  have sFu : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Fu := sF.comp contMDiff_subtype_val
  have po (q : incomingComplementOpen) : fd (actualIncomingNativeCapProjection n q)=Fu q := pull q.val
  have upbound (p : incomingComplementOpen) (v : TangentSpace (𝓡 4) p) :
      abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) Fu p v) ≤ K*Real.sqrt (incomingUpstairsTensor x d S hn p v v) := by
    have der := mfderiv_comp p ((sF p.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I:=𝓡 4) (n:=1) p).mdifferentiableAt (by simp))
    have ev := congrArg (fun L => L v) der
    change mfderiv (𝓡 4) 𝓘(ℝ,ℝ) Fu p v = _ at ev
    rw [ev]
    exact bd p.val (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingComplementOpen → incomingCapBall) p v)
  have loc (y : incomingComplementOpen) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ fd y ∧
      ∀ v, abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) fd y v) ≤ K*Real.sqrt (incomingDownstairsTensor x d S hn y v v) := by
    obtain ⟨a,hy⟩ := actualIncomingOrdinaryProjectionChart_target_cover n hn y
    let e := actualIncomingOrdinaryProjectionChart n hn a
    have sinv : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm y :=
      (e.contMDiffOn_invFun y hy).contMDiffAt (e.open_target.mem_nhds hy)
    have eqc : fd =ᶠ[𝓝 y] (Fu ∘ e.symm) := by
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      calc
        fd z = fd (e (e.symm z)) := congrArg fd (e.right_inv hz).symm
        _ = Fu (e.symm z) := by
          have he := congrFun (actualIncomingOrdinaryProjectionChart_toFun n hn a) (e.symm z)
          rw [he]
          exact po _
    refine ⟨((sFu (e.symm y)).comp y sinv).congr_of_eventuallyEq eqc,?_⟩
    intro v
    have der := (eqc.mfderiv_eq (I:=𝓡 4) (I':=𝓘(ℝ,ℝ))).trans
      (mfderiv_comp y ((sFu (e.symm y)).mdifferentiableAt (by simp)) (sinv.mdifferentiableAt (by simp)))
    have ev := congrArg (fun L => L v) der
    rw [ev,incomingDownstairsTensor_on x d S hn a y hy]
    exact upbound (e.symm y) (mfderiv (𝓡 4) (𝓡 4) e.symm y v)
  exact ⟨fun q => (loc q).1,fun q => (loc q).2⟩
#print axioms incoming738_ordinary_dual_transfer
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
