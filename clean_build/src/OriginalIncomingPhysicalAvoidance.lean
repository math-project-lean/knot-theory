import PhysicalTubeBudget
import OriginalIncomingOrderedBlocks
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
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u
theorem originalIncomingActualPhysicalPerturbation (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (center : incomingCapBall) (m:ℕ) (c : Fin m → ℝ → AxisNormalBox)
    (sc : ∀ i,ContDiff ℝ 1 (c i)) (p q : AxisNormalBox)
    (hp : incomingNormalCoordinate (incomingOrderedBlockF p)≠0)
    (hq : incomingNormalCoordinate (incomingOrderedBlockF q)≠0)
    (R : ℝ) (hr : 0<R)
    (tube : ∀ w∈Metric.ball (0:AxisNormalPlane) R,
      (∀ i t,incomingOrderedBlockF (c i t)+normalOffset incomingOrderedBlockF w∈(incomingCapBall : Set E4)) ∧
      (∀ t,connectorCutoffCoordinate (incomingOrderedBlockF p) (normalOffset incomingOrderedBlockF) w t∈(incomingCapBall : Set E4)) ∧
      (∀ t,connectorCutoffCoordinate (incomingOrderedBlockF q) (normalOffset incomingOrderedBlockF) w t∈(incomingCapBall : Set E4)))
    (eps : ℝ) (he : 0<eps) :
    let I := 𝓘(ℝ,E4)
    let G := incomingGlobalTensor x d S hn
    let e := (openInclusionPartialDiffeomorph I incomingCapBall center).toPartialEquiv
    let F := incomingOrderedBlockF
    ∃ w : AxisNormalPlane, ‖w‖<R ∧
      connectorCost I G e F p w + connectorCost I G e F q w + (∑ i,shiftedCost I G e F (c i) w) <
        (∑ i,physicalChartLength I G e (fun t=>F (c i t)))+eps ∧
      (∀ i,∀ t∈Icc (0:ℝ) 1,incomingNormalCoordinate (F (c i t)+F (0,w))≠0) ∧
      (∀ t∈Icc (0:ℝ) 1,incomingNormalCoordinate (F (p+t • (0,w)))≠0) ∧
      (∀ t∈Icc (0:ℝ) 1,incomingNormalCoordinate (F (q+(1-t) • (0,w)))≠0) := by
  let I := 𝓘(ℝ,E4)
  let e := openInclusionPartialDiffeomorph I incomingCapBall center
  have et : e.toPartialEquiv.target=(incomingCapBall : Set E4) :=
    openInclusionPartialDiffeomorph_target I incomingCapBall center
  have ud : UniqueMDiffOn I e.toPartialEquiv.target := by
    rw [et]; exact incomingCapBall.isOpen.uniqueMDiffOn
  have cg := (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous
  obtain ⟨w,hw,bd,av,ca,cb⟩ := trueC1AxisBudgetNoCostPremise I _ cg e.toPartialEquiv e.contMDiffOn_invFun ud
    incomingOrderedBlockF m c sc p q (fun h=>hp ((incomingOrderedBlockF_axis_iff p).mpr h))
    (fun h=>hq ((incomingOrderedBlockF_axis_iff q).mpr h)) R hr (by simpa only [et] using tube) eps he
  refine ⟨w,hw,bd,?_,?_,?_⟩
  · intro i t ht h
    exact av i t ht ((incomingOrderedBlockF_shift_axis (c i t) w).mp h)
  · intro t ht h
    exact ca t ht ((incomingOrderedBlockF_axis_iff _).mp h)
  · intro t ht h
    exact cb t ht ((incomingOrderedBlockF_axis_iff _).mp h)
#print axioms originalIncomingActualPhysicalPerturbation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
