import OriginalIncoming727PhysicalTwoSided
import Incoming712RawFamilyTube
import Incoming713ActualConnector
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

theorem originalIncoming727RelativePhysicalTwoSided (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (center : incomingCapBall)
    (V : Set E4) (ov : IsOpen V) (vball : V⊆(incomingCapBall : Set E4)) (m:ℕ) (c : Fin m → ℝ → AxisNormalBox)
    (sc : ∀ i t,t∈Icc (0:ℝ) 1→ContDiffAt ℝ 1 (c i) t)
    (inside : ∀ i t,t∈Icc (0:ℝ) 1→incomingOrderedBlockF (c i t)∈V)
    (p q : AxisNormalBox)
    (pin : incomingOrderedBlockF p∈V)
    (qin : incomingOrderedBlockF q∈V)
    (hp : incomingNormalCoordinate (incomingOrderedBlockF p)≠0)
    (hq : incomingNormalCoordinate (incomingOrderedBlockF q)≠0)
    (eps : ℝ) (he : 0<eps) :
    let I := 𝓘(ℝ,E4)
    let G := incomingGlobalTensor x d S hn
    let e := (openInclusionPartialDiffeomorph I incomingCapBall center).toPartialEquiv
    let F := incomingOrderedBlockF
    ∃ R : ℝ,0<R ∧
      (∀ w∈Metric.ball (0:AxisNormalPlane) R,
        (∀ i t,F (rawPieceCutoff (c i) t)+normalOffset F w∈V) ∧
        (∀ t,connectorCutoffCoordinate (F p) (normalOffset F) w t∈V) ∧
        (∀ t,connectorCutoffCoordinate (F q) (normalOffset F) w t∈V)) ∧
      ∃ w : AxisNormalPlane, ‖w‖<R ∧
      |connectorCost I G e F p w + connectorCost I G e F q w +
        (∑ i,shiftedCost I G e F (rawPieceCutoff (c i)) w) -
        (∑ i,physicalChartLength I G e (fun t=>F (c i t)))|<eps ∧
      (∀ i,∀ t∈Icc (0:ℝ) 1,incomingNormalCoordinate (F (rawPieceCutoff (c i) t)+F (0,w))≠0) ∧
      (∀ t∈Icc (0:ℝ) 1,incomingNormalCoordinate (F (p+t • (0,w)))≠0) ∧
      (∀ t∈Icc (0:ℝ) 1,incomingNormalCoordinate (F (q+(1-t) • (0,w)))≠0) := by
  let I := 𝓘(ℝ,E4)
  let G := incomingGlobalTensor x d S hn
  let e := openInclusionPartialDiffeomorph I incomingCapBall center
  let F := incomingOrderedBlockF
  have et : e.toPartialEquiv.target=(incomingCapBall : Set E4) :=
    openInclusionPartialDiffeomorph_target I incomingCapBall center
  have ot : IsOpen e.toPartialEquiv.target := by rw [et]; exact incomingCapBall.isOpen
  have cg := (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous
  have rawreg (i : Fin m) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ContMDiffAt 𝓘(ℝ,ℝ) I 1 (fun s=>e.toPartialEquiv.symm (F (c i s))) t := by
    have mem : F (c i t)∈e.toPartialEquiv.target := by rw [et]; exact vball (inside i t ht)
    have outer := ((e.contMDiffOn_invFun _ mem).contMDiffAt (ot.mem_nhds mem)).of_le (by simp : (1:ℕ∞ω)≤∞)
    have inner : ContDiffAt ℝ 1 (fun s=>F (c i s)) t := F.contDiff.contDiffAt.comp t (sc i t ht)
    exact outer.comp t inner.contMDiffAt
  have eqi (i : Fin m) :
      physicalChartLength I G e.toPartialEquiv (fun t=>F (rawPieceCutoff (c i) t)) =
      physicalChartLength I G e.toPartialEquiv (fun t=>F (c i t)) :=
    smoothReparam_physicalLength_eq I G cg (fun t=>e.toPartialEquiv.symm (F (c i t))) (rawreg i)
  obtain ⟨R,hr,tube⟩ := rawFiniteFamily_uniformTube F V ov m c
    (fun i t ht=>(sc i t ht).continuousAt.continuousWithinAt) inside p q pin qin
  have balltube : ∀ w∈Metric.ball (0:AxisNormalPlane) R,
      (∀ i t,F (rawPieceCutoff (c i) t)+normalOffset F w∈(incomingCapBall : Set E4)) ∧
      (∀ t,connectorCutoffCoordinate (F p) (normalOffset F) w t∈(incomingCapBall : Set E4)) ∧
      (∀ t,connectorCutoffCoordinate (F q) (normalOffset F) w t∈(incomingCapBall : Set E4)) := by
    intro w hw
    exact ⟨fun i t=>vball ((tube w hw).1 i t),
      fun t=>vball ((tube w hw).2.1 t),fun t=>vball ((tube w hw).2.2 t)⟩
  obtain ⟨w,hw,bd,av,cp,cq⟩ := originalIncoming727PhysicalTwoSided x d S hS hn center m
    (fun i=>rawPieceCutoff (c i)) (fun i=>rawPieceCutoff_global (c i) (sc i))
    p q hp hq R hr balltube eps he
  have eqsum : (∑ i,physicalChartLength I G e.toPartialEquiv (fun t=>F (rawPieceCutoff (c i) t))) =
      ∑ i,physicalChartLength I G e.toPartialEquiv (fun t=>F (c i t)) :=
    Finset.sum_congr rfl (fun i _=>eqi i)
  rw [eqsum] at bd
  exact ⟨R,hr,tube,w,hw,bd,av,cp,cq⟩
#print axioms originalIncoming727RelativePhysicalTwoSided
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
