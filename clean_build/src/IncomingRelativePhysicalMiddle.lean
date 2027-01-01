import OriginalJoinedTransformed
import IncomingRelativeShiftedLeg
import Incoming714RelativePhysicalPerturbation
import GloballyRegularOriginalLegs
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
theorem incomingRelativeMiddleAndBudget (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (V : Set E4) (ov : IsOpen V) (vball : V⊆(incomingCapBall : Set E4))
    (a b : incomingCapBall) (avV : a.val∈V) (bvV : b.val∈V) (ha : a∉incomingCapDivisor) (hb : b∉incomingCapDivisor)
    {l:ℝ} (path : ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (Subtype.val ⁻¹' V : Set incomingCapBall) a b l)
    (eps:ℝ) (he:0<eps) :
    let I:=𝓘(ℝ,E4)
    let G:=incomingGlobalTensor x d S hn
    let e:=(openInclusionPartialDiffeomorph I incomingCapBall a).toPartialEquiv
    let F:=incomingOrderedBlockF
    let B:=incomingOrderedBlockEquiv.symm
    ∃ (w:AxisNormalPlane) (k:ℝ),
      ambientPathLength I G {z : incomingCapBall | z.val∈V ∧ z∉incomingCapDivisor}
        (e.symm (a.val+normalOffset F w)) (e.symm (b.val+normalOffset F w)) k ∧
      connectorCost I G e F (B a.val) w + connectorCost I G e F (B b.val) w + k<l+eps ∧
      (∀ t,connectorCutoffCoordinate a.val (normalOffset F) w t∈V) ∧
      (∀ t,connectorCutoffCoordinate b.val (normalOffset F) w t∈V) ∧
      (∀ s∈Icc (0:ℝ) 1,incomingNormalCoordinate (a.val+s • normalOffset F w)≠0) ∧
      (∀ s∈Icc (0:ℝ) 1,incomingNormalCoordinate (b.val+s • normalOffset F w)≠0) := by
  let I:=𝓘(ℝ,E4)
  let G:=incomingGlobalTensor x d S hn
  let e:=(openInclusionPartialDiffeomorph I incomingCapBall a).toPartialEquiv
  let F:=incomingOrderedBlockF
  let B:=incomingOrderedBlockEquiv.symm
  have inv (v:E4) : F (B v)=v := incomingOrderedBlockEquiv.apply_symm_apply v
  have cg := (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous
  obtain ⟨L,hL,len,reg⟩:=trueCompetitor_normalizedFiniteLegs I G cg (Subtype.val ⁻¹' V : Set incomingCapBall) path
  let C:=fun i : Fin L.length => incomingCoordPiece (L.get i)
  have cs (i : Fin L.length) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : ContDiffAt ℝ 1 (C i) t :=
    incomingCoordPiece_smooth _ t ((reg _ (List.get_mem L i)).1 t)
  have ins (i : Fin L.length) (t:ℝ) (_ht:t∈Icc (0:ℝ) 1) : F (C i t)∈V := by
    change incomingOrderedBlockF (incomingCoordPiece (L.get i) t)∈_
    rw [incomingCoordPiece_back]
    obtain ⟨K,_,sub,ran⟩:=(reg _ (List.get_mem L i)).2
    exact sub (ran ⟨t,rfl⟩)
  have pna : incomingNormalCoordinate (F (B a.val))≠0 := by
    rw [inv];exact fun h=>ha ((originalIncomingBall_axis_iff _).2 h)
  have pnb : incomingNormalCoordinate (F (B b.val))≠0 := by
    rw [inv];exact fun h=>hb ((originalIncomingBall_axis_iff _).2 h)
  obtain ⟨R,_,tube,w,hw,bd,av,ca,cb⟩:= originalIncomingRelativeRawPhysicalPerturbation x d S hS hn a V ov vball _ C cs ins
    (B a.val) (B b.val) ((inv a.val).symm ▸ avV) ((inv b.val).symm ▸ bvV) pna pnb eps he
  obtain ⟨ut,ua,ub⟩:=tube w (by simpa only [Metric.mem_ball,dist_zero_right] using hw)
  let k := fun c : ℝ→incomingCapBall => shiftedCost I G e F (rawPieceCutoff (incomingCoordPiece c)) w
  let f := fun q:incomingCapBall=>e.symm (q.val+normalOffset F w)
  have mid : ambientPathLength I G {z : incomingCapBall | z.val∈V ∧ z∉incomingCapDivisor} (f a) (f b) (L.map k).sum := by
    apply transportedOriginalLegs I G (Subtype.val ⁻¹' V : Set incomingCapBall) {z : incomingCapBall | z.val∈V ∧ z∉incomingCapDivisor} f k hL
    intro c hc
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp hc
    exact incomingRelativeShiftedActualLeg a V vball G _ (fun t _=>(reg _ (List.get_mem L i)).1 t) w (ut i) (av i)
  have base : (∑ i,physicalChartLength I G e (fun t=>F (C i t)))=l := by
    rw [←len,originalListSumFin]
    exact Finset.sum_congr rfl (fun i _=>incomingCoordPiece_actualCost a G (L.get i))
  have total : connectorCost I G e F (B a.val) w + connectorCost I G e F (B b.val) w+(L.map k).sum<l+eps := by
    rw [originalListSumFin,←base]
    exact bd
  have inv' (v:E4) : incomingOrderedBlockF (B v)=v := inv v
  refine ⟨w,_,mid,total,?_,?_,?_,?_⟩
  · simpa only [inv'] using ua
  · simpa only [inv'] using ub
  · intro s hs h
    apply ca s hs
    simpa only [map_add,map_smul,inv',normalOffset] using h
  · intro s hs h
    apply cb (1-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
    simpa only [sub_sub_cancel,map_add,map_smul,inv',normalOffset] using h
#print axioms incomingRelativeMiddleAndBudget
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
