import OriginalIncomingAnyOpen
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
theorem originalIncoming_open_hasRegularPoint (U:Set incomingCapBall) (op:IsOpen U)
    (q:incomingCapBall) (hq:q∈U) : ∃ p:incomingCapBall,p∈U ∧ p∉incomingCapDivisor := by
  by_cases hq0 : q∈incomingCapDivisor
  · have ax:incomingNormalCoordinate q.val=0 := (originalIncomingBall_axis_iff q).1 hq0
    obtain ⟨T,ot,eq⟩:=isOpen_induced_iff.mp op
    let W := T ∩ (incomingCapBall:Set E4)
    have inW:q.val∈W := ⟨by change q ∈ Subtype.val ⁻¹' T;rw [eq];exact hq,q.property⟩
    obtain ⟨R,hr,ball⟩:=Metric.isOpen_iff.mp (ot.inter incomingCapBall.isOpen) q.val inW
    let w:ℂ:=(R/2:ℝ)
    have wsmall : ‖w‖<R := by simpa only [w,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)] using half_lt_self hr
    let z:=q.val+incomingNormalEmbedding w
    have zb : z∈Metric.ball q.val R := by
      rw [Metric.mem_ball]; exact (originalIncomingNormalShift_displacement q.val w).trans_lt wsmall
    have zw:=ball zb
    let p:incomingCapBall:=⟨z,zw.2⟩
    have pu:p∈U := by rw [←eq];exact zw.1
    refine ⟨p,pu,?_⟩
    rw [originalIncomingBall_axis_iff]
    change incomingNormalCoordinate (q.val+incomingNormalEmbedding w)≠0
    rw [(originalIncomingNormalShift_readback q.val w).1,ax,zero_add]
    dsimp only [w]; exact_mod_cast (half_pos hr).ne'
  · exact ⟨q,hq,hq0⟩
theorem originalIncoming_regular_dense : Dense (incomingCapDivisorᶜ : Set incomingCapBall) := by
  rw [dense_iff_inter_open]
  intro U op nonempty
  obtain ⟨q,hq⟩ := nonempty
  obtain ⟨p,pu,pn⟩ := originalIncoming_open_hasRegularPoint U op q hq
  exact ⟨p,pu,pn⟩
#print axioms originalIncoming_regular_dense
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
