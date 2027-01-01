import Incoming712CutoffEndpoints
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001 SourceOpenInclusionSmooth001

theorem incomingOpenInverse_value (center : incomingCapBall) (z : E4)
    (hz : z∈(incomingCapBall : Set E4)) :
    ((openInclusionPartialDiffeomorph 𝓘(ℝ,E4) incomingCapBall center).symm z).val=z := by
  exact (openInclusionPartialDiffeomorph 𝓘(ℝ,E4) incomingCapBall center).right_inv
    (by simpa only [openInclusionPartialDiffeomorph_target] using hz)

theorem originalIncomingEndpointConnector (center q : incomingCapBall)
    (G : ∀ _z : incomingCapBall,E4 →L[ℝ] E4 →L[ℝ] ℝ) (w : AxisNormalPlane)
    (tube : ∀ t : ℝ,connectorCutoffCoordinate q.val (normalOffset incomingOrderedBlockF) w t∈(incomingCapBall : Set E4))
    (avoid : ∀ s∈Icc (0:ℝ) 1,incomingNormalCoordinate (q.val+s • incomingOrderedBlockF (0,w))≠0) :
    let I := 𝓘(ℝ,E4)
    let e := (openInclusionPartialDiffeomorph I incomingCapBall center).toPartialEquiv
    ambientPathLength I G (incomingCapDivisorᶜ) q (e.symm (q.val+incomingOrderedBlockF (0,w)))
      (connectorCost I G e incomingOrderedBlockF (incomingOrderedBlockEquiv.symm q.val) w) := by
  let I := 𝓘(ℝ,E4)
  let e := openInclusionPartialDiffeomorph I incomingCapBall center
  let F := incomingOrderedBlockF
  let β : ℝ→E4 := connectorCutoffCoordinate q.val (normalOffset F) w
  let α : ℝ→incomingCapBall := fun t=>e.toPartialEquiv.symm (β t)
  have sc : ContDiff ℝ 1 β := contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  have hi : ContMDiffOn I I 1 e.toPartialEquiv.symm e.toPartialEquiv.target :=
    fun z hz=>(e.contMDiffOn_invFun z hz).of_le (by simp)
  have maps : univ⊆β ⁻¹' e.toPartialEquiv.target := by
    intro t _
    rw [openInclusionPartialDiffeomorph_target]
    exact tube t
  have sm : ContMDiff 𝓘(ℝ,ℝ) I 1 α := contMDiffOn_univ.mp (hi.comp sc.contMDiff.contMDiffOn maps)
  have val (t : ℝ) : (α t).val=β t := incomingOpenInverse_value center (β t) (tube t)
  have ins : MapsTo α (Icc (0:ℝ) 1) (incomingCapDivisorᶜ) := by
    intro t _ hbad
    have ax := (originalIncomingBall_axis_iff (α t)).mp hbad
    rw [val] at ax
    exact avoid (Real.smoothTransition t) ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩ ax
  have e0 : α 0=q := by
    change e.toPartialEquiv.symm (connectorCutoffCoordinate q.val (normalOffset F) w 0)=q
    simp only [connectorCutoffCoordinate,Real.smoothTransition.zero,zero_smul,add_zero]
    exact openInclusionPartialDiffeomorph_inverse I incomingCapBall center q
  have e1 : α 1=e.toPartialEquiv.symm (q.val+F (0,w)) := by
    simp only [α,β,connectorCutoffCoordinate,Real.smoothTransition.one,one_smul,normalOffset]
  have fp : F (incomingOrderedBlockEquiv.symm q.val)=q.val := incomingOrderedBlockEquiv.apply_symm_apply q.val
  have cost : (∫ t in (0:ℝ)..1,ambientSpeed I G α t)=
      connectorCost I G e.toPartialEquiv F (incomingOrderedBlockEquiv.symm q.val) w := by
    unfold connectorCost physicalChartLength
    rw [fp]
  have leg := ambientPathLength.leg (I:=I) (G:=G) (U:=incomingCapDivisorᶜ) α (fun t _=>sm t) ins
  rw [e0,e1,cost] at leg
  exact leg
#print axioms incomingOpenInverse_value
#print axioms originalIncomingEndpointConnector
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
