import LocalPair
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.ContractRevision20261030

theorem recover_by_parts {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (u : E →ₗ[ℝ] H) (hd : DenseRange u)
    (s : ι → LocalL2 →L[ℝ] H) (m : ι → LocalL2 →L[ℝ] LocalL2)
    (hm : ∀ i v w, inner ℝ v (m i w) = inner ℝ w (m i v))
    (hn : ∀ e, (∑ i, inner ℝ (u e) (s i (m i ((s i).adjoint (u e))))) = ‖u e‖ ^ 2)
    (x : H) (hx : ∀ i, ∃ e, u e = s i (m i ((s i).adjoint x))) : ∃ e, u e = x := by
  let P : H →L[ℝ] H := ∑ i, (s i).comp ((m i).comp (s i).adjoint)
  have ha (v w : H) : inner ℝ v (P w) = inner ℝ w (P v) := by
    simp only [P,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,inner_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left (s i) _ w]
      exact hm i _ _
  have ht : (fun v => inner ℝ v (P v)) = (fun v : H => ‖v‖ ^ 2) := by
    apply hd.equalizer (continuous_id.inner P.continuous) (continuous_norm.pow 2)
    funext e
    simp only [Function.comp_apply,P,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply,inner_sum]
    exact hn e
  have hq (v : H) : inner ℝ v (P v) = inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq]
    exact congrFun ht v
  have he : P x = x := by
    apply ext_inner_left ℝ
    intro y
    have h := hq (y + x)
    rw [map_add,inner_add_left,inner_add_left,inner_add_right,inner_add_right,
      inner_add_right,inner_add_right,hq,hq,ha x y,real_inner_comm y x] at h
    linarith
  choose f hf using hx
  refine ⟨∑ i, f i, ?_⟩
  rw [map_sum,← he]
  simp only [P,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,hf]

#print axioms recover_by_parts
end Knot036.Harmonic
end
