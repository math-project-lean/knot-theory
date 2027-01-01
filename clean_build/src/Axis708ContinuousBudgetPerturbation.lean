import Axis708PhysicalLengthStability
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
theorem finiteAffinePerturbationWithContinuousBudget {ι : Type*}
    (s : Finset ι) (a b : ι → AxisNormalBox)
    (p q : AxisNormalBox) (hp : p∉normalAxis) (hq : q∉normalAxis)
    (cost : AxisNormalPlane → ℝ) (hc : ContinuousAt cost 0)
    (radius eps : ℝ) (hr : 0<radius) (he : 0<eps) :
    ∃ w : AxisNormalPlane, ‖w‖<radius ∧ cost w<cost 0+eps ∧
      (∀ i∈s,∀ t : ℝ,a i+t • (b i-a i)+(0,w)∉normalAxis) ∧
      (∀ t∈Icc (0:ℝ) 1,p+t • (0,w)∉normalAxis) ∧
      (∀ t∈Icc (0:ℝ) 1,q+(1-t) • (0,w)∉normalAxis) := by
  obtain ⟨delta,hd,hδ⟩ := Metric.continuousAt_iff.mp hc eps he
  obtain ⟨w,hw,avoid,cp,cq⟩ := finiteAffineFixedEndpointPerturbation s a b p q hp hq
    (min radius delta) (lt_min hr hd)
  have small : dist w 0<delta := by
    simpa [dist_zero_right] using hw.trans_le (min_le_right _ _)
  have budget := hδ small
  have babs : |cost w-cost 0|<eps := by simpa [Real.dist_eq] using budget
  exact ⟨w,hw.trans_le (min_le_left _ _),by linarith [le_abs_self (cost w-cost 0)],avoid,cp,cq⟩
#print axioms finiteAffinePerturbationWithContinuousBudget
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
