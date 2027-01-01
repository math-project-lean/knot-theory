import DimBridge
import Axis708ContinuousBudgetPerturbation
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
theorem arbitraryNormalCurveBudget (m : ℕ) (c : Fin m → ℝ → AxisNormalBox)
    (sc : ∀ i,DifferentiableOn ℝ (fun t=>(c i t).2) (Icc 0 1))
    (p q : AxisNormalBox) (hp : p∉normalAxis) (hq : q∉normalAxis)
    (cost : AxisNormalPlane → ℝ) (hc : ContinuousAt cost 0)
    (radius eps : ℝ) (hr : 0<radius) (he : 0<eps) :
    ∃ w : AxisNormalPlane, ‖w‖<radius ∧ cost w<cost 0+eps ∧
      (∀ i,∀ t∈Icc (0:ℝ) 1,c i t+(0,w)∉normalAxis) ∧
      (∀ t∈Icc (0:ℝ) 1,p+t • (0,w)∉normalAxis) ∧
      (∀ t∈Icc (0:ℝ) 1,q+(1-t) • (0,w)∉normalAxis) := by
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp hc eps he
  have hp0 : 0<‖p.2‖ := norm_pos_iff.mpr hp
  have hq0 : 0<‖q.2‖ := norm_pos_iff.mpr hq
  let η := min (min radius δ) (min ‖p.2‖ ‖q.2‖)
  have heta : 0<η := lt_min (lt_min hr hd) (lt_min hp0 hq0)
  obtain ⟨w,hw,avoid⟩ := arbitraryC1NormalPaths_commonAvoidance m (fun i t=>(c i t).2) sc η heta
  have h1 : ‖w‖<min radius δ := hw.trans_le (min_le_left _ _)
  have h2 : ‖w‖<min ‖p.2‖ ‖q.2‖ := hw.trans_le (min_le_right _ _)
  have cs := endpointFixedNormalConnectors p q w (h2.trans_le (min_le_left _ _)) (h2.trans_le (min_le_right _ _))
  have ht : dist w 0 <δ := by simpa [dist_zero_right] using h1.trans_le (min_le_right _ _)
  have hcost : |cost w-cost 0|<eps := by simpa [Real.dist_eq] using hδ ht
  exact ⟨w,h1.trans_le (min_le_left _ _),by linarith [le_abs_self (cost w-cost 0)],avoid,cs.1,cs.2.1⟩
#print axioms arbitraryNormalCurveBudget
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
