import OriginalOutgoingConnectorEndpoints
import ArbitraryCurveBudget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry

theorem nativeBallNormalAvoidanceBudget (m : ℕ) (v : Fin m → ℝ → E2)
    (sv : ∀ i,DifferentiableOn ℝ (v i) (Icc 0 1)) (a b : E2) (ha : a≠0) (hb : b≠0)
    (R : ℝ) (hR : 0<R) (cost : Metric.ball (0:E2) R → ℝ) (hc : Continuous cost)
    (eps : ℝ) (he : 0<eps) :
    ∃ w : Metric.ball (0:E2) R,
      cost w < cost ⟨0,Metric.mem_ball_self hR⟩+eps ∧
      (∀ i,∀ t∈Icc (0:ℝ) 1,v i t+w.val≠0) ∧
      (∀ t : ℝ,a+Real.smoothTransition t • w.val≠0) ∧
      (∀ t : ℝ,b+Real.smoothTransition t • w.val≠0) := by
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=⟨0,Metric.mem_ball_self hR⟩)) eps he
  obtain ⟨w,hw,_,av,aa,ab⟩ := arbitraryNormalCurveBudget m (fun i t=>(0,v i t)) sv
    (0,a) (0,b) ha hb (fun _=>0) continuousAt_const (min R δ) 1 (lt_min hR hd) (by norm_num)
  have hwR : ‖w‖<R := hw.trans_le (min_le_left _ _)
  have hwD : ‖w‖<δ := hw.trans_le (min_le_right _ _)
  have hw' : w∈Metric.ball (0:E2) R := by simpa only [Metric.mem_ball,dist_zero_right] using hwR
  have dd : dist (⟨w,hw'⟩ : Metric.ball (0:E2) R) ⟨0,Metric.mem_ball_self hR⟩<δ := by
    change dist w 0<δ
    simpa only [dist_zero_right] using hwD
  have cb : |cost ⟨w,hw'⟩-cost ⟨0,Metric.mem_ball_self hR⟩|<eps := by
    simpa only [Real.dist_eq] using hδ dd
  refine ⟨⟨w,hw'⟩,?_,?_,?_,?_⟩
  · linarith [le_abs_self (cost ⟨w,hw'⟩-cost ⟨0,Metric.mem_ball_self hR⟩)]
  · intro i t ht
    exact av i t ht
  · intro t
    exact aa (Real.smoothTransition t) ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  · intro t
    have h := ab (1-Real.smoothTransition t) ⟨by linarith [Real.smoothTransition.le_one t],by linarith [Real.smoothTransition.nonneg t]⟩
    change b+(1-(1-Real.smoothTransition t)) • w≠0 at h
    simpa only [sub_sub_cancel] using h
#print axioms nativeBallNormalAvoidanceBudget
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
