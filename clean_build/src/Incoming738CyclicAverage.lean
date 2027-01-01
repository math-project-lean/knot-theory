import Incoming715LocalEscape
import Incoming717OriginalDownstairsMetric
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

def incoming738Average (n : ℕ) (F : incomingCapBall → ℝ) (q : incomingCapBall) : ℝ :=
  (∑ j ∈ Finset.range n, F ((incomingMetricDeck n 1)^[j] q)) / n

theorem incoming738Average_smooth (n : ℕ) (F : incomingCapBall → ℝ)
    (sf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F) :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (incoming738Average n F) := by
  apply ContMDiff.div_const
  exact ContMDiff.sum (fun j _ => sf.comp ((incomingMetricDeck n 1).contMDiff.of_le (by simp) |>.iterate j))

theorem incoming738Average_zero (n : ℕ) (F : incomingCapBall → ℝ) (a : incomingCapBall)
    (zero : ∀ j<n,F ((incomingMetricDeck n 1)^[j] a)=0) : incoming738Average n F a=0 := by
  simp only [incoming738Average]
  rw [Finset.sum_eq_zero (fun j hj => zero j (Finset.mem_range.mp hj)),zero_div]

theorem incoming738Average_one (n : ℕ) (hn : 0<n) (F : incomingCapBall → ℝ) (a : incomingCapBall)
    (one : ∀ j<n,F ((incomingMetricDeck n 1)^[j] a)=1) : incoming738Average n F a=1 := by
  unfold incoming738Average
  have he : (∑ j ∈ Finset.range n,F ((incomingMetricDeck n 1)^[j] a))=(n:ℝ) := by
    simp only [Finset.sum_congr rfl (fun j hj => one j (Finset.mem_range.mp hj)),Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,mul_one]
  rw [he,div_self (Nat.cast_ne_zero.mpr hn.ne')]

theorem incoming738Average_invariant (n : ℕ) (hn : 0<n) (F : incomingCapBall → ℝ) (q : incomingCapBall) :
    incoming738Average n F (incomingMetricDeck n 1 q)=incoming738Average n F q := by
  let D := incomingMetricDeck n 1
  have per : D^[n] q=q := by
    rw [show (D : incomingCapBall → incomingCapBall)^[n]=incomingMetricDeck n (n:ℤ) from incomingMetricDeck_iterate n n]
    exact congrFun (incomingMetricDeck_order n hn) q
  have h1 := Finset.sum_range_succ (fun j=>F (D^[j] q)) n
  have h2 := Finset.sum_range_succ' (fun j=>F (D^[j] q)) n
  have sums : (∑ j ∈ Finset.range n,F (D^[j+1] q))=(∑ j ∈ Finset.range n,F (D^[j] q)) := by
    simp only [per,Function.iterate_zero,id_eq] at h1 h2
    linarith
  unfold incoming738Average
  simpa only [D,Function.iterate_succ_apply] using congrArg (fun t : ℝ => t/(n:ℝ)) sums
#print axioms incoming738Average_smooth
#print axioms incoming738Average_invariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
