import SC24LowerWedgeBase
import SC24PrismSupport

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
namespace Universal

theorem prism_good_zero : prism 0 ∈ Good 0 1 := by simp [prism]
theorem prism_good_one : prism 1 ∈ Good 1 2 :=
  prism_good_succ 0 defect_good_one prism_good_zero
theorem prism_good_two : prism 2 ∈ Good 2 3 :=
  prism_good_succ 1 defect_good_two prism_good_one

theorem lower_prism_good (l : LowerSplit) : prism l.degree ∈ Good l.degree (l.degree+1) := by
  cases l <;> first | exact prism_good_one | exact prism_good_two | exact prism_good_three

theorem lower_prev_prism_good (l : LowerSplit) : prism l.pred ∈ Good l.pred l.degree := by
  cases l <;> first | exact prism_good_zero | exact prism_good_one | exact prism_good_two

theorem lower_prism_boundary (l : LowerSplit) :
    boundary (prism l.degree) = defect l.degree - faceSum l.degree (prism l.pred) := by
  cases l <;> first
    | exact prism_boundary_two
    | exact prism_boundary_three
    | simpa only [LowerSplit.degree,LowerSplit.pred,prism,faceSum_zero,sub_zero] using prism_boundary_one

theorem evaluate_lower_prism {A : Type*} [AddCommGroup A]
    (l : LowerSplit) (I : Chain →+ A) (hclosed : I (boundary (prism l.degree)) = 0) :
    I (diagonal l.degree) - I (alexanderWhitneyDiagonal l.degree) =
      I (faceSum l.degree (prism l.pred)) := by
  rw [lower_prism_boundary,map_sub,defect,map_sub] at hclosed
  exact sub_eq_zero.mp hclosed
end Universal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
