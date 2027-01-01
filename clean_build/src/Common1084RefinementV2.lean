import Common1084NormalizeV2
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped BigOperators
namespace GC10Shared1084
variable {X ι κ:Type*} [TopologicalSpace X]
theorem product_support (f g:X→ℝ):
 tsupport (fun x=>f x*g x)⊆tsupport f∩tsupport g :=by
 apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
 intro x hx
 constructor
 · apply subset_closure
   intro h
   exact hx (by change f x*g x=0; rw [h,zero_mul])
 · apply subset_closure
   intro h
   exact hx (by change f x*g x=0; rw [h,mul_zero])
omit [TopologicalSpace X] in
theorem product_refinement_sum (t:Finset ι) (s:Finset κ) (f:ι→X→ℝ) (g:κ→X→ℝ)
 (hf:∀x,∑i∈t,f i x=1) (hg:∀x,∑j∈s,g j x=1) (x:X):
 (∑i∈t,∑j∈s,f i x*g j x)=1 :=by
 calc
  (∑i∈t,∑j∈s,f i x*g j x)=(∑i∈t,f i x*(∑j∈s,g j x)):=by simp_rw [Finset.mul_sum]
  _=1:=by rw [hg]; simpa only [mul_one] using hf x
#print axioms product_support
#print axioms product_refinement_sum
end GC10Shared1084
