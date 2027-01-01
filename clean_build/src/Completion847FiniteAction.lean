import Completion847Conjugacy
noncomputable section
set_option autoImplicit false
open Set Filter Function UniformSpace Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {A B : Type*} [EMetricSpace A] [EMetricSpace B]
theorem completion847_iterate_coe (t:A ≃ᵢ A) (j:ℕ) (a:A):
    (intrinsic805CompletionEquiv t)^[j] (a:Completion A)=(t^[j] a:Completion A) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,intrinsic805CompletionEquiv_coe]
theorem completion847_period (t:A ≃ᵢ A) (n:ℕ) (per:∀a,t^[n] a=a):
    ∀z:Completion A,(intrinsic805CompletionEquiv t)^[n] z=z := by
  intro z
  refine Completion.induction_on z ?_ ?_
  · exact isClosed_eq ((intrinsic805CompletionEquiv t).continuous.iterate n) continuous_id
  · intro a
    rw [completion847_iterate_coe,per]
theorem homeomorph847_finite_inverse {X:Type*} [TopologicalSpace X] (t:X≃ₜX)
    (n:ℕ) (hn:0<n) (per:∀z,t^[n] z=z):∀z,t.symm z=t^[n-1] z := by
  intro z
  apply t.injective
  rw [t.apply_symm_apply]
  have one:n-1+1=n:=Nat.sub_add_cancel hn
  have h:t^[n-1+1] z=z:=by simpa only [one] using per z
  exact h.symm.trans (Function.iterate_succ_apply' t (n-1) z)
theorem completion847_all_iterate_conjugacy (e:A ≃ᵢ B) (t:A ≃ᵢ A) (d:B ≃ᵢ B)
    (eq:∀a,e (t a)=d (e a)):
    (∀(j:ℕ)(z:Completion A),intrinsic805CompletionEquiv e ((intrinsic805CompletionEquiv t)^[j] z)=
      (intrinsic805CompletionEquiv d)^[j] (intrinsic805CompletionEquiv e z)) ∧
    (∀(j:ℕ)(z:Completion B),(intrinsic805CompletionEquiv e).symm ((intrinsic805CompletionEquiv d)^[j] z)=
      (intrinsic805CompletionEquiv t)^[j] ((intrinsic805CompletionEquiv e).symm z)) := by
  have h:=completion847_conjugacy e t d eq
  constructor
  · intro j z
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h.1,ih]
  · intro j z
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h.2,ih]
#print axioms completion847_period
#print axioms completion847_all_iterate_conjugacy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
