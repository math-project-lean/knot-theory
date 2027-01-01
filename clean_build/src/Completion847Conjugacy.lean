import Completion837ActualEquiv
noncomputable section
set_option autoImplicit false
open Set Filter Function UniformSpace Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {A B : Type*} [EMetricSpace A] [EMetricSpace B]
theorem completion847_conjugacy (e:A ≃ᵢ B) (t:A ≃ᵢ A) (d:B ≃ᵢ B)
    (eq:∀a,e (t a)=d (e a)) :
    (∀z:Completion A,intrinsic805CompletionEquiv e (intrinsic805CompletionEquiv t z)=
      intrinsic805CompletionEquiv d (intrinsic805CompletionEquiv e z)) ∧
    (∀z:Completion B,(intrinsic805CompletionEquiv e).symm (intrinsic805CompletionEquiv d z)=
      intrinsic805CompletionEquiv t ((intrinsic805CompletionEquiv e).symm z)) := by
  have forward : ∀z:Completion A,intrinsic805CompletionEquiv e (intrinsic805CompletionEquiv t z)=
      intrinsic805CompletionEquiv d (intrinsic805CompletionEquiv e z) := by
    intro z
    refine Completion.induction_on z ?_ ?_
    · exact isClosed_eq ((intrinsic805CompletionEquiv e).continuous.comp (intrinsic805CompletionEquiv t).continuous)
        ((intrinsic805CompletionEquiv d).continuous.comp (intrinsic805CompletionEquiv e).continuous)
    · intro a
      simp only [intrinsic805CompletionEquiv_coe,eq]
  refine ⟨forward,?_⟩
  intro z
  apply (intrinsic805CompletionEquiv e).injective
  rw [(intrinsic805CompletionEquiv e).apply_symm_apply,forward,(intrinsic805CompletionEquiv e).apply_symm_apply]
#print axioms completion847_conjugacy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
