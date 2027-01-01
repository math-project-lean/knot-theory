import Completion837ExtendedIsometry
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Filter Function UniformSpace Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v
variable {A : Type u} {B : Type v} [AA : EMetricSpace A] [BB : EMetricSpace B]
def completion837IsometryEquiv (e : A ≃ᵢ B) :
    letI := canonicalCompletedIntrinsicEMetric AA
    letI := canonicalCompletedIntrinsicEMetric BB
    Completion A ≃ᵢ Completion B := by
  letI := canonicalCompletedIntrinsicEMetric AA
  letI := canonicalCompletedIntrinsicEMetric BB
  refine ⟨(intrinsic805CompletionEquiv e).toEquiv,?_⟩
  intro p q
  exact completion837_extended_isometry e p q
 theorem completion837_coe_readback (e : A ≃ᵢ B) :
    letI := canonicalCompletedIntrinsicEMetric AA
    letI := canonicalCompletedIntrinsicEMetric BB
    (∀ a:A,completion837IsometryEquiv e (a:Completion A)=(e a:Completion B)) ∧
    (∀ b:B,(completion837IsometryEquiv e).symm (b:Completion B)=(e.symm b:Completion A)) ∧
    (∀ p:Completion A,(completion837IsometryEquiv e).symm (completion837IsometryEquiv e p)=p) ∧
    (∀ q:Completion B,completion837IsometryEquiv e ((completion837IsometryEquiv e).symm q)=q) := by
  letI := canonicalCompletedIntrinsicEMetric AA
  letI := canonicalCompletedIntrinsicEMetric BB
  exact ⟨intrinsic805CompletionEquiv_coe e,intrinsic805CompletionEquiv_symm_coe e,
    (completion837IsometryEquiv e).symm_apply_apply,(completion837IsometryEquiv e).apply_symm_apply⟩
#print axioms completion837IsometryEquiv
#print axioms completion837_coe_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
