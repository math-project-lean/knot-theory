import Intrinsic805CompletionTransport
import CanonicalExtendedMetricCompletionPass2
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Filter Function UniformSpace Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v
variable {A : Type u} {B : Type v} [PseudoEMetricSpace A] [PseudoEMetricSpace B]
theorem completion837_extended_isometry (e : A ≃ᵢ B) (p q : Completion A) :
    completedIntrinsicExtendedDistance (intrinsic805CompletionEquiv e p) (intrinsic805CompletionEquiv e q)=
      completedIntrinsicExtendedDistance p q := by
  refine Completion.induction_on₂ (p:=fun p q:Completion A=>
    completedIntrinsicExtendedDistance (intrinsic805CompletionEquiv e p) (intrinsic805CompletionEquiv e q)=
      completedIntrinsicExtendedDistance p q) p q ?_ ?_
  · exact isClosed_eq (completedIntrinsicExtendedDistance_continuous.comp
      ((intrinsic805CompletionEquiv e).continuous.comp continuous_fst |>.prodMk
        ((intrinsic805CompletionEquiv e).continuous.comp continuous_snd)))
      completedIntrinsicExtendedDistance_continuous
  · intro a b
    rw [intrinsic805CompletionEquiv_coe,intrinsic805CompletionEquiv_coe,
      completedIntrinsicExtendedDistance_coe,completedIntrinsicExtendedDistance_coe]
    exact e.isometry a b
#print axioms completion837_extended_isometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
