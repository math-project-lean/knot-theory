import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19ConsumerGG20
import Mathlib.Topology.Homotopy.Product
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczEquiv

theorem actual_loopClass_surjective {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) : Function.Surjective (fun γ : Path x x => loopClassZ γ) := by
  intro z
  let e := degreeOneHurewiczZ x
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (Additive.toMul (e.symm z))
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have hf : FundamentalGroup.fromPath ⟦γ⟧=g := by
    exact congrArg FundamentalGroup.fromPath hγ
  have ha : Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)) = e.symm z := by
    change Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧) = Additive.toMul (e.symm z)
    rw [hf]
    exact hg
  refine ⟨γ,?_⟩
  exact (degreeOneHurewiczZ_loop x γ).symm.trans
    ((congrArg e ha).trans (e.apply_symm_apply z))


end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actual_loopClass_surjective
