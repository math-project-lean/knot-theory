import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CertifiedSignedWindow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualStarShellPlacement
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 GC01
theorem chooseSignedCut {Z : Type} [TopologicalSpace Z] [T2Space Z] (F : Set Z) (g : Bool → C(V 4,Z)) (OK : Set Z → Prop) :
    (∃ (T : Set Z) (cf : T ⊆ F) (glue : ∀ y,y 3= -1 → g true y=g false y)
      (av : shellSet g ⊆ Tᶜ), IsCompact T ∧ OK T ∧
      ∃ s : ℝ,s ∈ Ioo (-1:ℝ) 1 ∧ let q := g true (normalAxis s)
        ∃ qt : q ∈ T,(∀ y,g false y ≠ q) ∧ Injective (supportRestriction 4 (singleton_subset_iff.mpr qt))) →
    ∃ W : SignedCutWitness F g,OK W.T := by
  rintro ⟨T,cf,gl,av,tc,ok,s,hs,qt,neg,inj⟩
  exact ⟨⟨T,cf,gl,av,tc,s,hs,qt,neg,inj⟩,ok⟩
#print axioms chooseSignedCut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
