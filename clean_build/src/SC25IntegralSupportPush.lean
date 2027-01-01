import SC25Fundamental

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
 theorem integralSupportRestriction_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℕ) (A : Set X) (C : Set Y) (q : C) (g : C(X,Y))
    (hg : MapsTo (⇑g) A Cᶜ) (hgp : MapsTo (⇑g) A {q.val}ᶜ)
    (v : integralRelativeHomology k A) :
    PD05.integralSupportRestriction k (show ({q.val} : Set Y) ⊆ C from
      singleton_subset_iff.mpr q.property) (integralRelativeHomologyMap k g hg v) =
      integralRelativeHomologyMap k g hgp v := by
  have hi : MapsTo (⇑(ContinuousMap.id Y)) Cᶜ {q.val}ᶜ := by
    intro y hy heq
    have hq : y = q.val := mem_singleton_iff.mp heq
    exact hy (hq.symm ▸ q.property)
  have h := integralRelativeHomologyMap_comp k g (ContinuousMap.id Y) hg hi
  have hm : integralRelativeHomologyMap k (ContinuousMap.id Y) hi ∘ₗ
      integralRelativeHomologyMap k g hg = integralRelativeHomologyMap k g hgp := by
    have he : (ContinuousMap.id Y).comp g = g := by
      apply ContinuousMap.ext
      intro y
      rfl
    exact h.symm.trans (integralRelativeHomologyMap.congr_simp k
      ((ContinuousMap.id Y).comp g) g he (hi.comp hg))
  exact congrArg (fun L => L v) hm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
