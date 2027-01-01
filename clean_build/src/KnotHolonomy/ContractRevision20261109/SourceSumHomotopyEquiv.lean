import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceSumHomotopyEquiv
variable {A B D E F G : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

def sumContinuousMap (f : C(A, B)) (g : C(D, E)) : C(A ⊕ D, B ⊕ E) where
  toFun := Sum.map f g
  continuous_toFun := continuous_sum_dom.mpr
    ⟨continuous_inl.comp f.continuous, continuous_inr.comp g.continuous⟩

theorem sumContinuousMap_comp (f : C(A, B)) (g : C(D, E)) (f' : C(B, F)) (g' : C(E, G)) :
    (sumContinuousMap f' g').comp (sumContinuousMap f g) =
      sumContinuousMap (f'.comp f) (g'.comp g) := by
  ext z
  cases z <;> rfl

theorem sumContinuousMap_id :
    sumContinuousMap (ContinuousMap.id A) (ContinuousMap.id D) = ContinuousMap.id (A ⊕ D) := by
  ext z
  cases z <;> rfl

def sumHomotopy {f₀ f₁ : C(A, B)} {g₀ g₁ : C(D, E)}
    (h : f₀.Homotopy f₁) (k : g₀.Homotopy g₁) :
    (sumContinuousMap f₀ g₀).Homotopy (sumContinuousMap f₁ g₁) where
  toFun p := match p.2 with
    | Sum.inl a => Sum.inl (h (p.1, a))
    | Sum.inr d => Sum.inr (k (p.1, d))
  continuous_toFun := by
    let F : (I × A) ⊕ (I × D) → B ⊕ E :=
      Sum.elim (fun p => Sum.inl (h p)) (fun p => Sum.inr (k p))
    have hF : Continuous F := continuous_sum_dom.mpr
      ⟨continuous_inl.comp h.continuous, continuous_inr.comp k.continuous⟩
    convert hF.comp
      (Homeomorph.prodSumDistrib : I × (A ⊕ D) ≃ₜ (I × A) ⊕ (I × D)).continuous using 1
    funext p
    rcases p with ⟨t, a | d⟩ <;> rfl
  map_zero_left z := by cases z <;> simp [sumContinuousMap]
  map_one_left z := by cases z <;> simp [sumContinuousMap]

def sumHomotopyEquiv (e : ContinuousMap.HomotopyEquiv A B)
    (f : ContinuousMap.HomotopyEquiv D E) : ContinuousMap.HomotopyEquiv (A ⊕ D) (B ⊕ E) where
  toFun := sumContinuousMap e.toFun f.toFun
  invFun := sumContinuousMap e.invFun f.invFun
  left_inv := by
    rw [sumContinuousMap_comp, ← sumContinuousMap_id]
    exact ⟨sumHomotopy e.left_inv.some f.left_inv.some⟩
  right_inv := by
    rw [sumContinuousMap_comp, ← sumContinuousMap_id]
    exact ⟨sumHomotopy e.right_inv.some f.right_inv.some⟩

#print axioms sumHomotopyEquiv
end KnotHolonomy.ContractRevision20261109.SourceSumHomotopyEquiv
