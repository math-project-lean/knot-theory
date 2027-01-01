import TailCriterion

noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1540000
set_option maxRecDepth 12000

open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.Excision

open Piece

section Slots

variable {β E F : Type*} {L M : β → Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [∀ i, AddCommGroup (L i)] [∀ i, Module ℝ (L i)]
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)]

theorem tail_slots_of_add
    (U : (E × (∀ i, L i)) →ₗ[ℝ] (F × (∀ i, M i)))
    (σ : E →ₗ[ℝ] (F × (∀ i, M i))) (ρ : (∀ i, L i) → F × (∀ i, M i))
    (p : ∀ i, L i →ₗ[ℝ] M i)
    (hSplit : ∀ b a, U (b, a) = σ b + ρ a)
    (hρ : ∀ a i, (ρ a).2 i = p i (a i)) :
    ∀ a i, (U (0, a)).2 i = p i (a i) := by
  intro a i
  rw [hSplit, map_zero, zero_add]
  exact hρ a i

theorem tail_slots_of_neg_add
    (U : (E × (∀ i, L i)) →ₗ[ℝ] (F × (∀ i, M i)))
    (σ : E →ₗ[ℝ] (F × (∀ i, M i))) (ρ : (∀ i, L i) → F × (∀ i, M i))
    (p : ∀ i, L i →ₗ[ℝ] M i)
    (hSplit : ∀ b a, U (b, a) = -σ b + ρ a)
    (hρ : ∀ a i, (ρ a).2 i = p i (a i)) :
    ∀ a i, (U (0, a)).2 i = p i (a i) := by
  intro a i
  rw [hSplit, map_zero, neg_zero, zero_add]
  exact hρ a i

theorem main_lift_single [DecidableEq β]
    (U : (E × (∀ i, L i)) →ₗ[ℝ] (F × (∀ i, M i)))
    (R : (F × (∀ i, M i)) →ₗ[ℝ] (E × (∀ i, L i)))
    (hR : ∀ x, U (R x) = x)
    (p : ∀ i, M i →ₗ[ℝ] L i)
    (hp : ∀ a i, (R (0, a)).2 i = p i (a i))
    (s : β) (a : M s) (ha : p s a = 0) :
    U ((R (0, Pi.single s a)).1, 0) = (0, Pi.single s a) := by
  let x := R (0, Pi.single s a)
  have hx : x.2 = 0 := by
    funext i
    change (R (0, Pi.single s a)).2 i = 0
    rw [hp]
    by_cases hi : i = s
    · subst i
      simpa only [Pi.single_eq_same] using ha
    · rw [Pi.single_eq_of_ne hi, map_zero]
  have he : (x.1, 0) = x := Prod.ext rfl hx.symm
  change U (x.1, 0) = (0, Pi.single s a)
  rw [he]
  exact hR (0, Pi.single s a)

end Slots

variable {ι κ ι' κ' : Type*}
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']

variable {I K I' K' : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  [∀ s, AddCommGroup (I' s)] [∀ s, Module ℝ (I' s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module ℝ (K' s)]
  {A : Piece ι κ} {B : Piece ι' κ'} {Cap : ∀ s, Piece (I s) (K s)}
  {Cyl : ∀ s, Piece (I' s) (K' s)}

theorem Surgery.escapes_of_tail_slots (T : Surgery A B Cap Cyl)
    (R : (ι' × (∀ i, I' i)) →ₗ[ℝ] (ι × (∀ i, I i)))
    (hR : ∀ x, T.U (R x) = x)
    (p : ∀ i, I' i →ₗ[ℝ] I i)
    (q : ∀ i, K i →ₗ[ℝ] K' i)
    (hp : ∀ a i, (R (0, a)).2 i = p i (a i))
    (hq : ∀ a i, (T.V (0, a)).2 i = q i (a i))
    (s : Bool) (C : ℝ) (W : Travels (Cyl s) C)
    (hs : ∀ a, ∀ᶠ n : ℕ in atTop, p s ((W.R n).u a) = 0)
    (ht : ∀ b, ∀ᶠ n : ℕ in atTop, ∀ a : K s,
      ⟪(Cyl s).tgt (W.undoT n (q s a)), (Cyl s).tgt b⟫_ℝ = 0) :
    T.Escapes s := by
  refine ⟨C, W, ?_, ?_⟩
  · intro a
    filter_upwards [hs a] with n hn
    exact ⟨(R (0, Pi.single s ((W.R n).u a))).1,
      main_lift_single T.U R hR p hp s ((W.R n).u a) hn⟩
  · intro b
    filter_upwards [ht b] with n hn
    intro a
    rw [hq]
    exact hn (a s)

#print axioms tail_slots_of_add
#print axioms tail_slots_of_neg_add
#print axioms main_lift_single
#print axioms Surgery.escapes_of_tail_slots

end Knot036.Excision
end
