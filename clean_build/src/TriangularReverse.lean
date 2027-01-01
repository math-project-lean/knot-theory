import ReverseCore
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1540000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false

open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.Excision
open Piece

variable {ι κ ι' κ' : Type*}
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']

variable {I K I' K' : Bool → Type*}
  [∀ s, AddCommGroup (I s)] [∀ s, Module ℝ (I s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module ℝ (K s)]
  [∀ s, AddCommGroup (I' s)] [∀ s, Module ℝ (I' s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module ℝ (K' s)]
  {A : Piece ι κ} {B : Piece ι' κ'}
  {Cap : ∀ s, Piece (I s) (K s)} {Cyl : ∀ s, Piece (I' s) (K' s)}

local notation "P" => assemble A Cap
local notation "Q" => assemble B Cyl



section Pair

variable {X Y C Z : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup Z] [Module ℝ Z]
  (F : (X × Y) →ₗ[ℝ] (C × Z)) (W : C × Z → X × Y)

structure ReadTests : Prop where
  first : ∀ a, (W (F (a,0))).1 = a
  second : ∀ n, (W (F (0,n))).2 = n
  main : ∀ c, (F (W (c,0))).1 = c
  ends : ∀ z, (F (W z)).2 = z.2

def repaired (y : C × Z) := W y + W (y - F (W y))

namespace ReadTests

theorem first_column (h : ReadTests F W) (c : C) : F (W (c,0)) = (c,0) :=
  Prod.ext (h.main c) (h.ends (c,0))

theorem right (h : ReadTests F W) (y : C × Z) : F (repaired F W y) = y := by
  have hz : (y - F (W y)).2 = 0 := by rw [Prod.snd_sub,h.ends,sub_self]
  have hfix : F (W (y - F (W y))) = y - F (W y) := by
    have he : y - F (W y) = ((y - F (W y)).1,0) := Prod.ext rfl hz
    exact (congrArg (fun z => F (W z)) he).trans ((h.first_column F W _).trans he.symm)
  rw [repaired,map_add,hfix,add_comm,sub_add_cancel]

theorem no_double (h : ReadTests F W) (u : C × Z) (hu : F (W u) = u + u) : u = 0 := by
  have hz := congrArg Prod.snd hu
  rw [h.ends,Prod.snd_add] at hz
  have he : u.2 = 0 := add_left_cancel (hz.symm.trans (add_zero _).symm)
  have hf : F (W u) = u := by
    obtain ⟨c,z⟩ := u
    change z = 0 at he
    subst z
    exact h.first_column F W c
  exact add_left_cancel (hu.symm.trans (hf.trans (add_zero _).symm))

theorem injective (h : ReadTests F W) : Function.Injective F := by
  apply (injective_iff_map_eq_zero F).mpr
  rintro ⟨a,n⟩ hk
  let u := F (a,0)
  have hu : F (0,-n) = u := by
    have he : (a,0) - ((0,-n) : X × Y) = (a,n) := by ext <;> simp
    exact (sub_eq_zero.mp (show F (a,0) - F (0,-n) = 0 by rw [← map_sub,he,hk])).symm
  have ha : (W u).1 = a := h.first a
  have hn : (W u).2 = -n := hu ▸ h.second (-n)
  have hd : F (W u) = u + u := by
    rw [show W u = (a,0) + (0,-n) from Prod.ext (ha.trans (add_zero _).symm) (hn.trans (zero_add _).symm),
      map_add,hu]
  have h0 := h.no_double F W u hd
  have hW : W 0 = 0 := by
    have he : F (0,0) = 0 := map_zero F
    exact he ▸ (show W (F (0,0)) = 0 from Prod.ext (h.first 0) (h.second 0))
  rw [h0,hW] at ha hn
  exact Prod.ext ha.symm (neg_eq_zero.mp hn.symm)

theorem left (h : ReadTests F W) (x : X × Y) : repaired F W (F x) = x :=
  h.injective F W (h.right F W (F x))

end ReadTests
end Pair

theorem Surgery.reverse_of_tests (T : Surgery A B Cap Cyl)
    (W : (κ' × (∀ i, K' i)) → κ × (∀ i, K i)) (h : ReadTests T.V W)
    (hV : ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖(Q).tgt (T.V a)‖ ≤ c * ‖(P).tgt a‖)
    (hW : ∃ d : ℝ, 0 ≤ d ∧ ∀ b, ‖(P).tgt (W b)‖ ≤ d * ‖(Q).tgt b‖) :
    T.TargetReverse := by
  obtain ⟨c,hc,hc'⟩ := hV
  obtain ⟨d,hd,hd'⟩ := hW
  refine ⟨repaired T.V W,h.left _ _,h.right _ _,d+d*(1+c*d),by positivity,?_⟩
  intro y
  have hz := norm_sub_le ((Q).tgt y) ((Q).tgt (T.V (W y)))
  rw [← map_sub] at hz
  have haux := (hc' (W y)).trans (mul_le_mul_of_nonneg_left (hd' y) hc)
  have hbound := (hd' (y - T.V (W y))).trans
    (mul_le_mul_of_nonneg_left (hz.trans (add_le_add_right haux _)) hd)
  rw [repaired,map_add]
  exact ((norm_add_le _ _).trans (add_le_add (hd' y) hbound)).trans_eq (by ring)

#print axioms repaired
#print axioms ReadTests.injective
#print axioms ReadTests.right
#print axioms ReadTests.left
#print axioms Surgery.reverse_of_tests
end Knot036.Excision
end
