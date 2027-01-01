import P029FiniteFiltration

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open scoped BigOperators

namespace P029Homogeneous
universe u v
variable (L : Type u) [DecidableEq L]
variable (C : ℕ → Finset L → Type v)
variable [∀ q s, AddCommGroup (C q s)] [∀ q s, Module ℂ (C q s)]

abbrev All := ∀ q s, C q s

def positive : Submodule ℂ (All L C) where
  carrier a := ∀ q, a q ∅ = 0
  zero_mem' := by intro q; rfl
  add_mem' := by intro a b ha hb q; change a q ∅+b q ∅=0; rw [ha,hb,add_zero]
  smul_mem' := by intro r a ha q; change r • a q ∅=0; rw [ha,smul_zero]
abbrev Pos := positive L C

def pure (t : ℕ) : Submodule ℂ (Pos L C) where
  carrier a := ∀ q s, q+s.card ≠ t → a.val q s = 0
  zero_mem' := by intro q s h; rfl
  add_mem' := by
    intro a b ha hb q s h
    change a.val q s+b.val q s=0
    rw [ha q s h,hb q s h,add_zero]
  smul_mem' := by
    intro r a ha q s h
    change r • a.val q s=0
    rw [ha q s h,smul_zero]
abbrev Total (N : ℕ) := pure L C (N+1)

/-- Homogeneous projection on the original positive cell product. -/
def cut (t : ℕ) : Module.End ℂ (Pos L C) where
  toFun a := ⟨fun q s => if q+s.card=t then a.val q s else 0, by
    intro q
    change (if q+(∅ : Finset L).card=t then a.val q ∅ else 0)=0
    split <;> simp_all only [a.property q]⟩
  map_add' a b := by
    apply Subtype.ext
    funext q s
    change (if q+s.card=t then a.val q s+b.val q s else 0) =
      (if q+s.card=t then a.val q s else 0)+(if q+s.card=t then b.val q s else 0)
    split <;> simp_all only [ite_true,ite_false,add_zero]
  map_smul' r a := by
    apply Subtype.ext
    funext q s
    change (if q+s.card=t then r • a.val q s else 0) =
      r • (if q+s.card=t then a.val q s else 0)
    split <;> simp_all only [ite_true,ite_false,smul_zero]

@[simp] theorem cut_apply (t : ℕ) (a : Pos L C) (q : ℕ) (s : Finset L) :
    (cut L C t a).val q s = if q+s.card=t then a.val q s else 0 := rfl

theorem cut_mem (t : ℕ) (a : Pos L C) : cut L C t a ∈ pure L C t := by
  intro q s h
  rw [cut_apply,if_neg h]

theorem cut_eq {t : ℕ} (a : Pos L C) (ha : a ∈ pure L C t) : cut L C t a = a := by
  apply Subtype.ext
  funext q s
  rw [cut_apply]
  split
  · rfl
  · exact (ha q s ‹_›).symm

theorem pure_zero_eq (a : Pos L C) (ha : a ∈ pure L C 0) : a = 0 := by
  apply Subtype.ext
  funext q s
  by_cases hs : s=∅
  · subst s
    exact a.property q
  · exact ha q s (by have hc := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs); omega)

@[simp] theorem cut_zero (a : Pos L C) : cut L C 0 a = 0 :=
  pure_zero_eq L C _ (cut_mem L C 0 a)

/-- Differentials and componentwise maps can be restricted to the homogeneous
positive total without changing the underlying cell values. -/
def gradedD (D : Module.End ℂ (Pos L C))
    (raises : ∀ t a, a ∈ pure L C t → D a ∈ pure L C (t+1))
    (N : ℕ) : Total L C N →ₗ[ℂ] Total L C (N+1) where
  toFun a := ⟨D a.val, raises (N+1) a.val a.property⟩
  map_add' a b := Subtype.ext (map_add D a.val b.val)
  map_smul' r a := Subtype.ext (map_smul D r a.val)

end P029Homogeneous
