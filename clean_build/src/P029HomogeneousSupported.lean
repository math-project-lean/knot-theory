import P029HomogeneousTotal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

namespace P029Homogeneous
universe u v
variable (L : Type u) [DecidableEq L]
variable (C : ℕ → Finset L → Type v)
variable [∀ q s, AddCommGroup (C q s)] [∀ q s, Module ℂ (C q s)]

abbrev SupportedCell (N : ℕ) :=
  {b : ℕ × Finset L // b.2.Nonempty ∧ b.1+b.2.card=N+1}

/-- The inverse array is explicitly zero away from nonempty cells of the
given original grade. Its supported values are unchanged. -/
def extendSupportedArray (N : ℕ)
    (f : (b : SupportedCell L N) → C b.val.1 b.val.2) :
    Total L C N :=
  ⟨⟨fun q s => if h : s.Nonempty ∧ q+s.card=N+1 then f ⟨(q,s),h⟩ else 0, by
    intro q
    dsimp only
    rw [dif_neg (by simp only [Finset.not_nonempty_empty, false_and, not_false_eq_true])]⟩, by
    intro q s hneq
    dsimp only
    rw [dif_neg (fun h => hneq h.2)]⟩

theorem extendSupportedArray_supported (N : ℕ)
    (f : (b : SupportedCell L N) → C b.val.1 b.val.2)
    (b : SupportedCell L N) :
    (extendSupportedArray L C N f).val.val b.val.1 b.val.2 = f b := by
  change (if h : b.val.2.Nonempty ∧ b.val.1+b.val.2.card=N+1 then
    f ⟨(b.val.1,b.val.2),h⟩ else 0) = f b
  rw [dif_pos b.property]

/-- The original nested positive/homogeneous submodules are exactly their
values on the supported original (q,s) cells. -/
def totalSupportedEquiv (N : ℕ) :
    Total L C N ≃ₗ[ℂ]
      ((b : SupportedCell L N) → C b.val.1 b.val.2) where
  toFun a b := a.val.val b.val.1 b.val.2
  invFun := extendSupportedArray L C N
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext q s
    change (if h : s.Nonempty ∧ q+s.card=N+1 then a.val.val q s else 0) = a.val.val q s
    by_cases h : s.Nonempty ∧ q+s.card=N+1
    · rw [dif_pos h]
    · rw [dif_neg h]
      symm
      by_cases hs : s.Nonempty
      · exact a.property q s (fun hq => h ⟨hs,hq⟩)
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        exact a.val.property q
  right_inv f := by
    funext b
    exact extendSupportedArray_supported L C N f b
  map_add' a b := rfl
  map_smul' c a := rfl


end P029Homogeneous
