import TE03PureShuffleAdjacentSwap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

def shuffleUnlikeLeft {n : ℕ} (idx : Fin (n-1)) : Fin n :=
  ⟨idx.val, by
    have hi := idx.isLt
    omega⟩

def shuffleUnlikeRight {n : ℕ} (idx : Fin (n-1)) : Fin n :=
  ⟨idx.val+1, by
    have hi := idx.isLt
    omega⟩

theorem shuffleUnlike_adjacent {n : ℕ} (idx : Fin (n-1)) :
    (shuffleUnlikeRight (n := n) idx).val = (shuffleUnlikeLeft (n := n) idx).val+1 := rfl

abbrev ShuffleInteriorVertex (n : ℕ) :=
  {k : Fin (n+1) // 0 < k.val ∧ k.val < n}

/-- Adjacent step pairs enumerate exactly the physical interior omitted
vertices of the original degree n, including the empty low degrees. -/
def shuffleInteriorVertexEquiv (n : ℕ) : Fin (n-1) ≃ ShuffleInteriorVertex n where
  toFun idx :=
    ⟨⟨idx.val+1, by
      have hi := idx.isLt
      omega⟩, by
      have hi := idx.isLt
      change 0 < idx.val+1 ∧ idx.val+1 < n
      omega⟩
  invFun k :=
    ⟨k.val.val-1, by
      have hk := k.property
      omega⟩
  left_inv idx := by
    apply Fin.ext
    change idx.val+1-1 = idx.val
    omega
  right_inv k := by
    apply Subtype.ext
    apply Fin.ext
    change k.val.val-1+1 = k.val.val
    have hk := k.property
    omega

/-- Unlike adjacent steps, using only literal membership in the set of
X positions rather than inequality of the resulting singular maps. -/
def shuffleUnlikeAt {p q : ℕ} (w : ShuffleWord p q) (idx : Fin (p+q-1)) : Prop :=
  (shuffleUnlikeLeft idx ∈ w.val ∧ shuffleUnlikeRight idx ∉ w.val) ∨
    (shuffleUnlikeLeft idx ∉ w.val ∧ shuffleUnlikeRight idx ∈ w.val)

abbrev ShuffleUnlikeFaceIndex (p q : ℕ) :=
  {u : ShuffleWord p q × Fin (p+q-1) // shuffleUnlikeAt u.1 u.2}

instance instFintypeShuffleUnlikeFaceIndex (p q : ℕ) :
    Fintype (ShuffleUnlikeFaceIndex p q) := by
  classical
  delta ShuffleUnlikeFaceIndex
  infer_instance

theorem shuffleUnlikeAt_swap {p q : ℕ} (w : ShuffleWord p q) (idx : Fin (p+q-1))
    (h : shuffleUnlikeAt w idx) :
    shuffleUnlikeAt (shuffleSwap (shuffleUnlikeLeft idx) (shuffleUnlikeRight idx) w) idx := by
  unfold shuffleUnlikeAt at h
  simp only [shuffleUnlikeAt, shuffleSwap_x_mem, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inr ⟨hr, hl⟩
  · exact Or.inl ⟨hr, hl⟩

/-- Swap the two unlike steps while retaining the exact deletion label. -/
def shuffleUnlikeFaceSwap {p q : ℕ} (u : ShuffleUnlikeFaceIndex p q) :
    ShuffleUnlikeFaceIndex p q :=
  ⟨⟨shuffleSwap (shuffleUnlikeLeft u.val.2) (shuffleUnlikeRight u.val.2) u.val.1,
    u.val.2⟩, shuffleUnlikeAt_swap u.val.1 u.val.2 u.property⟩

theorem shuffleUnlikeFaceSwap_involutive {p q : ℕ} :
    Function.Involutive (shuffleUnlikeFaceSwap : ShuffleUnlikeFaceIndex p q →
      ShuffleUnlikeFaceIndex p q) := by
  intro u
  apply Subtype.ext
  apply Prod.ext
  · exact shuffleSwap_involutive (shuffleUnlikeLeft u.val.2)
      (shuffleUnlikeRight u.val.2) u.val.1
  · rfl

theorem shuffleUnlikeFaceSwap_ne {p q : ℕ} (u : ShuffleUnlikeFaceIndex p q) :
    shuffleUnlikeFaceSwap u ≠ u := by
  intro he
  have hw := congrArg (fun v : ShuffleUnlikeFaceIndex p q => v.val.1) he
  change shuffleSwap (shuffleUnlikeLeft u.val.2) (shuffleUnlikeRight u.val.2) u.val.1 =
    u.val.1 at hw
  have hm := shuffleSwap_x_mem (shuffleUnlikeLeft u.val.2) (shuffleUnlikeRight u.val.2)
    u.val.1 (shuffleUnlikeLeft u.val.2)
  rw [Equiv.swap_apply_left, hw] at hm
  have hp := u.property
  unfold shuffleUnlikeAt at hp
  rcases hp with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact hr (hm.mp hl)
  · exact hl (hm.mpr hr)

/-- The vertex of the original simplex deleted by this label. -/
def shuffleUnlikeFaceOmittedVertex {p q : ℕ} (u : ShuffleUnlikeFaceIndex p q) :
    Fin (p+q+1) :=
  (shuffleInteriorVertexEquiv (p+q) u.val.2).val

theorem shuffleUnlikeFaceOmittedVertex_val {p q : ℕ} (u : ShuffleUnlikeFaceIndex p q) :
    (shuffleUnlikeFaceOmittedVertex u).val = u.val.2.val+1 := rfl

theorem shuffleUnlikeFaceSwap_omittedVertex {p q : ℕ} (u : ShuffleUnlikeFaceIndex p q) :
    shuffleUnlikeFaceOmittedVertex (shuffleUnlikeFaceSwap u) =
      shuffleUnlikeFaceOmittedVertex u := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
