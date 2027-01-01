import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06NormalLengthLower
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
theorem first_exit (d : ℝ → ℝ) (a b R : ℝ) (cd : ContinuousOn d (Icc a b)) (ha : d a < R)
    (outside : ∃ t ∈ Icc a b, R ≤ d t) :
    ∃ s ∈ Icc a b, d s = R ∧ ∀ u ∈ Icc a s, d u ≤ R := by
  let S := Icc a b ∩ d ⁻¹' ({R} : Set ℝ)
  have cp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (cd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have crossing (x) (hx : x ∈ Icc a b) (hd : R ≤ d x) : ∃ u ∈ Icc a x, d u = R :=
    intermediate_value_Icc hx.1 (cd.mono (Icc_subset_Icc_right hx.2)) ⟨ha.le,hd⟩
  obtain ⟨x,hx,hd⟩ := outside
  obtain ⟨u,hu,du⟩ := crossing x hx hd
  obtain ⟨s,hs,min⟩ := cp.exists_isMinOn (show S.Nonempty from ⟨u,⟨hu.1,hu.2.trans hx.2⟩,du⟩) (f := id) continuousOn_id
  refine ⟨s,hs.1,hs.2,?_⟩
  intro y hy; by_contra! hh
  obtain ⟨w,hw,dw⟩ := crossing y ⟨hy.1,hy.2.trans hs.1.2⟩ hh.le
  have ws : w ∈ S := ⟨⟨hw.1,hw.2.trans (hy.2.trans hs.1.2)⟩,dw⟩
  have sw : s ≤ w := min ws
  have e : s = y := le_antisymm (sw.trans hw.2) hy.2
  exact hh.ne (e ▸ (show d s = R from hs.2)).symm
def cutRadius (c R d r : ℝ) := if d < R then min c r else c
theorem barrier_segment (a b R c : ℝ) (d r L : ℝ → ℝ) (hab : a ≤ b) (cd : ContinuousOn d (Icc a b))
    (nonneg : 0 ≤ L b) (mono : ∀ t ∈ Icc a b, L t ≤ L b)
    (bd : ∀ t ∈ Icc a b, d t = R → c ≤ r t)
    (lower : ∀ t ∈ Icc a b, (∀ x ∈ Icc a t, d x ≤ R) → r t-r a ≤ L t) :
    cutRadius c R (d b) (r b)-cutRadius c R (d a) (r a) ≤ L b := by
  have upper (x y) : cutRadius c R x y ≤ c := by unfold cutRadius; split <;> simp
  by_cases start : d a < R
  · rw [show cutRadius c R (d a) (r a) = min c (r a) from if_pos start]
    by_cases already : c ≤ r a
    · rw [min_eq_left already]; linarith [upper (d b) (r b)]
    · rw [min_eq_right (le_of_not_ge already)]
      by_cases exits : ∃ t ∈ Icc a b, R ≤ d t
      · obtain ⟨t,ht,he,up⟩ := first_exit d a b R cd start exits
        linarith [upper (d b) (r b),lower t ht up,bd t ht he,mono t ht]
      · push_neg at exits
        have bIn := exits b ⟨hab,le_rfl⟩
        rw [cutRadius,if_pos bIn]
        linarith [min_le_right c (r b),lower b ⟨hab,le_rfl⟩ (fun x hx => (exits x hx).le)]
  · have h : cutRadius c R (d a) (r a) = c := if_neg start
    rw [h]; linarith [upper (d b) (r b)]
#print axioms first_exit
#print axioms barrier_segment
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
