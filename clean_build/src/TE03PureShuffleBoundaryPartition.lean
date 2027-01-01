import TE03PureShuffleUnlikeBoundarySubsum
import Mathlib.Data.Fintype.BigOperators

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- The preceding step, or the first step at the first vertex. -/
def shuffleRawBoundaryBefore {p q k : ℕ} (e : p + q = k + 1)
    (d : Fin (k + 2)) : Fin (p + q) :=
  ⟨d.val - 1, by
    have hd := d.isLt
    omega⟩

/-- The following step, or the last step at the last vertex. -/
def shuffleRawBoundaryAfter {p q k : ℕ} (e : p + q = k + 1)
    (d : Fin (k + 2)) : Fin (p + q) :=
  ⟨min d.val k, by
    have hb := min_le_right d.val k
    omega⟩

theorem shuffleRawBoundarySteps_first {p q k : ℕ} (e : p + q = k + 1)
    (d : Fin (k + 2)) (h : d.val = 0) :
    (shuffleRawBoundaryBefore e d).val = 0 ∧ (shuffleRawBoundaryAfter e d).val = 0 := by
  constructor
  · change d.val - 1 = 0
    omega
  · change min d.val k = 0
    rw [h, min_eq_left (Nat.zero_le k)]

theorem shuffleRawBoundarySteps_last {p q k : ℕ} (e : p + q = k + 1)
    (d : Fin (k + 2)) (h : d.val = k + 1) :
    (shuffleRawBoundaryBefore e d).val = k ∧ (shuffleRawBoundaryAfter e d).val = k := by
  constructor
  · change d.val - 1 = k
    omega
  · change min d.val k = k
    exact min_eq_right (by omega)

theorem shuffleRawBoundarySteps_interior {p q k : ℕ} (e : p + q = k + 1)
    (d : Fin (k + 2)) (h : 0 < d.val ∧ d.val < k + 1) :
    shuffleRawBoundaryBefore e d = shuffleUnlikeLeft (shuffleRawInteriorIndex e d h) ∧
      shuffleRawBoundaryAfter e d = shuffleUnlikeRight (shuffleRawInteriorIndex e d h) := by
  constructor
  · apply Fin.ext
    rfl
  · apply Fin.ext
    change min d.val k = d.val - 1 + 1
    have hlo := h.1
    have hhi := h.2
    have hd : d.val ≤ k := by omega
    calc
      min d.val k = d.val := min_eq_left hd
      _ = d.val - 1 + 1 := by omega

def shuffleRawBoundaryX {p q k : ℕ} (e : p + q = k + 1)
    (v : ShuffleWord p q × Fin (k + 2)) : Prop :=
  shuffleRawBoundaryBefore e v.2 ∈ v.1.val ∧ shuffleRawBoundaryAfter e v.2 ∈ v.1.val

def shuffleRawBoundaryY {p q k : ℕ} (e : p + q = k + 1)
    (v : ShuffleWord p q × Fin (k + 2)) : Prop :=
  shuffleRawBoundaryBefore e v.2 ∉ v.1.val ∧ shuffleRawBoundaryAfter e v.2 ∉ v.1.val

/-- The existing unlike label is exactly a disagreement between the
two probes. The endpoint probes coincide, so neither endpoint is unlike. -/
theorem shuffleRawBoundaryUnlike_iff_steps {p q k : ℕ} (e : p + q = k + 1)
    (v : ShuffleWord p q × Fin (k + 2)) :
    shuffleRawBoundaryUnlike e v ↔
      (shuffleRawBoundaryBefore e v.2 ∈ v.1.val ∧ shuffleRawBoundaryAfter e v.2 ∉ v.1.val) ∨
      (shuffleRawBoundaryBefore e v.2 ∉ v.1.val ∧ shuffleRawBoundaryAfter e v.2 ∈ v.1.val) := by
  constructor
  · rintro ⟨hi, hu⟩
    rcases shuffleRawBoundarySteps_interior e v.2 hi with ⟨hl, hr⟩
    rw [hl, hr]
    exact hu
  · intro hu
    have hne : shuffleRawBoundaryBefore e v.2 ≠ shuffleRawBoundaryAfter e v.2 := by
      intro hEq
      rw [hEq] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 h1
      · exact h1 h2
    have hlo : 0 < v.2.val := by
      by_contra hn
      have h0 : v.2.val = 0 := by omega
      obtain ⟨h1, h2⟩ := shuffleRawBoundarySteps_first e v.2 h0
      exact hne (Fin.ext (h1.trans h2.symm))
    have hhi : v.2.val < k + 1 := by
      by_contra hn
      have hub := v.2.isLt
      have hlast : v.2.val = k + 1 := by omega
      obtain ⟨h1, h2⟩ := shuffleRawBoundarySteps_last e v.2 hlast
      exact hne (Fin.ext (h1.trans h2.symm))
    have hi : 0 < v.2.val ∧ v.2.val < k + 1 := ⟨hlo, hhi⟩
    rcases shuffleRawBoundarySteps_interior e v.2 hi with ⟨hl, hr⟩
    rw [hl, hr] at hu
    exact ⟨hi, hu⟩

theorem shuffleRawBoundary_trichotomy {p q k : ℕ} (e : p + q = k + 1)
    (v : ShuffleWord p q × Fin (k + 2)) :
    shuffleRawBoundaryUnlike e v ∨ shuffleRawBoundaryX e v ∨ shuffleRawBoundaryY e v := by
  by_cases hl : shuffleRawBoundaryBefore e v.2 ∈ v.1.val
  · by_cases hr : shuffleRawBoundaryAfter e v.2 ∈ v.1.val
    · exact Or.inr (Or.inl ⟨hl, hr⟩)
    · exact Or.inl ((shuffleRawBoundaryUnlike_iff_steps e v).mpr (Or.inl ⟨hl, hr⟩))
  · by_cases hr : shuffleRawBoundaryAfter e v.2 ∈ v.1.val
    · exact Or.inl ((shuffleRawBoundaryUnlike_iff_steps e v).mpr (Or.inr ⟨hl, hr⟩))
    · exact Or.inr (Or.inr ⟨hl, hr⟩)

theorem shuffleRawBoundary_disjoint {p q k : ℕ} (e : p + q = k + 1)
    (v : ShuffleWord p q × Fin (k + 2)) :
    (shuffleRawBoundaryUnlike e v → ¬ shuffleRawBoundaryX e v) ∧
      (shuffleRawBoundaryUnlike e v → ¬ shuffleRawBoundaryY e v) ∧
      (shuffleRawBoundaryX e v → ¬ shuffleRawBoundaryY e v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hu hx
    rcases (shuffleRawBoundaryUnlike_iff_steps e v).mp hu with ⟨_, hr⟩ | ⟨hl, _⟩
    · exact hr hx.2
    · exact hl hx.1
  · intro hu hy
    rcases (shuffleRawBoundaryUnlike_iff_steps e v).mp hu with ⟨hl, _⟩ | ⟨_, hr⟩
    · exact hy.1 hl
    · exact hy.2 hr
  · intro hx hy
    exact hy.1 hx.1

abbrev ShuffleXBoundaryLabel {p q k : ℕ} (e : p + q = k + 1) :=
  {v : ShuffleWord p q × Fin (k + 2) // shuffleRawBoundaryX e v}

abbrev ShuffleYBoundaryLabel {p q k : ℕ} (e : p + q = k + 1) :=
  {v : ShuffleWord p q × Fin (k + 2) // shuffleRawBoundaryY e v}

instance instFintypeShuffleXBoundaryLabel {p q k : ℕ} (e : p + q = k + 1) :
    Fintype (ShuffleXBoundaryLabel e) := by
  classical
  delta ShuffleXBoundaryLabel
  infer_instance

instance instFintypeShuffleYBoundaryLabel {p q k : ℕ} (e : p + q = k + 1) :
    Fintype (ShuffleYBoundaryLabel e) := by
  classical
  delta ShuffleYBoundaryLabel
  infer_instance

private def shuffleRawBoundaryClassify {p q k : ℕ} (e : p + q = k + 1)
    (v : ShuffleWord p q × Fin (k + 2)) :
    ShuffleUnlikeBoundaryLabel e ⊕ (ShuffleXBoundaryLabel e ⊕ ShuffleYBoundaryLabel e) := by
  classical
  exact if hu : shuffleRawBoundaryUnlike e v then Sum.inl ⟨v, hu⟩
    else if hx : shuffleRawBoundaryX e v then Sum.inr (Sum.inl ⟨v, hx⟩)
    else Sum.inr (Sum.inr ⟨v, ((shuffleRawBoundary_trichotomy e v).resolve_left hu).resolve_left hx⟩)

private def shuffleRawBoundaryForget {p q k : ℕ} (e : p + q = k + 1) :
    ShuffleUnlikeBoundaryLabel e ⊕ (ShuffleXBoundaryLabel e ⊕ ShuffleYBoundaryLabel e) →
      ShuffleWord p q × Fin (k + 2) :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

/-- The genuine split of all original labels, with the underlying
word and omitted vertex kept literally unchanged. -/
def shuffleRawBoundaryPartitionEquiv {p q k : ℕ} (e : p + q = k + 1) :
    (ShuffleWord p q × Fin (k + 2)) ≃
      ShuffleUnlikeBoundaryLabel e ⊕ (ShuffleXBoundaryLabel e ⊕ ShuffleYBoundaryLabel e) where
  toFun := shuffleRawBoundaryClassify e
  invFun := shuffleRawBoundaryForget e
  left_inv v := by
    by_cases hu : shuffleRawBoundaryUnlike e v
    · simp only [shuffleRawBoundaryClassify, dite_eq_left hu, shuffleRawBoundaryForget, Sum.elim_inl]
    · by_cases hx : shuffleRawBoundaryX e v
      · simp only [shuffleRawBoundaryClassify, dite_eq_right hu, dite_eq_left hx, shuffleRawBoundaryForget,
          Sum.elim_inr, Sum.elim_inl]
      · simp only [shuffleRawBoundaryClassify, dite_eq_right hu, dite_eq_right hx, shuffleRawBoundaryForget,
          Sum.elim_inr]
  right_inv v := by
    rcases v with u | (x | y)
    · change shuffleRawBoundaryClassify e u.val = Sum.inl u
      unfold shuffleRawBoundaryClassify
      split
      · rfl
      · rename_i hn
        exact (hn u.property).elim
    · have hx := x.property
      have hu : ¬ shuffleRawBoundaryUnlike e x.val :=
        fun h => (shuffleRawBoundary_disjoint e x.val).1 h hx
      change shuffleRawBoundaryClassify e x.val = Sum.inr (Sum.inl x)
      unfold shuffleRawBoundaryClassify
      split
      · rename_i h
        exact (hu h).elim
      · rfl
    · have hy := y.property
      have hu : ¬ shuffleRawBoundaryUnlike e y.val :=
        fun h => (shuffleRawBoundary_disjoint e y.val).2.1 h hy
      have hx : ¬ shuffleRawBoundaryX e y.val :=
        fun h => (shuffleRawBoundary_disjoint e y.val).2.2 h hy
      change shuffleRawBoundaryClassify e y.val = Sum.inr (Sum.inr y)
      unfold shuffleRawBoundaryClassify
      split
      · rename_i h
        exact (hu h).elim
      · rfl

/-- Each term of the original finite boundary sum occurs once in the
three raw subtype sums with its original coefficients and simplex. -/
theorem shuffleRawBoundary_partition_sum (X Y : TopCat.{0}) {p q k : ℕ}
    (e : p + q = k + 1) (a : originalSimplex X p) (b : originalSimplex Y q) :
    (∑ w : ShuffleWord p q, ∑ d : Fin (k + 2), shuffleRawBoundaryTerm X Y e a b (w, d)) =
      (∑ u : ShuffleUnlikeBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b u.val) +
        ((∑ x : ShuffleXBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b x.val) +
          ∑ y : ShuffleYBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b y.val) := by
  calc
    _ = ∑ v : ShuffleWord p q × Fin (k + 2), shuffleRawBoundaryTerm X Y e a b v :=
      (Fintype.sum_prod_type (shuffleRawBoundaryTerm X Y e a b)).symm
    _ = ∑ v : ShuffleUnlikeBoundaryLabel e ⊕ (ShuffleXBoundaryLabel e ⊕ ShuffleYBoundaryLabel e),
        shuffleRawBoundaryTerm X Y e a b (shuffleRawBoundaryForget e v) := by
      symm
      apply Fintype.sum_equiv (shuffleRawBoundaryPartitionEquiv e).symm
      intro v
      rfl
    _ = _ := by
      simp only [Fintype.sum_sum_type, shuffleRawBoundaryForget, Sum.elim_inl, Sum.elim_inr]

theorem shuffleRawBoundary_partition_sum_no_unlike (X Y : TopCat.{0}) {p q k : ℕ}
    (e : p + q = k + 1) (a : originalSimplex X p) (b : originalSimplex Y q) :
    (∑ w : ShuffleWord p q, ∑ d : Fin (k + 2), shuffleRawBoundaryTerm X Y e a b (w, d)) =
      (∑ x : ShuffleXBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b x.val) +
        ∑ y : ShuffleYBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b y.val := by
  rw [shuffleRawBoundary_partition_sum X Y e a b, shuffleUnlikeBoundarySubsum_zero X Y e a b,
    zero_add]

#print axioms shuffleRawBoundary_trichotomy
#print axioms shuffleRawBoundary_disjoint
#print axioms shuffleRawBoundary_partition_sum
#print axioms shuffleRawBoundary_partition_sum_no_unlike
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
