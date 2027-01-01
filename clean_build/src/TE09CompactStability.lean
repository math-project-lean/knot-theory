import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Compact stability and finite patch induction for the original TE09 construction.
These are auxiliary lemmas. No TE09 regular-section existence is asserted here.
-/

open Set Topology

namespace P018.TE09

section CompactStability

variable {M V : Type*} [TopologicalSpace M] [NormedAddCommGroup V]

/-- A compact zero-parameter slice in an open good set has a uniform parameter ball. -/
theorem compact_open_tube {C : Set M} (hC : IsCompact C)
    {Good : Set (M × V)} (hGood : IsOpen Good)
    (hzero : ∀ p ∈ C, (p, (0 : V)) ∈ Good) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ C, ∀ v : V, ‖v‖ < ε → (p, v) ∈ Good := by
  have hslice : C ×ˢ ({0} : Set V) ⊆ Good := by
    rintro ⟨p, v⟩ ⟨hp, hv⟩
    have : v = 0 := by simpa only [Set.mem_singleton_iff] using hv
    subst v
    exact hzero p hp
  obtain ⟨U, W, _hU, hW, hCU, hzeroW, hprod⟩ :=
    generalized_tube_lemma hC isCompact_singleton hGood hslice
  have h0W : (0 : V) ∈ W := hzeroW (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 h0W
  refine ⟨ε, hε, ?_⟩
  intro p hp v hv
  exact hprod ⟨hCU hp, hball (by simpa only [Metric.mem_ball, dist_zero_right] using hv)⟩

/-- A closed bad locus disjoint from the compact zero-parameter slice remains avoided
for every sufficiently small parameter. -/
theorem compact_closed_avoidance {C : Set M} (hC : IsCompact C)
    {Bad : Set (M × V)} (hBad : IsClosed Bad)
    (hzero : ∀ p ∈ C, (p, (0 : V)) ∉ Bad) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ C, ∀ v : V, ‖v‖ < ε → (p, v) ∉ Bad :=
  compact_open_tube hC hBad.isOpen_compl hzero

/-- Relative version: closedness is needed only on `C × V`. -/
theorem compact_subtype_closed_avoidance {C : Set M} (hC : IsCompact C)
    {Bad : Set (C × V)} (hBad : IsClosed Bad)
    (hzero : ∀ p : C, (p, (0 : V)) ∉ Bad) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : C, ∀ v : V, ‖v‖ < ε → (p, v) ∉ Bad := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨ε, hε, h⟩ := compact_closed_avoidance
    (M := C) (V := V) isCompact_univ hBad (fun p _ => hzero p)
  exact ⟨ε, hε, fun p v hv => h p (Set.mem_univ p) v hv⟩

end CompactStability

section DeterminantStability

variable {M V E : Type*} [TopologicalSpace M] [NormedAddCommGroup V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual simultaneous zero-value, singular-derivative bad locus. -/
def zeroDetBad (F : M × V → E) (A : M × V → E →L[ℝ] E) : Set (M × V) :=
  {q | F q = 0 ∧ (A q).det = 0}

/-- Continuous values and continuous derivative operators make the bad locus closed. -/
theorem isClosed_zeroDetBad {F : M × V → E} {A : M × V → E →L[ℝ] E}
    (hF : Continuous F) (hA : Continuous A) : IsClosed (zeroDetBad F A) := by
  exact (isClosed_eq hF continuous_const).inter
    (isClosed_eq (ContinuousLinearMap.continuous_det.comp hA) continuous_const)

/-- Compact regularity survives a uniformly small parameter change for an actual continuous
function-value family and actual continuous derivative-operator family. -/
theorem compact_zero_det_stability {C : Set M} (hC : IsCompact C)
    {F : M × V → E} {A : M × V → E →L[ℝ] E}
    (hF : Continuous F) (hA : Continuous A)
    (hregular : ∀ p ∈ C, F (p, (0 : V)) = 0 → (A (p, (0 : V))).det ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ C, ∀ v : V,
      ‖v‖ < ε → F (p, v) = 0 → (A (p, v)).det ≠ 0 := by
  have hzero : ∀ p ∈ C, (p, (0 : V)) ∉ zeroDetBad F A := by
    intro p hp hbad
    exact hregular p hp hbad.1 hbad.2
  obtain ⟨ε, hε, h⟩ := compact_closed_avoidance hC (isClosed_zeroDetBad hF hA) hzero
  exact ⟨ε, hε, fun p hp v hv hz hdet => h p hp v hv ⟨hz, hdet⟩⟩

/-- The same stability result when the actual families are defined only over the compact set.
This avoids requiring global chart coordinates outside the previously treated patches. -/
theorem compact_subtype_zero_det_stability {C : Set M} (hC : IsCompact C)
    {F : C × V → E} {A : C × V → E →L[ℝ] E}
    (hF : Continuous F) (hA : Continuous A)
    (hregular : ∀ p : C, F (p, (0 : V)) = 0 → (A (p, (0 : V))).det ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : C, ∀ v : V,
      ‖v‖ < ε → F (p, v) = 0 → (A (p, v)).det ≠ 0 := by
  have hzero : ∀ p : C, (p, (0 : V)) ∉ zeroDetBad F A := by
    intro p hbad
    exact hregular p hbad.1 hbad.2
  obtain ⟨ε, hε, h⟩ :=
    compact_subtype_closed_avoidance hC (isClosed_zeroDetBad hF hA) hzero
  exact ⟨ε, hε, fun p v hv hz hdet => h p v hv ⟨hz, hdet⟩⟩

end DeterminantStability

section FinitePatches

variable {M Section : Type*}

/-- The union of the first `n` prescribed patches, in their prescribed order. -/
def patchUnion (K : ℕ → Set M) : ℕ → Set M
  | 0 => ∅
  | n + 1 => patchUnion K n ∪ K n

@[simp] theorem patchUnion_zero (K : ℕ → Set M) : patchUnion K 0 = ∅ := rfl

@[simp] theorem patchUnion_succ (K : ℕ → Set M) (n : ℕ) :
    patchUnion K (n + 1) = patchUnion K n ∪ K n := rfl

theorem mem_patchUnion (K : ℕ → Set M) (n : ℕ) (p : M) :
    p ∈ patchUnion K n ↔ ∃ i < n, p ∈ K i := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro hp
      rcases hp with hp | hp
      · obtain ⟨i, hi, hp⟩ := ih.mp hp
        exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
      · exact ⟨n, Nat.lt_succ_self n, hp⟩
    · rintro ⟨i, hi, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl (ih.mpr ⟨i, hi, hp⟩)
      · exact Or.inr hp

theorem isCompact_patchUnion [TopologicalSpace M] (K : ℕ → Set M) (n : ℕ)
    (hK : ∀ i < n, IsCompact (K i)) : IsCompact (patchUnion K n) := by
  induction n with
  | zero => exact isCompact_empty
  | succ n ih =>
    exact (ih (fun i hi => hK i (Nat.lt_succ_of_lt hi))).union (hK n (Nat.lt_succ_self n))

/-- Finite prescribed-order patching. The input step must actually preserve every previously
treated patch and establish the next one; this theorem only performs the finite induction. -/
theorem finite_patch_induction (Reg : Section → Set M → Prop) (K : ℕ → Set M)
    (hinit : ∃ s : Section, Reg s ∅)
    (hunion : ∀ s A B, Reg s A → Reg s B → Reg s (A ∪ B))
    (n : ℕ)
    (hstep : ∀ i < n, ∀ s : Section, Reg s (patchUnion K i) →
      ∃ t : Section, Reg t (patchUnion K i) ∧ Reg t (K i)) :
    ∃ s : Section, Reg s (patchUnion K n) := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    obtain ⟨t, hprevious, hnext⟩ := hstep n (Nat.lt_succ_self n) s hs
    exact ⟨t, hunion t _ _ hprevious hnext⟩

/-- The finite patch construction gives regularity on any set covered by its patches. -/
theorem finite_patch_induction_on_cover (Reg : Section → Set M → Prop)
    (K : ℕ → Set M) (C : Set M)
    (hinit : ∃ s : Section, Reg s ∅)
    (hunion : ∀ s A B, Reg s A → Reg s B → Reg s (A ∪ B))
    (hmono : ∀ s A B, A ⊆ B → Reg s B → Reg s A)
    (n : ℕ) (hcover : ∀ p ∈ C, ∃ i < n, p ∈ K i)
    (hstep : ∀ i < n, ∀ s : Section, Reg s (patchUnion K i) →
      ∃ t : Section, Reg t (patchUnion K i) ∧ Reg t (K i)) :
    ∃ s : Section, Reg s C := by
  obtain ⟨s, hs⟩ := finite_patch_induction Reg K hinit hunion n hstep
  exact ⟨s, hmono s C (patchUnion K n)
    (fun p hp => (mem_patchUnion K n p).mpr (hcover p hp)) hs⟩

end FinitePatches

end P018.TE09

#print axioms P018.TE09.compact_subtype_closed_avoidance
#print axioms P018.TE09.compact_subtype_zero_det_stability
#print axioms P018.TE09.finite_patch_induction_on_cover
