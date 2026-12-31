import KnotHolonomy.Unknotting.DiagramEquivalence.TripleBranchNormalForm

/-!
# Collision bounds for the actual raw triple normal form

These are polynomial facts about TripleBranchNormalForm.tripleModel on
Real times and Real source parameters. They do not use the cutoff template,
Circle arcs, a generic movie, or global node completeness.
-/

noncomputable section
open Function
set_option autoImplicit false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.RawTripleCollisionBounds

open TripleBranchNormalForm

/-- Every branch of the actual raw model is injective, for every real time. -/
theorem branch_injective (t : ℝ) (i : Fin 3) : Injective (tripleModel t i) := by
  intro s u he
  fin_cases i
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he
  · exact congrArg Prod.fst he

/-- The horizontal and vertical branches meet only at their source origins. -/
theorem zero_one_collision_iff (t s u : ℝ) :
    tripleModel t 0 s = tripleModel t 1 u ↔ s = 0 ∧ u = 0 := by
  constructor
  · intro he
    exact ⟨congrArg Prod.fst he, (congrArg Prod.snd he).symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The horizontal and diagonal branches have precisely the source pair (-t,-t). -/
theorem zero_two_collision_iff (t s u : ℝ) :
    tripleModel t 0 s = tripleModel t 2 u ↔ s = u ∧ u = -t := by
  constructor
  · intro he
    have hs : s = u := congrArg Prod.fst he
    have hy : 0 = u + t := congrArg Prod.snd he
    exact ⟨hs, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    apply Prod.ext
    · rfl
    · change 0 = -t + t
      ring

/-- The vertical and diagonal branches have precisely the source pair (t,0). -/
theorem one_two_collision_iff (t s u : ℝ) :
    tripleModel t 1 s = tripleModel t 2 u ↔ s = t ∧ u = 0 := by
  constructor
  · intro he
    have hx : 0 = u := congrArg Prod.fst he
    have hy : s = u + t := congrArg Prod.snd he
    exact ⟨by linarith, hx.symm⟩
  · rintro ⟨rfl, rfl⟩
    apply Prod.ext
    · rfl
    · simp [tripleModel]

/-- Every distinct raw model double pair uses different branches and has
both source parameters bounded by the actual absolute movie time.
The statement includes the three coincident planar nodes at time zero. -/
theorem collision_capture (t : ℝ) (i j : Fin 3) (s u : ℝ)
    (hne : (i, s) ≠ (j, u)) (he : tripleModel t i s = tripleModel t j u) :
    i ≠ j ∧ |s| ≤ |t| ∧ |u| ≤ |t| := by
  have hij : i ≠ j := by
    intro hij
    subst j
    exact hne (Prod.ext rfl (branch_injective t i he))
  refine ⟨hij, ?_⟩
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · rcases (zero_one_collision_iff t s u).mp he with ⟨rfl, rfl⟩
    simpa only [abs_zero] using And.intro (abs_nonneg t) (abs_nonneg t)
  · rcases (zero_two_collision_iff t s u).mp he with ⟨hsu, hu⟩
    rw [hsu, hu, abs_neg]
    exact ⟨le_rfl, le_rfl⟩
  · rcases (zero_one_collision_iff t u s).mp he.symm with ⟨rfl, rfl⟩
    simpa only [abs_zero] using And.intro (abs_nonneg t) (abs_nonneg t)
  · exact False.elim (hij rfl)
  · rcases (one_two_collision_iff t s u).mp he with ⟨rfl, rfl⟩
    exact ⟨le_rfl, by simp only [abs_zero]; exact abs_nonneg _⟩
  · rcases (zero_two_collision_iff t u s).mp he.symm with ⟨hus, hs⟩
    rw [hus, hs, abs_neg]
    exact ⟨le_rfl, le_rfl⟩
  · rcases (one_two_collision_iff t u s).mp he.symm with ⟨rfl, rfl⟩
    exact ⟨by simp only [abs_zero]; exact abs_nonneg _, le_rfl⟩
  · exact False.elim (hij rfl)

/-- A nonzero common source dilation preserves distinct source pairs and
therefore exposes the actual raw physical-parameter collision bounds. -/
theorem scaled_collision_capture (t r : ℝ) (hr : r ≠ 0)
    (i j : Fin 3) (s u : ℝ) (hne : (i, s) ≠ (j, u))
    (he : tripleModel t i (r*s) = tripleModel t j (r*u)) :
    i ≠ j ∧ |r*s| ≤ |t| ∧ |r*u| ≤ |t| := by
  have hne' : (i, r*s) ≠ (j, r*u) := by
    intro hp
    have hij : i = j := congrArg Prod.fst hp
    have hs : r*s = r*u := congrArg Prod.snd hp
    exact hne (Prod.ext hij (mul_left_cancel₀ hr hs))
  exact collision_capture t i j (r*s) (r*u) hne' he

private theorem normalized_parameter_bound (δ τ r s : ℝ)
    (hδ : 0 < δ) (hτ : |τ| ≤ 1 / 4) (hs : |r*s| ≤ |δ*τ|) :
    |(r/δ)*s| ≤ 1 / 4 := by
  rw [show (r/δ)*s = (r*s)/δ by ring, abs_div, abs_of_pos hδ]
  apply (div_le_iff₀ hδ).mpr
  rw [abs_mul δ τ, abs_of_pos hδ] at hs
  have hb := mul_le_mul_of_nonneg_left hτ hδ.le
  nlinarith

/-- At actual time δ*τ the normalized raw source parameters lie in the
quarter core. The source dilation r and physical scale δ may differ. -/
theorem normalized_scaled_collision_capture (δ τ r : ℝ)
    (hδ : 0 < δ) (hτ : |τ| ≤ 1 / 4) (hr : r ≠ 0)
    (i j : Fin 3) (s u : ℝ) (hne : (i, s) ≠ (j, u))
    (he : tripleModel (δ*τ) i (r*s) = tripleModel (δ*τ) j (r*u)) :
    i ≠ j ∧ |(r/δ)*s| ≤ 1 / 4 ∧ |(r/δ)*u| ≤ 1 / 4 := by
  obtain ⟨hij, hs, hu⟩ := scaled_collision_capture (δ*τ) r hr i j s u hne he
  exact ⟨hij, normalized_parameter_bound δ τ r s hδ hτ hs,
    normalized_parameter_bound δ τ r u hδ hτ hu⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.RawTripleCollisionBounds