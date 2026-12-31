import KnotHolonomy.ConditionalCore
import KnotHolonomy.BirthBounds
import KnotHolonomy.DiagonalPhase
import KnotHolonomy.ActionContinuity

/-!
# A concrete phase-integral model for the conditional lower bound

The action and birth endpoint are defined, not assumed. The remaining phase
hypotheses describe a real branch of the diagonal relation. No existence of
such a model for an actual knot is asserted in this file. The spectral and
crossing hypotheses likewise require a future instanton-theoretic bridge.
-/

namespace KnotHolonomy

open Set

/-- Explicit real-analytic branch data. These are hypotheses to be realized,
not axioms or a definition of an instanton invariant. -/
structure PhaseModel (m : ℝ) where
  beta : ℝ → ℝ
  u : ℝ → ℝ
  continuous_phase : ContinuousOn beta
    (Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m)))
  phase_range : ∀ t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m)),
    -2 * Real.pi ≤ beta t ∧ beta t ≤ 0
  positive_parameter : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)), 0 < u t
  diagonal_relation : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
    Real.sin t ^ 2 = Real.sin (u t / (2 * m)) ^ 2 +
      Real.sin (u t / m) ^ 2 / (4 * Real.sin (u t) ^ 2)
  lower_branch : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
    u t < Real.pi / 2 → beta t = -2 * Real.arctan
      (Real.tan (u t / (2 * m)) * Real.tan (u t) * Real.cos t / Real.sin t)
  upper_branch : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
    Real.pi / 2 ≤ u t → beta t ≤ -Real.pi

/-- This action is the already-defined real integral, not an abstract input. -/
noncomputable def PhaseModel.action {m : ℝ} (model : PhaseModel m) : ℝ → ℝ :=
  holonomyAction model.beta (birthFrequency m)

theorem scaled_holonomy_endpoint (m : ℝ) (hm : 0 < m) :
    2 * Real.pi * (3 / (10 * Real.pi * m)) = 3 / (5 * m) := by
  field_simp; ring

/-- The phase model provides the endpoint lower bound used by ConditionalCore. -/
theorem PhaseModel.action_lower {m : ℝ} (model : PhaseModel m) (hm : 2 ≤ m) :
    6 / (725 * Real.pi ^ 2 * m) ≤ model.action (3 / (10 * Real.pi * m)) := by
  unfold PhaseModel.action holonomyAction
  rw [scaled_holonomy_endpoint m (by linarith)]
  exact boundaryAction_lower_of_diagonal_and_branch_hypotheses hm
    (birthFrequency_phase_bound hm) model.continuous_phase
    (fun t ht => (model.phase_range t ht).2) model.positive_parameter
    model.diagonal_relation model.lower_branch model.upper_branch

/-- The concrete birth formula lies strictly before the upper endpoint. -/
theorem birthFrequency_lt_endpoint {m : ℝ} (hm : 2 ≤ m) :
    birthFrequency m < 3 / (10 * Real.pi * m) := by
  obtain ⟨hw, _, ha⟩ := birthFrequency_bounds hm
  have h := (lock_numeric_bounds m (birthFrequency m) hm hw ha).1
  linarith

theorem PhaseModel.action_continuousOn {m : ℝ} (model : PhaseModel m) (hm : 2 ≤ m) :
    ContinuousOn model.action (HolonomyInterval m (birthFrequency m)) := by
  apply holonomyAction_continuousOn (birthFrequency_lt_endpoint hm).le
  rw [scaled_holonomy_endpoint m (by linarith)]
  exact model.continuous_phase

@[simp] theorem PhaseModel.action_birth {m : ℝ} (model : PhaseModel m) :
    model.action (birthFrequency m) = 0 := by
  simp [PhaseModel.action]

theorem PhaseModel.action_endpoint_bounds {m : ℝ} (model : PhaseModel m) (hm : 2 ≤ m) :
    0 ≤ model.action (3 / (10 * Real.pi * m)) ∧
      model.action (3 / (10 * Real.pi * m)) ≤
        4 * (3 / (10 * Real.pi * m) - birthFrequency m) := by
  apply holonomyAction_bounds (birthFrequency_lt_endpoint hm).le
  · rw [scaled_holonomy_endpoint m (by linarith)]
    exact model.continuous_phase
  · rw [scaled_holonomy_endpoint m (by linarith)]
    exact model.phase_range

/-- With a concrete phase-integral model, only the explicitly supplied spectral
and crossing information remains as the invariant-theoretic input. This is a
conditional theorem about numerical data, not an actual unknotting theorem. -/
theorem PhaseModel.crossing_lower_bound
    {m : ℝ} (model : PhaseModel m) (hm : 2 ≤ m) (ell : ℤ) (P : ℕ)
    (D : Set (HolonomyInterval m (birthFrequency m))) (hD : Dense D)
    (spectral : HolonomyInterval m (birthFrequency m) → ℝ)
    (hspectrum : ∀ x ∈ D, ∃ j : ℤ,
      spectral x = model.action x - (ell : ℝ) +
        (j : ℝ) * (2 * (x : ℝ) - 1 / 2))
    (hwindow : ∀ x ∈ D, 0 ≤ spectral x ∧ spectral x ≤ 8 * m * (x : ℝ) ^ 2)
    (hcost : ∀ x ∈ D, spectral x ≤ 8 * (P : ℝ) * (x : ℝ) ^ 2) :
    Nat.ceil (m / 87) ≤ P := by
  obtain ⟨hw, ha_lower, ha_upper⟩ := birthFrequency_bounds hm
  obtain ⟨hend_lo, hend_hi⟩ := model.action_endpoint_bounds hm
  exact conditional_crossing_lower_bound m (birthFrequency m) ell model.action P hm hw
    ha_lower ha_upper (model.action_continuousOn hm) model.action_birth hend_lo hend_hi
    D hD spectral hspectrum hwindow hcost (model.action_lower hm)

end KnotHolonomy