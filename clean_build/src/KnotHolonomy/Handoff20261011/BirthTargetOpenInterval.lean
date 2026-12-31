import KnotHolonomy.Handoff20261011.BirthTargetGlobalRegularity

/-!
# One genuine smooth interval covering the original compact target

Analytic germs are used to produce actual open neighborhoods of all points of
[0,u_b].  Their union is restricted to one interval (-ε,u_b+ε).  Every strict
physical inequality and each generator's infinite regularity hold on that
whole interval, including a two-sided neighborhood of signed birth.
This constructs an interval; it does not extend the old total representation
curve, whose definition has a constant fallback outside its original domain.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence

namespace KnotHolonomy.Handoff20261011

/-- Bundle only the actual scalar and matrix values, with the existing carriers. -/
def birthTargetGeneratorData (m : ℕ) (u : ℝ) : ℝ × (Matrix2 × Matrix2) :=
  (birthPhaseAngle m u, (birthMeridian m u, birthPartner m u))

theorem birthTargetCompact_generatorData_contDiffAt (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    ContDiffAt ℝ ω (birthTargetGeneratorData m) u :=
  (birthTargetCompact_phase_contDiffAt m hm hu).prodMk
    ((birthTargetCompact_meridian_contDiffAt m hm hu).prodMk
      (birthTargetCompact_partner_contDiffAt m hm hu))

/-- Analytic order produces a genuine smooth neighborhood.  Its scalar bounds
are obtained by continuity of the literal formulas. -/
theorem exists_birthTargetLocalRegularOpen (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    ∃ V : TopologicalSpace.Opens ℝ, u ∈ V ∧
      ContDiffOn ℝ ∞ (birthTargetGeneratorData m) V ∧
      ∀ x ∈ V, |x| < 1 ∧ diagonalQ m x ∈ Ioo (0 : ℝ) 1 ∧
        birthPhaseAngle m x ∈ Ioo (0 : ℝ) (1 / (m : ℝ)) ∧ |birthPhaseS m x| < 1 := by
  obtain ⟨s, hs, hreg⟩ := (birthTargetCompact_generatorData_contDiffAt m hm hu).contDiffOn
    (m := ∞) (by simp) (by intro _; rfl)
  have huabs : |u| < 1 := abs_lt.mpr
    ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hu.1,
      lt_of_le_of_lt hu.2 (birthTargetTerminalParameter_mem m hm).2⟩
  have hunit : ∀ᶠ x : ℝ in 𝓝 u, |x| < 1 :=
    (show ContinuousAt (fun x : ℝ => |x|) u from continuousAt_id.abs).eventually
      (isOpen_Iio.mem_nhds huabs)
  have hq := (birthTarget_diagonalQ_contDiffAt_unit m hm
    (birthTargetCompact_mem_unit m hm hu)).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (birthTargetCompact_q_bounds m hm hu))
  have ht := birthTargetCompact_phase_bounds m hm hu
  have htheta := (birthTargetCompact_phase_contDiffAt m hm hu).continuousAt.eventually
    (isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.1⟩)
  have hS := (birthTargetCompact_phaseS_contDiffAt m hm hu).continuousAt.abs.eventually
    (isOpen_Iio.mem_nhds (birthTargetCompact_phaseS_abs_lt_one m hm hu))
  have hall : {x : ℝ | x ∈ s ∧ |x| < 1 ∧ diagonalQ m x ∈ Ioo (0 : ℝ) 1 ∧
      birthPhaseAngle m x ∈ Ioo (0 : ℝ) (1 / (m : ℝ)) ∧ |birthPhaseS m x| < 1} ∈ 𝓝 u := by
    filter_upwards [hs, hunit, hq, htheta, hS] with x hxs hxu hxq hxt hxS
    exact ⟨hxs, hxu, hxq, hxt, hxS⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨⟨Metric.ball u ε, Metric.isOpen_ball⟩, ?_, hreg.mono (fun x hx => (hball hx).1), ?_⟩
  · change dist u u < ε
    simpa only [dist_self] using hε
  · exact fun x hx => (hball hx).2

/-- The actual local neighborhoods cover every point of the prescribed compact
image. Infinite regularity is retained on their genuine open union. -/
theorem exists_birthTargetRegularOpen (m : ℕ) (hm : 2 ≤ m) :
    ∃ V : TopologicalSpace.Opens ℝ,
      Icc (0 : ℝ) (birthTargetTerminalParameter m hm) ⊆ V ∧
      ContDiffOn ℝ ∞ (birthTargetGeneratorData m) V ∧
      ∀ x ∈ V, |x| < 1 ∧ diagonalQ m x ∈ Ioo (0 : ℝ) 1 ∧
        birthPhaseAngle m x ∈ Ioo (0 : ℝ) (1 / (m : ℝ)) ∧ |birthPhaseS m x| < 1 := by
  classical
  let T := Icc (0 : ℝ) (birthTargetTerminalParameter m hm)
  choose V hV using fun u : T => exists_birthTargetLocalRegularOpen m hm u.property
  let U : TopologicalSpace.Opens ℝ :=
    ⟨⋃ u : T, (V u : Set ℝ), isOpen_iUnion (fun u => (V u).isOpen)⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, (hV ⟨x, hx⟩).1⟩
  · intro x hx
    obtain ⟨u, hu⟩ := mem_iUnion.mp hx
    exact (((hV u).2.1 x hu).contDiffAt ((V u).isOpen.mem_nhds hu)).contDiffWithinAt
  · intro x hx
    obtain ⟨u, hu⟩ := mem_iUnion.mp hx
    exact (hV u).2.2 x hu

/-- An open set containing a real compact interval contains an actual open
interval with both endpoints enlarged.  The proof uses its endpoint balls. -/
theorem exists_paddedInterval_subset_open (b : ℝ) (hb : 0 ≤ b)
    (V : TopologicalSpace.Opens ℝ) (hV : Icc (0 : ℝ) b ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (-δ) (b + δ) ⊆ V := by
  obtain ⟨ε0, hε0, h0⟩ := Metric.isOpen_iff.mp V.isOpen 0 (hV ⟨le_rfl, hb⟩)
  obtain ⟨εb, hεb, hbV⟩ := Metric.isOpen_iff.mp V.isOpen b (hV ⟨hb, le_rfl⟩)
  refine ⟨min ε0 εb, lt_min hε0 hεb, ?_⟩
  intro x hx
  by_cases hx0 : x < 0
  · apply h0
    change dist x 0 < ε0
    rw [Real.dist_eq, sub_zero, abs_of_neg hx0]
    linarith [hx.1, min_le_left ε0 εb]
  · have hx0' : 0 ≤ x := le_of_not_gt hx0
    by_cases hxb : x ≤ b
    · exact hV ⟨hx0', hxb⟩
    · have hb' : b < x := lt_of_not_ge hxb
      apply hbV
      change dist x b < εb
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb')]
      linarith [hx.2, min_le_right ε0 εb]

/-- One produced interval covers all of the fixed target and signed birth,
with actual smooth generator data and every strict physical bound. -/
theorem exists_birthTargetRegularInterval (m : ℕ) (hm : 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧
      ContDiffOn ℝ ∞ (birthTargetGeneratorData m)
        (Ioo (-ε) (birthTargetTerminalParameter m hm + ε)) ∧
      ∀ x ∈ Ioo (-ε) (birthTargetTerminalParameter m hm + ε),
        |x| < 1 ∧ diagonalQ m x ∈ Ioo (0 : ℝ) 1 ∧
        birthPhaseAngle m x ∈ Ioo (0 : ℝ) (1 / (m : ℝ)) ∧ |birthPhaseS m x| < 1 := by
  obtain ⟨V, hcover, hreg, hbounds⟩ := exists_birthTargetRegularOpen m hm
  obtain ⟨ε, hε, hsub⟩ := exists_paddedInterval_subset_open
    (birthTargetTerminalParameter m hm) (birthTargetTerminalParameter_mem m hm).1.le V hcover
  exact ⟨ε, hε, hreg.mono hsub, fun x hx => hbounds x (hsub hx)⟩

/-- Choose only a proved interval radius; no regularity assertion is an input. -/
def fullBirthParameterRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  (exists_birthTargetRegularInterval m hm).choose

theorem fullBirthParameterRadius_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < fullBirthParameterRadius m hm :=
  (exists_birthTargetRegularInterval m hm).choose_spec.1

/-- The new full interval is distinct from the old local fallback curve domain. -/
def fullBirthParameterOpen (m : ℕ) (hm : 2 ≤ m) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-fullBirthParameterRadius m hm)
    (birthTargetTerminalParameter m hm + fullBirthParameterRadius m hm), isOpen_Ioo⟩

theorem fullBirthParameter_contains_target (m : ℕ) (hm : 2 ≤ m) :
    Icc (0 : ℝ) (birthTargetTerminalParameter m hm) ⊆ fullBirthParameterOpen m hm := by
  intro u hu
  exact ⟨by linarith [hu.1, fullBirthParameterRadius_pos m hm],
    by linarith [hu.2, fullBirthParameterRadius_pos m hm]⟩

theorem zero_mem_fullBirthParameterOpen (m : ℕ) (hm : 2 ≤ m) :
    (0 : ℝ) ∈ fullBirthParameterOpen m hm :=
  fullBirthParameter_contains_target m hm ⟨le_rfl, (birthTargetTerminalParameter_mem m hm).1.le⟩

theorem fullBirthParameter_generatorData_contDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContDiffOn ℝ ∞ (birthTargetGeneratorData m) (fullBirthParameterOpen m hm) :=
  (exists_birthTargetRegularInterval m hm).choose_spec.2.1

theorem fullBirthParameter_bounds (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ fullBirthParameterOpen m hm) :
    |u| < 1 ∧ diagonalQ m u ∈ Ioo (0 : ℝ) 1 ∧
      birthPhaseAngle m u ∈ Ioo (0 : ℝ) (1 / (m : ℝ)) ∧ |birthPhaseS m u| < 1 :=
  (exists_birthTargetRegularInterval m hm).choose_spec.2.2 u hu

end KnotHolonomy.Handoff20261011
