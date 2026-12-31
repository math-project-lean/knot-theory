import KnotHolonomy.Unknotting.DiagramEquivalence.ReidemeisterSoundness

/-!
# Quantitative separation of the actual fixed RII and RIII models

All estimates concern the literal templates from DiagramMoves, including
critical time zero. Euclidean radii are expressed by coordinate square sums,
without using the function-space norm on Plane. No generic movie, actual
Circle attachment, or global Diagram is an input.
-/

noncomputable section
open Set Function
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ReidemeisterModelSeparation

open Reidemeister

/-- Actual squared Euclidean radius in the fixed plane coordinates. -/
def sqNorm (p : Plane) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- Open Euclidean disk, independent of the norm chosen on the function type. -/
def openEuclideanDisk (r : ℝ) : Set Plane := {p | sqNorm p < r ^ 2}

/-- Closed Euclidean disk in the same fixed coordinates. -/
def closedEuclideanDisk (r : ℝ) : Set Plane := {p | sqNorm p ≤ r ^ 2}

theorem sqNorm_continuous : Continuous sqNorm :=
  ((continuous_apply (0 : Fin 2)).pow 2).add ((continuous_apply (1 : Fin 2)).pow 2)

private theorem sq_le_of_abs_le {s r : ℝ} (h : |s| ≤ r) : s ^ 2 ≤ r ^ 2 := by
  have hh := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  nlinarith

/-- Every actual RII branch is injective for every real movie time. -/
theorem rii_branch_injective (τ : ℝ) (i : Fin 2) : Injective (riiTemplate τ i) := by
  intro s t he
  have hx := congrFun he 0
  by_cases hi : i = 0 <;> simpa [riiTemplate, hi] using hx

/-- Every actual RIII branch is injective for every real movie time. -/
theorem riii_branch_injective (τ : ℝ) (i : Fin 3) : Injective (riiiTemplate τ i) := by
  intro s t he
  fin_cases i
  · simpa [riiiTemplate] using congrFun he 0
  · simpa [riiiTemplate] using congrFun he 1
  · simpa [riiiTemplate] using congrFun he 0

/-- Every distinct RII model double pair uses two distinct branches and lies
in the exact half-radius source core, also at the critical tangency time. -/
theorem rii_collision_capture (τ : ℝ) (i j : Fin 2) (s t : ℝ)
    (hτ : |τ| ≤ 1 / 4) (hne : (i, s) ≠ (j, t))
    (he : riiTemplate τ i s = riiTemplate τ j t) :
    i ≠ j ∧ |s| ≤ 1 / 2 ∧ |t| ≤ 1 / 2 := by
  have hst : s = t := by
    have hx := congrFun he 0
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simpa [riiTemplate, hi, hj] using hx
  subst t
  have hij : i ≠ j := by
    intro hij
    exact hne (Prod.ext hij rfl)
  have hp : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hq : s ^ 2 = τ * cutoff s := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hy : 0 = s ^ 2 - τ * cutoff s := congrFun he 1
      linarith
    · have hy : s ^ 2 - τ * cutoff s = 0 := congrFun he 1
      linarith
  have hb := (abs_le.mp (time_cutoff_abs_le hτ s)).2
  have hs : |s| ≤ 1 / 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  exact ⟨hij, hs, hs⟩

/-- Every distinct RIII model double pair uses different branches and lies
in the quarter-radius source core, including the critical triple time. -/
theorem riii_collision_capture (τ : ℝ) (i j : Fin 3) (s t : ℝ)
    (hτ : |τ| ≤ 1 / 4) (hne : (i, s) ≠ (j, t))
    (he : riiiTemplate τ i s = riiiTemplate τ j t) :
    i ≠ j ∧ |s| ≤ 1 / 4 ∧ |t| ≤ 1 / 4 := by
  have hij : i ≠ j := by
    intro hij
    subst j
    exact hne (Prod.ext rfl (riii_branch_injective τ i he))
  refine ⟨hij, ?_⟩
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · rcases (riii_zero_one_crossing_iff τ s t).mp he with ⟨rfl, rfl⟩
    norm_num
  · rcases (riii_zero_two_crossing_iff τ s t hτ).mp he with ⟨hst, ht⟩
    rw [hst, ht]
    simpa only [abs_neg] using And.intro hτ hτ
  · rcases (riii_zero_one_crossing_iff τ t s).mp he.symm with ⟨rfl, rfl⟩
    norm_num
  · exact False.elim (hij rfl)
  · rcases (riii_one_two_crossing_iff τ s t).mp he with ⟨rfl, rfl⟩
    simpa using hτ
  · rcases (riii_zero_two_crossing_iff τ t s hτ).mp he.symm with ⟨hts, hs⟩
    rw [hts, hs]
    simpa only [abs_neg] using And.intro hτ hτ
  · rcases (riii_one_two_crossing_iff τ t s).mp he.symm with ⟨rfl, rfl⟩
    simpa using hτ
  · exact False.elim (hij rfl)

/-- The full changing RII source core has squared radius at most 17/2. -/
theorem rii_core_sqNorm_le (τ : ℝ) (i : Fin 2) (s : ℝ)
    (hτ : |τ| ≤ 1 / 4) (hs : |s| ≤ 3 / 2) :
    sqNorm (riiTemplate τ i s) ≤ 17 / 2 := by
  have hs2 : s ^ 2 ≤ 9 / 4 := by
    have h := sq_le_of_abs_le hs
    nlinarith
  have hb := time_cutoff_abs_le hτ s
  have hy : |s ^ 2 - τ * cutoff s| ≤ 5 / 2 := by
    calc
      |s ^ 2 - τ * cutoff s| ≤ |s ^ 2| + |τ * cutoff s| := abs_sub _ _
      _ ≤ 9 / 4 + 1 / 4 :=
        add_le_add (by simpa only [abs_of_nonneg (sq_nonneg s)] using hs2) hb
      _ = 5 / 2 := by norm_num
  have hy2 := sq_le_of_abs_le hy
  by_cases hi : i = 0
  · simp only [sqNorm, riiTemplate, hi, ite_true, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith
  · simp only [sqNorm, riiTemplate, hi, ite_false, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith

/-- The full changing RIII source core has squared radius at most 85/16. -/
theorem riii_core_sqNorm_le (τ : ℝ) (i : Fin 3) (s : ℝ)
    (hτ : |τ| ≤ 1 / 4) (hs : |s| ≤ 3 / 2) :
    sqNorm (riiiTemplate τ i s) ≤ 85 / 16 := by
  have hs2 : s ^ 2 ≤ 9 / 4 := by
    have h := sq_le_of_abs_le hs
    nlinarith
  have hb := time_cutoff_abs_le hτ s
  have hy : |s + τ * cutoff s| ≤ 7 / 4 := by
    calc
      |s + τ * cutoff s| ≤ |s| + |τ * cutoff s| := abs_add_le _ _
      _ ≤ 3 / 2 + 1 / 4 := add_le_add hs hb
      _ = 7 / 4 := by norm_num
  have hy2 := sq_le_of_abs_le hy
  fin_cases i
  · change s ^ 2 + 0 ^ 2 ≤ 85 / 16
    nlinarith
  · change 0 ^ 2 + s ^ 2 ≤ 85 / 16
    nlinarith
  · change s ^ 2 + (s + τ * cutoff s) ^ 2 ≤ 85 / 16
    nlinarith

/-- All changing RII source points lie strictly in the Euclidean radius-three disk. -/
theorem rii_core_mem_open_three (τ : ℝ) (i : Fin 2) (s : ℝ)
    (hτ : |τ| ≤ 1 / 4) (hs : |s| ≤ 3 / 2) :
    riiTemplate τ i s ∈ openEuclideanDisk 3 := by
  change sqNorm (riiTemplate τ i s) < (3 : ℝ) ^ 2
  exact lt_of_le_of_lt (rii_core_sqNorm_le τ i s hτ hs) (by norm_num)

/-- All changing RIII source points lie strictly in the radius-three disk. -/
theorem riii_core_mem_open_three (τ : ℝ) (i : Fin 3) (s : ℝ)
    (hτ : |τ| ≤ 1 / 4) (hs : |s| ≤ 3 / 2) :
    riiiTemplate τ i s ∈ openEuclideanDisk 3 := by
  change sqNorm (riiiTemplate τ i s) < (3 : ℝ) ^ 2
  exact lt_of_le_of_lt (riii_core_sqNorm_le τ i s hτ hs) (by norm_num)

/-- Every RII branch contains its source parameter as its first coordinate. -/
theorem rii_source_sq_le_sqNorm (τ : ℝ) (i : Fin 2) (s : ℝ) :
    s ^ 2 ≤ sqNorm (riiTemplate τ i s) := by
  by_cases hi : i = 0
  · simp [sqNorm, riiTemplate, hi]
  · simp only [sqNorm, riiTemplate, hi, ite_false, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Every RIII branch contains its source parameter as an exact coordinate. -/
theorem riii_source_sq_le_sqNorm (τ : ℝ) (i : Fin 3) (s : ℝ) :
    s ^ 2 ≤ sqNorm (riiiTemplate τ i s) := by
  fin_cases i
  · simp [sqNorm, riiiTemplate]
  · simp [sqNorm, riiiTemplate]
  · change s ^ 2 ≤ s ^ 2 + (s + τ * cutoff s) ^ 2
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- A radius-six RII model preimage has |s|<6 at every real movie time. -/
theorem rii_radius_six_source_bound (τ : ℝ) (i : Fin 2) (s : ℝ)
    (hp : riiTemplate τ i s ∈ openEuclideanDisk 6) : |s| < 6 := by
  change sqNorm (riiTemplate τ i s) < (6 : ℝ) ^ 2 at hp
  have hb := rii_source_sq_le_sqNorm τ i s
  apply abs_lt.mpr
  constructor <;> nlinarith

/-- A radius-six RIII model preimage has |s|<6 at every real movie time. -/
theorem riii_radius_six_source_bound (τ : ℝ) (i : Fin 3) (s : ℝ)
    (hp : riiiTemplate τ i s ∈ openEuclideanDisk 6) : |s| < 6 := by
  change sqNorm (riiiTemplate τ i s) < (6 : ℝ) ^ 2 at hp
  have hb := riii_source_sq_le_sqNorm τ i s
  apply abs_lt.mpr
  constructor <;> nlinarith

/-- Protected source parameters are selected by the actual before-template
image, with a closed radius-seven condition and a fixed compact source buffer. -/
def protectedSource {n : ℕ} (model : ℝ → Fin n → ℝ → Plane) (i : Fin n) : Set ℝ :=
  Icc (-8 : ℝ) 8 ∩ {s | sqNorm (model beforeTime i s) ≤ 49}

/-- The target-shaped protected source is genuinely compact. -/
theorem protectedSource_isCompact {n : ℕ} (model : ℝ → Fin n → ℝ → Plane)
    (i : Fin n) (hm : Continuous (model beforeTime i)) :
    IsCompact (protectedSource model i) := by
  exact isCompact_Icc.inter_right (isClosed_le (sqNorm_continuous.comp hm) continuous_const)

/-- Every protected source set lies strictly inside the radius-twenty source buffer. -/
theorem protectedSource_subset_buffer {n : ℕ} (model : ℝ → Fin n → ℝ → Plane)
    (i : Fin n) : protectedSource model i ⊆ Ioo (-20 : ℝ) 20 := by
  intro s hs
  exact ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩

theorem rii_protectedSource_isCompact (i : Fin 2) :
    IsCompact (protectedSource riiTemplate i) := by
  apply protectedSource_isCompact
  exact ((riiTemplate_smooth i).comp (contDiff_const.prodMk contDiff_id)).continuous

theorem riii_protectedSource_isCompact (i : Fin 3) :
    IsCompact (protectedSource riiiTemplate i) := by
  apply protectedSource_isCompact
  exact ((riiiTemplate_smooth i).comp (contDiff_const.prodMk contDiff_id)).continuous

/-- The full changing RII core is protected by the actual before-template. -/
theorem rii_core_mem_protectedSource (i : Fin 2) (s : ℝ) (hs : |s| ≤ 3 / 2) :
    s ∈ protectedSource riiTemplate i := by
  refine ⟨⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩, ?_⟩
  exact le_trans (rii_core_sqNorm_le beforeTime i s (by norm_num [beforeTime]) hs)
    (by norm_num)

/-- The full changing RIII core is protected by the actual before-template. -/
theorem riii_core_mem_protectedSource (i : Fin 3) (s : ℝ) (hs : |s| ≤ 3 / 2) :
    s ∈ protectedSource riiiTemplate i := by
  refine ⟨⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩, ?_⟩
  exact le_trans (riii_core_sqNorm_le beforeTime i s (by norm_num [beforeTime]) hs)
    (by norm_num)

/-- Any RII radius-six model preimage is protected, at every real movie time. -/
theorem rii_radius_six_mem_protectedSource (τ : ℝ) (i : Fin 2) (s : ℝ)
    (hp : riiTemplate τ i s ∈ openEuclideanDisk 6) :
    s ∈ protectedSource riiTemplate i := by
  by_cases hs : |s| ≤ 3 / 2
  · exact rii_core_mem_protectedSource i s hs
  · have hb := rii_radius_six_source_bound τ i s hp
    refine ⟨⟨by linarith [(abs_lt.mp hb).1], by linarith [(abs_lt.mp hb).2]⟩, ?_⟩
    change sqNorm (riiTemplate beforeTime i s) ≤ 49
    rw [rii_collar beforeTime τ i (le_of_lt (lt_of_not_ge hs))]
    change sqNorm (riiTemplate τ i s) < (6 : ℝ) ^ 2 at hp
    nlinarith

/-- Any RIII radius-six model preimage is protected, at every real movie time. -/
theorem riii_radius_six_mem_protectedSource (τ : ℝ) (i : Fin 3) (s : ℝ)
    (hp : riiiTemplate τ i s ∈ openEuclideanDisk 6) :
    s ∈ protectedSource riiiTemplate i := by
  by_cases hs : |s| ≤ 3 / 2
  · exact riii_core_mem_protectedSource i s hs
  · have hb := riii_radius_six_source_bound τ i s hp
    refine ⟨⟨by linarith [(abs_lt.mp hb).1], by linarith [(abs_lt.mp hb).2]⟩, ?_⟩
    change sqNorm (riiiTemplate beforeTime i s) ≤ 49
    rw [riii_collar beforeTime τ i (le_of_lt (lt_of_not_ge hs))]
    change sqNorm (riiiTemplate τ i s) < (6 : ℝ) ^ 2 at hp
    nlinarith

/-- Protected RII source parameters actually have |s|≤7. -/
theorem rii_protectedSource_source_bound (i : Fin 2) (s : ℝ)
    (hs : s ∈ protectedSource riiTemplate i) : |s| ≤ 7 := by
  have hb := rii_source_sq_le_sqNorm beforeTime i s
  have hq : sqNorm (riiTemplate beforeTime i s) ≤ 49 := hs.2
  apply abs_le.mpr
  constructor <;> nlinarith

/-- Protected RIII source parameters actually have |s|≤7. -/
theorem riii_protectedSource_source_bound (i : Fin 3) (s : ℝ)
    (hs : s ∈ protectedSource riiiTemplate i) : |s| ≤ 7 := by
  have hb := riii_source_sq_le_sqNorm beforeTime i s
  have hq : sqNorm (riiiTemplate beforeTime i s) ≤ 49 := hs.2
  apply abs_le.mpr
  constructor <;> nlinarith

/-- Every protected RII model image stays in the closed radius-seven disk
throughout the allowed time interval, including critical time. -/
theorem rii_protectedSource_image_sqNorm_le (τ : ℝ) (i : Fin 2) (s : ℝ)
    (hτ : |τ| ≤ 1 / 4) (hs : s ∈ protectedSource riiTemplate i) :
    sqNorm (riiTemplate τ i s) ≤ 49 := by
  by_cases hc : |s| ≤ 3 / 2
  · exact le_trans (rii_core_sqNorm_le τ i s hτ hc) (by norm_num)
  · rw [rii_collar τ beforeTime i (le_of_lt (lt_of_not_ge hc))]
    exact hs.2

/-- Every protected RIII model image stays in the closed radius-seven disk. -/
theorem riii_protectedSource_image_sqNorm_le (τ : ℝ) (i : Fin 3) (s : ℝ)
    (hτ : |τ| ≤ 1 / 4) (hs : s ∈ protectedSource riiiTemplate i) :
    sqNorm (riiiTemplate τ i s) ≤ 49 := by
  by_cases hc : |s| ≤ 3 / 2
  · exact le_trans (riii_core_sqNorm_le τ i s hτ hc) (by norm_num)
  · rw [riii_collar τ beforeTime i (le_of_lt (lt_of_not_ge hc))]
    exact hs.2

/-- The protected RII images have a strict radius-eight isolation margin. -/
theorem rii_protectedSource_image_mem_open_eight (τ : ℝ) (i : Fin 2) (s : ℝ)
    (hτ : |τ| ≤ 1 / 4) (hs : s ∈ protectedSource riiTemplate i) :
    riiTemplate τ i s ∈ openEuclideanDisk 8 := by
  change sqNorm (riiTemplate τ i s) < (8 : ℝ) ^ 2
  exact lt_of_le_of_lt (rii_protectedSource_image_sqNorm_le τ i s hτ hs) (by norm_num)

/-- The protected RIII images have a strict radius-eight isolation margin. -/
theorem riii_protectedSource_image_mem_open_eight (τ : ℝ) (i : Fin 3) (s : ℝ)
    (hτ : |τ| ≤ 1 / 4) (hs : s ∈ protectedSource riiiTemplate i) :
    riiiTemplate τ i s ∈ openEuclideanDisk 8 := by
  change sqNorm (riiiTemplate τ i s) < (8 : ℝ) ^ 2
  exact lt_of_le_of_lt (riii_protectedSource_image_sqNorm_le τ i s hτ hs) (by norm_num)

/-- Numeric margin between the closed move disk and the open freezing disk. -/
theorem closed_five_subset_open_six :
    closedEuclideanDisk 5 ⊆ openEuclideanDisk 6 := by
  intro p hp
  change sqNorm p ≤ (5 : ℝ) ^ 2 at hp
  change sqNorm p < (6 : ℝ) ^ 2
  nlinarith

end KnotHolonomy.Unknotting.DiagramEquivalence.ReidemeisterModelSeparation