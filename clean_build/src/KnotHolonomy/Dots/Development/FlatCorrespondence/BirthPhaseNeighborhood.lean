import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthEndpointMatrices

/-! One actual open interval supports the analytic generator curves and all
strict scalar inequalities needed for comparison with the frozen physical
representation. The interval and estimates are constructed from proved germs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

theorem diagonalQ_zero_mem_Ioo (m : ℕ) (hm : 2 ≤ m) : diagonalQ m 0 ∈ Ioo (0 : ℝ) 1 := by
  have hp := (birth_reciprocal_bounds m hm).1
  have hb := (birth_reciprocal_bounds m hm).2
  have hsq := Real.sq_sqrt (show 0 ≤ diagonalQ m 0 by
    rw [diagonalQ_zero]; positivity)
  rw [sqrt_diagonalQ_zero m hm] at hsq
  constructor <;> nlinarith

theorem birthPhaseS_pos (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hs : 0 < Real.sin (birthPhaseAngle m u)) :
    0 < birthPhaseS m u := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  apply div_pos _ hs
  apply Real.sin_pos_of_pos_of_lt_pi (div_pos hu (by positivity))
  have hsmall : u / (2 * (m : ℝ)) ≤ u := div_le_self hu.le (by linarith)
  linarith [Real.one_le_pi_div_two]

theorem exists_birthPhase_neighborhood (m : ℕ) (hm : 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧
      ContDiffOn ℝ ∞ (fun u => (birthMeridian m u : Matrix2)) (Ioo (-ε) ε) ∧
      ContDiffOn ℝ ∞ (fun u => (birthPartner m u : Matrix2)) (Ioo (-ε) ε) ∧
      ∀ u ∈ Ioo (-ε) ε,
        |u| < 1 ∧ diagonalQ m u ∈ Ioo (0 : ℝ) 1 ∧
        birthPhaseAngle m u ∈ Ioo (0 : ℝ) (1 / (m : ℝ)) ∧
        1 / (4 * (m : ℝ)) < Real.sin (birthPhaseAngle m u) ∧
        |birthPhaseS m u| < 1 / 2 := by
  obtain ⟨sA, hsA, hA⟩ := (birthMeridian_contDiffAt_zero m hm).contDiffOn
    (m := ∞) (by simp) (by intro _; rfl)
  obtain ⟨sB, hsB, hB⟩ := (birthPartner_contDiffAt_zero m hm).contDiffOn
    (m := ∞) (by simp) (by intro _; rfl)
  have hq := (diagonalQ_contDiffAt_zero m hm).continuousAt.eventually
    (isOpen_Ioo.mem_nhds (diagonalQ_zero_mem_Ioo m hm))
  have ht := (birthPhaseAngle_contDiffAt_zero m hm).continuousAt.eventually
    (isOpen_Ioo.mem_nhds ⟨birthPhaseAngle_zero_pos m hm, birthPhaseAngle_zero_lt m hm⟩)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsin0 : 1 / (4 * (m : ℝ)) < Real.sin (birthPhaseAngle m 0) := by
    rw [sin_birthPhaseAngle_zero m hm]
    have hp := (birth_reciprocal_bounds m hm).1
    have he : 1 / (4 * (m : ℝ)) = (1 / (2 * (m : ℝ))) / 2 := by ring
    rw [he]
    linarith
  have hsin := (birthPhaseAngle_contDiffAt_zero m hm).sin.continuousAt.eventually
    (isOpen_Ioi.mem_nhds hsin0)
  have hs := (birthPhaseS_contDiffAt_zero m hm).continuousAt.abs.eventually
    (isOpen_Iio.mem_nhds (show |birthPhaseS m 0| < (1 / 2 : ℝ) by simp))
  have hid : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 :=
    continuousAt_id.abs.eventually (isOpen_Iio.mem_nhds (by norm_num))
  have hall : {u : ℝ | u ∈ sA ∧ u ∈ sB ∧ |u| < 1 ∧
      diagonalQ m u ∈ Ioo (0 : ℝ) 1 ∧
      birthPhaseAngle m u ∈ Ioo (0 : ℝ) (1 / (m : ℝ)) ∧
      1 / (4 * (m : ℝ)) < Real.sin (birthPhaseAngle m u) ∧
      |birthPhaseS m u| < 1 / 2} ∈ 𝓝 0 := by
    filter_upwards [hsA, hsB, hid, hq, ht, hsin, hs] with u hAu hBu hi hqu htu hsu hS
    exact ⟨hAu, hBu, hi, hqu, htu, hsu, hS⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hall
  have hball : Ioo (-ε) ε ⊆ Metric.ball (0 : ℝ) ε := by
    intro u hu
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr hu
  refine ⟨ε, hε, hA.mono (fun u hu => (hsub (hball hu)).1),
    hB.mono (fun u hu => (hsub (hball hu)).2.1), ?_⟩
  exact fun u hu => (hsub (hball hu)).2.2

end KnotHolonomy.Dots.Development.FlatCorrespondence
