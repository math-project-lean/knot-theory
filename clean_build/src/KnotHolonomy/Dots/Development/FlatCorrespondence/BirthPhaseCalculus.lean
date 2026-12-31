import KnotHolonomy.Family.RileyImplicitBranch
import KnotHolonomy.DiagonalInverse
import KnotHolonomy.DiagonalRiley
import KnotHolonomy.BirthBounds

/-! A new reconstruction of the analytic signed-phase germ at the reducible
endpoint. Every regularity and derivative statement is a theorem about the
frozen scalar formula. No endpoint extension of the manuscript is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

def birthPhaseAngle (m : ℕ) (u : ℝ) : ℝ := Real.arcsin (Real.sqrt (diagonalQ m u))

theorem birth_reciprocal_bounds (m : ℕ) (hm : 2 ≤ m) :
    0 < 1 / (2 * (m : ℝ)) ∧ 1 / (2 * (m : ℝ)) ≤ 1 / 4 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  constructor
  · positivity
  · apply (div_le_iff₀ (show 0 < 2 * (m : ℝ) by positivity)).mpr
    linarith

theorem diagonalQ_even (m : ℕ) (u : ℝ) : diagonalQ m (-u) = diagonalQ m u := by
  simp [diagonalQ, neg_div, Real.sin_neg, Real.cos_neg]

theorem birthPhaseAngle_even (m : ℕ) (u : ℝ) :
    birthPhaseAngle m (-u) = birthPhaseAngle m u := by
  simp only [birthPhaseAngle, diagonalQ_even]

theorem sqrt_diagonalQ_zero (m : ℕ) (hm : 2 ≤ m) :
    Real.sqrt (diagonalQ m 0) = 1 / (2 * (m : ℝ)) := by
  rw [diagonalQ_zero]
  have he : 1 / (4 * (m : ℝ) ^ 2) = (1 / (2 * (m : ℝ))) ^ 2 := by ring
  rw [he, Real.sqrt_sq (birth_reciprocal_bounds m hm).1.le]

@[simp] theorem birthPhaseAngle_zero (m : ℕ) (hm : 2 ≤ m) :
    birthPhaseAngle m 0 = Real.arcsin (1 / (2 * (m : ℝ))) := by
  rw [birthPhaseAngle, sqrt_diagonalQ_zero m hm]

@[simp] theorem sin_birthPhaseAngle_zero (m : ℕ) (hm : 2 ≤ m) :
    Real.sin (birthPhaseAngle m 0) = 1 / (2 * (m : ℝ)) := by
  rw [birthPhaseAngle_zero m hm]
  obtain ⟨hpos, hle⟩ := birth_reciprocal_bounds m hm
  exact Real.sin_arcsin (by linarith) (by linarith)

theorem diagonalQ_contDiffAt_zero (m : ℕ) (hm : 2 ≤ m) :
    ContDiffAt ℝ ω (diagonalQ m) 0 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc : ContDiffAt ℝ ω
      (fun u : ℝ => chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ)))) 0 :=
    (Family.RileyImplicitBranch.chebyshevS_contDiff _).contDiffAt.comp 0 (by fun_prop)
  have hn : ContDiffAt ℝ ω (fun u : ℝ => Real.sin (u / (2 * (m : ℝ))) ^ 2) 0 := by
    fun_prop
  unfold diagonalQ
  exact hn.add (contDiffAt_const.div ((contDiffAt_const (c := (4 : ℝ))).mul (hc.pow 2)) (by
    simp only [zero_div, Real.cos_zero, mul_one, chebyshevS_at_two,
      Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel]
    positivity))

theorem birthPhaseAngle_contDiffAt_zero (m : ℕ) (hm : 2 ≤ m) :
    ContDiffAt ℝ ω (birthPhaseAngle m) 0 := by
  have hq : diagonalQ m 0 ≠ 0 := by
    rw [diagonalQ_zero]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hs := (diagonalQ_contDiffAt_zero m hm).sqrt hq
  have hb := birth_reciprocal_bounds m hm
  exact (Real.contDiffAt_arcsin
    (by rw [sqrt_diagonalQ_zero m hm]; linarith)
    (by rw [sqrt_diagonalQ_zero m hm]; linarith)).comp 0 hs

/-- Differentiability and actual evenness force the first derivative to vanish. -/
theorem real_hasDerivAt_zero_of_even (f : ℝ → ℝ)
    (hf : DifferentiableAt ℝ f 0) (heven : ∀ u, f (-u) = f u) :
    HasDerivAt f 0 0 := by
  have hd := hf.hasDerivAt
  have hdneg : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by simpa only [neg_zero] using hd
  have hh : HasDerivAt (fun u : ℝ => f (-u)) (-deriv f 0) 0 := by
    simpa only [Function.comp_def, neg_zero, mul_neg, mul_one] using!
      hdneg.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have he : (fun u : ℝ => f (-u)) = f := funext heven
  rw [he] at hh
  have hz : deriv f 0 = 0 := by linarith [hd.unique hh]
  simpa only [hz] using hd

theorem birthPhaseAngle_hasDerivAt_zero (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (birthPhaseAngle m) 0 0 :=
  real_hasDerivAt_zero_of_even _
    ((birthPhaseAngle_contDiffAt_zero m hm).differentiableAt (by simp))
    (birthPhaseAngle_even m)

theorem birthPhaseAngle_zero_pos (m : ℕ) (hm : 2 ≤ m) : 0 < birthPhaseAngle m 0 := by
  rw [birthPhaseAngle_zero m hm]
  exact Real.arcsin_pos.mpr (birth_reciprocal_bounds m hm).1

theorem birthPhaseAngle_zero_lt (m : ℕ) (hm : 2 ≤ m) :
    birthPhaseAngle m 0 < 1 / (m : ℝ) := by
  rw [birthPhaseAngle_zero m hm]
  obtain ⟨hp, hb⟩ := birth_reciprocal_bounds m hm
  have h := arcsin_quarter_linear_bound hp.le hb
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (91 / 90 : ℝ) * (1 / (2 * (m : ℝ))) = (91 / 180) * (1 / (m : ℝ)) := by ring
  rw [he] at h
  have hi : 0 < 1 / (m : ℝ) := by positivity
  linarith

end KnotHolonomy.Dots.Development.FlatCorrespondence
