import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthPhaseCalculus

/-! Signed off-diagonal coordinates, retaining the first-order root direction
through the reducible endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

def birthPhaseS (m : ℕ) (u : ℝ) : ℝ :=
  Real.sin (u / (2 * (m : ℝ))) / Real.sin (birthPhaseAngle m u)
def birthPhaseQ (m : ℕ) (u : ℝ) : ℝ := 1 - 2 * birthPhaseS m u ^ 2
def birthPhaseR (m : ℕ) (u : ℝ) : ℝ :=
  2 * birthPhaseS m u * Real.sqrt (1 - birthPhaseS m u ^ 2)

@[simp] theorem birthPhaseS_zero (m : ℕ) : birthPhaseS m 0 = 0 := by simp [birthPhaseS]
@[simp] theorem birthPhaseQ_zero (m : ℕ) : birthPhaseQ m 0 = 1 := by simp [birthPhaseQ]
@[simp] theorem birthPhaseR_zero (m : ℕ) : birthPhaseR m 0 = 0 := by simp [birthPhaseR]

theorem birthPhaseS_odd (m : ℕ) (u : ℝ) : birthPhaseS m (-u) = -birthPhaseS m u := by
  simp [birthPhaseS, birthPhaseAngle_even, neg_div, Real.sin_neg]
theorem birthPhaseQ_even (m : ℕ) (u : ℝ) : birthPhaseQ m (-u) = birthPhaseQ m u := by
  simp [birthPhaseQ, birthPhaseS_odd]
theorem birthPhaseR_odd (m : ℕ) (u : ℝ) : birthPhaseR m (-u) = -birthPhaseR m u := by
  simp [birthPhaseR, birthPhaseS_odd]

theorem birthPhaseS_contDiffAt_zero (m : ℕ) (hm : 2 ≤ m) :
    ContDiffAt ℝ ω (birthPhaseS m) 0 := by
  have hn : ContDiffAt ℝ ω (fun u : ℝ => Real.sin (u / (2 * (m : ℝ)))) 0 := by fun_prop
  exact hn.div (birthPhaseAngle_contDiffAt_zero m hm).sin
    (by rw [sin_birthPhaseAngle_zero m hm]; exact ne_of_gt (birth_reciprocal_bounds m hm).1)

theorem birthPhaseQ_contDiffAt_zero (m : ℕ) (hm : 2 ≤ m) :
    ContDiffAt ℝ ω (birthPhaseQ m) 0 :=
  contDiffAt_const.sub ((contDiffAt_const (c := (2 : ℝ))).mul
    ((birthPhaseS_contDiffAt_zero m hm).pow 2))

theorem birthPhaseR_contDiffAt_zero (m : ℕ) (hm : 2 ≤ m) :
    ContDiffAt ℝ ω (birthPhaseR m) 0 :=
  ((contDiffAt_const (c := (2 : ℝ))).mul (birthPhaseS_contDiffAt_zero m hm)).mul
    ((contDiffAt_const.sub ((birthPhaseS_contDiffAt_zero m hm).pow 2)).sqrt (by simp))

theorem birthPhaseS_hasDerivAt_zero (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (birthPhaseS m) 1 0 := by
  have hn : HasDerivAt (fun u : ℝ => Real.sin (u / (2 * (m : ℝ)))) (1 / (2 * (m : ℝ))) 0 := by
    simpa using! ((hasDerivAt_id (0 : ℝ)).div_const (2 * (m : ℝ))).sin
  have hd : HasDerivAt (fun u => Real.sin (birthPhaseAngle m u)) 0 0 := by
    simpa using! (birthPhaseAngle_hasDerivAt_zero m hm).sin
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hz : Real.sin (birthPhaseAngle m 0) ≠ 0 := by
    rw [sin_birthPhaseAngle_zero m hm]
    positivity
  convert! hn.div hd hz using 1
  simp only [zero_div, Real.sin_zero, mul_zero, sub_zero, sin_birthPhaseAngle_zero m hm]
  field_simp

theorem birthPhaseQ_hasDerivAt_zero (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (birthPhaseQ m) 0 0 := by
  simpa [birthPhaseQ] using! (((birthPhaseS_hasDerivAt_zero m hm).pow 2).const_mul 2).const_sub 1

theorem birthPhaseR_hasDerivAt_zero (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (birthPhaseR m) 2 0 := by
  have hsq := ((birthPhaseS_hasDerivAt_zero m hm).pow 2).const_sub 1
  have hs := hsq.sqrt (by simp)
  simpa [birthPhaseR] using! ((birthPhaseS_hasDerivAt_zero m hm).const_mul 2).mul hs

theorem birthPhaseQR_identity (m : ℕ) (u : ℝ) (hu : 0 ≤ 1 - birthPhaseS m u ^ 2) :
    birthPhaseQ m u ^ 2 + birthPhaseR m u ^ 2 = 1 := by
  dsimp [birthPhaseQ, birthPhaseR]
  rw [mul_pow, mul_pow, Real.sq_sqrt hu]
  ring

end KnotHolonomy.Dots.Development.FlatCorrespondence
