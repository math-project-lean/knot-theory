import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthPhaseCalculus
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
The original compact residue interval and its genuine positive birth parameter.
The inverse is the existing diagonal inverse.  Only a small restriction is
constructed inside an arbitrary actual open birth neighbourhood; coverage of
the terminal parameter by a connection or gauge family is not asserted.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence

namespace KnotHolonomy.Handoff20261011

/-- The original reducible birth residue. -/
def birthTargetLowerResidue (m : ℕ) : ℝ := birthFrequency (m : ℝ)

/-- The original upper residue used by the rational target limit. -/
def birthTargetUpperResidue (m : ℕ) : ℝ := 3 / (10 * Real.pi * (m : ℝ))

/-- The unchanged compact real residue interval. -/
def birthTargetResidueInterval (m : ℕ) : Set ℝ :=
  Icc (birthTargetLowerResidue m) (birthTargetUpperResidue m)

/-- The actual diagonal inverse, with phase input `2πlambda`. -/
def birthTargetParameter (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ) : ℝ :=
  diagonalParameter m hm (2 * Real.pi * lambda)

def birthTargetTerminalParameter (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  birthTargetParameter m hm (birthTargetUpperResidue m)

theorem birthTargetLowerResidue_eq_phase (m : ℕ) (hm : 2 ≤ m) :
    birthTargetLowerResidue m = birthPhaseAngle m 0 / (2 * Real.pi) := by
  rw [birthPhaseAngle_zero m hm]
  rfl

theorem birthTargetUpperResidue_phase (m : ℕ) (hm : 2 ≤ m) :
    2 * Real.pi * birthTargetUpperResidue m = 3 / (5 * (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold birthTargetUpperResidue
  field_simp
  <;> ring

theorem birthTargetResidue_bounds (m : ℕ) (hm : 2 ≤ m) :
    0 < birthTargetLowerResidue m ∧
      birthTargetLowerResidue m < birthTargetUpperResidue m ∧
      birthTargetUpperResidue m < 1 / 4 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hb := birthFrequency_bounds hm2
  have hub : (m : ℝ) * birthTargetUpperResidue m = 3 / (10 * Real.pi) := by
    unfold birthTargetUpperResidue
    field_simp
    <;> ring
  have hratio : (91 : ℝ) / (360 * Real.pi) < 3 / (10 * Real.pi) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [Real.pi_pos]
  have hab : birthTargetLowerResidue m < birthTargetUpperResidue m := by
    apply (mul_lt_mul_iff_of_pos_left hm0).mp
    rw [hub]
    exact lt_of_le_of_lt hb.2.2 hratio
  have hpm : (4 : ℝ) ≤ Real.pi * (m : ℝ) := by
    calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.pi * (m : ℝ) :=
        mul_le_mul Real.two_le_pi hm2 (by norm_num) Real.pi_pos.le
  have hupper : birthTargetUpperResidue m < 1 / 4 := by
    unfold birthTargetUpperResidue
    apply (div_lt_iff₀ (by positivity : 0 < 10 * Real.pi * (m : ℝ))).2
    nlinarith
  exact ⟨hb.1, hab, hupper⟩

theorem birthTargetPhase_mem_range (m : ℕ) (hm : 2 ≤ m) {lambda : ℝ}
    (hlambda : lambda ∈ birthTargetResidueInterval m) :
    2 * Real.pi * lambda ∈ Icc (2 * Real.pi * birthFrequency (m : ℝ))
      (3 / (5 * (m : ℝ))) := by
  constructor
  · exact mul_le_mul_of_nonneg_left hlambda.1 (by positivity)
  · rw [← birthTargetUpperResidue_phase m hm]
    exact mul_le_mul_of_nonneg_left hlambda.2 (by positivity)

theorem birthTargetPhase_bounds (m : ℕ) (hm : 2 ≤ m) {lambda : ℝ}
    (hlambda : lambda ∈ birthTargetResidueInterval m) :
    0 < 2 * Real.pi * lambda ∧ 2 * Real.pi * lambda < Real.pi / 2 := by
  have hb := birthTargetResidue_bounds m hm
  have hlambda0 : 0 < lambda := lt_of_lt_of_le hb.1 hlambda.1
  have hlambdahi : lambda < 1 / 4 := lt_of_le_of_lt hlambda.2 hb.2.2
  have hscaled := mul_lt_mul_of_pos_left hlambdahi (by positivity : 0 < 2 * Real.pi)
  constructor
  · positivity
  · nlinarith

theorem birthTargetParameter_mem_unit (m : ℕ) (hm : 2 ≤ m) (lambda : ℝ) :
    birthTargetParameter m hm lambda ∈ Icc (0 : ℝ) 1 :=
  diagonalParameter_mem m hm (2 * Real.pi * lambda)

theorem birthTargetParameter_continuous (m : ℕ) (hm : 2 ≤ m) :
    Continuous (birthTargetParameter m hm) :=
  (diagonalParameter_continuous m hm).comp (continuous_const.mul continuous_id)

@[simp] theorem birthTargetParameter_lower (m : ℕ) (hm : 2 ≤ m) :
    birthTargetParameter m hm (birthTargetLowerResidue m) = 0 :=
  diagonalParameter_birth m hm

theorem birthTargetParameter_q (m : ℕ) (hm : 2 ≤ m) {lambda : ℝ}
    (hlambda : lambda ∈ birthTargetResidueInterval m) :
    diagonalQ m (birthTargetParameter m hm lambda) = Real.sin (2 * Real.pi * lambda) ^ 2 :=
  diagonalQ_diagonalParameter m hm _ (birthTargetPhase_mem_range m hm hlambda)

/-- Exact phase inversion on the original compact residue interval. -/
theorem birthTargetParameter_phase (m : ℕ) (hm : 2 ≤ m) {lambda : ℝ}
    (hlambda : lambda ∈ birthTargetResidueInterval m) :
    birthPhaseAngle m (birthTargetParameter m hm lambda) = 2 * Real.pi * lambda := by
  have hθ := birthTargetPhase_bounds m hm hlambda
  have hsin : 0 ≤ Real.sin (2 * Real.pi * lambda) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos])
  rw [birthPhaseAngle, birthTargetParameter_q m hm hlambda, Real.sqrt_sq hsin]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) hθ.2.le

theorem birthTargetParameter_residue (m : ℕ) (hm : 2 ≤ m) {lambda : ℝ}
    (hlambda : lambda ∈ birthTargetResidueInterval m) :
    birthPhaseAngle m (birthTargetParameter m hm lambda) / (2 * Real.pi) = lambda := by
  rw [birthTargetParameter_phase m hm hlambda]
  exact mul_div_cancel_left₀ lambda (by positivity : (2 * Real.pi : ℝ) ≠ 0)

/-- Strict monotonicity belongs to the positive branch, not the signed interval. -/
theorem birthTargetParameter_strictMonoOn (m : ℕ) (hm : 2 ≤ m) :
    StrictMonoOn (birthTargetParameter m hm) (birthTargetResidueInterval m) := by
  intro x hx y hy hxy
  have hθx := birthTargetPhase_bounds m hm hx
  have hθy := birthTargetPhase_bounds m hm hy
  have hθxy := mul_lt_mul_of_pos_left hxy (by positivity : 0 < 2 * Real.pi)
  have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ 2 * Real.pi * x by linarith [Real.pi_pos]) hθy.2.le hθxy
  have hsinx : 0 ≤ Real.sin (2 * Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθx.1.le (by linarith [Real.pi_pos])
  have hsq := pow_lt_pow_left₀ hsin hsinx (by norm_num : (2 : ℕ) ≠ 0)
  have hq : diagonalQ m (birthTargetParameter m hm x) <
      diagonalQ m (birthTargetParameter m hm y) := by
    rw [birthTargetParameter_q m hm hx, birthTargetParameter_q m hm hy]
    exact hsq
  exact ((diagonalQ_strictMonoOn m hm).lt_iff_lt
    (birthTargetParameter_mem_unit m hm x) (birthTargetParameter_mem_unit m hm y)).mp hq

theorem birthTargetTerminalParameter_mem (m : ℕ) (hm : 2 ≤ m) :
    birthTargetTerminalParameter m hm ∈ Ioo (0 : ℝ) 1 := by
  have hb := birthTargetResidue_bounds m hm
  have ha : birthTargetLowerResidue m ∈ birthTargetResidueInterval m := ⟨le_rfl, hb.2.1.le⟩
  have hh : birthTargetUpperResidue m ∈ birthTargetResidueInterval m := ⟨hb.2.1.le, le_rfl⟩
  constructor
  · have h := birthTargetParameter_strictMonoOn m hm ha hh hb.2.1
    simpa only [birthTargetParameter_lower, birthTargetTerminalParameter] using h
  · apply ((diagonalQ_strictMonoOn m hm).lt_iff_lt
      (birthTargetParameter_mem_unit m hm (birthTargetUpperResidue m))
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)).mp
    change diagonalQ m (birthTargetParameter m hm (birthTargetUpperResidue m)) < diagonalQ m 1
    rw [birthTargetParameter_q m hm hh]
    have hθ := birthTargetPhase_bounds m hm hh
    have hsin : 0 ≤ Real.sin (2 * Real.pi * birthTargetUpperResidue m) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos])
    calc
      Real.sin (2 * Real.pi * birthTargetUpperResidue m) ^ 2 <
          (2 * Real.pi * birthTargetUpperResidue m) ^ 2 :=
        pow_lt_pow_left₀ (Real.sin_lt hθ.1) hsin (by norm_num)
      _ = (3 / (5 * (m : ℝ))) ^ 2 := by rw [birthTargetUpperResidue_phase m hm]
      _ ≤ diagonalQ m 1 := three_fifths_sq_le_diagonalQ_one m hm

/-- Literal image of the original compact interval under the genuine inverse. -/
theorem birthTargetParameter_image (m : ℕ) (hm : 2 ≤ m) :
    birthTargetParameter m hm '' birthTargetResidueInterval m =
      Icc (0 : ℝ) (birthTargetTerminalParameter m hm) := by
  have h := ContinuousOn.image_Icc_of_monotoneOn
    (birthTargetResidue_bounds m hm).2.1.le
    (birthTargetParameter_continuous m hm).continuousOn
    (birthTargetParameter_strictMonoOn m hm).monotoneOn
  simpa only [birthTargetResidueInterval, birthTargetParameter_lower,
    birthTargetTerminalParameter] using h

/-- The phase is the actual inverse on the positive compact parameter image. -/
theorem birthTargetParameter_phase_leftInverse (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    birthTargetParameter m hm (birthPhaseAngle m u / (2 * Real.pi)) = u := by
  have himage : u ∈ birthTargetParameter m hm '' birthTargetResidueInterval m := by
    rw [birthTargetParameter_image m hm]
    exact hu
  obtain ⟨lambda, hlambda, rfl⟩ := himage
  rw [birthTargetParameter_residue m hm hlambda]

/-- A genuinely produced positive restriction lies in the actual supplied open
neighbourhood.  No terminal coverage assumption is an input or conclusion. -/
theorem exists_birthTargetLocalRestriction (m : ℕ) (hm : 2 ≤ m)
    (S : TopologicalSpace.Opens ℝ) (h0 : (0 : ℝ) ∈ S) :
    ∃ η : ℝ, 0 < η ∧
      birthTargetLowerResidue m + η < birthTargetUpperResidue m ∧
      ∀ lambda ∈ Icc (birthTargetLowerResidue m) (birthTargetLowerResidue m + η),
        birthTargetParameter m hm lambda ∈ S := by
  have hS : (S : Set ℝ) ∈ 𝓝 (birthTargetParameter m hm (birthTargetLowerResidue m)) := by
    rw [birthTargetParameter_lower m hm]
    exact S.isOpen.mem_nhds h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((birthTargetParameter_continuous m hm).continuousAt.preimage_mem_nhds hS)
  let η : ℝ := min δ (birthTargetUpperResidue m - birthTargetLowerResidue m) / 2
  have hmin : 0 < min δ (birthTargetUpperResidue m - birthTargetLowerResidue m) :=
    lt_min hδ (sub_pos.mpr (birthTargetResidue_bounds m hm).2.1)
  have hηδ : η < δ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hηb : η < birthTargetUpperResidue m - birthTargetLowerResidue m :=
    (half_lt_self hmin).trans_le (min_le_right _ _)
  refine ⟨η, half_pos hmin, by linarith, ?_⟩
  intro lambda hlambda
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlambda.1)]
  exact lt_of_le_of_lt (by linarith [hlambda.2]) hηδ

/-- A rational point in the produced local interval, with the whole path to it
inside the actual open neighbourhood.  This does not replace targets near b. -/
theorem exists_birthTargetLocalRational (m : ℕ) (hm : 2 ≤ m)
    (S : TopologicalSpace.Opens ℝ) (h0 : (0 : ℝ) ∈ S) :
    ∃ q : ℚ, birthTargetLowerResidue m < (q : ℝ) ∧
      (q : ℝ) < birthTargetUpperResidue m ∧
      ∀ lambda ∈ Icc (birthTargetLowerResidue m) (q : ℝ),
        birthTargetParameter m hm lambda ∈ S := by
  obtain ⟨η, hη, hupper, hmem⟩ := exists_birthTargetLocalRestriction m hm S h0
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn
    (show birthTargetLowerResidue m < birthTargetLowerResidue m + η by linarith)
  refine ⟨q, hq0, hq1.trans hupper, ?_⟩
  intro lambda hlambda
  exact hmem lambda ⟨hlambda.1, hlambda.2.trans hq1.le⟩

end KnotHolonomy.Handoff20261011

