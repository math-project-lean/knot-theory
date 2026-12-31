import KnotHolonomy.Handoff20261011.BirthTargetParameterInterval
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthEndpointMatrices

/-!
# Analytic regularity across the unchanged full target parameter image

These are the literal diagonal, phase and SU2 generator formulas, evaluated on
[0,u_b], where u_b is the inverse image of the prescribed b=3/(10πm).
No containment in the previously chosen small birth neighborhood is assumed.
This module does not yet construct a global real longitude lift or a normalized
connection family on this whole interval.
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
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry

namespace KnotHolonomy.Handoff20261011

/-- The full prescribed compact image lies in the genuine unit phase interval. -/
theorem birthTargetCompact_mem_unit (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    u ∈ Icc (0 : ℝ) 1 :=
  ⟨hu.1, le_trans hu.2 (birthTargetTerminalParameter_mem m hm).2.le⟩

/-- The actual phase traverses the original compact phase interval. -/
theorem birthTargetCompact_phase_range (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    birthPhaseAngle m u ∈ Icc (birthPhaseAngle m 0) (3 / (5 * (m : ℝ))) := by
  have hi : u ∈ birthTargetParameter m hm '' birthTargetResidueInterval m := by
    rw [birthTargetParameter_image m hm]
    exact hu
  obtain ⟨lambda, hlambda, rfl⟩ := hi
  rw [birthTargetParameter_phase m hm hlambda]
  simpa only [phase_birth_angle, birthPhaseAngle_zero m hm] using
    birthTargetPhase_mem_range m hm hlambda

/-- The entire compact target phase stays strictly in the physical strip. -/
theorem birthTargetCompact_phase_bounds (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    0 < birthPhaseAngle m u ∧ birthPhaseAngle m u < 1 / (m : ℝ) ∧
      birthPhaseAngle m u < Real.pi / 2 := by
  have h := birthTargetCompact_phase_range m hm hu
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hfrac : 3 / (5 * (m : ℝ)) < 1 / (m : ℝ) := by
    apply (div_lt_div_iff₀ (by positivity) hm0).mpr
    nlinarith
  have hi : 1 / (m : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hm0).mpr
    linarith
  exact ⟨lt_of_lt_of_le (birthPhaseAngle_zero_pos m hm) h.1,
    lt_of_le_of_lt h.2 hfrac, by linarith [h.2, Real.one_le_pi_div_two]⟩

/-- Both square-root and inverse-sine branch endpoints are avoided throughout
all of the fixed compact parameter image. -/
theorem birthTargetCompact_q_bounds (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    diagonalQ m u ∈ Ioo (0 : ℝ) 1 := by
  have hi : u ∈ birthTargetParameter m hm '' birthTargetResidueInterval m := by
    rw [birthTargetParameter_image m hm]
    exact hu
  obtain ⟨lambda, hlambda, rfl⟩ := hi
  rw [birthTargetParameter_q m hm hlambda]
  have ht := birthTargetPhase_bounds m hm hlambda
  have hs0 : 0 < Real.sin (2 * Real.pi * lambda) :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos])
  have hs1 : Real.sin (2 * Real.pi * lambda) < 1 := by
    simpa only [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (show -(Real.pi / 2) ≤ 2 * Real.pi * lambda by linarith [Real.pi_pos])
        (le_rfl : Real.pi / 2 ≤ Real.pi / 2) ht.2
  constructor <;> nlinarith

/-- The literal squared-sine identity on the whole prescribed compact image. -/
theorem birthTargetCompact_sin_phase_sq (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    Real.sin (birthPhaseAngle m u) ^ 2 = diagonalQ m u := by
  have hq := birthTargetCompact_q_bounds m hm hu
  unfold birthPhaseAngle
  rw [Real.sin_arcsin
    (show -1 ≤ Real.sqrt (diagonalQ m u) by linarith [Real.sqrt_nonneg (diagonalQ m u)])
    (Real.sqrt_le_one.mpr hq.2.le)]
  exact Real.sq_sqrt hq.1.le

/-- The off-diagonal rotation coordinate avoids both inverse-sine branch
endpoints on the full compact target; this follows from the strict positive
Chebyshev term in the actual diagonal equation. -/
theorem birthTargetCompact_phaseS_abs_lt_one (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    |birthPhaseS m u| < 1 := by
  have ht := birthTargetCompact_phase_bounds m hm hu
  have hs : 0 < Real.sin (birthPhaseAngle m u) :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2.2, Real.pi_pos])
  have hden := chebyshevS_pos_unit_phase m hm u (birthTargetCompact_mem_unit m hm hu)
  have hadd : 0 < 1 / (4 * chebyshevS ((m : ℤ) - 1)
      (2 * Real.cos (u / (m : ℝ))) ^ 2) := by positivity
  have hsq : Real.sin (u / (2 * (m : ℝ))) ^ 2 < Real.sin (birthPhaseAngle m u) ^ 2 := by
    rw [birthTargetCompact_sin_phase_sq m hm hu, diagonalQ]
    linarith
  have habs : |Real.sin (u / (2 * (m : ℝ)))| < Real.sin (birthPhaseAngle m u) := by
    nlinarith [sq_abs (Real.sin (u / (2 * (m : ℝ)))), abs_nonneg (Real.sin (u / (2 * (m : ℝ))))]
  simpa only [birthPhaseS, abs_div, abs_of_pos hs] using (div_lt_one hs).mpr habs

/-- Analytic regularity follows from the actual positive denominator on the
unit phase interval, including its zero endpoint. -/
theorem birthTarget_diagonalQ_contDiffAt_unit (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ω (diagonalQ m) u := by
  have hc : ContDiffAt ℝ ω
      (fun x : ℝ => chebyshevS ((m : ℤ) - 1) (2 * Real.cos (x / (m : ℝ)))) u :=
    (Family.RileyImplicitBranch.chebyshevS_contDiff _).contDiffAt.comp u (by fun_prop)
  have hn : ContDiffAt ℝ ω (fun x : ℝ => Real.sin (x / (2 * (m : ℝ))) ^ 2) u := by fun_prop
  unfold diagonalQ
  exact hn.add (contDiffAt_const.div ((contDiffAt_const (c := (4 : ℝ))).mul (hc.pow 2))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (chebyshevS_pos_unit_phase m hm u hu).ne')))

/-- Analytic order, rather than only pointwise smoothness, is proved at every
point of the entire original compact target image. -/
theorem birthTargetCompact_phase_contDiffAt (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    ContDiffAt ℝ ω (birthPhaseAngle m) u := by
  have hq := birthTargetCompact_q_bounds m hm hu
  have hs := (birthTarget_diagonalQ_contDiffAt_unit m hm
    (birthTargetCompact_mem_unit m hm hu)).sqrt hq.1.ne'
  exact (Real.contDiffAt_arcsin
    (by linarith [Real.sqrt_nonneg (diagonalQ m u)])
    (by
      have hs1 := Real.sqrt_lt_sqrt hq.1.le hq.2
      simpa only [Real.sqrt_one] using ne_of_lt hs1)).comp u hs

theorem birthTargetCompact_phaseS_contDiffAt (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    ContDiffAt ℝ ω (birthPhaseS m) u := by
  have hn : ContDiffAt ℝ ω (fun x : ℝ => Real.sin (x / (2 * (m : ℝ)))) u := by fun_prop
  have ht := birthTargetCompact_phase_bounds m hm hu
  exact hn.div (birthTargetCompact_phase_contDiffAt m hm hu).sin
    (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2.2, Real.pi_pos])).ne'

theorem birthTargetCompact_meridian_contDiffAt (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    ContDiffAt ℝ ω (fun x => (birthMeridian m x : Matrix2)) u :=
  Family.RileyImplicitBranch.Point.canonical_meridian_contDiff.contDiffAt.comp u
    (birthTargetCompact_phase_contDiffAt m hm hu)

/-- The actual SU2 rotation is analytic on its whole physical coordinate strip. -/
theorem birthTarget_rotation_contDiffAt {s : ℝ} (hs : |s| < 1) :
    ContDiffAt ℝ ω (fun x => (birthRotation x : Matrix2)) s := by
  have ha : ContDiffAt ℝ ω Real.arcsin s :=
    Real.contDiffAt_arcsin (ne_of_gt (abs_lt.mp hs).1) (ne_of_lt (abs_lt.mp hs).2)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [birthRotation, birthRotationMatrix] <;> fun_prop

theorem birthTargetCompact_partner_contDiffAt (m : ℕ) (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (birthTargetTerminalParameter m hm)) :
    ContDiffAt ℝ ω (fun x => (birthPartner m x : Matrix2)) u := by
  have hp : ContDiffAt ℝ ω (fun x => (birthRotation (birthPhaseS m x) : Matrix2)) u := by
    simpa only [Function.comp_def] using!
      (birthTarget_rotation_contDiffAt (birthTargetCompact_phaseS_abs_lt_one m hm hu)).comp u
        (birthTargetCompact_phaseS_contDiffAt m hm hu)
  exact matrix_contDiffAt_mul_coordinates
    (matrix_contDiffAt_mul_coordinates hp (birthTargetCompact_meridian_contDiffAt m hm hu))
    (su2Inverse_contDiffAt (fun x => birthRotation (birthPhaseS m x)) hp)

end KnotHolonomy.Handoff20261011
