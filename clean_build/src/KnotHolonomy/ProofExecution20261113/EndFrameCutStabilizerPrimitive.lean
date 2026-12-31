import KnotHolonomy.Family.SU2NormalForm
import Mathlib.Analysis.CStarAlgebra.Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd do let e ← IO.getStderr; e.putStrLn "ENDCUT:BEGIN:NOT_PASS"; e.flush

/-! Elementary matrix input for the end-frame stabilizer construction.
This module does not identify the matrix tube with the physical cut model. -/

noncomputable section
namespace KnotHolonomy.ProofExecution20261113.EndFrameCutStabilizerPrimitive
open KnotHolonomy.Family.SU2Characters
open KnotHolonomy.Family.SU2NormalForm
open Matrix

universe v

def diagonal (lam : ℂ) : CMatrix := !![lam, 0; 0, star lam]
def delta (lam : ℂ) : ℝ := ‖lam - star lam‖
def commEntry (lam : ℂ) (U : SU2) : ℂ :=
  (diagonal lam * (U : CMatrix) - (U : CMatrix) * diagonal lam) 0 1

def Tube (lam : ℂ) := {U : SU2 // ‖commEntry lam U‖ < delta lam}
attribute [reducible] Tube

example (lam : ℂ) : (inferInstance : TopologicalSpace (Tube lam)) =
    (inferInstance : TopologicalSpace {U : SU2 // ‖commEntry lam U‖ < delta lam}) := rfl
def Stabilizer (U : SU2) : Prop := (U : CMatrix) 0 1 = 0

theorem commEntry_eq (lam : ℂ) (U : SU2) :
    commEntry lam U = (lam - star lam) * (U : CMatrix) 0 1 := by
  simp [commEntry, diagonal, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

theorem delta_pos (lam : ℂ) (hlam : lam ≠ star lam) : 0 < delta lam := by
  exact norm_pos_iff.mpr (sub_ne_zero.mpr hlam)

theorem offdiag_norm_lt_one (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    ‖((U.val : SU2) : CMatrix) 0 1‖ < 1 := by
  have hd : 0 < delta lam := delta_pos lam hlam
  have hu := U.property
  rw [commEntry_eq, norm_mul] at hu
  change delta lam * ‖((U.val : SU2) : CMatrix) 0 1‖ < delta lam at hu
  nlinarith

theorem diag_ne_zero (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    ((U.val : SU2) : CMatrix) 0 0 ≠ 0 := by
  intro ha
  have hb := offdiag_norm_lt_one lam hlam U
  have hn := matrix_first_row_normSq U.val
  rw [ha] at hn
  simp only [Complex.normSq_eq_norm_sq, norm_zero, zero_pow, zero_add] at hn
  have hb0 : 0 ≤ ‖((U.val : SU2) : CMatrix) 0 1‖ := norm_nonneg _
  nlinarith

/-- Explicit coefficient functions; their SU(2) packaging and all analytical
properties remain separate obligations. -/
def entryA (lam : ℂ) (U : Tube lam) : ℂ := (U.val : CMatrix) 0 0
def entryB (lam : ℂ) (U : Tube lam) : ℂ := (U.val : CMatrix) 0 1
def radius (lam : ℂ) (U : Tube lam) : ℝ := ‖entryA lam U‖
def phase (lam : ℂ) (U : Tube lam) : ℂ := entryA lam U / (radius lam U : ℂ)
def blendP (lam : ℂ) (s : ℝ) (U : Tube lam) : ℝ :=
  1 - s + s * radius lam U
def blendD (lam : ℂ) (s : ℝ) (U : Tube lam) : ℝ :=
  Real.sqrt (blendP lam s U ^ 2 + s ^ 2 * ‖entryB lam U‖ ^ 2)
def blendA (lam : ℂ) (s : ℝ) (U : Tube lam) : ℂ :=
  ((blendP lam s U / blendD lam s U : ℝ) : ℂ) * phase lam U
def blendB (lam : ℂ) (s : ℝ) (U : Tube lam) : ℂ :=
  ((s / blendD lam s U : ℝ) : ℂ) * entryB lam U
def retractMatrix (lam : ℂ) (U : Tube lam) : CMatrix :=
  basisMatrix (phase lam U) 0
def homotopyMatrix (lam : ℂ) (s : ℝ) (U : Tube lam) : CMatrix :=
  basisMatrix (blendA lam s U) (-star (blendB lam s U))
theorem radius_pos (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    0 < radius lam U := by
  apply norm_pos_iff.mpr
  exact diag_ne_zero lam hlam U

theorem phase_normSq (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    Complex.normSq (phase lam U) = 1 := by
  have hr : radius lam U ≠ 0 := ne_of_gt (radius_pos lam hlam U)
  unfold phase
  rw [Complex.normSq_div, normSq_real, Complex.normSq_eq_norm_sq]
  change radius lam U ^ 2 / radius lam U ^ 2 = 1
  exact div_self (pow_ne_zero 2 hr)

/-- The proposed retraction, constructed in the actual matrix SU(2) group. -/
def retract (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) : SU2 :=
  basis (phase lam U) 0 (by simpa using phase_normSq lam hlam U)

theorem retract_coe (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    (retract lam hlam U : CMatrix) = retractMatrix lam U := by
  rfl

theorem retract_stabilizer (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    Stabilizer (retract lam hlam U) := by
  simp [Stabilizer, retract_coe, retractMatrix, basisMatrix]
theorem blendP_pos (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) : 0 < blendP lam s.val U := by
  have hr := radius_pos lam hlam U
  have hs0 := s.property.1
  have hs1 := s.property.2
  by_cases hs : s.val = 0
  · simp [blendP, hs]
  · have hspos : 0 < s.val := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hm := mul_pos hspos hr
    dsimp [blendP]
    linarith

theorem blendD_pos (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) : 0 < blendD lam s.val U := by
  apply Real.sqrt_pos.mpr
  have hp := blendP_pos lam hlam s U
  have hq : 0 ≤ s.val ^ 2 * ‖entryB lam U‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith [sq_pos_of_pos hp]

theorem blend_normSq (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) :
    Complex.normSq (blendA lam s.val U) +
      Complex.normSq (blendB lam s.val U) = 1 := by
  have hd := blendD_pos lam hlam s U
  have hdsq : blendD lam s.val U ^ 2 =
      blendP lam s.val U ^ 2 + s.val ^ 2 * ‖entryB lam U‖ ^ 2 := by
    unfold blendD
    apply Real.sq_sqrt
    positivity
  have hz := phase_normSq lam hlam U
  unfold blendA blendB
  rw [Complex.normSq_mul, Complex.normSq_mul, normSq_real, normSq_real,
    hz, Complex.normSq_eq_norm_sq]
  have hdne : blendD lam s.val U ≠ 0 := ne_of_gt hd
  field_simp [hdne]
  nlinarith [hdsq]

/-- Explicit interpolation packaged as an actual determinant-one unitary. -/
def homotopy (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) : SU2 :=
  basis (blendA lam s.val U) (-star (blendB lam s.val U)) (by
    simpa using blend_normSq lam hlam s U)

theorem homotopy_coe (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) :
    (homotopy lam hlam s U : CMatrix) = homotopyMatrix lam s.val U := by
  rfl
run_cmd do let e ← IO.getStderr; e.putStrLn "ENDCUT:DEFINITIONS:NOT_PASS"; e.flush

theorem radius_sq_add (lam : ℂ) (U : Tube lam) :
    radius lam U ^ 2 + ‖entryB lam U‖ ^ 2 = 1 := by
  have h := matrix_first_row_normSq U.val
  simpa [radius, entryA, entryB, Complex.normSq_eq_norm_sq] using h

def intervalZero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
def intervalOne : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

theorem homotopy_zero (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    homotopy lam hlam intervalZero U = retract lam hlam U := by
  apply Subtype.ext
  rw [homotopy_coe, retract_coe]
  simp [homotopyMatrix, retractMatrix, blendA, blendB, blendD, blendP,
    intervalZero, basisMatrix]

theorem homotopy_one (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    homotopy lam hlam intervalOne U = U.val := by
  have hd : blendD lam 1 U = 1 := by
    simp [blendD, blendP, radius_sq_add]
  have hr : (radius lam U : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (radius_pos lam hlam U)
  have ha : blendA lam 1 U = entryA lam U := by
    simp only [blendA, hd, blendP, sub_self, one_mul, zero_add, div_one, phase]
    field_simp [hr] <;> ring
  have hb : blendB lam 1 U = entryB lam U := by
    simp [blendB, hd]
  apply Subtype.ext
  rw [homotopy_coe, matrix_shape U.val]
  simp [homotopyMatrix, intervalOne, ha, hb, entryA, entryB, basisMatrix]
theorem stabilizer_radius_one (lam : ℂ) (U : Tube lam)
    (hU : Stabilizer U.val) : radius lam U = 1 := by
  have hr : 0 ≤ radius lam U := norm_nonneg _
  have hn := radius_sq_add lam U
  have hb : entryB lam U = 0 := hU
  simp only [hb, norm_zero, zero_pow, add_zero] at hn
  nlinarith

theorem retract_fixed (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam)
    (hU : Stabilizer U.val) : retract lam hlam U = U.val := by
  have hr := stabilizer_radius_one lam U hU
  have hb : entryB lam U = 0 := hU
  apply Subtype.ext
  rw [retract_coe, matrix_shape U.val]
  have hb0 : (U.val : CMatrix) 0 1 = 0 := hU
  simp [retractMatrix, basisMatrix, phase, hr, entryA, hb0]

theorem homotopy_fixed (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam)
    (hU : Stabilizer U.val) : homotopy lam hlam s U = U.val := by
  have hr := stabilizer_radius_one lam U hU
  have hb : entryB lam U = 0 := hU
  have hp : blendP lam s.val U = 1 := by simp [blendP, hr]
  have hd : blendD lam s.val U = 1 := by simp [blendD, hp, hb]
  have ha : blendA lam s.val U = entryA lam U := by simp [blendA, hp, hd, phase, hr]
  have hb' : blendB lam s.val U = 0 := by simp [blendB, hb]
  apply Subtype.ext
  rw [homotopy_coe, matrix_shape U.val]
  have hb0 : (U.val : CMatrix) 0 1 = 0 := hU
  simp [homotopyMatrix, basisMatrix, ha, hb', entryA, hb0]
theorem blendD_ge_parameter (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) : s.val ≤ blendD lam s.val U := by
  have hs0 := s.property.1
  have hs1 := s.property.2
  have hr : 0 ≤ radius lam U := (radius_pos lam hlam U).le
  have hd : 0 < blendD lam s.val U := blendD_pos lam hlam s U
  have hn := radius_sq_add lam U
  have hscaled := congrArg (fun t : ℝ => s.val ^ 2 * t) hn
  have hd2 : blendD lam s.val U ^ 2 =
      blendP lam s.val U ^ 2 + s.val ^ 2 * ‖entryB lam U‖ ^ 2 := by
    unfold blendD
    apply Real.sq_sqrt
    positivity
  have hp : 0 ≤ s.val * (1 - s.val) * radius lam U :=
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) hr
  have hq : 0 ≤ (1 - s.val) ^ 2 := sq_nonneg _
  dsimp [blendP] at hd2
  nlinarith [sq_nonneg (blendD lam s.val U - s.val)]

theorem blendB_norm_le (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) :
    ‖blendB lam s.val U‖ ≤ ‖entryB lam U‖ := by
  have hd := blendD_pos lam hlam s U
  have hds := blendD_ge_parameter lam hlam s U
  have hs := s.property.1
  have hratio : s.val / blendD lam s.val U ≤ 1 := (div_le_one hd).mpr hds
  have hratio0 : 0 ≤ s.val / blendD lam s.val U := div_nonneg hs hd.le
  rw [blendB, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hratio0]
  nlinarith [norm_nonneg (entryB lam U)]

theorem homotopy_stays_tube (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) :
    ‖commEntry lam (homotopy lam hlam s U)‖ < delta lam := by
  have hd := delta_pos lam hlam
  have hb := blendB_norm_le lam hlam s U
  have hu := U.property
  rw [commEntry_eq, norm_mul] at hu ⊢
  have he : (homotopy lam hlam s U : CMatrix) 0 1 = blendB lam s.val U := by
    rw [homotopy_coe]
    simp [homotopyMatrix, basisMatrix]
  rw [he]
  change delta lam * ‖blendB lam s.val U‖ < delta lam
  change delta lam * ‖entryB lam U‖ < delta lam at hu
  nlinarith
theorem continuous_entryA (lam : ℂ) : Continuous (entryA lam) := by
  have hu : Continuous (fun U : Tube lam => U.val) := continuous_subtype_val
  have hm : Continuous (fun U : Tube lam => (U.val : CMatrix)) :=
    continuous_subtype_val.comp hu
  exact (continuous_apply 0).comp ((continuous_apply 0).comp hm)

theorem continuous_entryB (lam : ℂ) : Continuous (entryB lam) := by
  have hu : Continuous (fun U : Tube lam => U.val) := continuous_subtype_val
  have hm : Continuous (fun U : Tube lam => (U.val : CMatrix)) :=
    continuous_subtype_val.comp hu
  exact (continuous_apply 1).comp ((continuous_apply 0).comp hm)

theorem continuous_radius (lam : ℂ) : Continuous (radius lam) := by
  exact (continuous_entryA lam).norm

theorem continuous_phase (lam : ℂ) (hlam : lam ≠ star lam) : Continuous (phase lam) := by
  unfold phase
  apply (continuous_entryA lam).div (Complex.continuous_ofReal.comp (continuous_radius lam))
  intro U
  change (radius lam U : ℂ) ≠ 0
  exact_mod_cast ne_of_gt (radius_pos lam hlam U)

theorem continuous_retract (lam : ℂ) (hlam : lam ≠ star lam) :
    Continuous (retract lam hlam) := by
  have hz := continuous_phase lam hlam
  apply continuous_induced_rng.mpr
  change Continuous (fun U : Tube lam => (retract lam hlam U : CMatrix))
  simp_rw [retract_coe]
  apply continuous_pi_iff.mpr
  intro i
  apply continuous_pi_iff.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [retractMatrix, basisMatrix] <;>
    fun_prop

theorem continuous_homotopy (lam : ℂ) (hlam : lam ≠ star lam) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 × Tube lam => homotopy lam hlam x.1 x.2) := by
  have hs : Continuous (fun x : Set.Icc (0 : ℝ) 1 × Tube lam => x.1.val) := by fun_prop
  have hb : Continuous (fun x : Set.Icc (0 : ℝ) 1 × Tube lam => entryB lam x.2) :=
    (continuous_entryB lam).comp continuous_snd
  have hr : Continuous (fun x : Set.Icc (0 : ℝ) 1 × Tube lam => radius lam x.2) :=
    (continuous_radius lam).comp continuous_snd
  have hz : Continuous (fun x : Set.Icc (0 : ℝ) 1 × Tube lam => phase lam x.2) :=
    (continuous_phase lam hlam).comp continuous_snd
  have hp : Continuous (fun x : Set.Icc (0 : ℝ) 1 × Tube lam => blendP lam x.1.val x.2) := by
    unfold blendP
    exact (continuous_const.sub hs).add (hs.mul hr)
  have hd : Continuous (fun x : Set.Icc (0 : ℝ) 1 × Tube lam => blendD lam x.1.val x.2) := by
    unfold blendD
    exact ((hp.pow 2).add ((hs.pow 2).mul (hb.norm.pow 2))).sqrt
  have hdne : ∀ x : Set.Icc (0 : ℝ) 1 × Tube lam, blendD lam x.1.val x.2 ≠ 0 :=
    fun x => ne_of_gt (blendD_pos lam hlam x.1 x.2)
  have hA : Continuous (fun x : Set.Icc (0 : ℝ) 1 × Tube lam => blendA lam x.1.val x.2) := by
    unfold blendA
    exact (Complex.continuous_ofReal.comp (hp.div hd hdne)).mul hz
  have hB : Continuous (fun x : Set.Icc (0 : ℝ) 1 × Tube lam => blendB lam x.1.val x.2) := by
    unfold blendB
    exact (Complex.continuous_ofReal.comp (hs.div hd hdne)).mul hb
  apply continuous_induced_rng.mpr
  change Continuous (fun x : Set.Icc (0 : ℝ) 1 × Tube lam =>
    (homotopy lam hlam x.1 x.2 : CMatrix))
  simp_rw [homotopy_coe]
  apply continuous_pi_iff.mpr
  intro i
  apply continuous_pi_iff.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [homotopyMatrix, basisMatrix] <;>
    fun_prop
/-- Composition for an arbitrary topological source. No compactness is used. -/
theorem continuous_homotopy_comp {Y : Type v} [TopologicalSpace Y]
    (lam : ℂ) (hlam : lam ≠ star lam) (f : Y → Tube lam) (hf : Continuous f) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 × Y => homotopy lam hlam x.1 (f x.2)) := by
  have hg : Continuous (fun x : Set.Icc (0 : ℝ) 1 × Y => (x.1, f x.2)) :=
    continuous_fst.prodMk (hf.comp continuous_snd)
  exact Continuous.comp'
    (g := fun x : Set.Icc (0 : ℝ) 1 × Tube lam => homotopy lam hlam x.1 x.2)
    (f := fun x : Set.Icc (0 : ℝ) 1 × Y => (x.1, f x.2))
    (continuous_homotopy lam hlam) hg

theorem homotopy_comp_axis_fixed {Y : Type v} [TopologicalSpace Y]
    (lam : ℂ) (hlam : lam ≠ star lam) (f : Y → Tube lam) (axis : Set Y)
    (haxis : ∀ y ∈ axis, Stabilizer (f y).val)
    (s : Set.Icc (0 : ℝ) 1) (y : Y) (hy : y ∈ axis) :
    homotopy lam hlam s (f y) = (f y).val :=
  homotopy_fixed lam hlam s (f y) (haxis y hy)
/-- Normalized Hilbert--Schmidt magnitude, with the factor one half inside
    the square root. This is not the negative trace of a general square. -/
def normalizedHS (M : CMatrix) : ℝ :=
  Real.sqrt ((∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2) / 2)

theorem phase_norm (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    ‖phase lam U‖ = 1 := by
  have h := phase_normSq lam hlam U
  rw [Complex.normSq_eq_norm_sq] at h
  have hn := norm_nonneg (phase lam U)
  nlinarith

theorem radius_phase (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    (radius lam U : ℂ) * phase lam U = entryA lam U := by
  have hr : (radius lam U : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (radius_pos lam hlam U)
  unfold phase
  field_simp [hr]

theorem diagonal_difference_sq (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    ‖entryA lam U - phase lam U‖ ^ 2 = (1 - radius lam U) ^ 2 := by
  have he : entryA lam U - phase lam U =
      (((radius lam U - 1 : ℝ) : ℂ) * phase lam U) := by
    rw [← radius_phase lam hlam U]
    push_cast
    ring
  rw [he, norm_mul, phase_norm lam hlam U, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  ring

run_cmd do let e ← IO.getStderr; e.putStrLn "ENDCUT:WHOLE:NOT_PASS"; e.flush

theorem normalizedHS_retract_sq (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    normalizedHS ((U.val : CMatrix) - (retract lam hlam U : CMatrix)) ^ 2 =
      2 * (1 - radius lam U) := by
  have hn := radius_sq_add lam U
  have he := diagonal_difference_sq lam hlam U
  have hnonneg : 0 ≤ (∑ i : Fin 2, ∑ j : Fin 2,
      ‖((U.val : CMatrix) - (retract lam hlam U : CMatrix)) i j‖ ^ 2) / 2 := by positivity
  unfold normalizedHS
  rw [Real.sq_sqrt hnonneg, retract_coe, matrix_shape U.val]
  have hstar : ‖star ((U.val : CMatrix) 0 0) - star (phase lam U)‖ =
      ‖(U.val : CMatrix) 0 0 - phase lam U‖ := by
    rw [← star_sub, norm_star]
  simp [Fin.sum_univ_two, retractMatrix, basisMatrix, entryA, entryB, hstar] at *
  nlinarith
theorem normalizedHS_retract_le (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    normalizedHS ((U.val : CMatrix) - (retract lam hlam U : CMatrix)) ≤
      Real.sqrt 2 / delta lam * ‖commEntry lam U.val‖ := by
  have hd := delta_pos lam hlam
  have hr : 0 ≤ radius lam U := norm_nonneg _
  have hn := radius_sq_add lam U
  have hb : 0 ≤ ‖entryB lam U‖ := norm_nonneg _
  have hr1 : radius lam U ≤ 1 := by nlinarith [sq_nonneg ‖entryB lam U‖]
  have hrprod : 0 ≤ radius lam U * (1 - radius lam U) :=
    mul_nonneg hr (sub_nonneg.mpr hr1)
  have hs : 0 ≤ normalizedHS ((U.val : CMatrix) - (retract lam hlam U : CMatrix)) :=
    Real.sqrt_nonneg _
  have hs2 := normalizedHS_retract_sq lam hlam U
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsqrtsq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hbound : normalizedHS ((U.val : CMatrix) - (retract lam hlam U : CMatrix)) ≤
      Real.sqrt 2 * ‖entryB lam U‖ := by
    have hnonneg : 0 ≤ Real.sqrt 2 * ‖entryB lam U‖ := mul_nonneg hsqrt hb
    nlinarith [sq_nonneg (normalizedHS ((U.val : CMatrix) -
      (retract lam hlam U : CMatrix)) - Real.sqrt 2 * ‖entryB lam U‖)]
  calc
    _ ≤ Real.sqrt 2 * ‖entryB lam U‖ := hbound
    _ = Real.sqrt 2 / delta lam * ‖commEntry lam U.val‖ := by
      rw [commEntry_eq, norm_mul]
      change _ = Real.sqrt 2 / delta lam * (delta lam * ‖entryB lam U‖)
      field_simp [ne_of_gt hd]
/-- The same interpolation with its proved tube membership. -/
def homotopyTube (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) : Tube lam :=
  ⟨homotopy lam hlam s U, homotopy_stays_tube lam hlam s U⟩

theorem phase_homotopy (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) :
    phase lam (homotopyTube lam hlam s U) = phase lam U := by
  have ht : 0 < blendP lam s.val U / blendD lam s.val U :=
    div_pos (blendP_pos lam hlam s U) (blendD_pos lam hlam s U)
  have htc : ((blendP lam s.val U / blendD lam s.val U : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt ht
  have ha : entryA lam (homotopyTube lam hlam s U) =
      ((blendP lam s.val U / blendD lam s.val U : ℝ) : ℂ) * phase lam U := by
    simp [entryA, homotopyTube, homotopy_coe, homotopyMatrix, basisMatrix, blendA]
  have hr : radius lam (homotopyTube lam hlam s U) =
      blendP lam s.val U / blendD lam s.val U := by
    rw [radius, ha, norm_mul, phase_norm lam hlam U, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  change entryA lam (homotopyTube lam hlam s U) /
      (radius lam (homotopyTube lam hlam s U) : ℂ) = phase lam U
  rw [ha, hr]
  field_simp [htc]

theorem retract_homotopy (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) :
    retract lam hlam (homotopyTube lam hlam s U) = retract lam hlam U := by
  apply Subtype.ext
  rw [retract_coe, retract_coe]
  simp [retractMatrix, phase_homotopy lam hlam s U]

theorem homotopy_comm_norm_le (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) :
    ‖commEntry lam (homotopy lam hlam s U)‖ ≤ ‖commEntry lam U.val‖ := by
  rw [commEntry_eq, commEntry_eq, norm_mul, norm_mul]
  have he : (homotopy lam hlam s U : CMatrix) 0 1 = blendB lam s.val U := by
    simp [homotopy_coe, homotopyMatrix, basisMatrix]
  rw [he]
  exact mul_le_mul_of_nonneg_left (blendB_norm_le lam hlam s U) (norm_nonneg _)

theorem normalizedHS_homotopy_le (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) :
    normalizedHS ((homotopy lam hlam s U : CMatrix) - (retract lam hlam U : CMatrix)) ≤
      Real.sqrt 2 / delta lam * ‖commEntry lam U.val‖ := by
  have h := normalizedHS_retract_le lam hlam (homotopyTube lam hlam s U)
  rw [retract_homotopy] at h
  exact le_trans h (mul_le_mul_of_nonneg_left
    (homotopy_comm_norm_le lam hlam s U)
    (div_nonneg (Real.sqrt_nonneg _) (delta_pos lam hlam).le))
theorem normalizedHS_sq_trace (M : CMatrix) :
    normalizedHS M ^ 2 = ((star M * M).trace.re) / 2 := by
  unfold normalizedHS
  rw [Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply, Complex.mul_re, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply] <;> ring

theorem normalizedHS_sq_antiHermitian (M : CMatrix) (hM : star M = -M) :
    normalizedHS M ^ 2 = -((M * M).trace.re) / 2 := by
  rw [normalizedHS_sq_trace, hM, neg_mul]
  simp
/-- Entire SU2-valued retraction function, including its constructor. -/
theorem retract_su2_full_value (lam : ℂ) (hlam : lam ≠ star lam) :
    retract lam hlam =
      (fun U : Tube lam =>
        basis (phase lam U) 0 (by simpa using phase_normSq lam hlam U)) := rfl

/-- Entire SU2-valued interpolation function, including its constructor. -/
theorem homotopy_su2_full_value (lam : ℂ) (hlam : lam ≠ star lam) :
    homotopy lam hlam =
      (fun (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) =>
        basis (blendA lam s.val U) (-star (blendB lam s.val U))
          (by simpa using blend_normSq lam hlam s U)) := rfl
theorem retract_full_value (lam : ℂ) (hlam : lam ≠ star lam) :
    (fun U : Tube lam => (retract lam hlam U : CMatrix)) = retractMatrix lam := rfl

theorem homotopy_full_value (lam : ℂ) (hlam : lam ≠ star lam) :
    (fun x : Set.Icc (0 : ℝ) 1 × Tube lam =>
      (homotopy lam hlam x.1 x.2 : CMatrix)) =
    (fun x => homotopyMatrix lam x.1.val x.2) := rfl
/-- Diagonal unitary used for the circle conjugation action. -/
def rotation (η : ℂ) (hη : ‖η‖ = 1) : SU2 :=
  basis η 0 (by simpa [Complex.normSq_eq_norm_sq, hη])

def circleConjugate (η : ℂ) (hη : ‖η‖ = 1) (U : SU2) : SU2 :=
  rotation η hη * U * (rotation η hη)⁻¹

theorem circleConjugate_matrix (η : ℂ) (hη : ‖η‖ = 1) (U : SU2) :
    (circleConjugate η hη U : CMatrix) =
      !![(U : CMatrix) 0 0, η ^ 2 * (U : CMatrix) 0 1;
        -star (η ^ 2 * (U : CMatrix) 0 1), star ((U : CMatrix) 0 0)] := by
  have hz : η * star η = 1 := by
    rw [complex_mul_star, Complex.normSq_eq_norm_sq, hη]
    norm_num
  change basisMatrix η 0 * (U : CMatrix) * star (basisMatrix η 0) = _
  rw [matrix_shape U]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisMatrix, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Fin.sum_univ_two, star_mul, star_pow]
  all_goals try (simp only [starRingEnd_apply] at *)
  all_goals try ring
  all_goals first
    | linear_combination (((U : CMatrix) 0 0) - star ((U : CMatrix) 0 0)) * hz
    | linear_combination (star ((U : CMatrix) 0 0) - (starRingEnd ℂ) ((U : CMatrix) 0 0)) * hz
    | linear_combination ((U : CMatrix) 0 0) * hz
    | linear_combination star ((U : CMatrix) 0 0) * hz

theorem circleConjugate_entryA (η : ℂ) (hη : ‖η‖ = 1) (U : SU2) :
    (circleConjugate η hη U : CMatrix) 0 0 = (U : CMatrix) 0 0 := by
  rw [circleConjugate_matrix]
  simp

theorem circleConjugate_entryB (η : ℂ) (hη : ‖η‖ = 1) (U : SU2) :
    (circleConjugate η hη U : CMatrix) 0 1 = η ^ 2 * (U : CMatrix) 0 1 := by
  rw [circleConjugate_matrix]
  simp

def circleConjugateTube (lam η : ℂ) (hη : ‖η‖ = 1) (U : Tube lam) : Tube lam :=
  ⟨circleConjugate η hη U.val, by
    have h := U.property
    simp only [commEntry_eq, circleConjugate_entryB, norm_mul, norm_pow, hη,
      one_pow, one_mul] at *
    simpa using h⟩

theorem circleConjugateTube_entryA (lam η : ℂ) (hη : ‖η‖ = 1) (U : Tube lam) :
    entryA lam (circleConjugateTube lam η hη U) = entryA lam U := by
  exact circleConjugate_entryA η hη U.val

theorem circleConjugateTube_entryB (lam η : ℂ) (hη : ‖η‖ = 1) (U : Tube lam) :
    entryB lam (circleConjugateTube lam η hη U) = η ^ 2 * entryB lam U := by
  exact circleConjugate_entryB η hη U.val

theorem circleConjugateTube_radius (lam η : ℂ) (hη : ‖η‖ = 1) (U : Tube lam) :
    radius lam (circleConjugateTube lam η hη U) = radius lam U := by
  simp [radius, circleConjugateTube_entryA]

theorem circleConjugateTube_phase (lam η : ℂ) (hη : ‖η‖ = 1) (U : Tube lam) :
    phase lam (circleConjugateTube lam η hη U) = phase lam U := by
  simp [phase, circleConjugateTube_entryA, circleConjugateTube_radius]

theorem circleConjugateTube_blendP (lam η : ℂ) (hη : ‖η‖ = 1)
    (s : ℝ) (U : Tube lam) :
    blendP lam s (circleConjugateTube lam η hη U) = blendP lam s U := by
  simp [blendP, circleConjugateTube_radius]

theorem circleConjugateTube_blendD (lam η : ℂ) (hη : ‖η‖ = 1)
    (s : ℝ) (U : Tube lam) :
    blendD lam s (circleConjugateTube lam η hη U) = blendD lam s U := by
  simp [blendD, circleConjugateTube_blendP, circleConjugateTube_entryB,
    norm_mul, norm_pow, hη]

theorem circleConjugateTube_blendA (lam η : ℂ) (hη : ‖η‖ = 1)
    (s : ℝ) (U : Tube lam) :
    blendA lam s (circleConjugateTube lam η hη U) = blendA lam s U := by
  simp [blendA, circleConjugateTube_blendP, circleConjugateTube_blendD,
    circleConjugateTube_phase]

theorem circleConjugateTube_blendB (lam η : ℂ) (hη : ‖η‖ = 1)
    (s : ℝ) (U : Tube lam) :
    blendB lam s (circleConjugateTube lam η hη U) = η ^ 2 * blendB lam s U := by
  simp [blendB, circleConjugateTube_blendD, circleConjugateTube_entryB] <;> ring

theorem retract_circle_covariant (lam : ℂ) (hlam : lam ≠ star lam)
    (η : ℂ) (hη : ‖η‖ = 1) (U : Tube lam) :
    retract lam hlam (circleConjugateTube lam η hη U) =
      circleConjugate η hη (retract lam hlam U) := by
  apply Subtype.ext
  rw [retract_coe, circleConjugate_matrix, retract_coe]
  simp [retractMatrix, basisMatrix, circleConjugateTube_phase]

theorem homotopy_circle_covariant (lam : ℂ) (hlam : lam ≠ star lam)
    (η : ℂ) (hη : ‖η‖ = 1) (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) :
    homotopy lam hlam s (circleConjugateTube lam η hη U) =
      circleConjugate η hη (homotopy lam hlam s U) := by
  apply Subtype.ext
  rw [homotopy_coe, circleConjugate_matrix, homotopy_coe]
  simp [homotopyMatrix, basisMatrix, circleConjugateTube_blendA,
    circleConjugateTube_blendB]
section EuclideanOperatorBridge
open scoped Matrix.Norms.L2Operator

/-- Matrix of a quaternionic linear combination in the fundamental basis. -/
def quaternionMatrix (a b : ℂ) : CMatrix := !![a, b; -star b, star a]

theorem quaternion_star_mul (a b : ℂ) :
    star (quaternionMatrix a b) * quaternionMatrix a b =
      ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) • (1 : CMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [quaternionMatrix, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;>
    ring

theorem normalizedHS_quaternion_sq (a b : ℂ) :
    normalizedHS (quaternionMatrix a b) ^ 2 = Complex.normSq a + Complex.normSq b := by
  unfold normalizedHS
  rw [Real.sq_sqrt (by positivity)]
  simp [quaternionMatrix, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]
  ring

theorem quaternion_operator_eq_normalizedHS (a b : ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (quaternionMatrix a b)‖ =
      normalizedHS (quaternionMatrix a b) := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  have hn : 0 ≤ Complex.normSq a + Complex.normSq b :=
    add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)
  have hc := CStarRing.norm_star_mul_self (x := quaternionMatrix a b)
  rw [quaternion_star_mul] at hc
  simp only [norm_smul, norm_one, mul_one] at hc
  change ‖((Complex.normSq a + Complex.normSq b : ℝ) : ℂ)‖ = _ at hc
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at hc
  have hh := normalizedHS_quaternion_sq a b
  have h0 : 0 ≤ normalizedHS (quaternionMatrix a b) := Real.sqrt_nonneg _
  have h1 : 0 ≤ ‖quaternionMatrix a b‖ := norm_nonneg _
  nlinarith

theorem su2_difference_quaternion (U V : SU2) :
    (U : CMatrix) - (V : CMatrix) =
      quaternionMatrix ((U : CMatrix) 0 0 - (V : CMatrix) 0 0)
        ((U : CMatrix) 0 1 - (V : CMatrix) 0 1) := by
  rw [matrix_shape U, matrix_shape V]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix, star_sub]
  all_goals ring

theorem su2_operator_distance_eq_normalizedHS (U V : SU2) :
    dist (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (U : CMatrix))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (V : CMatrix)) =
      normalizedHS ((U : CMatrix) - (V : CMatrix)) := by
  rw [dist_eq_norm, ← map_sub, su2_difference_quaternion]
  exact quaternion_operator_eq_normalizedHS _ _

theorem entry_norm_le_euclidean_operator (M : CMatrix) (i j : Fin 2) :
    ‖M i j‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ := by
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
  let e := EuclideanSpace.basisFun (Fin 2) ℂ j
  have hcoord := PiLp.norm_apply_le (T e) i
  have hop := T.le_opNorm e
  have heval : (T e) i = M i j := by
    simp [T, e, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      EuclideanSpace.basisFun_apply]
  have he : ‖e‖ = 1 := by simp [e]
  rw [heval] at hcoord
  rw [he, mul_one] at hop
  exact hcoord.trans hop

theorem commEntry_le_euclidean_operator (lam : ℂ) (U : SU2) :
    ‖commEntry lam U‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (diagonal lam * (U : CMatrix) - (U : CMatrix) * diagonal lam)‖ := by
  exact entry_norm_le_euclidean_operator _ 0 1

theorem retract_euclidean_operator_bound (lam : ℂ) (hlam : lam ≠ star lam)
    (U : Tube lam) :
    dist (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (U.val : CMatrix))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (retract lam hlam U : CMatrix)) ≤
    Real.sqrt 2 / delta lam *
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (diagonal lam * (U.val : CMatrix) - (U.val : CMatrix) * diagonal lam)‖ := by
  rw [su2_operator_distance_eq_normalizedHS]
  exact le_trans (normalizedHS_retract_le lam hlam U)
    (mul_le_mul_of_nonneg_left (commEntry_le_euclidean_operator lam U.val)
      (div_nonneg (Real.sqrt_nonneg _) (delta_pos lam hlam).le))

theorem homotopy_euclidean_operator_bound (lam : ℂ) (hlam : lam ≠ star lam)
    (s : Set.Icc (0 : ℝ) 1) (U : Tube lam) :
    dist (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (homotopy lam hlam s U : CMatrix))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (retract lam hlam U : CMatrix)) ≤
    Real.sqrt 2 / delta lam *
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (diagonal lam * (U.val : CMatrix) - (U.val : CMatrix) * diagonal lam)‖ := by
  rw [su2_operator_distance_eq_normalizedHS]
  exact le_trans (normalizedHS_homotopy_le lam hlam s U)
    (mul_le_mul_of_nonneg_left (commEntry_le_euclidean_operator lam U.val)
      (div_nonneg (Real.sqrt_nonneg _) (delta_pos lam hlam).le))
end EuclideanOperatorBridge
theorem retract_stays_tube (lam : ℂ) (hlam : lam ≠ star lam) (U : Tube lam) :
    ‖commEntry lam (retract lam hlam U)‖ < delta lam := by
  rw [← homotopy_zero lam hlam U]
  exact homotopy_stays_tube lam hlam intervalZero U

theorem continuous_original_map_homotopy {Y : Type v} [TopologicalSpace Y]
    (lam : ℂ) (hlam : lam ≠ star lam) (f : Y → SU2) (hf : Continuous f)
    (htube : ∀ y, ‖commEntry lam (f y)‖ < delta lam) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 × Y =>
      homotopy lam hlam x.1 ⟨f x.2, htube x.2⟩) := by
  exact continuous_homotopy_comp lam hlam (fun y => ⟨f y, htube y⟩)
    (hf.subtype_mk htube)
run_cmd do let e ← IO.getStderr; e.putStrLn "ENDCUT:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.EndFrameCutStabilizerPrimitive


























