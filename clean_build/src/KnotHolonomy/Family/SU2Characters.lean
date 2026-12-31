import KnotHolonomy.ConcreteRepresentation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic

/-!
# Explicit SU(2) pairs in the physical Riley strip

The matrices below are elements of Mathlib's determinant-one unitary group.
They have meridian trace 2 cos(theta) and mixed trace y. The construction is
matrix-group mathematics only; no knot-exterior identification is asserted.
-/

noncomputable section
namespace KnotHolonomy.Family.SU2Characters

abbrev CMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- Trace-coordinate parameter for the physical strip. -/
def coordinate (theta y : ℝ) : ℝ :=
  (2 * y - 4 * Real.cos theta ^ 2) / (4 - 4 * Real.cos theta ^ 2)

/-- Positive off-diagonal radius on the open physical strip. -/
def radius (theta y : ℝ) : ℝ := Real.sqrt (1 - coordinate theta y ^ 2)

lemma sin_pos {theta : ℝ} (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2) :
    0 < Real.sin theta := by
  apply Real.sin_pos_of_pos_of_lt_pi hzero
  linarith [Real.pi_pos]

lemma coordinate_denominator_pos {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2) :
    0 < 4 - 4 * Real.cos theta ^ 2 := by
  have hs := sin_pos hzero hhalf
  nlinarith [Real.sin_sq_add_cos_sq theta, sq_pos_of_pos hs]

theorem coordinate_mem_Ioo {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hlower : 4 * Real.cos theta ^ 2 - 2 < y) (hupper : y < 2) :
    coordinate theta y ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hd := coordinate_denominator_pos hzero hhalf
  constructor
  · unfold coordinate
    apply (lt_div_iff₀ hd).mpr
    linarith
  · unfold coordinate
    apply (div_lt_iff₀ hd).mpr
    linarith

theorem coordinate_abs_lt_one {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hlower : 4 * Real.cos theta ^ 2 - 2 < y) (hupper : y < 2) :
    |coordinate theta y| < 1 :=
  abs_lt.mpr (coordinate_mem_Ioo hzero hhalf hlower hupper)

lemma radius_sq {theta y : ℝ} (hq : |coordinate theta y| < 1) :
    radius theta y ^ 2 = 1 - coordinate theta y ^ 2 := by
  exact Real.sq_sqrt (by
    have := (sq_lt_one_iff_abs_lt_one _).mpr hq
    linarith)

lemma radius_pos {theta y : ℝ} (hq : |coordinate theta y| < 1) :
    0 < radius theta y := by
  apply Real.sqrt_pos.mpr
  have := (sq_lt_one_iff_abs_lt_one _).mpr hq
  linarith

lemma partner_norm_identity {theta y : ℝ} (hq : |coordinate theta y| < 1) :
    Real.cos theta ^ 2 + (coordinate theta y * Real.sin theta) ^ 2 +
      (radius theta y * Real.sin theta) ^ 2 = 1 := by
  have hr := radius_sq hq
  calc
    _ = Real.cos theta ^ 2 +
        (coordinate theta y ^ 2 + radius theta y ^ 2) * Real.sin theta ^ 2 := by ring
    _ = Real.cos theta ^ 2 + Real.sin theta ^ 2 := by rw [hr]; ring
    _ = 1 := by nlinarith [Real.sin_sq_add_cos_sq theta]
/-- The diagonal meridian with eigenvalues exp(i theta), exp(-i theta). -/
def meridianMatrix (theta : ℝ) : CMatrix :=
  !![diagonalMeridian theta, 0; 0, star (diagonalMeridian theta)]

/-- A genuine determinant-one unitary pair partner. -/
def partnerMatrix (theta y : ℝ) : CMatrix :=
  !![(Real.cos theta : ℂ) + Complex.I * (coordinate theta y * Real.sin theta : ℝ),
      (radius theta y * Real.sin theta : ℝ);
    -(radius theta y * Real.sin theta : ℝ),
      (Real.cos theta : ℂ) - Complex.I * (coordinate theta y * Real.sin theta : ℝ)]

theorem meridianMatrix_mem_unitary (theta : ℝ) :
    meridianMatrix theta ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [meridianMatrix, diagonalMeridian, Matrix.star_eq_conjTranspose,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;>
    nlinarith [Real.sin_sq_add_cos_sq theta]

theorem meridianMatrix_det (theta : ℝ) :
    (meridianMatrix theta).det = 1 := by
  apply Complex.ext <;>
    simp [meridianMatrix, diagonalMeridian, Matrix.det_fin_two,
      Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;>
    nlinarith [Real.sin_sq_add_cos_sq theta]

theorem partnerMatrix_mem_unitary (theta y : ℝ)
    (hq : |coordinate theta y| < 1) :
    partnerMatrix theta y ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hn := partner_norm_identity hq
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [partnerMatrix, Matrix.star_eq_conjTranspose,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;>
    nlinarith [hn]

theorem partnerMatrix_det (theta y : ℝ)
    (hq : |coordinate theta y| < 1) :
    (partnerMatrix theta y).det = 1 := by
  have hn := partner_norm_identity hq
  apply Complex.ext <;>
    simp [partnerMatrix, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;>
    nlinarith [hn]

/-- Membership in the actual special unitary matrix group, not a renamed matrix. -/
def meridian (theta : ℝ) : SU2 :=
  ⟨meridianMatrix theta, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨meridianMatrix_mem_unitary theta, meridianMatrix_det theta⟩⟩

def partner (theta y : ℝ) (hq : |coordinate theta y| < 1) : SU2 :=
  ⟨partnerMatrix theta y, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨partnerMatrix_mem_unitary theta y hq, partnerMatrix_det theta y hq⟩⟩

@[simp] theorem meridian_coe (theta : ℝ) :
    (meridian theta : CMatrix) = meridianMatrix theta := rfl

@[simp] theorem partner_coe (theta y : ℝ) (hq : |coordinate theta y| < 1) :
    (partner theta y hq : CMatrix) = partnerMatrix theta y := rfl

theorem meridianMatrix_trace (theta : ℝ) :
    (meridianMatrix theta).trace = (2 * Real.cos theta : ℝ) := by
  apply Complex.ext
  · simp [meridianMatrix, diagonalMeridian, Matrix.trace_fin_two,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    ring
  · simp [meridianMatrix, diagonalMeridian, Matrix.trace_fin_two,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]

theorem partnerMatrix_trace (theta y : ℝ) :
    (partnerMatrix theta y).trace = (2 * Real.cos theta : ℝ) := by
  simp [partnerMatrix, Matrix.trace_fin_two]
  ring

theorem coordinate_trace_identity {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2) :
    2 * Real.cos theta ^ 2 +
      2 * coordinate theta y * Real.sin theta ^ 2 = y := by
  have hs := ne_of_gt (sin_pos hzero hhalf)
  have hd : 4 - 4 * Real.cos theta ^ 2 = 4 * Real.sin theta ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq theta]
  unfold coordinate
  rw [hd]
  field_simp [hs]
  ring

theorem mixed_trace {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2) :
    (meridianMatrix theta * star (partnerMatrix theta y)).trace = (y : ℂ) := by
  have ht := coordinate_trace_identity (y := y) hzero hhalf
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  apply Complex.ext <;>
    simp [meridianMatrix, partnerMatrix, diagonalMeridian,
      Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;>
    nlinarith

theorem meridian_partner_noncommute {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1) :
    meridianMatrix theta * partnerMatrix theta y ≠
      partnerMatrix theta y * meridianMatrix theta := by
  intro h
  have hentry := congrArg (fun P : CMatrix => (P 0 1).im) h
  have hs := sin_pos hzero hhalf
  have hr := radius_pos hq
  simp [meridianMatrix, partnerMatrix, diagonalMeridian,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] at hentry
  nlinarith [mul_pos hr (sq_pos_of_pos hs)]


theorem meridianMatrix_exponential (theta : ℝ) :
    meridianMatrix theta =
      !![Complex.exp ((theta : ℂ) * Complex.I), 0;
         0, Complex.exp ((-theta : ℝ) * Complex.I)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [meridianMatrix, diagonalMeridian, Complex.exp_mul_I,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]

/-- The group inverse in SU(2), rather than a formal inverse symbol, has trace y. -/
theorem group_mixed_trace {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1) :
    ((meridian theta * (partner theta y hq)⁻¹ : SU2) : CMatrix).trace = (y : ℂ) := by
  change (meridianMatrix theta * star (partnerMatrix theta y)).trace = (y : ℂ)
  exact mixed_trace hzero hhalf

theorem group_noncommute {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1) :
    meridian theta * partner theta y hq ≠ partner theta y hq * meridian theta := by
  intro h
  apply meridian_partner_noncommute hzero hhalf hq
  exact congrArg (fun g : SU2 => (g : CMatrix)) h

/-- A division-free basis taking Riley's triangular pair to the unitary pair. -/
def normalizingMatrix (theta y : ℝ) : CMatrix :=
  !![2 * Complex.I * (Real.sin theta : ℂ) * (radius theta y : ℂ), (radius theta y : ℂ);
     0, -Complex.I * (1 + (coordinate theta y : ℂ))]

theorem normalizingMatrix_det (theta y : ℝ) :
    (normalizingMatrix theta y).det =
      (2 * Real.sin theta * radius theta y * (1 + coordinate theta y) : ℝ) := by
  apply Complex.ext <;>
    simp [normalizingMatrix, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

theorem normalizingMatrix_det_ne_zero {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1) :
    (normalizingMatrix theta y).det ≠ 0 := by
  rw [normalizingMatrix_det]
  have hs := sin_pos hzero hhalf
  have hr := radius_pos hq
  have hqp : 0 < 1 + coordinate theta y := by
    have := (abs_lt.mp hq).1
    linarith
  exact_mod_cast (ne_of_gt (show 0 <
      2 * Real.sin theta * radius theta y * (1 + coordinate theta y) by positivity))

/-- The normalizing basis is an actual GL(2,C) element. -/
def normalizingGL (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (normalizingMatrix theta y)
    (normalizingMatrix_det_ne_zero hzero hhalf hq)

@[simp] theorem normalizingGL_coe (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1) :
    (normalizingGL theta y hzero hhalf hq : CMatrix) = normalizingMatrix theta y := rfl

theorem meridian_intertwining (theta y : ℝ) :
    meridianMatrix theta * normalizingMatrix theta y =
      normalizingMatrix theta y *
        rileyMatrixA (diagonalMeridian theta) (diagonalMeridian theta)⁻¹ := by
  rw [diagonalMeridian_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [meridianMatrix, normalizingMatrix, rileyMatrixA, diagonalMeridian,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;> ring

theorem partner_intertwining {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1) :
    partnerMatrix theta y * normalizingMatrix theta y =
      normalizingMatrix theta y *
        rileyMatrixB (diagonalMeridian theta) (diagonalMeridian theta)⁻¹ (y : ℂ) := by
  have hr := radius_sq hq
  have ht := coordinate_trace_identity (y := y) hzero hhalf
  have hk : 2 - y = 2 * (1 - coordinate theta y) * Real.sin theta ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq theta]
  have hrl := congrArg (fun z : ℝ => Real.sin theta * z) hr
  have hkr := congrArg (fun z : ℝ => radius theta y * z) hk
  have hkq := congrArg (fun z : ℝ => (1 + coordinate theta y) * z) hk
  rw [diagonalMeridian_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [partnerMatrix, normalizingMatrix, rileyMatrixB, diagonalMeridian,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;>
    nlinarith


private lemma conjugacy_of_intertwining {P A B : CMatrix}
    (hP : P.det ≠ 0) (h : A * P = P * B) :
    P⁻¹ * A * P = B := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP), one_mul]

/-- Exact GL(2,C) conjugacy to the previously frozen Riley meridian. -/
theorem normalizingGL_meridian_conjugacy (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1) :
    ((normalizingGL theta y hzero hhalf hq)⁻¹ : CMatrix) *
      (meridian theta : CMatrix) * (normalizingGL theta y hzero hhalf hq : CMatrix) =
        rileyMatrixA (diagonalMeridian theta) (diagonalMeridian theta)⁻¹ := by
  simp only [normalizingGL_coe, meridian_coe]
  exact conjugacy_of_intertwining (normalizingMatrix_det_ne_zero hzero hhalf hq)
    (meridian_intertwining theta y)

/-- The same actual GL(2,C) basis takes the partner to Riley's second generator. -/
theorem normalizingGL_partner_conjugacy (theta y : ℝ)
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1) :
    ((normalizingGL theta y hzero hhalf hq)⁻¹ : CMatrix) *
      (partner theta y hq : CMatrix) * (normalizingGL theta y hzero hhalf hq : CMatrix) =
        rileyMatrixB (diagonalMeridian theta) (diagonalMeridian theta)⁻¹ (y : ℂ) := by
  simp only [normalizingGL_coe, partner_coe]
  exact conjugacy_of_intertwining (normalizingMatrix_det_ne_zero hzero hhalf hq)
    (partner_intertwining hzero hhalf hq)

/-- Every point of the physical strip is realized by a noncommuting SU(2) pair
with the required two meridian traces and mixed trace. This is an existence
theorem for actual matrix-group elements, not a classification of all pairs. -/
theorem physical_strip_realized {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hlower : 4 * Real.cos theta ^ 2 - 2 < y) (hupper : y < 2) :
    ∃ A B : SU2,
      (A : CMatrix).trace = (2 * Real.cos theta : ℝ) ∧
      (B : CMatrix).trace = (2 * Real.cos theta : ℝ) ∧
      ((A * B⁻¹ : SU2) : CMatrix).trace = (y : ℂ) ∧ A * B ≠ B * A := by
  let hq := coordinate_abs_lt_one hzero hhalf hlower hupper
  exact ⟨meridian theta, partner theta y hq, meridianMatrix_trace theta,
    partnerMatrix_trace theta y, group_mixed_trace hzero hhalf hq,
    group_noncommute hzero hhalf hq⟩

end KnotHolonomy.Family.SU2Characters





