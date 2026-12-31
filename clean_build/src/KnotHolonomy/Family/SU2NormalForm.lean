import KnotHolonomy.Family.SU2Characters
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Tactic

/-!
# Actual SU(2) normal forms

Individual matrices are diagonalized using an actual nonzero eigenvector and a
normalized determinant-one unitary eigenbasis. No diagonalizer is assumed.
The pair normal form additionally removes the off-diagonal unit phase.
-/

noncomputable section
namespace KnotHolonomy.Family.SU2NormalForm
open SU2Characters Matrix

lemma matrix_det_one (U : SU2) : (U : CMatrix).det = 1 := U.property.2

lemma matrix_star_mul (U : SU2) : star (U : CMatrix) * (U : CMatrix) = 1 :=
  U.property.1.1

lemma matrix_mul_star (U : SU2) : (U : CMatrix) * star (U : CMatrix) = 1 :=
  U.property.1.2

lemma matrix_star_eq_adjugate (U : SU2) :
    star (U : CMatrix) = (U : CMatrix).adjugate := by
  have ha : (U : CMatrix) * (U : CMatrix).adjugate = 1 := by
    rw [Matrix.mul_adjugate, matrix_det_one, one_smul]
  calc
    star (U : CMatrix) = star (U : CMatrix) * 1 := by rw [mul_one]
    _ = star (U : CMatrix) * ((U : CMatrix) * (U : CMatrix).adjugate) := by rw [ha]
    _ = (star (U : CMatrix) * (U : CMatrix)) * (U : CMatrix).adjugate :=
      (Matrix.mul_assoc _ _ _).symm
    _ = (U : CMatrix).adjugate := by rw [matrix_star_mul, one_mul]

theorem matrix_bottom_entries (U : SU2) :
    (U : CMatrix) 1 0 = -star ((U : CMatrix) 0 1) ∧
      (U : CMatrix) 1 1 = star ((U : CMatrix) 0 0) := by
  have h := matrix_star_eq_adjugate U
  have h10 := congrArg (fun P : CMatrix => P 1 0) h
  have h00 := congrArg (fun P : CMatrix => P 0 0) h
  simp [Matrix.adjugate_fin_two] at h10 h00
  change star ((U : CMatrix) 0 1) = -(U : CMatrix) 1 0 at h10
  exact ⟨by linear_combination h10, h00.symm⟩

/-- Every actual SU(2) matrix has the standard quaternionic matrix form. -/
theorem matrix_shape (U : SU2) :
    (U : CMatrix) =
      !![(U : CMatrix) 0 0, (U : CMatrix) 0 1;
         -star ((U : CMatrix) 0 1), star ((U : CMatrix) 0 0)] := by
  have h := matrix_bottom_entries U
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h.1, h.2]

theorem matrix_first_row_normSq (U : SU2) :
    Complex.normSq ((U : CMatrix) 0 0) + Complex.normSq ((U : CMatrix) 0 1) = 1 := by
  have h := congrArg (fun P : CMatrix => (P 0 0).re) (matrix_mul_star U)
  simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re] at h
  simpa [Complex.normSq_apply] using h

/-- The second column is the determinant-one orthogonal partner of the first. -/
def basisMatrix (u v : ℂ) : CMatrix := !![u, -star v; v, star u]

theorem basisMatrix_det (u v : ℂ) :
    (basisMatrix u v).det = (Complex.normSq u + Complex.normSq v : ℝ) := by
  apply Complex.ext
  · simp [basisMatrix, Matrix.det_fin_two, Complex.normSq_apply, Complex.mul_re]
  · simp [basisMatrix, Matrix.det_fin_two, Complex.normSq_apply, Complex.mul_im]
    ring

theorem basisMatrix_unitary (u v : ℂ)
    (hn : Complex.normSq u + Complex.normSq v = 1) :
    basisMatrix u v ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  simp only [Complex.normSq_apply] at hn
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [basisMatrix, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

def basis (u v : ℂ) (hn : Complex.normSq u + Complex.normSq v = 1) : SU2 :=
  ⟨basisMatrix u v, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨basisMatrix_unitary u v hn, by rw [basisMatrix_det, hn]; norm_num⟩⟩

@[simp] theorem basis_coe (u v : ℂ) (hn : Complex.normSq u + Complex.normSq v = 1) :
    (basis u v hn : CMatrix) = basisMatrix u v := rfl

lemma det_sub_scalar (A : CMatrix) (z : ℂ) :
    (A - z • (1 : CMatrix)).det = A.det - z * A.trace + z ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

lemma meridian_quadratic (theta : ℝ) :
    diagonalMeridian theta ^ 2 - (2 * Real.cos theta : ℝ) *
      diagonalMeridian theta + 1 = 0 := by
  apply Complex.ext <;>
    simp [diagonalMeridian, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;>
    nlinarith [Real.sin_sq_add_cos_sq theta]

lemma eigenvalue_det_zero (U : SU2) (theta : ℝ)
    (htrace : (U : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    ((U : CMatrix) - diagonalMeridian theta • (1 : CMatrix)).det = 0 := by
  rw [det_sub_scalar, matrix_det_one, htrace]
  have h := meridian_quadratic theta
  linear_combination h

lemma nonzero_vector_normSq {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    0 < Complex.normSq (w 0) + Complex.normSq (w 1) := by
  have h0 := Complex.normSq_nonneg (w 0)
  have h1 := Complex.normSq_nonneg (w 1)
  by_contra h
  have hz0 : Complex.normSq (w 0) = 0 := by linarith
  have hz1 : Complex.normSq (w 1) = 0 := by linarith
  apply hw
  ext i
  fin_cases i
  · exact Complex.normSq_eq_zero.mp hz0
  · exact Complex.normSq_eq_zero.mp hz1

lemma normalize_normSq (u v : ℂ)
    (hpos : 0 < Complex.normSq u + Complex.normSq v) :
    let d := Real.sqrt (Complex.normSq u + Complex.normSq v)
    Complex.normSq (u / (d : ℂ)) + Complex.normSq (v / (d : ℂ)) = 1 := by
  dsimp only
  let d := Real.sqrt (Complex.normSq u + Complex.normSq v)
  have hd : 0 < d := Real.sqrt_pos.mpr hpos
  have hdsq : d ^ 2 = Complex.normSq u + Complex.normSq v := Real.sq_sqrt hpos.le
  have hdnorm : Complex.normSq (d : ℂ) = d ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  change Complex.normSq (u / (d : ℂ)) + Complex.normSq (v / (d : ℂ)) = 1
  rw [Complex.normSq_div, Complex.normSq_div, hdnorm]
  rw [← add_div, ← hdsq]
  exact div_self (ne_of_gt (sq_pos_of_pos hd))

theorem exists_normalized_eigenvector (U : SU2) (theta : ℝ)
    (htrace : (U : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    ∃ u v : ℂ, Complex.normSq u + Complex.normSq v = 1 ∧
      (U : CMatrix) 0 0 * u + (U : CMatrix) 0 1 * v = diagonalMeridian theta * u ∧
      (U : CMatrix) 1 0 * u + (U : CMatrix) 1 1 * v = diagonalMeridian theta * v := by
  have hdet := eigenvalue_det_zero U theta htrace
  obtain ⟨w, hw, hker⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M :=
      (U : CMatrix) - diagonalMeridian theta • (1 : CMatrix))).mpr hdet
  have heig : (U : CMatrix) *ᵥ w = diagonalMeridian theta • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hker
    exact sub_eq_zero.mp hker
  have h0 := congrArg (fun x : Fin 2 → ℂ => x 0) heig
  have h1 := congrArg (fun x : Fin 2 → ℂ => x 1) heig
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hpos := nonzero_vector_normSq hw
  let d : ℂ := (Real.sqrt (Complex.normSq (w 0) + Complex.normSq (w 1)) : ℝ)
  refine ⟨w 0 / d, w 1 / d, normalize_normSq _ _ hpos, ?_, ?_⟩
  · calc
      _ = ((U : CMatrix) 0 0 * w 0 + (U : CMatrix) 0 1 * w 1) / d := by ring
      _ = diagonalMeridian theta * w 0 / d := by rw [h0]
      _ = diagonalMeridian theta * (w 0 / d) := by ring
  · calc
      _ = ((U : CMatrix) 1 0 * w 0 + (U : CMatrix) 1 1 * w 1) / d := by ring
      _ = diagonalMeridian theta * w 1 / d := by rw [h1]
      _ = diagonalMeridian theta * (w 1 / d) := by ring

theorem eigenbasis_intertwining (U : SU2) (theta : ℝ) (u v : ℂ)
    (h0 : (U : CMatrix) 0 0 * u + (U : CMatrix) 0 1 * v = diagonalMeridian theta * u)
    (h1 : (U : CMatrix) 1 0 * u + (U : CMatrix) 1 1 * v = diagonalMeridian theta * v) :
    (U : CMatrix) * basisMatrix u v = basisMatrix u v * meridianMatrix theta := by
  have hb := matrix_bottom_entries U
  rw [hb.1, hb.2] at h1
  have hs0 := congrArg star h0
  have hs1 := congrArg star h1
  simp only [star_add, star_mul, star_neg, star_star] at hs0 hs1
  rw [matrix_shape U]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisMatrix, meridianMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals try simp only [starRingEnd_apply] at *
  · linear_combination h0
  · linear_combination -hs1
  · linear_combination h1
  · linear_combination hs0

/-- Every actual SU(2) matrix of the meridian trace admits an actual SU(2)
diagonalizing basis. Existence is proved from its singular characteristic
matrix and normalized eigenvector, not supplied as a hypothesis. -/
theorem exists_diagonalizer (U : SU2) (theta : ℝ)
    (htrace : (U : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    ∃ Q : SU2, Q⁻¹ * U * Q = meridian theta := by
  obtain ⟨u, v, hn, h0, h1⟩ := exists_normalized_eigenvector U theta htrace
  let Q := basis u v hn
  have hi := eigenbasis_intertwining U theta u v h0 h1
  refine ⟨Q, Subtype.ext ?_⟩
  change star (basisMatrix u v) * (U : CMatrix) * basisMatrix u v = meridianMatrix theta
  rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc]
  have hunit : star (basisMatrix u v) * basisMatrix u v = 1 := matrix_star_mul Q
  rw [hunit, one_mul]


lemma complex_mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℝ) := by
  apply Complex.ext
  · simp [Complex.normSq_apply, Complex.mul_re]
  · simp [Complex.normSq_apply, Complex.mul_im]
    ring

lemma normSq_real (r : ℝ) : Complex.normSq (r : ℂ) = r ^ 2 := by
  simp [Complex.normSq_apply]
  ring

/-- The two trace coordinates determine the diagonal entry once the first
meridian is already diagonal. -/
theorem diagonal_partner_coordinates (B : SU2) {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htrace : (B : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (hmixed : ((meridian theta * B⁻¹ : SU2) : CMatrix).trace = (y : ℂ)) :
    (B : CMatrix) 0 0 =
      (Real.cos theta : ℂ) + Complex.I * (coordinate theta y * Real.sin theta : ℝ) := by
  have hb := matrix_bottom_entries B
  have htr := congrArg Complex.re htrace
  rw [Matrix.trace_fin_two, hb.2] at htr
  simp [Complex.cos_ofReal_re] at htr
  have haRe : ((B : CMatrix) 0 0).re = Real.cos theta := by linarith
  have hm := congrArg Complex.re hmixed
  change (meridianMatrix theta * star (B : CMatrix)).trace.re = y at hm
  rw [Matrix.trace_fin_two] at hm
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hm
  simp [meridianMatrix, diagonalMeridian,
    hb.2, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] at hm
  rw [haRe] at hm
  have ht := coordinate_trace_identity (y := y) hzero hhalf
  have hz : (2 * Real.sin theta) *
      (((B : CMatrix) 0 0).im - coordinate theta y * Real.sin theta) = 0 := by
    nlinarith [haRe]
  have hs := sin_pos hzero hhalf
  have haIm : ((B : CMatrix) 0 0).im = coordinate theta y * Real.sin theta :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, haRe, haIm,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]

theorem diagonal_partner_offdiag_normSq (B : SU2) {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1)
    (htrace : (B : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (hmixed : ((meridian theta * B⁻¹ : SU2) : CMatrix).trace = (y : ℂ)) :
    Complex.normSq ((B : CMatrix) 0 1) = (radius theta y * Real.sin theta) ^ 2 := by
  have hn := matrix_first_row_normSq B
  have ha := diagonal_partner_coordinates B hzero hhalf htrace hmixed
  rw [ha] at hn
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im] at hn
  simp only [Complex.normSq_apply]
  nlinarith [partner_norm_identity hq]

lemma exists_unit_phase (b : ℂ) (rho : ℝ)
    (hrho : 0 < rho) (hbn : Complex.normSq b = rho ^ 2) :
    ∃ z : ℂ, z * star z = 1 ∧ b = (rho : ℂ) * z ^ 2 := by
  let w : ℂ := b / (rho : ℂ)
  let z : ℂ := Complex.sqrt w
  have hwsq : Complex.normSq w = 1 := by
    dsimp [w]
    rw [Complex.normSq_div, normSq_real, hbn]
    exact div_self (ne_of_gt (sq_pos_of_pos hrho))
  have hzs : z ^ 2 = w := by
    exact Complex.cpow_nat_inv_pow w (by norm_num : (2 : ℕ) ≠ 0)
  have hzn : Complex.normSq z = 1 := by
    have h := congrArg Complex.normSq hzs
    simp only [pow_two, Complex.normSq_mul] at h
    rw [hwsq] at h
    have hp := Complex.normSq_nonneg z
    nlinarith
  refine ⟨z, ?_, ?_⟩
  · rw [complex_mul_star, hzn]
    norm_num
  · rw [hzs]
    dsimp [w]
    have hrhoC : (rho : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hrho
    field_simp [hrhoC]

lemma phase_commutes (z : ℂ) (theta : ℝ) :
    basisMatrix z 0 * meridianMatrix theta =
      meridianMatrix theta * basisMatrix z 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisMatrix, meridianMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma phase_conjugates_partner (z a : ℂ) (rho : ℝ) (hz : z * star z = 1) :
    star (basisMatrix z 0) *
      !![a, (rho : ℂ) * z ^ 2; -star ((rho : ℂ) * z ^ 2), star a] *
        basisMatrix z 0 = !![a, (rho : ℂ); -(rho : ℂ), star a] := by
  have hzsq : z ^ 2 * (star z) ^ 2 = 1 := by
    calc
      _ = (z * star z) ^ 2 := by ring
      _ = 1 := by rw [hz]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisMatrix, Matrix.star_eq_conjTranspose,
      Matrix.mul_apply, Fin.sum_univ_two]
  all_goals try simp only [starRingEnd_apply] at *
  · linear_combination a * hz
  · linear_combination (rho : ℂ) * hzsq
  · linear_combination (rho : ℂ) * hzsq
  · linear_combination star a * hz

theorem exists_diagonal_partner_normal_form (B : SU2) {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1)
    (htrace : (B : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (hmixed : ((meridian theta * B⁻¹ : SU2) : CMatrix).trace = (y : ℂ)) :
    ∃ D : SU2, D⁻¹ * meridian theta * D = meridian theta ∧
      D⁻¹ * B * D = partner theta y hq := by
  let rho : ℝ := radius theta y * Real.sin theta
  have hrho : 0 < rho := mul_pos (radius_pos hq) (sin_pos hzero hhalf)
  have hbn := diagonal_partner_offdiag_normSq B hzero hhalf hq htrace hmixed
  obtain ⟨z, hz, hb⟩ := exists_unit_phase ((B : CMatrix) 0 1) rho hrho hbn
  have hzn : Complex.normSq z = 1 := by
    have h := congrArg Complex.re hz
    rw [complex_mul_star] at h
    simpa using h
  have hn : Complex.normSq z + Complex.normSq (0 : ℂ) = 1 := by simpa using hzn
  let D := basis z 0 hn
  have hc : D * meridian theta = meridian theta * D := by
    apply Subtype.ext
    exact phase_commutes z theta
  refine ⟨D, ?_, Subtype.ext ?_⟩
  · rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
  · change star (basisMatrix z 0) * (B : CMatrix) * basisMatrix z 0 =
      partnerMatrix theta y
    rw [matrix_shape B, hb]
    have ha := diagonal_partner_coordinates B hzero hhalf htrace hmixed
    rw [ha]
    rw [phase_conjugates_partner z _ rho hz]
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [partnerMatrix, rho, Complex.mul_re, Complex.mul_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im]


lemma trace_conjugate (Q U : SU2) :
    ((Q⁻¹ * U * Q : SU2) : CMatrix).trace = (U : CMatrix).trace := by
  change (star (Q : CMatrix) * (U : CMatrix) * (Q : CMatrix)).trace = (U : CMatrix).trace
  rw [Matrix.trace_mul_cycle, matrix_mul_star, one_mul]

lemma conjugate_mul_inv (Q A B : SU2) :
    (Q⁻¹ * A * Q) * (Q⁻¹ * B * Q)⁻¹ = Q⁻¹ * (A * B⁻¹) * Q := by
  simp [mul_assoc]

/-- Actual all-pairs normal form on the strict physical strip. The conjugating
matrix is an element of SU(2), constructed from a normalized eigenvector and
an actual unit square-root phase. There is no assumed diagonalizer. -/
theorem exists_pair_normal_form (A B : SU2) {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hlower : 4 * Real.cos theta ^ 2 - 2 < y) (hupper : y < 2)
    (htraceA : (A : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (htraceB : (B : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (hmixed : ((A * B⁻¹ : SU2) : CMatrix).trace = (y : ℂ)) :
    ∃ Q : SU2, Q⁻¹ * A * Q = meridian theta ∧
      Q⁻¹ * B * Q =
        partner theta y (coordinate_abs_lt_one hzero hhalf hlower hupper) := by
  let hq := coordinate_abs_lt_one hzero hhalf hlower hupper
  obtain ⟨Q, hQ⟩ := exists_diagonalizer A theta htraceA
  let B' : SU2 := Q⁻¹ * B * Q
  have htr : (B' : CMatrix).trace = (2 * Real.cos theta : ℝ) := by
    change ((Q⁻¹ * B * Q : SU2) : CMatrix).trace = _
    rw [trace_conjugate, htraceB]
  have hmix : ((meridian theta * B'⁻¹ : SU2) : CMatrix).trace = (y : ℂ) := by
    rw [← hQ]
    change (((Q⁻¹ * A * Q) * (Q⁻¹ * B * Q)⁻¹ : SU2) : CMatrix).trace = _
    rw [conjugate_mul_inv, trace_conjugate]
    exact hmixed
  obtain ⟨D, hDA, hDB⟩ := exists_diagonal_partner_normal_form B' hzero hhalf hq htr hmix
  refine ⟨Q * D, ?_, ?_⟩
  · calc
      _ = D⁻¹ * (Q⁻¹ * A * Q) * D := by simp [mul_assoc]
      _ = D⁻¹ * meridian theta * D := by rw [hQ]
      _ = meridian theta := hDA
  · calc
      _ = D⁻¹ * (Q⁻¹ * B * Q) * D := by simp [mul_assoc]
      _ = partner theta y hq := hDB

end KnotHolonomy.Family.SU2NormalForm






