import KnotHolonomy.Family.SU2NormalForm
import Mathlib.Tactic

/-!
# The actual SU(2) physical strip

Equal meridian traces and noncommutation force the mixed trace to be real and
to lie in the strict physical strip. Boundary equality is equivalent to
commutation. Combined with SU2NormalForm, the pair classification requires no
external physical-strip assumption.
-/

noncomputable section
namespace KnotHolonomy.Family.SU2PhysicalStrip
open SU2Characters SU2NormalForm Matrix

def mixedTraceReal (A B : SU2) : ℝ := ((A * B⁻¹ : SU2) : CMatrix).trace.re

theorem matrix_trace_real (U : SU2) :
    (U : CMatrix).trace = ((U : CMatrix).trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · have hb := matrix_bottom_entries U
    simp [Matrix.trace_fin_two, hb.2]

theorem mixed_trace_real (A B : SU2) :
    ((A * B⁻¹ : SU2) : CMatrix).trace = (mixedTraceReal A B : ℂ) :=
  matrix_trace_real (A * B⁻¹)

theorem diagonal_offdiag_norm_identity (B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htrace : (B : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    Complex.normSq ((B : CMatrix) 0 1) =
      (1 - coordinate theta (mixedTraceReal (meridian theta) B) ^ 2) *
        Real.sin theta ^ 2 := by
  have ha := diagonal_partner_coordinates B hzero hhalf htrace
    (mixed_trace_real (meridian theta) B)
  have hn := matrix_first_row_normSq B
  rw [ha] at hn
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im] at hn
  simp only [Complex.normSq_apply]
  nlinarith [Real.sin_sq_add_cos_sq theta]

theorem diagonal_coordinate_abs_le_one (B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htrace : (B : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    |coordinate theta (mixedTraceReal (meridian theta) B)| ≤ 1 := by
  have hn := diagonal_offdiag_norm_identity B hzero hhalf htrace
  have hb := Complex.normSq_nonneg ((B : CMatrix) 0 1)
  have hs := sq_pos_of_pos (sin_pos hzero hhalf)
  have hq : coordinate theta (mixedTraceReal (meridian theta) B) ^ 2 ≤ 1 := by
    by_contra h
    have hneg : 1 - coordinate theta (mixedTraceReal (meridian theta) B) ^ 2 < 0 := by
      linarith
    have hp := mul_neg_of_neg_of_pos hneg hs
    linarith
  exact (sq_le_one_iff_abs_le_one _).mp hq

theorem diagonal_coordinate_abs_eq_one_iff_offdiag_zero (B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htrace : (B : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    |coordinate theta (mixedTraceReal (meridian theta) B)| = 1 ↔
      (B : CMatrix) 0 1 = 0 := by
  have hn := diagonal_offdiag_norm_identity B hzero hhalf htrace
  have hs := sq_pos_of_pos (sin_pos hzero hhalf)
  constructor
  · intro hq
    have hqsq : coordinate theta (mixedTraceReal (meridian theta) B) ^ 2 = 1 := by
      nlinarith [sq_abs (coordinate theta (mixedTraceReal (meridian theta) B))]
    apply Complex.normSq_eq_zero.mp
    rw [hn, hqsq]
    ring
  · intro hb
    have hprod : (1 - coordinate theta (mixedTraceReal (meridian theta) B) ^ 2) *
        Real.sin theta ^ 2 = 0 := by
      rw [← hn, hb]
      simp
    have hq := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hs)
    nlinarith [abs_nonneg (coordinate theta (mixedTraceReal (meridian theta) B)),
      sq_abs (coordinate theta (mixedTraceReal (meridian theta) B))]

theorem meridian_commutes_iff_offdiag_zero (B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2) :
    meridian theta * B = B * meridian theta ↔ (B : CMatrix) 0 1 = 0 := by
  constructor
  · intro h
    have hmat := congrArg (fun U : SU2 => (U : CMatrix)) h
    have h01 := congrArg (fun P : CMatrix => P 0 1) hmat
    change (meridianMatrix theta * (B : CMatrix)) 0 1 =
      ((B : CMatrix) * meridianMatrix theta) 0 1 at h01
    simp [meridianMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h01
    simp only [starRingEnd_apply] at h01
    have hprod : (diagonalMeridian theta - star (diagonalMeridian theta)) *
        (B : CMatrix) 0 1 = 0 := by
      linear_combination h01
    have hdiff : diagonalMeridian theta - star (diagonalMeridian theta) ≠ 0 := by
      intro hd
      have hi := congrArg Complex.im hd
      simp [diagonalMeridian, Complex.mul_im,
        Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im] at hi
      linarith [sin_pos hzero hhalf]
    exact (mul_eq_zero.mp hprod).resolve_left hdiff
  · intro hb
    apply Subtype.ext
    change meridianMatrix theta * (B : CMatrix) =
      (B : CMatrix) * meridianMatrix theta
    rw [matrix_shape B, hb]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [meridianMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem diagonal_coordinate_abs_eq_one_iff_commuting (B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htrace : (B : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    |coordinate theta (mixedTraceReal (meridian theta) B)| = 1 ↔
      meridian theta * B = B * meridian theta := by
  rw [diagonal_coordinate_abs_eq_one_iff_offdiag_zero B hzero hhalf htrace,
    meridian_commutes_iff_offdiag_zero B hzero hhalf]

lemma coordinate_endpoints_iff {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2) :
    (coordinate theta y = -1 ↔ y = 4 * Real.cos theta ^ 2 - 2) ∧
      (coordinate theta y = 1 ↔ y = 2) := by
  have hd := ne_of_gt (coordinate_denominator_pos hzero hhalf)
  constructor
  · unfold coordinate
    rw [div_eq_iff hd]
    constructor <;> intro h <;> nlinarith
  · unfold coordinate
    rw [div_eq_iff hd]
    constructor <;> intro h <;> nlinarith

lemma abs_eq_one_iff_signed (q : ℝ) : |q| = 1 ↔ q = -1 ∨ q = 1 := by
  constructor
  · intro h
    by_cases hq : 0 ≤ q
    · right
      simpa [abs_of_nonneg hq] using h
    · left
      rw [abs_of_neg (lt_of_not_ge hq)] at h
      linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

theorem diagonal_endpoint_iff_commuting (B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htrace : (B : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    (mixedTraceReal (meridian theta) B = 4 * Real.cos theta ^ 2 - 2 ∨
      mixedTraceReal (meridian theta) B = 2) ↔
      meridian theta * B = B * meridian theta := by
  have he := coordinate_endpoints_iff (y := mixedTraceReal (meridian theta) B) hzero hhalf
  rw [← diagonal_coordinate_abs_eq_one_iff_commuting B hzero hhalf htrace,
    abs_eq_one_iff_signed, he.1, he.2]

lemma physical_strip_of_coordinate_abs_lt_one {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| < 1) :
    4 * Real.cos theta ^ 2 - 2 < y ∧ y < 2 := by
  have hd := coordinate_denominator_pos hzero hhalf
  have hb := abs_lt.mp hq
  unfold coordinate at hb
  have hlo := (lt_div_iff₀ hd).mp hb.1
  have hhi := (div_lt_iff₀ hd).mp hb.2
  constructor <;> linarith

lemma physical_strip_of_coordinate_abs_le_one {theta y : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (hq : |coordinate theta y| ≤ 1) :
    4 * Real.cos theta ^ 2 - 2 ≤ y ∧ y ≤ 2 := by
  have hd := coordinate_denominator_pos hzero hhalf
  have hb := abs_le.mp hq
  unfold coordinate at hb
  have hlo := (le_div_iff₀ hd).mp hb.1
  have hhi := (div_le_iff₀ hd).mp hb.2
  constructor <;> linarith

lemma commuting_conjugate_iff (Q A B : SU2) :
    (Q⁻¹ * A * Q) * (Q⁻¹ * B * Q) =
      (Q⁻¹ * B * Q) * (Q⁻¹ * A * Q) ↔ A * B = B * A := by
  constructor
  · intro h
    have hh := congrArg (fun U : SU2 => Q * U * Q⁻¹) h
    simpa [mul_assoc] using hh
  · intro h
    calc
      _ = Q⁻¹ * (A * B) * Q := by simp [mul_assoc]
      _ = Q⁻¹ * (B * A) * Q := by rw [h]
      _ = _ := by simp [mul_assoc]

lemma mixedTraceReal_conjugate (Q A B : SU2) :
    mixedTraceReal (Q⁻¹ * A * Q) (Q⁻¹ * B * Q) = mixedTraceReal A B := by
  unfold mixedTraceReal
  rw [conjugate_mul_inv, trace_conjugate]

theorem equal_trace_closed_physical_strip (A B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htraceA : (A : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (htraceB : (B : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    4 * Real.cos theta ^ 2 - 2 ≤ mixedTraceReal A B ∧ mixedTraceReal A B ≤ 2 := by
  obtain ⟨Q, hQ⟩ := exists_diagonalizer A theta htraceA
  let B' : SU2 := Q⁻¹ * B * Q
  have htr : (B' : CMatrix).trace = (2 * Real.cos theta : ℝ) := by
    change ((Q⁻¹ * B * Q : SU2) : CMatrix).trace = _
    rw [trace_conjugate, htraceB]
  have hy : mixedTraceReal (meridian theta) B' = mixedTraceReal A B := by
    rw [← hQ]
    exact mixedTraceReal_conjugate Q A B
  have hq := diagonal_coordinate_abs_le_one B' hzero hhalf htr
  rw [hy] at hq
  exact physical_strip_of_coordinate_abs_le_one hzero hhalf hq

theorem equal_trace_endpoint_iff_commuting (A B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htraceA : (A : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (htraceB : (B : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    (mixedTraceReal A B = 4 * Real.cos theta ^ 2 - 2 ∨ mixedTraceReal A B = 2) ↔
      A * B = B * A := by
  obtain ⟨Q, hQ⟩ := exists_diagonalizer A theta htraceA
  let B' : SU2 := Q⁻¹ * B * Q
  have htr : (B' : CMatrix).trace = (2 * Real.cos theta : ℝ) := by
    change ((Q⁻¹ * B * Q : SU2) : CMatrix).trace = _
    rw [trace_conjugate, htraceB]
  have hy : mixedTraceReal (meridian theta) B' = mixedTraceReal A B := by
    rw [← hQ]
    exact mixedTraceReal_conjugate Q A B
  have he := diagonal_endpoint_iff_commuting B' hzero hhalf htr
  rw [hy, ← hQ] at he
  exact he.trans (commuting_conjugate_iff Q A B)

theorem noncommuting_physical_strip (A B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htraceA : (A : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (htraceB : (B : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (hnon : A * B ≠ B * A) :
    ((A * B⁻¹ : SU2) : CMatrix).trace = (mixedTraceReal A B : ℂ) ∧
      4 * Real.cos theta ^ 2 - 2 < mixedTraceReal A B ∧ mixedTraceReal A B < 2 := by
  have hb := equal_trace_closed_physical_strip A B hzero hhalf htraceA htraceB
  have he := equal_trace_endpoint_iff_commuting A B hzero hhalf htraceA htraceB
  have hneq : ¬(mixedTraceReal A B = 4 * Real.cos theta ^ 2 - 2 ∨
      mixedTraceReal A B = 2) := fun h => hnon (he.mp h)
  refine ⟨mixed_trace_real A B, ?_, ?_⟩ <;> rcases hb with ⟨hlo, hhi⟩
  · by_contra h
    have hEq : mixedTraceReal A B = 4 * Real.cos theta ^ 2 - 2 := by linarith
    exact hneq (Or.inl hEq)
  · by_contra h
    have hEq : mixedTraceReal A B = 2 := by linarith
    exact hneq (Or.inr hEq)

/-- All noncommuting actual SU(2) pairs with the specified equal meridian
trace admit the canonical normal form, with no physical-strip input. -/
theorem exists_noncommuting_pair_normal_form (A B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htraceA : (A : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (htraceB : (B : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (hnon : A * B ≠ B * A) :
    ∃ hq : |coordinate theta (mixedTraceReal A B)| < 1,
      ∃ Q : SU2, Q⁻¹ * A * Q = meridian theta ∧
        Q⁻¹ * B * Q = partner theta (mixedTraceReal A B) hq := by
  obtain ⟨hmix, hlo, hhi⟩ := noncommuting_physical_strip A B hzero hhalf htraceA htraceB hnon
  let hq := coordinate_abs_lt_one hzero hhalf hlo hhi
  refine ⟨hq, ?_⟩
  exact exists_pair_normal_form A B hzero hhalf hlo hhi htraceA htraceB hmix


theorem equal_trace_coordinate_abs_le_one (A B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htraceA : (A : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (htraceB : (B : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    |coordinate theta (mixedTraceReal A B)| ≤ 1 := by
  obtain ⟨Q, hQ⟩ := exists_diagonalizer A theta htraceA
  let B' : SU2 := Q⁻¹ * B * Q
  have htr : (B' : CMatrix).trace = (2 * Real.cos theta : ℝ) := by
    change ((Q⁻¹ * B * Q : SU2) : CMatrix).trace = _
    rw [trace_conjugate, htraceB]
  have hy : mixedTraceReal (meridian theta) B' = mixedTraceReal A B := by
    rw [← hQ]
    exact mixedTraceReal_conjugate Q A B
  have hq := diagonal_coordinate_abs_le_one B' hzero hhalf htr
  rwa [hy] at hq

theorem equal_trace_coordinate_abs_eq_one_iff_commuting (A B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htraceA : (A : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (htraceB : (B : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    |coordinate theta (mixedTraceReal A B)| = 1 ↔ A * B = B * A := by
  have he := coordinate_endpoints_iff (y := mixedTraceReal A B) hzero hhalf
  rw [abs_eq_one_iff_signed, he.1, he.2]
  exact equal_trace_endpoint_iff_commuting A B hzero hhalf htraceA htraceB

theorem equal_trace_strict_physical_strip_iff_noncommuting (A B : SU2) {theta : ℝ}
    (hzero : 0 < theta) (hhalf : theta ≤ Real.pi / 2)
    (htraceA : (A : CMatrix).trace = (2 * Real.cos theta : ℝ))
    (htraceB : (B : CMatrix).trace = (2 * Real.cos theta : ℝ)) :
    (4 * Real.cos theta ^ 2 - 2 < mixedTraceReal A B ∧ mixedTraceReal A B < 2) ↔
      A * B ≠ B * A := by
  constructor
  · intro hs hc
    have he := (equal_trace_endpoint_iff_commuting A B hzero hhalf htraceA htraceB).mpr hc
    rcases he with h | h
    · linarith [hs.1]
    · linarith [hs.2]
  · intro hn
    exact (noncommuting_physical_strip A B hzero hhalf htraceA htraceB hn).2

end KnotHolonomy.Family.SU2PhysicalStrip


