import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Elementary lemmas for the original task03.06 LT calculation.  These lemmas
do not redefine the actual Gauss form or its signature.  The attachment to
that form is in `FullRealLTProof`.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace KnotHolonomy.ProofPlan.W03_06.FullRealLTAlgebra

/-- Both real Hermitian eigenvalues are negative when the trace is negative
and the determinant positive.  No selected eigenvalue ordering is needed. -/
theorem eigenvalues_neg_of_trace_neg_det_pos
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (htrace : A.trace.re < 0) (hdet : 0 < A.det.re) :
    ∀ i, hA.eigenvalues i < 0 := by
  have hsum : hA.eigenvalues 0 + hA.eigenvalues 1 < 0 := by
    simpa [hA.trace_eq_sum_eigenvalues, Fin.sum_univ_two] using htrace
  have hprod : 0 < hA.eigenvalues 0 * hA.eigenvalues 1 := by
    simpa [hA.det_eq_prod_eigenvalues, Fin.prod_univ_two] using hdet
  have hneg : hA.eigenvalues 0 < 0 ∧ hA.eigenvalues 1 < 0 := by
    rcases mul_pos_iff.mp hprod with hpos | hneg
    · linarith [hpos.1, hpos.2]
    · exact hneg
  intro i
  fin_cases i
  · exact hneg.1
  · exact hneg.2

/-- The actual count of positive minus negative Hermitian eigenvalues is -2. -/
theorem inertia_eq_neg_two_of_trace_neg_det_pos
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (htrace : A.trace.re < 0) (hdet : 0 < A.det.re) :
    ((Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card : ℤ) -
      ((Finset.univ.filter (fun i => hA.eigenvalues i < 0)).card : ℤ) = -2 := by
  classical
  have hneg := eigenvalues_neg_of_trace_neg_det_pos hA htrace hdet
  have hp : Finset.univ.filter (fun i => 0 < hA.eigenvalues i) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro i _
    exact not_lt_of_ge (hneg i).le
  have hn : Finset.univ.filter (fun i => hA.eigenvalues i < 0) = Finset.univ := by
    exact Finset.filter_eq_self.mpr (fun i _ => hneg i)
  simp [hp, hn]

/-- Strict sine inequality on the entire real interval above birth, with
the literal upper endpoint included.  There is no rationality hypothesis. -/
theorem full_real_sine_inequality (m omega : ℝ) (hm : 2 ≤ m)
    (hl : Real.arcsin (1 / (2 * m)) / (2 * Real.pi) < omega)
    (hu : omega ≤ 3 / (10 * Real.pi * m)) :
    1 < 2 * m * Real.sin (2 * Real.pi * omega) := by
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < Real.arcsin (1 / (2 * m)) :=
    Real.arcsin_pos.mpr (by positivity)
  have homega0 : 0 < omega :=
    lt_trans (div_pos ha0 (by positivity)) hl
  have htop : 3 / (10 * Real.pi * m) < 1 / 4 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hpi := Real.two_le_pi
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ m - 2 by linarith)]
  have homega4 : omega < 1 / 4 := lt_of_le_of_lt hu htop
  have ht0 : 0 < 2 * Real.pi * omega := by positivity
  have htpi : 2 * Real.pi * omega < Real.pi / 2 := by
    nlinarith [mul_lt_mul_of_pos_left homega4 (show 0 < 2 * Real.pi by positivity)]
  have hangle : Real.arcsin (1 / (2 * m)) < 2 * Real.pi * omega := by
    have h := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hl
    nlinarith
  have hs := Real.strictMonoOn_sin
    (show Real.arcsin (1 / (2 * m)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], (hangle.trans htpi).le⟩)
    (show 2 * Real.pi * omega ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], htpi.le⟩) hangle
  have hxlow : -1 ≤ 1 / (2 * m) :=
    le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
  have hxhigh : 1 / (2 * m) ≤ 1 := by
    apply (div_le_iff₀ (show 0 < 2 * m by positivity)).mpr
    linarith
  rw [Real.sin_arcsin hxlow hxhigh] at hs
  have h := (div_lt_iff₀ (show 0 < 2 * m by positivity)).mp hs
  nlinarith

/-- Trace and determinant of the literal four-entry Hermitian form. -/
theorem four_entry_trace_det (m : ℝ) (z : ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h00 : A 0 0 = -(m : ℂ) * (2 - z - star z))
    (h01 : A 0 1 = star z - 1)
    (h10 : A 1 0 = z - 1)
    (h11 : A 1 1 = -(m : ℂ) * (2 - z - star z))
    (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    A.trace.re = -2 * m * (2 - 2 * z.re) ∧
      A.det.re = (2 - 2 * z.re) * (m ^ 2 * (2 - 2 * z.re) - 1) := by
  constructor
  · simp [Matrix.trace, Fin.sum_univ_two, h00, h11, Complex.mul_re]
    <;> ring
  · simp [Matrix.det_fin_two, h00, h01, h10, h11, Complex.mul_re,
      Complex.mul_im]
    <;> nlinarith [hz]

/-- The chord length uses the original exp(4*pi*i*omega), so its half-angle
is 2*pi*omega. -/
theorem spectral_chord (omega : ℝ) :
    2 - 2 * (Complex.exp ((4 * Real.pi * omega : ℝ) * Complex.I)).re =
      4 * Real.sin (2 * Real.pi * omega) ^ 2 := by
  simp only [Complex.exp_ofReal_mul_I_re]
  rw [show 4 * Real.pi * omega = 2 * (2 * Real.pi * omega) by ring,
    Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * omega)]

/-- The real-interval inertia calculation for the four literal entries.
The original Gauss supplier, not an extra assumption about eigenvalues,
will provide these four entries in `FullRealLTProof`. -/
theorem four_entry_inertia_at_real_frequency (m omega : ℝ) (hm : 2 ≤ m)
    (hl : Real.arcsin (1 / (2 * m)) / (2 * Real.pi) < omega)
    (hu : omega ≤ 3 / (10 * Real.pi * m))
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian)
    (h00 : A 0 0 = -(m : ℂ) *
      (2 - Complex.exp ((4 * Real.pi * omega : ℝ) * Complex.I) -
        star (Complex.exp ((4 * Real.pi * omega : ℝ) * Complex.I))))
    (h01 : A 0 1 = star (Complex.exp ((4 * Real.pi * omega : ℝ) * Complex.I)) - 1)
    (h10 : A 1 0 = Complex.exp ((4 * Real.pi * omega : ℝ) * Complex.I) - 1)
    (h11 : A 1 1 = -(m : ℂ) *
      (2 - Complex.exp ((4 * Real.pi * omega : ℝ) * Complex.I) -
        star (Complex.exp ((4 * Real.pi * omega : ℝ) * Complex.I)))) :
    ((Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card : ℤ) -
      ((Finset.univ.filter (fun i => hA.eigenvalues i < 0)).card : ℤ) = -2 := by
  have hz :
      (Complex.exp ((4 * Real.pi * omega : ℝ) * Complex.I)).re ^ 2 +
        (Complex.exp ((4 * Real.pi * omega : ℝ) * Complex.I)).im ^ 2 = 1 := by
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq (4 * Real.pi * omega)]
  obtain ⟨htrace, hdet⟩ := four_entry_trace_det m _ A h00 h01 h10 h11 hz
  rw [spectral_chord] at htrace hdet
  have hm0 : 0 < m := by linarith
  have hs := full_real_sine_inequality m omega hm hl hu
  have hs0 : 0 < Real.sin (2 * Real.pi * omega) := by
    by_contra hn
    have hp := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2 * m by positivity) (le_of_not_gt hn)
    linarith
  have hchord : 0 < 4 * Real.sin (2 * Real.pi * omega) ^ 2 := by positivity
  have hfactor : 0 < m ^ 2 * (4 * Real.sin (2 * Real.pi * omega) ^ 2) - 1 := by
    nlinarith [sq_nonneg (2 * m * Real.sin (2 * Real.pi * omega) - 1)]
  apply inertia_eq_neg_two_of_trace_neg_det_pos hA
  · rw [htrace]
    have hp := mul_pos (mul_pos (show 0 < (2 : ℝ) by norm_num) hm0) hchord
    nlinarith
  · rw [hdet]
    exact mul_pos hchord hfactor

end KnotHolonomy.ProofPlan.W03_06.FullRealLTAlgebra
