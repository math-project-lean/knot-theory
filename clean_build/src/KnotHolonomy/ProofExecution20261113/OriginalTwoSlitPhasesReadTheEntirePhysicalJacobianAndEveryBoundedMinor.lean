import KnotHolonomy.ProofExecution20261113.OriginalHopfAngleMatrixHasItsActualDeterminantAndUniformAdjugateControl
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Pi

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000
open scoped Matrix ComplexConjugate
open KnotHolonomy.ProofExecution20261113.OriginalHopfAngleMatrixHasItsActualDeterminantAndUniformAdjugateControl
set_option maxHeartbeats 27900000
set_option maxRecDepth 15600

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoSlitPhasesReadTheEntirePhysicalJacobianAndEveryBoundedMinor

private theorem slit_phase {f : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hs : f x ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun y => Complex.arg (f y)) x ∧
      ∀ v, fderiv ℝ (fun y => Complex.arg (f y)) x v =
        (fderiv ℝ f x v / f x).im := by
  have hlog : ContDiffAt ℝ ∞ Complex.log (f x) :=
    (Complex.contDiffAt_log hs).restrict_scalars ℝ
  have he : (fun y => Complex.arg (f y)) = Complex.imCLM ∘ (Complex.log ∘ f) := by
    funext y
    exact (Complex.log_im _).symm
  rw [he]
  refine ⟨Complex.imCLM.contDiff.contDiffAt.comp x (hlog.comp x hf), ?_⟩
  intro v
  have hd := (Complex.hasStrictFDerivAt_log_real hs).hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt
  rw [(Complex.imCLM.hasFDerivAt.comp x hd).fderiv, div_eq_inv_mul]
  rfl

private theorem radial_deriv {a : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (ha : ContDiffAt ℝ ∞ a x) (v : Fin 3 → ℝ) :
    fderiv ℝ (fun y => Complex.normSq (a y)) x v =
      2 * (fderiv ℝ a x v * conj (a x)).re := by
  simp_rw [← Complex.sq_norm]
  rw [(ha.differentiableAt (by simp)).hasFDerivAt.norm_sq.fderiv]
  rw [two_smul, two_mul]
  rfl

private theorem frequency_quotient (ν : ℕ) (hν : 0 < ν)
    (b u db du η r w a : ℂ) (s : ℝ)
    (hne : η * u * b ^ ν ≠ 0) (hb : b ≠ 0)
    (hd : db + 2 * r * b = -Complex.I * (s : ℂ) * b - w * star a)
    (hu : du = 2 * (ν : ℂ) * r * u) :
    (η * u * ((ν • b ^ (ν - 1)) * db) + b ^ ν * (η * du)) / (η * u * b ^ ν) =
      (ν : ℂ) * (-Complex.I * (s : ℂ) - w * star a / b) := by
  have hp : b ^ (ν - 1) = b ^ ν / b := by
    rw [eq_div_iff hb, ← pow_succ, Nat.sub_add_cancel hν]
  rw [div_eq_iff hne, hu, eq_sub_of_add_eq hd, nsmul_eq_mul, hp]
  field_simp
  ring

theorem the_true_two_slit_phases_have_the_frequency_scaled_physical_determinant_and_all_their_minors_are_controlled_on_interior_strips :
  let E := Fin 3 → ℝ
    ∀ (ν : ℕ) (δ : ℝ), 0 < ν → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a b h : E → ℂ) (κ η : ℂ) (x : E),
      ContDiffAt ℝ ∞ a x → ContDiffAt ℝ ∞ b x → ContDiffAt ℝ ∞ h x →
      Complex.normSq (a x) + Complex.normSq (b x) = 1 →
      κ * a x ∈ Complex.slitPlane → η * h x * b x ^ ν ∈ Complex.slitPlane →
      let F : E → E := fun y =>
        ![Complex.normSq (a y), Complex.arg (κ * a y), Complex.arg (η * h y * b y ^ ν)]
      ContDiffAt ℝ ∞ F x ∧
      ∀ (e : Fin 3 → E) (s : Fin 3 → ℝ) (w r : Fin 3 → ℂ),
        (∀ j, fderiv ℝ a x (e j) =
            -Complex.I * (s j : ℂ) * a x + w j * star (b x)) →
        (∀ j, fderiv ℝ b x (e j) + 2 * r j * b x =
            -Complex.I * (s j : ℂ) * b x - w j * star (a x)) →
        (∀ j, fderiv ℝ h x (e j) = 2 * (ν : ℂ) * r j * h x) →
        let P := Matrix.of fun (i j : Fin 3) => ![s j, (w j).re, (w j).im] i
        let A := Matrix.of fun (i j : Fin 3) => fderiv ℝ F x (e j) i
        A.det = -2 * (ν : ℝ) * P.det ∧
        (δ ≤ Complex.normSq (a x) → Complex.normSq (a x) ≤ 1 - δ →
          ∀ B : ℝ, 0 ≤ B → (∀ i j, |P.adjugate i j| ≤ B) →
          ∀ i j, |A.adjugate i j| ≤ C * B) := by
  intro E ν δ hν hδ
  let L := fun (t : ℝ) (z : ℂ) =>
    (!![0, 2 * z.re, 2 * z.im;
        -1, -z.im / t, z.re / t;
        -(ν : ℝ), (ν : ℝ) * z.im / (1 - t), -(ν : ℝ) * z.re / (1 - t)] :
      Matrix (Fin 3) (Fin 3) ℝ)
  obtain ⟨hdet, hstrip⟩ :=
    the_actual_frequency_scaled_hopf_matrix_has_negative_twice_the_cover_determinant_and_uniform_minor_control_on_each_interior_strip ν
  obtain ⟨C, hC, hbound⟩ := hstrip δ hδ
  refine ⟨C, hC, ?_⟩
  intro a b h κ η x ha hb hh hsum hsa hsb F
  have hna := Complex.slitPlane_ne_zero hsa
  have hnb := Complex.slitPlane_ne_zero hsb
  have ha₀ : a x ≠ 0 := right_ne_zero_of_mul hna
  have hb₀ : b x ≠ 0 := (pow_ne_zero_iff hν.ne').mp (right_ne_zero_of_mul hnb)
  have ht := Complex.normSq_pos.mpr ha₀
  have hu := Complex.normSq_pos.mpr hb₀
  have ht₁ : Complex.normSq (a x) < 1 := by linarith
  have heq : Complex.normSq (b x) = 1 - Complex.normSq (a x) := by linarith
  have hz : Complex.normSq (a x * b x) =
      Complex.normSq (a x) * (1 - Complex.normSq (a x)) := by
    rw [Complex.normSq_mul, heq]
  obtain ⟨h₁, d₁⟩ := slit_phase ((contDiffAt_const (c := κ)).mul ha) hsa
  obtain ⟨h₂, d₂⟩ :=
    slit_phase (((contDiffAt_const (c := η)).mul hh).mul (hb.pow ν)) hsb
  have hF : ContDiffAt ℝ ∞ F x := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · change ContDiffAt ℝ ∞ (fun y => Complex.normSq (a y)) x
      simp_rw [← Complex.sq_norm]
      exact ha.norm_sq ℝ
    · exact h₁
    · exact h₂
  refine ⟨hF, ?_⟩
  intro e s w r da db dh P A
  have hcoord (i j : Fin 3) : A i j = fderiv ℝ (fun y => F y i) x (e j) := by
    rw [fderiv_apply (hF.differentiableAt (by simp)) i]
    rfl
  have ha' := ha.differentiableAt (by simp)
  have hb' := hb.differentiableAt (by simp)
  have hh' := hh.differentiableAt (by simp)
  have hpow : DifferentiableAt ℝ (fun y => b y ^ ν) x := hb'.pow ν
  have hA : A = L (Complex.normSq (a x)) (a x * b x) * P := by
    ext i j
    rw [hcoord, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i
    · change fderiv ℝ (fun y => Complex.normSq (a y)) x (e j) =
        0 * s j + 2 * (a x * b x).re * (w j).re + 2 * (a x * b x).im * (w j).im
      rw [radial_deriv ha, da j]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    · change fderiv ℝ (fun y => Complex.arg (κ * a y)) x (e j) =
        -1 * s j + -(a x * b x).im / Complex.normSq (a x) * (w j).re +
          (a x * b x).re / Complex.normSq (a x) * (w j).im
      rw [d₁, fderiv_const_mul ha', smul_apply, smul_eq_mul,
        mul_div_mul_left _ _ (left_ne_zero_of_mul hna), da j, add_div,
        mul_div_cancel_right₀ _ ha₀]
      simp [Complex.div_im, Complex.mul_re, Complex.mul_im]
      ring
    · change fderiv ℝ (fun y => Complex.arg (η * h y * b y ^ ν)) x (e j) =
        -(ν : ℝ) * s j +
          (ν : ℝ) * (a x * b x).im / (1 - Complex.normSq (a x)) * (w j).re +
          -(ν : ℝ) * (a x * b x).re / (1 - Complex.normSq (a x)) * (w j).im
      rw [d₂, fderiv_fun_mul (hh'.const_mul η) hpow,
        fderiv_const_mul hh', fderiv_fun_pow ν hb']
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [frequency_quotient ν hν (b x) (h x) _ _ η (r j) (w j) (a x) (s j)
        hnb hb₀ (db j) (dh j), ← heq]
      simp [Complex.div_im, Complex.mul_re, Complex.mul_im]
      ring
  rw [hA]
  constructor
  · rw [Matrix.det_mul]
    exact congrArg (fun d : ℝ => d * P.det) (hdet _ _ ht ht₁ hz)
  · intro hl hr
    exact hbound _ _ hl hr hz P

end KnotHolonomy.ProofExecution20261113.OriginalTwoSlitPhasesReadTheEntirePhysicalJacobianAndEveryBoundedMinor
