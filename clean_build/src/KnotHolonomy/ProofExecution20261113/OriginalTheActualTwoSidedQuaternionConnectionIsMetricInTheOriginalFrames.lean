import KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.ProofExecution20261113
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

private def ordered (q : Quaternion ℝ) : Matrix2 :=
  let z : ℂ := (q.re : ℂ) + (q.imI : ℂ) * Complex.I
  let w : ℂ := (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I
  !![z, w; -star w, star z]

private def asMatrix : Quaternion ℝ →ₗ[ℝ] Matrix2 where
  toFun := ordered
  map_add' q r := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [ordered, Complex.mul_re, Complex.mul_im] <;> ring
  map_smul' s q := by
    change ordered (s • q) = s • ordered q
    ext i j : 1
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [ordered, Complex.real_smul, Complex.mul_re, Complex.mul_im, smul_eq_mul]

private def fromMatrix : Matrix2 →ₗ[ℝ] Quaternion ℝ where
  toFun A := ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩
  map_add' A B := by apply Quaternion.ext <;> rfl
  map_smul' s A := by
    apply Quaternion.ext
    · exact Complex.smul_re s (A 0 0)
    · exact Complex.smul_im s (A 0 0)
    · exact Complex.smul_re s (A 0 1)
    · exact Complex.smul_im s (A 0 1)

private theorem skew_left (b q r : Quaternion ℝ) (hb : b.re = 0) :
    ⟪b * q, r⟫_ℝ + ⟪q, b * r⟫_ℝ = 0 := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, hb]
  ring

private theorem skew_right (a q r : Quaternion ℝ) (ha : a.re = 0) :
    ⟪q * a, r⟫_ℝ + ⟪q, r * a⟫_ℝ = 0 := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, ha]
  ring

private theorem metric (b a : Quaternion ℝ) (hb : b.re = 0) (ha : a.re = 0)
    (q r h k : Quaternion ℝ) :
    ⟪h + b * q - q * a, r⟫_ℝ + ⟪q, k + b * r - r * a⟫_ℝ =
      ⟪h, r⟫_ℝ + ⟪q, k⟫_ℝ := by
  rw [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right]
  linarith only [skew_left b q r hb, skew_right a q r ha]

private theorem radial (b a : Quaternion ℝ) (hb : b.re = 0) (ha : a.re = 0)
    (q h : Quaternion ℝ) :
    ⟪q, h + b * q - q * a⟫_ℝ = ⟪q, h⟫_ℝ := by
  have e := metric b a hb ha q q h h
  rw [real_inner_comm q (h + b * q - q * a), real_inner_comm q h] at e
  linarith only [e]

private theorem unit_of_square (q : Quaternion ℝ) (h : Quaternion.normSq q = 1) :
    ‖q‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

private theorem action (u v : Quaternion ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (q r : Quaternion ℝ) :
    ‖u * q * v‖ = ‖q‖ ∧
    ‖u * q * v - u * r * v‖ = ‖q - r‖ ∧
    ⟪u * q * v, u * r * v⟫_ℝ = ⟪q, r⟫_ℝ := by
  have hn (x : Quaternion ℝ) : ‖u * x * v‖ = ‖x‖ := by
    rw [norm_mul, norm_mul, hu, hv, one_mul, mul_one]
  have hd : ‖u * q * v - u * r * v‖ = ‖q - r‖ := by
    rw [← sub_mul, ← mul_sub, hn]
  refine ⟨hn q, hd, ?_⟩
  have e := norm_sub_sq_real (u * q * v) (u * r * v)
  rw [hd, hn q, hn r, norm_sub_sq_real q r] at e
  linarith only [e]

private theorem trace_pairing (q r : Quaternion ℝ) :
    (Matrix.trace (star (ordered q) * ordered r)).re = 2 * ⟪q, r⟫_ℝ := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, ordered, Complex.mul_re, Complex.mul_im,
    Quaternion.inner_def]
  ring

private theorem smooth_radius (f : ℝ → Quaternion ℝ) (t : ℝ) (v : Quaternion ℝ)
    (h : HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * ⟪f t, v⟫_ℝ) t)
    (ξ : ℝ) (hξ : 0 < ξ) :
    HasDerivAt (fun s => Real.sqrt (‖f s‖ ^ 2 + ξ ^ 2))
      (⟪f t, v⟫_ℝ / Real.sqrt (‖f t‖ ^ 2 + ξ ^ 2)) t ∧
    |⟪f t, v⟫_ℝ / Real.sqrt (‖f t‖ ^ 2 + ξ ^ 2)| ≤ ‖v‖ := by
  have hr : 0 < ‖f t‖ ^ 2 + ξ ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hr
  have hl : ‖f t‖ ≤ Real.sqrt (‖f t‖ ^ 2 + ξ ^ 2) := by
    nlinarith [Real.sq_sqrt hr.le, sq_nonneg ξ]
  constructor
  · have h' := (h.add_const (ξ ^ 2)).sqrt hr.ne'
    have e : 2 * ⟪f t, v⟫_ℝ / (2 * Real.sqrt (‖f t‖ ^ 2 + ξ ^ 2)) =
        ⟪f t, v⟫_ℝ / Real.sqrt (‖f t‖ ^ 2 + ξ ^ 2) := by
      field_simp
    rw [← e]
    exact h'
  · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_comm ‖v‖]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

theorem the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames :
  ∀ B A : Matrix2, B ∈ su2 → A ∈ su2 →
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
    (∀ q, ψ (ρ q) = q) ∧
    (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
    (∀ q, ρ (star q) = star (ρ q)) ∧
    (∀ q : Quaternion ℝ, Quaternion.normSq q = ‖q‖ ^ 2 ∧
      (ρ q).det = ((‖q‖ ^ 2 : ℝ) : ℂ) ∧ (ρ q).det.re = ‖q‖ ^ 2 ∧
      (ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1)) ∧
    (∀ q r, (Matrix.trace (star (ρ q) * ρ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
    (∀ g : SU2, ρ (ψ g.val) = g.val ∧ ‖ψ g.val‖ = 1 ∧
      ψ (g⁻¹ : SU2).val = star (ψ g.val)) ∧
    (∀ g j : SU2, ∀ q r : Quaternion ℝ,
      let T := fun x => ψ g.val * x * ψ (j⁻¹ : SU2).val
      ρ (T q) = g.val * ρ q * (j⁻¹ : SU2).val ∧
      ‖T q‖ = ‖q‖ ∧ ‖T q - T r‖ = ‖q - r‖ ∧
      ⟪T q, T r⟫_ℝ = ⟪q, r⟫_ℝ) ∧
    (let D := fun q h : Quaternion ℝ => h + ψ B * q - q * ψ A;
      (∀ q h, ρ (D q h) = ρ h + B * ρ q - ρ q * A) ∧
      (∀ q h, ⟪q, D q h⟫_ℝ = ⟪q, h⟫_ℝ) ∧
      (∀ q r h k, ⟪D q h, r⟫_ℝ + ⟪q, D r k⟫_ℝ = ⟪h, r⟫_ℝ + ⟪q, k⟫_ℝ) ∧
      (∀ (f g : ℝ → Quaternion ℝ) (t : ℝ) (h k : Quaternion ℝ),
        HasDerivAt f h t → HasDerivAt g k t →
        HasDerivAt (fun s => ⟪f s, g s⟫_ℝ)
          (⟪D (f t) h, g t⟫_ℝ + ⟪f t, D (g t) k⟫_ℝ) t) ∧
      (∀ (f : ℝ → Quaternion ℝ) (t : ℝ) (h : Quaternion ℝ),
        HasDerivAt f h t →
        let v := D (f t) h
        HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * ⟪f t, v⟫_ℝ) t ∧
        ∀ ξ : ℝ, 0 < ξ →
          HasDerivAt (fun s => Real.sqrt (‖f s‖ ^ 2 + ξ ^ 2))
            (⟪f t, v⟫_ℝ / Real.sqrt (‖f t‖ ^ 2 + ξ ^ 2)) t ∧
          |⟪f t, v⟫_ℝ / Real.sqrt (‖f t‖ ^ 2 + ξ ^ 2)| ≤ ‖v‖)) := by
  intro B A hB hA
  let ρ : Quaternion ℝ →L[ℝ] Matrix2 := LinearMap.toContinuousLinearMap asMatrix
  let ψ : Matrix2 →L[ℝ] Quaternion ℝ := LinearMap.toContinuousLinearMap fromMatrix
  have he (q : Quaternion ℝ) :
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hr (A : Matrix2) : ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ) := rfl
  obtain ⟨_, hleft, hm, hs, hd, hu, _, hLie, hg⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ ψ he hr
  have hn (q : Quaternion ℝ) : Quaternion.normSq q = ‖q‖ ^ 2 := by
    rw [Quaternion.normSq_eq_norm_mul_self, sq]
  have hgroup (g : SU2) : ρ (ψ g.val) = g.val ∧ ‖ψ g.val‖ = 1 ∧
      ψ (g⁻¹ : SU2).val = star (ψ g.val) :=
    ⟨(hg g).1, unit_of_square _ (hg g).2.1, (hg g).2.2⟩
  refine ⟨ρ, ψ, he, hr, hleft, hm, hs, ?_, trace_pairing, hgroup, ?_, ?_⟩
  · intro q
    refine ⟨hn q, ?_, ?_, ?_⟩
    · rw [hd, hn]
    · rw [hd, hn, Complex.ofReal_re]
    · rw [hu]
      exact ⟨unit_of_square q, fun e => by rw [hn, e, one_pow]⟩
  · intro g j q r
    try dsimp only
    refine ⟨?_, action _ _ (hgroup g).2.1 (hgroup j⁻¹).2.1 q r⟩
    rw [hm, hm, (hgroup g).1, (hgroup j⁻¹).1]
  · obtain ⟨hBr, hB0⟩ := hLie B hB
    obtain ⟨hAr, hA0⟩ := hLie A hA
    have hrad := radial (ψ B) (ψ A) hB0 hA0
    have hmet := metric (ψ B) (ψ A) hB0 hA0
    refine ⟨?_, hrad, hmet, ?_, ?_⟩
    · intro q h
      try dsimp only
      rw [map_sub, map_add, hm, hm, hBr, hAr]
    · intro f g t h k hf hk
      try dsimp only
      rw [hmet, add_comm]
      exact HasDerivAt.inner ℝ hf hk
    · intro f t h hf
      let v := h + ψ B * f t - f t * ψ A
      have hv : HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * ⟪f t, v⟫_ℝ) t := by
        dsimp only [v]
        rw [hrad]
        exact hf.norm_sq
      exact ⟨hv, smooth_radius f t v hv⟩

private theorem checkedExpected :
  ∀ B A : Matrix2, B ∈ su2 → A ∈ su2 →
  ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
    (∀ q, ψ (ρ q) = q) ∧
    (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
    (∀ q, ρ (star q) = star (ρ q)) ∧
    (∀ q : Quaternion ℝ, Quaternion.normSq q = ‖q‖ ^ 2 ∧
      (ρ q).det = ((‖q‖ ^ 2 : ℝ) : ℂ) ∧ (ρ q).det.re = ‖q‖ ^ 2 ∧
      (ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1)) ∧
    (∀ q r, (Matrix.trace (star (ρ q) * ρ r)).re = 2 * ⟪q, r⟫_ℝ) ∧
    (∀ g : SU2, ρ (ψ g.val) = g.val ∧ ‖ψ g.val‖ = 1 ∧
      ψ (g⁻¹ : SU2).val = star (ψ g.val)) ∧
    (∀ g j : SU2, ∀ q r : Quaternion ℝ,
      let T := fun x => ψ g.val * x * ψ (j⁻¹ : SU2).val
      ρ (T q) = g.val * ρ q * (j⁻¹ : SU2).val ∧
      ‖T q‖ = ‖q‖ ∧ ‖T q - T r‖ = ‖q - r‖ ∧
      ⟪T q, T r⟫_ℝ = ⟪q, r⟫_ℝ) ∧
    (let D := fun q h : Quaternion ℝ => h + ψ B * q - q * ψ A;
      (∀ q h, ρ (D q h) = ρ h + B * ρ q - ρ q * A) ∧
      (∀ q h, ⟪q, D q h⟫_ℝ = ⟪q, h⟫_ℝ) ∧
      (∀ q r h k, ⟪D q h, r⟫_ℝ + ⟪q, D r k⟫_ℝ = ⟪h, r⟫_ℝ + ⟪q, k⟫_ℝ) ∧
      (∀ (f g : ℝ → Quaternion ℝ) (t : ℝ) (h k : Quaternion ℝ),
        HasDerivAt f h t → HasDerivAt g k t →
        HasDerivAt (fun s => ⟪f s, g s⟫_ℝ)
          (⟪D (f t) h, g t⟫_ℝ + ⟪f t, D (g t) k⟫_ℝ) t) ∧
      (∀ (f : ℝ → Quaternion ℝ) (t : ℝ) (h : Quaternion ℝ),
        HasDerivAt f h t →
        let v := D (f t) h
        HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * ⟪f t, v⟫_ℝ) t ∧
        ∀ ξ : ℝ, 0 < ξ →
          HasDerivAt (fun s => Real.sqrt (‖f s‖ ^ 2 + ξ ^ 2))
            (⟪f t, v⟫_ℝ / Real.sqrt (‖f t‖ ^ 2 + ξ ^ 2)) t ∧
          |⟪f t, v⟫_ℝ / Real.sqrt (‖f t‖ ^ 2 + ξ ^ 2)| ≤ ‖v‖)) := the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames

end KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
