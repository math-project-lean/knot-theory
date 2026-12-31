import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeHilbert
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe

/-! Pointwise evaluation against the actual native patched metric.
The physical Fin4 coefficient norm and trace-Hilbert color norm are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open scoped Manifold InnerProductSpace
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone

namespace KnotHolonomy.ProofExecution20261020.Task0505MeridionalDualEnergy

private theorem three_term_sq_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

private theorem norm_three_sum_sq_le {E : Type*} [SeminormedAddCommGroup E]
    (x y z : E) : ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have hnorm : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    have hxy := norm_add_le x y
    have hxyz := norm_add_le (x + y) z
    linarith only [hxy, hxyz]
  have hsum : 0 ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    add_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y)) (norm_nonneg z)
  have hprod := mul_nonneg (sub_nonneg.mpr hnorm)
    (add_nonneg hsum (norm_nonneg (x + y + z)))
  have hthree := three_term_sq_le ‖x‖ ‖y‖ ‖z‖
  nlinarith only [hprod, hthree]

/-- A physical one-form evaluation is controlled by the same native coefficient energy. -/
theorem native_field_one_form_eval_norm_sq_le
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (w : NativeField K) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    ‖(w p).2 v‖ ^ 2 ≤
      3 * ‖fieldCoordinates K nu z₀ w p‖ ^ 2 * patchedConeInner K nu p v v := by
  let a : NativeOneForm K p := (w p).2
  let b := fun i : Fin 3 => a (patchedConeFrame K nu z₀ p i)
  let c := fun i : Fin 3 => patchedConeCoframe K nu z₀ p i v
  let S : ℝ := patchedConeInner K nu p v v
  let E : ℝ := ‖fieldCoordinates K nu z₀ w p‖ ^ 2
  have heval : a v = c 0 • b 0 + c 1 • b 1 + c 2 • b 2 := by
    have h := congrArg a (patchedConeFrame_expansion K hnu z₀ p v)
    simp only [map_sum, map_smul] at h
    simpa [a, b, c, Fin.sum_univ_succ, add_assoc] using h.symm
  have hS : S = (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 := by
    simpa [S, c, Fin.sum_univ_succ, pow_two, add_assoc] using
      (patchedConeInner_eq_coframe_sum K hnu z₀ p v v)
  have hSnonneg : 0 ≤ S := by
    nlinarith only [hS, sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
  have hE : E = ‖(w p).1‖ ^ 2 + ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2 := by
    have h := fiberCoordinates_norm_sq K hnu z₀ p (w p)
    rw [extendedInner, coloredCometric_frame K hnu] at h
    simpa [E, fieldCoordinates, a, b, Fin.sum_univ_succ,
      real_inner_self_eq_norm_sq, add_assoc] using h
  have hcoords : ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2 ≤ E := by
    nlinarith only [hE, sq_nonneg ‖(w p).1‖]
  have hc0 : (c 0) ^ 2 ≤ S := by
    nlinarith only [hS, sq_nonneg (c 1), sq_nonneg (c 2)]
  have hc1 : (c 1) ^ 2 ≤ S := by
    nlinarith only [hS, sq_nonneg (c 0), sq_nonneg (c 2)]
  have hc2 : (c 2) ^ 2 ≤ S := by
    nlinarith only [hS, sq_nonneg (c 0), sq_nonneg (c 1)]
  have hweighted : (c 0) ^ 2 * ‖b 0‖ ^ 2 + (c 1) ^ 2 * ‖b 1‖ ^ 2 +
      (c 2) ^ 2 * ‖b 2‖ ^ 2 ≤ S * E := by
    have h0 := mul_le_mul_of_nonneg_right hc0 (sq_nonneg ‖b 0‖)
    have h1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖b 1‖)
    have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖b 2‖)
    have hlast := mul_le_mul_of_nonneg_left hcoords hSnonneg
    nlinarith only [h0, h1, h2, hlast]
  have hnorm : ‖a v‖ ^ 2 ≤
      3 * ((c 0) ^ 2 * ‖b 0‖ ^ 2 + (c 1) ^ 2 * ‖b 1‖ ^ 2 +
        (c 2) ^ 2 * ‖b 2‖ ^ 2) := by
    rw [heval]
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
      (norm_three_sum_sq_le (c 0 • b 0) (c 1 • b 1) (c 2 • b 2))
  change ‖a v‖ ^ 2 ≤ 3 * E * S
  calc
    ‖a v‖ ^ 2 ≤ 3 * ((c 0) ^ 2 * ‖b 0‖ ^ 2 + (c 1) ^ 2 * ‖b 1‖ ^ 2 +
        (c 2) ^ 2 * ‖b 2‖ ^ 2) := hnorm
    _ ≤ 3 * (S * E) := mul_le_mul_of_nonneg_left hweighted (by norm_num)
    _ = 3 * E * S := by ring

end KnotHolonomy.ProofExecution20261020.Task0505MeridionalDualEnergy
