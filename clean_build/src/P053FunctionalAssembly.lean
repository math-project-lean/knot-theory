import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Functional constructions for the actual receiving calls. The graph
extension uses a bound proved on the original smooth core. The negative
reconstruction uses the specified physical dual pairing. Neither construction
assumes the desired regularity of the original closed-graph input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 700000
open Set Function
open scoped Topology BigOperators ENNReal

namespace P053.GraphClosure
variable {D V G H : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def gain (f : D →ₗ[ℝ] V) (e : D →ₗ[ℝ] G) : G →L[ℝ] V := f.extendOfNorm e

theorem gain_core (f : D →ₗ[ℝ] V) (e : D →ₗ[ℝ] G) (he : DenseRange e)
    (hb : ∃ B, ∀ d, ‖f d‖ ≤ B * ‖e d‖) (d : D) : gain f e (e d) = f d :=
  LinearMap.extendOfNorm_eq he hb d

theorem gain_readback (f : D →ₗ[ℝ] V) (e : D →ₗ[ℝ] G) (he : DenseRange e)
    (hb : ∃ B, ∀ d, ‖f d‖ ≤ B * ‖e d‖)
    (inc : V →L[ℝ] H) (readback : G →L[ℝ] H)
    (hc : ∀ d, inc (f d) = readback (e d)) (g : G) :
    inc (gain f e g) = readback g := by
  refine he.induction ?_ (isClosed_eq (inc.continuous.comp (gain f e).continuous)
    readback.continuous) g
  rintro _ ⟨d,rfl⟩
  rw [gain_core f e he hb]
  exact hc d

theorem graph_estimate_is_bound (f : D →ₗ[ℝ] V) (e : D →ₗ[ℝ] G)
    (p q : G →L[ℝ] H) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ d, ‖f d‖ ≤ C * (‖p (e d)‖ + ‖q (e d)‖)) :
    ∀ d, ‖f d‖ ≤ (C * (‖p‖+‖q‖)) * ‖e d‖ := by
  intro d
  calc
    _ ≤ C * (‖p (e d)‖ + ‖q (e d)‖) := hc d
    _ ≤ C * (‖p‖ * ‖e d‖ + ‖q‖ * ‖e d‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (p.le_opNorm _) (q.le_opNorm _)) hC
    _ = _ := by ring

theorem gain_graph_bound (f : D →ₗ[ℝ] V) (e : D →ₗ[ℝ] G) (he : DenseRange e)
    (p q : G →L[ℝ] H) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ d, ‖f d‖ ≤ C * (‖p (e d)‖ + ‖q (e d)‖)) (g : G) :
    ‖gain f e g‖ ≤ C * (‖p g‖ + ‖q g‖) := by
  have hb := graph_estimate_is_bound f e p q C hC hc
  refine he.induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) g
  rintro _ ⟨d,rfl⟩
  rw [gain_core f e he ⟨_,hb⟩]
  exact hc d

/-- A dense original graph core with the proved E27/G04 estimate supplies
an H¹ representative for each member of its original graph closure. -/
theorem original_graph_gain (f : D →ₗ[ℝ] V) (e : D →ₗ[ℝ] G) (he : DenseRange e)
    (p q : G →L[ℝ] H) (inc : V →L[ℝ] H)
    (hc : ∀ d, inc (f d) = p (e d)) (C : ℝ) (hC : 0 ≤ C)
    (hestimate : ∀ d, ‖f d‖ ≤ C * (‖p (e d)‖ + ‖q (e d)‖)) (g : G) :
    ∃ v : V, inc v = p g ∧ ‖v‖ ≤ C * (‖p g‖+‖q g‖) :=
  ⟨gain f e g,
    gain_readback f e he ⟨_,graph_estimate_is_bound f e p q C hC hestimate⟩ inc p hc g,
    gain_graph_bound f e he p q C hC hestimate g⟩

end P053.GraphClosure

namespace P053.HilbertAssembly
variable {ι : Type*} {E F : ι → Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedAddCommGroup (F j)]

theorem family_mem (f w : lp E 2) (v : ∀ j, F j) (C : ℝ)
    (hv : ∀ j, ‖v j‖ ≤ C * (‖f j‖+‖w j‖)) : Memℓp v 2 := by
  have hb : Memℓp (fun j => C * (‖f j‖+‖w j‖)) 2 := by
    convert (((lp.memℓp f).norm.add (lp.memℓp w).norm).const_smul C) using 1 <;>
      ext j <;> rfl
  exact hb.mono hv

def family (f w : lp E 2) (v : ∀ j, F j) (C : ℝ)
    (hv : ∀ j, ‖v j‖ ≤ C * (‖f j‖+‖w j‖)) : lp F 2 :=
  ⟨v,family_mem f w v C hv⟩

@[simp] theorem family_apply (f w : lp E 2) (v : ∀ j, F j) (C : ℝ)
    (hv : ∀ j, ‖v j‖ ≤ C * (‖f j‖+‖w j‖)) (j : ι) : family f w v C hv j = v j := rfl

theorem family_norm (f w : lp E 2) (v : ∀ j, F j) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ j, ‖v j‖ ≤ C * (‖f j‖+‖w j‖)) :
    ‖family f w v C hv‖ ≤ C * (‖f‖+‖w‖) := by
  calc
    _ ≤ ‖C • (lp.toNorm f + lp.toNorm w)‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro j
      change ‖v j‖ ≤ ‖C * (‖f j‖+‖w j‖)‖
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hC (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      exact hv j
    _ = C * ‖lp.toNorm f + lp.toNorm w‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC]
    _ ≤ C * (‖f‖+‖w‖) := by
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [lp.norm_toNorm] using norm_add_le (lp.toNorm f) (lp.toNorm w)

theorem add_le_sqrt_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a+b ≤ Real.sqrt 2 * Real.sqrt (a^2+b^2) := by
  have hsq : (Real.sqrt 2 * Real.sqrt (a^2+b^2))^2 = 2 * (a^2+b^2) := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
  have hp : 0 ≤ Real.sqrt 2 * Real.sqrt (a^2+b^2) := by positivity
  nlinarith [sq_nonneg (a-b)]

theorem family_norm_joint (f w : lp E 2) (v : ∀ j, F j) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ j, ‖v j‖ ≤ C * (‖f j‖+‖w j‖)) :
    ‖family f w v C hv‖ ≤ Real.sqrt 2 * C * Real.sqrt (‖f‖^2+‖w‖^2) := by
  exact (family_norm f w v C hC hv).trans
    ((mul_le_mul_of_nonneg_left (add_le_sqrt_two ‖f‖ ‖w‖ (norm_nonneg _) (norm_nonneg _)) hC).trans_eq (by ring))

def globalConstant (A C B : ℝ) : ℝ := Real.sqrt 2 * A * C * B

theorem reconstruct_bound {H X Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [∀ j, NormedSpace ℝ (F j)]
    (R : lp F 2 →L[ℝ] H) (A C B : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hR : ‖R‖ ≤ A) (u : X) (Pu : Y) (f w : lp E 2) (v : ∀ j, F j)
    (hv : ∀ j, ‖v j‖ ≤ C * (‖f j‖+‖w j‖))
    (hf : ‖f‖ ≤ B*‖Pu‖) (hw : ‖w‖ ≤ B*‖u‖) :
    ‖R (family f w v C hv)‖ ≤ globalConstant A C B * (‖Pu‖+‖u‖) := by
  have htwo : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  calc
    _ ≤ ‖R‖ * ‖family f w v C hv‖ := R.le_opNorm _
    _ ≤ A * (C * (‖f‖+‖w‖)) :=
      mul_le_mul hR (family_norm f w v C hC hv) (norm_nonneg _) hA
    _ ≤ A * (C * (B*‖Pu‖+B*‖u‖)) := by gcongr
    _ = (A*C*B) * (‖Pu‖+‖u‖) := by ring
    _ ≤ globalConstant A C B * (‖Pu‖+‖u‖) := by
      unfold globalConstant
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hA hC) hB) (add_nonneg (norm_nonneg Pu) (norm_nonneg u))]

end P053.HilbertAssembly

namespace P053.PhysicalDualAssembly
variable {H E N : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

def pullback (R : E →L[ℝ] H) : StrongDual ℝ H →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E H ℝ).flip R

@[simp] theorem pullback_apply (R : E →L[ℝ] H) (T : StrongDual ℝ H) (v : E) :
    pullback R T v = T (R v) := rfl

def negativeLocalization (R : E →L[ℝ] H) (J : N ≃L[ℝ] StrongDual ℝ E) :
    StrongDual ℝ H →L[ℝ] N := J.symm.toContinuousLinearMap.comp (pullback R)

def negativeReconstruction (L : H →L[ℝ] E) (J : N ≃L[ℝ] StrongDual ℝ E) :
    N →L[ℝ] StrongDual ℝ H := (pullback L).comp J.toContinuousLinearMap

theorem localization_pairing (R : E →L[ℝ] H) (J : N ≃L[ℝ] StrongDual ℝ E)
    (T : StrongDual ℝ H) (v : E) : J (negativeLocalization R J T) v = T (R v) := by
  simp only [negativeLocalization,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,pullback_apply]

theorem reconstruction_pairing (L : H →L[ℝ] E) (J : N ≃L[ℝ] StrongDual ℝ E)
    (v : N) (a : H) : negativeReconstruction L J v a = J v (L a) := rfl

theorem negative_reconstruction_localization (L : H →L[ℝ] E) (R : E →L[ℝ] H)
    (J : N ≃L[ℝ] StrongDual ℝ E) (hRL : R.comp L = ContinuousLinearMap.id ℝ H) :
    (negativeReconstruction L J).comp (negativeLocalization R J) =
      ContinuousLinearMap.id ℝ (StrongDual ℝ H) := by
  ext T a
  change J (negativeLocalization R J T) (L a) = T a
  rw [localization_pairing]
  have ha := congrArg (fun op : H →L[ℝ] H => op a) hRL
  exact congrArg T ha

end P053.PhysicalDualAssembly
