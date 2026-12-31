import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSobolevCutoff

/-!
# Actual critical L4 estimate on the smooth Euclidean core

The global inhomogeneous estimate is derived from the genuine compact GNS theorem,
the explicitly controlled cutoffs, and Fatou's lemma. It is not assumed as domain
data. The next bridge bounds the full derivative through the four actual blocks.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory Filter
open scoped SchwartzMap LineDeriv ENNReal NNReal Topology

namespace KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Uniform L2 derivative estimate for the actual compact cutoffs. -/
theorem eLpNorm_fderiv_cut_le {f : Base → F} (hf : ContDiff ℝ 1 f) (n : ℕ) :
    eLpNorm (fderiv ℝ (cut n f)) 2 (volume : Measure Base) ≤
      eLpNorm (fderiv ℝ f) 2 volume + cutoffDerivativeConstant * eLpNorm f 2 volume := by
  calc
    _ ≤ eLpNorm (fun x => ‖fderiv ℝ f x‖ + (cutoffDerivativeConstant : ℝ) * ‖f x‖) 2 volume :=
      eLpNorm_mono_ae_real ((cut_contDiff hf n).continuous_fderiv one_ne_zero).aestronglyMeasurable
        (Eventually.of_forall (norm_fderiv_cut_le hf n))
    _ ≤ eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 volume +
        eLpNorm (fun x => (cutoffDerivativeConstant : ℝ) * ‖f x‖) 2 volume :=
      eLpNorm_add_le (by norm_num)
    _ = _ := by
      rw [eLpNorm_norm _ (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable]
      change _ + eLpNorm ((cutoffDerivativeConstant : ℝ) • (fun x => ‖f x‖)) 2 volume = _
      rw [eLpNorm_const_smul, eLpNorm_norm _ hf.continuous.aestronglyMeasurable]
      simp

/-- Genuine global critical-exponent estimate for C1 fields on actual E4. -/
theorem eLpNorm_critical_le {f : Base → F} (hf : ContDiff ℝ 1 f) :
    eLpNorm f 4 (volume : Measure Base) ≤ gnsConstant *
      (eLpNorm (fderiv ℝ f) 2 volume + cutoffDerivativeConstant * eLpNorm f 2 volume) := by
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n => cut n f)
  · exact Eventually.of_forall fun n => (compact_gns (cut_contDiff hf n) (cut_hasCompactSupport n f)).trans
      (by gcongr; exact eLpNorm_fderiv_cut_le hf n)
  · intro n
    exact (cut_contDiff hf n).continuous.aestronglyMeasurable
  · exact hf.continuous.aestronglyMeasurable
  · exact Eventually.of_forall (cut_tendsto f)

/-- A full real derivative is controlled by its four genuine Euclidean coordinate blocks. -/
theorem norm_linearMap_le_sum_coordinates (L : Base →L[ℝ] F) :
    ‖L‖ ≤ ∑ j : Fin 4, ‖L (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  have hx : (∑ j : Fin 4, x j • EuclideanSpace.basisFun (Fin 4) ℝ j) = x :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  calc
    ‖L x‖ = ‖∑ j : Fin 4, x j • L (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ := by
      conv_lhs => rw [← hx]
      rw [map_sum]
      simp only [map_smul]
    _ ≤ ∑ j : Fin 4, ‖x j • L (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 4, ‖x‖ * ‖L (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x j) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

/-- No Hilbert-Schmidt norm substitution: this bounds the actual operator norm of fderiv. -/
theorem eLpNorm_fderiv_le_sum (f : 𝓢(Base, F)) :
    eLpNorm (fderiv ℝ f) 2 (volume : Measure Base) ≤
      ∑ j : Fin 4, eLpNorm (fun x : Base => (∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f) x) 2 volume := by
  calc
    _ ≤ eLpNorm (fun x => ∑ j : Fin 4, ‖(∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f) x‖) 2 volume := by
      apply eLpNorm_mono_ae_real ((f.smooth 1).continuous_fderiv one_ne_zero).aestronglyMeasurable
      exact Eventually.of_forall fun x => norm_linearMap_le_sum_coordinates (fderiv ℝ f x)
    _ ≤ ∑ j : Fin 4, eLpNorm (fun x => ‖(∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f) x‖) 2 volume := by
      have hsum : (fun x : Base => ∑ j : Fin 4, ‖(∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f) x‖) =
          ∑ j : Fin 4, (fun x : Base => ‖(∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f) x‖) := by
        funext x
        simp only [Finset.sum_apply]
      rw [hsum]
      exact eLpNorm_sum_le (by norm_num)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact eLpNorm_norm _ (∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f).continuous.aestronglyMeasurable

end KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSobolev
