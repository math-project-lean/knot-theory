import KnotHolonomy.Dots.Development.SingularAnalysis.SU2RealGraphCore

/-!
# Actual complexification of physical real coefficient operators

The physical embedding and recovery are the existing fixed coefficient maps.
An arbitrary real coefficient operator is extended by its real and imaginary
parts, with exact embedding/recovery identities and a proved continuous
real-linear dependence on that original operator.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open SingularAnalysis SingularAnalysis.SU2OneForm

/-- The imaginary multiple of a true physical coefficient has zero real recovery. -/
theorem physicalRecovery_I_embedding (v : RealForm) :
    realRecovery (Complex.I • realEmbedding v) = 0 := by
  apply realEmbedding.injective
  rw [realProjection_formula,conjugation_complex_smul,conjugation_realEmbedding,map_zero]
  simp

/-- The genuine complex-linear extension of the supplied real physical operator. -/
def physicalCoefficientComplexification (T : RealForm →L[ℝ] RealForm) :
    ComplexForm →L[ℂ] ComplexForm :=
  let F : ComplexForm →L[ℝ] ComplexForm :=
    realEmbedding.toContinuousLinearMap.comp (T.comp realRecovery)
  let fc : ComplexForm → ComplexForm := fun z => F z - Complex.I • F (Complex.I • z)
  have hAdd (z w : ComplexForm) : fc (z+w) = fc z + fc w := by
    simp only [fc,smul_add,map_add]
    abel
  have hR0 (c : ℝ) (z : ComplexForm) : fc (c • z) = c • fc z := by
    simp only [fc,smul_comm Complex.I c,map_smul,smul_sub]
  have hR (c : ℝ) (z : ComplexForm) : fc ((c : ℂ) • z) = (c : ℂ) • fc z := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using! hR0 c z
  have hI (z : ComplexForm) : fc (Complex.I • z) = Complex.I • fc z := by
    simp [fc,smul_smul,smul_sub,Complex.I_mul_I,add_comm]
  LinearMap.toContinuousLinearMap {
    toFun := fc
    map_add' := hAdd
    map_smul' c z := by
      change fc (c • z) = c • fc z
      rw [← c.re_add_im]
      simp only [add_smul,mul_smul,hAdd,hR,hI] }

@[simp]
theorem physicalCoefficientComplexification_apply (T : RealForm →L[ℝ] RealForm)
    (z : ComplexForm) :
    physicalCoefficientComplexification T z =
      realEmbedding (T (realRecovery z)) -
        Complex.I • realEmbedding (T (realRecovery (Complex.I • z))) := rfl

/-- The extension agrees with the unchanged real operator on every physical input. -/
theorem physicalCoefficientComplexification_embedding (T : RealForm →L[ℝ] RealForm)
    (v : RealForm) :
    physicalCoefficientComplexification T (realEmbedding v) = realEmbedding (T v) := by
  rw [physicalCoefficientComplexification_apply,realRecovery_realEmbedding,
    physicalRecovery_I_embedding,map_zero,map_zero,smul_zero,sub_zero]

/-- Recovery intertwines the extended operator and the original real operator
on every complex input, not only on physical inputs. -/
theorem physicalCoefficientComplexification_recovery (T : RealForm →L[ℝ] RealForm)
    (z : ComplexForm) :
    realRecovery (physicalCoefficientComplexification T z) = T (realRecovery z) := by
  rw [physicalCoefficientComplexification_apply,map_sub,realRecovery_realEmbedding,
    physicalRecovery_I_embedding,sub_zero]

/-- A concrete operator bound supplies continuity of coefficient complexification. -/
theorem physicalCoefficientComplexification_norm_le (T : RealForm →L[ℝ] RealForm) :
    ‖physicalCoefficientComplexification T‖ ≤ 2 * ‖T‖ := by
  have hr (z : ComplexForm) : ‖realRecovery z‖ ≤ ‖z‖ := norm_realRecoveryLinear_le z
  have hrI (z : ComplexForm) : ‖realRecovery (Complex.I • z)‖ ≤ ‖z‖ := by
    simpa only [norm_smul,Complex.norm_I,one_mul] using hr (Complex.I • z)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg T))
  intro z
  calc
    ‖physicalCoefficientComplexification T z‖ ≤
        ‖realEmbedding (T (realRecovery z))‖ +
          ‖Complex.I • realEmbedding (T (realRecovery (Complex.I • z)))‖ := by
      rw [physicalCoefficientComplexification_apply]
      exact norm_sub_le _ _
    _ = ‖T (realRecovery z)‖ + ‖T (realRecovery (Complex.I • z))‖ := by
      simp only [norm_smul,Complex.norm_I,one_mul,realEmbedding.norm_map]
    _ ≤ ‖T‖ * ‖realRecovery z‖ + ‖T‖ * ‖realRecovery (Complex.I • z)‖ :=
      add_le_add (T.le_opNorm _) (T.le_opNorm _)
    _ ≤ ‖T‖ * ‖z‖ + ‖T‖ * ‖z‖ := add_le_add
      (mul_le_mul_of_nonneg_left (hr z) (norm_nonneg T))
      (mul_le_mul_of_nonneg_left (hrI z) (norm_nonneg T))
    _ = (2 * ‖T‖) * ‖z‖ := by ring

/-- The actual bounded real-linear map on coefficient operators. -/
def physicalCoefficientComplexificationMap :
    (RealForm →L[ℝ] RealForm) →L[ℝ] (ComplexForm →L[ℂ] ComplexForm) :=
  LinearMap.mkContinuous {
    toFun := physicalCoefficientComplexification
    map_add' T S := by
      apply ContinuousLinearMap.ext
      intro z
      simp only [physicalCoefficientComplexification_apply,add_apply,map_add,
        smul_add]
      abel
    map_smul' c T := by
      apply ContinuousLinearMap.ext
      intro z
      simp only [physicalCoefficientComplexification_apply,smul_apply,map_smul,
        smul_sub,smul_comm Complex.I c,RingHom.id_apply] }
    2 (fun T => physicalCoefficientComplexification_norm_le T)

@[simp]
theorem physicalCoefficientComplexificationMap_apply (T : RealForm →L[ℝ] RealForm) :
    physicalCoefficientComplexificationMap T = physicalCoefficientComplexification T := rfl

/-- Smooth parameter dependence is supplied by the actual continuous linear map. -/
theorem physicalCoefficientComplexification_contDiff :
    ContDiff ℝ ∞ physicalCoefficientComplexification :=
  physicalCoefficientComplexificationMap.contDiff

end KnotHolonomy.Dots.Development.FixedConeBridge
