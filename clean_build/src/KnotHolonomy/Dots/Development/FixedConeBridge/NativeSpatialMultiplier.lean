import KnotHolonomy.Dots.Development.SingularAnalysis.SU2ConnectionBlock
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2OrdinaryTargetConvention
import KnotHolonomy.Dots.Development.SingularAnalysis.OperatorFieldMultiplier
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeHilbert

/-!
# The actual spatial connection block as a bounded multiplier on native H

The native spatial Hessian has the opposite first-row sign to the existing
normalized Coulomb block.  We make that literal sign change, prove that its
pointwise norm is unchanged, and construct its genuine L2 multiplier from an
actual essentially bounded measurable coefficient on the patched cone.
The coefficient is not replaced by an abstract bounded operator hypothesis.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory Filter
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SphereIntegration

/-- Literal native spatial rows: change only the first row of the supplied block. -/
def spatialConnectionBlock (B u : RealForm) : RealForm :=
  WithLp.toLp 2 ![-connectionBlock B u 0, connectionBlock B u 1,
    connectionBlock B u 2, connectionBlock B u 3]

theorem spatialConnectionBlock_eq_coulombSign (B u : RealForm) :
    spatialConnectionBlock B u = coulombSign (connectionBlock B u) := rfl

/-- This target sign convention preserves the exact invariant Hilbert norm. -/
theorem spatialConnectionBlock_norm (B u : RealForm) :
    ‖spatialConnectionBlock B u‖ = ‖connectionBlock B u‖ :=
  coulombSign_norm _

/-- Quantitative pointwise bound for the actual native spatial coefficient block. -/
theorem norm_spatialConnectionBlock_le (B u : RealForm) :
    ‖spatialConnectionBlock B u‖ ≤ 4 * ‖B‖ * ‖u‖ := by
  rw [spatialConnectionBlock_norm]
  exact norm_connectionBlock_le B u

/-- The literal block is the composition of the existing bilinear commutator
block with the actual first-row sign map. -/
def spatialConnectionBlockBilinear : RealForm →L[ℝ] RealForm →L[ℝ] RealForm :=
  ((ContinuousLinearMap.compL ℝ RealForm RealForm RealForm) coulombSign).comp
    connectionBlockBilinear

@[simp] theorem spatialConnectionBlockBilinear_apply (B u : RealForm) :
    spatialConnectionBlockBilinear B u = spatialConnectionBlock B u := rfl

theorem norm_spatialConnectionBlockBilinear_apply_le (B : RealForm) :
    ‖spatialConnectionBlockBilinear B‖ ≤ 4 * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  exact norm_spatialConnectionBlock_le B u

theorem norm_spatialConnectionBlockBilinear_le :
    ‖spatialConnectionBlockBilinear‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact norm_spatialConnectionBlockBilinear_apply_le

variable (K : Representative) (nu : ℝ) (b : Complement K → RealForm)
  (hmeas : AEStronglyMeasurable b (patchedConeMeasure K nu))
  (C : ℝ) (hC : 0 ≤ C)
  (hbound : ∀ᵐ p ∂patchedConeMeasure K nu, ‖b p‖ ≤ C)

include hmeas in
theorem nativeSpatialOperatorField_measurable :
    AEStronglyMeasurable (fun p => spatialConnectionBlockBilinear (b p))
      (patchedConeMeasure K nu) :=
  spatialConnectionBlockBilinear.continuous.comp_aestronglyMeasurable hmeas

include hbound in
theorem nativeSpatialOperatorField_bound :
    ∀ᵐ p ∂patchedConeMeasure K nu, ‖spatialConnectionBlockBilinear (b p)‖ ≤ 4 * C := by
  filter_upwards [hbound] with p hp
  exact (norm_spatialConnectionBlockBilinear_apply_le (b p)).trans
    (mul_le_mul_of_nonneg_left hp (by norm_num))

include hmeas hbound in
/-- The real L2 membership follows from the actual bounded coefficient field. -/
theorem nativeSpatial_action_memLp (u : H K nu) :
    MemLp (fun p => spatialConnectionBlock (b p) (u p)) 2 (patchedConeMeasure K nu) :=
  OperatorFieldMultiplier.apply_memLp (patchedConeMeasure K nu)
    (fun p => spatialConnectionBlockBilinear (b p))
    (nativeSpatialOperatorField_measurable K nu b hmeas) (4 * C)
    (nativeSpatialOperatorField_bound K nu b C hbound) u

/-- The genuine bounded multiplier on the unchanged native Hilbert carrier. -/
def nativeSpatialMultiplier : H K nu →L[ℝ] H K nu :=
  OperatorFieldMultiplier.clm (patchedConeMeasure K nu)
    (fun p => spatialConnectionBlockBilinear (b p))
    (nativeSpatialOperatorField_measurable K nu b hmeas) (4 * C)
    (nativeSpatialOperatorField_bound K nu b C hbound)

/-- The L2 class is represented by the literal pointwise spatial block. -/
theorem nativeSpatialMultiplier_ae_apply (u : H K nu) :
    (nativeSpatialMultiplier K nu b hmeas C hbound u : Complement K → RealForm) =ᵐ[
      patchedConeMeasure K nu] (fun p => spatialConnectionBlock (b p) (u p)) :=
  OperatorFieldMultiplier.clm_ae (patchedConeMeasure K nu)
    (fun p => spatialConnectionBlockBilinear (b p))
    (nativeSpatialOperatorField_measurable K nu b hmeas) (4 * C)
    (nativeSpatialOperatorField_bound K nu b C hbound) u

include hC in
theorem nativeSpatialMultiplier_norm_le :
    ‖nativeSpatialMultiplier K nu b hmeas C hbound‖ ≤ 4 * C :=
  OperatorFieldMultiplier.norm_clm_le (patchedConeMeasure K nu)
    (fun p => spatialConnectionBlockBilinear (b p))
    (nativeSpatialOperatorField_measurable K nu b hmeas) (4 * C)
    (nativeSpatialOperatorField_bound K nu b C hbound) (by positivity)

include hC in
theorem nativeSpatialMultiplier_apply_norm_le (u : H K nu) :
    ‖nativeSpatialMultiplier K nu b hmeas C hbound u‖ ≤ (4 * C) * ‖u‖ := by
  exact ((nativeSpatialMultiplier K nu b hmeas C hbound).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right
      (nativeSpatialMultiplier_norm_le K nu b hmeas C hC hbound) (norm_nonneg u))

end KnotHolonomy.Dots.Development.FixedConeBridge
