import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupConnectionCoefficientCurvature
import KnotHolonomy.Dots.Development.ImmersedCobordism.UnitaryCoordinateCommutator

/-! # Actual repeated covariant derivatives on genuine chart sections -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupChartLineCommutator (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup)
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (φ v)) (h k v : ℂ × ℂ) : BlowupLineFiber (φ v) :=
  blowupChartLineDerivative b φ (fun w => blowupChartLineDerivative b φ σ w k) v h -
    blowupChartLineDerivative b φ (fun w => blowupChartLineDerivative b φ σ w h) v k

theorem blowupChartLineDerivative_scalar_unit (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup)
    (e : ∀ v : ℂ × ℂ, BlowupLineFiber (φ v)) (a : (ℂ × ℂ) → (ℂ × ℂ) →L[ℝ] ℝ)
    (g : (ℂ × ℂ) → ℂ) (v h : ℂ × ℂ)
    (he : DifferentiableAt ℝ (fun w => (e w).val) v) (hg : DifferentiableAt ℝ g v)
    (hconn : blowupChartLineDerivative b φ e v h = (Complex.I * (a v h : ℝ)) • e v) :
    blowupChartLineDerivative b φ (g • e) v h = unitaryCoordinateDerivative a g h v • e v := by
  rw [blowupChartLineDerivative_complex_leibniz b φ e g v h he hg, hconn, smul_smul, ← add_smul]
  congr 1
  change g v * (Complex.I * (a v h : ℝ)) + fderiv ℝ g v h = _
  unfold unitaryCoordinateDerivative
  ring

theorem blowupChartLineCommutator_unit (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup)
    (e : ∀ v : ℂ × ℂ, BlowupLineFiber (φ v)) (a : (ℂ × ℂ) → (ℂ × ℂ) →L[ℝ] ℝ)
    (g : (ℂ × ℂ) → ℂ) (v h k : ℂ × ℂ)
    (he : ContDiff ℝ ∞ (fun w => (e w).val)) (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g)
    (hconn : ∀ w u, blowupChartLineDerivative b φ e w u = (Complex.I * (a w u : ℝ)) • e w) :
    blowupChartLineCommutator b φ (g • e) h k v =
      (Complex.I * ((fderiv ℝ a v h k - fderiv ℝ a v k h : ℝ) : ℂ) * g v) • e v := by
  have hid (u : ℂ × ℂ) : (fun w => blowupChartLineDerivative b φ (g • e) w u) =
      (unitaryCoordinateDerivative a g u) • e := by
    funext w
    exact blowupChartLineDerivative_scalar_unit b φ e a g w u
      (he.differentiable (by simp) w) (hg.differentiable (by simp) w) (hconn w u)
  unfold blowupChartLineCommutator
  rw [hid k, hid h,
    blowupChartLineDerivative_scalar_unit b φ e a (unitaryCoordinateDerivative a g k) v h
      (he.differentiable (by simp) v)
      ((unitaryCoordinateDerivative_smooth a g k ha hg).differentiable (by simp) v) (hconn v h),
    blowupChartLineDerivative_scalar_unit b φ e a (unitaryCoordinateDerivative a g h) v k
      (he.differentiable (by simp) v)
      ((unitaryCoordinateDerivative_smooth a g h ha hg).differentiable (by simp) v) (hconn v k),
    ← sub_smul]
  change unitaryCoordinateCommutator a g h k v • e v = _
  rw [unitaryCoordinateCommutator_eq a g h k v ha hg]

theorem covector_evaluation_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → E →L[ℝ] ℝ) (x h k : E) (ha : DifferentiableAt ℝ a x) :
    fderiv ℝ (fun w => a w k) x h = fderiv ℝ a x h k := by
  have hd := ha.hasFDerivAt.clm_apply (hasFDerivAt_const (x := x) k)
  rw [hd.fderiv]
  change a x 0 + fderiv ℝ a x h k = _
  rw [map_zero, zero_add]

theorem blowupNorthChartLineCommutator (b : ℝ) (hb : 0 < b)
    (g : (ℂ × ℂ) → ℂ) (hg : ContDiff ℝ ∞ g) (v h k : ℂ × ℂ) :
    blowupChartLineCommutator b northBlowupFrom (g • blowupNorthChartUnitSection) h k v =
      (-Complex.I * (2 * Real.pi *
        localBlowupTwoFormChart (localBlowupCompactTwoForm b) northBlowupFrom v ![h,k] : ℝ)) •
          (g v • blowupNorthChartUnitSection v) := by
  have he : ContDiff ℝ ∞ (fun w => (blowupNorthChartUnitSection w).val) :=
    tautologicalNorthUnitValue_smooth.comp contDiff_fst
  have ha := blowupChartConnectionForm_north_smooth b hb
  rw [blowupChartLineCommutator_unit b northBlowupFrom blowupNorthChartUnitSection
    (blowupChartConnectionForm b northBlowupFrom) g v h k he ha hg
      (blowupNorthChartUnitSection_connection b)]
  have hd := blowupChartConnectionForm_north_antisymmetric b hb v h k
  rw [covector_evaluation_fderiv _ v h k (ha.differentiable (by simp) v),
    covector_evaluation_fderiv _ v k h (ha.differentiable (by simp) v)] at hd
  rw [hd, smul_smul]
  congr 1
  push_cast
  ring

theorem blowupSouthChartLineCommutator (b : ℝ) (hb : 0 < b)
    (g : (ℂ × ℂ) → ℂ) (hg : ContDiff ℝ ∞ g) (v h k : ℂ × ℂ) :
    blowupChartLineCommutator b southBlowupFrom (g • blowupSouthChartUnitSection) h k v =
      (-Complex.I * (2 * Real.pi *
        localBlowupTwoFormChart (localBlowupCompactTwoForm b) southBlowupFrom v ![h,k] : ℝ)) •
          (g v • blowupSouthChartUnitSection v) := by
  have he : ContDiff ℝ ∞ (fun w => (blowupSouthChartUnitSection w).val) :=
    tautologicalSouthUnitValue_smooth.comp contDiff_fst
  have ha := blowupChartConnectionForm_south_smooth b hb
  rw [blowupChartLineCommutator_unit b southBlowupFrom blowupSouthChartUnitSection
    (blowupChartConnectionForm b southBlowupFrom) g v h k he ha hg
      (blowupSouthChartUnitSection_connection b)]
  have hd := blowupChartConnectionForm_south_antisymmetric b hb v h k
  rw [covector_evaluation_fderiv _ v h k (ha.differentiable (by simp) v),
    covector_evaluation_fderiv _ v k h (ha.differentiable (by simp) v)] at hd
  rw [hd, smul_smul]
  congr 1
  push_cast
  ring

end KnotHolonomy.Dots.Development.ImmersedCobordism
