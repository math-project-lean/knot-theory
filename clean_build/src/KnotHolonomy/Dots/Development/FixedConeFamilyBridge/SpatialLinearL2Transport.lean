import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialWeakPairing
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Actual L² pullback by a genuine invertible linear coordinate change

The unchanged Euclidean volume is rescaled by the actual determinant.  The
literal composition representative is a bounded linear isomorphism on the
existing physical L² carrier.  No isometry or volume preservation is asserted
for a general frozen native coordinate change.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open SingularAnalysis SU2OneForm SpatialHessian FixedConeBridge

/-- Exact volume scaling of the actual linear coordinate change. -/
theorem spatialLinear_map_volume (e : Spatial ≃L[ℝ] Spatial) :
    Measure.map e (volume : Measure Spatial) =
      ENNReal.ofReal |(LinearMap.det e.toLinearEquiv.toLinearMap)⁻¹| • volume :=
  Measure.map_linearMap_addHaar_eq_smul_addHaar volume e.toLinearEquiv.isUnit_det'.ne_zero

/-- The actual map preserves null sets in the direction required to
transport equality of L² representatives. -/
theorem spatialLinear_quasiMeasurePreserving (e : Spatial ≃L[ℝ] Spatial) :
    Measure.QuasiMeasurePreserving e (volume : Measure Spatial) volume :=
  Measure.ContinuousLinearMap.quasiMeasurePreserving volume e.toContinuousLinearMap
    e.toLinearEquiv.isUnit_det'.ne_zero

private theorem spatialLinearMapMeasurePreserving (e : Spatial ≃L[ℝ] Spatial) :
    MeasurePreserving e (volume : Measure Spatial) (Measure.map e volume) :=
  ⟨e.continuous.measurable, rfl⟩

/-- Literal precomposition on the existing physical L² carrier, with the
proved determinant bound supplying continuity. -/
def spatialLinearPullback (e : Spatial ≃L[ℝ] Spatial) : RealSpatialL2 →L[ℝ] RealSpatialL2 :=
  (Lp.compMeasurePreservingₗᵢ ℝ e (spatialLinearMapMeasurePreserving e)).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (spatialLinear_map_volume e).le)

/-- The L² operator has precisely the expected actual composition
representative almost everywhere for unchanged Euclidean volume. -/
theorem spatialLinearPullback_ae (e : Spatial ≃L[ℝ] Spatial) (u : RealSpatialL2) :
    spatialLinearPullback e u =ᵐ[volume] fun x => u (e x) :=
  (Lp.coeFn_compMeasurePreserving
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (spatialLinear_map_volume e).le u)
    (spatialLinearMapMeasurePreserving e)).trans
      ((spatialLinearMapMeasurePreserving e).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
          (spatialLinear_map_volume e).le u))

/-- Explicit finite determinant bound on the actual pullback operator. -/
theorem spatialLinearPullback_norm_le (e : Spatial ≃L[ℝ] Spatial) (u : RealSpatialL2) :
    ‖spatialLinearPullback e u‖ ≤
      (ENNReal.ofReal |(LinearMap.det e.toLinearEquiv.toLinearMap)⁻¹|).toReal ^
        (1 / (2 : ℝ≥0∞)).toReal * ‖u‖ := by
  change ‖Lp.compMeasurePreserving e (spatialLinearMapMeasurePreserving e)
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (spatialLinear_map_volume e).le u)‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  let T : RealSpatialL2 →L[ℝ] Lp RealForm 2 (Measure.map e (volume : Measure Spatial)) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (spatialLinear_map_volume e).le
  have hT : ‖T‖ ≤
      (ENNReal.ofReal |(LinearMap.det e.toLinearEquiv.toLinearMap)⁻¹|).toReal ^
        (1 / (2 : ℝ≥0∞)).toReal :=
    Lp.norm_LpToLpOfMeasureLeSMul_le (E := RealForm) (p := 2)
      ENNReal.ofReal_ne_top (spatialLinear_map_volume e).le
  exact (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg u))

/-- The inverse coordinate change is the actual inverse L² map. -/
theorem spatialLinearPullback_symm (e : Spatial ≃L[ℝ] Spatial) (u : RealSpatialL2) :
    spatialLinearPullback e.symm (spatialLinearPullback e u) = u := by
  apply Lp.ext
  filter_upwards [spatialLinearPullback_ae e.symm (spatialLinearPullback e u),
    (spatialLinear_quasiMeasurePreserving e.symm).ae_eq_comp (spatialLinearPullback_ae e u)]
      with x h1 h2
  exact h1.trans (h2.trans (congrArg u (e.apply_symm_apply x)))

/-- Actual bounded linear equivalence on physical L², keeping all original
carriers and the genuine coordinate-change inverse. -/
def spatialLinearL2Equiv (e : Spatial ≃L[ℝ] Spatial) : RealSpatialL2 ≃L[ℝ] RealSpatialL2 :=
  { toLinearEquiv := {
      toLinearMap := (spatialLinearPullback e).toLinearMap
      invFun := spatialLinearPullback e.symm
      left_inv := spatialLinearPullback_symm e
      right_inv := fun u => by
        change spatialLinearPullback e (spatialLinearPullback e.symm u) = u
        simpa only [ContinuousLinearEquiv.symm_symm] using spatialLinearPullback_symm e.symm u }
    continuous_toFun := (spatialLinearPullback e).continuous
    continuous_invFun := (spatialLinearPullback e.symm).continuous }

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
