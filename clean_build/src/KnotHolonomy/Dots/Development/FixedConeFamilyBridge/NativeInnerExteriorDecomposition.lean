import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorL2Return

/-!
# Exact bounded inner/exterior reconstruction in the original native H

The fixed smooth radial cutoff equals one on its genuine positive core tube.
Its exact complement is therefore recovered by the unchanged exterior L²
forward and return maps.  This identity has no regularity or compactness
hypothesis and applies to every original native L² vector.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge
open SphereIntegration ReferenceConnection SU2OneForm SpatialHessian

theorem nativeInnerCoreRadius_le_tube (K : Representative) :
    nativeInnerCutoffCoreRadius K ≤ tubeRadius K :=
  ((nativeInnerCutoffCoreRadius_lt_inner K).trans
    ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le

/-- The actual exterior forward map at the unchanged inner cutoff's core. -/
def nativeCoreExteriorForward (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    H K nu →L[ℝ] RealSpatialL2 :=
  nativeExteriorForwardL2 K hnu z₀ (nativeInnerCutoffCoreRadius_pos K)
    (nativeInnerCoreRadius_le_tube K)

/-- The actual bounded inverse return for that same genuine core radius. -/
def nativeCoreExteriorReturn (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    RealSpatialL2 →L[ℝ] H K nu :=
  nativeExteriorReturnL2 K hnu z₀ (nativeInnerCutoffCoreRadius_pos K)
    (nativeInnerCoreRadius_le_tube K)

theorem nativeCoreExteriorReturn_remainder (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (u : H K nu) :
    nativeCoreExteriorReturn K hnu z₀
      (nativeCoreExteriorForward K hnu z₀ (u - nativeInnerRadialL2 K nu u)) =
      u - nativeInnerRadialL2 K nu u :=
  nativeExteriorReturnL2_forward K hnu z₀ (nativeInnerCutoffCoreRadius_pos K)
    (nativeInnerCoreRadius_le_tube K) (u - nativeInnerRadialL2 K nu u)
    (nativeInnerRadialL2_remainder_ae_zero K nu u)

/-- Exact bounded decomposition of the identity on the original H carrier. -/
theorem nativeInnerExterior_identity (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) :
    ContinuousLinearMap.id ℝ (H K nu) = nativeInnerRadialL2 K nu +
      (nativeCoreExteriorReturn K hnu z₀).comp
        ((nativeCoreExteriorForward K hnu z₀).comp
          (ContinuousLinearMap.id ℝ (H K nu) - nativeInnerRadialL2 K nu)) := by
  ext u : 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_apply, sub_apply]
  rw [nativeCoreExteriorReturn_remainder]
  abel

/-- The same literal decomposition for any bounded map into native H,
displayed as sums and differences suited to compact-operator composition. -/
theorem nativeInnerExterior_value
    {D : Type*} [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) (V : D →L[ℝ] H K nu) :
    V = (nativeInnerRadialL2 K nu).comp V +
      (nativeCoreExteriorReturn K hnu z₀).comp
        ((nativeCoreExteriorForward K hnu z₀).comp V -
          (nativeCoreExteriorForward K hnu z₀).comp ((nativeInnerRadialL2 K nu).comp V)) := by
  ext u : 1
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, ← map_sub]
  rw [nativeCoreExteriorReturn_remainder]
  abel

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
