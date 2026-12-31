import KnotHolonomy.Handoff20261011.NativeCompactDegreeEnergy
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeZeroFormL2

/-!
# The literal gauge-degree projection in the original native L2 space

This is the coordinate-zero projection on the existing four-component physical
fiber, followed by its actual L2 lift for the unchanged patched cone measure.
It agrees with the previously constructed compact smooth zero-degree map.
No Hessian-domain preservation or scalar gauge equation is assumed or claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.NativeDegreeZeroL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm NativeCompactDegreeEnergy

/-- Select the actual gauge coefficient and use the existing isometric inclusion. -/
def fiberDegreeZero : RealForm →L[ℝ] RealForm :=
  zeroFormInclusion.comp (PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) 0)

@[simp] theorem fiberDegreeZero_apply (u : RealForm) :
    fiberDegreeZero u = zeroFormInclusion (u 0) := rfl

/-- Pointwise contraction in the unchanged physical Hilbert fiber norm. -/
theorem fiberDegreeZero_norm_le (u : RealForm) : ‖fiberDegreeZero u‖ ≤ ‖u‖ := by
  rw [fiberDegreeZero_apply, zeroFormInclusion_norm]
  exact PiLp.norm_apply_le u 0

@[simp] theorem fiberDegreeZero_idempotent (u : RealForm) :
    fiberDegreeZero (fiberDegreeZero u) = fiberDegreeZero u := by
  change zeroFormInclusion ((zeroFormInclusion (u 0)) 0) = zeroFormInclusion (u 0)
  rfl

/-- Actual bounded gauge-degree projection on the pre-existing L2 quotient. -/
def nativeDegreeZeroH (K : Representative) (nu : ℝ) : H K nu →L[ℝ] H K nu :=
  fiberDegreeZero.compLpL 2 (patchedConeMeasure K nu)

/-- The L2 map has the literal pointwise projection as its a.e. representative. -/
theorem nativeDegreeZeroH_ae (K : Representative) (nu : ℝ) (u : H K nu) :
    nativeDegreeZeroH K nu u =ᵐ[patchedConeMeasure K nu]
      fun p => fiberDegreeZero (u p) :=
  fiberDegreeZero.coeFn_compLpL u

/-- The original L2 norm decreases under the actual gauge-degree projection. -/
theorem nativeDegreeZeroH_norm_le (K : Representative) (nu : ℝ) (u : H K nu) :
    ‖nativeDegreeZeroH K nu u‖ ≤ ‖u‖ := by
  have hf : ‖fiberDegreeZero‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa only [one_mul] using fiberDegreeZero_norm_le v
  calc
    ‖nativeDegreeZeroH K nu u‖ ≤ ‖fiberDegreeZero‖ * ‖u‖ :=
      fiberDegreeZero.norm_compLp_le u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg u)
    _ = ‖u‖ := one_mul _

@[simp] theorem nativeDegreeZeroH_idempotent (K : Representative) (nu : ℝ)
    (u : H K nu) :
    nativeDegreeZeroH K nu (nativeDegreeZeroH K nu u) = nativeDegreeZeroH K nu u := by
  apply Lp.ext
  filter_upwards [nativeDegreeZeroH_ae K nu (nativeDegreeZeroH K nu u),
    nativeDegreeZeroH_ae K nu u] with p hp hq
  rw [hp, hq, fiberDegreeZero_idempotent]

/-- The original compact smooth projection and actual L2 projection agree. -/
theorem nativeDegreeZeroH_compactCoreToH (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (u : compactSmoothCore K nu z₀) :
    nativeDegreeZeroH K nu (compactCoreToH K z₀ hnu u) =
      compactCoreToH K z₀ hnu (compactDegreeZero K hnu z₀ u) := by
  apply Lp.ext
  filter_upwards [nativeDegreeZeroH_ae K nu (compactCoreToH K z₀ hnu u),
    toH_ae K nu z₀ (smoothNativeField K u.val)
      (smoothNativeField_memL2 K hnu z₀ u.val u.property),
    toH_ae K nu z₀ (smoothNativeField K (compactDegreeZero K hnu z₀ u).val)
      (smoothNativeField_memL2 K hnu z₀ (compactDegreeZero K hnu z₀ u).val
        (compactDegreeZero K hnu z₀ u).property)] with p hp hu hpu
  change (compactCoreToH K z₀ hnu u) p =
    fieldCoordinates K nu z₀ (smoothNativeField K u.val) p at hu
  change (compactCoreToH K z₀ hnu (compactDegreeZero K hnu z₀ u)) p =
    fieldCoordinates K nu z₀ (smoothNativeField K (compactDegreeZero K hnu z₀ u).val) p at hpu
  rw [hp, hu, hpu]
  rfl

end KnotHolonomy.Handoff20261011.NativeDegreeZeroL2
