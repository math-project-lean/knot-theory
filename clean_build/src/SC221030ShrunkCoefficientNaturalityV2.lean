import SC221030ActualAffineShrinkV3
import SC221030ActualGluedNativeExteriorV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
def shrunkCoefficient (m k : ℕ)
 (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ) (e : ℝ)
 (y : IF01.Coordinates m) :=
 (alpha (affineInnerShrink m e y)).compContinuousLinearMap (fderiv ℝ (affineInnerShrink m e) y)

theorem shrunk_coefficient_smooth (m k : ℕ)
 (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
 (ha : ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex m)) (e : ℝ) :
 ContDiffOn ℝ ∞ (shrunkCoefficient m k alpha e)
   ((affineInnerShrink m e) ⁻¹' interior (IF01.coordinateSimplex m)) := by
 let O := (affineInnerShrink m e) ⁻¹' interior (IF01.coordinateSimplex m)
 have hO : IsOpen O := isOpen_interior.preimage (affine_inner_shrink_smooth m e).continuous
 have hf : ContDiffOn ℝ ∞ (affineInnerShrink m e) O := (affine_inner_shrink_smooth m e).contDiffOn
 exact SC01.contDiffOn_alternatingPullback
   ((ha.mono interior_subset).comp hf (fun _ h => h))
   (hf.fderiv_of_isOpen (m:=∞) hO (by simp))

theorem shrunk_coefficient_D (m k : ℕ)
 (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
 (beta : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin (k+1)]→L[ℝ] ℂ)
 (ha : ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex m))
 (hD : ∀ z ∈ interior (IF01.coordinateSimplex m),
   extDerivWithin alpha (interior (IF01.coordinateSimplex m)) z = beta z)
 (e : ℝ) (z : IF01.Coordinates m)
 (hz : z ∈ (affineInnerShrink m e) ⁻¹' interior (IF01.coordinateSimplex m)) :
 extDerivWithin (shrunkCoefficient m k alpha e)
   ((affineInnerShrink m e) ⁻¹' interior (IF01.coordinateSimplex m)) z =
 shrunkCoefficient m (k+1) beta e z := by
 let f := affineInnerShrink m e
 let O := f ⁻¹' interior (IF01.coordinateSimplex m)
 have hO : IsOpen O := isOpen_interior.preimage (affine_inner_shrink_smooth m e).continuous
 have hf : ContDiffOn ℝ ∞ f O := (affine_inner_shrink_smooth m e).contDiffOn
 have hm : MapsTo f O (interior (IF01.coordinateSimplex m)) := fun _ h => h
 have hfd (y : IF01.Coordinates m) (hy : y ∈ O) : fderivWithin ℝ f O y = fderiv ℝ f y :=
   fderivWithin_eq_fderiv (hO.uniqueDiffOn y hy) ((affine_inner_shrink_smooth m e).differentiable (by simp) y)
 have he : EqOn (shrunkCoefficient m k alpha e)
   (fun y => (alpha (f y)).compContinuousLinearMap (fderivWithin ℝ f O y)) O := by
   intro y hy
   dsimp only [shrunkCoefficient]
   rw [hfd y hy]
 have hc : z ∈ closure (interior O) := by rw [hO.interior_eq]; exact subset_closure hz
 change extDerivWithin (shrunkCoefficient m k alpha e) O z = _
 rw [extDerivWithin_congr' he hz]
 have h := extDerivWithin_pullback
   (((ha.mono interior_subset) (f z) (hm hz)).differentiableWithinAt (by simp))
   (hf z hz) (by simp) hO.uniqueDiffOn hc hz hm
 rw [hD (f z) (hm hz), hfd z hz] at h
 exact h
#print axioms shrunkCoefficient
#print axioms shrunk_coefficient_smooth
#print axioms shrunk_coefficient_D
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
