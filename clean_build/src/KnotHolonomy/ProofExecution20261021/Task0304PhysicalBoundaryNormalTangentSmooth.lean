import KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
import KnotHolonomy.Geometry.OrientedSphereChart
import KnotHolonomy.Dots.SharedGeometry
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalBoundaryNormalTangentSmooth

open KnotHolonomy.Geometry
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open Manifold
open scoped Manifold ContDiff

private theorem finalBoundary_mul_circleExp_hasDerivAt
    (m : ℕ) (hm : 0 < m) (z : Circle) :
    HasDerivAt (fun r : ℝ => finalBoundary m hm (z * Circle.exp r))
      (boundaryAngularTangent m hm z) 0 := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective z
  have hshift : HasDerivAt (fun r : ℝ => a + r) (1 : ℝ) 0 :=
    (hasDerivAt_const_add_iff
      (f := fun r : ℝ => r) (f' := (1 : ℝ)) (x := (0 : ℝ)) a).2
      (hasDerivAt_id (𝕜 := ℝ) (0 : ℝ))
  have hu : HasDerivAt
      (fun u : ℝ => finalBoundary m hm (Circle.exp u))
      (boundaryAngularTangent m hm z) (a + 0) := by
    simpa only [add_zero, ha] using
      (finalBoundary_circleExp_hasDerivAt m hm a)
  have hh := hu.scomp (0 : ℝ) hshift
  simpa only [Function.comp_def, Circle.exp_add, ha, one_smul] using hh

private theorem boundary_tangent_eq_fderiv (m : ℕ) (hm : 0 < m) (z : Circle) :
    deriv (fun r : ℝ => OrientedSphereChart.ambientMap
      (finalBoundary m hm (z * Circle.exp r))) 0 =
    (fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z))
      (boundaryAngularTangent m hm z) := by
  have hc := finalBoundary_mul_circleExp_hasDerivAt m hm z
  have hOuter :=
    (OrientedSphereChart.hasFDerivAt_ambientMap
      (finalBoundary m hm (z * Circle.exp (0 : ℝ)))).differentiableAt.hasFDerivAt
  have hComp := hOuter.comp_hasDerivAt (0 : ℝ) hc
  simpa only [Function.comp_def, Circle.exp_zero, mul_one] using hComp.deriv

theorem physical_boundary_normal_tangent_contMDiff (m : ℕ) (hm : 0 < m) :
  ContMDiff (𝓡 1) 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4) ∞
    (fun z : Circle =>
      (fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z))
        (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))) ∧
  ContMDiff (𝓡 1) 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4) ∞
    (fun z : Circle =>
      deriv (fun r : ℝ => OrientedSphereChart.ambientMap
        (finalBoundary m hm (z * Circle.exp r))) 0) := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  have hEval : ContDiff ℝ ∞
      (fun p : Space × Space =>
        (fderiv ℝ OrientedSphereChart.ambientMap p.1) p.2) :=
    (OrientedSphereChart.ambientMap_contDiff).contDiff_fderiv_apply (by simp)
  have hBoundary : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (finalBoundary m hm) :=
    finalBoundary_contMDiff m hm
  have hNormal : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞
      (fun z : Circle => positiveUnitNormal m hm (positiveBoundaryCircle m hm z)) :=
    (positiveUnitNormal_contMDiff m hm).comp (positiveBoundaryCircle_contMDiff m hm)
  have hNpair : ContMDiff (𝓡 1) 𝓘(ℝ, Space × Space) ∞
      (fun z : Circle =>
        (finalBoundary m hm z, positiveUnitNormal m hm (positiveBoundaryCircle m hm z))) :=
    hBoundary.prodMk_space hNormal
  have hN : ContMDiff (𝓡 1) 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4) ∞
      (fun z : Circle =>
        (fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z))
          (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))) :=
    hEval.comp_contMDiff hNpair
  have hAngular : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (boundaryAngularTangent m hm) :=
    boundaryAngularTangent_contMDiff m hm
  have hTpair : ContMDiff (𝓡 1) 𝓘(ℝ, Space × Space) ∞
      (fun z : Circle => (finalBoundary m hm z, boundaryAngularTangent m hm z)) :=
    hBoundary.prodMk_space hAngular
  have hT0 : ContMDiff (𝓡 1) 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4) ∞
      (fun z : Circle =>
        (fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z))
          (boundaryAngularTangent m hm z)) :=
    hEval.comp_contMDiff hTpair
  have hTmap :
      (fun z : Circle =>
        deriv (fun r : ℝ => OrientedSphereChart.ambientMap
          (finalBoundary m hm (z * Circle.exp r))) 0) =
      (fun z : Circle =>
        (fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z))
          (boundaryAngularTangent m hm z)) := by
    funext z
    exact boundary_tangent_eq_fderiv m hm z
  refine ⟨hN, ?_⟩
  rw [hTmap]
  exact hT0

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalBoundaryNormalTangentSmooth
