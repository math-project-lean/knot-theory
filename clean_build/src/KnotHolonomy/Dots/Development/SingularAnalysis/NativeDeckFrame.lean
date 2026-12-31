import KnotHolonomy.Dots.Development.SingularAnalysis.NativeDeckRotation
import KnotHolonomy.Dots.Development.SphereIntegration.TubeCartesianExtension

/-! Literal tangent rotation of the actual true-speed Cartesian source frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry
open SphereIntegration ReferenceConnection CompatibleCover

/-- Actual Cartesian entries of the already defined orthogonal normal rotation. -/
theorem normalRotation_coordinates (c : Circle) (z : E2) :
    normalRotation c z = WithLp.toLp 2
      ![(c : ℂ).re*z 0-(c : ℂ).im*z 1,(c : ℂ).im*z 0+(c : ℂ).re*z 1] := by
  apply normalComplexCLM_injective
  rw [normalRotation_complex]
  change (c : ℂ) * Complex.orthonormalBasisOneI.repr.symm z =
    Complex.orthonormalBasisOneI.repr.symm _
  rw [Complex.orthonormalBasisOneI_repr_symm_apply, Complex.orthonormalBasisOneI_repr_symm_apply]
  apply Complex.ext
  all_goals simp [Complex.mul_re, Complex.mul_im]
  all_goals ring

/-- The actual longitude tangent is fixed, with its original speed retained. -/
theorem nativeDeckRotation_longitude (K : Representative) (c : Circle) (x : nativeTubeSourceOpen K) :
    mfderiv sourceModel sourceModel (nativeDeckRotation K c) x (nativeTubeCartesianFrame K x 0) =
      nativeTubeCartesianFrame K (nativeDeckRotation K c x) 0 := by
  apply (nativeTubeSourceDerivativeEquiv K (nativeDeckRotation K c x)).injective
  rw [nativeDeckRotation_mfderiv, nativeTubeCartesianFrame_inclusion, nativeTubeCartesianFrame_inclusion]
  simp [tubeCartesianSourceFrame, nativeDeckRotation, sourceDeckRotation]

/-- First Cartesian normal tangent transforms by the actual rotation column. -/
theorem nativeDeckRotation_normal_one (K : Representative) (c : Circle) (x : nativeTubeSourceOpen K) :
    mfderiv sourceModel sourceModel (nativeDeckRotation K c) x (nativeTubeCartesianFrame K x 1) =
      (c : ℂ).re • nativeTubeCartesianFrame K (nativeDeckRotation K c x) 1 +
        (c : ℂ).im • nativeTubeCartesianFrame K (nativeDeckRotation K c x) 2 := by
  apply (nativeTubeSourceDerivativeEquiv K (nativeDeckRotation K c x)).injective
  rw [nativeDeckRotation_mfderiv, map_add, map_smul, map_smul]
  simp only [nativeTubeCartesianFrame_inclusion, tubeCartesianSourceFrame,
    Matrix.cons_val_one, Matrix.cons_val_two]
  apply Prod.ext
  · change (0 : EuclideanSpace ℝ (Fin 1)) = (c : ℂ).re • (0 : EuclideanSpace ℝ (Fin 1)) + (c : ℂ).im • 0
    simp
  · change normalRotation c (EuclideanSpace.single 0 1) =
      (c : ℂ).re • EuclideanSpace.single 0 1 + (c : ℂ).im • EuclideanSpace.single 1 1
    ext j
    fin_cases j <;> simp [normalRotation_coordinates]

/-- Second Cartesian normal tangent transforms by the actual rotation column. -/
theorem nativeDeckRotation_normal_two (K : Representative) (c : Circle) (x : nativeTubeSourceOpen K) :
    mfderiv sourceModel sourceModel (nativeDeckRotation K c) x (nativeTubeCartesianFrame K x 2) =
      -(c : ℂ).im • nativeTubeCartesianFrame K (nativeDeckRotation K c x) 1 +
        (c : ℂ).re • nativeTubeCartesianFrame K (nativeDeckRotation K c x) 2 := by
  apply (nativeTubeSourceDerivativeEquiv K (nativeDeckRotation K c x)).injective
  rw [nativeDeckRotation_mfderiv, map_add, map_smul, map_smul]
  simp only [nativeTubeCartesianFrame_inclusion, tubeCartesianSourceFrame,
    Matrix.cons_val_one, Matrix.cons_val_two]
  apply Prod.ext
  · change (0 : EuclideanSpace ℝ (Fin 1)) = -(c : ℂ).im • (0 : EuclideanSpace ℝ (Fin 1)) + (c : ℂ).re • 0
    simp
  · change normalRotation c (EuclideanSpace.single 1 1) =
      -(c : ℂ).im • EuclideanSpace.single 0 1 + (c : ℂ).re • EuclideanSpace.single 1 1
    ext j
    fin_cases j <;> simp [normalRotation_coordinates]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
