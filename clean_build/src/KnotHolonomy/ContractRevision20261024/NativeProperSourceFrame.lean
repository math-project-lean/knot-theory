import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceMeasure
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
The actual compact punctured source has a genuine smooth coordinate frame:
pull back the ambient E2 constant frame through its original inclusion.
The reference area evaluates to one in this frame, and the original finite
area measure integrates every continuous density on this SAME carrier.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold MeasureTheory Function
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeProperSourceFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism

variable {K : Representative} (d : ImmersedDisk K)

def sourceDerivativeEquiv (p : PuncturedSource d) : TangentSpace (𝓡∂ 2) p ≃L[ℝ] E2 :=
  (LinearEquiv.ofBijective (properSourceInclusionDifferential d p).toLinearMap
    ⟨properSourceInclusionDifferential_injective d p,
      properSourceInclusionDifferential_surjective d p⟩).toContinuousLinearEquiv

theorem sourceDerivativeEquiv_apply (p : PuncturedSource d) (v : TangentSpace (𝓡∂ 2) p) :
    sourceDerivativeEquiv d p v = properSourceInclusionDifferential d p v := rfl

theorem sourceInclusion_mfderiv_isInvertible (p : PuncturedSource d) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (Subtype.val : PuncturedSource d → E2) p).IsInvertible := by
  have h : (properSourceInclusionDifferential d p).IsInvertible :=
    ⟨sourceDerivativeEquiv d p, ContinuousLinearMap.ext (sourceDerivativeEquiv_apply d p)⟩
  simpa only [properSourceInclusionDifferential, mvfderiv,
    ContinuousLinearMap.isInvertible_equiv_comp] using h

def sourceCoordinateField (u : E2) (p : PuncturedSource d) : TangentSpace (𝓡∂ 2) p :=
  (sourceDerivativeEquiv d p).symm u

theorem sourceCoordinateField_velocity (u : E2) (p : PuncturedSource d) :
    properSourceInclusionDifferential d p (sourceCoordinateField d u p) = u :=
  (sourceDerivativeEquiv d p).apply_symm_apply u

theorem sourceCoordinateField_eq_mpullback (u : E2) :
    sourceCoordinateField d u = VectorField.mpullback (𝓡∂ 2) 𝓘(ℝ, E2)
      (Subtype.val : PuncturedSource d → E2)
      (fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) := by
  funext p
  apply (sourceDerivativeEquiv d p).injective
  rw [sourceDerivativeEquiv_apply, sourceCoordinateField_velocity,
    sourceDerivativeEquiv_apply, VectorField.mpullback_apply]
  change u = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E2))
    ((mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (Subtype.val : PuncturedSource d → E2) p)
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (Subtype.val : PuncturedSource d → E2) p).inverse
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E2)).symm u)))
  rw [(sourceInclusion_mfderiv_isInvertible d p).self_apply_inverse]
  exact ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E2)).apply_symm_apply u).symm

theorem sourceCoordinateField_smooth (u : E2) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (T% (sourceCoordinateField d u)) := by
  rw [sourceCoordinateField_eq_mpullback]
  intro p
  have hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
      (fun x => (⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u⟩ :
        TangentBundle 𝓘(ℝ, E2) E2)) (p : E2) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hu.mpullback_vectorField_preimage (puncturedSource_inclusion_smooth d p)
    (sourceInclusion_mfderiv_isInvertible d p) (by simp)

def sourceCoordinateFrame (p : PuncturedSource d) (i : Fin 2) : TangentSpace (𝓡∂ 2) p :=
  sourceCoordinateField d (EuclideanSpace.basisFun (Fin 2) ℝ i) p

theorem sourceCoordinateFrame_area (p : PuncturedSource d) :
    properSourceReferenceArea d p (sourceCoordinateFrame d p) = 1 := by
  unfold properSourceReferenceArea
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : (fun i => properSourceInclusionDifferential d p (sourceCoordinateFrame d p i)) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    funext i
    exact sourceCoordinateField_velocity d _ p
  change physicalSourceArea (fun i => properSourceInclusionDifferential d p (sourceCoordinateFrame d p i)) = 1
  rw [he, physicalSourceArea_basis]

theorem sourceFormRatio_coordinateFrame (p : PuncturedSource d)
    (α : (TangentSpace (𝓡∂ 2) p) [⋀^Fin 2]→L[ℝ] ℝ) :
    properSourceFormRatio d p α = α (sourceCoordinateFrame d p) := by
  have h := properSourceFormRatio_any_frame d p α (sourceCoordinateFrame d p)
    (by rw [sourceCoordinateFrame_area]; exact one_ne_zero)
  simpa only [sourceCoordinateFrame_area, div_one] using h.symm

/-- This is the literal original finite area measure and compact source,
with continuity as a generic helper input, not an original contract input. -/
theorem properSource_continuous_integrable {f : PuncturedSource d → ℝ}
    (hf : Continuous f) : Integrable f (properSourceAreaMeasure d) := by
  let : CompactSpace (PuncturedSource d) := isCompact_iff_compactSpace.mp
    (puncturedDomain_isCompact (punctureGeometry d).center (punctureGeometry d).radius)
  let : IsFiniteMeasure (properSourceAreaMeasure d) :=
    (isFiniteMeasure_iff _).mpr (properSourceAreaMeasure_finite d)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

end KnotHolonomy.ContractRevision20261024.NativeProperSourceFrame
