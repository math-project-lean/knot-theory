import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupFiberIntegral
import KnotHolonomy.Dots.Development.ImmersedCobordism.SourceSheetChartRegularity

/-! # Genuine reference area on the unchanged punctured disk source -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def physicalSourceArea : E2 [⋀^Fin 2]→L[ℝ] ℝ :=
  exceptionalComplexArea.compContinuousLinearMap Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem physicalSourceArea_apply (v : Fin 2 → E2) :
    physicalSourceArea v = (v 0) 0 * (v 1) 1 - (v 0) 1 * (v 1) 0 := by
  rw [physicalSourceArea, ContinuousAlternatingMap.compContinuousLinearMap_apply, exceptionalComplexArea_apply]
  simp [Complex.orthonormalBasisOneI_repr_symm_apply]

theorem physicalSourceArea_basis : physicalSourceArea (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis = 1 := by
  rw [physicalSourceArea_apply]
  norm_num [EuclideanSpace.basisFun_apply]

theorem physicalSourceArea_map (L : E2 →L[ℝ] E2) (v : Fin 2 → E2) :
    physicalSourceArea (L ∘ v) = LinearMap.det L.toLinearMap * physicalSourceArea v := by
  have he : physicalSourceArea.toAlternatingMap = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det := by
    have h := physicalSourceArea.toAlternatingMap.eq_smul_basis_det (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    change physicalSourceArea.toAlternatingMap = physicalSourceArea (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis • _ at h
    rw [physicalSourceArea_basis, one_smul] at h
    exact h
  change physicalSourceArea.toAlternatingMap (L ∘ v) = LinearMap.det L.toLinearMap * physicalSourceArea.toAlternatingMap v
  rw [he]
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det_comp L.toLinearMap v

abbrev ProperSourceTwoForm (d : ImmersedDisk K) :=
  ∀ p : PuncturedSource d, (TangentSpace (𝓡∂ 2) p) [⋀^Fin 2]→L[ℝ] ℝ

def properSourceInclusionDifferential (d : ImmersedDisk K) (p : PuncturedSource d) : TangentSpace (𝓡∂ 2) p →L[ℝ] E2 :=
  mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p

theorem properSourceInclusionDifferential_injective (d : ImmersedDisk K) (p : PuncturedSource d) :
    Injective (properSourceInclusionDifferential d p) := by
  unfold properSourceInclusionDifferential mvfderiv
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E2)).injective.comp
    (((puncturedSource_inclusion_immersion d).isDiffImmersionAt (by simp) p).mfderiv_injective)

theorem properSourceInclusionDifferential_surjective (d : ImmersedDisk K) (p : PuncturedSource d) :
    Surjective (properSourceInclusionDifferential d p) :=
  LinearMap.surjective_of_injective (f := (properSourceInclusionDifferential d p).toLinearMap)
    (properSourceInclusionDifferential_injective d p)

def properSourceReferenceArea (d : ImmersedDisk K) (p : PuncturedSource d) :
    (TangentSpace (𝓡∂ 2) p) [⋀^Fin 2]→L[ℝ] ℝ :=
  physicalSourceArea.compContinuousLinearMap (properSourceInclusionDifferential d p)

theorem properSourceReferenceArea_ne_zero (d : ImmersedDisk K) (p : PuncturedSource d) :
    properSourceReferenceArea d p ≠ 0 := by
  intro hz
  have hs := properSourceInclusionDifferential_surjective d p
  choose w hw using (fun i : Fin 2 => hs ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i))
  have h := congrArg (fun A => A w) hz
  change physicalSourceArea (fun i => properSourceInclusionDifferential d p (w i)) = 0 at h
  rw [funext hw, physicalSourceArea_basis] at h
  exact one_ne_zero h

end KnotHolonomy.Dots.Development.ImmersedCobordism
