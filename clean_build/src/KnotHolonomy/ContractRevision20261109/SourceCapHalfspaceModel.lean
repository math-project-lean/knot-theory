import KnotHolonomy.ContractRevision20261109.SourceCapFullDiskSmoothTransition

/-!
An explicit SAME-coordinate conversion from the actual cap-surface/normal
product model H^2 × R^2 to the standard H^4. The first coordinate is the
original cap boundary coordinate, so no boundary or normal orientation is
changed. Both directions are smooth by literal continuous linear maps.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapHalfspaceModel
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SurfaceLocalGeometry

abbrev NativeCapHalfspace := ModelProd (EuclideanHalfSpace 2) E2
abbrev NativeCapProductModel := boundaryModel.prod 𝓘(ℝ,E2)

def nativeCapModelCoordinates : (E2 × E2) ≃L[ℝ] E4 :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)).symm

theorem nativeCapModelCoordinates_first (a : E2 × E2) :
    nativeCapModelCoordinates a 0=a.1 0 := rfl

def nativeCapHalfspaceHomeomorph : NativeCapHalfspace ≃ₜ EuclideanHalfSpace 4 where
  toFun a := ⟨nativeCapModelCoordinates (a.1.val,a.2),by
    rw [nativeCapModelCoordinates_first]
    exact a.1.property⟩
  invFun w := (⟨(nativeCapModelCoordinates.symm w.val).1,by
    have h := congrArg (fun v : E4 => v 0) (nativeCapModelCoordinates.apply_symm_apply w.val)
    rw [nativeCapModelCoordinates_first] at h
    rw [h]
    exact w.property⟩,(nativeCapModelCoordinates.symm w.val).2)
  left_inv a := by
    apply ModelProd.ext
    · apply Subtype.ext
      exact congrArg (fun z : E2 × E2 => z.1)
        (nativeCapModelCoordinates.symm_apply_apply (a.1.val,a.2))
    · exact congrArg (fun z : E2 × E2 => z.2)
        (nativeCapModelCoordinates.symm_apply_apply (a.1.val,a.2))
  right_inv w := by
    apply Subtype.ext
    exact nativeCapModelCoordinates.apply_symm_apply w.val
  continuous_toFun := (nativeCapModelCoordinates.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk (fun a => by
      change 0≤nativeCapModelCoordinates (a.1.val,a.2) 0
      rw [nativeCapModelCoordinates_first]
      exact a.1.property)
  continuous_invFun :=
    (((nativeCapModelCoordinates.symm.continuous.comp continuous_subtype_val).fst).subtype_mk (fun w => by
      have h := congrArg (fun v : E4 => v 0) (nativeCapModelCoordinates.apply_symm_apply w.val)
      rw [nativeCapModelCoordinates_first] at h
      change 0≤(nativeCapModelCoordinates.symm w.val).1 0
      rw [h]
      exact w.property)).prodMk
      ((nativeCapModelCoordinates.symm.continuous.comp continuous_subtype_val).snd)

theorem nativeCapHalfspace_model (a : NativeCapHalfspace) :
    (𝓡∂ 4) (nativeCapHalfspaceHomeomorph a)=nativeCapModelCoordinates (NativeCapProductModel a) := rfl

theorem nativeCapHalfspace_inverse_model (v : EuclideanHalfSpace 4) :
    NativeCapProductModel (nativeCapHalfspaceHomeomorph.symm v)=
      nativeCapModelCoordinates.symm ((𝓡∂ 4) v) := rfl

def nativeCapHalfspaceDiffeomorph :
    Diffeomorph NativeCapProductModel (𝓡∂ 4) NativeCapHalfspace (EuclideanHalfSpace 4) ∞ where
  toEquiv := nativeCapHalfspaceHomeomorph.toEquiv
  contMDiff_toFun := by
    have h : ContMDiffOn NativeCapProductModel (𝓡∂ 4) ∞
        ((𝓡∂ 4).symm ∘ nativeCapModelCoordinates ∘ NativeCapProductModel) univ :=
      (𝓡∂ 4).contMDiffOn_symm.comp
        (nativeCapModelCoordinates.contDiff.contMDiff.comp NativeCapProductModel.contMDiff).contMDiffOn
        (fun a _ => ⟨nativeCapHalfspaceHomeomorph a,nativeCapHalfspace_model a⟩)
    rw [contMDiffOn_univ] at h
    convert h using 1
    funext a
    simp only [Function.comp_apply]
    rw [←nativeCapHalfspace_model]
    exact ((𝓡∂ 4).left_inv (nativeCapHalfspaceHomeomorph a)).symm
  contMDiff_invFun := by
    have h : ContMDiffOn (𝓡∂ 4) NativeCapProductModel ∞
        (NativeCapProductModel.symm ∘ nativeCapModelCoordinates.symm ∘ (𝓡∂ 4)) univ :=
      NativeCapProductModel.contMDiffOn_symm.comp
        (nativeCapModelCoordinates.symm.contDiff.contMDiff.comp (𝓡∂ 4).contMDiff).contMDiffOn
        (fun v _ => ⟨nativeCapHalfspaceHomeomorph.symm v,nativeCapHalfspace_inverse_model v⟩)
    rw [contMDiffOn_univ] at h
    convert h using 1
    funext v
    simp only [Function.comp_apply]
    rw [←nativeCapHalfspace_inverse_model]
    exact (NativeCapProductModel.left_inv (nativeCapHalfspaceHomeomorph.symm v)).symm

#print axioms nativeCapHalfspaceHomeomorph
#print axioms nativeCapHalfspaceDiffeomorph
end KnotHolonomy.ContractRevision20261109.SourceCapHalfspaceModel
