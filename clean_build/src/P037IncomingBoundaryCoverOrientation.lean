import P037HomogeneousOrientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG02 Geometry.GG41
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration (sphereAmbientTangent)
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109 SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
open SourceActualIncomingBoundaryNative001 SourceActualIncomingCoverDerivative001

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩

def incomingRegularAmbient (y : Complement unknotRepresentative) : E4 := y.val.val

theorem incomingRegularAmbient_smooth : ContMDiff (𝓡 3) (𝓡 4) ∞ incomingRegularAmbient :=
  (contMDiff_coe_sphere : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun y : UnitS3 => y.val)).comp
    (contMDiff_subtype_val (U:=complementOpen unknotRepresentative))

theorem incomingRegularAmbient_derivative (y : Complement unknotRepresentative) :
    mfderiv (𝓡 3) (𝓡 4) incomingRegularAmbient y = sphereAmbientTangent y.val := by
  have h := mfderiv_comp y
    ((contMDiff_coe_sphere : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun y : UnitS3 => y.val)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n:=∞) (U:=complementOpen unknotRepresentative)).mdifferentiableAt (by simp))
  rw [GC01.openSubtype_mfderiv_identity] at h
  exact h

theorem incomingBoundaryCover_actual_tangent (n : ℕ) (y : Complement unknotRepresentative)
    (hy : unknotNormalReadout y.val.val ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    sphereAmbientTangent (incomingNativeBoundaryMap n y).val
      (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) y v) =
    fderiv ℝ (incomingNativeCover n) y.val.val (sphereAmbientTangent y.val v) := by
  let C := incomingNativeCover n
  let B := incomingNativeBoundaryMap n
  have hF := incomingCover_differentiable n y.val.val hy
  have he : incomingRegularAmbient ∘ B = C ∘ incomingRegularAmbient := by
    funext p
    exact incomingNativeBoundaryMap_value n p
  have hc := mfderiv_comp y
    (incomingRegularAmbient_smooth.mdifferentiableAt (by simp))
    ((incomingNativeBoundaryMap_smooth n).mdifferentiableAt (by simp))
  rw [he] at hc
  have hd := mfderiv_comp y hF.mdifferentiableAt
    (incomingRegularAmbient_smooth.mdifferentiableAt (by simp))
  rw [hd,mfderiv_eq_fderiv,incomingRegularAmbient_derivative,
    incomingRegularAmbient_derivative] at hc
  exact (congrArg (fun L => L v) hc).symm

theorem incomingBoundaryCover_original_volume (n : ℕ) (y : Complement unknotRepresentative)
    (hy : unknotNormalReadout y.val.val ≠ 0) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    incomingBoundaryOrientation (incomingNativeBoundaryMap n y).val
      (fun j => mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap n) y (v j)) =
      (n : ℝ) * incomingBoundaryOrientation y.val v := by
  rw [incomingBoundaryOrientation_apply,incomingBoundaryOrientation_apply]
  simp_rw [incomingBoundaryCover_actual_tangent n y hy]
  rw [incomingNativeBoundaryMap_value]
  exact incomingCover_normalFirst_volume n y.val.val hy (fun j => sphereAmbientTangent y.val (v j))

#print axioms incomingBoundaryCover_actual_tangent
#print axioms incomingBoundaryCover_original_volume
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
