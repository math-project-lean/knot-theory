import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverRotations

/-! The other component of O(2) on the unchanged original normal plane.
Reflection is retained explicitly instead of assuming an orientation for a chart. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalReflection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SingularAnalysis.CompatibleCover SingularAnalysis.NormalCone ReferenceConnection

def normalConjugation : E2 ≃ₗᵢ[ℝ] E2 :=
  Complex.orthonormalBasisOneI.repr.symm.trans
    (Complex.conjLIE.trans Complex.orthonormalBasisOneI.repr)

theorem normalConjugation_complex (z : E2) :
    normalComplexCLM (normalConjugation z) = star (normalComplexCLM z) := by
  change Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr (Complex.conjLIE
      (Complex.orthonormalBasisOneI.repr.symm z))) = _
  rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply]
  rfl

@[simp] theorem normalConjugation_norm (z : E2) : ‖normalConjugation z‖ = ‖z‖ :=
  normalConjugation.norm_map z

@[simp] theorem normalConjugation_involutive (z : E2) :
    normalConjugation (normalConjugation z) = z := by
  apply normalComplexCLM_injective
  rw [normalConjugation_complex,normalConjugation_complex,star_star]

theorem radialUnit_normalConjugation (z : E2) :
    radialUnit (normalConjugation z) = normalConjugation (radialUnit z) := by
  simp only [radialUnit,normalConjugation_norm,map_smul]

theorem coverMap_normalConjugation (n : ℕ) (z : E2) :
    coverMap n (normalConjugation z) = normalConjugation (coverMap n z) := by
  apply normalComplexCLM_injective
  rw [coverMap_complex,normalConjugation_norm,radialUnit_normalConjugation,
    normalConjugation_complex,normalConjugation_complex,coverMap_complex]
  simp only [star_smul,star_trivial,star_pow]

theorem normalConjugation_rotation (c : Circle) (z : E2) :
    normalConjugation (normalRotation c z) =
      normalRotation c⁻¹ (normalConjugation z) := by
  apply normalComplexCLM_injective
  rw [normalConjugation_complex,normalRotation_complex,normalRotation_complex,
    normalConjugation_complex]
  simp only [star_mul,Circle.coe_inv_eq_conj]
  exact mul_comm _ _

theorem normalConjugation_contDiff : ContDiff ℝ ∞ normalConjugation :=
  normalConjugation.toContinuousLinearEquiv.contDiff

#print axioms coverMap_normalConjugation

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalReflection
