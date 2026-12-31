import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverPhase
import Mathlib.Analysis.Complex.Isometry

/-! Actual Euclidean normal rotations and cover equivariance. Every map acts
on the unchanged E2; the differential deck law is asserted only off-axis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.SharedGeometry
open ReferenceConnection NormalCone

/-- Circle rotation transported through the genuine orthonormal normal coordinate equivalence. -/
def normalRotation (c : Circle) : E2 ≃ₗᵢ[ℝ] E2 :=
  Complex.orthonormalBasisOneI.repr.symm.trans
    ((_root_.rotation c).trans Complex.orthonormalBasisOneI.repr)

theorem normalComplexCLM_injective : Injective normalComplexCLM :=
  Complex.orthonormalBasisOneI.repr.symm.injective

theorem normalRotation_complex (c : Circle) (z : E2) :
    normalComplexCLM (normalRotation c z) = (c : ℂ) * normalComplexCLM z := by
  change Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr (_root_.rotation c (Complex.orthonormalBasisOneI.repr.symm z))) = _
  rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply]
  rfl

theorem normalRotation_norm (c : Circle) (z : E2) : ‖normalRotation c z‖ = ‖z‖ :=
  (normalRotation c).norm_map z

theorem normalRotation_ne_zero (c : Circle) {z : E2} (hz : z ≠ 0) : normalRotation c z ≠ 0 := by
  intro h
  apply hz
  exact (normalRotation c).injective (h.trans (map_zero (normalRotation c)).symm)

theorem normalRotation_one (z : E2) : normalRotation 1 z = z := by
  apply normalComplexCLM_injective
  simp only [normalRotation_complex, Circle.coe_one, one_mul]

theorem normalRotation_mul (c d : Circle) (z : E2) :
    normalRotation (c*d) z = normalRotation c (normalRotation d z) := by
  apply normalComplexCLM_injective
  simp only [normalRotation_complex, Circle.coe_mul, mul_assoc]

theorem radialUnit_rotation (c : Circle) (z : E2) :
    radialUnit (normalRotation c z) = normalRotation c (radialUnit z) := by
  simp only [radialUnit, normalRotation_norm, map_smul]

/-- The actual normal phase transforms multiplicatively on the punctured normal plane. -/
theorem normalPhase_rotation (c : Circle) {z : E2} (hz : z ≠ 0) :
    normalPhase (normalRotation c z) = c * normalPhase z := by
  apply Circle.ext
  rw [normalPhase_coe (normalRotation_ne_zero c hz), radialUnit_rotation, normalRotation_complex,
    Circle.coe_mul, normalPhase_coe hz]

theorem coverMap_complex (n : ℕ) (z : E2) :
    normalComplexCLM (coverMap n z) = ‖z‖ • (normalComplexCLM (radialUnit z) ^ n) := by
  rw [coverMap, map_smul]
  change ‖z‖ • Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr (normalComplexCLM (radialUnit z) ^ n)) = _
  rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply]

/-- Literal map-level rotation equivariance for the degree-n angle map. -/
theorem coverMap_rotation (n : ℕ) (c : Circle) (z : E2) :
    coverMap n (normalRotation c z) = normalRotation (c^n) (coverMap n z) := by
  apply normalComplexCLM_injective
  rw [coverMap_complex, normalRotation_norm, radialUnit_rotation, normalRotation_complex,
    normalRotation_complex, coverMap_complex]
  simp only [Circle.coe_pow, mul_pow, Complex.real_smul]
  ring

/-- A genuine root-of-unity rotation acts over the same base point. -/
theorem coverMap_deck (n : ℕ) (c : Circle) (hc : c^n = 1) (z : E2) :
    coverMap n (normalRotation c z) = coverMap n z := by
  rw [coverMap_rotation, hc, normalRotation_one]

/-- The rotation derivative is the actual fixed linear isometry. -/
theorem normalRotation_hasFDerivAt (c : Circle) (z : E2) :
    HasFDerivAt (normalRotation c) (normalRotation c).toContinuousLinearEquiv.toContinuousLinearMap z :=
  (normalRotation c).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt

/-- Actual tangent deck law, with differentiability proved on the punctured carrier. -/
theorem coverMap_fderiv_deck (n : ℕ) (c : Circle) (hc : c^n = 1)
    {z : E2} (hz : z ≠ 0) (u : E2) :
    fderiv ℝ (coverMap n) (normalRotation c z) (normalRotation c u) = fderiv ℝ (coverMap n) z u := by
  have hd := ((coverMap_contDiffAt n (normalRotation_ne_zero c hz)).differentiableAt (by simp)).hasFDerivAt.comp z
    (normalRotation_hasFDerivAt c z)
  have he : coverMap n ∘ normalRotation c = coverMap n := funext (coverMap_deck n c hc)
  rw [he] at hd
  have hv := congrArg (fun L : E2 →L[ℝ] E2 => L u) hd.fderiv
  exact hv.symm

end KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
