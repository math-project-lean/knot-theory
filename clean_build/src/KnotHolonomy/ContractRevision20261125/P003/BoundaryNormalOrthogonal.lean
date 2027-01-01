import KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalReflection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open Set Function Filter
open scoped Topology ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalOrthogonal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SingularAnalysis.CompatibleCover SingularAnalysis.NormalCone ReferenceConnection
open BoundaryNormalReflection

/-- An actual real-linear complex isometry fixing 1 has exactly the two
possible actions on the imaginary direction. -/
theorem complex_fixed_one (F : ℂ ≃ₗᵢ[ℝ] ℂ) (h1 : F 1 = 1) :
    (∀ z, F z = z) ∨ (∀ z, F z = star z) := by
  have hre := LinearIsometry.re_apply_eq_re (f := F.toLinearIsometry) h1
  have him := LinearIsometry.im_apply_eq_im_or_neg_of_re_apply_eq_re hre Complex.I
  rcases him with hi | hi
  · have hI : F Complex.I = Complex.I := Complex.ext (hre Complex.I) hi
    left
    intro z
    have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      simpa only [Complex.real_smul, mul_one] using Complex.re_add_im z
    rw [← hz, map_add, map_smul, map_smul, h1, hI]
  · have hI : F Complex.I = -Complex.I := by
      apply Complex.ext
      · simpa using hre Complex.I
      · simpa using hi
    right
    intro z
    have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      simpa only [Complex.real_smul, mul_one] using Complex.re_add_im z
    calc
      F z = z.re • (1 : ℂ) + z.im • (-Complex.I) := by
        conv_lhs => rw [← hz]
        rw [map_add, map_smul, map_smul, h1, hI]
      _ = star z := by
        apply Complex.ext <;> simp [Complex.real_smul]

/-- The rotation phase is fixed by the image of the original real basis vector. -/
def complexPhase (F : ℂ ≃ₗᵢ[ℝ] ℂ) : Circle :=
  ⟨F 1, mem_sphere_zero_iff_norm.mpr (by simpa using F.norm_map 1)⟩

@[simp] theorem complexPhase_coe (F : ℂ ≃ₗᵢ[ℝ] ℂ) :
    (complexPhase F : ℂ) = F 1 := rfl

theorem complex_decomposition (F : ℂ ≃ₗᵢ[ℝ] ℂ) :
    (∀ z, F z = (complexPhase F : ℂ) * z) ∨
      (∀ z, F z = (complexPhase F : ℂ) * star z) := by
  let c := complexPhase F
  let P := F.trans (_root_.rotation c⁻¹)
  have hP : P 1 = 1 := by
    change (c⁻¹ : Circle) * (F 1) = (1 : ℂ)
    change ((c : ℂ)⁻¹) * (c : ℂ) = 1
    exact inv_mul_cancel₀ (Circle.coe_ne_zero c)
  rcases complex_fixed_one P hP with h | h
  · left
    intro z
    have h' := congrArg (fun w : ℂ => (c : ℂ) * w) (h z)
    change (c : ℂ) * ((c⁻¹ : Circle) * (F z)) = (c : ℂ) * z at h'
    simpa only [Circle.coe_inv, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero c), one_mul]
      using h'
  · right
    intro z
    have h' := congrArg (fun w : ℂ => (c : ℂ) * w) (h z)
    change (c : ℂ) * ((c⁻¹ : Circle) * (F z)) = (c : ℂ) * star z at h'
    simpa only [Circle.coe_inv, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero c), one_mul]
      using h'

def inComplex (O : E2 ≃ₗᵢ[ℝ] E2) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.trans
    (O.trans Complex.orthonormalBasisOneI.repr.symm)

def phase (O : E2 ≃ₗᵢ[ℝ] E2) : Circle := complexPhase (inComplex O)

theorem inComplex_normalComplex (O : E2 ≃ₗᵢ[ℝ] E2) (z : E2) :
    inComplex O (normalComplexCLM z) = normalComplexCLM (O z) := by
  change Complex.orthonormalBasisOneI.repr.symm
    (O (Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm z))) = _
  rw [Complex.orthonormalBasisOneI.repr.apply_symm_apply]
  rfl

/-- Every genuine O(2) map on the UNCHANGED original normal plane is a
rotation, or a rotation after the explicit normal reflection. -/
theorem normalOrthogonal_decomposition (O : E2 ≃ₗᵢ[ℝ] E2) :
    (∀ z, O z = normalRotation (phase O) z) ∨
      (∀ z, O z = normalRotation (phase O) (normalConjugation z)) := by
  rcases complex_decomposition (inComplex O) with h | h
  · left
    intro z
    apply normalComplexCLM_injective
    rw [normalRotation_complex]
    exact (inComplex_normalComplex O z).symm.trans (h (normalComplexCLM z))
  · right
    intro z
    apply normalComplexCLM_injective
    rw [normalRotation_complex, normalConjugation_complex]
    exact (inComplex_normalComplex O z).symm.trans (h (normalComplexCLM z))

theorem exists_normalOrthogonal_decomposition (O : E2 ≃ₗᵢ[ℝ] E2) :
    ∃ c : Circle, (∀ z, O z = normalRotation c z) ∨
      (∀ z, O z = normalRotation c (normalConjugation z)) :=
  ⟨phase O, normalOrthogonal_decomposition O⟩

#print axioms normalOrthogonal_decomposition

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalOrthogonal
