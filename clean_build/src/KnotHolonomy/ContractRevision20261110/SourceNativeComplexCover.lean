import KnotHolonomy.ContractRevision20261109.SourceNativeAngleCovering

/-! The literal radius-preserving cover in fixed (1,I) coordinates is
multiplicative, including zero. These are formulas for the original q_n,
not a replacement power map (which would change the native radius). -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceNativeComplexCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109
open SourceActualCapNativeCoverTransition SourceNativeAngleCoverTopology SourceNativeAngleCovering

def nativeComplexCover (n : ℕ) (z : ℂ) : ℂ :=
  normalComplexCLM (coverMap n (Complex.orthonormalBasisOneI.repr z))

theorem nativeComplexCover_formula (n : ℕ) (z : ℂ) :
    nativeComplexCover n z=(‖z‖ : ℂ)*((‖z‖ : ℂ)⁻¹*z)^n := by
  rw [nativeComplexCover,actualAngleCover_complex]
  rw [Complex.orthonormalBasisOneI.repr.norm_map]
  congr 2
  rw [radialUnit,map_smul]
  change (‖Complex.orthonormalBasisOneI.repr z‖⁻¹ : ℝ) •
    Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr z)=_
  rw [Complex.orthonormalBasisOneI.repr.norm_map,
    Complex.orthonormalBasisOneI.repr.symm_apply_apply]
  simp only [Complex.real_smul,Complex.ofReal_inv]

theorem nativeComplexCover_mul (n : ℕ) (z w : ℂ) :
    nativeComplexCover n (z*w)=nativeComplexCover n z*nativeComplexCover n w := by
  simp only [nativeComplexCover_formula,norm_mul,Complex.ofReal_mul,mul_inv_rev]
  rw [show (‖w‖ : ℂ)⁻¹*(‖z‖ : ℂ)⁻¹*(z*w)=
    ((‖z‖ : ℂ)⁻¹*z)*((‖w‖ : ℂ)⁻¹*w) by ring,mul_pow]
  ring

theorem nativeComplexCover_zero (n : ℕ) : nativeComplexCover n 0=0 := by
  simp [nativeComplexCover_formula]

theorem nativeComplexCover_one (n : ℕ) : nativeComplexCover n 1=1 := by
  simp [nativeComplexCover_formula]

theorem nativeComplexCover_norm (n : ℕ) (z : ℂ) : ‖nativeComplexCover n z‖=‖z‖ := by
  change ‖Complex.orthonormalBasisOneI.repr.symm
    (coverMap n (Complex.orthonormalBasisOneI.repr z))‖=‖z‖
  rw [Complex.orthonormalBasisOneI.repr.symm.norm_map,coverMap_norm,
    Complex.orthonormalBasisOneI.repr.norm_map]

theorem nativeComplexCover_ne_zero (n : ℕ) {z : ℂ} (hz : z≠0) :
    nativeComplexCover n z≠0 := by
  intro h
  have hn := nativeComplexCover_norm n z
  rw [h,norm_zero] at hn
  exact hz (norm_eq_zero.mp hn.symm)

theorem nativeComplexCover_continuous (n : ℕ) : Continuous (nativeComplexCover n) :=
  normalComplexCLM.continuous.comp ((actualAngleCover_continuous n).comp
    Complex.orthonormalBasisOneI.repr.continuous)

theorem nativeComplexCover_surjective (n : ℕ) (hn : 0<n) : Surjective (nativeComplexCover n) := by
  intro z
  obtain ⟨v,hv⟩ := coverMap_surjective (n := n) hn.ne' (Complex.orthonormalBasisOneI.repr z)
  refine ⟨Complex.orthonormalBasisOneI.repr.symm v,?_⟩
  rw [nativeComplexCover,Complex.orthonormalBasisOneI.repr.apply_symm_apply,hv]
  exact Complex.orthonormalBasisOneI.repr.symm_apply_apply z

theorem nativeComplexCover_smoothAt (n : ℕ) {z : ℂ} (hz : z≠0) :
    ContDiffAt ℝ ∞ (nativeComplexCover n) z := by
  have hr : Complex.orthonormalBasisOneI.repr z≠0 := by
    intro h
    apply hz
    apply Complex.orthonormalBasisOneI.repr.injective
    simpa using h
  exact normalComplexCLM.contDiff.contDiffAt.comp z
    ((coverMap_contDiffAt n hr).comp z
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contDiffAt)

end KnotHolonomy.ContractRevision20261110.SourceNativeComplexCover
