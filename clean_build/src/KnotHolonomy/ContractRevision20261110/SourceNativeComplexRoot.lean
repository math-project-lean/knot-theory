import KnotHolonomy.ContractRevision20261110.SourceNativeHalfPlaneRoot
import KnotHolonomy.ContractRevision20261110.SourceNativeComplexCover

/-! The already constructed same-q_n half-plane branch in the fixed
original (1,I) coordinates, with exact cover and norm readback. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceNativeComplexRoot
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceNativeHalfPlaneRoot SourceNativeComplexCover

def positiveComplexHalfPlane : TopologicalSpace.Opens ℂ where
  carrier := {z | 0<z.re}
  is_open' := isOpen_lt continuous_const Complex.continuous_re

def complexToNativeHalfPlane (z : positiveComplexHalfPlane) : positiveNativeHalfPlane :=
  ⟨Complex.orthonormalBasisOneI.repr z.val,by
    change 0<(Complex.orthonormalBasisOneI.repr z.val) 0
    rw [Complex.orthonormalBasisOneI_repr_apply]
    change 0<z.val.re
    exact z.property⟩

theorem complexToNativeHalfPlane_smooth :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E2) ∞ complexToNativeHalfPlane := by
  intro z
  apply (ContMDiffAt.subtypeVal_comp_iff positiveNativeHalfPlane _ _).mp
  have hr : ContDiff ℝ ∞ (fun w : ℂ => Complex.orthonormalBasisOneI.repr w) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff
  exact hr.contDiffAt.contMDiffAt.comp z
    (contMDiff_subtype_val (U := positiveComplexHalfPlane) (n := ∞) z)

def positiveComplexRoot (n : ℕ) (hn : 0<n) (z : positiveComplexHalfPlane) : ℂ :=
  normalComplexCLM (positiveNativeRoot n hn (complexToNativeHalfPlane z))

theorem positiveComplexRoot_smooth (n : ℕ) (hn : 0<n) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (positiveComplexRoot n hn) :=
  normalComplexCLM.contDiff.contMDiff.comp
    ((positiveNativeRoot_smooth n hn).comp complexToNativeHalfPlane_smooth)

theorem positiveComplexRoot_continuous (n : ℕ) (hn : 0<n) :
    Continuous (positiveComplexRoot n hn) := (positiveComplexRoot_smooth n hn).continuous

theorem positiveComplexRoot_cover (n : ℕ) (hn : 0<n) (z : positiveComplexHalfPlane) :
    nativeComplexCover n (positiveComplexRoot n hn z)=z.val := by
  change normalComplexCLM (coverMap n (Complex.orthonormalBasisOneI.repr
    (Complex.orthonormalBasisOneI.repr.symm
      (positiveNativeRoot n hn (complexToNativeHalfPlane z)))))=z.val
  rw [Complex.orthonormalBasisOneI.repr.apply_symm_apply,positiveNativeRoot_cover]
  exact Complex.orthonormalBasisOneI.repr.symm_apply_apply z.val

theorem positiveComplexRoot_norm (n : ℕ) (hn : 0<n) (z : positiveComplexHalfPlane) :
    ‖positiveComplexRoot n hn z‖=‖z.val‖ := by
  rw [←nativeComplexCover_norm n (positiveComplexRoot n hn z),positiveComplexRoot_cover]

theorem positiveComplexRoot_ne_zero (n : ℕ) (hn : 0<n) (z : positiveComplexHalfPlane) :
    positiveComplexRoot n hn z≠0 := by
  intro h
  have hc := positiveComplexRoot_cover n hn z
  rw [h,nativeComplexCover_zero] at hc
  have hz : 0<z.val.re := z.property
  rw [←hc] at hz
  exact (lt_irrefl (0 : ℝ)) hz

def positiveComplexOrOne (z : ℂ) : positiveComplexHalfPlane :=
  if hz : 0<z.re then ⟨z,hz⟩ else ⟨1,by norm_num [positiveComplexHalfPlane]⟩

theorem positiveComplexOrOne_value (z : ℂ) (hz : 0<z.re) :
    (positiveComplexOrOne z).val=z := by simp only [positiveComplexOrOne,dif_pos hz]

theorem positiveComplexOrOne_smoothAt (z : ℂ) (hz : 0<z.re) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ positiveComplexOrOne z := by
  apply (ContMDiffAt.subtypeVal_comp_iff positiveComplexHalfPlane _ _).mp
  have hn : ∀ᶠ w in 𝓝 z, 0<w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have he : (fun w : ℂ => (positiveComplexOrOne w).val)=ᶠ[𝓝 z] (fun w => w) := by
    filter_upwards [hn] with w hw
    exact positiveComplexOrOne_value w hw
  exact contMDiffAt_id.congr_of_eventuallyEq he

def positiveComplexTotalRoot (n : ℕ) (hn : 0<n) (z : ℂ) : ℂ :=
  positiveComplexRoot n hn (positiveComplexOrOne z)

theorem positiveComplexTotalRoot_cover (n : ℕ) (hn : 0<n) (z : ℂ) (hz : 0<z.re) :
    nativeComplexCover n (positiveComplexTotalRoot n hn z)=z := by
  rw [positiveComplexTotalRoot,positiveComplexRoot_cover,positiveComplexOrOne_value z hz]

theorem positiveComplexTotalRoot_smoothAt (n : ℕ) (hn : 0<n) (z : ℂ) (hz : 0<z.re) :
    ContDiffAt ℝ ∞ (positiveComplexTotalRoot n hn) z :=
  ((positiveComplexRoot_smooth n hn (positiveComplexOrOne z)).comp z
    (positiveComplexOrOne_smoothAt z hz)).contDiffAt

end KnotHolonomy.ContractRevision20261110.SourceNativeComplexRoot
