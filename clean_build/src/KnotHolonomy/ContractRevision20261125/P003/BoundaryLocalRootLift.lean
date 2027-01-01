import KnotHolonomy.Dots.Development.SmoothTorusDescent.LocalLift
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverRotations

/-! Genuine local smooth roots of the original circle phase, and the resulting
full-axis lift of the original normal rotations through the degree-n cover. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalRootLift
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SmoothTorusDescent SingularAnalysis.CompatibleCover SingularAnalysis.NormalCone
open ReferenceConnection
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- Rotated logarithm: only its germ at c₀ is used for smoothness. -/
def localRoot (n : ℕ) (c₀ c : Circle) : Circle :=
  Circle.exp (circleLocalLift (Complex.arg (c₀ : ℂ)) c / (n : ℝ))

theorem localRoot_pow {n : ℕ} (hn : n ≠ 0) (c₀ c : Circle) :
    localRoot n c₀ c ^ n = c := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [localRoot, ← Circle.exp_natCast_mul]
  have he : (n : ℝ) * (circleLocalLift (Complex.arg (c₀ : ℂ)) c / (n : ℝ)) =
      circleLocalLift (Complex.arg (c₀ : ℂ)) c := by field_simp
  rw [he, circleLocalLift_projects]

theorem localRoot_contMDiffAt (n : ℕ) (c₀ : Circle) :
    ContMDiffAt (𝓡 1) (𝓡 1) ∞ (localRoot n c₀) c₀ := by
  have hl := circleLocalLift_contMDiffAt (Complex.arg (c₀ : ℂ))
  rw [Circle.exp_arg] at hl
  have hd : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞
      (fun c => circleLocalLift (Complex.arg (c₀ : ℂ)) c / (n : ℝ)) c₀ := by
    convert hl.mul (contMDiffAt_const (c := (n : ℝ)⁻¹)) using 1
    funext c
    exact div_eq_mul_inv _ _
  exact contMDiff_circleExp.contMDiffAt.comp c₀ hd

theorem normalRotation_contMDiff :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ,E2)) 𝓘(ℝ,E2) ∞
      (fun p : Circle × E2 => normalRotation p.1 p.2) := by
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun c : Circle => (c : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
  have hc : ContMDiff ((𝓡 1).prod 𝓘(ℝ,E2)) 𝓘(ℝ,ℂ) ∞
      (fun p : Circle × E2 => (p.1 : ℂ)) := hcoe.comp contMDiff_fst
  have hz : ContMDiff ((𝓡 1).prod 𝓘(ℝ,E2)) 𝓘(ℝ,ℂ) ∞
      (fun p : Circle × E2 => normalComplexCLM p.2) :=
    normalComplexCLM.contDiff.contMDiff.comp contMDiff_snd
  have hm : ContMDiff ((𝓡 1).prod 𝓘(ℝ,E2)) 𝓘(ℝ,ℂ) ∞
      (fun p : Circle × E2 => (p.1 : ℂ) * normalComplexCLM p.2) :=
    (show ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) from contDiff_mul).comp_contMDiff
      (hc.prodMk_space hz)
  have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ,E2)) 𝓘(ℝ,E2) ∞
      (fun p : Circle × E2 => Complex.orthonormalBasisOneI.repr
        ((p.1 : ℂ) * normalComplexCLM p.2)) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp
      hm
  convert h using 1
  funext p
  apply normalComplexCLM_injective
  rw [normalRotation_complex]
  exact (Complex.orthonormalBasisOneI.repr.symm_apply_apply _).symm

/-- The actual radius-preserving cover square holds even at the axis. -/
theorem rotation_lift_square {n : ℕ} (hn : n ≠ 0) (c₀ c : Circle) (z : E2) :
    coverMap n (normalRotation (localRoot n c₀ c) z) =
      normalRotation c (coverMap n z) := by
  rw [coverMap_rotation, localRoot_pow hn]

section Parameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem localRoot_comp_contMDiffAt (n : ℕ) {c : M → Circle} {x : M}
    (hc : ContMDiffAt I (𝓡 1) ∞ c x) :
    ContMDiffAt I (𝓡 1) ∞ (fun y => localRoot n (c x) (c y)) x :=
  (localRoot_contMDiffAt n (c x)).comp x hc

theorem rotationLift_contMDiffAt (n : ℕ) {c : M → Circle} {z : M → E2} {x : M}
    (hc : ContMDiffAt I (𝓡 1) ∞ c x)
    (hz : ContMDiffAt I 𝓘(ℝ,E2) ∞ z x) :
    ContMDiffAt I 𝓘(ℝ,E2) ∞
      (fun y => normalRotation (localRoot n (c x) (c y)) (z y)) x := by
  have hp : ContMDiffAt I ((𝓡 1).prod 𝓘(ℝ,E2)) ∞
      (fun y => (localRoot n (c x) (c y), z y)) x :=
    (localRoot_comp_contMDiffAt I n hc).prodMk hz
  change ContMDiffAt I 𝓘(ℝ,E2) ∞
    ((fun p : Circle × E2 => normalRotation p.1 p.2) ∘
      (fun y => (localRoot n (c x) (c y),z y))) x
  exact (normalRotation_contMDiff (localRoot n (c x) (c x),z x)).comp x hp

end Parameter

#print axioms localRoot_pow
#print axioms rotationLift_contMDiffAt
#print axioms rotation_lift_square

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalRootLift
