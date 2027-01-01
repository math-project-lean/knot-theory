import KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalOrthogonalFamily
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Actual manifold-parameter smoothness of the original orthogonal phase. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalOrthogonalManifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SingularAnalysis.CompatibleCover ReferenceConnection
open BoundaryNormalOrthogonal BoundaryNormalOrthogonalFamily

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

theorem phase_contMDiffWithinAt (O : B → E2 ≃ₗᵢ[ℝ] E2) (U : Set B) (b₀ : B) {m : WithTop ℕ∞}
    (hO : ContMDiffWithinAt I 𝓘(ℝ,E2 →L[ℝ] E2) m (linearField O) U b₀) :
    ContMDiffWithinAt I 𝓘(ℝ,ℂ) m (fun b => (phase (O b) : ℂ)) U b₀ := by
  have hv : ContMDiffWithinAt I 𝓘(ℝ,E2) m
      (fun _ : B => Complex.orthonormalBasisOneI.repr 1) U b₀ := contMDiffWithinAt_const
  have h := normalComplexCLM.contDiff.comp_contMDiffWithinAt (hO.clm_apply hv)
  convert h using 1
  rfl

theorem phase_contMDiffAt (O : B → E2 ≃ₗᵢ[ℝ] E2) (b₀ : B) {m : WithTop ℕ∞}
    (hO : ContMDiffAt I 𝓘(ℝ,E2 →L[ℝ] E2) m (linearField O) b₀) :
    ContMDiffAt I 𝓘(ℝ,ℂ) m (fun b => (phase (O b) : ℂ)) b₀ := by
  have hv : ContMDiffAt I 𝓘(ℝ,E2) m
      (fun _ : B => Complex.orthonormalBasisOneI.repr 1) b₀ := contMDiffAt_const
  have h := normalComplexCLM.contDiff.comp_contMDiffAt (hO.clm_apply hv)
  convert h using 1
  rfl

theorem phase_contMDiffOn (O : B → E2 ≃ₗᵢ[ℝ] E2) (U : Set B) {m : WithTop ℕ∞}
    (hO : ContMDiffOn I 𝓘(ℝ,E2 →L[ℝ] E2) m (linearField O) U) :
    ContMDiffOn I 𝓘(ℝ,ℂ) m (fun b => (phase (O b) : ℂ)) U :=
  fun b hb => phase_contMDiffWithinAt I O U b (hO b hb)

theorem phase_contMDiff (O : B → E2 ≃ₗᵢ[ℝ] E2) {m : WithTop ℕ∞}
    (hO : ContMDiff I 𝓘(ℝ,E2 →L[ℝ] E2) m (linearField O)) :
    ContMDiff I 𝓘(ℝ,ℂ) m (fun b => (phase (O b) : ℂ)) :=
  fun b => phase_contMDiffAt I O b (hO b)

#print axioms phase_contMDiffAt

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalOrthogonalManifold
