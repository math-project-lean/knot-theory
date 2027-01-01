import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Smooth recovery through an injective finite-dimensional linear family.
This is used with the actual adjoint inclusion of the original geometry, so
that no replacement smooth adjoint bundle is introduced. -/

noncomputable section
set_option autoImplicit false
open Function Filter Manifold
open scoped Topology ContDiff Manifold

namespace P026TruthAudit

universe u v w h
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type h} [TopologicalSpace H]
  {P : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {I : ModelWithCorners ℝ P H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiffAt_of_injective_linear_family
    (A : M → E →L[ℝ] F) (f : M → E) (x₀ : M)
    (hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ A x₀)
    (hAf : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun x => A x (f x)) x₀)
    (hinj : Injective (A x₀)) : ContMDiffAt I 𝓘(ℝ, E) ∞ f x₀ := by
  let L : F →L[ℝ] E := (A x₀).toLinearMap.leftInverse.toContinuousLinearMap
  have hLA : L.comp (A x₀) = ContinuousLinearMap.id ℝ E := by
    ext v
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) v
  have hInv : (L.comp (A x₀)).IsInvertible := by
    rw [hLA]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have hLA_smooth : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun x => L.comp (A x)) x₀ := contMDiffAt_const.clm_comp hA
  have hInverse : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun x => (L.comp (A x)).inverse) x₀ := by
    exact ContDiffAt.comp_contMDiffAt (f := fun x : M => L.comp (A x)) (x := x₀)
      hInv.contDiffAt_map_inverse hLA_smooth
  have hValue : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x => L (A x (f x))) x₀ := by
    exact ContDiffAt.comp_contMDiffAt (f := fun x : M => A x (f x)) (x := x₀)
      L.contDiff.contDiffAt hAf
  have hRecover : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun x => (L.comp (A x)).inverse (L (A x (f x)))) x₀ :=
    hInverse.clm_apply hValue
  have hnear : ∀ᶠ x in 𝓝 x₀, (L.comp (A x)).IsInvertible :=
    hLA_smooth.continuousAt hInv.eventually_nhds
  apply hRecover.congr_of_eventuallyEq
  filter_upwards [hnear] with x hx
  exact (hx.inverse_apply_self (f x)).symm

end P026TruthAudit
