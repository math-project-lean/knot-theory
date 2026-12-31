import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ImmersionDiff
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Differential regularity of circle maps from actual curve derivatives

A nonzero derivative of a parametrized curve through a circle point forces the
map's manifold differential to be nonzero. Since the circle tangent space has
real dimension one, this differential is injective. The conclusion is Mathlib's
`IsDiffImmersionAt`, not a separately assumed regularity predicate.
-/

noncomputable section
namespace KnotHolonomy.Unknotting

open scoped Manifold ContDiff

private theorem linearMap_injective_of_finrank_one
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ V = 1) (L : V →ₗ[ℝ] W) (hL : L ≠ 0) :
    Function.Injective L := by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hL
  have hw' : L w ≠ 0 := hw
  have hw0 : w ≠ 0 := by
    intro h
    exact hw' (by simp [h])
  intro x y hxy
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hw0 x
  obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hw0 y
  have hrs : r = s := smul_left_injective ℝ hw' (by simpa using hxy)
  rw [hrs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuinely nonzero ordinary derivative also makes the manifold differential nonzero. -/
theorem mfderiv_ne_zero_of_hasDerivAt {g : ℝ → E} {t : ℝ} {v : E}
    (hv : HasDerivAt g v t) (hv0 : v ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g t ≠ 0 := by
  intro hzero
  have h := congrArg (fun L => NormedSpace.fromTangentSpace (g t)
    (L ((NormedSpace.fromTangentSpace t).symm 1))) hzero
  apply hv0
  simpa [mfderiv_eq_fderiv, hv.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply] using h

/-- The derivative of a curve through a circle point certifies injectivity of the differential. -/
theorem circle_mfderiv_injective_of_hasDerivAt_comp
    {f : Circle → E} {γ : ℝ → Circle} {t : ℝ} {v : E}
    (hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E) f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ t)
    (hv : HasDerivAt (f ∘ γ) v t) (hv0 : v ≠ 0) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, E) f (γ t)) := by
  have hnonzero : mfderiv (𝓡 1) 𝓘(ℝ, E) f (γ t) ≠ 0 := by
    intro hzero
    apply mfderiv_ne_zero_of_hasDerivAt hv hv0
    rw [mfderiv_comp t hf hγ, hzero]
    simp
  apply linearMap_injective_of_finrank_one
    (V := TangentSpace (𝓡 1) (γ t))
    (W := TangentSpace 𝓘(ℝ, E) (f (γ t)))
    (L := (mfderiv (𝓡 1) 𝓘(ℝ, E) f (γ t)).toLinearMap)
  · change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  · intro hzero
    apply hnonzero
    ext w
    exact LinearMap.congr_fun hzero w

variable [FiniteDimensional ℝ E]

/-- A nonzero actual velocity through a circle point implies Mathlib differential immersion. -/
theorem circle_isDiffImmersionAt_of_hasDerivAt_comp
    {f : Circle → E} {γ : ℝ → Circle} {t : ℝ} {v : E}
    (hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E) f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ t)
    (hv : HasDerivAt (f ∘ γ) v t) (hv0 : v ≠ 0) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) f (γ t) :=
  IsDiffImmersionAt.of_injective_of_finiteDimensional
    (circle_mfderiv_injective_of_hasDerivAt_comp hf hγ hv hv0)

/-- The standard angular parametrization gives a convenient circle regularity criterion. -/
theorem circle_isDiffImmersionAt_of_angular_hasDerivAt
    {f : Circle → E} {θ : ℝ} {v : E}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ f)
    (hv : HasDerivAt (f ∘ Circle.exp) v θ) (hv0 : v ≠ 0) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) f (Circle.exp θ) :=
  circle_isDiffImmersionAt_of_hasDerivAt_comp
    (hf.mdifferentiable (by simp) _)
    ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) _) hv hv0

/-- Nonzero angular derivatives at all angles imply immersion at every circle point. -/
theorem circle_isDiffImmersionAt_of_nonzero_angular_deriv
    {f : Circle → E} {velocity : ℝ → E}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ f)
    (hv : ∀ θ, HasDerivAt (f ∘ Circle.exp) (velocity θ) θ)
    (hv0 : ∀ θ, velocity θ ≠ 0) (p : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) f p := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective p
  exact circle_isDiffImmersionAt_of_angular_hasDerivAt hf (hv θ) (hv0 θ)

end KnotHolonomy.Unknotting


