import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ImmersionDiff
import Mathlib.Tactic.FinCases

/-!
# Lifting an actual plane curve by a height function

The third coordinate separates the finitely many double points of a diagram.
No knot type or unknotting assertion is stored as an input field. This module
proves smoothness, topological embedding and differential regularity directly.
The chart-normal-form immersion bridge is a separate theorem under development.
-/

noncomputable section
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift

abbrev Plane := Fin 2 → ℝ
abbrev Space := Fin 3 → ℝ

/-- The first two coordinates of three-space as a continuous linear map. -/
def projection : Space →L[ℝ] Plane :=
  ContinuousLinearMap.pi (fun i : Fin 2 => ContinuousLinearMap.proj (Fin.castLE (by decide) i))

/-- Add a real height to a parametrized plane curve. -/
def lift (γ : Circle → Plane) (height : Circle → ℝ) (z : Circle) : Space :=
  ![γ z 0, γ z 1, height z]

@[simp] theorem projection_lift (γ : Circle → Plane) (height : Circle → ℝ) (z : Circle) :
    projection (lift γ height z) = γ z := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem lift_height (γ : Circle → Plane) (height : Circle → ℝ) (z : Circle) :
    lift γ height z 2 = height z := rfl

/-- A smooth plane curve and smooth height give a jointly specified smooth space curve. -/
theorem lift_contMDiff {γ : Circle → Plane} {height : Circle → ℝ}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ height) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (lift γ height) := by
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact (contMDiff_pi_space.mp hγ) 0
  · exact (contMDiff_pi_space.mp hγ) 1
  · exact hh

/-- It suffices to distinguish heights at every genuine double pair. -/
theorem lift_injective {γ : Circle → Plane} {height : Circle → ℝ}
    (hsep : ∀ x y, x ≠ y → γ x = γ y → height x ≠ height y) :
    Function.Injective (lift γ height) := by
  intro x y hxy
  by_contra hne
  have hp : γ x = γ y := by
    simpa using congrArg projection hxy
  exact hsep x y hne hp (congrFun hxy 2)

/-- Compactness of the circle upgrades continuity and injectivity to a closed embedding. -/
theorem lift_isClosedEmbedding {γ : Circle → Plane} {height : Circle → ℝ}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ height)
    (hsep : ∀ x y, x ≠ y → γ x = γ y → height x ≠ height y) :
    Topology.IsClosedEmbedding (lift γ height) :=
  (lift_contMDiff hγ hh).continuous.isClosedEmbedding (lift_injective hsep)

/-- The lift retains the plane immersion's nondegenerate differential.
This is Mathlib's differential-immersion predicate, not an assumed embedding. -/
theorem lift_isDiffImmersionAt {γ : Circle → Plane} {height : Circle → ℝ}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ height)
    (hregular : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) γ z) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (lift γ height) z := by
  have hp : ContMDiff 𝓘(ℝ, Space) 𝓘(ℝ, Plane) ∞ projection := projection.contMDiff
  apply IsDiffImmersionAt.of_comp
    ((lift_contMDiff hγ hh).mdifferentiable (by simp) z)
    (hp.mdifferentiable (by simp) _)
  simpa only [Function.comp_def, projection_lift] using hregular z

end KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift
