import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth height interpolation at finitely many points of the circle

The real parts of Mathlib's complex Lagrange basis polynomials give a smooth
real interpolation basis on the genuine circle manifold. Consequently any
finite assignment of real heights extends to a smooth function on the circle.
The construction is linear in the prescribed heights and also gives jointly
smooth families when the finitely many prescribed heights vary smoothly.

No plane diagram, knot embedding, or crossing realization is assumed or
concluded here; this is a concrete prerequisite for such constructions.
-/

noncomputable section

open scoped Manifold ContDiff BigOperators

namespace KnotHolonomy.Unknotting.HeightInterpolation

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- Real part of the complex Lagrange basis restricted to the circle. -/
def basisAt (S : Finset Circle) (p z : Circle) : ℝ := by
  classical
  exact ((Lagrange.basis S (fun q : Circle => (q : ℂ)) p).eval (z : ℂ)).re

/-- A basis function equals one at its own interpolation node. -/
@[simp] theorem basisAt_self {S : Finset Circle} {p : Circle} (hp : p ∈ S) :
    basisAt S p p = 1 := by
  classical
  unfold basisAt
  rw [Lagrange.eval_basis_self (fun _ _ _ _ h => Circle.ext h) hp]
  rfl

/-- A basis function vanishes at every other interpolation node. -/
@[simp] theorem basisAt_of_ne {S : Finset Circle} {p q : Circle}
    (hpq : p ≠ q) (hq : q ∈ S) : basisAt S p q = 0 := by
  classical
  unfold basisAt
  rw [Lagrange.eval_basis_of_ne (v := fun r : Circle => (r : ℂ)) hpq hq]
  rfl

/-- The real interpolation basis functions are smooth on the circle manifold. -/
theorem basisAt_contMDiff (S : Finset Circle) (p : Circle) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (basisAt S p) := by
  classical
  let P := Lagrange.basis S (fun q : Circle => (q : ℂ)) p
  have hP : ContDiff ℝ ∞ (fun z : ℂ => P.eval z) := by
    simpa [Polynomial.aeval_def] using
      (P.contDiff_aeval (𝕜 := ℂ) ∞).restrict_scalars ℝ
  exact Complex.reCLM.contMDiff.comp
    (hP.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1)))

/-- The smooth height function interpolating the prescribed values on `S`. -/
def height (S : Finset Circle) (v : Circle → ℝ) (z : Circle) : ℝ :=
  ∑ p ∈ S, v p * basisAt S p z

/-- The interpolation attains the actual prescribed value at every node. -/
@[simp] theorem height_apply_of_mem {S : Finset Circle} (v : Circle → ℝ)
    {p : Circle} (hp : p ∈ S) : height S v p = v p := by
  classical
  unfold height
  rw [Finset.sum_eq_single p]
  · rw [basisAt_self hp, mul_one]
  · intro q hq hqp
    rw [basisAt_of_ne hqp hp, mul_zero]
  · exact fun h => (h hp).elim

/-- Arbitrary prescribed heights always yield a smooth circle function. -/
theorem height_contMDiff (S : Finset Circle) (v : Circle → ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (height S v) := by
  apply ContMDiff.sum
  intro p hp
  exact contMDiff_const.mul (basisAt_contMDiff S p)

/-- Any real height assignment on finitely many distinct circle points has a
smooth extension; distinctness is already intrinsic to the finset. -/
theorem exists_contMDiff_height (S : Finset Circle) (v : Circle → ℝ) :
    ∃ h : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ h ∧ ∀ p ∈ S, h p = v p :=
  ⟨height S v, height_contMDiff S v, fun _ hp => height_apply_of_mem v hp⟩

/-- Interpolation is additive in its prescribed heights. -/
theorem height_add (S : Finset Circle) (v w : Circle → ℝ) :
    height S (v + w) = height S v + height S w := by
  funext z
  simp [height, add_mul, Finset.sum_add_distrib]

/-- Interpolation commutes with real scalar multiplication of its heights. -/
theorem height_smul (S : Finset Circle) (a : ℝ) (v : Circle → ℝ) :
    height S (a • v) = a • height S v := by
  funext z
  simp [height, Finset.mul_sum, mul_assoc]

/-- Smoothly varying node values give a jointly smooth height function.
Only the finitely many values used by the interpolation must vary smoothly. -/
theorem height_family_contMDiff (S : Finset Circle) (v : ℝ → Circle → ℝ)
    (hv : ∀ p ∈ S, ContDiff ℝ ∞ (fun t => v t p)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun x : ℝ × Circle => height S (v x.1) x.2) := by
  apply ContMDiff.sum
  intro p hp
  exact ((hv p hp).contMDiff.comp contMDiff_fst).mul
    ((basisAt_contMDiff S p).comp contMDiff_snd)

end KnotHolonomy.Unknotting.HeightInterpolation

