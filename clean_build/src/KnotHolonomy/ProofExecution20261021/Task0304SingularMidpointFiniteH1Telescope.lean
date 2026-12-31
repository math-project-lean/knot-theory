import KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Finite degree-one subdivision telescope on the actual rational chains

This is one operator identity on the existing universe-matched singular chain
objects. It does not assert small support, a common subdivision depth, mesh,
excision, an H1 isomorphism, or an original slice obstruction.
-/
noncomputable section
set_option autoImplicit false

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointFiniteH1Telescope

open CategoryTheory
open KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne

/-- Finite subdivision changes degree-one chains by the boundary of the
sum of the existing actual fillings. No all-degree operator is introduced. -/
theorem h1_finite_telescope_boundary (X : TopCat.{u}) (N : ℕ) :
    (∑ k ∈ Finset.range N, End.asHom (End.of (sd1 X) ^ k) ≫ h1 X) ≫
        (rationalSingularChains X).d 2 1 =
      End.asHom (End.of (sd1 X) ^ N) - 𝟙 ((rationalSingularChains X).X 1) := by
  induction N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, CategoryTheory.Limits.zero_comp,
        pow_zero, End.asHom, End.one_def, sub_self]
  | succ n ih =>
      rw [Finset.sum_range_succ, Preadditive.add_comp, ih, Category.assoc,
        h1_boundary, Preadditive.comp_sub, Category.comp_id]
      have hstep : End.asHom (End.of (sd1 X) ^ n) ≫ sd1 X =
          End.asHom (End.of (sd1 X) ^ (n + 1)) := by
        simpa only [End.asHom, End.mul_def] using
          congrArg (fun f : End ((rationalSingularChains X).X 1) => End.asHom f)
            (pow_succ' (End.of (sd1 X)) n).symm
      rw [hstep]
      abel

end KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointFiniteH1Telescope
