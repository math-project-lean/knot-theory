import KnotHolonomy.Dots.SharedGeometry
import KnotHolonomy.Dots.ParameterDomain
import Mathlib.Basic.ENNReal.Real

/-! Family-parametrized receiving contracts. These are explicit propositions about
an externally constructed invariant, not proofs or a construction of that invariant.
The actual family is an argument, so an orientation correction does not silently
change the frozen v1 constructor. Degree, chamber, normalization and uniform integer
shift are exactly the ones in the frozen numerical receiver. -/
noncomputable section
namespace KnotHolonomy.Dots.FamilyInterface
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Interface

abbrev GammaOne := Knot → HolonomyParameter → ENNReal

/-- A: actual finiteness on the fixed rational open chamber. -/
def FamilyFinite (family : ℕ → Knot) (Γ : GammaOne) : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m),
    x ∈ spectralParameters m → Γ (family m) (parameterHolonomy m hm x) ≠ ⊤

/-- B: the same single grade shift for the entire parameter chamber. -/
def FamilyFixedGradeSpectral (family : ℕ → Knot) (Γ : GammaOne) : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m), ∃ ell : ℤ,
    ∀ x : ParameterInterval m, x ∈ spectralParameters m → ∃ j : ℤ,
      (Γ (family m) (parameterHolonomy m hm x)).toReal =
        (concretePhaseModel m hm).action x - (ell : ℝ) +
          (j : ℝ) * (2 * (x : ℝ) - 1 / 2)

/-- C: actual positive double-image cost over all representatives of this family. -/
def FamilyDiskCost (family : ℕ → Knot) (Γ : GammaOne) : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (K : Representative),
    mk K = family m → ∀ d : ImmersedDisk K,
    ∀ x : ParameterInterval m, x ∈ spectralParameters m →
      Γ (family m) (parameterHolonomy m hm x) ≤
        ENNReal.ofReal (8 * (positiveDoublePointCount d : ℝ) * (x : ℝ) ^ 2)

end KnotHolonomy.Dots.FamilyInterface
