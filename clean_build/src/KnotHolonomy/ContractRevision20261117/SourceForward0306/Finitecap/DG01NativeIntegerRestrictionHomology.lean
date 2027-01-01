import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalChainMap
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.Abelian
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
instance : asIntegerModule.Additive where
  map_add := by intro X Y f g; ext x; rfl
/-- This assertion concerns forgetting only the rational action on a rational
complex: it is not exactness of arbitrary change of rings over ℤ. -/
theorem asInteger_shortExact (S : ShortComplex (ModuleCat.{0} ℚ)) (hS : S.ShortExact) :
    (S.map asIntegerModule).ShortExact := by
  letI : Projective S.X₃ := ModuleCat.projective_of_free (Module.Basis.ofVectorSpace ℚ S.X₃)
  exact (hS.splittingOfProjective.map asIntegerModule).shortExact
instance : asIntegerModule.PreservesHomology :=
  ((Functor.exact_tfae asIntegerModule).out 1 3).mp asInteger_shortExact
abbrev integerHomology (n : ℕ) :=
  HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
abbrev rationalHomology (n : ℕ) :=
  HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n
def asIntegerHomologyNat (n : ℕ) : asIntegerComplex ⋙ integerHomology n ≅ rationalHomology n ⋙ asIntegerModule :=
  asIntegerModule.mapHomologicalComplexCompHomologyFunctorIso _ _
#print axioms asInteger_shortExact
#print axioms asIntegerHomologyNat
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
