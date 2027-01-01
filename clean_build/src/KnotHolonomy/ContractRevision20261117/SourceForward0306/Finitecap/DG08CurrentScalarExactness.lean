import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentScalarExtension
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.Abelian

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

/-- Tensor extension is exact in this field case because every rational
short exact sequence splits. No preservation theorem on the old functor
is imported. -/
theorem complexify_shortExact (S : ShortComplex (ModuleCat.{0} ℚ)) (hS : S.ShortExact) :
    (S.map complexify).ShortExact := by
  letI : Projective S.X₃ := ModuleCat.projective_of_free (Module.Basis.ofVectorSpace ℚ S.X₃)
  exact (hS.splittingOfProjective.map complexify).shortExact

instance : complexify.PreservesHomology :=
  ((Functor.exact_tfae complexify).out 1 3).mp complexify_shortExact

instance : PreservesColimits complexify := inferInstance

#print axioms complexify_shortExact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
