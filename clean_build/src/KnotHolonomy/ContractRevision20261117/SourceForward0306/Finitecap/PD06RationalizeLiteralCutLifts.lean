import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalPairNaturality
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
/-- A literal integral lift and its literal lower face rationalize together.
No exactness assertion for a change of scalars is needed. -/
theorem rationalize_literal_lifts (A : Set X) (k : ℕ)
    (v : (integralRelativeChains A).X (k+1)) (a : (integralSingularChains X).X (k+1))
    (w : (integralSingularChains A).X k)
    (hv : ((integralRelativeChainSequence A).g.f (k+1)).hom a = v)
    (hw : ((integralRelativeChainSequence A).f.f k).hom w = ((integralSingularChains X).d (k+1) k).hom a) :
    ((qSubsetπ A).f (k+1)).hom (((basisCoefficientChain X).f (k+1)).hom a) =
      ((rationalizeRelative A).f (k+1)).hom v ∧
    ((qPush (TopCat.ofHom (singularSubspaceInclusion A))).f k).hom (((basisCoefficientChain A).f k).hom w) =
      ((awQChains (TopCat.of X)).d (k+1) k).hom (((basisCoefficientChain X).f (k+1)).hom a) := by
  constructor
  · subst v
    exact (congrArg (fun f : integralSingularChains X ⟶ _ => (f.f (k+1)).hom a) (rationalizeRelative_proj A)).symm
  · have first := congrArg (fun f : integralSingularChains A ⟶ _ => (f.f k).hom w)
      (basisCoefficientChain_natural (singularSubspaceInclusion A))
    exact first.symm.trans ((congrArg ((basisCoefficientChain X).f k).hom hw).trans
      (ConcreteCategory.congr_hom ((basisCoefficientChain X).comm (k+1) k) a).symm)
#print axioms rationalize_literal_lifts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
