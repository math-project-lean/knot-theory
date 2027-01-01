import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalRationalCoefficientCycles
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualGlobalBoundaryLocalizes
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] (A : Set X) (j : ℕ)
theorem sameIntegralProjectionSameRational (a b : (integralSingularChains X).X j)
    (h : ((integralRelativeChainSequence A).g.f j).hom a = ((integralRelativeChainSequence A).g.f j).hom b) :
    ((qSubsetπ A).f j).hom (((basisCoefficientChain X).f j).hom a) =
      ((qSubsetπ A).f j).hom (((basisCoefficientChain X).f j).hom b) := by
  have eq (c : (integralSingularChains X).X j) := congrArg
    (fun m : integralSingularChains X ⟶ _ => (m.f j).hom c) (rationalizeRelative_proj A)
  exact (eq a).symm.trans ((congrArg ((rationalizeRelative A).f j).hom h).trans (eq b))
theorem rationalPointReadOfIntegralFace (w : (integralSingularChains X).cycles j) (b : (integralSingularChains X).X j)
    (face : ((integralRelativeChainSequence A).g.f j).hom (((integralSingularChains X).iCycles j).hom w) =
      ((integralRelativeChainSequence A).g.f j).hom b) :
    let Q := (qSubsetPair A).chainComplex coeff
    let H := (TopPair.ofSubset (X:=TopCat.of X) A).singularHomologyπ coeff j
    ∃ v : Q.cycles j, (Q.iCycles j).hom v = ((qSubsetπ A).f j).hom (((basisCoefficientChain X).f j).hom b) ∧
      H.hom (((awQChains (TopCat.of X)).homologyπ j).hom (rationalCycleFromIntegral (basisCoefficientChain X) j w)) =
      (Q.homologyπ j).hom v := by
  let v := rationalCycleFromIntegral (basisCoefficientChain X) j w
  refine ⟨(HomologicalComplex.cyclesMap (qSubsetπ A) j).hom v,?_,?_⟩
  · have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (qSubsetπ A) j) v
    have r := rationalCycleFromIntegral_i (basisCoefficientChain X) j w
    exact h.trans ((congrArg ((qSubsetπ A).f j).hom r).trans (sameIntegralProjectionSameRational A j _ b face))
  · exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (qSubsetπ A) j) v
#print axioms rationalPointReadOfIntegralFace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
