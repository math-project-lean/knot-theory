import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalRationalCoefficientCycles
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06LiteralCapRelativeBoundary
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] (A : Set X)
theorem rationalizedIntegralLift_connects
    (v : (integralRelativeChains A).cycles 4) (w : (integralSingularChains A).cycles 3)
    (a : (integralSingularChains X).X 4)
    (lift : ((integralRelativeChainSequence A).g.f 4).hom a = ((integralRelativeChains A).iCycles 4).hom v)
    (face : ((integralRelativeChainSequence A).f.f 3).hom (((integralSingularChains A).iCycles 3).hom w) =
      ((integralSingularChains X).d 4 3).hom a) :
    ((TopPair.ofSubset (X:=TopCat.of X) A).singularHomologyδ coeff 4 3 rfl).hom
      ((integerToRationalRelativeH A 4).hom (((integralRelativeChains A).homologyπ 4).hom v)) =
    ((awQChains (TopCat.of A)).homologyπ 3).hom (rationalCycleFromIntegral (basisCoefficientChain A) 3 w) := by
  let P := TopPair.ofSubset (X:=TopCat.of X) A
  let rv := rationalCycleFromIntegral (rationalizeRelative A) 4 v
  let rw' := rationalCycleFromIntegral (basisCoefficientChain A) 3 w
  let ar := ((basisCoefficientChain X).f 4).hom a
  have h := rationalize_literal_lifts A 3 _ a _ lift face
  have proj := rationalCycleFromIntegral_i (rationalizeRelative A) 4 v
  have sub := rationalCycleFromIntegral_i (basisCoefficientChain A) 3 w
  have first := h.1.trans proj.symm
  have second := (congrArg ((qPush (TopCat.ofHom (singularSubspaceInclusion A))).f 3).hom sub).trans h.2
  have d := (P.shortExact_singularChainComplexShortComplex coeff).moduleCat_δ_homologyπ 4 3 rfl rv ar first rw' second
  have vv := rationalCycleFromIntegral_π (rationalizeRelative A) 4 v
  exact (congrArg (P.singularHomologyδ coeff 4 3 rfl).hom vv.symm).trans d
#print axioms rationalizedIntegralLift_connects
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
