import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentRelativeTensorHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualComplexCochain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20ScalarExtension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SC20Actual

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

abbrev originalBoundarySimplicialPair :=
  TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)

def actualFilledRelativeComplexChains :=
  (originalBoundarySimplicialPair x d n hn).chainComplex ccCoeff

def actualFilledRelativeTensorChainIso :
    complexifyChain.obj (filledRelativeQChains x d n hn) ≅ actualFilledRelativeComplexChains x d n hn :=
  tensorPairChainIso (originalBoundarySimplicialPair x d n hn)

def actualFilledRelativeTensorHomologyIso (k : ℕ) :
    complexify.obj ((filledRelativeQChains x d n hn).homology k) ≅
      (actualFilledRelativeComplexChains x d n hn).homology k :=
  tensorPairHomologyIso (originalBoundarySimplicialPair x d n hn) k

/-- The smooth-to-continuous inclusion is the literal SC20 subcomplex map.
Complex extension commutes with that map on the actual relative quotients. -/
theorem actualFilledSmoothRelativeTensorInclusion :
    complexifyChain.map (SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) rqCoeff) ≫
      (actualFilledRelativeTensorChainIso x d n hn).hom =
    (tensorPairChainIso (filledSmoothBoundaryPair x d n hn)).hom ≫
      SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) ccCoeff :=
  tensorPairChainIso_natural (filledSmoothBoundaryInclusion x d n hn)

private def liftComplexValue : SC20Actual.complexCoeff ⟶ restrictComplex.obj complexCoefficient :=
  ModuleCat.ofHom (X := SC20Actual.complexCoeff) (Y := restrictComplex.obj complexCoefficient)
    { toFun := ULift.up
      map_add' := by intro a b; rfl
      map_smul' := by
        intro q c
        apply ULift.ext
        change q • c = (q : ℂ) * c
        rw [Algebra.smul_def]
        rfl }

def actualFilledRelativeTensorCochain (k : ℕ) (a : filledRelativeComplexCochain x d n hn k) :
    ComplexCochain (actualFilledRelativeComplexChains x d n hn) k :=
  tensorCochain (actualFilledRelativeTensorChainIso x d n hn) k (a ≫ liftComplexValue)

theorem actualFilledRelativeTensorCoboundary (k : ℕ) (a : filledRelativeComplexCochain x d n hn k) :
    actualFilledRelativeTensorCochain x d n hn (k+1) (relativeCochainD _ k a) =
      (actualFilledRelativeComplexChains x d n hn).d (k+1) k ≫
        actualFilledRelativeTensorCochain x d n hn k a := by
  unfold actualFilledRelativeTensorCochain relativeCochainD
  rw [Category.assoc]
  exact tensorCochain_coboundary _ _ _

#print axioms actualFilledRelativeTensorHomologyIso
#print axioms actualFilledSmoothRelativeTensorInclusion
#print axioms actualFilledRelativeTensorCoboundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
