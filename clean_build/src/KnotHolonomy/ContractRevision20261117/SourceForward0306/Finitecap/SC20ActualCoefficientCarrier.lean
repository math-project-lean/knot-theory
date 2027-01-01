import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20LiteralCapPairs
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentActualComplexChains
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentRelativeTensorComparison
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open CurrentCoefficients
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "P" => (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn))
local notation "Ps" => filledSmoothBoundaryPair x d n hn

/-- Literal native complex scalar extension of the original filled cap, with the same
unnormalized singular chain functor. -/
def filledCoefficientExtension :
    complexifyChain.obj (filledQChains x d n) ≅
      (filledSingular x d n).chainComplex ccCoeff :=
  actualTensorChainNatIso.app (TopCat.of (Filled x d n))

/-- Its ordinary and smooth relative counterparts use the actual boundary quotient. -/
def filledRelativeCoefficientExtension :
    complexifyChain.obj (filledRelativeQChains x d n hn) ≅ (P).chainComplex ccCoeff :=
  tensorPairChainIso P

def filledSmoothRelativeCoefficientExtension :
    complexifyChain.obj (filledSmoothRelativeQChains x d n hn) ≅ (Ps).chainComplex ccCoeff :=
  tensorPairChainIso Ps

theorem filledSmoothRelativeCoefficientExtension_natural :
    complexifyChain.map (filledRelativeComparison x d n hn) ≫
      (filledRelativeCoefficientExtension x d n hn).hom =
    (filledSmoothRelativeCoefficientExtension x d n hn).hom ≫
      SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) ccCoeff :=
  tensorPairChainIso_natural (filledSmoothBoundaryInclusion x d n hn)

theorem filledRelativeCoefficientExtension_quotient :
    complexifyChain.map ((P).chainComplexπ rationalCoeff) ≫
      (filledRelativeCoefficientExtension x d n hn).hom =
      (tensorSSetActualNat.app (P).right).hom ≫ (P).chainComplexπ ccCoeff :=
  tensorPairChainIso_π P

theorem filledSmoothRelativeCoefficientExtension_quotient :
    complexifyChain.map ((Ps).chainComplexπ rationalCoeff) ≫
      (filledSmoothRelativeCoefficientExtension x d n hn).hom =
      (tensorSSetActualNat.app (Ps).right).hom ≫ (Ps).chainComplexπ ccCoeff :=
  tensorPairChainIso_π Ps

def filledH2CoefficientExtension :
    complexify.obj ((rationalH 2).obj (TopCat.of (Filled x d n))) ≅
      currentH2CObject (Filled x d n) :=
  tensorSingularHomologyIso (TopCat.of (Filled x d n)) 2

#print axioms filledCoefficientExtension
#print axioms filledRelativeCoefficientExtension_quotient
#print axioms filledSmoothRelativeCoefficientExtension_quotient
#print axioms filledSmoothRelativeCoefficientExtension_natural
#print axioms filledH2CoefficientExtension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
