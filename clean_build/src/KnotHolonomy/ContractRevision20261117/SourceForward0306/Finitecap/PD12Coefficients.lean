import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08SC20FilledKroneckerScalar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08TensorCochainEvaluationEquiv
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08FirstHermitianNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC20Actual CurrentCoefficients

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The SC20 carrier is retained literally in the coefficient extension. -/
def originalCarrier := SC20.actual.carrier x d n hn

theorem originalCarrier_exact : originalCarrier x d n hn = actualSC20Current x d n hn :=
  SC20.actual.actualCarrier x d n hn

def originalRelativeChainIso := (originalCarrier x d n hn).relativeComplex

theorem originalRelativeChainIso_exact :
    originalRelativeChainIso x d n hn =
      tensorPairChainIso (originalBoundarySimplicialPair x d n hn) := rfl

def originalOrdinaryHomologyIso (k : ℕ) :=
  tensorSingularHomologyIso (TopCat.of (Filled x d n)) k

def originalRelativeHomologyIso (k : ℕ) :=
  actualFilledRelativeTensorHomologyIso x d n hn k

theorem originalRelativeHomology_left (k : ℕ) :
    (originalRelativeHomologyIso x d n hn k).hom ≫
      (originalRelativeHomologyIso x d n hn k).inv = 𝟙 _ :=
  (originalRelativeHomologyIso x d n hn k).hom_inv_id

theorem originalRelativeHomology_right (k : ℕ) :
    (originalRelativeHomologyIso x d n hn k).inv ≫
      (originalRelativeHomologyIso x d n hn k).hom = 𝟙 _ :=
  (originalRelativeHomologyIso x d n hn k).inv_hom_id

theorem originalQuotientSquare :
    complexifyChain.map
        ((originalBoundarySimplicialPair x d n hn).chainComplexπ rationalCoeff) ≫
      (originalRelativeChainIso x d n hn).hom =
    (tensorSSetActualNat.app (originalBoundarySimplicialPair x d n hn).right).hom ≫
      (originalBoundarySimplicialPair x d n hn).chainComplexπ ccCoeff :=
  filledRelativeCoefficientExtension_quotient x d n hn

theorem originalAdmissibleSquare :
    complexifyChain.map (originalCarrier x d n hn).relativeComparison ≫
      (originalRelativeChainIso x d n hn).hom =
    (originalCarrier x d n hn).smoothRelativeComplex.hom ≫
      SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) ccCoeff :=
  SC20.actual.complexNatural x d n hn

/-- Complex-valued rational singular cochains and complex-linear cochains
on the actual relative quotient are identified by evaluation at 1 tensor z. -/
def originalRelativeCochainEquiv (k : ℕ) :=
  tensorCochainEquiv (originalRelativeChainIso x d n hn) k

theorem originalRelativeCochain_closed_iff (k : ℕ)
    (a : QComplexCochain (filledRelativeQChains x d n hn) k) :
    ((actualFilledRelativeComplexChains x d n hn).sc k).f ≫
        originalRelativeCochainEquiv x d n hn k a = 0 ↔
      ((filledRelativeQChains x d n hn).sc k).f ≫ a = 0 :=
  tensorCochainEquiv_closed_iff (originalRelativeChainIso x d n hn) k a

theorem originalRelativeCochain_d (k : ℕ)
    (a : QComplexCochain (filledRelativeQChains x d n hn) k) :
    originalRelativeCochainEquiv x d n hn (k+1)
      ((filledRelativeQChains x d n hn).d (k+1) k ≫ a) =
    (actualFilledRelativeComplexChains x d n hn).d (k+1) k ≫
      originalRelativeCochainEquiv x d n hn k a :=
  tensorCochain_coboundary (originalRelativeChainIso x d n hn) k a

theorem originalKroneckerScalar (k : ℕ)
    (a : QComplexCochain (filledRelativeQChains x d n hn) k)
    (ha : ((filledRelativeQChains x d n hn).sc k).f ≫ a = 0) (c : ℂ)
    (z : (filledRelativeQChains x d n hn).homology k) :
    chainKronecker ((actualFilledRelativeComplexChains x d n hn).sc k)
      (originalRelativeCochainEquiv x d n hn k a)
      (tensorCochain_closed (originalRelativeChainIso x d n hn) k a ha)
      ((originalRelativeHomologyIso x d n hn k).hom (c ⊗ₜ[ℚ] z)) =
    c • (show complexCoefficient from
      chainKronecker ((filledRelativeQChains x d n hn).sc k) a ha z) :=
  actualFilledRelativeKroneckerScalar x d n hn k a ha c z

/-- The scalar-extension homology witnesses are obtained from the actual
degree short complexes by the proved split-exact rational extension. -/
def originalRelativeSplitHomology (k : ℕ) :=
  ((filledRelativeQChains x d n hn).sc k).mapHomologyIso complexify

#print axioms originalRelativeChainIso
#print axioms originalRelativeHomologyIso
#print axioms originalQuotientSquare
#print axioms originalRelativeCochainEquiv
#print axioms originalKroneckerScalar
#print axioms originalRelativeSplitHomology

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
