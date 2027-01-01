import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08KroneckerActualTensorComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08SC20ActualRelativeComplexConsumer

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SC20Actual

/-- Direct literal filled-relative consumer of the coefficient evaluation
comparison, for every complex-valued cocycle on the original rational
chains and every original relative homology class. -/
theorem actualFilledRelativeKroneckerScalar
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (k : ℕ) (a : QComplexCochain (filledRelativeQChains x d n hn) k)
    (ha : ((filledRelativeQChains x d n hn).sc k).f ≫ a = 0) (c : ℂ)
    (z : (filledRelativeQChains x d n hn).homology k) :
    chainKronecker ((actualFilledRelativeComplexChains x d n hn).sc k)
      (tensorCochain (actualFilledRelativeTensorChainIso x d n hn) k a)
      (tensorCochain_closed (actualFilledRelativeTensorChainIso x d n hn) k a ha)
      ((actualFilledRelativeTensorHomologyIso x d n hn k).hom (c ⊗ₜ[ℚ] z)) =
    c • (show complexCoefficient from chainKronecker ((filledRelativeQChains x d n hn).sc k) a ha z) :=
  tensorPairKronecker_evaluation (originalBoundarySimplicialPair x d n hn) k a ha c z

#print axioms actualFilledRelativeKroneckerScalar
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
