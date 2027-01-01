import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12PhysicalPairing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12KroneckerReadback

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
open DG01 DG01.RationalCap CurrentCoefficients
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The constructed rational physical cup form is the actual original
complex-valued Kronecker evaluation after the literal coefficient cast,
using the original relative-to-ordinary quotient in the second slot. -/
theorem originalPhysicalCupPairing_native
    (A B : (dualQ (actualCapPair x d n hn)).homology 2) :
    kroneckerH2 (awQChains (capTop x d n))
      ((forgetCapH2 x d n hn).hom ((originalCapRelativeValue x d n hn).hom B))
      (PD11.originalPhysicalDuality x d n hn A) =
        (originalPhysicalCupPairing x d n hn A B : ℂ) := by
  have hv := ConcreteCategory.congr_hom
    (originalValueHomologyMap_natural (forgetChain (actualCapPair x d n hn)) 2) B
  have hk := originalKronecker_rationalUCT (awQChains (capTop x d n))
    ((HomologicalComplex.homologyMap (forgetQ (actualCapPair x d n hn)) 2).hom B)
    (PD11.originalPhysicalCapLinear x d n hn A)
  change (originalValueHomologyMap (awQChains (capTop x d n)) 2).hom
      ((HomologicalComplex.homologyMap (forgetQ (actualCapPair x d n hn)) 2).hom B) =
    (forgetCapH2 x d n hn).hom ((originalCapRelativeValue x d n hn).hom B) at hv
  exact (congrArg (fun C => kroneckerH2 (awQChains (capTop x d n)) C
    (PD11.originalPhysicalDuality x d n hn A)) hv.symm).trans hk

/-- First-slot-only conjugation on the native physical pairing. -/
theorem originalPhysicalHermitian_native (a b : ℂ)
    (A B : (dualQ (actualCapPair x d n hn)).homology 2) :
    originalPhysicalHermitian x d n hn (a ⊗ₜ[ℚ] A) (b ⊗ₜ[ℚ] B) =
      star a * b * kroneckerH2 (awQChains (capTop x d n))
        ((forgetCapH2 x d n hn).hom ((originalCapRelativeValue x d n hn).hom B))
        (PD11.originalPhysicalDuality x d n hn A) := by
  rw [originalPhysicalHermitian_tmul,originalPhysicalCupPairing_native]

#print axioms originalPhysicalCupPairing_native
#print axioms originalPhysicalHermitian_native
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
