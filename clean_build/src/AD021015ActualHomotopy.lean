import AD021015HomotopyEquationsV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
variable {Y : Type} [TopologicalSpace Y]
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)
/-- Actual Homotopy object on the admissible complex, from the literal
original signed subdivision and original finite affine prismModel. -/
def subdivisionHomotopy : Homotopy (𝟙 (chains K)) (subdivision K hK) :=
  Homotopy.equivSubZero.symm (Homotopy.mkChainComplex
    (𝟙 (chains K) - subdivision K hK) (prismX K hK)
    (by exact (homotopy_zero K hK).symm)
    (by intro n; exact (homotopy_succ K hK n).symm))
#print axioms subdivisionHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
