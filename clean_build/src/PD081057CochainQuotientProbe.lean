import PD081057CohomologyMiddle
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD07Reentry1056
#check HomologicalComplex.moduleCat_homologyπ_eq_iff
#check HomologicalComplex.exists_homologyπ_moduleCatCyclesMk_eq
#check HomologicalComplex.iCycles_moduleCatCyclesMk
#check HomologicalComplex.moduleCatCyclesMk
#check HomologicalComplex.shape
example (Y : TopCat.{0}) (K : Set Y) (p : ℕ) :
    supportCohomology Y coeff K p = (dualQ (TopPair.ofSubset Kᶜ)).homology p := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
