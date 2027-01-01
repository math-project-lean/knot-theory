import PD081057FourCellAnnihilatorV3

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits TopCat
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

/-- The union-side signed split on one literal four-cell source. The original
finite-support witness supplies the cochains and hGamma; the two right terms
use exactly the same degree component of actualFourCellForget as the left. -/
theorem actual_four_cell_ambient_cap_sub
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (Gamma AK AL : (awQChains Y).X p ⟶ coeff)
    (hGamma : Gamma = AK - AL) :
    (actualFourCellForget Y K L U V).f (p + (q + 1)) ≫
      PD01Data.actual.cap Y p (q + 1) Gamma =
    ((actualFourCellForget Y K L U V).f (p + (q + 1)) ≫
      PD01Data.actual.cap Y p (q + 1) AK) -
    ((actualFourCellForget Y K L U V).f (p + (q + 1)) ≫
      PD01Data.actual.cap Y p (q + 1) AL) := by
  have hcap :
      PD01Data.actual.cap Y p (q + 1) Gamma =
        PD01Data.actual.cap Y p (q + 1) AK - PD01Data.actual.cap Y p (q + 1) AL := by
    rw [hGamma]
    apply eq_sub_iff_add_eq.mpr
    rw [← PD03Reentry1024.cap_add SC20.actual PD01Data.actual Y p (q + 1) (AK - AL) AL,
      sub_add_cancel]
  rw [hcap, Preadditive.comp_sub]

#print axioms actual_four_cell_ambient_cap_sub

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
