import PD081057PhysicalOneCycle
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 PD07Reentry1056

/-- Positive precomposition is the actual differential of the middle cochain
object of the original signed support short-exact row. -/
theorem actual_dual_middle_differential (Y : TopCat.{0}) (K L : Set Y) (q : ℕ)
    (a : (dualSupportRow K L).X₂.X q) :
    ((dualSupportRow K L).X₂.d q (q+1)).hom a =
      (PD05.actualSmallSupportRow K L).X₂.d (q+1) q ≫ a := rfl

/-- Exact original finite-support connecting representative, including the
actual comparison inverse. The unit coefficient comes from the checked native
moduleCat delta theorem, not from exactness or a chosen normalization. -/
theorem actual_support_delta_representative (Y : TopCat.{0}) (K L : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (q : ℕ)
    (z₃ : (dualSupportRow K L).X₃.cycles q)
    (a : (dualSupportRow K L).X₂.X q)
    (ha : ((dualSupportRow K L).g.f q).hom a =
      ((dualSupportRow K L).X₃.iCycles q).hom z₃)
    (z₁ : (dualSupportRow K L).X₁.cycles (q+1))
    (hb : ((dualSupportRow K L).f.f (q+1)).hom
      (((dualSupportRow K L).X₁.iCycles (q+1)).hom z₁) =
      ((dualSupportRow K L).X₂.d q (q+1)).hom a) :
    supportCohomologyBoundary K L hK hL q
      (((dualSupportRow K L).X₃.homologyπ q).hom z₃) =
      (supportIntersectionComparisonIso K L hK hL (q+1)).inv
        (((dualSupportRow K L).X₁.homologyπ (q+1)).hom z₁) := by
  have h := (dualSupportRow_shortExact K L).moduleCat_δ_homologyπ q (q+1) rfl z₃ a ha z₁ hb
  exact congrArg (fun v => (supportIntersectionComparisonIso K L hK hL (q+1)).inv v) h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
