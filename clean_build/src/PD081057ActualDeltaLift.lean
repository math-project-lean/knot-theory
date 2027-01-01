import PD081057ActualDeltaRepresentative
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 PD07Reentry1056

/-- Every original finite-support cohomology class admits actual cochain lifts
whose positive differential represents its actual connecting class. -/
theorem actual_support_delta_lifts (Y : TopCat.{0}) (K L : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (q : ℕ)
    (x : supportCohomology Y coeff (K ∪ L) q) :
    ∃ (z₃ : (dualSupportRow K L).X₃.cycles q)
      (a : (dualSupportRow K L).X₂.X q)
      (z₁ : (dualSupportRow K L).X₁.cycles (q+1)),
      (((dualSupportRow K L).X₃.homologyπ q).hom z₃ = x) ∧
      (((dualSupportRow K L).g.f q).hom a = ((dualSupportRow K L).X₃.iCycles q).hom z₃) ∧
      (((dualSupportRow K L).f.f (q+1)).hom (((dualSupportRow K L).X₁.iCycles (q+1)).hom z₁) =
        ((dualSupportRow K L).X₂.d q (q+1)).hom a) ∧
      supportCohomologyBoundary K L hK hL q x =
        (supportIntersectionComparisonIso K L hK hL (q+1)).inv
          (((dualSupportRow K L).X₁.homologyπ (q+1)).hom z₁) := by
  let hS := dualSupportRow_shortExact K L
  obtain ⟨b,hb,he⟩ := (dualSupportRow K L).X₁.exists_homologyπ_moduleCatCyclesMk_eq
    (q+2) (by simp) ((hS.δ q (q+1) rfl).hom x)
  let z₁ := (dualSupportRow K L).X₁.moduleCatCyclesMk b (q+2) (by simp) hb
  have he' : (hS.δ q (q+1) rfl).hom x = ((dualSupportRow K L).X₁.homologyπ (q+1)).hom z₁ := he.symm
  obtain ⟨a,z₃,hd,hg,hx⟩ := hS.moduleCat_exists_d_eq_of_δ_eq q (q+1) rfl x z₁ he'
  refine ⟨z₃,a,z₁,hx,hg,hd.symm,?_⟩
  have hr := actual_support_delta_representative Y K L hK hL q z₃ a hg z₁ hd.symm
  exact (congrArg (fun v => supportCohomologyBoundary K L hK hL q v) hx).symm.trans hr
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
