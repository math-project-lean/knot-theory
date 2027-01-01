import PD081057ActualDeltaLift
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

/-- The original comparison inverse supplies a full-union representative; its
restriction and the chosen sum-denominator representative differ by a genuine
coboundary in the SAME original sum-denominator dual complex. -/
theorem actual_intersection_inverse_correction (Y : TopCat.{0}) (K L : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (p : ℕ)
    (b : (dualSupportRow K L).X₁.cycles (p+1)) :
    let F := (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map
      (PD05.ambientSmallToFull K L).op
    ∃ (a : (relativeCochains Y (K ∩ L)ᶜ).X (p+1))
      (ha : (relativeCochains Y (K ∩ L)ᶜ).d (p+1) (p+2) a = 0),
      (relativeCochains Y (K ∩ L)ᶜ).homologyπ (p+1)
        ((relativeCochains Y (K ∩ L)ᶜ).moduleCatCyclesMk a (p+2) (by simp) ha) =
          (supportIntersectionComparisonIso K L hK hL (p+1)).inv
            ((dualSupportRow K L).X₁.homologyπ (p+1) b) ∧
      ∃ ell : (dualSupportRow K L).X₁.X p,
        (dualSupportRow K L).X₁.d p (p+1) ell =
          (dualSupportRow K L).X₁.iCycles (p+1) b -
            (show (dualSupportRow K L).X₁.X (p+1) from F.f (p+1) a) := by
  dsimp only
  let C := relativeCochains Y (K ∩ L)ᶜ
  let T := (dualSupportRow K L).X₁
  let F := (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map
    (PD05.ambientSmallToFull K L).op
  let e := supportIntersectionComparisonIso K L hK hL (p+1)
  obtain ⟨a,ha,he⟩ := C.exists_homologyπ_moduleCatCyclesMk_eq (p+2) (by simp)
    (e.inv (T.homologyπ (p+1) b))
  refine ⟨a,ha,he,?_⟩
  have hm := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    F a (p+2) (by simp) ha
  have hc := congrArg (fun x => e.hom x) he
  have hid : e.hom (e.inv (T.homologyπ (p+1) b)) = T.homologyπ (p+1) b :=
    ConcreteCategory.congr_hom e.inv_hom_id _
  have hfa : T.d (p+1) (p+2) (F.f (p+1) a) = 0 := by
    have hh := ConcreteCategory.congr_hom (F.comm (p+1) (p+2)) a
    change T.d (p+1) (p+2) (F.f (p+1) a) = F.f (p+2) (C.d (p+1) (p+2) a) at hh
    exact hh.trans (by rw [ha,map_zero])
  have heq : T.homologyπ (p+1) b = T.homologyπ (p+1)
      (T.moduleCatCyclesMk (F.f (p+1) a) (p+2) (by simp) hfa) := by
    exact (hc.trans hid).symm.trans hm
  obtain ⟨ell,hell⟩ := (T.moduleCat_homologyπ_eq_iff (n:=p+1) (m:=p) (by simp) _ _).mp heq
  refine ⟨ell,?_⟩
  simpa only [HomologicalComplex.iCycles_moduleCatCyclesMk] using hell
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
