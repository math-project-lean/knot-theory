import PD081057OpenDeltaRepresentativeV2

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

/-- An exact witness in the literal original signed ordinary row determines
both cycle representatives and computes the fixed open union boundary.
The sole chain equation is supplied by the original signed middle witness. -/
theorem actual_ordinary_open_delta_from_signed_middle
    (Y : TopCat.{0}) (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (a : (actualOrdinarySmallRow Y U V).X₂.X (q+1))
    (b : (actualOrdinarySmallRow Y U V).X₁.X q)
    (hb : ((actualOrdinarySmallRow Y U V).f.f q).hom b =
      ((actualOrdinarySmallRow Y U V).X₂.d (q+1) q).hom a) :
    ∃ (z : (actualOrdinarySmallRow Y U V).X₃.cycles (q+1))
      (bC : (actualOrdinarySmallRow Y U V).X₁.cycles q),
      ((actualOrdinarySmallRow Y U V).X₃.iCycles (q+1)).hom z =
        ((actualOrdinarySmallRow Y U V).g.f (q+1)).hom a ∧
      ((actualOrdinarySmallRow Y U V).X₁.iCycles q).hom bC = b ∧
      (actualOpenOrdinaryBoundary Y U V hU hV q).hom
        ((actualAmbientSmallUnionHomologyIso Y U V hU hV (q+1)).hom
          (((actualOrdinarySmallRow Y U V).X₃.homologyπ (q+1)).hom z)) =
        ((actualOrdinarySmallRow Y U V).X₁.homologyπ q).hom bC := by
  let S := actualOrdinarySmallRow Y U V
  let r := (ComplexShape.down ℕ).next q
  let : Mono S.f := (actual_ordinary_small_exact Y U V).mono_f
  have hMono : Mono (S.f.f r) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval _ _ r).map S.f))
  have hInject : Function.Injective (S.f.f r).hom :=
    (ModuleCat.mono_iff_injective (S.f.f r)).mp hMono
  have hdd : S.X₂.d (q+1) q ≫ S.X₂.d q r = 0 := by
    simp only [HomologicalComplex.d_comp_d]
  have hSq := ConcreteCategory.congr_hom hdd a
  have hf := ConcreteCategory.congr_hom (S.f.comm q r) b
  change (S.X₂.d q r).hom ((S.X₂.d (q+1) q).hom a) = 0 at hSq
  change (S.X₂.d q r).hom ((S.f.f q).hom b) =
    (S.f.f r).hom ((S.X₁.d q r).hom b) at hf
  change (S.f.f q).hom b = (S.X₂.d (q+1) q).hom a at hb
  have hbc : (S.X₁.d q r).hom b = 0 := by
    apply hInject
    calc
      (S.f.f r).hom ((S.X₁.d q r).hom b) =
        (S.X₂.d q r).hom ((S.f.f q).hom b) := hf.symm
      _ = 0 := by rw [hb]; exact hSq
      _ = (S.f.f r).hom 0 := (map_zero _).symm
  have hfg := ConcreteCategory.congr_hom (congrArg (fun F => F.f q) S.zero) b
  change (S.g.f q).hom ((S.f.f q).hom b) = 0 at hfg
  have hg := ConcreteCategory.congr_hom (S.g.comm (q+1) q) a
  change (S.X₃.d (q+1) q).hom ((S.g.f (q+1)).hom a) =
    (S.g.f q).hom ((S.X₂.d (q+1) q).hom a) at hg
  have hzc : (S.X₃.d (q+1) q).hom ((S.g.f (q+1)).hom a) = 0 := by
    calc
      _ = (S.g.f q).hom ((S.X₂.d (q+1) q).hom a) := hg
      _ = 0 := by rw [← hb]; exact hfg
  let z := S.X₃.moduleCatCyclesMk ((S.g.f (q+1)).hom a) q (by simp) hzc
  let bC := S.X₁.moduleCatCyclesMk b r rfl hbc
  have hz : (S.X₃.iCycles (q+1)).hom z = (S.g.f (q+1)).hom a := by
    simp only [z,HomologicalComplex.iCycles_moduleCatCyclesMk]
  have hbC : (S.X₁.iCycles q).hom bC = b := by
    simp only [bC,HomologicalComplex.iCycles_moduleCatCyclesMk]
  refine ⟨z,bC,hz,hbC,?_⟩
  apply actual_open_delta_representative Y U V hU hV q z a hz.symm bC
  change (S.f.f q).hom ((S.X₁.iCycles q).hom bC) = (S.X₂.d (q+1) q).hom a
  exact (congrArg (S.f.f q).hom hbC).trans hb

#print axioms actual_ordinary_open_delta_from_signed_middle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
