import P009HomologyBridge

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits

namespace P009Bridge
universe u
variable {R : Type u} [Ring R]

theorem quotientMap_bijective {S T : ShortComplex (ModuleCat.{u} R)}
    (f : S ⟶ T) [ShortComplex.QuasiIso f] : Function.Bijective (quotientMap f) := by
  have h := (quotientMapData f).quasiIso_iff.mp (inferInstance : ShortComplex.QuasiIso f)
  exact (ConcreteCategory.isIso_iff_bijective _).mp h

theorem short_cycle_lift_of_quasiIso {S T : ShortComplex (ModuleCat.{u} R)}
    (f : S ⟶ T) [ShortComplex.QuasiIso f]
    (y : T.X₂) (hy : T.g.hom y = 0) :
    ∃ (x : S.X₂), S.g.hom x = 0 ∧ ∃ (b : T.X₁), y - f.τ₂.hom x = T.f.hom b := by
  obtain ⟨xq, hxq⟩ := (quotientMap_bijective f).2 (T.moduleCatToCycles.range.mkQ ⟨y, hy⟩)
  obtain ⟨x, rfl⟩ := S.moduleCatToCycles.range.mkQ_surjective xq
  change T.moduleCatToCycles.range.mkQ ((cycleMap f) x) =
    T.moduleCatToCycles.range.mkQ ⟨y, hy⟩ at hxq
  obtain ⟨b, hb⟩ := (Submodule.Quotient.eq _).mp hxq.symm
  exact ⟨x.val, x.property, b, (congrArg Subtype.val hb).symm⟩

theorem short_filling_lift_of_quasiIso {S T : ShortComplex (ModuleCat.{u} R)}
    (f : S ⟶ T) [ShortComplex.QuasiIso f]
    (x : S.X₂) (hx : S.g.hom x = 0) (b : T.X₁)
    (hb : T.f.hom b = f.τ₂.hom x) :
    ∃ (a : S.X₁), S.f.hom a = x := by
  have hz : quotientMap f (S.moduleCatToCycles.range.mkQ ⟨x, hx⟩) = 0 := by
    change T.moduleCatToCycles.range.mkQ ((cycleMap f) ⟨x, hx⟩) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨b, Subtype.ext hb⟩
  have hxz : S.moduleCatToCycles.range.mkQ ⟨x, hx⟩ = 0 :=
    (quotientMap_bijective f).1 (hz.trans (map_zero (quotientMap f)).symm)
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hxz
  exact ⟨a, congrArg Subtype.val ha⟩

theorem cycle_lift_of_quasiIso {K L : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : K ⟶ L) [QuasiIso f] (n : ℕ) (y : L.X n)
    (hy : (L.d n (n-1)).hom y = 0) :
    ∃ (x : K.X n), (K.d n (n-1)).hom x = 0 ∧
      ∃ (b : L.X (n+1)), y - (f.f n).hom x = (L.d (n+1) n).hom b := by
  let g := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R)
    (ComplexShape.down ℕ) (n+1) n (n-1)).map f
  haveI : ShortComplex.QuasiIso g :=
    (quasiIsoAt_iff' f (n+1) n (n-1) (by simp) (by cases n <;> simp)).mp inferInstance
  exact short_cycle_lift_of_quasiIso g y hy

theorem filling_lift_of_quasiIso {K L : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : K ⟶ L) [QuasiIso f] (n : ℕ) (x : K.X n)
    (hx : (K.d n (n-1)).hom x = 0) (b : L.X (n+1))
    (hb : (L.d (n+1) n).hom b = (f.f n).hom x) :
    ∃ (a : K.X (n+1)), (K.d (n+1) n).hom a = x := by
  let g := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R)
    (ComplexShape.down ℕ) (n+1) n (n-1)).map f
  haveI : ShortComplex.QuasiIso g :=
    (quasiIsoAt_iff' f (n+1) n (n-1) (by simp) (by cases n <;> simp)).mp inferInstance
  exact short_filling_lift_of_quasiIso g x hx b hb

end P009Bridge
