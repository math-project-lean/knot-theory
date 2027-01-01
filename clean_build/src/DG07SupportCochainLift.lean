import DG07SupportSmallComparison
import SC24OriginalCup

/-! Transport a genuinely small relative cocycle to the literal ordinary
support quotient. The comparison retains an explicit coboundary, so its
ordinary cohomology class and every closed-cycle evaluation are fixed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open SC20Actual SC22 SC24 AD02Reentry1015
open P009Applications P022SelectedSupport

variable {Y : Type} [TopologicalSpace Y]

abbrev ordinarySubsetPair (U : Set Y) : SSetPair :=
  TopPair.toSSetPair.obj (TopPair.ofSubset (X:=TopCat.of Y) U)

abbrev ordinaryUnionPair (U V : Set Y) : SSetPair :=
  TopPair.toSSetPair.obj (TopPair.ofSubset (X:=TopCat.of Y) (U ∪ V))

def unionLeftToSmall (U V : Set Y) : ordinarySubsetPair U ⟶ unionSmallPair U V :=
  SSetPair.homMk ((ordinarySupportIso U).hom ≫ SSet.Subcomplex.homOfLE le_sup_left)
    (𝟙 _) (by ext q s; rfl)

def unionRightToSmall (U V : Set Y) : ordinarySubsetPair V ⟶ unionSmallPair U V :=
  SSetPair.homMk ((ordinarySupportIso V).hom ≫ SSet.Subcomplex.homOfLE le_sup_right)
    (𝟙 _) (by ext q s; rfl)

theorem unionLeftToSmall_quotient (U V : Set Y) (k : ℕ) :
    ((ordinarySubsetPair U).chainComplexπ rationalCoeff).f k ≫
      (SSetPair.chainComplexMap (unionLeftToSmall U V) rationalCoeff).f k =
        ((unionSmallPair U V).chainComplexπ rationalCoeff).f k := by
  have h := SSetPair.chainComplexπ_naturality rationalCoeff (unionLeftToSmall U V)
  change ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _) ≫ _ = _ at h
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at h
  exact congrArg (fun f => f.f k) h.symm

theorem unionSmallToOrdinary_quotient (U V : Set Y) (k : ℕ) :
    ((unionSmallPair U V).chainComplexπ rationalCoeff).f k ≫
      (SSetPair.chainComplexMap (unionSmallToOrdinary U V) rationalCoeff).f k =
        ((ordinaryUnionPair U V).chainComplexπ rationalCoeff).f k := by
  have h := SSetPair.chainComplexπ_naturality rationalCoeff (unionSmallToOrdinary U V)
  rw [unionSmallToOrdinary_right] at h
  change ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _) ≫ _ = _ at h
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at h
  exact congrArg (fun f => f.f k) h.symm

theorem ordinarySupportLift_exists (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (k : ℕ) (a : RelativeCochain (unionSmallPair U V) (k+1))
    (ha : relativeCochainD (unionSmallPair U V) (k+1) a = 0) :
    ∃ b : RelativeCochain (ordinaryUnionPair U V) (k+1),
      relativeCochainD (ordinaryUnionPair U V) (k+1) b = 0 ∧
      ∃ e : RelativeCochain (unionSmallPair U V) k,
        a - (SSetPair.chainComplexMap (unionSmallToOrdinary U V) rationalCoeff).f (k+1) ≫ b =
          ((unionSmallPair U V).chainComplex rationalCoeff).d (k+1) k ≫ e := by
  let f := SSetPair.chainComplexMap (unionSmallToOrdinary U V) rationalCoeff
  letI := unionSmallToOrdinary_quasiIso U V hU hV
  let g := (HomologicalComplex.shortComplexFunctor' (ModuleCat ℚ)
    (ComplexShape.down ℕ) (k+2) (k+1) k).map f
  haveI : ShortComplex.QuasiIso g :=
    (quasiIsoAt_iff' f (k+2) (k+1) k (by simp) (by simp)).mp inferInstance
  exact P022Homological.dual_short_cycle_lift_of_quasiIso g complexCoeff a ha

structure OrdinarySupportLift (U V : Set Y) (k : ℕ)
    (a : RelativeCochain (unionSmallPair U V) (k+1)) where
  cochain : RelativeCochain (ordinaryUnionPair U V) (k+1)
  closed : relativeCochainD (ordinaryUnionPair U V) (k+1) cochain = 0
  primitive : RelativeCochain (unionSmallPair U V) k
  comparison : a -
    (SSetPair.chainComplexMap (unionSmallToOrdinary U V) rationalCoeff).f (k+1) ≫ cochain =
      ((unionSmallPair U V).chainComplex rationalCoeff).d (k+1) k ≫ primitive

def ordinarySupportLift (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (k : ℕ) (a : RelativeCochain (unionSmallPair U V) (k+1))
    (ha : relativeCochainD (unionSmallPair U V) (k+1) a = 0) :
    OrdinarySupportLift U V k a := by
  let h := ordinarySupportLift_exists U V hU hV k a ha
  exact ⟨Classical.choose h,(Classical.choose_spec h).1,
    Classical.choose (Classical.choose_spec h).2,
      Classical.choose_spec (Classical.choose_spec h).2⟩

theorem OrdinarySupportLift.forget_coboundary {U V : Set Y} {k : ℕ}
    {a : RelativeCochain (unionSmallPair U V) (k+1)} (L : OrdinarySupportLift U V k a) :
    @Sub.sub (Cochain (Singular (Y:=Y)) (k+1)) inferInstance
      (relativeForget (unionSmallPair U V) (k+1) a)
      (relativeForget (ordinaryUnionPair U V) (k+1) L.cochain) =
        cochainD (Singular (Y:=Y)) k
          (relativeForget (unionSmallPair U V) k L.primitive) := by
  have h := congrArg (fun t => ((unionSmallPair U V).chainComplexπ rationalCoeff).f (k+1) ≫ t)
    L.comparison
  rw [comp_sub,← Category.assoc,unionSmallToOrdinary_quotient] at h
  change @Sub.sub (Cochain (Singular (Y:=Y)) (k+1)) inferInstance
      (relativeForget (unionSmallPair U V) (k+1) a)
      (relativeForget (ordinaryUnionPair U V) (k+1) L.cochain) =
    relativeForget (unionSmallPair U V) (k+1)
      (relativeCochainD (unionSmallPair U V) k L.primitive) at h
  rw [relativeForget_d] at h
  exact h

theorem OrdinarySupportLift.forget_on_cycle {U V : Set Y} {k : ℕ}
    {a : RelativeCochain (unionSmallPair U V) (k+1)} (L : OrdinarySupportLift U V k a)
    (z : ((Singular (Y:=Y)).chainComplex rationalCoeff).X (k+1))
    (hz : (((Singular (Y:=Y)).chainComplex rationalCoeff).d (k+1) k).hom z = 0) :
    (relativeForget (unionSmallPair U V) (k+1) a).hom z =
      (relativeForget (ordinaryUnionPair U V) (k+1) L.cochain).hom z := by
  have h := ConcreteCategory.congr_hom L.forget_coboundary z
  change _ - _ = (relativeForget (unionSmallPair U V) k L.primitive).hom
    ((((Singular (Y:=Y)).chainComplex rationalCoeff).d (k+1) k).hom z) at h
  rw [hz,map_zero] at h
  exact sub_eq_zero.mp h

theorem OrdinarySupportLift.forget_on_relative_cycle {U V : Set Y} {k : ℕ}
    {a : RelativeCochain (unionSmallPair U V) (k+1)} (L : OrdinarySupportLift U V k a)
    (z : ((Singular (Y:=Y)).chainComplex rationalCoeff).X (k+1))
    (hz : (((unionSmallPair U V).chainComplex rationalCoeff).d (k+1) k).hom
      ((((unionSmallPair U V).chainComplexπ rationalCoeff).f (k+1)).hom z) = 0) :
    (relativeForget (unionSmallPair U V) (k+1) a).hom z =
      (relativeForget (ordinaryUnionPair U V) (k+1) L.cochain).hom z := by
  have h := ConcreteCategory.congr_hom L.comparison
    ((((unionSmallPair U V).chainComplexπ rationalCoeff).f (k+1)).hom z)
  have hq := ConcreteCategory.congr_hom (unionSmallToOrdinary_quotient U V (k+1)) z
  change ((SSetPair.chainComplexMap (unionSmallToOrdinary U V) rationalCoeff).f (k+1)).hom
    ((((unionSmallPair U V).chainComplexπ rationalCoeff).f (k+1)).hom z) =
      (((ordinaryUnionPair U V).chainComplexπ rationalCoeff).f (k+1)).hom z at hq
  change a.hom ((((unionSmallPair U V).chainComplexπ rationalCoeff).f (k+1)).hom z) -
    L.cochain.hom (((SSetPair.chainComplexMap (unionSmallToOrdinary U V) rationalCoeff).f
      (k+1)).hom ((((unionSmallPair U V).chainComplexπ rationalCoeff).f (k+1)).hom z)) =
    L.primitive.hom ((((unionSmallPair U V).chainComplex rationalCoeff).d (k+1) k).hom
      ((((unionSmallPair U V).chainComplexπ rationalCoeff).f (k+1)).hom z)) at h
  rw [hq,hz,map_zero] at h
  exact sub_eq_zero.mp h

theorem unionSmall_closed_of_left (U V : Set Y) (k : ℕ)
    (z : ((Singular (Y:=Y)).chainComplex rationalCoeff).X (k+1))
    (hz : (((ordinarySubsetPair U).chainComplex rationalCoeff).d (k+1) k).hom
      ((((ordinarySubsetPair U).chainComplexπ rationalCoeff).f (k+1)).hom z) = 0) :
    (((unionSmallPair U V).chainComplex rationalCoeff).d (k+1) k).hom
      ((((unionSmallPair U V).chainComplexπ rationalCoeff).f (k+1)).hom z) = 0 := by
  let f := SSetPair.chainComplexMap (unionLeftToSmall U V) rationalCoeff
  have h := ConcreteCategory.congr_hom (f.comm (k+1) k)
    ((((ordinarySubsetPair U).chainComplexπ rationalCoeff).f (k+1)).hom z)
  have hq := ConcreteCategory.congr_hom (unionLeftToSmall_quotient U V (k+1)) z
  change (f.f (k+1)).hom ((((ordinarySubsetPair U).chainComplexπ rationalCoeff).f (k+1)).hom z) =
      (((unionSmallPair U V).chainComplexπ rationalCoeff).f (k+1)).hom z at hq
  change (((unionSmallPair U V).chainComplex rationalCoeff).d (k+1) k).hom
    ((f.f (k+1)).hom ((((ordinarySubsetPair U).chainComplexπ rationalCoeff).f (k+1)).hom z)) =
      (f.f k).hom ((((ordinarySubsetPair U).chainComplex rationalCoeff).d (k+1) k).hom
        ((((ordinarySubsetPair U).chainComplexπ rationalCoeff).f (k+1)).hom z)) at h
  rw [hq,hz,map_zero] at h
  exact h

theorem OrdinarySupportLift.forget_on_left_relative_cycle {U V : Set Y} {k : ℕ}
    {a : RelativeCochain (unionSmallPair U V) (k+1)} (L : OrdinarySupportLift U V k a)
    (z : ((Singular (Y:=Y)).chainComplex rationalCoeff).X (k+1))
    (hz : (((ordinarySubsetPair U).chainComplex rationalCoeff).d (k+1) k).hom
      ((((ordinarySubsetPair U).chainComplexπ rationalCoeff).f (k+1)).hom z) = 0) :
    (relativeForget (unionSmallPair U V) (k+1) a).hom z =
      (relativeForget (ordinaryUnionPair U V) (k+1) L.cochain).hom z :=
  L.forget_on_relative_cycle z (unionSmall_closed_of_left U V k z hz)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
