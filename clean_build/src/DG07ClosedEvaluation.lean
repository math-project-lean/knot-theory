import DG07CrossDiagonal

/-! Kronecker and cup invariance needed to consume an original normalized
diagonal tube. All maps below are actual maps of the original chains. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open SC20Actual SC22 SC24 CurrentCoefficients

theorem closedValue_cycle_equiv (S : SSet.{0}) (a : Cochain S 4)
    (ha : cochainD S 4 a = 0) (z w : (S.chainComplex rationalCoeff).cycles 4)
    (h : ((S.chainComplex rationalCoeff).homologyπ 4).hom z =
      ((S.chainComplex rationalCoeff).homologyπ 4).hom w) :
    a.hom (((S.chainComplex rationalCoeff).iCycles 4).hom z) =
      a.hom (((S.chainComplex rationalCoeff).iCycles 4).hom w) := by
  have hc : ((S.chainComplex rationalCoeff).sc 4).f ≫ a = 0 := by
    change (S.chainComplex rationalCoeff).d ((ComplexShape.down ℕ).prev 4) 4 ≫ a = 0
    rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
    exact ha
  have hr := congrArg (chainKronecker ((S.chainComplex rationalCoeff).sc 4) a hc).hom h
  have hz := ConcreteCategory.congr_hom (chainKronecker_π ((S.chainComplex rationalCoeff).sc 4) a hc) z
  have hw := ConcreteCategory.congr_hom (chainKronecker_π ((S.chainComplex rationalCoeff).sc 4) a hc) w
  exact hz.symm.trans (hr.trans hw)

theorem awCup_sub_right (S : SSet.{0}) (p q : ℕ)
    (a : Cochain S p) (b c : Cochain S q) :
    awCup S p q a (b-c) = awCup S p q a b - awCup S p q a c := by
  apply SC28ComplexPairing.cochain_ext_simplex S (p+q)
  intro s
  change simplexValue S (p+q) (awCup S p q a (b-c)) s =
    simplexValue S (p+q) (awCup S p q a b) s -
      simplexValue S (p+q) (awCup S p q a c) s
  rw [awCup_simplex, awCup_simplex, awCup_simplex]
  change simplexValue S p a (front S p q s) *
      (simplexValue S q b (back S p q s) - simplexValue S q c (back S p q s)) = _
  exact mul_sub _ _ _

theorem awCup_exact_right_on_cycle (S : SSet.{0}) (a : Cochain S 2)
    (ha : cochainD S 2 a = 0) (v : Cochain S 1)
    (z : (S.chainComplex rationalCoeff).X 4)
    (hz : ((S.chainComplex rationalCoeff).d 4 3).hom z = 0) :
    (awCup S 2 2 a ((S.chainComplex rationalCoeff).d 2 1 ≫ v)).hom z = 0 := by
  have h := ConcreteCategory.congr_hom (SC28ComplexPairing.cupLeibniz21 S a v) z
  change (S.chainComplex rationalCoeff).d 3 2 ≫ a = 0 at ha
  rw [ha, awCup_zero_left, zero_add] at h
  change (awCup S 2 1 a v).hom (((S.chainComplex rationalCoeff).d 4 3).hom z) = _ at h
  rw [hz, map_zero] at h
  exact h.symm

theorem closedPullbacks_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (b : Cochain (TopCat.toSSet.obj Y) 2)
    (hb : cochainD (TopCat.toSSet.obj Y) 2 b = 0) :
    cochainPullback (TopCat.toSSet.map f) 2 b - cochainPullback (TopCat.toSSet.map g) 2 b =
      ((TopCat.toSSet.obj X).chainComplex rationalCoeff).d 2 1 ≫
        ((H.singularChainComplexFunctorObjMap rationalCoeff).hom 1 2 ≫ b) := by
  let h : Homotopy (SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoeff)
      (SSet.chainComplexMap (TopCat.toSSet.map g) rationalCoeff) :=
    H.singularChainComplexFunctorObjMap rationalCoeff
  have he := congrArg (fun u => u ≫ b) (h.comm 2)
  simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    CategoryTheory.Preadditive.add_comp, Category.assoc] at he
  change ((TopCat.toSSet.obj Y).chainComplex rationalCoeff).d 3 2 ≫ b = 0 at hb
  change cochainPullback (TopCat.toSSet.map f) 2 b =
    ((TopCat.toSSet.obj X).chainComplex rationalCoeff).d 2 1 ≫ (h.hom 1 2 ≫ b) +
      h.hom 2 3 ≫ (((TopCat.toSSet.obj Y).chainComplex rationalCoeff).d 3 2 ≫ b) +
      cochainPullback (TopCat.toSSet.map g) 2 b at he
  rw [hb, comp_zero, add_zero] at he
  exact sub_eq_iff_eq_add.mpr he

theorem cupPullbacks_homotopy_on_cycle {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (a b : Cochain (TopCat.toSSet.obj Y) 2)
    (ha : cochainD (TopCat.toSSet.obj Y) 2 a = 0)
    (hb : cochainD (TopCat.toSSet.obj Y) 2 b = 0)
    (z : ((TopCat.toSSet.obj X).chainComplex rationalCoeff).X 4)
    (hz : (((TopCat.toSSet.obj X).chainComplex rationalCoeff).d 4 3).hom z = 0) :
    (awCup (TopCat.toSSet.obj X) 2 2
      (cochainPullback (TopCat.toSSet.map f) 2 a)
      (cochainPullback (TopCat.toSSet.map f) 2 b)).hom z =
    (awCup (TopCat.toSSet.obj X) 2 2
      (cochainPullback (TopCat.toSSet.map f) 2 a)
      (cochainPullback (TopCat.toSSet.map g) 2 b)).hom z := by
  have h := awCup_exact_right_on_cycle (TopCat.toSSet.obj X)
    (cochainPullback (TopCat.toSSet.map f) 2 a)
    (cochainPullback_closed _ 2 a ha)
    ((H.singularChainComplexFunctorObjMap rationalCoeff).hom 1 2 ≫ b) z hz
  rw [← closedPullbacks_homotopy H b hb, awCup_sub_right] at h
  exact sub_eq_zero.mp h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
