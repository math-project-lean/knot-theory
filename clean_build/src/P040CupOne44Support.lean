import P040CupOne44Cochain
import P040DG06CapClosed

/-! The explicit cup-one primitive preserves the original relative
support. Therefore cup44 commutes on actual relative cycle representatives. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CupOne44
open DG01 DG01.RationalCap P040DG11 SC24 TE03.PureAW

theorem qSelect_original (X : TopCat.{0}) {p q : ℕ} (f : ⦋p⦌ ⟶ ⦋q⦌)
    (s : originalSimplex X q) : qSelect (TopCat.toSSet.obj X) f s = selectedSimplex X s f := rfl

theorem cupOne44_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    (a b : qCochain (TopCat.toSSet.obj Y) 4) :
    rationalPullback f 7 (cupOne44 (TopCat.toSSet.obj Y) a b) =
      cupOne44 (TopCat.toSSet.obj X) (rationalPullback f 4 a) (rationalPullback f 4 b) := by
  apply rationalCochain_ext_values X 7
  intro s
  rw [rationalPullback_value,cupOne44_value,cupOne44_value]
  simp only [qSelect_original,rationalPullback_value,mapOriginalSimplex_select]

theorem cupOne44_zero_left (X : TopCat.{0}) (b : qCochain (TopCat.toSSet.obj X) 4) :
    cupOne44 (TopCat.toSSet.obj X) 0 b = 0 := by
  apply rationalCochain_ext_values X 7
  intro s
  rw [cupOne44_value]
  simp [qValue]

theorem cupOne44_relative_support (P : TopPair.{0})
    (a : (relQ P).X 4 ⟶ coeff) (b : qCochain (TopCat.toSSet.obj P.right) 4) :
    (qPush P.hom).f 7 ≫ cupOne44 (TopCat.toSSet.obj P.right) (pairπ P 4 ≫ a) b = 0 := by
  have ha : rationalPullback P.hom 4 (pairπ P 4 ≫ a) = 0 := by
    change (qPush P.hom).f 4 ≫ (pairπ P 4 ≫ a) = 0
    rw [←Category.assoc,support_to_relative_zero,zero_comp]
  change rationalPullback P.hom 7 (cupOne44 (TopCat.toSSet.obj P.right) (pairπ P 4 ≫ a) b) = 0
  exact (cupOne44_pullback P.hom (pairπ P 4 ≫ a) b).trans
    ((congrArg (fun aa => cupOne44 (TopCat.toSSet.obj P.left) aa (rationalPullback P.hom 4 b)) ha).trans
      (cupOne44_zero_left P.left (rationalPullback P.hom 4 b)))

theorem cupOne44_relative_boundary_zero (P : TopPair.{0})
    (a : (relQ P).X 4 ⟶ coeff) (b : qCochain (TopCat.toSSet.obj P.right) 4)
    (z : (relQ P).cycles 8) (c : (awQChains P.right).X 8)
    (read : (pairπ P 8).hom c = ((relQ P).iCycles 8).hom z) :
    (cupOne44 (TopCat.toSSet.obj P.right) (pairπ P 4 ≫ a) b).hom
      (((awQChains P.right).d 8 7).hom c) = 0 := by
  obtain ⟨v,hv⟩ := (PD05.pairDegreeProjection_zero_iff (TopPair.toSSetPair.obj P) 7
    (((awQChains P.right).d 8 7).hom c)).mp (P040DG06.relativeProduct_boundary_zero P z c read)
  have hs := ConcreteCategory.congr_hom (cupOne44_relative_support P a b) v
  exact (congrArg (cupOne44 (TopCat.toSSet.obj P.right) (pairπ P 4 ≫ a) b).hom hv).symm.trans hs

/-- No absolute-cycle replacement: the input c8 is exactly the original
absolute representative of the actual relative eight-cycle. -/
theorem relativeCup44_commutes (P : TopPair.{0})
    (a : (dualQ P).X 4) (ha : ((dualQ P).d 4 5).hom a = 0)
    (b : qCochain (TopCat.toSSet.obj P.right) 4) (hb : (awQChains P.right).d 5 4 ≫ b = 0)
    (z : (relQ P).cycles 8) (c : (awQChains P.right).X 8)
    (read : (pairπ P 8).hom c = ((relQ P).iCycles 8).hom z) :
    b.hom ((rationalAWChains P.right 4 4 (pairπ P 4 ≫ a)).hom c) =
      (pairπ P 4 ≫ a).hom ((rationalAWChains P.right 4 4 b).hom c) := by
  have hc := ConcreteCategory.congr_hom (rationalCup44_commutator P.right (pairπ P 4 ≫ a) b
    (P040DG06.relativeCocycle4_ambient P a ha) hb) c
  change (cupOne44 (TopCat.toSSet.obj P.right) (pairπ P 4 ≫ a) b).hom
      (((awQChains P.right).d 8 7).hom c) =
    b.hom ((rationalAWChains P.right 4 4 (pairπ P 4 ≫ a)).hom c) -
      (pairπ P 4 ≫ a).hom ((rationalAWChains P.right 4 4 b).hom c) at hc
  have hz := cupOne44_relative_boundary_zero P a b z c read
  exact sub_eq_zero.mp (hc.symm.trans hz)

#print axioms cupOne44_relative_support
#print axioms cupOne44_relative_boundary_zero
#print axioms relativeCup44_commutes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CupOne44
