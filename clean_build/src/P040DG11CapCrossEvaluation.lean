import P040DG11RelativeCup44
import P040DG11CrossCapTensor
import P040DG11AbsoluteShuffle
import P040CupOne44Support

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW P040DG06

theorem rationalCross22_normalization_on_cycle (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : (awQChains X).d 3 2 ≫ a = 0) (hb : (awQChains Y).d 3 2 ≫ b = 0)
    (c : (awQChains (actualProduct X Y)).X 4)
    (hc : ((awQChains (actualProduct X Y)).d 4 3).hom c = 0) :
    (rationalCross22 X Y a b).hom c =
      (rationalCross22 X Y (normalizedTwo _ a) (normalizedTwo _ b)).hom c := by
  have h := ConcreteCategory.congr_hom (rationalCross22_normalization_gauge X Y a b ha hb) c
  change (crossNormalizationPrimitive X Y a b).hom
    (((awQChains (actualProduct X Y)).d 4 3).hom c) =
    (rationalCross22 X Y a b).hom c -
      (rationalCross22 X Y (normalizedTwo _ a) (normalizedTwo _ b)).hom c at h
  rw [hc,map_zero] at h
  exact sub_eq_zero.mp h.symm

/-- Evaluation of the original relative Thom/cross cup on the actual
shuffle fundamental chain equals Thom evaluation on the shuffle of the
actual capped factor chains. The normalizations preserve the original
cohomology classes and are constructed, never assumed. -/
theorem capCross_evaluation (X Y : TopCat.{0}) (K : Set (X × Y))
    (u : (dualQ (PD05.supportPair K)).X 4)
    (hu : ((dualQ (PD05.supportPair K)).d 4 5).hom u = 0)
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : (awQChains X).d 3 2 ≫ a = 0) (hb : (awQChains Y).d 3 2 ≫ b = 0)
    (c : (awQChains X).X 4) (d : (awQChains Y).X 4)
    (hc : ((awQChains X).d 4 3).hom c = 0) (hd : ((awQChains Y).d 4 3).hom d = 0) :
    (rationalCross22 X Y a b).hom
      ((rationalAWChains (actualProduct X Y) 4 4 (pairπ (PD05.supportPair K) 4 ≫ u)).hom
        (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d))) =
    (pairπ (PD05.supportPair K) 4 ≫ u).hom
      (actualShuffleBidegree X Y 2 2
        ((rationalAWChains X 2 2 (normalizedTwo _ a)).hom c ⊗ₜ[ℚ]
          (rationalAWChains Y 2 2 (normalizedTwo _ b)).hom d)) := by
  let P := PD05.supportPair K
  let w := actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d)
  have hw : ((awQChains (actualProduct X Y)).d 8 7).hom w = 0 :=
    shuffle_absolute_cycle44 X Y c d hc hd
  let z : (relQ P).cycles 8 := (relQ P).moduleCatCyclesMk ((pairπ P 8).hom w) 7 (by simp)
    (absolute_cycle_relative (actualProduct X Y) Kᶜ 7 w hw)
  have read : (pairπ P 8).hom w = ((relQ P).iCycles 8).hom z := by
    simp only [z,HomologicalComplex.iCycles_moduleCatCyclesMk]
  have norm : (rationalCross22 X Y a b).hom
      ((rationalAWChains (actualProduct X Y) 4 4 (pairπ P 4 ≫ u)).hom w) =
      (rationalCross22 X Y (normalizedTwo _ a) (normalizedTwo _ b)).hom
        ((rationalAWChains (actualProduct X Y) 4 4 (pairπ P 4 ≫ u)).hom w) :=
    rationalCross22_normalization_on_cycle X Y a b ha hb _ (relativeThomCap_closed P u hu z w read)
  have swap := P040CupOne44.relativeCup44_commutes P u hu
    (rationalCross22 X Y (normalizedTwo _ a) (normalizedTwo _ b))
    (rationalCross22_closed X Y _ _ (normalizedTwo_closed _ a ha) (normalizedTwo_closed _ b hb))
    z w read
  have cross := ConcreteCategory.congr_hom (capCross_shuffle_tensor X Y
    (normalizedTwo _ a) (normalizedTwo _ b)
    (normalizedTwo_normalized _ a ha) (normalizedTwo_normalized _ b hb)) (c ⊗ₜ[ℚ] d)
  exact norm.trans (swap.trans (congrArg (pairπ P 4 ≫ u).hom cross))

#print axioms capCross_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
