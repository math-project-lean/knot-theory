import P040DG11OriginalRationalCross
import P040DG11AmbientCupTransport

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap DG07 SC20Actual SC22 SC24 TE03.PureAW

theorem rationalTubeCross_cast (Y : TopCat.{0}) (T : Set (Y × Y))
    (a b : qCochain (TopCat.toSSet.obj Y) 2) :
    (qPush (TopCat.ofHom (tubeInclusion T))).f 4 ≫
      rationalCross22 Y Y a b ≫ PD12.originalRationalValueCast =
    cochainPullback (tubePairMap T) 4
      (actualCrossCup (TopCat.toSSet.obj Y) 2 2
        (rationalValueCochain Y 2 a) (rationalValueCochain Y 2 b)) := by
  change cochainPullback (TopCat.toSSet.map (TopCat.ofHom (tubeInclusion T))) 4
    (rationalValueCochain _ 4 (rationalCross22 Y Y a b)) = _
  rw [rationalCross22_cast]
  apply SC28ComplexPairing.cochain_ext_simplex _ 4
  intro s
  rw [simplexValue_pullback,simplexValue_pullback,simplexValue_pullback]
  rfl

theorem diagonalCap_projection_cup (Y : TopCat.{0}) (F : (awQChains Y).homology 4)
    (D6 : DiagonalCapOutput Y F)
    (a b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : (awQChains Y).d 3 2 ≫ a = 0) (hb : (awQChains Y).d 3 2 ≫ b = 0)
    (z : (awQChains Y).X 4) (hz : ((awQChains Y).d 4 3).hom z = 0)
    (hzF : absoluteCycleClass Y 3 z hz = F) :
    (awCup (TopCat.toSSet.obj Y) 2 2 (rationalValueCochain Y 2 a)
      (rationalValueCochain Y 2 b)).hom
      (((qPush (tubeFirst D6.tube)).f 4).hom
        (tubeThomCap D6.tube D6.thom D6.product_representative)) =
    (awCup (TopCat.toSSet.obj Y) 2 2 (rationalValueCochain Y 2 a)
      (rationalValueCochain Y 2 b)).hom z := by
  let c := (awQChains Y).moduleCatCyclesMk
    (((qPush (tubeFirst D6.tube)).f 4).hom
      (tubeThomCap D6.tube D6.thom D6.product_representative)) 3 (by simp)
    (projectedCycle_closed (tubeFirst D6.tube) _ D6.cap_closed)
  let w := (awQChains Y).moduleCatCyclesMk z 3 (by simp) hz
  have hcw : ((awQChains Y).homologyπ 4).hom c = ((awQChains Y).homologyπ 4).hom w :=
    D6.projection_normalization.trans hzF.symm
  have h := closedValue_cycle_equiv (TopCat.toSSet.obj Y)
    (awCup (TopCat.toSSet.obj Y) 2 2 (rationalValueCochain Y 2 a) (rationalValueCochain Y 2 b))
    (finiteCup_closed _ (2 : Fin 5) (2 : Fin 5) _ _
      (rationalValueCochain_closed Y 2 a ha) (rationalValueCochain_closed Y 2 b hb)) c w hcw
  simpa only [c,w,HomologicalComplex.iCycles_moduleCatCyclesMk] using h

/-- The actual normalized diagonal cap gives the rational cup evaluation
on the same supplied fundamental representative. -/
theorem rationalDiagonalCap_evaluation (Y : TopCat.{0}) (F : (awQChains Y).homology 4)
    (D6 : DiagonalCapOutput Y F)
    (a b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : (awQChains Y).d 3 2 ≫ a = 0) (hb : (awQChains Y).d 3 2 ≫ b = 0)
    (z : (awQChains Y).X 4) (hz : ((awQChains Y).d 4 3).hom z = 0)
    (hzF : absoluteCycleClass Y 3 z hz = F) :
    (((qPush (TopCat.ofHom (tubeInclusion D6.tube))).f 4 ≫ rationalCross22 Y Y a b).hom
      (tubeThomCap D6.tube D6.thom D6.product_representative)) =
      (rationalCup Y 2 2 a b).hom z := by
  have hx := ConcreteCategory.congr_hom (rationalTubeCross_cast Y D6.tube a b)
    (tubeThomCap D6.tube D6.thom D6.product_representative)
  rw [tubeCross_pullback] at hx
  rw [←cupPullbacks_homotopy_on_cycle D6.normal_path
    (rationalValueCochain Y 2 a) (rationalValueCochain Y 2 b)
    (rationalValueCochain_closed Y 2 a ha) (rationalValueCochain_closed Y 2 b hb)
    _ D6.cap_closed] at hx
  rw [←awCup_natural (TopCat.toSSet.map (tubeFirst D6.tube)) 2 2
    (rationalValueCochain Y 2 a) (rationalValueCochain Y 2 b)] at hx
  have h := hx.trans (diagonalCap_projection_cup Y F D6 a b ha hb z hz hzF)
  rw [←rationalCup_cast] at h
  change ((((qPush (TopCat.ofHom (tubeInclusion D6.tube))).f 4 ≫ rationalCross22 Y Y a b).hom
    (tubeThomCap D6.tube D6.thom D6.product_representative)).down : ℂ) =
    (((rationalCup Y 2 2 a b).hom z).down : ℂ) at h
  apply ULift.ext
  exact_mod_cast h

#print axioms rationalDiagonalCap_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
