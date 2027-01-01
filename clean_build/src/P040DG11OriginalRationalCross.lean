import P040DG11RationalCup
import DG07DiagonalSupportProduct

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap DG07 SC20Actual SC22 SC24 TE03.PureAW

theorem rationalCross22_cast (X : TopCat.{0})
    (a b : qCochain (TopCat.toSSet.obj X) 2) :
    rationalValueCochain (actualProduct X X) 4 (rationalCross22 X X a b) =
      cochainPullback (ordinaryProductSimplices X) 4
        (actualCrossCup (TopCat.toSSet.obj X) 2 2
          (rationalValueCochain X 2 a) (rationalValueCochain X 2 b)) := by
  apply SC28ComplexPairing.cochain_ext_simplex _ 4
  intro s
  rw [simplexValue_pullback]
  change simplexValue _ 4 (rationalValueCochain _ 4 (rationalCross22 X X a b)) s =
    simplexValue (productSSet (TopCat.toSSet.obj X)) 4
      (actualCrossCup (TopCat.toSSet.obj X) 2 2
        (rationalValueCochain X 2 a) (rationalValueCochain X 2 b))
      (mapOriginalSimplex (actualProductFst X X) s,mapOriginalSimplex (actualProductSnd X X) s)
  erw [actualCrossCup_simplex (TopCat.toSSet.obj X) 2 2
    (rationalValueCochain X 2 a) (rationalValueCochain X 2 b)
    (mapOriginalSimplex (actualProductFst X X) s) (mapOriginalSimplex (actualProductSnd X X) s)]
  change (qValue _ 4 (rationalCross22 X X a b) s : ℂ) =
    (qValue _ 2 a (selectedSimplex X (mapOriginalSimplex (actualProductFst X X) s)
      (DG01.awFront 2 2)) : ℂ) *
    (qValue _ 2 b (selectedSimplex X (mapOriginalSimplex (actualProductSnd X X) s)
      (DG01.awBack 2 2)) : ℂ)
  rw [rationalCross22_value,Rat.cast_mul]

open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "Y" => doubleTop x d n hn

def originalRationalCross (A B : OriginalH2 x d n hn) : (awQChains (actualProduct Y Y)).X 4 ⟶ coeff :=
  rationalCross22 Y Y (originalInverseCochain x d n hn A) (originalInverseCochain x d n hn B)

theorem originalRationalCross_closed (A B : OriginalH2 x d n hn) :
    (awQChains (actualProduct Y Y)).d 5 4 ≫ originalRationalCross x d n hn A B = 0 :=
  rationalCross22_closed Y Y _ _ (originalInverseCochain_closed x d n hn A)
    (originalInverseCochain_closed x d n hn B)

theorem originalRationalCross_cast (A B : OriginalH2 x d n hn) :
    rationalValueCochain (actualProduct Y Y) 4 (originalRationalCross x d n hn A B) =
      originalProductCrossCup x d n hn A B :=
  rationalCross22_cast Y _ _

theorem originalTubeCross_rational_evaluation (D6 : OriginalDG06DiagonalOutput x d n hn)
    (A B : OriginalH2 x d n hn) :
    ((((qPush (TopCat.ofHom (tubeInclusion D6.tube))).f 4 ≫
      originalRationalCross x d n hn A B).hom
        (actualDG06CapChain x d n hn D6)).down : ℂ) =
      originalIntersectionPairing x d n hn A B := by
  have h : (qPush (TopCat.ofHom (tubeInclusion D6.tube))).f 4 ≫
      originalRationalCross x d n hn A B ≫ PD12.originalRationalValueCast =
      cochainPullback (tubePairMap D6.tube) 4 (originalClassCrossCup x d n hn A B) := by
    change cochainPullback (TopCat.toSSet.map (TopCat.ofHom (tubeInclusion D6.tube))) 4
      (rationalValueCochain _ 4 (originalRationalCross x d n hn A B)) = _
    rw [originalRationalCross_cast]
    exact tubeOriginalCross_pullback x d n hn D6 A B
  exact (ConcreteCategory.congr_hom h (actualDG06CapChain x d n hn D6)).trans
    (actual_normalized_diagonal_pairing x d n hn D6 A B)

#print axioms originalTubeCross_rational_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
