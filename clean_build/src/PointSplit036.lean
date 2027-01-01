import P040SigmaTE12Call
import PairSign036
import SplittingColumns036
import P040NE02SignedCount
import SectionCoordinates036
import NormalCover036
import CenterDerivative036
import PostedDerivative
import OutgoingWindow
import TestRegion036
import SubtypeRoots036
import OutsideRule
import RetainedLift
import CapGapOutside
import SourceMatch
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open Set CategoryTheory

namespace Knot036.Two

open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040DG11

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem points_split (X Y : TopCat.{0}) [T1Space X] (Z : Set X) (fin : Z.Finite)
    [Fintype Z] (B : Set Y) (f : C(X,Y)) (hZ : MapsTo f Zᶜ Bᶜ)
    (c : (awQChains X).homology 2)
    (evaluate : Coefficient.supportH coeff 2 B →ₗ[ℚ] ℚ) (sgn : Z → ℚ)
    (localValue : ∀ p : Z, ∃ (i : C(E2,X)) (hit : ∀ v, i v ∈ Z ↔ v = 0),
      i 0 = p.val ∧
      (PD06.absoluteRestriction X 2 {p.val}).hom c =
        Coefficient.supportMap coeff 2 {0} {p.val} i
          (Coefficient.pointParamPuncture Z 0 i hit p) P040SigmaModel.modelTwoCubeClass ∧
      evaluate (Coefficient.supportMap coeff 2 Z B f hZ
        (Coefficient.pointParamPush coeff 2 Z 0 i hit P040SigmaModel.modelTwoCubeClass)) = sgn p) :
    evaluate ((PD06.absoluteRestriction Y 2 B).hom
      ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) 2).hom c)) =
      ∑ p : Z, sgn p := by
  classical
  rw [← absoluteRestriction_support_natural X Y Z B f hZ 2 c]
  let cZ : Coefficient.supportH coeff 2 Z := (PD06.absoluteRestriction X 2 Z).hom c
  have hSum := Coefficient.finite_support_evaluation_sum coeff 2 Z fin
    (evaluate.comp (Coefficient.supportMap coeff 2 Z B f hZ)) cZ
  change evaluate (Coefficient.supportMap coeff 2 Z B f hZ cZ) =
    ∑ p : Z, evaluate (Coefficient.supportMap coeff 2 Z B f hZ
      (Coefficient.finitePointContribution coeff 2 Z fin p
        (Coefficient.supportRestriction coeff 2 (Set.singleton_subset_iff.mpr p.property) cZ)))
    at hSum
  refine hSum.trans (Finset.sum_congr rfl ?_)
  intro p _
  obtain ⟨i, hit, h0, hPoint, hEval⟩ := localValue p
  have hRestrict :
      Coefficient.supportRestriction coeff 2 (Set.singleton_subset_iff.mpr p.property) cZ =
        Coefficient.supportMap coeff 2 {0} {p.val} i (Coefficient.pointParamPuncture Z 0 i hit p)
          P040SigmaModel.modelTwoCubeClass :=
    (absoluteRestriction_support_point X Z p 2 c).trans hPoint
  have hPush := Coefficient.pointParamPush_eq_contribution coeff 2 Z fin (0 : E2) i hit p h0
    P040SigmaModel.modelTwoCubeClass
  have hContrib : Coefficient.finitePointContribution coeff 2 Z fin p
      (Coefficient.supportRestriction coeff 2 (Set.singleton_subset_iff.mpr p.property) cZ) =
        Coefficient.pointParamPush coeff 2 Z 0 i hit P040SigmaModel.modelTwoCubeClass :=
    (congrArg (Coefficient.finitePointContribution coeff 2 Z fin p) hRestrict).trans hPush.symm
  exact (congrArg (fun q => evaluate (Coefficient.supportMap coeff 2 Z B f hZ q)) hContrib).trans hEval

#print axioms points_split

end Knot036.Two
end
