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
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261110 SourceOpenInclusionSmooth001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
local notation "I₄" => 𝓘(ℝ,Plane)

open P040SigmaModel P040FourOrientation
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

def positive_four : (Axis2 × Axis2) ≃L[ℝ] Plane := positiveProductCoordinates

def ballBasis : Module.Basis (Fin (2+2)) ℝ (Axis2 × Axis2) :=
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  (e.prod e).reindex finSumFinEquiv

theorem positive_coordinates (i : Fin 4) :
    positive_four.symm (unit i) = ballBasis i := by
  let P : (Axis2 × Axis2) ≃L[ℝ] Plane := positive_four
  have hq (v : Plane) : P.symm v = (planeFirst v,planeLast v) := by
    apply Prod.ext
    · apply PiLp.ext
      intro j
      rfl
    · apply PiLp.ext
      intro j
      fin_cases j <;> rfl
  change P.symm (unit i) = _
  rw [hq]
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
  · intro j
    rw [← inclAxis_unit j,inclAxis_apply,planeFirst_left,planeLast_base]
    simp only [ballBasis,Module.Basis.reindex_apply,finSumFinEquiv_symm_apply_castAdd,
      Module.Basis.prod_apply,Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply,
      OrthonormalBasis.coe_toBasis]
  · intro j
    rw [← inclNorm_unit j]
    change (planeFirst (axisNorm _), planeLast (axisNorm _)) = _
    rw [planeFirst_norm,planeLast_right]
    simp only [ballBasis,Module.Basis.reindex_apply,finSumFinEquiv_symm_apply_natAdd,
      Module.Basis.prod_apply,Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply,
      OrthonormalBasis.coe_toBasis]

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold I₄ ∞ X] [T2Space X]

theorem ball_sign (O : SmoothOrientation (n:=4) X) (p : X)
    (E : (Axis2 × Axis2) ≃ₗ[ℝ] Plane) (C : Plane ≃L[ℝ] (Axis2 × Axis2))
    (B : (Axis2 × Axis2) ≃L[ℝ] (Axis2 × Axis2))
    (he : 0 < O.topForm p (fun i => E (ballBasis i)))
    (hc : ∀ v, C (mfderiv I₄ I₄ (chartAt Plane p) p v) = E.symm v) :
    SignType.sign ((((positive_four.symm.trans B).trans C.symm).trans
      (fourPointCorrection O p)).toLinearMap.det) = SignType.sign B.toLinearMap.det := by
  have hi : (show TangentMat from mfderiv I₄ I₄ (chartAt Plane p) p) = ContinuousLinearMap.id ℝ Plane := by
    k036_done (mfderiv_extChartAt_self (I := I₄) (x := p))
  have hj (v : Plane) : C v = E.symm v := by
    have h := hc v
    k036_done (congrArg C (DFunLike.congr_fun hi v)).symm.trans h
  have hq : (fun i => C.symm (positive_four.symm (unit i))) =
      (fun i => E (ballBasis i)) := by
    funext i
    apply C.injective
    rw [C.apply_symm_apply,hj,E.symm_apply_apply,positive_coordinates]
  have hP : 0 < O.topForm p (fun i => C.symm (positive_four.symm (unit i))) := by
    rw [hq]
    exact he
  have hR : 0 < O.topForm p (fun i => (fourPointCorrection O p).symm (unit i)) := by
    simpa only [unit,EuclideanSpace.basisFun_apply] using fourPointChart_inverse_positive O p
  exact pair_sign _ _ _ _ _ hP hR

#print axioms positive_four
#print axioms ballBasis
#print axioms positive_coordinates
#print axioms ball_sign
end Knot036.Chart
end
