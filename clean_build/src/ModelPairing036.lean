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
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set CategoryTheory
open KnotHolonomy.ContractRevision20261117.SourceForward0306

namespace Knot036.Two

open DG01 DG01.RationalCap P040SigmaModel P040DG05



local instance : NormedAddCommGroup (PD04.V 2) := inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)))
local instance : InnerProductSpace ℝ (PD04.V 2) := inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : NormedSpace ℝ (PD04.V 2) := inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : FiniteDimensional ℝ (PD04.V 2) := inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
local instance : CompleteSpace (PD04.V 2) := inferInstanceAs (CompleteSpace (EuclideanSpace ℝ (Fin 2)))
local instance : TopologicalSpace (PD04.V 2) := inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 2)))
theorem model_pairing :
    (P040SigmaModel.planeModelPair.singularKronecker (R := DG01.coeff) (M := DG01.coeff)
      ℚ 2 P040SigmaModel.planeNormalizedClass) P040SigmaModel.modelTwoCubeClass =
      ULift.up (1 : ℚ) := by
  let C := relQ planeModelPair
  let D := dualQ planeModelPair
  let y : C.X 2 :=
    (((qSubsetπ ({(0 : PD04.V 2)}ᶜ : Set (PD04.V 2))).f 2).hom (cubeQ 2))
  let z : C.cycles 2 := C.moduleCatCyclesMk y 1 (by simp) modelTwoCube_closed
  let a : D.cycles 2 :=
    D.moduleCatCyclesMk planeRationalNormalized 3 (by simp) plane_model_closed
  have hz : (C.homologyπ 2).hom z = modelTwoCubeClass := rfl
  have ha : (D.homologyπ 2).hom a = planeNormalizedClass := rfl
  have hy : (C.iCycles 2).hom z = y := by
    dsimp only [z]
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have hi : (D.iCycles 2).hom a = planeRationalNormalized := by
    dsimp only [a]
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have h := congrArg (fun f : C.cycles 2 ⟶ DG01.coeff => f z)
    (TauCeti.ChainComplex.kronecker_homologyπ (k := ℚ) (X := C) (Y := DG01.coeff) 2 a)
  change (planeModelPair.singularKronecker (R := DG01.coeff) (M := DG01.coeff) ℚ 2
      ((D.homologyπ 2).hom a)) ((C.homologyπ 2).hom z) =
        ((D.iCycles 2).hom a).hom ((C.iCycles 2).hom z) at h
  rw [ha, hz, hi, hy] at h
  refine h.trans ?_
  apply ULift.ext
  change scalarCochain 2 planeRationalNormalized (cubeQ 2) = 1
  exact planeRationalNormalized_one

#print axioms model_pairing

end Knot036.Two
