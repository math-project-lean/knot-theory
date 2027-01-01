import CovariantDeck036
import AxisReadColour036
import ColourModelAction036
import OffFubini036
import AxisLimit036
import SumRotation036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Topology
open scoped BigOperators

namespace Knot036.Chart

open Gaussian
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

theorem cartan_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E ≃ₗᵢ[ℝ] AdjointModel) (T : Plane → NativeAlternating 4 2 E) (U : Set Plane)
    (hT : ContinuousOn T U) :
    ContinuousOn (fun y => formScalar036 (P (T y ![unit 0,unit 1]))) U := by
  let ev : NativeAlternating 4 2 E →L[ℝ] E :=
    ContinuousAlternatingMap.apply ℝ Plane E ![unit 0,unit 1]
  have hEval : ContinuousOn (fun y => T y ![unit 0,unit 1]) U :=
    ev.continuous.comp_continuousOn hT
  have hP : ContinuousOn (fun y => P (T y ![unit 0,unit 1])) U :=
    P.continuous.comp_continuousOn hEval
  have hEntry : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) :=
    (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  have hModel : Continuous (fun v : AdjointModel => modelMatrix v 0 0) := by
    simp_rw [← toMatrix_nativeHilbertEquiv]
    change Continuous (fun v : AdjointModel => toMatrix (nativeHilbertIsometry v) 0 0)
    exact hEntry.comp (toMatrix.continuous.comp nativeHilbertIsometry.continuous)
  unfold formScalar036
  exact ((Complex.continuous_im.comp hModel).comp_continuousOn hP).div_const _

theorem clear_continuous {U : Set Plane} (n : ℕ) [NeZero n]
    (M : Plane → CurvatureArray) (hm : ∀ j k, ContinuousOn (fun y => M y j k) U) :
    ContinuousOn (fun y => clearAverage n (M y)) U := by
  unfold clearAverage
  refine continuousOn_const.mul (continuousOn_finsetSum _ (fun k hk => ?_))
  let θ := turnAngle n k
  let X (y : Plane) := axisX (M y) 0 1 (Real.cos θ) (Real.sin θ)
  let Y (y : Plane) := axisY (M y) 1 (Real.sin θ)
  have hθ := turn_small k (Finset.mem_erase.mp hk).1
  have hs : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hX : ContinuousOn X U := by
    unfold X axisX
    exact ((continuousOn_const.mul ((hm 0 0).add (hm 0 3))).mul
      continuousOn_const).add continuousOn_const
  have hY : ContinuousOn Y U := by
    unfold Y axisY
    exact (continuousOn_const.mul (hm 3 0)).mul continuousOn_const
  have hEq (y : Plane) : spinAverage θ (M y) 0 1 =
      X y / (16 * Real.pi * Real.sin (θ / 2) ^ 2) +
        (Real.sin θ / 2 * Y y) / (16 * Real.pi * Real.sin (θ / 2) ^ 4) :=
    (normalTerm_integral θ (X y) (Y y) hs).2
  change ContinuousOn (fun y => spinAverage θ (M y) 0 1) U
  simp_rw [hEq]
  exact (hX.div_const _).add ((continuousOn_const.mul hY).div_const _)

#print axioms cartan_continuous
#print axioms clear_continuous

end Knot036.Chart
