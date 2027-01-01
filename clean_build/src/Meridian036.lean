import I07OriginalDeckAction
import RetainedRotation036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open SourceActualCapNormalCharts
open SourceActualCapInteriorModel
open SourceCapFullDiskTransition
open SourceCapFilledProjectionNeighborhood
open SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02
open Geometry.GG02.Outgoing809
open Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open Real
open SourceNormalDeckAlgebra
def turnBy (N : ℕ) (k : ZMod N) : TangentMat :=
  (actualDeckIsometry N (k.val:ℤ)).toLinearIsometry.toContinuousLinearMap

def turnAngle (N : ℕ) (k : ZMod N) : ℝ := 2 * π * (k.val:ℝ) / (N:ℝ)

theorem turn_power (N : ℕ) (k : ℕ) :
    SourceFiniteFourier.deckRoot N ^ k = (deckCircle N (k:ℤ) : ℂ) := by
  rw [SourceFiniteFourier.deckRoot, ← Complex.exp_nat_mul, deckCircle, Circle.coe_exp]
  apply congrArg Complex.exp
  push_cast
  ring

theorem turn_matrix (N : ℕ) (k : ZMod N) :
    planeMatrix (turnBy N k) = rot (cos (turnAngle N k)) (sin (turnAngle N k)) := by
  unfold turnBy
  rw [retained_rotation,deckCircle,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  simp [turnAngle]

theorem turn_unit (N : ℕ) (k : ZMod N) : cos (turnAngle N k)^2 + sin (turnAngle N k)^2 = 1 := by
  rw [add_comm,Real.sin_sq_add_cos_sq]

theorem turn_small {N : ℕ} [NeZero N] (k : ZMod N) (hk : k ≠ 0) :
    0 < turnAngle N k / 2 ∧ turnAngle N k / 2 < π := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hv : 0 < (k.val:ℝ) := by exact_mod_cast ZMod.val_pos.mpr hk
  have hlt : (k.val:ℝ) < N := by exact_mod_cast ZMod.val_lt k
  unfold turnAngle
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2), div_lt_iff₀ hN]
  linarith only [mul_lt_mul_of_pos_left hlt (mul_pos (by norm_num : (0:ℝ) < 2) pi_pos)]

theorem turn_lt {N : ℕ} [NeZero N] (k : ZMod N) (hk : k ≠ 0) :
    cos (turnAngle N k) < 1 := by
  obtain ⟨hp,hq⟩ := turn_small k hk
  let t := turnAngle N k / 2
  have hs : 0 < sin t := Real.sin_pos_of_pos_of_lt_pi hp hq
  rw [show turnAngle N k = 2 * t by unfold t; ring,Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq t]

#print axioms turnBy
#print axioms turnAngle
#print axioms turn_power
#print axioms turn_matrix
#print axioms turn_unit
#print axioms turn_small
#print axioms turn_lt
end Knot036.Chart
end
