import ParamTransport
import PacketInitial
import Confined

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 960000
open Filter Set Topology MeasureTheory
open scoped ContDiff
namespace Knot036.Chart
open Gaussian

abbrev Rect := Fin 4 → ℝ
abbrev WavePoly := ℕ → Fin 12 → Poly
abbrev Frame4 := Plane ≃L[ℝ] Plane

def unitMass (k : Fin 12) (i : Fin 12) : ℝ :=
  if i = k then ((4 * Real.pi)^2 : ℝ)⁻¹ else 0

def volumeFactor (R : Frame4) : ℝ := |LinearMap.det R.toLinearEquiv.toLinearMap|⁻¹

def wave (p : WavePoly) (t : ℝ) (x : Plane) : Fibre :=
  WithLp.toLp 2 (fun i => bundle 5 (fun m => p m i) (Real.sqrt t) x.ofLp)

def pulse (R : Plane → Frame4) (b η : Plane → ℝ) (p : Plane → WavePoly) : Kernel :=
  fun t y z => if 0 < t then
    let x := (R y).symm (z - y)
    (b y * volumeFactor (R y)) • (η x • wave (p y) t x)
  else 0

theorem wave_at (p : WavePoly) (t : ℝ) (x : Plane) (i : Fin 12) :
    wave p t x i = bundle 5 (fun m => p m i) (Real.sqrt t) x.ofLp := rfl

theorem pulse_at (R : Plane → Frame4) (b η : Plane → ℝ) (p : Plane → WavePoly)
    (t : ℝ) (ht : 0 < t) (y z : Plane) :
    pulse R b η p t y z =
      (b y * volumeFactor (R y)) •
        (η ((R y).symm (z-y)) • wave (p y) t ((R y).symm (z-y))) := by
  simp only [pulse,ht,ite_true]

theorem pulse_zero (R : Plane → Frame4) (b η : Plane → ℝ) (p : Plane → WavePoly)
    (t : ℝ) (ht : t ≤ 0) (y : Plane) : pulse R b η p t y = 0 := by
  funext z
  simp [pulse,not_lt.mpr ht]

theorem pulse_centre_zero (R : Plane → Frame4) (b η : Plane → ℝ) (p : Plane → WavePoly)
    (t : ℝ) (y : Plane) (hy : b y = 0) : pulse R b η p t y = 0 := by
  funext z
  simp [pulse,hy]

theorem pulse_shift (R : Plane → Frame4) (b η : Plane → ℝ) (p : Plane → WavePoly)
    (t : ℝ) (ht : 0 < t) (y x : Plane) :
    pulse R b η p t y (y + R y x) =
      (b y * volumeFactor (R y)) • (η x • wave (p y) t x) := by
  rw [pulse_at R b η p t ht,add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]

#print axioms Rect
#print axioms WavePoly
#print axioms Frame4
#print axioms unitMass
#print axioms volumeFactor
#print axioms wave
#print axioms pulse
#print axioms wave_at
#print axioms pulse_at
#print axioms pulse_zero
#print axioms pulse_centre_zero
#print axioms pulse_shift
end Knot036.Chart
end
