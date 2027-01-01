import WindowJoint
import WaveCut
import K036PhysicalAlgebra

noncomputable section

open Set Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart.Window

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

private theorem operate_const_smul (A : FirstMatrix) (B : ZeroMatrix)
    (r : ℝ) (f : Plane → Fibre) :
    operate A B (fun z => r • f z) = fun z => r • operate A B f z := by
  funext z
  have hD : fderiv ℝ (fun w => r • f w) z = r • fderiv ℝ f z :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) r) z
  simp only [operate, hD, ContinuousLinearMap.smul_apply, map_smul, smul_add, Finset.smul_sum]

variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ} (d : Window U R b)

private theorem pulse_as_pull (p : Plane → WavePoly) (t : ℝ) (ht : 0 < t) (y : Plane) :
    pulse R b d.η p t y =
      fun z => (b y * volumeFactor (R y)) • localPull (R y) y (cutWave d.η (p y) t) z :=
  funext (pulse_at R b d.η p t ht y)

theorem pulse_first (a : FirstMatrix) (c : ZeroMatrix) (p : Plane → WavePoly)
    (t : ℝ) (ht : 0 < t) (y x : Plane) :
    operate a c (pulse R b d.η p t y) (y + R y x) =
      (b y * volumeFactor (R y)) •
        operate (changeA a (R y) y) (changeB c (R y) y) (cutWave d.η (p y) t) x := by
  rw [pulse_as_pull d p t ht y, operate_const_smul a c]
  exact congrArg (fun v : Fibre => (b y * volumeFactor (R y)) • v)
    (change_operate a c (R y) y (cutWave d.η (p y) t) x
      ((cutWave_smooth d.η d.smooth (p y) t ht).differentiable (by simp) x))

theorem pulse_second (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (c : ZeroMatrix)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hc : ContDiffOn ℝ ∞ c U)
    (p : Plane → WavePoly) (t : ℝ) (ht : 0 < t) (y x : Plane) (hz : y + R y x ∈ U) :
    operate A B (operate a c (pulse R b d.η p t y)) (y + R y x) =
      (b y * volumeFactor (R y)) •
        operate (changeA A (R y) y) (changeB B (R y) y)
          (operate (changeA a (R y) y) (changeB c (R y) y) (cutWave d.η (p y) t)) x := by
  have hNear := d.domain.mem_nhds hz
  rw [pulse_as_pull d p t ht y, operate_const_smul a c, operate_const_smul A B]
  exact congrArg (fun v : Fibre => (b y * volumeFactor (R y)) • v)
    (change_twice A B a c (R y) y (cutWave d.η (p y) t) x
      (cutWave_smooth d.η d.smooth (p y) t ht)
      (fun j => ((ha j).contDiffAt hNear).differentiableAt (by simp))
      ((hc.contDiffAt hNear).differentiableAt (by simp)))

#print axioms pulse_first
#print axioms pulse_second

end Knot036.Chart.Window
end
