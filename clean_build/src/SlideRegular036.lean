import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import LocalPair

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail

open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart

/-- The derivative along the time translation is continuous in all
parameters at any point where the underlying function is smooth. -/
theorem slide_regular (f : ℝ → ℝ → Plane → ℝ) (s t : ℝ) (z : Plane)
    (h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × Plane => f q.1 q.2.1 q.2.2) (s, t, z)) :
    ContinuousAt (fun q : ℝ × ℝ × Plane =>
      deriv (fun u : ℝ => f (q.1 + u) (q.2.1 - u) q.2.2) 0) (s, t, z) := by
  let a (q : ℝ × ℝ × Plane) (u : ℝ) : ℝ := f (q.1 + u) (q.2.1 - u) q.2.2
  let shift (p : (ℝ × ℝ × Plane) × ℝ) : ℝ × ℝ × Plane :=
    (p.1.1 + p.2, p.1.2.1 - p.2, p.1.2.2)
  have hs : ContDiff ℝ ∞ shift := by
    dsimp only [shift]
    fun_prop
  have hbase : shift ((s, t, z), (0 : ℝ)) = (s, t, z) := by simp [shift]
  have h' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × Plane => f q.1 q.2.1 q.2.2)
      (shift ((s, t, z), (0 : ℝ))) := by
    rw [hbase]
    exact h
  have ha : ContDiffAt ℝ ∞ (Function.uncurry a) ((s, t, z), (0 : ℝ)) :=
    h'.comp ((s, t, z), (0 : ℝ)) hs.contDiffAt
  have hfd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (a q) (0 : ℝ)) (s, t, z) :=
    ha.fderiv (g := fun _ => (0 : ℝ)) contDiffAt_const (by simp)
  have hread : ContinuousAt (fun q => fderiv ℝ (a q) (0 : ℝ) (1 : ℝ)) (s, t, z) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp hfd.continuousAt
  simpa only [deriv, a] using hread

/-- Changing the origin of the time translation preserves its derivative. -/
theorem slide_derivative (f : ℝ → ℝ → ℝ) (s r t d : ℝ)
    (h : HasDerivAt (fun u => f (s + t + u) (r - t - u)) d 0) :
    HasDerivAt (fun u => f (s + u) (r - u)) d t := by
  let shift (u : ℝ) := u - t
  have hshift : HasDerivAt shift 1 t := (hasDerivAt_id' t).sub_const t
  have hzero : shift t = 0 := sub_self t
  have h' : HasDerivAt (fun u => f (s + t + u) (r - t - u)) d (shift t) := by
    rw [hzero]
    exact h
  have hcomp := h'.comp t hshift
  have heq : (fun u => f (s + t + u) (r - t - u)) ∘ shift =
      fun u => f (s + u) (r - u) := by
    funext u
    change f (s + t + (u - t)) (r - t - (u - t)) = f (s + u) (r - u)
    rw [show s + t + (u - t) = s + u by ring, show r - t - (u - t) = r - u by ring]
  simpa only [heq, mul_one] using hcomp

#print axioms slide_regular
#print axioms slide_derivative

end Knot036.Tail
