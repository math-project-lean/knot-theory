import ScalarLimit036
import TriangleCurve036
import DeckTrace036

noncomputable section

open Set
open Filter
open Topology
open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem ray_travel_limit (C : FibreConn) (H : ZeroMatrix) (y n m : Plane) (α : ℝ)
    (p k : Plane → ℝ) (hc : ContDiffAt ℝ ∞ C y) (hh : ContDiffAt ℝ ∞ H y)
    (hp : ContinuousAt p y) (hk : ContinuousAt k y) (h : triangleLaw H C y n m) :
    let s := m - n
    let f := deckTrace H
    let g := lineTrace H C s
    Tendsto (fun t : ℝ =>
      let z := ray036 y n t
      (α * f z + t * (p z * f z - α * g z) + t ^ 2 * k z - (α + t * p z) * f y) / t ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (α / 2 * (flatTr (H y * connectionField C y s n) - endTrace H C s y) + p y * g y + k y)) := by
  dsimp only
  let s := m - n
  let f := deckTrace H
  let g := lineTrace H C s
  let r := ray036 y n
  let a := fderiv ℝ (fderiv ℝ f) y n n
  let b := fderiv ℝ g y n
  have hzero : r 0 = y := by simp [r, ray036]
  have hTriangle : fderiv ℝ f y n = g y ∧
      a - 2 * b + endTrace H C s y = flatTr (H y * connectionField C y s n) :=
    triangle_curve C H y n m hc hh h
  have hf : ContDiffAt ℝ ∞ f y := flatTr.contDiff.contDiffAt.comp y hh
  have hg : ContDiffAt ℝ ∞ g y :=
    flatTr.contDiff.contDiffAt.comp y (hh.mul (hc.clm_apply contDiffAt_const))
  have hRay : ContinuousAt r 0 := (ray036_deriv y n 0).continuousAt
  have hNear : Tendsto r (𝓝 (0 : ℝ)) (𝓝 y) := hzero ▸ hRay.tendsto
  have hpRay : ContinuousAt (fun t => p (r t)) 0 := by
    have hp₀ : ContinuousAt p (r 0) := hzero.symm ▸ hp
    exact hp₀.comp hRay
  have hkRay : ContinuousAt (fun t => k (r t)) 0 := by
    have hk₀ : ContinuousAt k (r 0) := hzero.symm ▸ hk
    exact hk₀.comp hRay
  have hfOne : ContDiffAt ℝ 1 f y := hf.of_le (by simp)
  have hdNear : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hfOne.eventually (by simp)).mono (fun _ hz => hz.differentiableAt (by simp))
  let D : ℝ → ℝ := fun t => fderiv ℝ f (r t) n
  have hfLine : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => f (r t)) (D t) t := by
    filter_upwards [hNear.eventually hdNear] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (ray036_deriv y n t)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hfdLine : HasDerivAt (fun t => fderiv ℝ f (r t)) (fderiv ℝ (fderiv ℝ f) y n) 0 :=
    hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray036_deriv y n 0) hzero.symm
  have hD : HasDerivAt D a 0 :=
    (ContinuousLinearMap.apply ℝ ℝ n).hasFDerivAt.comp_hasDerivAt 0 hfdLine
  have hD0 : D 0 = g (r 0) := by simpa only [D, hzero] using hTriangle.1
  have hfLimit : Tendsto (fun t => (f (r t) - f y - t * g (r 0)) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (a / 2)) := by
    simpa only [hzero, hD0] using second_limit036 (fun t => f (r t)) D a hfLine hD
  have hgLine : HasDerivAt (fun t => g (r t)) b 0 :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (ray036_deriv y n 0) hzero.symm
  have hgLimit : Tendsto (fun t => (g (r t) - g (r 0)) / t) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    simpa only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using hgLine.tendsto_slope_zero_right
  have hCoeff : α * (a / 2 - b) + p (r 0) * g (r 0) + k (r 0) =
      α / 2 * (flatTr (H y * connectionField C y s n) - endTrace H C s y) + p y * g y + k y := by
    have hCurv : a - 2 * b = flatTr (H y * connectionField C y s n) - endTrace H C s y := by
      linarith only [hTriangle.2]
    rw [hzero, ← hCurv]
    ring
  have hOut := scalarTravelLimit (fun t => f (r t)) (fun t => g (r t))
    (fun t => p (r t)) (fun t => k (r t)) α (f y) (a / 2) b hfLimit hgLimit hpRay hkRay
  rw [hCoeff] at hOut
  exact hOut

#print axioms Knot036.Chart.ray_travel_limit

end Knot036.Chart
