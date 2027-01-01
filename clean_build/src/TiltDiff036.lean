import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option debug.skipKernelTC false
open Set Filter Topology
namespace Knot036.Tail

theorem tilt_convex (F G S : ℝ → ℝ)
    (h : ∀ x, HasDerivAt F (G x) x) (hg : ∀ x, HasDerivAt G (S x) x)
    (c : ℝ) (hpos : ∀ x, 0 ≤ x → 0 ≤ S x - 2*c*G x + c^2*F x) :
    ConvexOn ℝ (Ici 0) (fun x => Real.exp (-c*x)*F x) := by
  let e := fun x => Real.exp (-c*x)
  have he (x : ℝ) : HasDerivAt e (e x * (-c)) x := by
    simpa only [e, mul_one] using ((hasDerivAt_id' x).const_mul (-c)).exp
  let g := fun x => e x * (G x - c*F x)
  have hg₀ (x) : HasDerivAt (fun x => e x * F x) (g x) x := by
    convert (he x).mul (h x) using 1
    dsimp [g]
    ring
  have hg₁ (x) : HasDerivAt g (e x * (S x - 2*c*G x + c^2*F x)) x := by
    convert (he x).mul ((hg x).sub ((h x).const_mul c)) using 1
    simp only [Pi.sub_apply]
    ring
  have hd : deriv (fun x => e x * F x) = g := funext fun x => (hg₀ x).deriv
  refine convexOn_of_deriv2_nonneg' (convex_Ici _) (fun x _ =>
    (hg₀ x).differentiableAt.differentiableWithinAt) ?_ ?_
  · rw [hd]
    exact fun x _ => (hg₁ x).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv (fun x => e x * F x)) x
    rw [hd,(hg₁ x).deriv]
    exact mul_nonneg (Real.exp_pos _).le (hpos x hx)

#print axioms tilt_convex
end Knot036.Tail
end
