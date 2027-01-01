import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-!
The real normalization for the SOURCE index. The product index is signed as
closed plus cylinder equals retained plus caps. The same measured surface
integral supplies the monopole and twice the compact colour integral.
-/
namespace Knot036.IndexAccounting
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option debug.skipKernelTC false

noncomputable def physical (w k j q e s t : ℝ) : ℝ :=
  8*k + 2*(1-4*w)*(-j + 2*w*q) - 3/2*(e+s) + t + 8*w^2*q

noncomputable def closed (w k c q e s t : ℝ) : ℝ :=
  8*k - 3/2*(e+s) + t + 4*w*(1-2*w)*q + 4*(4*w-1)*c

/-- The two caps change the ambient Euler characteristic by two.
The incoming disk adds one and the outgoing filling contributes b. -/
theorem closed_eq_physical_add
    {w k j q e s t b K C Q E S T : ℝ}
    (hk : K = k) (hc : C = j / 2) (hq : Q = q)
    (he : E = e + 2) (hs : S = s) (ht : T = t + 1 + b) :
    closed w K C Q E S T = physical w k j q e s t + b - 2 := by
  rw [hk, hc, hq, he, hs, ht]
  unfold closed physical
  ring

/-- Exact remainder before imposing the separate cap and cylinder index calculations. -/
theorem product_remainder
    {retained caps compact cylinder : ℤ} {w k j q e s t b K C Q E S T : ℝ}
    (hneck : compact + cylinder = retained + caps)
    (hk : K = k) (hc : C = j / 2) (hq : Q = q)
    (he : E = e + 2) (hs : S = s) (ht : T = t + 1 + b) :
    (retained : ℝ) - physical w k j q e s t - 1 =
      ((compact : ℝ) - closed w K C Q E S T) +
      ((cylinder : ℝ) - (caps : ℝ) - (3 - b)) := by
  have h : (compact : ℝ) + cylinder = (retained : ℝ) + caps := by
    simpa only [Int.cast_add] using congrArg (fun z : ℤ => (z : ℝ)) hneck
  rw [closed_eq_physical_add hk hc hq he hs ht, ← add_sub_cancel_right (retained : ℝ) (caps : ℝ), ← h]
  ring

/-- Under the original two signed index equations, the desired +1 is
equivalent to the closed index formula, in both directions. -/
theorem defect_one_iff
    {retained caps compact cylinder : ℤ} {w k j q e s t b K C Q E S T : ℝ}
    (hneck : compact + cylinder = retained + caps)
    (hends : (cylinder : ℝ) - (caps : ℝ) = 3 - b)
    (hk : K = k) (hc : C = j / 2) (hq : Q = q)
    (he : E = e + 2) (hs : S = s) (ht : T = t + 1 + b) :
    (retained : ℝ) - physical w k j q e s t = 1 ↔
      (compact : ℝ) = closed w K C Q E S T := by
  have h := product_remainder (w := w) hneck hk hc hq he hs ht
  rw [hends, sub_self, add_zero] at h
  exact (sub_eq_zero.symm.trans ((congrArg (fun z : ℝ => z = 0) h).to_iff)).trans sub_eq_zero

#print axioms closed_eq_physical_add
#print axioms product_remainder
#print axioms defect_one_iff
end Knot036.IndexAccounting
