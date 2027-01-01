import GaussianTransport
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

def scaled (m : ℕ) (p : Poly) (h : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  h ^ m / h ^ 4 * packet p (fun i => x i / h)

theorem scaled_hasDerivAt (m : ℕ) (p : Poly) (h : ℝ) (x : Fin 4 → ℝ) (hh : 0 < h) :
    HasDerivAt (fun t => scaled m p t x)
      (h ^ m / h ^ 4 / h * (((m : ℝ) - 4) * packet p (fun i => x i / h) -
        ∑ i, (x i / h) * packet (grad i p) (fun j => x j / h))) h := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hpower (k : ℕ) : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * h ^ k / h) h := by
    have hc : (k : ℝ) * h ^ (k - 1) = (k : ℝ) * h ^ k / h := by
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.succ_sub_one, pow_succ]
        field_simp [hh0] <;> ring
    rw [← hc]
    exact hasDerivAt_pow k h
  have hfactor : HasDerivAt (fun t : ℝ => t ^ m / t ^ 4)
      (h ^ m / h ^ 4 / h * ((m : ℝ) - 4)) h := by
    have hc : (((m : ℝ) * h ^ m / h) * h ^ 4 -
        h ^ m * (((4 : ℕ) : ℝ) * h ^ 4 / h)) / (h ^ 4) ^ 2 =
        h ^ m / h ^ 4 / h * ((m : ℝ) - 4) := by
      field_simp [hh0] <;> ring
    rw [← hc]
    exact (hpower m).div (hpower 4) (pow_ne_zero 4 hh0)
  have hcurve (i : Fin 4) : HasDerivAt (fun t : ℝ => x i / t) (-(1 / h) * (x i / h)) h := by
    have hc : ((0 : ℝ) * h - x i * 1) / h ^ 2 = -(1 / h) * (x i / h) := by
      field_simp [hh0] <;> ring
    rw [← hc]
    exact (hasDerivAt_const h (x i)).div (hasDerivAt_id' h) hh0
  have hpacket : HasDerivAt (fun t => packet p (fun i => x i / t))
      (-(1 / h) * ∑ i, (x i / h) * packet (grad i p) (fun j => x j / h)) h := by
    rw [Finset.mul_sum]
    simpa only [mul_assoc] using
      packet_chain p (fun i t => x i / t) (fun i => -(1 / h) * (x i / h)) h hcurve
  have hc :
      (h ^ m / h ^ 4 / h * ((m : ℝ) - 4)) * packet p (fun i => x i / h) +
        (h ^ m / h ^ 4) * (-(1 / h) * ∑ i, (x i / h) * packet (grad i p) (fun j => x j / h)) =
      h ^ m / h ^ 4 / h * (((m : ℝ) - 4) * packet p (fun i => x i / h) -
        ∑ i, (x i / h) * packet (grad i p) (fun j => x j / h)) := by
    simp only [div_eq_mul_inv, one_mul]
    ring
  rw [← hc]
  exact hfactor.mul hpacket

private theorem scaled_spatial_at (m : ℕ) (p : Poly) (h : ℝ) (x : Fin 4 → ℝ)
    (i : Fin 4) (s : ℝ) :
    HasDerivAt (fun t => scaled m p h (fun j => x j + if j = i then t else 0))
      (scaled m (grad i p) h (fun j => x j + if j = i then s else 0) / h) s := by
  have hline (t : ℝ) : (fun j : Fin 4 => (x j + if j = i then t else 0) / h) =
      fun j => x j / h + if j = i then t / h else 0 := by
    funext j
    by_cases hj : j = i <;> simp [hj, add_div]
  have hstep : HasDerivAt (fun t : ℝ => t / h) (1 / h) s :=
    (hasDerivAt_id' s).div_const h
  have hpack := (packet_partial p (fun j => x j / h) i (s / h)).comp s hstep
  simp only [scaled, hline]
  convert HasDerivAt.const_mul (h ^ m / h ^ 4) hpack using 1
  all_goals first | rfl | (simp only [div_eq_mul_inv, one_mul, mul_assoc]; done)

theorem scaled_spatial_hasDerivAt (m : ℕ) (p : Poly) (h : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    HasDerivAt (fun t => scaled m p h (fun j => x j + if j = i then t else 0))
      (scaled m (grad i p) h x / h) 0 := by
  simpa only [ite_self, add_zero] using scaled_spatial_at m p h x i 0

theorem scaled_spatial_second_hasDerivAt (m : ℕ) (p : Poly) (h : ℝ) (x : Fin 4 → ℝ)
    (i : Fin 4) :
    HasDerivAt (fun s => deriv (fun t => scaled m p h (fun j => x j + if j = i then t else 0)) s)
      (scaled m (grad i (grad i p)) h x / h ^ 2) 0 := by
  have hfirst : deriv (fun t => scaled m p h (fun j => x j + if j = i then t else 0)) =
      fun s => scaled m (grad i p) h (fun j => x j + if j = i then s else 0) / h :=
    deriv_eq (scaled_spatial_at m p h x i)
  rw [hfirst]
  simpa only [ite_self, add_zero, div_eq_mul_inv, pow_two, mul_inv_rev, mul_assoc] using
    (scaled_spatial_at m (grad i p) h x i 0).div_const h

theorem scaled_heat_identity (m : ℕ) (p : Poly) (h : ℝ) (x : Fin 4 → ℝ) (hh : 0 < h) :
    (1 / (2 * h)) * deriv (fun t => scaled m p t x) h -
        (∑ i, scaled m (grad i (grad i p)) h x / h ^ 2) =
      (h ^ m / h ^ 4 / (2 * h ^ 2)) * packet (transport m p) (fun i => x i / h) := by
  have hsum : (∑ i, scaled m (grad i (grad i p)) h x / h ^ 2) =
      (h ^ m / h ^ 4 / h ^ 2) * ∑ i, packet (grad i (grad i p)) (fun j => x j / h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [scaled, div_eq_mul_inv]
    ring
  rw [(scaled_hasDerivAt m p h x hh).deriv, hsum, packet_conjugation]
  field_simp [ne_of_gt hh] <;> ring

#print axioms scaled
#print axioms scaled_hasDerivAt
#print axioms scaled_spatial_hasDerivAt
#print axioms scaled_spatial_second_hasDerivAt
#print axioms scaled_heat_identity

end Knot036.Gaussian
end
