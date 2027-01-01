import ScaledPacket
import JetCorrection

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

def bundle (N : ℕ) (p : ℕ → Poly) (h : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), scaled m (p m) h x

def «partial» (i : Fin 4) (F : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun s => F (fun j => x j + if j = i then s else 0)) 0

theorem bundle_partial (N : ℕ) (p : ℕ → Poly) (h : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    «partial» i (bundle N p h) x =
      ∑ m ∈ Finset.range (N + 1), scaled m (grad i (p m)) h x / h := by
  have hd : HasDerivAt (fun s => bundle N p h (fun j => x j + if j = i then s else 0))
      (∑ m ∈ Finset.range (N + 1), scaled m (grad i (p m)) h x / h) 0 := by
    unfold bundle
    exact HasDerivAt.fun_sum (fun m _ => scaled_spatial_hasDerivAt m (p m) h x i)
  exact hd.deriv

theorem bundle_second (N : ℕ) (p : ℕ → Poly) (h : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    «partial» i («partial» j (bundle N p h)) x =
      ∑ m ∈ Finset.range (N + 1), scaled m (grad i (grad j (p m))) h x / h ^ 2 := by
  have hline : (fun s => «partial» j (bundle N p h) (fun k => x k + if k = i then s else 0)) =
      (fun s => ∑ m ∈ Finset.range (N + 1),
        scaled m (grad j (p m)) h (fun k => x k + if k = i then s else 0) / h) :=
    funext (fun s => bundle_partial N p h (fun k => x k + if k = i then s else 0) j)
  change deriv (fun s => «partial» j (bundle N p h) (fun k => x k + if k = i then s else 0)) 0 = _
  rw [hline]
  have hd : HasDerivAt
      (fun s => ∑ m ∈ Finset.range (N + 1),
        scaled m (grad j (p m)) h (fun k => x k + if k = i then s else 0) / h)
      (∑ m ∈ Finset.range (N + 1), scaled m (grad i (grad j (p m))) h x / h ^ 2) 0 := by
    apply HasDerivAt.fun_sum
    intro m _
    simpa only [div_eq_mul_inv, pow_two, mul_inv_rev, mul_assoc] using
      (scaled_spatial_hasDerivAt m (grad j (p m)) h x i).div_const h
  exact hd.deriv

theorem bundle_flat (N : ℕ) (p : ℕ → Poly) (h : ℝ) (x : Fin 4 → ℝ) (hh : 0 < h) :
    (1 / (2 * h)) * deriv (fun s => bundle N p s x) h -
        (∑ i, «partial» i («partial» i (bundle N p h)) x) =
      (∑ m ∈ Finset.range (N + 1), h ^ m * packet (transport m (p m)) (fun j => x j / h)) /
        (2 * h ^ 6) := by
  have htime : HasDerivAt (fun s => bundle N p s x)
      (∑ m ∈ Finset.range (N + 1), deriv (fun s => scaled m (p m) s x) h) h := by
    unfold bundle
    exact HasDerivAt.fun_sum (fun m _ =>
      (scaled_hasDerivAt m (p m) h x hh).differentiableAt.hasDerivAt)
  rw [htime.deriv]
  simp only [bundle_second]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := Finset.range (N + 1)),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ m ∈ Finset.range (N + 1),
        (h ^ m / h ^ 4 / (2 * h ^ 2)) * packet (transport m (p m)) (fun j => x j / h) :=
      Finset.sum_congr rfl (fun m _ => scaled_heat_identity m (p m) h x hh)
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m _
      field_simp [ne_of_gt hh] <;> ring

#print axioms bundle
#print axioms «partial»
#print axioms bundle_partial
#print axioms bundle_second
#print axioms bundle_flat

end Knot036.Gaussian
end
