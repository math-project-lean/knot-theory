import Mathlib.Analysis.CStarAlgebra.Classes
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
namespace Knot036.Membrane

def circulant (n : ℕ) [NeZero n] (A B : ℂ) (j k : Fin n) : ℂ :=
  (if j = k then A + B else 0) - (if j + 1 = k then A else 0) -
    (if k + 1 = j then B else 0)

private theorem pow_wrap (n : ℕ) (ζ : ℂ) (hroot : ζ ^ n = 1) (m : ℕ) :
    ζ ^ (m % n) = ζ ^ m := by
  calc
    _ = ζ ^ (m % n) * (ζ ^ n) ^ (m / n) := by simp [hroot]
    _ = ζ ^ (m % n + n * (m / n)) := by rw [pow_add, pow_mul]
    _ = _ := by rw [Nat.mod_add_div]

theorem clock_fourier (n : ℕ) [NeZero n] (ζ : ℂ) (hroot : ζ ^ n = 1)
    (hne : ζ ≠ 1) (hnorm : ‖ζ‖ = 1) (A B : ℂ) :
    (∑ j : Fin n, ∑ k : Fin n,
      star (ζ ^ j.val - 1) * (ζ ^ k.val - 1) * circulant n A B j k) =
        (n : ℂ) * ((1 - ζ) * A + (1 - ζ⁻¹) * B) := by
  let p (j : Fin n) : ℂ := ζ ^ j.val
  let d (j : Fin n) : ℂ := p j - 1
  let κ : ℂ := (1 - ζ) * A + (1 - ζ⁻¹) * B
  have hShift (j : Fin n) : p (j + 1) = ζ * p j := by
    change ζ ^ (j + 1).val = ζ * ζ ^ j.val
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, pow_wrap n ζ hroot, pow_succ']
  have hζ : ζ ≠ 0 := by
    intro h
    simpa [h] using hnorm
  have hPrev (j : Fin n) : p (j - 1) = ζ⁻¹ * p j := by
    have hj := hShift (j - 1)
    rw [sub_add_cancel] at hj
    calc
      p (j - 1) = ζ⁻¹ * (ζ * p (j - 1)) := by rw [← mul_assoc, inv_mul_cancel₀ hζ, one_mul]
      _ = _ := congrArg (fun z : ℂ => ζ⁻¹ * z) hj.symm
  have hStar : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]
    norm_num
  have hUnit (j : Fin n) : star (p j) * p j = 1 := by
    change star (ζ ^ j.val) * ζ ^ j.val = 1
    rw [star_pow, ← mul_pow, hStar, one_pow]
  have hSum : (∑ j : Fin n, p j) = 0 := by
    have hg : (∑ j ∈ Finset.range n, ζ ^ j) * (ζ - 1) = 0 := by
      simpa only [hroot, sub_self] using geom_sum_mul ζ n
    change (∑ j : Fin n, ζ ^ (j : ℕ)) = 0
    rw [Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)
  have hRow (j : Fin n) :
      (∑ k : Fin n, star (d j) * d k * circulant n A B j k) =
        star (d j) * ((A + B) * d j - A * d (j + 1) - B * d (j - 1)) := by
    have hPred (k : Fin n) : k + 1 = j ↔ k = j - 1 := eq_sub_iff_add_eq.symm
    simp only [circulant, hPred, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Fintype.sum_ite_eq, Fintype.sum_ite_eq']
    ring
  have hEigen (j : Fin n) :
      (A + B) * d j - A * d (j + 1) - B * d (j - 1) = κ * p j := by
    simp only [d, hShift j, hPrev j, κ]
    ring
  change (∑ j : Fin n, ∑ k : Fin n, star (d j) * d k * circulant n A B j k) = (n : ℂ) * κ
  calc
    _ = ∑ j : Fin n, κ * (1 - p j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hRow, hEigen]
      calc
        _ = κ * ((star (p j) - 1) * p j) := by
          simp only [d, star_sub, star_one]
          ring
        _ = _ := by rw [sub_mul, hUnit, one_mul]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hSum]
      simp [mul_comm]

#print axioms circulant
#print axioms clock_fourier
end Knot036.Membrane
end
