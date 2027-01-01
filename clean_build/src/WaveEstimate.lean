import ParamDecay
import ObservationLimit
import ObservationBound
import CompactWindow
import WaveDerivatives
import MoveDecay

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set
open scoped BigOperators

namespace Knot036.Chart

open Gaussian

theorem fibre_bound (v : Fibre) : ‖v‖ ≤ ∑ i, |v i| := by
  apply (sq_le_sq₀ (norm_nonneg v) (Finset.sum_nonneg (fun i _ => abs_nonneg (v i)))).mp
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs] using
    (Finset.sum_sq_le_sq_sum_of_nonneg
      (s := (Finset.univ : Finset (Fin 12))) (f := fun i => |v i|) (fun i _ => abs_nonneg (v i)))

private theorem fibre_le (v : Fibre) (a : Fin 12 → ℝ)
    (h : ∀ i, |v i| ≤ a i) : ‖v‖ ≤ ∑ i, a i :=
  (fibre_bound v).trans (Finset.sum_le_sum (fun i _ => h i))

variable (K : Set Plane) (hk : IsCompact K) (p : Plane → WavePoly)
  (hp : ∀ m i, ParamPoly K (fun y => p y m i))

include hk hp

theorem wave_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : Plane,
      ‖wave (p y) t x‖ ≤ C / t ^ 2 * radial t x ∧
      ∀ j, ‖slotD j (wave (p y) t) x‖ ≤ C * (1 / Real.sqrt t) / t ^ 2 * radial t x := by
  classical
  choose A hA hBound using fun i : Fin 12 =>
    param_bundle_bounds K hk 5 (fun y m => p y m i) (fun m => hp m i)
  let C : ℝ := ∑ i, A i
  refine ⟨C, Finset.sum_nonneg (fun i _ => hA i), ?_⟩
  intro y hy t ht x
  let h := Real.sqrt t
  have hh : 0 < h := Real.sqrt_pos.2 ht.1
  have hh1 : h ≤ 1 := (Real.sqrt_le_sqrt ht.2).trans_eq Real.sqrt_one
  have hSquare : h ^ 2 = t := Real.sq_sqrt ht.1.le
  have hFour : h ^ 4 = t ^ 2 := by
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, hSquare]
  have hFive : h ^ 5 = h * t ^ 2 := by
    rw [show h ^ 5 = h * h ^ 4 by ring, hFour]
  let g := Real.exp (-(∑ i : Fin 4, (x.ofLp i / h) ^ 2) / 8)
  have hWide : g ≤ radial t x := by
    unfold radial
    apply Real.exp_le_exp.mpr
    change -(∑ i : Fin 4, (x.ofLp i / h) ^ 2) / 8 ≤
      -(∑ i : Fin 4, (x.ofLp i / h) ^ 2) / 16
    have hNonneg : 0 ≤ ∑ i : Fin 4, (x.ofLp i / h) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith only [hNonneg]
  constructor
  · calc
      _ ≤ ∑ i, A i / h ^ 4 * radial t x := by
        apply fibre_le
        intro i
        rw [wave_at]
        exact (hBound i y hy h hh hh1 x.ofLp).1.trans
          (mul_le_mul_of_nonneg_left hWide (div_nonneg (hA i) (pow_nonneg hh.le _)))
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, hFour] <;> rfl
  · intro j
    calc
      _ ≤ ∑ i, A i / h ^ 5 * radial t x := by
        apply fibre_le
        intro i
        rw [wave_first _ _ ht.1]
        exact ((hBound i y hy h hh hh1 x.ofLp).2.1 j).trans
          (mul_le_mul_of_nonneg_left hWide (div_nonneg (hA i) (pow_nonneg hh.le _)))
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_div, hFive, ← div_div]
        simp only [C, h, div_eq_mul_inv, one_mul]

theorem wave_away (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : Plane, d ≤ ‖x‖ →
      ‖wave (p y) t x‖ ≤ C * radial t x ∧
      (∀ j, ‖slotD j (wave (p y) t) x‖ ≤ C * radial t x) ∧
      (∀ j k, ‖slotD j (slotD k (wave (p y) t)) x‖ ≤ C * radial t x) := by
  classical
  choose A hA hBound using fun i : Fin 12 =>
    param_bundle_away K hk 5 (fun y m => p y m i) (fun m => hp m i) (d / 2) (half_pos hd) 0
  let C : ℝ := ∑ i, A i
  refine ⟨C, Finset.sum_nonneg (fun i _ => hA i), ?_⟩
  intro y hy t ht x hx
  let h := Real.sqrt t
  have hh : 0 < h := Real.sqrt_pos.2 ht.1
  have hh1 : h ≤ 1 := (Real.sqrt_le_sqrt ht.2).trans_eq Real.sqrt_one
  have hNorm : ‖x‖ ≤ 2 * ‖x.ofLp‖ := rect_norm_toPlane x.ofLp
  have hAway : d / 2 ≤ ‖x.ofLp‖ := by linarith only [hx, hNorm]
  have hVec (v : Fibre) (hv : ∀ i, |v i| ≤ A i * radial t x) : ‖v‖ ≤ C * radial t x := by
    change ‖v‖ ≤ (∑ i, A i) * radial t x
    rw [Finset.sum_mul]
    exact fibre_le v _ hv
  refine ⟨hVec _ ?_, fun j => hVec _ ?_, fun j k => hVec _ ?_⟩
  · intro i
    rw [wave_at]
    simpa only [radial, pow_zero, mul_one] using (hBound i y hy h hh hh1 x.ofLp hAway).1
  · intro i
    rw [wave_first _ _ ht.1]
    simpa only [radial, pow_zero, mul_one] using (hBound i y hy h hh hh1 x.ofLp hAway).2.1 j
  · intro i
    rw [wave_second _ _ ht.1]
    simpa only [radial, pow_zero, mul_one] using (hBound i y hy h hh hh1 x.ofLp hAway).2.2 j k

#print axioms fibre_bound
#print axioms wave_estimate
#print axioms wave_away

end Knot036.Chart
