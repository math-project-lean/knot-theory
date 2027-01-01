import GaussianMass
import TaylorColumn
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

theorem integrable_scaled_mul (m : ℕ) (p : Poly) (h : ℝ) (hh : 0 < h)
    (f : (Fin 4 → ℝ) → ℝ) (C : ℝ) (hf : AEStronglyMeasurable f volume)
    (hB : ∀ x, |f x| ≤ C) :
    Integrable (fun x => scaled m p h x * f x) (volume : Measure (Fin 4 → ℝ)) := by
  apply ((scaled_abs_integrable m p h hh).mul_const C).mono'
    ((scaled_integrable m p h hh).aestronglyMeasurable.mul hf)
  apply Eventually.of_forall
  intro x
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)

theorem integral_scaled_mul (m : ℕ) (p : Poly) (h : ℝ) (hh : 0 < h)
    (f : (Fin 4 → ℝ) → ℝ) :
    (∫ x : Fin 4 → ℝ, scaled m p h x * f x ∂volume) =
      h ^ m * ∫ y : Fin 4 → ℝ, packet p y * f (h • y) ∂volume := by
  let g (y : Fin 4 → ℝ) := packet p y * f (h • y)
  have hRead : (fun x => scaled m p h x * f x) =
      fun x => (h ^ m / h ^ 4) * g (h⁻¹ • x) := by
    funext x
    have hcoord : (fun i : Fin 4 => x i / h) = h⁻¹ • x := by
      funext i
      change x i / h = h⁻¹ * x i
      rw [div_eq_mul_inv, mul_comm]
    simp only [scaled, hcoord, g, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, mul_assoc]
  have hChange : (∫ x : Fin 4 → ℝ, g (h⁻¹ • x) ∂volume) =
      h ^ 4 * (∫ y : Fin 4 → ℝ, g y ∂volume) := by
    simpa only [Module.finrank_pi, Fintype.card_fin, smul_eq_mul] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Fin 4 → ℝ)) g hh.le
  rw [hRead, integral_const_mul, hChange]
  change h ^ m / h ^ 4 * (h ^ 4 * (∫ y : Fin 4 → ℝ, g y ∂volume)) =
    h ^ m * (∫ y : Fin 4 → ℝ, g y ∂volume)
  field_simp [hh.ne'] <;> ring

theorem tendsto_scaled_mul_family (m : ℕ) (p : Poly) (f : ℝ → (Fin 4 → ℝ) → ℝ)
    (C q : ℝ) (hf : ∀ h : ℝ, 0 < h → AEStronglyMeasurable (f h) volume)
    (hB : ∀ (h : ℝ), 0 < h → ∀ x, |f h x| ≤ C)
    (hLim : ∀ y, Tendsto (fun h : ℝ => f h (h • y)) (𝓝[>] (0 : ℝ)) (𝓝 q)) :
    Tendsto (fun h => ∫ x : Fin 4 → ℝ, scaled m p h x * f h x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (if m = 0 then (∫ x : Fin 4 → ℝ, packet p x ∂volume) * q else 0)) := by
  let g (h : ℝ) (y : Fin 4 → ℝ) := packet p y * f h (h • y)
  have hPos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hMeas : ∀ᶠ h in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (g h) volume := by
    filter_upwards [hPos] with h hh
    exact (packet_integrable p).aestronglyMeasurable.mul
      ((hf h hh).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul (volume : Measure (Fin 4 → ℝ)) hh.ne'))
  have hDom : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂volume, ‖g h y‖ ≤ |packet p y| * C := by
    filter_upwards [hPos] with h hh
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, show g h y = packet p y * f h (h • y) from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB h hh (h • y)) (abs_nonneg _)
  have hDCT : Tendsto (fun h => ∫ y, g h y ∂volume) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y : Fin 4 → ℝ, packet p y * q ∂volume)) :=
    tendsto_integral_filter_of_dominated_convergence (fun y => |packet p y| * C)
      hMeas hDom ((packet_integrable p).abs.mul_const C)
      (Eventually.of_forall (fun y => tendsto_const_nhds.mul (hLim y)))
  have hIntegral : Tendsto (fun h => ∫ y, g h y ∂volume) (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ y : Fin 4 → ℝ, packet p y ∂volume) * q)) := by
    simpa only [integral_mul_const] using hDCT
  have hP : ContinuousAt (fun h : ℝ => h ^ m) 0 := (continuous_id.pow m).continuousAt
  have hPow : Tendsto (fun h : ℝ => h ^ m) (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ m)) :=
    hP.continuousWithinAt
  have hEq : (fun h => h ^ m * ∫ y, g h y ∂volume) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun h => ∫ x : Fin 4 → ℝ, scaled m p h x * f h x ∂volume) := by
    filter_upwards [hPos] with h hh
    exact (integral_scaled_mul m p h hh (f h)).symm
  have hFin := (hPow.mul hIntegral).congr' hEq
  by_cases hm : m = 0
  · subst m
    simpa only [if_true, pow_zero, one_mul] using hFin
  · simpa only [if_neg hm, zero_pow hm, zero_mul] using hFin

private theorem test_tendsto (f : (Fin 4 → ℝ) → ℝ) (hCont : ContinuousAt f 0)
    (y : Fin 4 → ℝ) :
    Tendsto (fun h : ℝ => f (h • y)) (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
  have h : ContinuousAt (fun t : ℝ => t • y) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  have hSmul : Tendsto (fun t : ℝ => t • y) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Fin 4 → ℝ)) := by
    simpa only [zero_smul] using (h.continuousWithinAt (s := Ioi 0)).tendsto
  have hF : Tendsto f (𝓝 (0 : Fin 4 → ℝ)) (𝓝 (f 0)) := hCont
  exact hF.comp hSmul

theorem tendsto_scaled_mul (m : ℕ) (p : Poly) (f : (Fin 4 → ℝ) → ℝ) (C : ℝ)
    (hf : AEStronglyMeasurable f volume) (hB : ∀ x, |f x| ≤ C)
    (hCont : ContinuousAt f 0) :
    Tendsto (fun h => ∫ x : Fin 4 → ℝ, scaled m p h x * f x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (if m = 0 then (∫ x : Fin 4 → ℝ, packet p x ∂volume) * f 0 else 0)) :=
  tendsto_scaled_mul_family m p (fun _ => f) C (f 0) (fun _ _ => hf) (fun _ _ => hB)
    (test_tendsto f hCont)

theorem integrable_bundle_mul (N : ℕ) (p : ℕ → Poly) (h : ℝ) (hh : 0 < h)
    (f : (Fin 4 → ℝ) → ℝ) (C : ℝ) (hf : AEStronglyMeasurable f volume)
    (hB : ∀ x, |f x| ≤ C) :
    Integrable (fun x => bundle N p h x * f x) (volume : Measure (Fin 4 → ℝ)) := by
  simp only [bundle, Finset.sum_mul]
  exact integrable_finsetSum _ (fun m _ => integrable_scaled_mul m (p m) h hh f C hf hB)

theorem tendsto_bundle_mul_family (N : ℕ) (p : ℕ → Poly) (a : ℝ) (hInit : p 0 = MvPolynomial.C a)
    (f : ℝ → (Fin 4 → ℝ) → ℝ) (C q : ℝ)
    (hf : ∀ h : ℝ, 0 < h → AEStronglyMeasurable (f h) volume)
    (hB : ∀ (h : ℝ), 0 < h → ∀ x, |f h x| ≤ C)
    (hLim : ∀ y, Tendsto (fun h : ℝ => f h (h • y)) (𝓝[>] (0 : ℝ)) (𝓝 q)) :
    Tendsto (fun h => ∫ x : Fin 4 → ℝ, bundle N p h x * f h x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 ((4 * Real.pi) ^ 2 * a * q)) := by
  let L (m : ℕ) := if m = 0 then (∫ x : Fin 4 → ℝ, packet (p m) x ∂volume) * q else 0
  have hTerms (m : ℕ) : Tendsto (fun h => ∫ x : Fin 4 → ℝ, scaled m (p m) h x * f h x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (L m)) :=
    tendsto_scaled_mul_family m (p m) f C q hf hB hLim
  have hSum := tendsto_finsetSum (Finset.range (N + 1)) (fun m _ => hTerms m)
  have hRead :
      (fun h => ∑ m ∈ Finset.range (N + 1), ∫ x : Fin 4 → ℝ, scaled m (p m) h x * f h x ∂volume)
        =ᶠ[𝓝[>] (0 : ℝ)] (fun h => ∫ x : Fin 4 → ℝ, bundle N p h x * f h x ∂volume) := by
    filter_upwards [show ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h from self_mem_nhdsWithin] with h hh
    symm
    simp only [bundle, Finset.sum_mul]
    exact integral_finsetSum _ (fun m _ => integrable_scaled_mul m (p m) h hh (f h) C (hf h hh) (hB h hh))
  have hSum0 : (∑ m ∈ Finset.range (N + 1), L m) = L 0 := by
    apply Finset.sum_eq_single 0
    · intro m _ hm
      simp [L, hm]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.succ_pos N))).elim
  have hMass : L 0 = (4 * Real.pi) ^ 2 * a * q := by
    simp only [L, if_pos rfl, hInit, packet, MvPolynomial.eval_C, integral_mul_const, bell_mass]
  have hFin := hSum.congr' hRead
  rw [hSum0, hMass] at hFin
  exact hFin

theorem tendsto_bundle_mul (N : ℕ) (p : ℕ → Poly) (a : ℝ) (hInit : p 0 = MvPolynomial.C a)
    (f : (Fin 4 → ℝ) → ℝ) (C : ℝ)
    (hf : AEStronglyMeasurable f volume) (hB : ∀ x, |f x| ≤ C)
    (hCont : ContinuousAt f 0) :
    Tendsto (fun h => ∫ x : Fin 4 → ℝ, bundle N p h x * f x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 ((4 * Real.pi) ^ 2 * a * f 0)) :=
  tendsto_bundle_mul_family N p a hInit (fun _ => f) C (f 0) (fun _ _ => hf) (fun _ _ => hB)
    (test_tendsto f hCont)

#print axioms integrable_scaled_mul
#print axioms integral_scaled_mul
#print axioms tendsto_scaled_mul_family
#print axioms tendsto_scaled_mul
#print axioms integrable_bundle_mul
#print axioms tendsto_bundle_mul_family
#print axioms tendsto_bundle_mul

end Knot036.Gaussian
end
