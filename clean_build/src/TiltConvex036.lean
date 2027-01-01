import ForceReading036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2300000
open Set Filter Topology
namespace Knot036.Tail

theorem nat_bound_convex {g : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) g)
    (K : ℝ) (hb : ∀ k : ℕ, g k ≤ K) (n : ℕ) : g n ≤ g 0 := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_contra! h
  let m := (g n - g 0) / ((n:ℝ)-0)
  have hm : 0 < m := div_pos (sub_pos.mpr h) (sub_pos.mpr hn')
  obtain ⟨l,hl⟩ := exists_nat_gt (max (n:ℝ) ((n:ℝ) + (K-g n)/m))
  have hnl : (n:ℝ) < l := (le_max_left _ _).trans_lt hl
  have h₁ : m ≤ (g l-g n)/((l:ℝ)-n) :=
    hc.slope_mono_adjacent (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hn'.trans hnl).le) hn' hnl
  have h₂ := (le_div_iff₀ (sub_pos.mpr hnl)).mp h₁
  have h₃ := (div_lt_iff₀ hm).mp (lt_sub_iff_add_lt'.mpr ((le_max_right _ _).trans_lt hl))
  linarith only [h₂,h₃,hb l]

theorem tilt_limit (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hg : ∀ r : ℝ, 1 < r → ∃ K : ℝ, ∀ n, b n ≤ K * r^n)
    (F : ℝ → ℝ) (hf : ∀ n : ℕ, F n = b n ^ 2)
    (ht : ∀ c : ℝ, 0 < c → ConvexOn ℝ (Ici 0) (fun y => Real.exp (-c*y)*F y))
    (n : ℕ) : b n ≤ b 0 := by
  apply (sq_le_sq₀ (hb n) (hb 0)).mp
  have hlim : Tendsto (fun a : ℝ => Real.exp (-(2*a)*(n:ℝ)) * F n) (𝓝[>] 0) (𝓝 (b n ^ 2)) := by
    have hcont : Continuous (fun a : ℝ => Real.exp (-(2*a)*(n:ℝ)) * F n) := by fun_prop
    simpa only [mul_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, hf] using
      (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  change 0 < a at ha
  obtain ⟨K,hK⟩ := hg (Real.exp a) (Real.one_lt_exp_iff.mpr ha)
  have h (j : ℕ) : Real.exp (-(2*a)*(j:ℝ)) * F j ≤ K ^ 2 := by
    rw [hf]
    calc
      _ ≤ Real.exp (-(2*a)*(j:ℝ)) * (K * Real.exp a ^ j)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb j) (hK j) 2) (Real.exp_pos _).le
      _ = K^2 := by
        rw [← Real.exp_nat_mul, mul_pow, sq (Real.exp _), ← Real.exp_add, mul_left_comm,
          ← Real.exp_add, show -(2*a)*(j:ℝ)+((j:ℝ)*a+j*a)=0 by ring, Real.exp_zero,mul_one]
  have h0 := nat_bound_convex (ht (2*a) (by positivity)) (K ^ 2) h n
  simpa only [mul_zero, Real.exp_zero, one_mul, show F 0 = b 0 ^ 2 by simpa using hf 0] using h0

#print axioms nat_bound_convex
#print axioms tilt_limit
end Knot036.Tail
end
