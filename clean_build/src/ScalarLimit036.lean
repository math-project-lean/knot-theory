import Mathlib.Topology.Algebra.Ring.Real

noncomputable section

open Set Filter Topology

namespace Knot036.Chart

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

private theorem scalarTravelRead (f g p k : ℝ → ℝ) (a t₀ h : ℝ) (hh : h ≠ 0) :
    (a * f h + h * (p h * f h - a * g h) + h ^ 2 * k h - (a + h * p h) * t₀) / h ^ 2 =
      a * ((f h - t₀ - h * g 0) / h ^ 2 - (g h - g 0) / h) +
        p h * (h * ((f h - t₀ - h * g 0) / h ^ 2) + g 0) + k h := by
  field_simp [hh]
  ring

theorem scalarTravelLimit (f g p k : ℝ → ℝ) (a t₀ F G : ℝ)
    (hf : Tendsto (fun h => (f h - t₀ - h * g 0) / h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 F))
    (hg : Tendsto (fun h => (g h - g 0) / h) (𝓝[>] (0 : ℝ)) (𝓝 G))
    (hp : ContinuousAt p 0) (hk : ContinuousAt k 0) :
    Tendsto
      (fun h =>
        (a * f h + h * (p h * f h - a * g h) + h ^ 2 * k h - (a + h * p h) * t₀) / h ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (a * (F - G) + p 0 * g 0 + k 0)) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (continuous_id.continuousAt : ContinuousAt (fun h : ℝ => h) 0).tendsto.mono_left
      nhdsWithin_le_nhds
  have hp' : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 (p 0)) := hp.tendsto.mono_left nhdsWithin_le_nhds
  have hk' : Tendsto k (𝓝[>] (0 : ℝ)) (𝓝 (k 0)) := hk.tendsto.mono_left nhdsWithin_le_nhds
  have hA : Tendsto (fun h => a * ((f h - t₀ - h * g 0) / h ^ 2 - (g h - g 0) / h))
      (𝓝[>] (0 : ℝ)) (𝓝 (a * (F - G))) := tendsto_const_nhds.mul (hf.sub hg)
  have hB : Tendsto (fun h => p h * (h * ((f h - t₀ - h * g 0) / h ^ 2) + g 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (p 0 * g 0)) := by
    simpa only [zero_mul, zero_add] using hp'.mul ((hid.mul hf).add
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => g 0) (𝓝[>] (0 : ℝ)) (𝓝 (g 0))))
  refine ((hA.add hB).add hk').congr' ?_
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hpos] with h hh
  exact (scalarTravelRead f g p k a t₀ h (show 0 < h from hh).ne').symm

theorem scalarTravelBound (f g p k : ℝ → ℝ) (a t₀ h B L M N : ℝ)
    (hh : 0 < h) (h₁ : h ≤ 1)
    (hf : |f h - t₀ - h * g 0| ≤ B * h ^ 2)
    (hg : |g h - g 0| ≤ L * h)
    (hg₀ : |g 0| ≤ L) (hp : |p h| ≤ M) (hk : |k h| ≤ N) :
    |(a * f h + h * (p h * f h - a * g h) + h ^ 2 * k h - (a + h * p h) * t₀) / h ^ 2| ≤
      |a| * (B + L) + M * (B + L) + N := by
  let P := (f h - t₀ - h * g 0) / h ^ 2
  let Q := (g h - g 0) / h
  have hh₂ : 0 < h ^ 2 := pow_pos hh 2
  have hP : |P| ≤ B := by
    dsimp only [P]
    rw [abs_div, abs_of_pos hh₂]
    exact (div_le_iff₀ hh₂).2 hf
  have hQ : |Q| ≤ L := by
    dsimp only [Q]
    rw [abs_div, abs_of_pos hh]
    exact (div_le_iff₀ hh).2 hg
  have hB : 0 ≤ B := (abs_nonneg P).trans hP
  have hM : 0 ≤ M := (abs_nonneg (p h)).trans hp
  have hsub : |P - Q| ≤ B + L :=
    (abs_sub _ _).trans (add_le_add hP hQ)
  have hadd : |h * P + g 0| ≤ B + L := by
    calc
      |h * P + g 0| ≤ |h * P| + |g 0| := abs_add_le _ _
      _ ≤ h * B + L := by
        rw [abs_mul, abs_of_pos hh]
        exact add_le_add (mul_le_mul_of_nonneg_left hP hh.le) hg₀
      _ ≤ B + L := add_le_add
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ hB) (le_refl L)
  rw [scalarTravelRead f g p k a t₀ h hh.ne']
  change |a * (P - Q) + p h * (h * P + g 0) + k h| ≤ |a| * (B + L) + M * (B + L) + N
  calc
    |a * (P - Q) + p h * (h * P + g 0) + k h|
        ≤ |a * (P - Q) + p h * (h * P + g 0)| + |k h| := abs_add_le _ _
    _ ≤ |a * (P - Q)| + |p h * (h * P + g 0)| + |k h| :=
      add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ |a| * (B + L) + M * (B + L) + N := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hsub (abs_nonneg a))
          (mul_le_mul hp hadd (abs_nonneg _) hM)) hk

#print axioms scalarTravelLimit
#print axioms scalarTravelBound

end Knot036.Chart
end

