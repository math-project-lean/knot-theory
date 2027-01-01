import DiagonalBundle

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

theorem sector_finite_part (F : ℝ → ℝ) (L : ℝ) (a : ℕ → ℝ) (G : ℝ → ℝ)
    (hf : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 L))
    (he : ∀ h : ℝ, 0 < h →
      F (h ^ 2) = (∑ j ∈ Finset.range 5, a (4 - j) / h ^ j) + h * a 5 + G h)
    (C : ℝ) (hg : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 C)) :
    L = a 4 + C ∧ ∀ k < 4, a k = 0 := by
  let l := 𝓝[>] (0 : ℝ)
  let A : ℕ → ℝ := fun j => a (4 - j)
  have hPos : ∀ᶠ h in l, 0 < h := self_mem_nhdsWithin
  have hNe : ∀ᶠ h in l, h ≠ 0 := hPos.mono (fun _ hh => ne_of_gt hh)
  have hId : Tendsto (fun h : ℝ => h) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hSquare : Tendsto (fun h : ℝ => h ^ 2) l l :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hId.pow 2, hPos.mono (fun _ hh => pow_pos hh 2)⟩
  have hMain : Tendsto (fun h => F (h ^ 2) - G h) l (𝓝 (L - C)) :=
    (hf.comp hSquare).sub hg
  have hTail : Tendsto (fun h => h * a 5) l (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hId.mul_const (a 5)
  have hRes : Tendsto (fun h =>
      (F (h ^ 2) - G h) - ∑ j ∈ Finset.range 5, A j / h ^ j) l (𝓝 (0 : ℝ)) := by
    refine hTail.congr' ?_
    filter_upwards [hPos] with h hh
    rw [he h hh]
    simp only [A]
    ring
  obtain ⟨h0, hPoles⟩ :=
    Knot036.ShortIndex.finite_part (fun h : ℝ => h) hId hNe _ hMain A 4 hRes
  change a 4 = L - C at h0
  refine ⟨by linarith only [h0], fun k hk => ?_⟩
  have hj : 4 - k ∈ Icc (1 : ℕ) 4 :=
    ⟨by omega, Nat.sub_le _ _⟩
  have hz := hPoles (4 - k) hj
  change a (4 - (4 - k)) = 0 at hz
  simpa only [show 4 - (4 - k) = k by omega] using hz

theorem combine_patches {I : Type*} [Fintype I] (f : I → ℝ) (c : I → ℝ)
    (a : I → ℕ → ℝ) (G : I → ℝ) (h : ℝ)
    (he : ∀ i, f i = c i * ((∑ j ∈ Finset.range 5, a i (4 - j) / h ^ j) + h * a i 5 + G i)) :
    (∑ i, f i) = (∑ j ∈ Finset.range 5, (∑ i, c i * a i (4 - j)) / h ^ j) +
      h * (∑ i, c i * a i 5) + (∑ i, c i * G i) := by
  have hPole : (∑ i, c i * (∑ j ∈ Finset.range 5, a i (4 - j) / h ^ j)) =
      ∑ j ∈ Finset.range 5, (∑ i, c i * a i (4 - j)) / h ^ j := by
    simp only [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := Finset.range 5)]
    simp only [div_eq_mul_inv, mul_assoc]
  have hTail : (∑ i, c i * (h * a i 5)) = h * (∑ i, c i * a i 5) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  calc
    _ = ∑ i, c i * ((∑ j ∈ Finset.range 5, a i (4 - j) / h ^ j) + h * a i 5 + G i) :=
      Finset.sum_congr rfl (fun i _ => he i)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, hPole, hTail]

#print axioms sector_finite_part
#print axioms combine_patches

end Knot036.Gaussian
end
