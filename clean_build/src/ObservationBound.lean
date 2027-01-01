import ChartObservation

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Knot036.Chart

private theorem test_integral_le {U K : Set Plane} (q g : Plane → Fibre)
    (hg : TestIn U g) (hKg : tsupport g ⊆ K) (M : ℝ)
    (hq : ∀ z ∈ K, ‖q z‖ ≤ M) :
    |∫ z in U, inner ℝ (q z) (g z) ∂(volume : Measure Plane)| ≤
      M * (∫ z, ‖g z‖ ∂(volume : Measure Plane)) := by
  let f : Plane → ℝ := fun z => inner ℝ (q z) (g z)
  have hFull : (∫ z, f z ∂(volume : Measure Plane)) =
      ∫ z in U, f z ∂(volume : Measure Plane) := by
    rw [← setIntegral_univ (f := f) (μ := (volume : Measure Plane))]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) ?_
    intro z hz
    have hzero : g z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz.2 (hg.2.2 h))
    change inner ℝ (q z) (g z) = 0
    rw [hzero, inner_zero_right]
  have hInt : Integrable (fun z => ‖g z‖) (volume : Measure Plane) :=
    (hg.1.continuous.integrable_of_hasCompactSupport hg.2.1).norm
  have hPointwise (z : Plane) : ‖f z‖ ≤ M * ‖g z‖ := by
    by_cases hz : z ∈ K
    · have hcs : ‖f z‖ ≤ ‖q z‖ * ‖g z‖ := by
        simpa only [f, Real.norm_eq_abs] using abs_real_inner_le_norm (q z) (g z)
      exact hcs.trans (mul_le_mul_of_nonneg_right (hq z hz) (norm_nonneg _))
    · have hzero : g z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hKg h))
      simp only [f, hzero, inner_zero_right, norm_zero, mul_zero, le_refl]
  change |∫ z in U, f z ∂(volume : Measure Plane)| ≤ _
  rw [← hFull, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hInt.const_mul M) (Filter.Eventually.of_forall hPointwise)

namespace Observation

variable {σ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U K : Set Plane} {u : σ → H} {S : LocalL2 →L[ℝ] H}
  {r : σ → Plane → Fibre} {D : Reading}

theorem estimate (h : Observation U u S r D) (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : Plane → Fibre), TestIn U f → TestIn U g →
      tsupport g ⊆ K → ∀ L : ℝ, 0 ≤ L → (∀ z, ‖f z‖ ≤ L) →
        |inner ℝ (S (bin f)) (S (bin g))| ≤
          C * L * (∫ z, ‖g z‖ ∂(volume : Measure Plane)) := by
  obtain ⟨C, hC, hUniform⟩ := h.uniform K hk hs
  refine ⟨C, hC, ?_⟩
  intro f g hf hg hKg L hL hfBound
  obtain ⟨x, hx, hRead⟩ := h.realize f hf
  rw [← hx, h.test x g hg]
  refine test_integral_le (r x) g hg hKg (C * L) (fun z hz => ?_)
  rw [hRead (hs hz)]
  exact hUniform f L hL hfBound z hz

theorem test_bound (h : Observation U u S r D) (hk : IsCompact K) (hs : K ⊆ U) (x : σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Plane → Fibre, TestIn U g → tsupport g ⊆ K →
      |inner ℝ (u x) (S (bin g))| ≤ C * (∫ z, ‖g z‖ ∂(volume : Measure Plane)) := by
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn ((h.smooth x).continuousOn.mono hs)
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro g hg hKg
  rw [h.test x g hg]
  exact test_integral_le (r x) g hg hKg (max M 0)
    (fun z hz => (hM z hz).trans (le_max_left _ _))

#print axioms estimate
#print axioms test_bound

end Observation
end Knot036.Chart
end
