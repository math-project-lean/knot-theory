import KnotHolonomy.ProofExecution20261113.OriginalOneLinearApproximationDetectsEveryBadPolynomialQuaternionOverlap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
open KnotHolonomy.ProofExecution20261113.OriginalOneLinearApproximationDetectsEveryBadPolynomialQuaternionOverlap

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheNormalizedLinearOverlapNeedsOneUniformParallelLimit

universe u

private theorem annulus (l r : Q) (hu : ‖l‖ ≤ 2 ∧ ‖r‖ ≤ 2)
    (hl : 1 / 2 ≤ ‖l‖ ∧ 1 / 2 ≤ ‖r‖) :
    1 / 4 ≤ ‖r * star l‖ ∧ ‖r * star l‖ ≤ 4 := by
  rw [norm_mul, Quaternion.norm_star]
  constructor
  · calc
      (1 : ℝ) / 4 = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hl.2 hl.1 (by norm_num) (norm_nonneg _)
  · calc
      _ ≤ (2 : ℝ) * 2 := mul_le_mul hu.2 hu.1 (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num

private theorem safe_segment (z p : Q) (hz : 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 4)
    (he : ‖z - p‖ ≤ 1 / 8) :
    1 / 8 ≤ ‖p‖ ∧ ‖p‖ ≤ 5 ∧
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 1 / 8 ≤ ‖p + θ • (z - p)‖ := by
  have hlow : ∀ y : Q, ‖z - y‖ ≤ 1 / 8 → 1 / 8 ≤ ‖y‖ := by
    intro y hy
    have h := norm_add_le (z - y) y
    rw [sub_add_cancel] at h
    linarith only [h, hz.1, hy]
  refine ⟨hlow p he, ?_, ?_⟩
  · have h := norm_sub_le z (z - p)
    rw [sub_sub_cancel] at h
    linarith only [h, hz.2, he]
  · intro θ h0 h1
    apply hlow
    have h : z - (p + θ • (z - p)) = (1 - θ) • (z - p) := by
      rw [sub_add_eq_sub_sub, sub_smul, one_smul]
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h0)).trans he

private theorem no_uniform_limit {X : Type u} (parallelSections : Submodule ℝ (X → Q))
    (F : ℕ → X → Q) (h : ∀ n, ∀ S ∈ parallelSections, ∃ x : X, 1 / 2 ≤ ‖F n x - S x‖)
    (u : ℕ → ℕ) (S : X → Q) (hS : S ∈ parallelSections) :
    ¬ TendstoUniformly (fun k => F (u k)) S atTop := by
  intro hl
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformly_iff.mp hl (1 / 2) (by norm_num)).exists
  obtain ⟨x, hx⟩ := h (u k) S hS
  have hlt := hk x
  rw [dist_comm, dist_eq_norm] at hlt
  exact (not_lt_of_ge hx) hlt

theorem only_the_normalized_linear_overlap_needs_one_uniform_parallel_limit :
    ∀ (X : Type u) (parallelSections : Submodule ℝ (X → Q)) (L R : ℕ → X → Q) (Δ : ℕ → ℝ),
    (∀ n, 0 < Δ n) →
    (∀ n x, ‖L n x‖ ≤ 2 ∧ ‖R n x‖ ≤ 2) →
    (∀ n x, 1 / 2 ≤ ‖L n x‖ ∧ 1 / 2 ≤ ‖R n x‖) →
    Tendsto Δ atTop (𝓝 0) →
    let T := fun n x => R n x * star (L n x)
    let d := fun n => sInf {r : ℝ | 0 ≤ r ∧ ∃ P ∈ parallelSections, ∀ x, ‖T n x - P x‖ ≤ r}
    ∃ P : ℕ → X → Q, (∀ n, P n ∈ parallelSections ∧ ∀ x, ‖T n x - P n x‖ ≤ d n + Real.sqrt (Δ n)) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ (∀ n x, ‖T n x - P n x‖ ^ 2 ≤ C * Δ n) ∧
      ∀ᶠ n in atTop, ∀ x, ‖T n x - P n x‖ ≤ 1 / 8 ∧
        1 / 8 ≤ ‖P n x‖ ∧ ‖P n x‖ ≤ 5 ∧
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          1 / 8 ≤ ‖P n x + θ • (T n x - P n x)‖) ∨
      ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < d (t n)) ∧
        Tendsto (fun n => Δ (t n) / d (t n) ^ 2) atTop (𝓝 0) ∧
        let F := fun n x => (d (t n))⁻¹ • (T (t n) x - P (t n) x)
        (∀ n x, ‖F n x‖ ≤ 2) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖F n x‖ ≤ 1 + ε) ∧
        ∀ u : ℕ → ℕ, StrictMono u → ∀ S ∈ parallelSections,
          ¬ TendstoUniformly (fun k => F (u k)) S atTop) := by
  intro X parallelSections L R Δ hΔ hu hl hlim T d
  obtain ⟨_, _, P, hP, halt⟩ :=
    one_linear_approximation_detects_every_bad_polynomial_quaternion_overlap X parallelSections L R Δ hΔ hu
  refine ⟨P, hP, ?_⟩
  rcases halt with ⟨C, hc, he⟩ | ⟨t, ht, hp, hr, hF, hnear, hsep⟩
  · refine Or.inl ⟨C, hc, he, ?_⟩
    have hzero : Tendsto (fun n => C * Δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim.const_mul C
    have hsmall := hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (1 / 8) ^ 2))
    filter_upwards [hsmall] with n hn
    intro x
    have hsq : ‖T n x - P n x‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := (he n x).trans (le_of_lt hn)
    have herr := le_of_sq_le_sq hsq (by norm_num)
    exact ⟨herr, safe_segment (T n x) (P n x)
      (annulus (L n x) (R n x) (hu n x) (hl n x)) herr⟩
  · exact Or.inr ⟨t, ht, hp, hr, hF, hnear,
      fun u _ S hS => no_uniform_limit parallelSections _ hsep u S hS⟩

private theorem checkedExpected :
  ∀ (X : Type u) (parallelSections : Submodule ℝ (X → Q)) (L R : ℕ → X → Q) (Δ : ℕ → ℝ),
    (∀ n, 0 < Δ n) →
    (∀ n x, ‖L n x‖ ≤ 2 ∧ ‖R n x‖ ≤ 2) →
    (∀ n x, 1 / 2 ≤ ‖L n x‖ ∧ 1 / 2 ≤ ‖R n x‖) →
    Tendsto Δ atTop (𝓝 0) →
    let T := fun n x => R n x * star (L n x)
    let d := fun n => sInf {r : ℝ | 0 ≤ r ∧ ∃ P ∈ parallelSections, ∀ x, ‖T n x - P x‖ ≤ r}
    ∃ P : ℕ → X → Q, (∀ n, P n ∈ parallelSections ∧ ∀ x, ‖T n x - P n x‖ ≤ d n + Real.sqrt (Δ n)) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ (∀ n x, ‖T n x - P n x‖ ^ 2 ≤ C * Δ n) ∧
      ∀ᶠ n in atTop, ∀ x, ‖T n x - P n x‖ ≤ 1 / 8 ∧
        1 / 8 ≤ ‖P n x‖ ∧ ‖P n x‖ ≤ 5 ∧
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          1 / 8 ≤ ‖P n x + θ • (T n x - P n x)‖) ∨
      ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < d (t n)) ∧
        Tendsto (fun n => Δ (t n) / d (t n) ^ 2) atTop (𝓝 0) ∧
        let F := fun n x => (d (t n))⁻¹ • (T (t n) x - P (t n) x)
        (∀ n x, ‖F n x‖ ≤ 2) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖F n x‖ ≤ 1 + ε) ∧
        ∀ u : ℕ → ℕ, StrictMono u → ∀ S ∈ parallelSections,
          ¬ TendstoUniformly (fun k => F (u k)) S atTop) := only_the_normalized_linear_overlap_needs_one_uniform_parallel_limit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheNormalizedLinearOverlapNeedsOneUniformParallelLimit
