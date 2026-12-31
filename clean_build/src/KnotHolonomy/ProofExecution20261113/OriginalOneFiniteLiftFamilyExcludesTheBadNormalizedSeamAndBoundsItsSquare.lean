import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSliceClosesTheNormalizedAlmostParallelAlternative
import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheNormalizedLinearOverlapNeedsOneUniformParallelLimit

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
local notation "E4" => EuclideanSpace ℝ (Fin 4)
open KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSliceClosesTheNormalizedAlmostParallelAlternative
open KnotHolonomy.ProofExecution20261113.OriginalOnlyTheNormalizedLinearOverlapNeedsOneUniformParallelLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFiniteLiftFamilyExcludesTheBadNormalizedSeamAndBoundsItsSquare

universe u

theorem one_finite_lift_family_excludes_the_bad_normalized_seam_and_bounds_its_square :
    ∀ (X : Type u) (parallelSections : Submodule ℝ (X → Q)) (L R : ℕ → X → Q) (Δ : ℕ → ℝ),
    (∀ n, 0 < Δ n) →
    (∀ n x, ‖L n x‖ ≤ 2 ∧ ‖R n x‖ ≤ 2) →
    (∀ n x, 1 / 2 ≤ ‖L n x‖ ∧ 1 / 2 ≤ ‖R n x‖) →
    Tendsto Δ atTop (𝓝 0) →
    let T := fun n x => R n x * star (L n x)
    let d := fun n => sInf {r : ℝ | 0 ≤ r ∧ ∃ P ∈ parallelSections, ∀ x, ‖T n x - P x‖ ≤ r}
    (∀ t : ℕ → ℕ, StrictMono t → (∀ n, 0 < d (t n)) →
      Tendsto (fun n => Δ (t n) / d (t n) ^ 2) atTop (𝓝 0) →
      ∃ u' : ℕ → ℕ, StrictMono u' ∧
      ∃ (ι : Type u) (_fin : Fintype ι) (U : ι → Set E4) (c : ι → E4) (D K : ι → ℝ)
        (B : ι → Fin 4 → E4 → Q),
      (∀ i, Convex ℝ (U i) ∧ IsOpen (U i) ∧ c i ∈ U i ∧ 0 ≤ D i ∧
        (∀ x ∈ U i, ‖x - c i‖ ≤ D i) ∧ 0 ≤ K i ∧
        (∀ j, ContinuousOn (B i j) (U i)) ∧
        ∀ j x, x ∈ U i → (B i j x).re = 0 ∧ ‖B i j x‖ ≤ K i) ∧
      let Rcov := fun i j (f : E4 → Q) (x : E4) =>
        fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
      ∃ (V : ι → Set E4) (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
      (∀ i, V i ⊆ U i ∧ U i ⊆ closure (V i)) ∧
      (∀ x : X, ∃ i, ∃ z ∈ V i, π i z = x) ∧
      let parallelLift := fun (p : X → Q) => ∃ W : ι → E4 → Q,
        ∀ i, ContDiffOn ℝ 1 (W i) (U i) ∧
          (∀ j x, x ∈ U i → Rcov i j (W i) x = 0) ∧
          (∀ x ∈ V i, W i x = A i x (p (π i x)))
      (∀ p, p ∈ parallelSections ↔ parallelLift p) ∧
      ∃ (Y : ι → ℕ → E4 → Q) (a : ι → ℕ → ℝ) (δ : ℕ → ℝ),
      Tendsto δ atTop (𝓝 0) ∧ (∀ n, δ n ≤ 1) ∧
      (∀ n i z, z ∈ V i → ‖(d (t (u' n)))⁻¹ • (Y i n z - A i z (T (t (u' n)) (π i z)))‖ ≤ δ n) ∧
      (∀ i, (∀ n, 0 ≤ a i n) ∧ Tendsto (a i) atTop (𝓝 0) ∧
        ∀ n x, x ∈ U i → DifferentiableAt ℝ (Y i n) x ∧
          ∀ j, ‖(d (t (u' n)))⁻¹ • Rcov i j (Y i n) x‖ ≤ a i n)) →
    ∃ P : ℕ → X → Q, (∀ n, P n ∈ parallelSections ∧ ∀ x, ‖T n x - P n x‖ ≤ d n + Real.sqrt (Δ n)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ (∀ n x, ‖T n x - P n x‖ ^ 2 ≤ C * Δ n) ∧
      ∀ᶠ n in atTop, ∀ x, ‖T n x - P n x‖ ≤ 1 / 8 ∧
        1 / 8 ≤ ‖P n x‖ ∧ ‖P n x‖ ≤ 5 ∧
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          1 / 8 ≤ ‖P n x + θ • (T n x - P n x)‖) := by
  intro X parallelSections L R Δ hΔ hu hl hlim T d hcover
  obtain ⟨P, hP, halt⟩ :=
    only_the_normalized_linear_overlap_needs_one_uniform_parallel_limit
      X parallelSections L R Δ hΔ hu hl hlim
  refine ⟨P, hP, ?_⟩
  rcases halt with hgood | ⟨t, ht, hd, hratio, hbound, _, hbad⟩
  · exact hgood
  obtain ⟨v, hv, ι, hfin, U, c, D, K, B, hw, V, π, A, hV, hπ, hpar,
      Y, a, δ, hδ, hsmall, herror, hjet⟩ := hcover t ht hd hratio
  let _ : Fintype ι := hfin
  have hp : ∀ n, P (t (v n)) ∈ parallelSections := fun n => (hP (t (v n))).1
  obtain ⟨w, s, hw', hs, hconv⟩ :=
    one_physical_slice_closes_the_normalized_almost_parallel_alternative
      ι U c D K B hw X V π A hV hπ parallelSections hpar
      (fun n => T (t (v n))) (fun n => P (t (v n))) (fun n => d (t (v n)))
      hp (fun n => hd (v n)) (fun n => hbound (v n))
      Y a δ hδ hsmall herror hjet
  exact (hbad (v ∘ w) (hv.comp hw') s hs hconv).elim

private theorem checkedExpected :
  ∀ (X : Type u) (parallelSections : Submodule ℝ (X → Q)) (L R : ℕ → X → Q) (Δ : ℕ → ℝ),
    (∀ n, 0 < Δ n) →
    (∀ n x, ‖L n x‖ ≤ 2 ∧ ‖R n x‖ ≤ 2) →
    (∀ n x, 1 / 2 ≤ ‖L n x‖ ∧ 1 / 2 ≤ ‖R n x‖) →
    Tendsto Δ atTop (𝓝 0) →
    let T := fun n x => R n x * star (L n x)
    let d := fun n => sInf {r : ℝ | 0 ≤ r ∧ ∃ P ∈ parallelSections, ∀ x, ‖T n x - P x‖ ≤ r}
    (∀ t : ℕ → ℕ, StrictMono t → (∀ n, 0 < d (t n)) →
      Tendsto (fun n => Δ (t n) / d (t n) ^ 2) atTop (𝓝 0) →
      ∃ u' : ℕ → ℕ, StrictMono u' ∧
      ∃ (ι : Type u) (_fin : Fintype ι) (U : ι → Set E4) (c : ι → E4) (D K : ι → ℝ)
        (B : ι → Fin 4 → E4 → Q),
      (∀ i, Convex ℝ (U i) ∧ IsOpen (U i) ∧ c i ∈ U i ∧ 0 ≤ D i ∧
        (∀ x ∈ U i, ‖x - c i‖ ≤ D i) ∧ 0 ≤ K i ∧
        (∀ j, ContinuousOn (B i j) (U i)) ∧
        ∀ j x, x ∈ U i → (B i j x).re = 0 ∧ ‖B i j x‖ ≤ K i) ∧
      let Rcov := fun i j (f : E4 → Q) (x : E4) =>
        fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
      ∃ (V : ι → Set E4) (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
      (∀ i, V i ⊆ U i ∧ U i ⊆ closure (V i)) ∧
      (∀ x : X, ∃ i, ∃ z ∈ V i, π i z = x) ∧
      let parallelLift := fun (p : X → Q) => ∃ W : ι → E4 → Q,
        ∀ i, ContDiffOn ℝ 1 (W i) (U i) ∧
          (∀ j x, x ∈ U i → Rcov i j (W i) x = 0) ∧
          (∀ x ∈ V i, W i x = A i x (p (π i x)))
      (∀ p, p ∈ parallelSections ↔ parallelLift p) ∧
      ∃ (Y : ι → ℕ → E4 → Q) (a : ι → ℕ → ℝ) (δ : ℕ → ℝ),
      Tendsto δ atTop (𝓝 0) ∧ (∀ n, δ n ≤ 1) ∧
      (∀ n i z, z ∈ V i → ‖(d (t (u' n)))⁻¹ • (Y i n z - A i z (T (t (u' n)) (π i z)))‖ ≤ δ n) ∧
      (∀ i, (∀ n, 0 ≤ a i n) ∧ Tendsto (a i) atTop (𝓝 0) ∧
        ∀ n x, x ∈ U i → DifferentiableAt ℝ (Y i n) x ∧
          ∀ j, ‖(d (t (u' n)))⁻¹ • Rcov i j (Y i n) x‖ ≤ a i n)) →
    ∃ P : ℕ → X → Q, (∀ n, P n ∈ parallelSections ∧ ∀ x, ‖T n x - P n x‖ ≤ d n + Real.sqrt (Δ n)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ (∀ n x, ‖T n x - P n x‖ ^ 2 ≤ C * Δ n) ∧
      ∀ᶠ n in atTop, ∀ x, ‖T n x - P n x‖ ≤ 1 / 8 ∧
        1 / 8 ≤ ‖P n x‖ ∧ ‖P n x‖ ≤ 5 ∧
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          1 / 8 ≤ ‖P n x + θ • (T n x - P n x)‖) := one_finite_lift_family_excludes_the_bad_normalized_seam_and_bounds_its_square.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFiniteLiftFamilyExcludesTheBadNormalizedSeamAndBoundsItsSquare
