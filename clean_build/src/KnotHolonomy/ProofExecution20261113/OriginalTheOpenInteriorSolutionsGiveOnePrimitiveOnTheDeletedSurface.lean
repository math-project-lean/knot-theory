import KnotHolonomy.ProofExecution20261113.OriginalTheTwoSeamsRequireOnlyTheInteriorIncrements
import KnotHolonomy.ProofExecution20261113.OriginalOneAmbientIncrementSolutionRestrictsAcrossTheDeletedNormalAxis

noncomputable section
open Set Function Filter Manifold
open scoped Classical _root_.Topology Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
open KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOpenInteriorSolutionsGiveOnePrimitiveOnTheDeletedSurface

universe u v

theorem the_open_interior_solutions_give_one_primitive_on_the_deleted_surface :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := Set.range (ambientInteriorMap d)
    ∀ {κ : Type u} (W : Set (Completion.Ambient d)) (V : κ → Set (Completion.Ambient d)),
    IsOpen W → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ U, x ∈ W ∨ ∃ k, x ∈ V k) →
    W ⊆ U → (∀ k, V k ⊆ U) →
    (∀ k, IsOpen (V k) ∧ IsConnected (W ∩ V k)) →
    ∀ {ι : Type v},
    (∀ (O : ι → Set (Completion.Ambient d)) (p : ι → Completion.Ambient d → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
      (∀ i j x, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
      (∀ k, ∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) ∧
      (∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ W → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x)) →
    ∀ (P : Set (Completion.Ambient d)), IsOpen P →
  (∀ x ∉ P, ∀ U : Set (Completion.Ambient d), IsOpen U → x ∈ U →
    ∃ (W : Set (Completion.Ambient d)) (c : Model 4) (r : ℝ) (φ : Model 4 → Completion.Ambient d),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
      (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
       ContinuousOn φ B ∧ φ '' B = W ∩ P)) →
  ∀ (O : ι → Set (Completion.Ambient d)) (p : ι → ↥P → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : ↥P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : ↥P → ℝ, ∀ i (x : ↥P), x.val ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  intro K d U κ W V hw hp hcov hWU hVU hv ι hlocal P hP haxis
  refine OriginalOneAmbientIncrementSolutionRestrictsAcrossTheDeletedNormalAxis.one_ambient_increment_solution_restricts_across_the_deleted_normal_axis
    (ι := ι) P hP haxis ?_
  intro O p ho hc hd
  obtain ⟨hg, hf⟩ := hlocal O p ho hc hd
  exact OriginalTheTwoSeamsRequireOnlyTheInteriorIncrements.the_two_seams_require_only_the_interior_increments
    d O p ho hc hd W V hw hp hcov hWU hVU
    (fun k => ⟨(hv k).1, (hv k).2, hg k⟩) hf

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := Set.range (ambientInteriorMap d)
    ∀ {κ : Type u} (W : Set (Completion.Ambient d)) (V : κ → Set (Completion.Ambient d)),
    IsOpen W → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ U, x ∈ W ∨ ∃ k, x ∈ V k) →
    W ⊆ U → (∀ k, V k ⊆ U) →
    (∀ k, IsOpen (V k) ∧ IsConnected (W ∩ V k)) →
    ∀ {ι : Type v},
    (∀ (O : ι → Set (Completion.Ambient d)) (p : ι → Completion.Ambient d → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
      (∀ i j x, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
      (∀ k, ∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) ∧
      (∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ W → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x)) →
    ∀ (P : Set (Completion.Ambient d)), IsOpen P →
  (∀ x ∉ P, ∀ U : Set (Completion.Ambient d), IsOpen U → x ∈ U →
    ∃ (W : Set (Completion.Ambient d)) (c : Model 4) (r : ℝ) (φ : Model 4 → Completion.Ambient d),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
      (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
       ContinuousOn φ B ∧ φ '' B = W ∩ P)) →
  ∀ (O : ι → Set (Completion.Ambient d)) (p : ι → ↥P → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : ↥P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : ↥P → ℝ, ∀ i (x : ↥P), x.val ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := the_open_interior_solutions_give_one_primitive_on_the_deleted_surface.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTheOpenInteriorSolutionsGiveOnePrimitiveOnTheDeletedSurface
