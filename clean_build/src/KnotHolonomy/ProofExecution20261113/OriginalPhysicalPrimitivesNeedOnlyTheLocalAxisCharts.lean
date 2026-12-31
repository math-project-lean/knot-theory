import KnotHolonomy.ProofExecution20261113.OriginalExteriorAndLocalPrimitivesUseTheActualOpenEmbeddings
import KnotHolonomy.ProofExecution20261113.OriginalTheOpenInteriorSolutionsGiveOnePrimitiveOnTheDeletedSurface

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
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

set_option backward.isDefEq.respectTransparency false

open KnotHolonomy.ProofExecution20261113.OriginalExteriorAndLocalPrimitivesUseTheActualOpenEmbeddings
open KnotHolonomy.ProofExecution20261113.OriginalTheOpenInteriorSolutionsGiveOnePrimitiveOnTheDeletedSurface

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalPrimitivesNeedOnlyTheLocalAxisCharts

universe u

theorem physical_primitives_need_only_the_local_axis_charts :
  ∀ {K : Representative} (d : ImmersedDisk K),
    ∀ {ι : Type u},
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
  intro K d ι P hP haxis
  obtain ⟨hw, hp, hc, hwu, hvu, hv, hlocal⟩ :=
    exterior_and_local_primitives_use_the_actual_open_embeddings.{u} d
  exact the_open_interior_solutions_give_one_primitive_on_the_deleted_surface
    d _ _ hw hp hc hwu hvu hv (ι := ι) (hlocal (ι := ι)) P hP haxis

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    ∀ {ι : Type u},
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
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := physical_primitives_need_only_the_local_axis_charts.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalPrimitivesNeedOnlyTheLocalAxisCharts
