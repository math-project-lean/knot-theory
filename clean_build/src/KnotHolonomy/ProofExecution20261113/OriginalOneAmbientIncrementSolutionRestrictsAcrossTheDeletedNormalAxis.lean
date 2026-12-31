import KnotHolonomy.ProofExecution20261113.OriginalOffAxisDifferencesExtendToOneAmbientIncrementFamily

noncomputable section
open Set Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAmbientIncrementSolutionRestrictsAcrossTheDeletedNormalAxis

universe u v

theorem one_ambient_increment_solution_restricts_across_the_deleted_normal_axis :
∀ {X : Type u} [TopologicalSpace X] {ι : Type v} (P : Set X), IsOpen P →
  (∀ x ∉ P, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ (W : Set X) (c : Model 4) (r : ℝ) (φ : Model 4 → X),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
      (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
       ContinuousOn φ B ∧ φ '' B = W ∩ P)) →
  (∀ (O : ι → Set X) (p : ι → X → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : X → ℝ, ∀ i x, x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
  ∀ (O : ι → Set X) (p : ι → ↥P → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : ↥P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : ↥P → ℝ, ∀ i (x : ↥P), x.val ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  intro X _inst ι P hP haxis hGlue O p ho hcover hloc
  classical
  let g : ι → X → ℝ := fun i x => if hx : x ∈ P then p i ⟨x, hx⟩ else 0
  have hg (i : ι) (x : ↥P) : g i x.val = p i x := by
    simp only [g, dite_eq_left x.property]
  have hdiff : ∀ i j x, x ∈ P → x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, g i y - g j y = g i x - g j x := by
    intro i j x hx hi hj
    let z : ↥P := ⟨x, hx⟩
    obtain ⟨U, hu, hsub⟩ := (mem_nhds_subtype P z
      {w | p i w - p j w = p i z - p j z}).mp (hloc i j z hi hj)
    change U ∈ 𝓝 x at hu
    filter_upwards [hu, hP.mem_nhds hx] with y hy hyp
    let w : ↥P := ⟨y, hyp⟩
    change g i w.val - g j w.val = g i z.val - g j z.val
    rw [hg i w, hg j w, hg i z, hg j z]
    exact @hsub w hy
  obtain ⟨q, hq, hlocal⟩ :=
    OriginalOffAxisDifferencesExtendToOneAmbientIncrementFamily.off_axis_differences_extend_to_one_ambient_increment_family
      P hP haxis O g ho hcover hdiff
  obtain ⟨F, hF⟩ := hGlue O q ho hcover hlocal
  have same (i : ι) (x : ↥P) : q i x.val = p i x :=
    (hq i x.property).trans (hg i x)
  refine ⟨fun x => F x.val, ?_⟩
  intro i x hx
  have h : ∀ᶠ y in 𝓝 x, F y.val - F x.val = q i y.val - q i x.val :=
    (continuous_subtype_val.tendsto x).eventually (hF i x.val hx)
  filter_upwards [h] with y hy
  rw [same i y, same i x] at hy
  exact hy

private theorem checkedExpected :
  ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} (P : Set X), IsOpen P →
  (∀ x ∉ P, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ (W : Set X) (c : Model 4) (r : ℝ) (φ : Model 4 → X),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
      (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
       ContinuousOn φ B ∧ φ '' B = W ∩ P)) →
  (∀ (O : ι → Set X) (p : ι → X → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : X → ℝ, ∀ i x, x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
  ∀ (O : ι → Set X) (p : ι → ↥P → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : ↥P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : ↥P → ℝ, ∀ i (x : ↥P), x.val ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := one_ambient_increment_solution_restricts_across_the_deleted_normal_axis.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneAmbientIncrementSolutionRestrictsAcrossTheDeletedNormalAxis
