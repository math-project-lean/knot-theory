import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSeamsCarryTheSameComplexColumnIncrements
import KnotHolonomy.ProofExecution20261113.OriginalComplexColumnIncrementsExtendAcrossOneDeletedAxis
import KnotHolonomy.ProofExecution20261113.OriginalTheExteriorOverlapIsTheImageOfTheVerySamePhysicalAnnulus
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalTheActualComplementUsesTheUnbranchedAxisChartBasis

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

open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSeamsCarryTheSameComplexColumnIncrements
open KnotHolonomy.ProofExecution20261113.OriginalTheExteriorOverlapIsTheImageOfTheVerySamePhysicalAnnulus
open private difference_constant_on_overlap one_ambient_increment_solution_restricts_across_the_deleted_normal_axis from KnotHolonomy.ProofExecution20261113.OriginalComplexColumnIncrementsExtendAcrossOneDeletedAxis
open private one_constant_connects_the_two_physical_blowup_primitives the_actual_seam_increment_solutions_use_the_same_interior_overlap from KnotHolonomy.ProofExecution20261113.OriginalThePhysicalSeamsCarryTheSameComplexColumnIncrements
open private actual_axis_basis from KnotHolonomy.ProofExecution20261113.OriginalTheActualComplementUsesTheUnbranchedAxisChartBasis

namespace KnotHolonomy.ProofExecution20261113.OriginalUnbranchedAxisChartsGlueComplexColumnIncrements

universe u v

private theorem patch_many.{w}
    {X : Type u} [TopologicalSpace X] {ι : Type v} {κ : Type w}
    (O : ι → Set X) (p : ι → X → (Additive (Units ℂ))) (U : Set X) (V : κ → Set X) (D : Set X) :
    (∀ x ∈ D, ∃ i, x ∈ O i) →
    IsOpen U → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ D, x ∈ U ∨ ∃ k, x ∈ V k) →
    U ⊆ D → (∀ k, V k ⊆ D) →
    (∀ k, IsOpen (V k) ∧ IsConnected (U ∩ V k) ∧
      ∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
    (∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ U → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
    ∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ D → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  rintro hc hu hp hcov hUD _hVD hv ⟨f, hf⟩
  choose g hg using fun k => (hv k).2.2
  have hshift : ∀ k, ∃ c : (Additive (Units ℂ)), ∀ x ∈ U ∩ V k, f x = g k x + c := by
    intro k
    apply difference_constant_on_overlap (U ∩ V k) (hv k).2.1 (g k) f
    intro x hx
    obtain ⟨i, hi⟩ := hc x (hUD hx.1)
    filter_upwards [hf i x hx.1 hi, hg k i x hx.2 hi] with y hy hz
    exact hy.trans hz.symm
  choose c hcg using hshift
  let F : X → (Additive (Units ℂ)) := fun x =>
    if h : ∃ k, x ∈ V k then g h.choose x + c h.choose else f x
  have hFU : ∀ x ∈ U, F x = f x := by
    intro x hx
    dsimp only [F]
    split
    · rename_i h
      exact (hcg h.choose x ⟨hx, h.choose_spec⟩).symm
    · rfl
  have hFV : ∀ k, ∀ x ∈ V k, F x = g k x + c k := by
    intro k x hx
    have h : ∃ j, x ∈ V j := ⟨k, hx⟩
    have heq : h.choose = k := by
      by_contra hn
      exact Set.disjoint_left.mp (hp hn) h.choose_spec hx
    dsimp only [F]
    rw [dite_eq_left h, heq]
  refine ⟨F, ?_⟩
  intro i x hx hi
  rcases hcov x hx with h | ⟨k, h⟩
  · filter_upwards [hu.mem_nhds h, hf i x h hi] with y hy he
    rw [hFU y hy, hFU x h]
    exact he
  · filter_upwards [(hv k).1.mem_nhds h, hg k i x h hi] with y hy he
    rw [hFV k y hy, hFV k x h, ← he]
    abel

private theorem the_two_seams_require_only_the_interior_increments :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := Set.range (ambientInteriorMap d)
    ∀ {ι : Type u} (O : ι → Set (Completion.Ambient d))
      (p : ι → Completion.Ambient d → (Additive (Units ℂ))),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∀ {κ : Type v} (W : Set (Completion.Ambient d)) (V : κ → Set (Completion.Ambient d)),
    IsOpen W → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ U, x ∈ W ∨ ∃ k, x ∈ V k) →
    W ⊆ U → (∀ k, V k ⊆ U) →
    (∀ k, IsOpen (V k) ∧ IsConnected (W ∩ V k) ∧
      ∃ F : Completion.Ambient d → (Additive (Units ℂ)), ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
    (∃ F : Completion.Ambient d → (Additive (Units ℂ)), ∀ i x, x ∈ W → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) →
    ∃ F : Completion.Ambient d → (Additive (Units ℂ)), ∀ i x, x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  intro K d U ι O p ho hc hd κ W V hw hp hcov hWU hVU hv hf
  have hinterior := patch_many O p W V U (fun x _ => hc x) hw hp hcov hWU hVU hv hf
  obtain ⟨hu, hp', hcov', hs⟩ :=
    the_actual_seam_increment_solutions_use_the_same_interior_overlap
      d O p ho hc hd
  let seams : Bool → Set (Completion.Ambient d) := fun b =>
    Set.range (if b then Completion.outerSeam d else Completion.innerSeam d)
  obtain ⟨F, hF⟩ := patch_many O p U seams Set.univ (fun x _ => hc x) hu hp'
    (fun x _ => hcov' x) (Set.subset_univ _) (fun _ => Set.subset_univ _) hs hinterior
  exact ⟨F, fun i x hi => hF i x (Set.mem_univ x) hi⟩

private theorem the_open_interior_solutions_give_one_primitive_on_the_deleted_surface :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := Set.range (ambientInteriorMap d)
    ∀ {κ : Type u} (W : Set (Completion.Ambient d)) (V : κ → Set (Completion.Ambient d)),
    IsOpen W → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ U, x ∈ W ∨ ∃ k, x ∈ V k) →
    W ⊆ U → (∀ k, V k ⊆ U) →
    (∀ k, IsOpen (V k) ∧ IsConnected (W ∩ V k)) →
    ∀ {ι : Type v},
    (∀ (O : ι → Set (Completion.Ambient d)) (p : ι → Completion.Ambient d → (Additive (Units ℂ))),
      (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
      (∀ i j x, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
      (∀ k, ∃ F : Completion.Ambient d → (Additive (Units ℂ)), ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) ∧
      (∃ F : Completion.Ambient d → (Additive (Units ℂ)), ∀ i x, x ∈ W → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x)) →
    ∀ (P : Set (Completion.Ambient d)), IsOpen P →
  (∀ x ∉ P, ∀ U : Set (Completion.Ambient d), IsOpen U → x ∈ U →
    ∃ (W : Set (Completion.Ambient d)) (c : Model 4) (r : ℝ) (φ : Model 4 → Completion.Ambient d),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
      (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
       ContinuousOn φ B ∧ φ '' B = W ∩ P)) →
  ∀ (O : ι → Set (Completion.Ambient d)) (p : ι → ↥P → (Additive (Units ℂ))),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : ↥P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : ↥P → (Additive (Units ℂ)), ∀ i (x : ↥P), x.val ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  intro K d U κ W V hw hp hcov hWU hVU hv ι hlocal P hP haxis
  refine one_ambient_increment_solution_restricts_across_the_deleted_normal_axis
    (ι := ι) P hP haxis ?_
  intro O p ho hc hd
  obtain ⟨hg, hf⟩ := hlocal O p ho hc hd
  exact the_two_seams_require_only_the_interior_increments
    d O p ho hc hd W V hw hp hcov hWU hVU
    (fun k => ⟨(hv k).1, (hv k).2, hg k⟩) hf

private theorem transport_increments {Z : Type} [TopologicalSpace Z]
    {X : Type} [TopologicalSpace X] (A : Set Z) (f : ↥A → X)
    (hf : _root_.Topology.IsOpenEmbedding f)
    {ι : Type u} (O : ι → Set X) (p : ι → X → (Additive (Units ℂ)))
    (solve : ∀ g : Z → X, ContinuousOn g A →
      ∃ F : Z → (Additive (Units ℂ)), ∀ i x, x ∈ A → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x)) :
    ∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ Set.range f → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  by_cases ha : A.Nonempty
  · obtain ⟨a, ha⟩ := ha
    let g : Z → X := Function.extend (@Subtype.val Z A) f (fun _ => f ⟨a, ha⟩)
    have hg : ∀ x : ↥A, g x.val = f x := fun x =>
      Subtype.val_injective.extend_apply f (fun _ => f ⟨a, ha⟩) x
    have hcont : ContinuousOn g A := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun x : ↥A => g x.val)
      rw [show (fun x : ↥A => g x.val) = f from funext hg]
      exact hf.continuous
    obtain ⟨F, hF⟩ := solve g hcont
    let G : X → (Additive (Units ℂ)) := Function.extend f (fun x => F x.val) (fun _ => 0)
    have hG : ∀ x : ↥A, G (f x) = F x.val := fun x =>
      hf.injective.extend_apply (fun z => F z.val) (fun _ => 0) x
    refine ⟨G, ?_⟩
    rintro i _ ⟨x, rfl⟩ hx
    have hx' : g x.val ∈ O i := by rw [hg x]; exact hx
    have ht : Tendsto (@Subtype.val Z A) (𝓝 x) (𝓝 x.val) :=
      continuous_subtype_val.continuousAt
    have he : ∀ᶠ y in 𝓝 x, F y.val - F x.val = p i (g y.val) - p i (g x.val) :=
      ht.eventually (hF i x.val x.property hx')
    rw [← hf.map_nhds_eq x, Filter.eventually_map]
    filter_upwards [he] with y hy
    rw [hG y, hG x, ← hg y, ← hg x]
    exact hy
  · refine ⟨fun _ => 0, ?_⟩
    rintro i _ ⟨x, rfl⟩ _
    exact (ha ⟨x.val, x.property⟩).elim

private theorem exterior_and_local_primitives_use_the_actual_open_embeddings :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let X := Completion.Ambient d
    let U := Set.range (CompletionAmbientSmoothAtlas.ambientInteriorMap d)
    let A := interior (PuncturedSpace d) \ ⋃ y : ActualDoublePoint d, gluingInnerClosed d y
    let gi : ↥A → X := fun x => Completion.ambientCore d
      (globalExteriorInclusion d ⟨⟨x.val, interior_subset x.property.1⟩, x.property.2⟩)
    let gj : (y : ActualDoublePoint d) → globalLocalOpen d y → X :=
      fun y z => Completion.ambientCore d (globalLocalSiteInclusion d y z)
    let W := Set.range gi
    let V := fun y => Set.range (gj y)
    IsOpen W ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    (∀ x ∈ U, x ∈ W ∨ ∃ k, x ∈ V k) ∧ W ⊆ U ∧ (∀ k, V k ⊆ U) ∧
    (∀ k, IsOpen (V k) ∧ IsConnected (W ∩ V k)) ∧
    ∀ {ι : Type u} (O : ι → Set X) (p : ι → X → (Additive (Units ℂ))),
      (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
      (∀ i j x, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
      (∀ k, ∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) ∧
      (∃ F : X → (Additive (Units ℂ)), ∀ i x, x ∈ W → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) := by
  intro K d X U A gi gj W V
  obtain ⟨_, hi, hj, hp, hc, hw, hv, hconn⟩ :=
    the_exterior_overlap_is_the_image_of_the_very_same_physical_annulus d
  refine ⟨hi.isOpen_range, hp, hc, hw, hv, fun k => ⟨(hj k).isOpen_range, hconn k⟩, ?_⟩
  intro ι O p ho hcov hd
  constructor
  · intro k
    let b := (disjointDoublePointSites d k).radius
    have hb : 0 < b := by
      obtain ⟨h, hl, hh⟩ := gluing_radii_order d k
      exact h.trans (hl.trans hh)
    refine transport_increments {z : LocalBlowup | ‖realBlowdown z‖ < b}
      (gj k) (hj k) O p ?_
    intro g hg
    exact one_constant_connects_the_two_physical_blowup_primitives
      b hb g hg O p ho (fun x _ => hcov (g x)) hd
  · refine transport_increments A gi hi O p ?_
    intro g hg
    obtain ⟨F, hF, _⟩ :=
      every_continuous_placement_of_the_actual_exterior_has_the_required_primitive
        d g hg O p ho (fun x _ => hcov (g x)) hd
    exact ⟨F, hF⟩

private theorem physical_primitives_need_only_the_local_axis_charts :
  ∀ {K : Representative} (d : ImmersedDisk K),
    ∀ {ι : Type u},
    ∀ (P : Set (Completion.Ambient d)), IsOpen P →
  (∀ x ∉ P, ∀ U : Set (Completion.Ambient d), IsOpen U → x ∈ U →
    ∃ (W : Set (Completion.Ambient d)) (c : Model 4) (r : ℝ) (φ : Model 4 → Completion.Ambient d),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
      (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
       ContinuousOn φ B ∧ φ '' B = W ∩ P)) →
  ∀ (O : ι → Set (Completion.Ambient d)) (p : ι → ↥P → (Additive (Units ℂ))),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : ↥P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : ↥P → (Additive (Units ℂ)), ∀ i (x : ↥P), x.val ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  intro K d ι P hP haxis
  obtain ⟨hw, hp, hc, hwu, hvu, hv, hlocal⟩ :=
    exterior_and_local_primitives_use_the_actual_open_embeddings.{u} d
  exact the_open_interior_solutions_give_one_primitive_on_the_deleted_surface
    d _ _ hw hp hc hwu hvu hv (ι := ι) (hlocal (ι := ι)) P hP haxis

theorem the_actual_complement_uses_the_unbranched_axis_chart_basis :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    ∀ {ι : Type v} (O : ι → Set (Completion.Ambient disk)) (p : ι → P → (Additive (Units ℂ))),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : P → (Additive (Units ℂ)), ∀ i (x : P), x.val ∈ O i →
      ∃ b : (Additive (Units ℂ)), ∀ᶠ y in 𝓝 x, F y = p i y + b := by
  intro K disk ν omega S G P ι O p ho hc hdiff
  obtain ⟨F, hF⟩ := physical_primitives_need_only_the_local_axis_charts.{v}
    disk (ι := ι) G.complementOpen G.complementOpen.isOpen
    (actual_axis_basis S) O p ho hc hdiff
  refine ⟨F, ?_⟩
  intro i x hx
  refine ⟨F x - p i x, ?_⟩
  filter_upwards [hF i x hx] with y hy
  calc
    F y = (p i y - p i x) + F x := sub_eq_iff_eq_add.mp hy
    _ = p i y + (F x - p i x) := by abel

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    ∀ {ι : Type v} (O : ι → Set (Completion.Ambient disk)) (p : ι → P → (Additive (Units ℂ))),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j (x : P), x.val ∈ O i → x.val ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ F : P → (Additive (Units ℂ)), ∀ i (x : P), x.val ∈ O i →
      ∃ b : (Additive (Units ℂ)), ∀ᶠ y in 𝓝 x, F y = p i y + b := the_actual_complement_uses_the_unbranched_axis_chart_basis.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalUnbranchedAxisChartsGlueComplexColumnIncrements
