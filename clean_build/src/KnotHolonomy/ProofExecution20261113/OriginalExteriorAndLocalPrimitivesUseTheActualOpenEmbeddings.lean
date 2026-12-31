import KnotHolonomy.ProofExecution20261113.OriginalEveryContinuousPlacementOfTheActualExteriorHasTheRequiredPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalOneConstantConnectsTheTwoPhysicalBlowupPrimitives
import KnotHolonomy.ProofExecution20261113.OriginalTheExteriorOverlapIsTheImageOfTheVerySamePhysicalAnnulus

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

open KnotHolonomy.ProofExecution20261113.OriginalEveryContinuousPlacementOfTheActualExteriorHasTheRequiredPrimitive
open KnotHolonomy.ProofExecution20261113.OriginalOneConstantConnectsTheTwoPhysicalBlowupPrimitives
open KnotHolonomy.ProofExecution20261113.OriginalTheExteriorOverlapIsTheImageOfTheVerySamePhysicalAnnulus

namespace KnotHolonomy.ProofExecution20261113.OriginalExteriorAndLocalPrimitivesUseTheActualOpenEmbeddings

universe u


private theorem transport_increments {Z : Type} [TopologicalSpace Z]
    {X : Type} [TopologicalSpace X] (A : Set Z) (f : ↥A → X)
    (hf : _root_.Topology.IsOpenEmbedding f)
    {ι : Type u} (O : ι → Set X) (p : ι → X → ℝ)
    (solve : ∀ g : Z → X, ContinuousOn g A →
      ∃ F : Z → ℝ, ∀ i x, x ∈ A → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x)) :
    ∃ F : X → ℝ, ∀ i x, x ∈ Set.range f → x ∈ O i →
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
    let G : X → ℝ := Function.extend f (fun x => F x.val) (fun _ => 0)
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

theorem exterior_and_local_primitives_use_the_actual_open_embeddings :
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
    ∀ {ι : Type u} (O : ι → Set X) (p : ι → X → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
      (∀ i j x, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
      (∀ k, ∃ F : X → ℝ, ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) ∧
      (∃ F : X → ℝ, ∀ i x, x ∈ W → x ∈ O i →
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

private theorem checkedExpected :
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
    ∀ {ι : Type u} (O : ι → Set X) (p : ι → X → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
      (∀ i j x, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
      (∀ k, ∃ F : X → ℝ, ∀ i x, x ∈ V k → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) ∧
      (∃ F : X → ℝ, ∀ i x, x ∈ W → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x) := exterior_and_local_primitives_use_the_actual_open_embeddings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalExteriorAndLocalPrimitivesUseTheActualOpenEmbeddings
