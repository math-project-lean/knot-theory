import KnotHolonomy.ProofExecution20261113.OriginalTheTwoSeamsMeetTheInteriorExactlyAtNegativeTime
import KnotHolonomy.ProofExecution20261113.OriginalSimplyConnectedCoverGluesTheLocalPrimitivesWithExactConstants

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSeamIncrementSolutionsUseTheSameInteriorOverlap

universe u

private theorem glue_on_embedded_domain
    {X : Type} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] {ι : Type u}
    (s : Y → X) (he : _root_.Topology.IsOpenEmbedding s)
    (hs : IsSimplyConnected (range s))
    (O : ι → Set X) (p : ι → X → ℝ)
    (ho : ∀ i, IsOpen (O i)) (hc : ∀ x, ∃ i, x ∈ O i)
    (hd : ∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) :
    ∃ F : X → ℝ, ∀ i x, x ∈ range s → x ∈ O i →
      ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  let _ : SimplyConnectedSpace (range s) := hs.simplyConnectedSpace
  let _ : SimplyConnectedSpace Y :=
    he.toIsEmbedding.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  let W := fun i => s ⁻¹' O i
  let q : ι → Y → ℝ := fun i z => p i (s z)
  have hw : ∀ i, IsOpen (W i) := fun i => (ho i).preimage he.continuous
  have hcov : ∀ z, ∃ i, z ∈ W i := fun z => hc (s z)
  have hdiff : ∀ i j z, z ∈ W i → z ∈ W j →
      ∀ᶠ t in 𝓝 z, q i t - q j t = q i z - q j z := by
    intro i j z hi hj
    have ht : Tendsto s (𝓝 z) (𝓝 (s z)) := he.continuous.continuousAt
    exact ht.eventually (hd i j (s z) hi hj)
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨G, ⟨_, hG⟩, _⟩ :=
    OriginalSimplyConnectedCoverGluesTheLocalPrimitivesWithExactConstants.the_local_primitives_glue_uniquely_on_the_actual_simply_connected_cover
      Y ι ℝ W q hw hcov hdiff z₀ 0
  let F := Function.extend s G (fun _ => 0)
  have hF : ∀ z, F (s z) = G z := fun z => he.injective.extend_apply G (fun _ => 0) z
  refine ⟨F, ?_⟩
  rintro i x ⟨z, rfl⟩ hi
  rw [← he.map_nhds_eq z, eventually_map]
  filter_upwards [hG i z hi] with t ht
  change F (s t) - F (s z) = q i t - q i z
  rw [hF t, hF z]
  exact ht

theorem the_actual_seam_increment_solutions_use_the_same_interior_overlap :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let H := UnitS3 × Completion.SeamTime d
    let s : Bool → H → Completion.Ambient d :=
      fun b => if b then Completion.outerSeam d else Completion.innerSeam d
    let U := Set.range (ambientInteriorMap d)
    let V : Bool → Set (Completion.Ambient d) := fun b => Set.range (s b)
    ∀ {ι : Type u} (O : ι → Set (Completion.Ambient d))
      (p : ι → Completion.Ambient d → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    IsOpen U ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    (∀ x, x ∈ U ∨ ∃ b, x ∈ V b) ∧
    ∀ b, IsOpen (V b) ∧ IsConnected (U ∩ V b) ∧
      ∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ V b → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := by
  intro K d H s U V ι O p ho hc hd
  obtain ⟨hu, hpair, hcover, hseams⟩ :=
    OriginalTheTwoSeamsMeetTheInteriorExactlyAtNegativeTime.the_two_seams_meet_the_interior_exactly_at_negative_time d
  refine ⟨hu, hpair, hcover, ?_⟩
  intro b
  obtain ⟨he, hv, hs, _, hconn⟩ := hseams b
  let _ : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : LocallyPathConnectedSpace UnitS3 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) UnitS3
  let _ : LocallyPathConnectedSpace (Completion.SeamTime d) :=
    (Completion.seamTimeOpen d).isOpen.locallyPathConnectedSpace
  exact ⟨hv, hconn, glue_on_embedded_domain (s b) he hs O p ho hc hd⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let H := UnitS3 × Completion.SeamTime d
    let s : Bool → H → Completion.Ambient d :=
      fun b => if b then Completion.outerSeam d else Completion.innerSeam d
    let U := Set.range (ambientInteriorMap d)
    let V : Bool → Set (Completion.Ambient d) := fun b => Set.range (s b)
    ∀ {ι : Type u} (O : ι → Set (Completion.Ambient d))
      (p : ι → Completion.Ambient d → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    IsOpen U ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    (∀ x, x ∈ U ∨ ∃ b, x ∈ V b) ∧
    ∀ b, IsOpen (V b) ∧ IsConnected (U ∩ V b) ∧
      ∃ F : Completion.Ambient d → ℝ, ∀ i x, x ∈ V b → x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i y - p i x := the_actual_seam_increment_solutions_use_the_same_interior_overlap.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSeamIncrementSolutionsUseTheSameInteriorOverlap
