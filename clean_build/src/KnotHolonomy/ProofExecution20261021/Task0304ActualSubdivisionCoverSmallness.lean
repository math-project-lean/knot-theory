import KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricGeometry
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
Geometric open-cover smallness for the actual iterated barycentric cells.

The topology is exactly that of `Convexity.StdSimplex`, as used by the original
singular functor. We apply the metric Lebesgue-number lemma only in its ambient
finite-dimensional weights space. No new metric or topology on the simplex is
introduced. The compactness and ambient open lifts are proved from the actual
weights embedding; the radius is not an input assumption.

SOURCE-ONLY DRAFT: no native Lean execution, printer, registration, complete
current-declaration axiom audit or canonical adoption is claimed here. Exact
pins, public contracts, and the remaining chain-support step are recorded in
the assigned temporary handoff packet.
-/

noncomputable section
open CategoryTheory Convexity Filter Topology
open scoped Simplicial
open KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricGeometry
set_option autoImplicit false

universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionCoverSmallness

/-- A genuine Lebesgue radius in the actual weights coordinates. The only cover
assumptions are openness and `U ∪ A = univ` in the arbitrary target space. -/
theorem actualSimplex_two_open_cover_radius
    {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : C(ActualSimplex n, X)) (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ActualSimplex n,
      (∀ y : ActualSimplex n,
        dist (fun j => y.weights j) (fun j => x.weights j) < δ → σ y ∈ U) ∨
      (∀ y : ActualSimplex n,
        dist (fun j => y.weights j) (fun j => x.weights j) < δ → σ y ∈ A) := by
  let w : ActualSimplex n → (Fin (n + 1) → ℝ) := fun x j => x.weights j
  have hw : Topology.IsEmbedding w :=
    StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))
  have hK : IsCompact (Set.range w) := isCompact_range hw.continuous
  obtain ⟨V, hVopen, hV⟩ :=
    hw.isInducing.isOpen_iff.mp (hU.preimage σ.continuous)
  obtain ⟨W, hWopen, hW⟩ :=
    hw.isInducing.isOpen_iff.mp (hA.preimage σ.continuous)
  have hKW : Set.range w ⊆ V ∪ W := by
    rintro _ ⟨x, rfl⟩
    have hx : σ x ∈ U ∪ A := by rw [hcover]; exact Set.mem_univ _
    rcases hx with hx | hx
    · left
      change x ∈ w ⁻¹' V
      rw [hV]
      exact hx
    · right
      change x ∈ w ⁻¹' W
      rw [hW]
      exact hx
  let c : Bool → Set (Fin (n + 1) → ℝ) := fun b =>
    match b with
    | false => W
    | true => V
  have hcopen : ∀ b, IsOpen (c b) := by
    intro b
    cases b with
    | false => exact hWopen
    | true => exact hVopen
  have hKc : Set.range w ⊆ ⋃ b, c b := by
    intro z hz
    rcases hKW hz with hz | hz
    · exact Set.mem_iUnion.mpr ⟨true, hz⟩
    · exact Set.mem_iUnion.mpr ⟨false, hz⟩
  obtain ⟨δ, hδ, hδc⟩ := lebesgue_number_lemma_of_metric hK hcopen hKc
  refine ⟨δ, hδ, ?_⟩
  intro x
  obtain ⟨b, hb⟩ := hδc (w x) ⟨x, rfl⟩
  cases b with
  | false =>
    right
    intro y hy
    change y ∈ σ ⁻¹' A
    rw [← hW]
    exact hb hy
  | true =>
    left
    intro y hy
    change y ∈ σ ⁻¹' U
    rw [← hV]
    exact hb hy

/-- Every sufficiently deep actual barycentric cell has its whole image in one
member of the open cover. One bound works for every later depth and every flag
sequence. The proof also covers dimension zero, where `meshRatio 0 = 0`. -/
theorem actualSimplex_eventually_two_open_cover_small
    {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : C(ActualSimplex n, X)) (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∀ flags : ℕ → Equiv.Perm (Fin (n + 1)),
        (∀ x : ActualSimplex n, σ (iteratedAffine flags r x) ∈ U) ∨
        (∀ x : ActualSimplex n, σ (iteratedAffine flags r x) ∈ A) := by
  obtain ⟨δ, hδ, hδcell⟩ := actualSimplex_two_open_cover_radius σ U A hU hA hcover
  have hpow : Tendsto (fun r : ℕ => meshRatio n ^ r) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (meshRatio_nonneg n) (meshRatio_lt_one n)
  have hevent : ∀ᶠ r : ℕ in atTop, meshRatio n ^ r < δ :=
    hpow.eventually (gt_mem_nhds hδ)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨R, ?_⟩
  intro r hr flags
  let x₀ : ActualSimplex n := StdSimplex.single (0 : Fin (n + 1))
  rcases hδcell (iteratedAffine flags r x₀) with hcell | hcell
  · left
    intro x
    exact hcell (iteratedAffine flags r x)
      ((actualSimplex_iterated_mesh flags r x x₀).trans_lt (hR r hr))
  · right
    intro x
    exact hcell (iteratedAffine flags r x)
      ((actualSimplex_iterated_mesh flags r x x₀).trans_lt (hR r hr))

/-- The same result as literal range containment for bundled continuous cells. -/
theorem actualSimplex_eventually_two_open_cover_range
    {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : C(ActualSimplex n, X)) (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∀ flags : ℕ → Equiv.Perm (Fin (n + 1)),
        Set.range (σ.comp (iteratedContinuousMap flags r)) ⊆ U ∨
        Set.range (σ.comp (iteratedContinuousMap flags r)) ⊆ A := by
  obtain ⟨R, hR⟩ := actualSimplex_eventually_two_open_cover_small σ U A hU hA hcover
  refine ⟨R, ?_⟩
  intro r hr flags
  rcases hR r hr flags with hcell | hcell
  · left
    rintro _ ⟨x, rfl⟩
    exact hcell x
  · right
    rintro _ ⟨x, rfl⟩
    exact hcell x

/-- A finite family, even in different dimensions, admits one common eventual
bound. This is a geometric finite-family statement, not a chain-support claim. -/
theorem finite_family_eventually_two_open_cover_small
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (s : Finset I) (d : I → ℕ) (σ : ∀ i, C(ActualSimplex (d i), X))
    (U A : Set X) (hU : IsOpen U) (hA : IsOpen A)
    (hcover : U ∪ A = Set.univ) :
    ∃ R : ℕ, ∀ i ∈ s, ∀ r : ℕ, R ≤ r →
      ∀ flags : ℕ → Equiv.Perm (Fin (d i + 1)),
        (∀ x : ActualSimplex (d i), σ i (iteratedAffine flags r x) ∈ U) ∨
        (∀ x : ActualSimplex (d i), σ i (iteratedAffine flags r x) ∈ A) := by
  classical
  choose R hR using fun i =>
    actualSimplex_eventually_two_open_cover_small (σ i) U A hU hA hcover
  refine ⟨s.sup R, ?_⟩
  intro i hi r hr flags
  exact hR i r ((Finset.le_sup hi).trans hr) flags

/-- The iterated cell on the exact universe-lifted topological simplex. -/
def iteratedTopMap {n : ℕ} (flags : ℕ → Equiv.Perm (Fin (n + 1))) (r : ℕ) :
    SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  TopCat.uliftFunctor.map (TopCat.ofHom (iteratedContinuousMap flags r))

/-- The lift preserves the actual iterated affine geometry point by point. -/
theorem iteratedTopMap_apply {n : ℕ}
    (flags : ℕ → Equiv.Perm (Fin (n + 1))) (r : ℕ) (x : ActualSimplex n) :
    iteratedTopMap.{u} flags r
        ((SimplexCategory.toTop₀.obj ⦋n⦌).uliftFunctorObjHomeo x) =
      (SimplexCategory.toTop₀.obj ⦋n⦌).uliftFunctorObjHomeo
        (iteratedAffine flags r x) := rfl

/-- Geometric smallness for an actual topological singular simplex, at arbitrary
universe `u`, including every later depth and every genuine flag sequence. -/
theorem actualTopSimplex_eventually_two_open_cover_small
    (X : TopCat.{u}) {n : ℕ}
    (σ : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X) (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∀ flags : ℕ → Equiv.Perm (Fin (n + 1)),
        (∀ x : SimplexCategory.toTop.{u}.obj ⦋n⦌,
          σ (iteratedTopMap.{u} flags r x) ∈ U) ∨
        (∀ x : SimplexCategory.toTop.{u}.obj ⦋n⦌,
          σ (iteratedTopMap.{u} flags r x) ∈ A) := by
  let e : ActualSimplex n ≃ₜ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
    (SimplexCategory.toTop₀.obj ⦋n⦌).uliftFunctorObjHomeo
  let σ₀ : C(ActualSimplex n, X) := σ.hom.comp ⟨e, e.continuous⟩
  obtain ⟨R, hR⟩ := actualSimplex_eventually_two_open_cover_small σ₀ U A hU hA hcover
  refine ⟨R, ?_⟩
  intro r hr flags
  rcases hR r hr flags with hcell | hcell
  · left
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    change σ (e (iteratedAffine flags r y)) ∈ U
    exact hcell y
  · right
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    change σ (e (iteratedAffine flags r y)) ∈ A
    exact hcell y

end KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionCoverSmallness
