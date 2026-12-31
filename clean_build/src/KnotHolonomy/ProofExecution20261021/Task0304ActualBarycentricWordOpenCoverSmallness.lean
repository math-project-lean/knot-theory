import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBarycentricSubdivisionLowDegrees
import KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricMesh
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits AlgebraicTopology Convexity
open KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexBarycentricMaps
open scoped BigOperators Simplicial Topology

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricWordOpenCoverSmallness

private abbrev Delta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n + 1))

private lemma weights_family_unique
    (β γ : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Delta n, Delta n))
    (hweights : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (x : Delta n),
      (β n π x).weights = (γ n π x).weights) :
    β = γ := by
  funext n π
  apply ContinuousMap.ext
  intro x
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).injective
  exact congrArg (fun a : Fin (n + 1) →₀ ℝ => (a : Fin (n + 1) → ℝ))
    (hweights n π x)

private lemma compact_coordinates_open_cover
    {T E : Type} {X I : Type u}
    [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    [MetricSpace E] [TopologicalSpace X]
    (e : T → E) (he : Topology.IsEmbedding e)
    (σ : T → X) (hσ : Continuous σ)
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = Set.univ) :
    ∃ ε > 0, ∀ f : T → T,
      Metric.diam (Set.range (e ∘ f)) ≤ ε →
        ∃ i : I, ∀ t : T, σ (f t) ∈ U i := by
  classical
  let K : Set E := Set.range e
  let r : K → T := fun z => Classical.choose z.property
  have hr : ∀ z : K, e (r z) = (z : E) := by
    intro z
    exact Classical.choose_spec z.property
  let h : T ≃ₜ K :=
    { toFun := fun t => ⟨e t, ⟨t, rfl⟩⟩
      invFun := r
      left_inv := by
        intro t
        apply he.injective
        exact hr ⟨e t, ⟨t, rfl⟩⟩
      right_inv := by
        intro z
        apply Subtype.ext
        exact hr z
      continuous_toFun := he.continuous.subtype_mk (fun t => ⟨t, rfl⟩)
      continuous_invFun := he.isInducing.continuous_iff.2 (by
        have hcomp : e ∘ r = (Subtype.val : K → E) := by
          funext z
          exact hr z
        rw [hcomp]
        exact continuous_subtype_val) }
  have hK : IsCompact (Set.univ : Set K) := by
    have hi : IsCompact (h '' (Set.univ : Set T)) :=
      (isCompact_univ : IsCompact (Set.univ : Set T)).image h.continuous
    simpa only [Set.image_univ, h.range_coe] using hi
  letI : CompactSpace K := ⟨hK⟩
  let V : I → Set K := fun i => (σ ∘ h.symm) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) :=
    fun i => (hU i).preimage (hσ.comp h.symm.continuous)
  have hVcover : ⋃ i, V i = Set.univ := by
    ext z
    constructor
    · intro _
      exact Set.mem_univ z
    · intro _
      have hz : σ (h.symm z) ∈ ⋃ i, U i := by
        rw [hcover]
        exact Set.mem_univ _
      rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨ε, hε, hLeb⟩ := CompactSpace.lebesgue_number_lemma V hV hVcover
  have hecompact : IsCompact (Set.range e) := by
    simpa only [Set.image_univ] using
      (isCompact_univ : IsCompact (Set.univ : Set T)).image he.continuous
  refine ⟨ε, hε, ?_⟩
  intro f hf
  let S : Set K := Set.range (h ∘ f)
  let t0 : T := Classical.choice (inferInstance : Nonempty T)
  have hSne : S.Nonempty := ⟨h (f t0), ⟨t0, rfl⟩⟩
  have hb : Bornology.IsBounded (Set.range (e ∘ f)) :=
    hecompact.isBounded.subset (by
      rintro z ⟨t, rfl⟩
      exact ⟨f t, rfl⟩)
  have hSd : Metric.diam S ≤ ε := by
    apply Metric.diam_le_of_forall_dist_le hε.le
    intro x hx y hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    change dist (e (f a)) (e (f b)) ≤ ε
    exact (Metric.dist_le_diam_of_mem hb ⟨a, rfl⟩ ⟨b, rfl⟩).trans hf
  obtain ⟨i, hi⟩ := hLeb S hSne hSd
  refine ⟨i, ?_⟩
  intro t
  have ht := hi (show h (f t) ∈ S from ⟨t, rfl⟩)
  change σ (h.symm (h (f t))) ∈ U i at ht
  simpa using ht

private lemma barycentric_ratio_tail (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ((n : ℝ) / ((n : ℝ) + 1)) ^ k ≤ ε := by
  have hq0 : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have hq1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
    apply (div_lt_one (by positivity : 0 < (n : ℝ) + 1)).2
    linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hevent : ∀ᶠ k in (Filter.atTop : Filter ℕ),
      ((n : ℝ) / ((n : ℝ) + 1)) ^ k < ε :=
    hpow.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
  exact ⟨N, fun k hk => (hN k hk).le⟩

theorem actual_barycentric_word_open_cover_smallness :
    let Δ : ℕ → Type := fun n => Convexity.StdSimplex ℝ (Fin (n + 1))
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    let ι : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
        C(Δ n, X) → (C.obj (TopCat.of X)).X n :=
      fun X _ n σ =>
        (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := R)
          ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ)).hom (ULift.up (1 : ℚ)))
    ∃ β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Δ n, Δ n),
      (∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (x : Δ n),
        (β n π x).weights =
          ∑ k : Fin (n + 1), x.weights k •
            (((Finset.Iic k).image π).sum (fun v =>
              Finsupp.single v ((((Finset.Iic k).image π).card : ℝ)⁻¹)))) ∧
      ∃ B : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
          (C.obj (TopCat.of X)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X n,
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n ≤ 3 →
          ∀ σ : C(Δ n, X), B X n (ι X n σ) =
            ∑ π : Equiv.Perm (Fin (n + 1)),
              ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) • ι X n (σ.comp (β n π))) ∧
        (∀ (X : Type u) [TopologicalSpace X], B X 0 = LinearMap.id) ∧
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n < 3 →
          (((C.obj (TopCat.of X)).d (n + 1) n).hom).comp (B X (n + 1)) =
            (B X n).comp (((C.obj (TopCat.of X)).d (n + 1) n).hom)) ∧
        (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
            (f : C(X, Y)) (n : ℕ), n ≤ 3 →
          (((C.map (TopCat.ofHom f)).f n).hom).comp (B X n) =
            (B Y n).comp (((C.map (TopCat.ofHom f)).f n).hom)) ∧
        (∀ (X : Type u) [TopologicalSpace X] (S : Set X) (n : ℕ), n ≤ 3 →
          let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
          let jn := ((C.map (TopCat.ofHom j)).f n).hom
          ∀ z, z ∈ LinearMap.range jn → B X n z ∈ LinearMap.range jn) ∧
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n ≤ 3 →
          ∀ (π : Equiv.Perm (Fin (n + 1))) (σ : C(Δ n, X)),
            Set.range (σ.comp (β n π)) ⊆ Set.range σ) ∧
        ∃ word : ∀ n : ℕ, List (Equiv.Perm (Fin (n + 1))) → C(Δ n, Δ n),
          (∀ (n : ℕ) (x : Δ n), word n [] x = x) ∧
          (∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
              (w : List (Equiv.Perm (Fin (n + 1)))) (x : Δ n),
            word n (π :: w) x = word n w (β n π x)) ∧
          (∀ (n : ℕ) (X : Type u) [TopologicalSpace X]
              (σ : C(Δ n, X)) (𝒰 : Set (Set X)),
            (∀ U ∈ 𝒰, IsOpen U) →
            (∀ x : X, ∃ U ∈ 𝒰, x ∈ U) →
            ∃ N : ℕ, ∀ w : List (Equiv.Perm (Fin (n + 1))),
              N ≤ w.length → ∃ U ∈ 𝒰, Set.range (σ.comp (word n w)) ⊆ U) := by
  classical
  dsimp only
  obtain ⟨β, hβ, B, hBformula, hBzero, hBchain, hBnatural, hBsupport, hBrange⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBarycentricSubdivisionLowDegrees.actual_singular_barycentric_subdivision_low_degrees.{u}
  obtain ⟨γ, _hAffine, hγ, _hVertex, _hZero, _hFaceWeights, _hCancel, _hLast,
      word, hnil, hcons, _hWordAffine, hemb, _hBound, hdiam, hmesh, _hWordZero⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricMesh.actual_barycentric_mesh
  have hSame : γ = β :=
    weights_family_unique γ β (fun n π x => (hγ n π x).trans (hβ n π x).symm)
  have hconsSame : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
      (w : List (Equiv.Perm (Fin (n + 1)))) (x : Delta n),
      word n (π :: w) x = word n w (β n π x) := by
    intro n π w x
    simpa only [hSame] using hcons n π w x
  refine ⟨β, hβ, B, hBformula, hBzero, hBchain, hBnatural, hBsupport, hBrange,
    word, hnil, hconsSame, ?_⟩
  intro n X instX σ 𝒰 hOpen hCover
  letI : Nonempty (Delta n) :=
    ⟨Convexity.StdSimplex.single (R := ℝ) (0 : Fin (n + 1))⟩
  have hIndexedCover : (⋃ U : 𝒰, (U : Set X)) = Set.univ := by
    ext x
    constructor
    · intro _
      exact Set.mem_univ x
    · intro _
      obtain ⟨U, hU, hx⟩ := hCover x
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩
  obtain ⟨ε, hε, hsmall⟩ := compact_coordinates_open_cover
    (fun x : Delta n => (x.weights : Fin (n + 1) → ℝ)) (hemb n)
    σ σ.continuous (fun U : 𝒰 => (U : Set X))
    (fun U => hOpen U.val U.property) hIndexedCover
  obtain ⟨N, hN⟩ := barycentric_ratio_tail n hε
  refine ⟨N, ?_⟩
  intro w hw
  have hq0 : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have hwordDiam : Metric.diam (Set.range (fun x : Delta n =>
      ((word n w x).weights : Fin (n + 1) → ℝ))) ≤ ε := by
    calc
      _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ w.length *
          Metric.diam (Set.range (fun x : Delta n => (x.weights : Fin (n + 1) → ℝ))) :=
        hmesh n w
      _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ w.length := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hdiam n) (pow_nonneg hq0 w.length)
      _ ≤ ε := hN w.length hw
  obtain ⟨U, hU⟩ := hsmall (word n w) hwordDiam
  refine ⟨U.val, U.property, ?_⟩
  rintro y ⟨x, rfl⟩
  exact hU x

end KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricWordOpenCoverSmallness
