import KnotHolonomy.Unknotting.DiagramEquivalence.EventCoordinates
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic

/-!
# Extending a uniformly compactly supported chart diffeotopy to the sphere

Conjugation through the actual stereographic embedding is extended by the
identity at the omitted pole. A single compact support valid for every time
makes the extension identically equal to the spatial projection on a whole
product neighborhood of the pole, proving joint smoothness there.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

open SphereChart

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem chartEmbedding_ne_pole (pole : S3) (x : R3) : embeddingAt pole x ≠ pole := by
  have h := (stereographic' 3 pole).map_target
    (by simp : euclideanCoordinates x ∈ (stereographic' 3 pole).target)
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff,
    embeddingAt_apply, chartMap] using h

private theorem coordinates_chartEmbedding (pole : S3) (x : R3) :
    coordinates pole (embeddingAt pole x) = x := by
  simp only [coordinates, embeddingAt_apply, chartMap,
    (stereographic' 3 pole).right_inv (by simp : euclideanCoordinates x ∈ _),
    ContinuousLinearEquiv.symm_apply_apply]

private theorem chartEmbedding_coordinates (pole q : S3) (hq : q ≠ pole) :
    embeddingAt pole (coordinates pole q) = q := by
  apply Subtype.ext
  exact ambientMap_coordinates pole q hq

private theorem coordinates_contMDiffAt (pole q : S3) (hq : q ≠ pole) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, R3) ∞ (coordinates pole) q := by
  have hc : stereographic' 3 pole ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 :=
    IsManifold.subset_maximalAtlas ⟨pole, rfl⟩
  exact euclideanCoordinates.symm.contDiff.contMDiff.contMDiffAt.comp q
    (contMDiffAt_of_mem_maximalAtlas hc (by simpa using hq))

/-- Actual conjugation in the stereographic chart, extended by the identity at the pole. -/
def chartDiffeotopyMap (pole : S3) (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3)
    (p : unitInterval × S3) : S3 := by
  classical
  exact if p.2 = pole then pole else embeddingAt pole (Φ (p.1, coordinates pole p.2))

@[simp] theorem chartDiffeotopyMap_pole (pole : S3)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3) (t : unitInterval) :
    chartDiffeotopyMap pole Φ (t, pole) = pole := by
  simp [chartDiffeotopyMap]

@[simp] theorem chartDiffeotopyMap_embedding (pole : S3)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3) (t : unitInterval) (x : R3) :
    chartDiffeotopyMap pole Φ (t, embeddingAt pole x) = embeddingAt pole (Φ (t, x)) := by
  change (if embeddingAt pole x = pole then pole else
    embeddingAt pole (Φ (t, coordinates pole (embeddingAt pole x)))) = _
  rw [ite_eq_right (chartEmbedding_ne_pole pole x), coordinates_chartEmbedding]

private theorem chartDiffeotopyMap_inverse (pole : S3)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3) (t : unitInterval) (q : S3) :
    chartDiffeotopyMap pole Φ.symm (t, chartDiffeotopyMap pole Φ (t, q)) = q := by
  by_cases hq : q = pole
  · subst q
    simp
  · rw [← chartEmbedding_coordinates pole q hq]
    rw [chartDiffeotopyMap_embedding, chartDiffeotopyMap_embedding]
    congr 1
    exact Φ.symm_apply_apply (t, coordinates pole q)

private theorem diffeotopy_symm_eq_self_off (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3)
    {K : Set R3} (hfix : ∀ t : unitInterval, ∀ x ∉ K, Φ (t, x) = x)
    (t : unitInterval) {x : R3} (hx : x ∉ K) : Φ.symm (t, x) = x := by
  have h := Φ.symm_apply_apply (t, x)
  change Φ.symm (t, Φ (t, x)) = x at h
  rwa [hfix t x hx] at h

/-- Uniform identity outside the compact chart image, including at the omitted pole. -/
theorem chartDiffeotopyMap_eq_self_off (pole : S3)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3) {K : Set R3}
    (hfix : ∀ t : unitInterval, ∀ x ∉ K, Φ (t, x) = x)
    (t : unitInterval) {q : S3} (hq : q ∉ embeddingAt pole '' K) :
    chartDiffeotopyMap pole Φ (t, q) = q := by
  classical
  by_cases hp : q = pole
  · subst q
    simp
  · have hx : coordinates pole q ∉ K := by
      intro hx
      exact hq ⟨coordinates pole q, hx, chartEmbedding_coordinates pole q hp⟩
    simp only [chartDiffeotopyMap, hp, ↓reduceIte, hfix t _ hx]
    exact chartEmbedding_coordinates pole q hp

/-- Compactness of a single spatial support proves joint smoothness at the pole. -/
theorem chartDiffeotopyMap_contMDiff (pole : S3)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3) {K : Set R3} (hK : IsCompact K)
    (hfix : ∀ t : unitInterval, ∀ x ∉ K, Φ (t, x) = x) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞ (chartDiffeotopyMap pole Φ) := by
  intro p
  by_cases hp : p.2 = pole
  · have hc : IsCompact (embeddingAt pole '' K) := hK.image (embeddingAt pole).contMDiff.continuous
    have hn : pole ∉ embeddingAt pole '' K := by
      rintro ⟨x, _, hx⟩
      exact chartEmbedding_ne_pole pole x hx
    have hnb : (fun q : unitInterval × S3 => q.2) ⁻¹' (embeddingAt pole '' K)ᶜ ∈ 𝓝 p :=
      (hc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds (by simpa [hp] using hn)
    apply (contMDiffAt_snd (I := 𝓡∂ 1) (J := 𝓡 3)).congr_of_eventuallyEq
    filter_upwards [hnb] with q hq
    exact chartDiffeotopyMap_eq_self_off pole Φ hfix q.1 hq
  · have hcoord := (coordinates_contMDiffAt pole p.2 hp).comp p
      (contMDiffAt_snd (I := 𝓡∂ 1) (J := 𝓡 3))
    have hg : ContMDiffAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : unitInterval × S3 => embeddingAt pole (Φ (q.1, coordinates pole q.2))) p :=
      (embeddingAt pole).contMDiff.contMDiffAt.comp p
        (Φ.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk hcoord))
    apply hg.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually_ne hp] with q hq
    simp [chartDiffeotopyMap, hq]

/-- Extend a Euclidean diffeotopy with one compact support for all times to an
actual ambient diffeotopy of S³, fixing the omitted stereographic pole. -/
def chartDiffeotopy (pole : S3) (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3)
    (K : Set R3) (hK : IsCompact K)
    (hfix : ∀ t : unitInterval, ∀ x ∉ K, Φ (t, x) = x) :
    TauCeti.Diffeotopy (𝓡 3) ∞ S3 where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun p => (p.1, chartDiffeotopyMap pole Φ p)
          invFun := fun p => (p.1, chartDiffeotopyMap pole Φ.symm p)
          left_inv := fun p => Prod.ext rfl (chartDiffeotopyMap_inverse pole Φ p.1 p.2)
          right_inv := fun p => Prod.ext rfl (by
            simpa using chartDiffeotopyMap_inverse pole Φ.symm p.1 p.2) }
      contMDiff_toFun := contMDiff_fst.prodMk (chartDiffeotopyMap_contMDiff pole Φ hK hfix)
      contMDiff_invFun := contMDiff_fst.prodMk (chartDiffeotopyMap_contMDiff pole Φ.symm hK
        (fun t x hx => diffeotopy_symm_eq_self_off Φ hfix t hx)) }
  fst_apply := fun _ => rfl
  snd_apply_zero' q := by
    change chartDiffeotopyMap pole Φ (0, q) = q
    classical
    by_cases hq : q = pole
    · subst q
      simp
    · simp only [chartDiffeotopyMap, hq, ↓reduceIte, TauCeti.Diffeotopy.apply_zero]
      exact chartEmbedding_coordinates pole q hq

@[simp] theorem chartDiffeotopy_apply_embedding (pole : S3)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3) (K : Set R3) (hK : IsCompact K)
    (hfix : ∀ t : unitInterval, ∀ x ∉ K, Φ (t, x) = x) (t : unitInterval) (x : R3) :
    chartDiffeotopy pole Φ K hK hfix (t, embeddingAt pole x) = embeddingAt pole (Φ (t, x)) :=
  chartDiffeotopyMap_embedding pole Φ t x

@[simp] theorem chartDiffeotopy_fixes_pole (pole : S3)
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3) (K : Set R3) (hK : IsCompact K)
    (hfix : ∀ t : unitInterval, ∀ x ∉ K, Φ (t, x) = x) (t : unitInterval) :
    chartDiffeotopy pole Φ K hK hfix (t, pole) = pole :=
  chartDiffeotopyMap_pole pole Φ t

end KnotHolonomy.Unknotting.DiagramEquivalence


