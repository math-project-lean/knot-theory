import KnotHolonomy.Unknotting.DiagramEquivalence.ManifoldSard
import KnotHolonomy.Unknotting.Crossing
import KnotHolonomy.Unknotting.SphereChart

/-!
# Omitted points for low-dimensional smooth maps into the three-sphere

Sard's theorem in a stereographic chart produces an omitted sphere point for
any smooth map from a second-countable boundaryless manifold of dimension
less than three. In particular one pole works for an entire smooth crossing
homotopy, including all real times in its given domain.
-/

noncomputable section

open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

open KnotType

local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SecondCountableTopology M]

/-- A low-dimensional smooth map into `S³` omits a point different from any
prescribed pole. This uses no injectivity or immersion assumption. -/
theorem exists_omitted_sphere_point_ne_of_finrank_lt {f : M → S3}
    (hf : ContMDiff I (𝓡 3) ∞ f) (hdim : Module.finrank ℝ E < 3) (q : S3) :
    ∃ p : S3, p ≠ q ∧ p ∉ range f := by
  let e := stereographic' 3 q
  let U : TopologicalSpace.Opens M :=
    ⟨{x | f x ≠ q}, isOpen_ne_fun hf.continuous continuous_const⟩
  let g : U → SphereChart.E3 := fun x => e (f x)
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 := by
    apply IsManifold.subset_maximalAtlas
    exact ⟨q, rfl⟩
  have hg : ContMDiff I (𝓡 3) ∞ g := by
    intro x
    have hx : f (x : M) ∈ e.source := by
      rw [show e.source = {q}ᶜ from stereographic'_source q]
      change f (x : M) ≠ q
      exact x.property
    exact (contMDiffAt_of_mem_maximalAtlas he hx).comp x
      ((hf.comp contMDiff_subtype_val).contMDiffAt)
  have hcrit : ∀ x : U, ¬ Surjective (mfderiv I (𝓡 3) g x) := by
    intro x hsurj
    have hle := LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv I (𝓡 3) g x).toLinearMap) hsurj
    change Module.finrank ℝ SphereChart.E3 ≤ Module.finrank ℝ E at hle
    rw [finrank_euclideanSpace_fin] at hle
    omega
  obtain ⟨y, hy⟩ := (dense_manifold_regularValues hg).nonempty
  let p : S3 := e.symm y
  have hp : p ∈ e.source := e.map_target (by simp [e])
  refine ⟨p, ?_, ?_⟩
  · simpa [e] using hp
  · rintro ⟨x, hxp⟩
    have hxq : f x ≠ q := by
      rw [hxp]
      simpa [e] using hp
    let x' : U := ⟨x, hxq⟩
    have hxy : g x' = y := by
      change e (f x) = y
      rw [hxp]
      exact e.right_inv (by simp [e])
    exact hcrit x' (hy x' hxy)

/-- Every smooth map of source dimension less than three has an omitted point
in the three-sphere. -/
theorem exists_omitted_sphere_point_of_finrank_lt {f : M → S3}
    (hf : ContMDiff I (𝓡 3) ∞ f) (hdim : Module.finrank ℝ E < 3) :
    ∃ p : S3, ∀ x : M, f x ≠ p := by
  obtain ⟨p, -, hp⟩ :=
    exists_omitted_sphere_point_ne_of_finrank_lt hf hdim SphereChart.northPole
  exact ⟨p, fun x hx => hp ⟨x, hx⟩⟩

/-- Every actual smooth knot representative fits inside one stereographic chart. -/
theorem representative_exists_omitted_point (K : Representative) :
    ∃ p : S3, ∀ x : Circle, K x ≠ p := by
  apply exists_omitted_sphere_point_of_finrank_lt K.contMDiff
  simp

/-- One sphere point is omitted by the entire jointly smooth family of a
crossing homotopy, not just by the individual slices or the event point. -/
theorem crossingHomotopy_exists_omitted_point {K L : Representative}
    (h : CrossingHomotopy K L) :
    ∃ p : S3, ∀ t : ℝ, ∀ x : Circle, h.family t x ≠ p := by
  obtain ⟨p, hp⟩ := exists_omitted_sphere_point_of_finrank_lt h.smooth
    (by simp [Module.finrank_prod])
  exact ⟨p, fun t x => hp (t, x)⟩

end KnotHolonomy.Unknotting.DiagramEquivalence
