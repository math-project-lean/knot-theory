import KnotHolonomy.Unknotting.DiagramEquivalence.EmbeddingStability
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieSeparation
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Small generic planar-movie perturbations preserving every spatial embedding

The actual 144-coefficient perturbation is jointly smooth in coefficient, time,
and circle position. EmbeddingStability supplies an actual neighborhood of each
base coefficient-time pair. Compactness of the closed time interval combines
these into one coefficient neighborhood valid at every time. Intersecting that
open neighborhood with the proved dense GoodSeparated set and an arbitrary
small coefficient ball gives a genuine endpoint-fixed embedded spatial movie.

The uniform embedding radius is proved below. Event finiteness and the
realization of Reidemeister moves remain separate results.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.GenericEmbeddedPlanarMovie
open PlanarMovieJets

/-- The actual perturbation as a jointly defined spatial movie. -/
def spatialFamily (H : Homotopy) (a : Param) : Homotopy :=
  fun q => perturb H a q.1 q.2

/-- Coefficient and time are both actual normed-space parameters of the circle family. -/
def fullFamily (H : Homotopy) (q : (Param × ℝ) × Circle) : Space :=
  perturb H q.1.1 q.1.2 q.2

/-- Zero coefficients give zero actual perturbation values, as follows from
the already proved actual zero-order jet CLM identity. -/
theorem vectorEval_zero_coeff (z : Circle) : JetPerturbation.vectorEval (0 : Param) z = 0 := by
  simpa using (pointSpaceJetCLM_actual z (0 : Fin 4) (0 : Param)).symm

@[simp] theorem perturb_zero_coeff (H : Homotopy) (t : ℝ) (z : Circle) :
    perturb H (0 : Param) t z = H (t, z) := by
  rw [perturb, vectorEval_zero_coeff, smul_zero, add_zero]

@[simp] theorem spatialFamily_zero_coeff (H : Homotopy) : spatialFamily H 0 = H := by
  funext q
  exact perturb_zero_coeff H q.1 q.2

@[simp] theorem spatialFamily_start (H : Homotopy) (a : Param) (z : Circle) :
    spatialFamily H a (0, z) = H (0, z) := perturb_zero H a z

@[simp] theorem spatialFamily_finish (H : Homotopy) (a : Param) (z : Circle) :
    spatialFamily H a (1, z) = H (1, z) := perturb_one H a z

/-- Actual joint C∞ dependence on all 144 coefficients, time, and circle position. -/
theorem fullFamily_contMDiff {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    ContMDiff (𝓘(ℝ, Param × ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (fullFamily H) := by
  have ha : ContMDiff (𝓘(ℝ, Param × ℝ).prod (𝓡 1)) 𝓘(ℝ, Param) ∞
      (fun q : (Param × ℝ) × Circle => q.1.1) :=
    (ContinuousLinearMap.fst ℝ Param ℝ).contMDiff.comp contMDiff_fst
  have ht : ContMDiff (𝓘(ℝ, Param × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Param × ℝ) × Circle => q.1.2) :=
    (ContinuousLinearMap.snd ℝ Param ℝ).contMDiff.comp contMDiff_fst
  have hb : ContMDiff (𝓘(ℝ, Param × ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun q : (Param × ℝ) × Circle => H (q.1.2, q.2)) :=
    hH.comp (ht.prodMk contMDiff_snd)
  have he : ContMDiff (𝓘(ℝ, Param × ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun q : (Param × ℝ) × Circle => JetPerturbation.vectorEval q.1.1 q.2) :=
    JetPerturbation.vectorEval_contMDiff.comp (ha.prodMk contMDiff_snd)
  exact hb.add ((beta_contDiff.contMDiff.comp ht).smul he)

/-- Every fixed actual coefficient gives a jointly smooth spatial movie. -/
theorem spatialFamily_contMDiff {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (spatialFamily H a) :=
  (fullFamily_contMDiff hH).comp
    ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd)

section CompactTime
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise actual embedding stability in the combined coefficient-time
parameter, followed by compactness, produces a single coefficient neighborhood
valid at every time in a prescribed compact set. -/
theorem compact_time_embedding_stability
    {G : (A × ℝ) × Circle → E} {a₀ : A} {K : Set ℝ} (hK : IsCompact K)
    (hG : ContMDiff (𝓘(ℝ, A × ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ G)
    (hemb : ∀ t ∈ K, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => G ((a₀, t), x))) :
    ∀ᶠ a in 𝓝 a₀, ∀ t ∈ K,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => G ((a, t), x)) := by
  apply hK.eventually_forall_of_forall_eventually
  intro t ht
  exact eventually_isSmoothEmbedding_circle hG (hemb t ht)

/-- An actual positive uniform coefficient radius follows from the compact-time theorem. -/
theorem exists_compact_time_embedding_radius
    {G : (A × ℝ) × Circle → E} {a₀ : A} {K : Set ℝ} (hK : IsCompact K)
    (hG : ContMDiff (𝓘(ℝ, A × ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ G)
    (hemb : ∀ t ∈ K, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => G ((a₀, t), x))) :
    ∃ r : ℝ, 0 < r ∧ ∀ a, dist a a₀ < r → ∀ t ∈ K,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => G ((a, t), x)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (compact_time_embedding_stability hK hG hemb)
  exact ⟨r, hr, fun a ha => hball ha⟩
end CompactTime

/-- The actual coefficients preserving every spatial embedding on the closed time interval. -/
def embeddingParameters (H : Homotopy) : Set Param :=
  {a | ∀ t ∈ Icc (0 : ℝ) 1,
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t)}

/-- The coefficient set preserving every actual time slice is open, by the
constructed local stability and compact time interval. -/
theorem isOpen_embeddingParameters {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    IsOpen (embeddingParameters H) := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  exact compact_time_embedding_stability isCompact_Icc (fullFamily_contMDiff hH) ha

/-- The unperturbed embedded spatial family supplies the base coefficient itself. -/
theorem zero_mem_embeddingParameters {H : Homotopy}
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (t, x))) :
    (0 : Param) ∈ embeddingParameters H := by
  intro t ht
  change Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => perturb H (0 : Param) t x)
  simpa only [perturb_zero_coeff] using hemb t ht

/-- One actual coefficient norm bound preserves all time slices simultaneously. -/
theorem exists_uniform_embedding_radius {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (t, x))) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : Param, ‖a‖ < r → ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_embeddingParameters hH).mem_nhds (zero_mem_embeddingParameters hemb))
  exact ⟨r, hr, fun a ha => hball (by simpa only [Metric.mem_ball, dist_zero_right] using ha)⟩

/-- Arbitrarily small actual coefficients simultaneously satisfy the proved
GoodSeparated conditions and preserve EVERY actual spatial embedding in [0,1]. -/
theorem exists_small_goodSeparated_embedding {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (t, x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Param, ‖a‖ < ε ∧ PlanarMovieSeparation.GoodSeparated H a ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t) := by
  have hU : IsOpen (embeddingParameters H ∩ Metric.ball (0 : Param) ε) :=
    (isOpen_embeddingParameters hH).inter Metric.isOpen_ball
  have hne : (embeddingParameters H ∩ Metric.ball (0 : Param) ε).Nonempty :=
    ⟨0, zero_mem_embeddingParameters hemb, by simpa using hε⟩
  obtain ⟨a, ha, haU⟩ := (PlanarMovieSeparation.dense_goodSeparated hH).exists_mem_open hU hne
  exact ⟨a, by simpa only [Metric.mem_ball, dist_zero_right] using haU.2, ha, haU.1⟩

/-- A complete endpoint-fixed actual embedded movie with arbitrarily small
144-dimensional coefficient, carrying the proved separated generic planar tests. -/
theorem exists_small_endpoint_fixed_movie {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (t, x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Param, ‖a‖ < ε ∧ PlanarMovieSeparation.GoodSeparated H a ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (spatialFamily H a) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => spatialFamily H a (t, x))) ∧
      (∀ x, spatialFamily H a (0, x) = H (0, x)) ∧
      (∀ x, spatialFamily H a (1, x) = H (1, x)) := by
  obtain ⟨a, ha, hg, he⟩ := exists_small_goodSeparated_embedding hH hemb hε
  exact ⟨a, ha, hg, spatialFamily_contMDiff hH a, he,
    spatialFamily_start H a, spatialFamily_finish H a⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.GenericEmbeddedPlanarMovie

