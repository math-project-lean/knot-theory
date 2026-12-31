import KnotHolonomy.Handoff20261011.ProperBoundaryRegularization
import KnotHolonomy.Geometry.SeifertRadialPushIn
import Mathlib.Geometry.Manifold.Immersion
import KnotHolonomy.Handoff20261011.ProperEmbeddingPersistenceAmbientIFT
import KnotHolonomy.Handoff20261011.ProperEmbeddingPersistenceLocalCharts
import KnotHolonomy.Handoff20261011.ProperEmbeddingPersistenceCompactPairs

/-!
# Actual ambient scalar germs for proper embedding persistence

The original carrier, half-plane atlas, and original embedding remain literal.
The actual radial family was constructed in ProperBoundaryRegularization.
No embedding persistence or transversality certificate is assumed here.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
universe u
namespace KnotHolonomy.Handoff20261011.ProperEmbeddingPersistence
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus
open ClassicalGenusComparison ProperBoundaryRegularization

abbrev E4 := KnotHolonomy.Dots.SharedGeometry.E4

variable {S : CompactOrientedSurface.{u}} {K : KnotHolonomy.Unknotting.KnotType.Representative}

/-- The original local normal form, evaluated on the actual source chart. -/
theorem original_chart_equation
    (w : ClassicalProperSliceSurface S K) (p : S.core.carrier)
    (h : IsImmersionAt boundaryModel 𝓘(ℝ, E4) ∞ w.map p)
    (q : S.core.carrier) (hq : q ∈ h.domChart.source) :
    h.codChart (w.map q) = h.equiv (boundaryModel (h.domChart q), 0) := by
  have hz : boundaryModel (h.domChart q) ∈ (h.domChart.extend boundaryModel).target := by
    exact (h.domChart.extend boundaryModel).map_source' (by simpa using hq)
  have hw := h.writtenInCharts hz
  change h.codChart (w.map (h.domChart.symm
    (boundaryModel.symm (boundaryModel (h.domChart q))))) = _ at hw
  rw [boundaryModel.left_inv, h.domChart.left_inv hq] at hw
  exact hw

/-- Generated definer has an actual smooth ambient germ along the original embedding.
The open source neighborhood and all pointwise equalities are produced from its strong charts.
-/
theorem exists_ambient_definer_extension
    (w : ClassicalProperSliceSurface S K) (p : S.core.carrier) :
    ∃ σ : E4 → ℝ, ∃ V : Set E4, IsOpen V ∧ w.map p ∈ V ∧
      ContDiffOn ℝ ∞ σ V ∧ ∃ U : Set S.core.carrier,
      IsOpen U ∧ p ∈ U ∧ MapsTo w.map U V ∧
      ∀ q ∈ U, σ (w.map q) = definer S q := by
  let h := w.smoothEmbedding.isImmersion.isImmersionAt p
  obtain ⟨θ, hθ, A, hA, hpA, hArange, hθEq⟩ :=
    SeifertRadialPushIn.exists_scalar_chart_extension (definer S)
      h.domChart h.domChart_mem_maximalAtlas p h.mem_domChart_source
  let σ : E4 → ℝ := fun x => θ ((h.equiv.symm (h.codChart x)).1)
  let V : Set E4 := h.codChart.source
  have hσ : ContDiffOn ℝ ∞ σ V := by
    have hc : ContDiffOn ℝ ∞ h.codChart V :=
      (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contDiffOn
    exact hθ.comp_contDiffOn
      ((ContinuousLinearMap.fst ℝ Plane h.complement).contDiff.comp_contDiffOn
        (h.equiv.symm.contDiff.comp_contDiffOn hc))
  let U : Set S.core.carrier := h.domChart.source ∩
    (fun q => boundaryModel (h.domChart q)) ⁻¹' A
  have hU : IsOpen U := by
    exact (boundaryModel.continuous.comp_continuousOn h.domChart.continuousOn).isOpen_inter_preimage
      h.domChart.open_source hA
  refine ⟨σ, V, h.codChart.open_source, h.mem_codChart_source, hσ,
    U, hU, ⟨h.mem_domChart_source, hpA⟩, ?_, ?_⟩
  · intro q hq
    exact h.source_subset_preimage_source hq.1
  · intro q hq
    dsimp [σ]
    rw [original_chart_equation w p h q hq.1, h.equiv.symm_apply_apply]
    have he := hθEq (boundaryModel (h.domChart q)) ⟨hq.2, mem_range_self _⟩
    change θ (boundaryModel (h.domChart q)) =
      definer S (h.domChart.symm (boundaryModel.symm (boundaryModel (h.domChart q)))) at he
    rw [boundaryModel.left_inv, h.domChart.left_inv hq.1] at he
    exact he





/-- A fixed actual source patch on which every small radial map is the original
embedding post-composed by a generated actual ambient partial diffeomorphism. -/
theorem exists_local_radial_ambient_realization
    (w : ClassicalProperSliceSurface S K) (p : S.core.carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set S.core.carrier, IsOpen U ∧ p ∈ U ∧
      ∀ ε ∈ Ioo (-δ) δ, ∃ d : OpenPartialHomeomorph E4 E4,
        MapsTo w.map U d.source ∧ EqOn (radialMap w ε) (d ∘ w.map) U ∧
        ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target := by
  obtain ⟨σ, V, hV, hpV, hσ, A, hA, hpA, hmapA, hEqA⟩ :=
    exists_ambient_definer_extension w p
  obtain ⟨δ, hδ, B, hB, hpB, _, hslices⟩ :=
    ProperEmbeddingPersistenceAmbientIFT.exists_uniform_ambient_slices σ hV hpV hσ
  let U : Set S.core.carrier := A ∩ w.map ⁻¹' B
  have hU : IsOpen U := hA.inter (hB.preimage w.smoothEmbedding.contMDiff.continuous)
  refine ⟨δ, hδ, U, hU, ⟨hpA, hpB⟩, ?_⟩
  intro ε hε
  obtain ⟨d, hBs, hdEq, hd, hdi⟩ := hslices ε hε
  refine ⟨d, (fun q hq => hBs hq.2), ?_, hd, hdi⟩
  intro q hq
  change radialMap w ε q = d (w.map q)
  rw [hdEq]
  change Real.exp (-ε * definer S q) • w.map q =
    Real.exp (-ε * σ (w.map q)) • w.map q
  rw [hEqA q hq.1]

/-- Uniform near-pair injectivity and actual immersion charts preserve the
original global complement; all hypotheses are generated from w. -/
theorem exists_local_radial_persistence
    (w : ClassicalProperSliceSurface S K) (p : S.core.carrier) :
    ∃ U : Set S.core.carrier, IsOpen U ∧ p ∈ U ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ),
        (∀ q ∈ U, IsImmersionAtOfComplement
          w.smoothEmbedding.isImmersion.complement boundaryModel 𝓘(ℝ, E4) ∞
          (radialMap w ε) q) ∧ InjOn (radialMap w ε) U := by
  obtain ⟨δ, hδ, U, hU, hpU, hreal⟩ := exists_local_radial_ambient_realization w p
  refine ⟨U, hU, hpU, ?_⟩
  have ht : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hδ, hδ⟩
  filter_upwards [ht] with ε hε
  obtain ⟨d, hmap, hEq, hd, hdi⟩ := hreal ε hε
  constructor
  · intro q hq
    apply ProperEmbeddingPersistenceLocalCharts.immersionAtOfComplement_comp_openPartialHomeomorph_congr
      (w.smoothEmbedding.isImmersion.isImmersionOfComplement_complement q) d hd hdi (hmap hq)
    exact Filter.eventually_of_mem (hU.mem_nhds hq) (fun r hr => (hEq hr).symm)
  · intro q hq r hr hqr
    apply w.smoothEmbedding.isEmbedding.injective
    apply d.injOn (hmap hq) (hmap hr)
    calc
      d (w.map q) = radialMap w ε q := (hEq hq).symm
      _ = radialMap w ε r := hqr
      _ = d (w.map r) := hEq hr

/-- Actual compact far-pair separation promotes the generated near-pair
injectivity to injectivity of the entire radial family for small parameters. -/
theorem radialMap_eventually_injective (w : ClassicalProperSliceSurface S K) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Injective (radialMap w ε) := by
  apply ProperEmbeddingPersistenceCompactPairs.eventually_injective_of_local_injOn
    (radialMap_joint_contMDiff w).continuous
  · simpa only [radialMap_zero] using w.smoothEmbedding.isEmbedding.injective
  · intro p
    obtain ⟨U, hU, hpU, he⟩ := exists_local_radial_persistence w p
    refine ⟨U, hU.mem_nhds hpU, ?_⟩
    filter_upwards [he] with ε hε
    exact hε.2

/-- Compactness uniformizes actual local strong immersion, with the same F. -/
theorem radialMap_eventually_isImmersion (w : ClassicalProperSliceSurface S K) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), IsImmersion boundaryModel 𝓘(ℝ, E4) ∞ (radialMap w ε) := by
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q : S.core.carrier,
      IsImmersionAtOfComplement w.smoothEmbedding.isImmersion.complement
        boundaryModel 𝓘(ℝ, E4) ∞ (radialMap w ε) q := by
    apply ProperEmbeddingPersistenceCompactPairs.eventually_forall_of_local
    intro p
    obtain ⟨U, hU, hpU, he⟩ := exists_local_radial_persistence w p
    refine ⟨U, hU.mem_nhds hpU, ?_⟩
    filter_upwards [he] with ε hε
    exact hε.1
  filter_upwards [hall] with ε hε
  exact ⟨w.smoothEmbedding.isImmersion.complement, inferInstance, inferInstance, hε⟩

/-- The actual positive-parameter family has genuine smooth embedding persistence;
only the original classical proper embedding is input. -/
theorem radialMap_eventually_isSmoothEmbedding (w : ClassicalProperSliceSurface S K) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), IsSmoothEmbedding boundaryModel 𝓘(ℝ, E4) ∞ (radialMap w ε) := by
  filter_upwards [radialMap_eventually_isImmersion w, radialMap_eventually_injective w]
    with ε himm hinj
  exact ⟨himm, ((radialMap_contMDiff w ε).continuous.isClosedEmbedding hinj).isEmbedding⟩



/-- Every original broad proper smooth embedding admits an actual positive-parameter
native neat proper embedding on exactly the same carrier, fixing the whole boundary. -/
theorem exists_native_regularization (w : ClassicalProperSliceSurface S K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ v : ProperSliceSurface S K,
      (∀ p : S.core.carrier, v.embedding p = radialMap w ε p) ∧
      (∀ p ∈ boundaryModel.boundary S.core.carrier, v.embedding p = w.map p) := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (radialMap_eventually_isSmoothEmbedding w)
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hεball : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    exact half_lt_self hδ
  have hsm : IsSmoothEmbedding boundaryModel 𝓘(ℝ, E4) ∞ (radialMap w ε) := hsmall hεball
  let v : ProperSliceSurface S K :=
    { embedding := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (radialMap w ε) hsm
      boundary_eq := radialMap_boundary_eq w ε
      interior_mem := radialMap_interior_mem w ε hε.le
      boundary_mem := fun p hp => by
        change ‖radialMap w ε p‖ = 1
        rw [radialMap_boundary_value w ε p hp]
        exact w.boundary_mem p hp
      neat := radialMap_boundary_mfderiv_ne_zero w ε hε }
  exact ⟨ε, hε, v, (fun _ => rfl), fun p hp => radialMap_boundary_value w ε p hp⟩

/-- Every ordinary proper classical candidate supplies the actual native
candidate of the same topological handle genus. The source carrier is unchanged. -/
theorem classicalSliceCandidate_iff_native (k : KnotHolonomy.Unknotting.KnotType.Knot) (g : ℕ) :
    ClassicalSliceCandidate.{u} k g ↔ SliceGenusCandidate.{u} k g := by
  constructor
  · rintro ⟨w, hg⟩
    obtain ⟨ε, hε, v, hmap, hboundary⟩ := exists_native_regularization w.proper
    exact ⟨⟨w.representative, w.knot_eq, w.surface, v⟩,
      (surface_hasClassicalGenus_iff w.surface g).mp hg⟩
  · exact classicalSliceCandidate_of_native k g

/-- Equality now covers every broad ordinary proper classical surface, including
empty candidate sets; genus is the actual standard topological model index. -/
theorem classicalSliceGenus_eq_native (k : KnotHolonomy.Unknotting.KnotType.Knot) :
    classicalSliceGenus.{u} k = homologicalSliceGenus.{u} k :=
  SurfaceGenusUniverse.candidateInf_eq _ _ (classicalSliceCandidate_iff_native k)

/-- The broad proper and transverse proper classes have the same genus infimum,
proved through actual boundary-fixed regularization. -/
theorem classicalSliceGenus_eq_neat (k : KnotHolonomy.Unknotting.KnotType.Knot) :
    classicalSliceGenus.{u} k = neatClassicalSliceGenus.{u} k :=
  (classicalSliceGenus_eq_native k).trans (neatClassicalSliceGenus_eq_native k).symm

end KnotHolonomy.Handoff20261011.ProperEmbeddingPersistence

