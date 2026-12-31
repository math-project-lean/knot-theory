import KnotHolonomy.ProofExecution20261113.OriginalQuadraticMetricsGlueByASmoothPartition

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalQuadraticMetricsGlueByASmoothPartition

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedMetricDataExtendFromCompatibleLocalQuadratics

section
variable {P : Type} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [IsManifold (𝓡 4) ∞ P]

-- For an open source we can discard the base coordinate after applying
-- the tangent map, obtaining the actual model-space velocity.
set_option maxHeartbeats 900000 in
private theorem chartVelocity (f : P → Model 4) (U : Set P)
    (ho : IsOpen U) (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ f U) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞
      (fun x : TangentBundle (𝓡 4) P => mvfderiv (𝓡 4) f x.proj x.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' U) := by
  have ht := hf.contMDiffOn_tangentMapWithin (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    ho.uniqueMDiffOn
  have hv := contMDiff_snd_tangentBundle_modelSpace (Model 4) 𝓘(ℝ, Model 4) (n := ∞)
  apply (hv.comp_contMDiffOn ht).congr
  intro x hx
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x.proj))
      (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) f x.proj x.2) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x.proj))
      (mfderivWithin (𝓡 4) 𝓘(ℝ, Model 4) f U x.proj x.2)
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hx)]

-- Inverse parametrization gives the Euclidean coordinates. Intersect
-- its domain with the open complement before passing it to the cover.
set_option maxHeartbeats 900000 in
private theorem exteriorChart (K : Set P) (hK : IsClosed K) (a : P) (ha : a ∉ K) :
    ∃ U : Set P, ∃ C : ∀ q : P,
        TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      IsOpen U ∧ a ∈ U ∧
      (∀ q ∈ U, ∀ u v : TangentSpace (𝓡 4) q, C q u v = C q v u) ∧
      (∀ q ∈ U, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < C q u u) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => C t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' U) ∧
      U ⊆ Kᶜ := by
  let c := chartAt (Model 4) a
  have hc : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ c c.source :=
    contMDiffOn_chart (I := 𝓡 4) (x := a)
  have hd : c.MDifferentiable (𝓡 4) 𝓘(ℝ, Model 4) :=
    mdifferentiable_chart (I := 𝓡 4) a
  let D : P → Model 4 →L[ℝ] Model 4 :=
    fun q => mvfderiv (𝓡 4) (⇑c) q
  let C : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
    fun q => show Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ from
      (innerSL ℝ (E := Model 4)).bilinearComp (D q) (D q)
  refine ⟨c.source ∩ Kᶜ, C, c.open_source.inter hK.isOpen_compl,
    ⟨mem_chart_source (Model 4) a, ha⟩, ?_, ?_, ?_, inter_subset_right⟩
  · intro q _ u v
    exact real_inner_comm (D q v) (D q u)
  · intro q hq u hu
    have hi : Injective (D q) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c q)).injective.comp
        (hd.mfderiv_injective (show q ∈ c.source from hq.1))
    exact real_inner_self_pos.mpr (show D q u ≠ 0 from
      fun h => hu (hi (h.trans (map_zero _).symm)))
  · have hv := chartVelocity c c.source c.open_source hc
    have hs := (((innerSL ℝ (E := Model 4)).contDiff.contMDiff.comp_contMDiffOn hv).clm_apply hv)
    exact hs.mono (fun _ hx => hx.1)

end

-- Complete the cover by exterior charts, each of which has empty
-- intersection with the prescribed closed locus. Thus every member of
-- the cover has the required pointwise value wherever it meets K.
set_option maxHeartbeats 900000 in
private theorem extendClosed :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] [T2Space P] [SecondCountableTopology P],
  ∀ (K : Set P), IsClosed K →
  ∀ (b : ∀ q : P, TangentSpace (𝓡 4) q → TangentSpace (𝓡 4) q → ℝ),
    (∀ p ∈ K, ∃ U : Set P, ∃ B : ∀ q : P,
        TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      IsOpen U ∧ p ∈ U ∧
      (∀ q ∈ U, ∀ u v : TangentSpace (𝓡 4) q, B q u v = B q v u) ∧
      (∀ q ∈ U, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < B q u u) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' U) ∧
      ∀ q ∈ K ∩ U, ∀ u v : TangentSpace (𝓡 4) q, B q u v = b q u v) →
    ∃ g : SmoothMetric (n := 4) P,
      ∀ q ∈ K, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v = b q u v := by
  intro P _ _ _ _ _ K hK b hlocal
  classical
  have hcover (p : P) :
    ∃ U : Set P, ∃ B : ∀ q : P,
        TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      IsOpen U ∧ p ∈ U ∧
      (∀ q ∈ U, ∀ u v : TangentSpace (𝓡 4) q, B q u v = B q v u) ∧
      (∀ q ∈ U, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < B q u u) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' U) ∧
      ∀ q ∈ K ∩ U, ∀ u v : TangentSpace (𝓡 4) q, B q u v = b q u v := by
    by_cases hp : p ∈ K
    · exact hlocal p hp
    obtain ⟨U, C, ho, hm, hs, hpos, hsm, hdis⟩ := exteriorChart K hK p hp
    refine ⟨U, C, ho, hm, hs, hpos, hsm, ?_⟩
    intro q hq
    exact False.elim (hdis hq.2 hq.1)
  choose V B ho hm hs hpos hsm hagree using hcover
  have hc : univ ⊆ ⋃ p, V p := by
    intro p _
    exact mem_iUnion.mpr ⟨p, hm p⟩
  obtain ⟨g, hg⟩ :=
    quadratic_metrics_glue_by_a_smooth_partition P P V ho hc B hs hpos hsm
  refine ⟨g, ?_⟩
  intro q hq u v
  exact hg q u v (b q u v) (fun i hi => hagree i q ⟨hq, hi⟩ u v)

-- The choice on the overlap can be made using membership in O₁.
-- Compatibility on the open overlap certifies that the second tensor
-- also gives the chosen data, even at points in K₁ outside K₂.
set_option maxHeartbeats 900000 in
private theorem twoClosedRegions :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] [T2Space P] [SecondCountableTopology P],
  ∀ (K₁ K₂ O₁ O₂ : Set P), IsClosed K₁ → IsClosed K₂ →
    IsOpen O₁ → IsOpen O₂ → K₁ ⊆ O₁ → K₂ ⊆ O₂ →
  ∀ B₁ B₂ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ q ∈ O₁, ∀ u v : TangentSpace (𝓡 4) q, B₁ q u v = B₁ q v u) →
    (∀ q ∈ O₁, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < B₁ q u u) →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B₁ t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O₁) →
    (∀ q ∈ O₂, ∀ u v : TangentSpace (𝓡 4) q, B₂ q u v = B₂ q v u) →
    (∀ q ∈ O₂, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < B₂ q u u) →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B₂ t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O₂) →
    (∀ q ∈ O₁ ∩ O₂, ∀ u v : TangentSpace (𝓡 4) q, B₁ q u v = B₂ q u v) →
    ∃ g : SmoothMetric (n := 4) P,
      (∀ q ∈ K₁, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v = B₁ q u v) ∧
      (∀ q ∈ K₂, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v = B₂ q u v) := by
  intro P _ _ _ _ _ K₁ K₂ O₁ O₂ hc₁ hc₂ ho₁ ho₂ hk₁ hk₂
    B₁ B₂ hs₁ hp₁ hm₁ hs₂ hp₂ hm₂ he
  classical
  let b : ∀ q : P, TangentSpace (𝓡 4) q → TangentSpace (𝓡 4) q → ℝ :=
    fun q u v => if q ∈ O₁ then B₁ q u v else B₂ q u v
  have hb₁ (q : P) (hq : q ∈ O₁) (u v : TangentSpace (𝓡 4) q) :
      b q u v = B₁ q u v := ite_eq_left hq
  have hb₂ (q : P) (hq : q ∈ O₂) (u v : TangentSpace (𝓡 4) q) :
      b q u v = B₂ q u v := by
    by_cases h : q ∈ O₁
    · exact (hb₁ q h u v).trans (he q ⟨h, hq⟩ u v)
    exact ite_eq_right h
  have hg : ∃ g : SmoothMetric (n := 4) P,
      ∀ q ∈ K₁ ∪ K₂, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v = b q u v := by
    apply extendClosed P (K₁ ∪ K₂) (hc₁.union hc₂) b
    intro p hp
    rcases hp with h | h
    · refine ⟨O₁, B₁, ho₁, hk₁ h, hs₁, hp₁, hm₁, ?_⟩
      intro q hq u v
      exact (hb₁ q hq.2 u v).symm
    · refine ⟨O₂, B₂, ho₂, hk₂ h, hs₂, hp₂, hm₂, ?_⟩
      intro q hq u v
      exact (hb₂ q hq.2 u v).symm
  obtain ⟨g, h⟩ := hg
  refine ⟨g, ?_, ?_⟩
  · intro q hq u v
    exact (h q (Or.inl hq) u v).trans (hb₁ q (hk₁ hq) u v)
  · intro q hq u v
    exact (h q (Or.inr hq) u v).trans (hb₂ q (hk₂ hq) u v)

-- Both assertions use the same metric structure. In the second one the
-- topology and smooth atlas are those of the actual open complement.
set_option maxHeartbeats 900000 in
theorem closed_metric_data_extend_from_compatible_local_quadratics :
(∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] [T2Space P] [SecondCountableTopology P],
  ∀ (K : Set P), IsClosed K →
  ∀ (b : ∀ q : P, TangentSpace (𝓡 4) q → TangentSpace (𝓡 4) q → ℝ),
    (∀ p ∈ K, ∃ U : Set P, ∃ B : ∀ q : P,
        TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      IsOpen U ∧ p ∈ U ∧
      (∀ q ∈ U, ∀ u v : TangentSpace (𝓡 4) q, B q u v = B q v u) ∧
      (∀ q ∈ U, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < B q u u) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' U) ∧
      ∀ q ∈ K ∩ U, ∀ u v : TangentSpace (𝓡 4) q, B q u v = b q u v) →
    ∃ g : SmoothMetric (n := 4) P,
      ∀ q ∈ K, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v = b q u v) ∧
(∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (K₁ K₂ O₁ O₂ : Set P), IsClosed K₁ → IsClosed K₂ →
    IsOpen O₁ → IsOpen O₂ → K₁ ⊆ O₁ → K₂ ⊆ O₂ →
  ∀ B₁ B₂ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ q ∈ O₁, ∀ u v : TangentSpace (𝓡 4) q, B₁ q u v = B₁ q v u) →
    (∀ q ∈ O₁, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < B₁ q u u) →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B₁ t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O₁) →
    (∀ q ∈ O₂, ∀ u v : TangentSpace (𝓡 4) q, B₂ q u v = B₂ q v u) →
    (∀ q ∈ O₂, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < B₂ q u u) →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B₂ t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O₂) →
    (∀ q ∈ O₁ ∩ O₂, ∀ u v : TangentSpace (𝓡 4) q, B₁ q u v = B₂ q u v) →
    ∃ g : SmoothMetric (n := 4) P,
      (∀ q ∈ K₁, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v = B₁ q u v) ∧
      (∀ q ∈ K₂, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v = B₂ q u v)) := by
  refine ⟨extendClosed, ?_⟩
  intro K d
  exact twoClosedRegions (ASDGeometry.Complement (CompletionGeometryAssembly.geometryData d))

private theorem checkedExpected :
  (∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] [T2Space P] [SecondCountableTopology P],
  ∀ (K : Set P), IsClosed K →
  ∀ (b : ∀ q : P, TangentSpace (𝓡 4) q → TangentSpace (𝓡 4) q → ℝ),
    (∀ p ∈ K, ∃ U : Set P, ∃ B : ∀ q : P,
        TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      IsOpen U ∧ p ∈ U ∧
      (∀ q ∈ U, ∀ u v : TangentSpace (𝓡 4) q, B q u v = B q v u) ∧
      (∀ q ∈ U, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < B q u u) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' U) ∧
      ∀ q ∈ K ∩ U, ∀ u v : TangentSpace (𝓡 4) q, B q u v = b q u v) →
    ∃ g : SmoothMetric (n := 4) P,
      ∀ q ∈ K, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v = b q u v) ∧
(∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (K₁ K₂ O₁ O₂ : Set P), IsClosed K₁ → IsClosed K₂ →
    IsOpen O₁ → IsOpen O₂ → K₁ ⊆ O₁ → K₂ ⊆ O₂ →
  ∀ B₁ B₂ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ q ∈ O₁, ∀ u v : TangentSpace (𝓡 4) q, B₁ q u v = B₁ q v u) →
    (∀ q ∈ O₁, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < B₁ q u u) →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B₁ t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O₁) →
    (∀ q ∈ O₂, ∀ u v : TangentSpace (𝓡 4) q, B₂ q u v = B₂ q v u) →
    (∀ q ∈ O₂, ∀ u : TangentSpace (𝓡 4) q, u ≠ 0 → 0 < B₂ q u u) →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B₂ t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O₂) →
    (∀ q ∈ O₁ ∩ O₂, ∀ u v : TangentSpace (𝓡 4) q, B₁ q u v = B₂ q u v) →
    ∃ g : SmoothMetric (n := 4) P,
      (∀ q ∈ K₁, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v = B₁ q u v) ∧
      (∀ q ∈ K₂, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v = B₂ q u v)) := closed_metric_data_extend_from_compatible_local_quadratics

end KnotHolonomy.ProofExecution20261113.OriginalClosedMetricDataExtendFromCompatibleLocalQuadratics
