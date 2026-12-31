import Mathlib.Geometry.Manifold.Immersion

/-!
Actual local charts for post-composition by a smooth ambient partial homeomorphism.
The source model is arbitrary; in particular its boundary range is not replaced by an
open Euclidean set. All normal forms below are asserted on the actual extended target.
-/

noncomputable section

open Function Set
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.Handoff20261011.ProperEmbeddingPersistenceLocalCharts

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Type v} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f g : M → A} {p : M}

/-- The actual normal form of a strong immersion is injective on its chart source. -/
theorem immersionAtOfComplement_injOn_domChart
    (hf : Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ f p) :
    InjOn f hf.domChart.source := by
  intro x hx y hy hxy
  have hnx := hf.writtenInCharts ((hf.domChart.extend I).map_source (by simpa using hx))
  have hny := hf.writtenInCharts ((hf.domChart.extend I).map_source (by simpa using hy))
  simp only [Function.comp_apply, hf.domChart.extend_left_inv hx] at hnx
  simp only [Function.comp_apply, hf.domChart.extend_left_inv hy] at hny
  have hpair : ((hf.domChart.extend I) x, (0 : F)) =
      ((hf.domChart.extend I) y, (0 : F)) := by
    apply hf.equiv.injective
    rw [← hnx, ← hny, hxy]
  have hchart := congrArg Prod.fst hpair
  exact (hf.domChart.extend I).injOn (by simpa using hx) (by simpa using hy) hchart

/-- A smooth ambient partial homeomorphism supplies an actual target chart after composition. -/
theorem immersionAtOfComplement_comp_openPartialHomeomorph
    (hf : Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ f p)
    (d : OpenPartialHomeomorph A A)
    (hd : ContDiffOn ℝ ∞ d d.source)
    (hdi : ContDiffOn ℝ ∞ d.symm d.target)
    (hp : f p ∈ d.source) :
    Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ (d ∘ f) p := by
  obtain ⟨s, hs, hsopen, hps⟩ := mem_nhds_iff.mp <|
    hf.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hp)
  let φ := hf.domChart.restr s
  let ψ := d.symm.trans hf.codChart
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts hf.equiv φ ψ
  · simpa [φ, hsopen.interior_eq] using ⟨hf.mem_domChart_source, hps⟩
  · change d (f p) ∈ d.target ∩ d.symm ⁻¹' hf.codChart.source
    exact ⟨d.map_source hp, by simpa only [mem_preimage, d.left_inv hp] using hf.mem_codChart_source⟩
  · exact restr_mem_maximalAtlas (contDiffGroupoid ∞ I) hf.domChart_mem_maximalAtlas hsopen
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas hf.codChart_mem_maximalAtlas).comp
        ((contMDiffOn_iff_contDiffOn.mpr hdi).mono (fun _ hz => hz.1))
        (fun _ hz => hz.2)
    · exact (contMDiffOn_iff_contDiffOn.mpr hd).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hf.codChart_mem_maximalAtlas).mono
          (fun _ hz => hz.1)) (fun _ hz => hz.2)
  · intro q hq
    have hq' : q ∈ hf.domChart.source ∩ s := by
      simpa [φ, hsopen.interior_eq] using hq
    have hqd : f q ∈ d.source := hs hq'.2
    change d (f q) ∈ d.target ∩ d.symm ⁻¹' hf.codChart.source
    exact ⟨d.map_source hqd, by
      simpa only [mem_preimage, d.left_inv hqd] using hf.source_subset_preimage_source hq'.1⟩
  · intro z hz
    have hzsource : (φ.extend I).symm z ∈ φ.source := by
      simpa using (φ.extend I).map_target hz
    have hzsource' : (hf.domChart.extend I).symm z ∈ hf.domChart.source ∩ s := by
      simpa [φ, hsopen.interior_eq, OpenPartialHomeomorph.extend_coe_symm]
        using hzsource
    have hzold : z ∈ (hf.domChart.extend I).target := by
      rw [OpenPartialHomeomorph.extend_target] at hz ⊢
      simpa only [φ, OpenPartialHomeomorph.restr_target, mem_inter_iff, mem_preimage]
        using ⟨hz.1.1, hz.2⟩
    have hzd : f ((hf.domChart.extend I).symm z) ∈ d.source := hs hzsource'.2
    change hf.codChart (d.symm (d (f ((hf.domChart.extend I).symm z)))) = hf.equiv (z, 0)
    rw [d.left_inv hzd]
    exact hf.writtenInCharts hzold

/-- Equality on a genuine neighborhood transfers the actual immersion chart. -/
theorem immersionAtOfComplement_comp_openPartialHomeomorph_congr
    (hf : Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ f p)
    (d : OpenPartialHomeomorph A A)
    (hd : ContDiffOn ℝ ∞ d d.source)
    (hdi : ContDiffOn ℝ ∞ d.symm d.target)
    (hp : f p ∈ d.source) (hfg : (d ∘ f) =ᶠ[𝓝 p] g) :
    Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ g p :=
  (immersionAtOfComplement_comp_openPartialHomeomorph hf d hd hdi hp).congr_of_eventuallyEq hfg

/-- The same actual normal-form charts work at every point of their source, with the same F. -/
theorem immersionAtOfComplement_on_domChart
    (hf : Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ f p)
    {q : M} (hq : q ∈ hf.domChart.source) :
    Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ f q :=
  Manifold.IsImmersionAtOfComplement.mk_of_charts hf.equiv hf.domChart hf.codChart
    hq (hf.source_subset_preimage_source hq) hf.domChart_mem_maximalAtlas
    hf.codChart_mem_maximalAtlas hf.source_subset_preimage_source hf.writtenInCharts

/-- A genuine open equality patch yields uniform strong immersion and near-pair injectivity.
The complement F is preserved and no persistence property of g is assumed. -/
theorem exists_open_patch_of_ambient_composition
    (hf : Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ f p)
    (d : OpenPartialHomeomorph A A)
    (hd : ContDiffOn ℝ ∞ d d.source)
    (hdi : ContDiffOn ℝ ∞ d.symm d.target)
    (hp : f p ∈ d.source) {W : Set M} (hW : IsOpen W) (hpW : p ∈ W)
    (hfg : EqOn g (d ∘ f) W) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ V ⊆ f ⁻¹' d.source ∧
      (∀ q ∈ V, Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ g q) ∧ InjOn g V := by
  let V := (hf.domChart.source ∩ f ⁻¹' d.source) ∩ W
  have hV : IsOpen V :=
    (hf.continuousOn.isOpen_inter_preimage hf.domChart.open_source d.open_source).inter hW
  refine ⟨V, hV, ⟨⟨hf.mem_domChart_source, hp⟩, hpW⟩,
    (fun _ hq => hq.2), (fun _ hq => hq.1.2), ?_, ?_⟩
  · intro q hq
    apply immersionAtOfComplement_comp_openPartialHomeomorph_congr
      (immersionAtOfComplement_on_domChart hf hq.1.1) d hd hdi hq.1.2
    exact Filter.eventually_of_mem (hV.mem_nhds hq) (fun z hz => (hfg hz.2).symm)
  · intro q hq r hr hqr
    apply immersionAtOfComplement_injOn_domChart hf hq.1.1 hr.1.1
    apply d.injOn hq.1.2 hr.1.2
    change (d ∘ f) q = (d ∘ f) r
    exact (hfg hq.2).symm.trans (hqr.trans (hfg hr.2))

/-- Near-pair injectivity on a specified common patch requires only actual map equality
and inclusion in the two genuine chart sources. Smoothness is not needed for this part. -/
theorem injOn_of_eqOn_ambient_composition
    (hf : Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ f p)
    (d : OpenPartialHomeomorph A A) {W : Set M}
    (hWdom : W ⊆ hf.domChart.source) (hWambient : W ⊆ f ⁻¹' d.source)
    (hfg : EqOn g (d ∘ f) W) : InjOn g W := by
  intro q hq r hr hqr
  apply immersionAtOfComplement_injOn_domChart hf (hWdom hq) (hWdom hr)
  apply d.injOn (hWambient hq) (hWambient hr)
  change (d ∘ f) q = (d ∘ f) r
  exact (hfg hq).symm.trans (hqr.trans (hfg hr))

/-- Strong immersion, preserving the fixed complement, on a specified common open patch. -/
theorem immersionAtOfComplement_on_eqOn_ambient_patch
    (hf : Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ f p)
    (d : OpenPartialHomeomorph A A)
    (hd : ContDiffOn ℝ ∞ d d.source) (hdi : ContDiffOn ℝ ∞ d.symm d.target)
    {W : Set M} (hW : IsOpen W)
    (hWdom : W ⊆ hf.domChart.source) (hWambient : W ⊆ f ⁻¹' d.source)
    (hfg : EqOn g (d ∘ f) W) :
    ∀ q ∈ W, Manifold.IsImmersionAtOfComplement F I 𝓘(ℝ, A) ∞ g q := by
  intro q hq
  apply immersionAtOfComplement_comp_openPartialHomeomorph_congr
    (immersionAtOfComplement_on_domChart hf (hWdom hq)) d hd hdi (hWambient hq)
  exact Filter.eventually_of_mem (hW.mem_nhds hq) (fun z hz => (hfg hz).symm)

/-- Complement-free version of chart-source injectivity. -/
theorem immersionAt_injOn_domChart
    (hf : Manifold.IsImmersionAt I 𝓘(ℝ, A) ∞ f p) :
    InjOn f hf.domChart.source :=
  immersionAtOfComplement_injOn_domChart hf.isImmersionAtOfComplement_complement

/-- Complement-free wrapper around the actual chart construction. -/
theorem immersionAt_comp_openPartialHomeomorph
    (hf : Manifold.IsImmersionAt I 𝓘(ℝ, A) ∞ f p)
    (d : OpenPartialHomeomorph A A)
    (hd : ContDiffOn ℝ ∞ d d.source)
    (hdi : ContDiffOn ℝ ∞ d.symm d.target) (hp : f p ∈ d.source) :
    Manifold.IsImmersionAt I 𝓘(ℝ, A) ∞ (d ∘ f) p :=
  (immersionAtOfComplement_comp_openPartialHomeomorph
    hf.isImmersionAtOfComplement_complement d hd hdi hp).isImmersionAt

/-- Complement-free equality-on-neighborhood wrapper. -/
theorem immersionAt_comp_openPartialHomeomorph_congr
    (hf : Manifold.IsImmersionAt I 𝓘(ℝ, A) ∞ f p)
    (d : OpenPartialHomeomorph A A)
    (hd : ContDiffOn ℝ ∞ d d.source)
    (hdi : ContDiffOn ℝ ∞ d.symm d.target)
    (hp : f p ∈ d.source) (hfg : (d ∘ f) =ᶠ[𝓝 p] g) :
    Manifold.IsImmersionAt I 𝓘(ℝ, A) ∞ g p :=
  (immersionAt_comp_openPartialHomeomorph hf d hd hdi hp).congr_of_eventuallyEq hfg

end KnotHolonomy.Handoff20261011.ProperEmbeddingPersistenceLocalCharts
