import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartHasItsTrueWithinJacobian

open private physicalCoord physicalCoord_smooth_at physicalCoord_total_deriv
  physicalCoord_forward_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open private chartLift from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral

local notation "E" => Model 2
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart

section Core
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold
local notation "P" => PuncturedSource d
local notation "S" => Completion.Surface d

-- The extension parameter is immaterial on the literal planar representative.
-- This also fixes the image before making any differentiability argument.
private theorem literal_patch
    (a : S) (p₀ : P) (C : Set P)
    (hC : MeasurableSet C) (hc : C ⊆ goodCorePatch d a) :
    let τ := properSourceTotalization d p₀
    let U := (Subtype.val : P → E) '' C
    let θ := physicalCoord d a ∘ τ
    MeasurableSet U ∧ U ⊆ P ∧
    (∀ x ∈ U, τ x ∈ C ∧ (τ x : E) = x) ∧
    θ '' U = physicalCoord d a '' C ∧
    θ '' U ⊆ (χ d a).source ∧
    (∀ x ∈ U, χ d a (θ x) = Completion.surfaceCore d (τ x)) ∧
    InjOn θ U := by
  let τ := properSourceTotalization d p₀
  let U := (Subtype.val : P → E) '' C
  let θ := physicalCoord d a ∘ τ
  have hτ : ∀ x ∈ U, τ x ∈ C ∧ (τ x : E) = x := by
    rintro _ ⟨p, hp, rfl⟩
    change properSourceTotalization d p₀ p ∈ C ∧
      (properSourceTotalization d p₀ p : E) = p.val
    rw [properSourceTotalization_coe]
    exact ⟨hp, rfl⟩
  have him : θ '' U = physicalCoord d a '' C := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨τ x, (hτ x hx).1, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p.val, ⟨p, hp, rfl⟩,
        congrArg (physicalCoord d a) (properSourceTotalization_coe d p₀ p)⟩
  have htarget : ∀ x ∈ U, Completion.surfaceCore d (τ x) ∈ (χ d a).target :=
    fun x hx => hc (hτ x hx).1
  have hforward : ∀ x ∈ U, χ d a (θ x) = Completion.surfaceCore d (τ x) :=
    fun x hx => (χ d a).right_inv (htarget x hx)
  refine ⟨(properSourceInclusion_measurableEmbedding d).measurableSet_image' hC,
    ?_, hτ, him, ?_, hforward, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    exact p.property
  · rintro _ ⟨x, hx, rfl⟩
    exact (χ d a).map_target (htarget x hx)
  · intro x hx y hy hxy
    have hs : Completion.surfaceCore d (τ x) = Completion.surfaceCore d (τ y) :=
      (hforward x hx).symm.trans ((congrArg (χ d a) hxy).trans (hforward y hy))
    have he : τ x = τ y :=
      (CompletionSeamTopology.completion_core_embeddings d).2.1.injective hs
    exact (hτ x hx).2.symm.trans ((congrArg Subtype.val he).trans (hτ y hy).2)

-- First differentiate on the full punctured source. The measurable subset can
-- have empty interior, so its own chosen fderivWithin need not be this map.
private theorem literal_derivative
    (a : S) (p₀ : P) (U : Set E) (hu : U ⊆ P)
    (ha : ∀ x ∈ U, properSourceTotalization d p₀ x ∈ goodCorePatch d a) :
    let τ := properSourceTotalization d p₀
    let θ := physicalCoord d a ∘ τ
    let D := fun p : P => (mvfderiv (𝓡∂ 2) (physicalCoord d a) p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    ∀ x ∈ U, HasFDerivWithinAt θ (D (τ x)) P x ∧
      HasFDerivWithinAt θ (D (τ x)) U x := by
  intro τ θ D x hx
  have ht := properSourceTotalization_contMDiffOn d p₀ x (hu hx)
  have hg := physicalCoord_smooth_at d a (ha x hx)
  have hcd : ContDiffWithinAt ℝ ∞ θ P x :=
    (hg.comp_contMDiffWithinAt x ht).contDiffWithinAt
  have hfd : fderivWithin ℝ θ P x = D (τ x) := by
    apply ContinuousLinearMap.ext
    intro w
    exact physicalCoord_total_deriv d a p₀ x (hu hx) (ha x hx) w
  have hd := (hcd.differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [hfd] at hd
  exact ⟨hd, hd.mono hu⟩

-- Forward differentiation recovers the immersion on every tangent vector,
-- including at the two boundary components. Thus the actual density is positive.
private theorem recover_immersion
    (a : S) (p : P) (hp : p ∈ goodCorePatch d a) :
    let y := physicalCoord d a p
    let D := (mvfderiv (𝓡∂ 2) (physicalCoord d a) p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    (∀ w : E, chartLift d a y (D w) =
      mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
        ((properSourceInclusionEquiv d p).symm w)) ∧
    Injective D ∧ Surjective D ∧ 0 < |D.det| := by
  intro y D
  let W := (properSourceInclusionEquiv d p).symm
  let L := mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
  have hL : Injective L :=
    (G₀ d).surfaceCore_immersion.mfderiv_injective (by simp) p
  have hrec : ∀ w : E, chartLift d a y (D w) = L (W w) :=
    fun w => physicalCoord_forward_inverse d a p hp (W w)
  have hi : Injective D := by
    intro u v huv
    apply W.injective
    apply hL
    exact (hrec u).symm.trans ((congrArg (chartLift d a y) huv).trans (hrec v))
  have hs : Surjective D := by
    exact (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi
  let e := LinearEquiv.ofBijective D.toLinearMap ⟨hi, hs⟩
  have hn : D.det ≠ 0 := e.isUnit_det'.ne_zero
  exact ⟨hrec, hi, hs, abs_pos.mpr hn⟩

end Core

-- The normal variable is left fixed. Work on the product itself instead of
-- assuming a family of integrable slices. This includes arbitrary measurable
-- truncations of the disk and does not require their boundaries to be smooth.
private theorem product_derivative
    (θ : E → E) (L : E → E →L[ℝ] E) (U T : Set E)
    (hU : MeasurableSet U) (hT : MeasurableSet T)
    (hi : InjOn θ U)
    (hd : ∀ x ∈ U, HasFDerivWithinAt θ (L x) U x) :
    let Φ := Prod.map θ (id : E → E)
    let A := fun z : E × E => (L z.1).prodMap (ContinuousLinearMap.id ℝ E)
    MeasurableSet (U ×ˢ T) ∧
    Φ '' (U ×ˢ T) = (θ '' U) ×ˢ T ∧
    InjOn Φ (U ×ˢ T) ∧
    (∀ z ∈ U ×ˢ T, HasFDerivWithinAt Φ (A z) (U ×ˢ T) z) ∧
    (∀ z, (A z).det = (L z.1).det) := by
  intro Φ A
  refine ⟨hU.prod hT, ?_, ?_, ?_, ?_⟩
  · change Prod.map θ (id : E → E) '' (U ×ˢ T) = _
    rw [Set.prodMap_image_prod, Set.image_id]
  · intro z hz w hw he
    have hfirst := congrArg Prod.fst he
    have hsecond := congrArg Prod.snd he
    exact Prod.ext (hi hz.1 hw.1 hfirst) hsecond
  · intro z hz
    have hp : Prod.fst '' (U ×ˢ T) ⊆ U := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw.1
    have h₁ := (hd z.1 hz.1).mono hp
    have h₂ : HasFDerivWithinAt (id : E → E) (ContinuousLinearMap.id ℝ E)
        (Prod.snd '' (U ×ˢ T)) z.2 :=
      (hasFDerivAt_id z.2).hasFDerivWithinAt
    exact HasFDerivWithinAt.prodMap (p := z) h₁ h₂
  · intro z
    have hlin : (A z).toLinearMap =
        LinearMap.prodMap (L z.1).toLinearMap (LinearMap.id : E →ₗ[ℝ] E) := rfl
    change LinearMap.det (A z).toLinearMap = LinearMap.det (L z.1).toLinearMap
    rw [hlin, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

-- Restrict the actual area before taking products. Sigma finiteness follows
-- by pulling the spanning sets back from the planar reference measure.
private theorem restricted_area
    {K : Representative} (d : ImmersedDisk K) (C : Set (PuncturedSource d))
    (hU : MeasurableSet ((Subtype.val : PuncturedSource d → E) '' C))
    (hu : (Subtype.val : PuncturedSource d → E) '' C ⊆ PuncturedSource d) :
    let ι := (Subtype.val : PuncturedSource d → E)
    let μ := properSourceAreaMeasure d
    Measure.map ι (μ.restrict C) = volume.restrict (ι '' C) ∧
    ∀ T : Set E,
      Measure.map (Prod.map ι (id : E → E))
        ((μ.prod volume).restrict (C ×ˢ T)) =
      volume.restrict ((ι '' C) ×ˢ T) := by
  intro ι μ
  have he : MeasurableEmbedding ι := properSourceInclusion_measurableEmbedding d
  have hm : Measure.map ι μ = volume.restrict (PuncturedSource d) :=
    actual_current_source_measure_pushes_to_its_literal_punctured_plane d
  have hσ : SigmaFinite (Measure.map ι μ) := by
    rw [hm]
    infer_instance
  let _ : SigmaFinite μ := SigmaFinite.of_map μ he.measurable.aemeasurable hσ
  have hpre : ι ⁻¹' (ι '' C) = C := he.injective.preimage_image C
  have hbase : Measure.map ι (μ.restrict C) = volume.restrict (ι '' C) := by
    calc
      _ = Measure.map ι (μ.restrict (ι ⁻¹' (ι '' C))) := by rw [hpre]
      _ = (Measure.map ι μ).restrict (ι '' C) :=
        (Measure.restrict_map he.measurable hU).symm
      _ = volume.restrict (ι '' C) := by
        rw [hm, Measure.restrict_restrict_of_subset hu]
  refine ⟨hbase, ?_⟩
  intro T
  change Measure.map (Prod.map ι (id : E → E))
      ((μ.prod (volume : Measure E)).restrict (C ×ˢ T)) =
    ((volume : Measure E).prod (volume : Measure E)).restrict ((ι '' C) ×ˢ T)
  rw [← Measure.prod_restrict, ← Measure.prod_restrict,
    ← Measure.map_prod_map _ _ he.measurable measurable_id, Measure.map_id, hbase]

-- Positivity inside the patch suffices for reflection of null sets. The
-- determinant outside it need not describe a coordinate map at all.
private theorem reflect_null
    {X Y : Type} [MeasurableSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [Measure.IsAddHaarMeasure ν]
    (C : Set X) (U : Set Y) (ι : X → Y)
    (he : MeasurableEmbedding ι)
    (hm : Measure.map ι (μ.restrict C) = ν.restrict U)
    (f : Y → Y) (L : Y → Y →L[ℝ] Y)
    (hU : MeasurableSet U) (hi : InjOn f U)
    (hd : ∀ y ∈ U, HasFDerivWithinAt f (L y) U y)
    (hp : ∀ y ∈ U, 0 < |(L y).det|) :
    ν (f '' U) = 0 ↔ μ C = 0 := by
  have hmap : ν.restrict U = 0 ↔ μ C = 0 := by
    rw [← hm, Measure.map_eq_zero_iff he.measurable.aemeasurable,
      Measure.restrict_eq_zero]
  have harea := lintegral_abs_det_fderiv_eq_addHaar_image ν hU hd hi
  have hmeas := aemeasurable_ofReal_abs_det_fderivWithin ν hU hd
  constructor
  · intro h
    have hz := (lintegral_eq_zero_iff' hmeas).mp (harea.trans h)
    have hempty : ∀ᵐ _y ∂ν.restrict U, False := by
      filter_upwards [ae_restrict_mem hU, hz] with y hy hyz
      exact (ENNReal.ofReal_pos.mpr (hp y hy)).ne' hyz
    exact hmap.mp (ae_eq_bot.mp (eventually_false_iff_eq_bot.mp hempty))
  · intro h
    rw [← harea, hmap.mpr h]
    simp

/- The completed chart on the true core has a nondegenerate within derivative.
The product version keeps the same Jacobian on every normal slice. -/
set_option maxHeartbeats 5000000 in
theorem physical_core_chart_has_its_true_within_jacobian :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (p₀ : PuncturedSource d)
      (C : Set (PuncturedSource d)), MeasurableSet C → C ⊆ goodCorePatch d a →
    let e := CompletionOrientedNormalFrame.surfaceChart d a
    let q := e.symm ∘ Completion.surfaceCore d
    let τ := properSourceTotalization d p₀
    let θ := q ∘ τ
    let U := (Subtype.val : PuncturedSource d → Model 2) '' C
    let D := fun p : PuncturedSource d => (mvfderiv (𝓡∂ 2) q p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    MeasurableSet U ∧ U ⊆ PuncturedSource d ∧
    (∀ x ∈ U, τ x ∈ C ∧ (τ x : Model 2) = x) ∧
    θ '' U = q '' C ∧ θ '' U ⊆ e.source ∧
    (∀ x ∈ U, e (θ x) = Completion.surfaceCore d (τ x)) ∧
    InjOn θ U ∧
    (∀ x ∈ U, HasFDerivWithinAt θ (D (τ x)) (PuncturedSource d) x) ∧
    (∀ x ∈ U, HasFDerivWithinAt θ (D (τ x)) U x) ∧
    MeasurableSet (θ '' U) ∧
    (∀ p ∈ C, ∀ w : Model 2,
      mfderiv 𝓘(ℝ,Model 2) (𝓡 2) e (q p)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (q p)).symm (D p w)) =
      mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
        ((properSourceInclusionEquiv d p).symm w)) ∧
    (∀ p ∈ C, Injective (D p) ∧ Surjective (D p) ∧ 0 < |(D p).det|) ∧
    MeasurableEmbedding (U.domRestrict θ) ∧
    (volume (θ '' U) = 0 ↔ properSourceAreaMeasure d C = 0) ∧
    Measure.map (Subtype.val : PuncturedSource d → Model 2)
      ((properSourceAreaMeasure d).restrict C) = volume.restrict U ∧
    Measure.map θ ((volume.restrict U).withDensity
      (fun x => ENNReal.ofReal |(D (τ x)).det|)) = volume.restrict (θ '' U) ∧
    ∀ T : Set (Model 2), MeasurableSet T →
      let Φ := Prod.map θ (id : Model 2 → Model 2)
      let A := fun z : Model 2 × Model 2 =>
        (D (τ z.1)).prodMap (ContinuousLinearMap.id ℝ (Model 2))
      MeasurableSet (U ×ˢ T) ∧
      Φ '' (U ×ˢ T) = (θ '' U) ×ˢ T ∧
      InjOn Φ (U ×ˢ T) ∧
      (∀ z ∈ U ×ˢ T, HasFDerivWithinAt Φ (A z) (U ×ˢ T) z) ∧
      MeasurableEmbedding ((U ×ˢ T).domRestrict Φ) ∧
      (volume ((θ '' U) ×ˢ T) = 0 ↔
        ((properSourceAreaMeasure d).prod (volume : Measure (Model 2))) (C ×ˢ T) = 0) ∧
      Measure.map (Prod.map (Subtype.val : PuncturedSource d → Model 2)
        (id : Model 2 → Model 2))
        (((properSourceAreaMeasure d).prod volume).restrict (C ×ˢ T)) =
        volume.restrict (U ×ˢ T) ∧
      Measure.map Φ ((volume.restrict (U ×ˢ T)).withDensity
        (fun z => ENNReal.ofReal |(A z).det|)) =
        volume.restrict ((θ '' U) ×ˢ T) ∧
      (∀ z, (A z).det = (D (τ z.1)).det) := by
  intro K d
  let G := G₀ d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro a p₀ C hC hc
  let e := χ d a
  let q := e.symm ∘ Completion.surfaceCore d
  let τ := properSourceTotalization d p₀
  let θ := q ∘ τ
  let U := (Subtype.val : PuncturedSource d → E) '' C
  let D := fun p : PuncturedSource d => (mvfderiv (𝓡∂ 2) q p).comp
    (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
  obtain ⟨hU, hu, hτ, him, hs, hf, hi⟩ := literal_patch d a p₀ C hC hc
  have ha : ∀ x ∈ U, τ x ∈ goodCorePatch d a :=
    fun x hx => hc (hτ x hx).1
  have hd := literal_derivative d a p₀ U hu ha
  have hdU : ∀ x ∈ U, HasFDerivWithinAt θ (D (τ x)) U x :=
    fun x hx => (hd x hx).2
  have hB : MeasurableSet (θ '' U) :=
    measurable_image_of_fderivWithin hU hdU hi
  obtain ⟨hmap, hprod⟩ := restricted_area d C hU hu
  have hpos : ∀ x ∈ U, 0 < |(D (τ x)).det| :=
    fun x hx => (recover_immersion d a (τ x) (ha x hx)).2.2.2
  have hEmb : MeasurableEmbedding (U.domRestrict θ) :=
    measurableEmbedding_of_fderivWithin hU hdU hi
  have hn := reflect_null (properSourceAreaMeasure d) volume C U
    (Subtype.val : PuncturedSource d → E) (properSourceInclusion_measurableEmbedding d)
    hmap θ (fun x => D (τ x)) hU hi hdU hpos
  refine ⟨hU, hu, hτ, him, hs, hf, hi, fun x hx => (hd x hx).1, hdU, hB,
    ?_, ?_, hEmb, hn, hmap, ?_, ?_⟩
  · intro p hp w
    exact (recover_immersion d a p (hc hp)).1 w
  · intro p hp
    exact (recover_immersion d a p (hc hp)).2
  · exact map_withDensity_abs_det_fderiv_eq_addHaar volume hU.nullMeasurableSet hdU hi
  · intro T hT
    obtain ⟨hm, hEq, hInj, hDer, hDet⟩ :=
      product_derivative θ (fun x => D (τ x)) U T hU hT hi hdU
    let Φ := Prod.map θ (id : E → E)
    let A := fun z : E × E => (D (τ z.1)).prodMap (ContinuousLinearMap.id ℝ E)
    have hp : ∀ z ∈ U ×ˢ T, 0 < |(A z).det| := by
      intro z hz
      exact (congrArg (fun t : ℝ => 0 < |t|) (hDet z)).mpr (hpos z.1 hz.1)
    let _ : Measure.IsAddHaarMeasure (volume : Measure (E × E)) :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure E) (volume : Measure E)
    have hnull := reflect_null ((properSourceAreaMeasure d).prod (volume : Measure E))
      volume (C ×ˢ T) (U ×ˢ T) (Prod.map (Subtype.val : PuncturedSource d → E) (id : E → E))
      ((properSourceInclusion_measurableEmbedding d).prodMap MeasurableEmbedding.id)
      (hprod T) Φ A hm hInj hDer hp
    have hnull' : volume ((θ '' U) ×ˢ T) = 0 ↔
        ((properSourceAreaMeasure d).prod (volume : Measure E)) (C ×ˢ T) = 0 := by
      rw [← hEq]
      exact hnull
    refine ⟨hm, hEq, hInj, hDer, measurableEmbedding_of_fderivWithin hm hDer hInj,
      hnull', hprod T, ?_, hDet⟩
    have hpush := map_withDensity_abs_det_fderiv_eq_addHaar volume
      hm.nullMeasurableSet hDer hInj
    rw [hEq] at hpush
    exact hpush

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartHasItsTrueWithinJacobian
