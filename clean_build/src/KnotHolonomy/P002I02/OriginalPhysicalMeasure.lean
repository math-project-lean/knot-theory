import KnotHolonomy.FullContracts20261013.ASDSetup
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
P002 / C0306-048: extend the original physical measure to the same full
completed ambient space by the literal complement inclusion. No density,
reference measure, or local-finiteness premise is introduced.

The original measure is recovered exactly by comap. Every full-space
integral is exactly the original complement integral, and the original
singular surface has zero extended measure. This module does not claim
finite measure on compact sets meeting the singular surface.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

local instance originalAmbientMeasurableSpace :
    MeasurableSpace (Completion.Ambient d) := borel _

local instance originalComplementMeasurableSpace (G : Completion.Geometry d) :
    MeasurableSpace (ASDGeometry.Complement G) := borel _

local instance originalComplementBorelSpace (G : Completion.Geometry d) :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

local instance originalAmbientBorelSpace : BorelSpace (Completion.Ambient d) := ⟨rfl⟩

/-- The literal original inclusion, named to retain the original complement
Borel instance during elaboration. Its point map is exactly `Subtype.val`. -/
def originalInclusion : ASDGeometry.Complement S.completion → Completion.Ambient d :=
  Subtype.val

/-- The literal density from the original metric-volume law, with no
independently supplied function. -/
def originalChartDensity (a : ASDGeometry.Complement S.completion) (z : Model 4) : ℝ :=
  Real.sqrt (ASDGeometry.chartMetricGram S.completion S.metricData.metric a z).det

theorem originalChartDensity_continuousOn (a : ASDGeometry.Complement S.completion) :
    ContinuousOn (originalChartDensity S a) (extChartAt (𝓡 4) a).target := by
  have hGram : ContinuousOn (ASDGeometry.chartMetricGram S.completion S.metricData.metric a)
      (extChartAt (𝓡 4) a).target := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (S.metricData.metric.coefficients_smooth a i j).continuousOn
  exact Real.continuous_sqrt.comp_continuousOn
    (continuous_id.matrix_det.comp_continuousOn hGram)

/-- Local finiteness on the ORIGINAL regular complement is a theorem of the
original smooth metric and `hS.volume`. It is not an extra analytic premise. -/
theorem originalMeasure_locallyFinite (hS : S.GeometryConditions) :
    IsLocallyFiniteMeasure S.measure := by
  constructor
  intro a
  let e := extChartAt (𝓡 4) a
  obtain ⟨r, hr, hsub⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (e a) r ⊆ e.target :=
    Metric.nhds_basis_closedBall.mem_iff.mp (extChartAt_target_mem_nhds (I := 𝓡 4) a)
  let k := Metric.closedBall (e a) r
  have hk : IsCompact k := isCompact_closedBall (e a) r
  have hsrc : MeasurableSet e.source := (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet
  have he : AEMeasurable e (S.measure.restrict e.source) :=
    (continuousOn_extChartAt (I := 𝓡 4) a).aemeasurable hsrc
  have hInt : IntegrableOn (originalChartDensity S a) k volume :=
    ContinuousOn.integrableOn_compact hk ((originalChartDensity_continuousOn S a).mono hsub)
  refine ⟨e.source ∩ e ⁻¹' k, ?_, ?_⟩
  · exact Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓡 4) a)
      ((continuousAt_extChartAt (I := 𝓡 4) a).preimage_mem_nhds
        (Metric.closedBall_mem_nhds (e a) hr))
  · calc
      S.measure (e.source ∩ e ⁻¹' k) = (Measure.map e (S.measure.restrict e.source)) k := by
        rw [Measure.map_apply_of_aemeasurable he hk.measurableSet,
          Measure.restrict_apply' hsrc, Set.inter_comm]
      _ = (((volume : Measure (Model 4)).withDensity
          (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict e.target) k := by
        exact congrArg (fun μ : Measure (Model 4) => μ k) (hS.volume a)
      _ = ∫⁻ z in k, ENNReal.ofReal (originalChartDensity S a z) := by
        rw [Measure.restrict_apply hk.measurableSet, Set.inter_eq_left.mpr hsub,
          withDensity_apply _ hk.measurableSet]
      _ < ∞ := hInt.setLIntegral_lt_top

/-- The original physical measure is finite on every compact subset of its
original regular-complement carrier. No statement about full-axis compact
sets is inferred from this theorem. -/
theorem originalMeasure_finiteOnCompacts (hS : S.GeometryConditions) :
    IsFiniteMeasureOnCompacts S.measure := by
  let := originalMeasure_locallyFinite S hS
  infer_instance

/-- The literal original open-complement inclusion is a measurable embedding
for the original Borel structures. -/
theorem originalInclusion_measurableEmbedding :
    MeasurableEmbedding
      (originalInclusion S) :=
  by
  have h : Topology.IsOpenEmbedding (originalInclusion S) :=
    S.completion.complementOpen.isOpenEmbedding'
  exact h.measurableEmbedding

/-- The unique chosen extension here is the pushforward of the original
`S.measure`, using the literal inclusion into the original completion. -/
def originalFullMeasure : Measure (Completion.Ambient d) :=
  Measure.map (originalInclusion S)
    S.measure

/-- Exact measure identity, even on nonmeasurable sets, because the inclusion
is a measurable embedding. -/
theorem originalFullMeasure_apply (t : Set (Completion.Ambient d)) :
    originalFullMeasure S t =
      S.measure ((originalInclusion S)
        ⁻¹' t) :=
  (originalInclusion_measurableEmbedding S).map_apply S.measure t

/-- Pulling the full-space measure back along the same inclusion gives
literally the original physical measure. -/
theorem originalFullMeasure_comap :
    (originalFullMeasure S).comap
      (originalInclusion S) =
        S.measure :=
  (originalInclusion_measurableEmbedding S).comap_map S.measure

theorem originalFullMeasure_image (t : Set (ASDGeometry.Complement S.completion)) :
    originalFullMeasure S
      ((originalInclusion S) '' t) =
        S.measure t := by
  rw [originalFullMeasure_apply,
    Set.preimage_image_eq _ (originalInclusion_measurableEmbedding S).injective]

/-- In the full ambient topology the same measure is locally finite at
every original regular point. The neighborhood is the image of a proved
finite original-complement neighborhood. -/
theorem originalFullMeasure_finiteAt_regular (hS : S.GeometryConditions)
    (a : ASDGeometry.Complement S.completion) :
    (originalFullMeasure S).FiniteAtFilter (𝓝 a.val) := by
  let := originalMeasure_locallyFinite S hS
  obtain ⟨t, ht, hfinite⟩ := S.measure.finiteAt_nhds a
  refine ⟨originalInclusion S '' t, S.completion.complementOpen.isOpenEmbedding'.isOpenMap.image_mem_nhds ht, ?_⟩
  rw [originalFullMeasure_image]
  exact hfinite

/-- The extension is finite on ambient compact sets entirely disjoint
from the original axis. This does not assume or claim axis-neighborhood
finiteness. -/
theorem originalFullMeasure_compact_off_axis (hS : S.GeometryConditions)
    (k : Set (Completion.Ambient d)) (hk : IsCompact k)
    (hoff : k ⊆ (S.completion.complementOpen : Set (Completion.Ambient d))) :
    originalFullMeasure S k < ∞ := by
  apply hk.measure_lt_top_of_nhdsWithin
  intro q hq
  exact (originalFullMeasure_finiteAt_regular S hS ⟨q, hoff hq⟩).inf_of_left

/-- The entire original singular surface, including all its completion
points, is null for this exact extension. -/
theorem originalFullMeasure_axis_zero :
    originalFullMeasure S (Set.range (Completion.surfaceMap d)) = 0 := by
  rw [originalFullMeasure_apply]
  have he : (originalInclusion S)
      ⁻¹' Set.range (Completion.surfaceMap d) = ∅ := by
    ext q
    change (q.val ∈ Set.range (Completion.surfaceMap d)) ↔ False
    exact iff_false_intro q.property
  rw [he, measure_empty]

theorem originalFullMeasure_ae_off_axis :
    ∀ᵐ q ∂originalFullMeasure S, q ∉ Set.range (Completion.surfaceMap d) := by
  apply (originalInclusion_measurableEmbedding S).ae_map_iff.mpr
  exact Filter.Eventually.of_forall fun q => q.property

theorem originalFullMeasure_restrict_complement :
    (originalFullMeasure S).restrict (S.completion.complementOpen : Set (Completion.Ambient d)) =
      originalFullMeasure S := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact originalFullMeasure_ae_off_axis S

/-- The extension is determined by its original readback and zero axis
mass. This is a uniqueness theorem, not an independently selected measure. -/
theorem originalFullMeasure_unique (μ : Measure (Completion.Ambient d))
    (hreadback : μ.comap
      (originalInclusion S) = S.measure)
    (haxis : μ (Set.range (Completion.surfaceMap d)) = 0) :
    μ = originalFullMeasure S := by
  have hmem : ∀ᵐ q ∂μ,
      q ∈ (S.completion.complementOpen : Set (Completion.Ambient d)) := by
    change ∀ᵐ q ∂μ, q ∉ Set.range (Completion.surfaceMap d)
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using haxis
  have hrange : Set.range
      (originalInclusion S) =
        (S.completion.complementOpen : Set (Completion.Ambient d)) := Subtype.range_val
  have hr : μ.restrict (Set.range
      (originalInclusion S)) = μ := by
    rw [hrange]
    exact Measure.restrict_eq_self_of_ae_mem hmem
  have hm := (originalInclusion_measurableEmbedding S).map_comap μ
  rw [hreadback, hr] at hm
  exact hm.symm

/-- The original metric-volume law is retained exactly after full-space
extension and readback, using the very same metric and `hS.volume`. -/
theorem originalFullMeasure_metricVolume_readback (hS : S.GeometryConditions) :
    ASDGeometry.MetricVolumeCondition S.completion S.metricData.metric
      ((originalFullMeasure S).comap
        (originalInclusion S)) := by
  rw [originalFullMeasure_comap]
  exact hS.volume

theorem originalFullMeasure_lintegral (f : Completion.Ambient d → ℝ≥0∞) :
    (∫⁻ q, f q ∂originalFullMeasure S) =
      ∫⁻ q, f q.val ∂S.measure :=
  (originalInclusion_measurableEmbedding S).lintegral_map f

section Bochner
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact Bochner readback; no new integrability premise is used. -/
theorem originalFullMeasure_integral (f : Completion.Ambient d → E) :
    (∫ q, f q ∂originalFullMeasure S) = ∫ q, f q.val ∂S.measure :=
  (originalInclusion_measurableEmbedding S).integral_map f

omit [NormedSpace ℝ E] in
theorem originalFullMeasure_integrable_iff (f : Completion.Ambient d → E) :
    Integrable f (originalFullMeasure S) ↔
      Integrable (fun q : ASDGeometry.Complement S.completion => f q.val) S.measure :=
  (originalInclusion_measurableEmbedding S).integrable_map_iff

end Bochner

section ZeroExtension
variable {E : Type v} [Zero E]

/-- Extend a function on the original physical complement by zero on the
original singular surface; no coordinates or density are changed. -/
def originalZeroExtension (f : ASDGeometry.Complement S.completion → E)
    (q : Completion.Ambient d) : E := by
  classical
  exact if h : q ∈ S.completion.complementOpen then f ⟨q, h⟩ else 0

@[simp] theorem originalZeroExtension_inclusion
    (f : ASDGeometry.Complement S.completion → E)
    (q : ASDGeometry.Complement S.completion) :
    originalZeroExtension S f q.val = f q := by
  simp only [originalZeroExtension, dite_eq_left q.property]
  apply congrArg f
  exact Subtype.ext rfl

theorem originalZeroExtension_on_axis
    (f : ASDGeometry.Complement S.completion → E)
    (q : Completion.Ambient d) (hq : q ∈ Set.range (Completion.surfaceMap d)) :
    originalZeroExtension S f q = 0 := by
  have hn : q ∉ S.completion.complementOpen := by
    intro h
    exact h hq
  simp only [originalZeroExtension, dite_eq_right hn]

end ZeroExtension

theorem originalZeroExtension_lintegral
    (f : ASDGeometry.Complement S.completion → ℝ≥0∞) :
    (∫⁻ q, originalZeroExtension S f q ∂originalFullMeasure S) = ∫⁻ q, f q ∂S.measure := by
  rw [originalFullMeasure_lintegral]
  simp only [originalZeroExtension_inclusion]

section BochnerZeroExtension
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every original physical integral can be read verbatim on the full
ambient carrier, independently of behavior on the null axis. -/
theorem originalZeroExtension_integral
    (f : ASDGeometry.Complement S.completion → E) :
    (∫ q, originalZeroExtension S f q ∂originalFullMeasure S) = ∫ q, f q ∂S.measure := by
  rw [originalFullMeasure_integral]
  simp only [originalZeroExtension_inclusion]

omit [NormedSpace ℝ E] in
theorem originalZeroExtension_integrable_iff
    (f : ASDGeometry.Complement S.completion → E) :
    Integrable (originalZeroExtension S f) (originalFullMeasure S) ↔ Integrable f S.measure := by
  rw [originalFullMeasure_integrable_iff]
  simp only [originalZeroExtension_inclusion]

end BochnerZeroExtension

section InnerProductReadback
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The physical bilinear integrand is preserved, including all its original
coefficients when those are included in `f` and `g`. -/
theorem originalZeroExtension_inner_integral
    (f g : ASDGeometry.Complement S.completion → E) :
    (∫ q, inner ℝ (originalZeroExtension S f q) (originalZeroExtension S g q)
      ∂originalFullMeasure S) = ∫ q, inner ℝ (f q) (g q) ∂S.measure := by
  rw [originalFullMeasure_integral]
  simp only [originalZeroExtension_inclusion]

omit [InnerProductSpace ℝ E] in
/-- Squared norms use the same original measure on the same physical points. -/
theorem originalZeroExtension_norm_sq_integral
    (f : ASDGeometry.Complement S.completion → E) :
    (∫ q, ‖originalZeroExtension S f q‖ ^ 2 ∂originalFullMeasure S) =
      ∫ q, ‖f q‖ ^ 2 ∂S.measure := by
  rw [originalFullMeasure_integral]
  simp only [originalZeroExtension_inclusion]

end InnerProductReadback

#print axioms originalFullMeasure_comap
#print axioms originalMeasure_locallyFinite
#print axioms originalMeasure_finiteOnCompacts
#print axioms originalFullMeasure_compact_off_axis
#print axioms originalFullMeasure_axis_zero
#print axioms originalFullMeasure_integral
#print axioms originalZeroExtension_integral
#print axioms originalFullMeasure_metricVolume_readback
#print axioms originalZeroExtension_inner_integral

end KnotHolonomy.P002I02
