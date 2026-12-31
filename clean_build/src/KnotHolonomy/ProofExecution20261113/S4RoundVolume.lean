import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.AEMeasurable

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace KnotHolonomy.ProofExecution20261113.S4RoundVolume

abbrev E4 := RoundS4CyclicGeometry.E4
abbrev E5 := RoundS4CyclicGeometry.E5
abbrev S4 := RoundS4CyclicGeometry.S4
scoped instance (priority := 2000) borelMeasurableSpace : MeasurableSpace S4 := borel S4
scoped instance (priority := 2000) borelSpace : @BorelSpace S4 inferInstance (borel S4) := ⟨rfl⟩
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

/-- Unnormalised round density in either actual stereographic chart. -/
def density : E4 → ℝ≥0∞ := fun x => ENNReal.ofReal ((2 / (1 + ‖x‖ ^ 2)) ^ 4)

def roundVolume : Measure S4 :=
  Measure.map (S4StereographicMetric.sphereMap false)
    ((volume : Measure E4).withDensity density)

def RoundVolumeCondition (μ : Measure S4) : Prop :=
  Measure.map RoundS4CyclicGeometry.chartZeroOPH
    (μ.restrict RoundS4CyclicGeometry.chartZeroOPH.source) =
      (volume : Measure E4).withDensity density ∧
  Measure.map RoundS4CyclicGeometry.chartInfinityOPH
    (μ.restrict RoundS4CyclicGeometry.chartInfinityOPH.source) =
      (volume : Measure E4).withDensity density

theorem density_full_value : density =
    (fun x : E4 => ENNReal.ofReal ((2 / (1 + ‖x‖ ^ 2)) ^ 4)) := rfl

theorem roundVolume_full_value : roundVolume =
    Measure.map (S4StereographicMetric.sphereMap false)
      ((volume : Measure E4).withDensity
        (fun x : E4 => ENNReal.ofReal ((2 / (1 + ‖x‖ ^ 2)) ^ 4))) := rfl

theorem condition_full_value : RoundVolumeCondition =
    (fun μ : Measure S4 =>
      Measure.map RoundS4CyclicGeometry.chartZeroOPH
        (μ.restrict RoundS4CyclicGeometry.chartZeroOPH.source) =
          (volume : Measure E4).withDensity density ∧
      Measure.map RoundS4CyclicGeometry.chartInfinityOPH
        (μ.restrict RoundS4CyclicGeometry.chartInfinityOPH.source) =
          (volume : Measure E4).withDensity density) := rfl

theorem density_measurable : Measurable density := by
  have hden : Continuous (fun x : E4 => 1 + ‖x‖ ^ 2) := by fun_prop
  have hdne : ∀ x : E4, (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 :=
    fun x => ne_of_gt (S4StereographicMetric.denominator_positive x)
  have hfactor : Continuous (fun x : E4 => 2 / (1 + ‖x‖ ^ 2)) :=
    continuous_const.div hden hdne
  exact (ENNReal.continuous_ofReal.comp (hfactor.pow 4)).measurable

/-- An actual inverse chart is a measurable embedding, with no global
measurability assumption on the forward partial chart. -/
theorem inverse_chart_embedding (e : OpenPartialHomeomorph S4 E4)
    (htarget : e.target = Set.univ) : MeasurableEmbedding e.symm := by
  exact (e.symm.isOpenEmbedding (by simpa using htarget)).measurableEmbedding

/-- A chart pushforward recovers the original restricted measure for any Borel
measure; the forward chart is only AE-measurable on its open source. -/
theorem recover_restriction (e : OpenPartialHomeomorph S4 E4)
    (htarget : e.target = Set.univ) (μ : Measure S4) :
    Measure.map e.symm (Measure.map e (μ.restrict e.source)) = μ.restrict e.source := by
  have he : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hi : Measurable e.symm := (inverse_chart_embedding e htarget).measurable
  have hae : (e.symm ∘ e) =ᵐ[μ.restrict e.source] id := by
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with p hp
    exact e.left_inv hp
  calc
    Measure.map e.symm (Measure.map e (μ.restrict e.source)) =
        Measure.map (e.symm ∘ e) (μ.restrict e.source) :=
      AEMeasurable.map_map_of_aemeasurable hi.aemeasurable he
    _ = Measure.map id (μ.restrict e.source) := Measure.map_congr hae
    _ = μ.restrict e.source := Measure.map_id

abbrev transition := S4StereographicTransitionPositive.transition
abbrev punctured : Set E4 := {0}ᶜ
abbrev weighted : Measure E4 := (volume : Measure E4).withDensity density
abbrev sigma0 := S4StereographicMetric.sphereMap false
abbrev sigmaInf := S4StereographicMetric.sphereMap true

private theorem transition_ne (x : E4) (hx : x ≠ 0) : transition x ≠ 0 :=
  (S4StereographicTransitionPositive.actual_chart_transition.2.2.2 x hx).2.2.1

private theorem transition_invol (x : E4) (hx : x ≠ 0) : transition (transition x) = x :=
  (S4StereographicTransitionPositive.actual_chart_transition.2.2.2 x hx).2.2.2

private theorem transition_inj : Set.InjOn transition punctured := by
  intro x hx y hy hxy
  have hxx : x ≠ 0 := by simpa [punctured] using hx
  have hyy : y ≠ 0 := by simpa [punctured] using hy
  calc
    x = transition (transition x) := (transition_invol x hxx).symm
    _ = transition (transition y) := congrArg transition hxy
    _ = y := transition_invol y hyy

private theorem transition_on : Set.MapsTo transition punctured punctured := by
  intro x hx
  have hx' : x ≠ 0 := by simpa [punctured] using hx
  simpa [punctured] using transition_ne x hx'

private theorem transition_continuousOn : ContinuousOn transition punctured := by
  intro x hx
  have hx' : x ≠ 0 := by simpa [punctured] using hx
  exact ((S4StereographicTransitionPositive.transition_derivative_positive x hx').1.continuousAt).continuousWithinAt

private theorem transition_measurable : Measurable transition := by
  apply measurable_of_continuousOn_compl_singleton (0 : E4)
  exact transition_continuousOn

private theorem transition_norm_sq (x : E4) (hx : x ≠ 0) :
    ‖transition x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
  have hq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hr : ‖RoundS4CyclicGeometry.reflectFirst x‖ = ‖x‖ :=
    RoundS4CyclicGeometry.reflectionIsometry.norm_map x
  simp only [transition, S4StereographicTransitionPositive.transition, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg ‖x‖), hr]
  field_simp

private theorem transition_det (x : E4) (hx : x ≠ 0) :
    |(fderiv ℝ transition x).det| = (‖x‖ ^ 8)⁻¹ := by
  have h := (S4StereographicTransitionPositive.transition_derivative_positive x hx).2.2.2.1
  have hm := LinearMap.det_toMatrix
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
    (fderiv ℝ transition x).toLinearMap
  have hd : (fderiv ℝ transition x).det = (‖x‖ ^ 8)⁻¹ := by
    change LinearMap.det (fderiv ℝ transition x).toLinearMap = _
    rw [← hm]
    exact h
  rw [hd, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg x) 8))]

private theorem transition_density (x : E4) (hx : x ≠ 0) :
    ENNReal.ofReal |(fderiv ℝ transition x).det| * density (transition x) = density x := by
  rw [transition_det x hx]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ hn
  have hn8 : ‖x‖ ^ 8 ≠ 0 := pow_ne_zero _ hn
  have hp : 0 ≤ (‖x‖ ^ 8)⁻¹ := inv_nonneg.mpr (pow_nonneg (norm_nonneg x) 8)
  rw [density, density, ← ENNReal.ofReal_mul hp, transition_norm_sq x hx]
  congr 1
  field_simp
  ring

private theorem weighted_zero : weighted {0} = 0 := by
  have hna : NullSingletonClass (volume : Measure E4) := by infer_instance
  exact (MeasureTheory.withDensity_absolutelyContinuous (volume : Measure E4) density)
    (measure_singleton (0 : E4))

private theorem weighted_restrict_punctured : weighted.restrict punctured = weighted := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  simpa [punctured] using weighted_zero

private theorem transition_image_punctured_preimage (A : Set E4) :
    transition '' (punctured ∩ transition ⁻¹' A) = punctured ∩ A := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
    exact ⟨transition_on hx, hxa⟩
  · rintro ⟨hy, hya⟩
    have hy' : y ≠ 0 := by simpa [punctured] using hy
    refine ⟨transition y, ⟨transition_on hy, ?_⟩, transition_invol y hy'⟩
    simpa [transition_invol y hy'] using hya

/-- Change of variables uses the square E4-to-E4 transition, never the sphere embedding. -/
private theorem transition_preserves_weighted : Measure.map transition weighted = weighted := by
  apply Measure.ext
  intro A hA
  have hs : MeasurableSet punctured := (measurableSet_singleton (0 : E4)).compl
  have hB : MeasurableSet (punctured ∩ transition ⁻¹' A) :=
    hs.inter (transition_measurable hA)
  have hder : ∀ x ∈ punctured ∩ transition ⁻¹' A,
      HasFDerivWithinAt transition (fderiv ℝ transition x)
        (punctured ∩ transition ⁻¹' A) x := by
    intro x hx
    have hx' : x ≠ 0 := by simpa [punctured] using hx.1
    exact (S4StereographicTransitionPositive.transition_derivative_positive x hx').1.hasFDerivWithinAt
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure E4) hB hder (transition_inj.mono inter_subset_left) density
  rw [transition_image_punctured_preimage] at hjac
  have hpoint : (∫⁻ x in punctured ∩ transition ⁻¹' A,
      ENNReal.ofReal |(fderiv ℝ transition x).det| * density (transition x)
      ∂(volume : Measure E4)) =
      ∫⁻ x in punctured ∩ transition ⁻¹' A, density x ∂(volume : Measure E4) := by
    apply setLIntegral_congr_fun hB
    intro x hx
    exact transition_density x (by simpa [punctured] using hx.1)
  rw [hpoint] at hjac
  rw [Measure.map_apply transition_measurable hA]
  rw [← weighted_restrict_punctured, Measure.restrict_apply (transition_measurable hA),
    Measure.restrict_apply hA]
  rw [MeasureTheory.withDensity_apply _ ((transition_measurable hA).inter hs),
    MeasureTheory.withDensity_apply _ (hA.inter hs)]
  simpa [Set.inter_comm] using hjac.symm


private theorem sigma0_eq_chart : sigma0 = RoundS4CyclicGeometry.chartZero :=
  S4StereographicTransitionPositive.actual_chart_transition.1.symm

private theorem sigmaInf_eq_chart : sigmaInf = RoundS4CyclicGeometry.chartInfinity :=
  S4StereographicTransitionPositive.actual_chart_transition.2.1.symm

private theorem sigma0_eq_inverse : sigma0 = RoundS4CyclicGeometry.chartZeroOPH.symm := by
  funext x
  rw [sigma0_eq_chart, RoundS4CyclicGeometry.chartZeroOPH_inverse_literal]

private theorem sigmaInf_eq_inverse : sigmaInf = RoundS4CyclicGeometry.chartInfinityOPH.symm := by
  funext x
  rw [sigmaInf_eq_chart, RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal]

private theorem sigma0_measurable : Measurable sigma0 := by
  rw [sigma0_eq_inverse]
  exact (inverse_chart_embedding _ RoundS4CyclicGeometry.chartZero_target).measurable

private theorem sigmaInf_measurable : Measurable sigmaInf := by
  rw [sigmaInf_eq_inverse]
  exact (inverse_chart_embedding _ RoundS4CyclicGeometry.chartInfinity_target).measurable

private theorem sigma_overlap (x : E4) (hx : x ≠ 0) :
    sigmaInf (transition x) = sigma0 x := by
  rw [sigma0_eq_chart, sigmaInf_eq_chart]
  exact RoundS4CyclicGeometry.chart_overlap x hx

private theorem both_inverse_pushforwards :
    Measure.map sigma0 weighted = Measure.map sigmaInf weighted := by
  calc
    Measure.map sigma0 weighted = Measure.map (sigmaInf ∘ transition) weighted := by
      apply Measure.map_congr
      filter_upwards [show ∀ᵐ x ∂weighted, x ∈ punctured by
        rw [← weighted_restrict_punctured]
        exact ae_restrict_mem (measurableSet_singleton (0 : E4)).compl] with x hx
      exact (sigma_overlap x (by simpa [punctured] using hx)).symm
    _ = Measure.map sigmaInf (Measure.map transition weighted) :=
      (Measure.map_map sigmaInf_measurable transition_measurable).symm
    _ = Measure.map sigmaInf weighted := by rw [transition_preserves_weighted]

/-- Inverse-chart pushforward is supported on its source. -/
private theorem inverse_map_restrict (e : OpenPartialHomeomorph S4 E4)
    (htarget : e.target = Set.univ) (ν : Measure E4) :
    (Measure.map e.symm ν).restrict e.source = Measure.map e.symm ν := by
  have hi : Measurable e.symm := (inverse_chart_embedding e htarget).measurable
  rw [Measure.restrict_map hi e.open_source.measurableSet]
  have hp : e.symm ⁻¹' e.source = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact e.map_target (by rw [htarget]; trivial)
  simp [hp]

private theorem chart_of_inverse_map (e : OpenPartialHomeomorph S4 E4)
    (htarget : e.target = Set.univ) (ν : Measure E4) :
    Measure.map e ((Measure.map e.symm ν).restrict e.source) = ν := by
  rw [inverse_map_restrict e htarget ν]
  have hi : Measurable e.symm := (inverse_chart_embedding e htarget).measurable
  have he : AEMeasurable e (Measure.map e.symm ν) := by
    rw [← inverse_map_restrict e htarget ν]
    exact e.continuousOn.aemeasurable e.open_source.measurableSet
  calc
    Measure.map e (Measure.map e.symm ν) = Measure.map (e ∘ e.symm) ν :=
      AEMeasurable.map_map_of_aemeasurable he hi.aemeasurable
    _ = Measure.map id ν := by
      apply Measure.map_congr
      filter_upwards with x
      exact e.right_inv (by rw [htarget]; trivial)
    _ = ν := Measure.map_id

theorem roundVolume_chart_laws : RoundVolumeCondition roundVolume := by
  constructor
  · change Measure.map RoundS4CyclicGeometry.chartZeroOPH
        ((Measure.map sigma0 weighted).restrict _) = weighted
    rw [sigma0_eq_inverse]
    exact chart_of_inverse_map _ RoundS4CyclicGeometry.chartZero_target weighted
  · change Measure.map RoundS4CyclicGeometry.chartInfinityOPH
        ((Measure.map sigma0 weighted).restrict _) = weighted
    rw [both_inverse_pushforwards, sigmaInf_eq_inverse]
    exact chart_of_inverse_map _ RoundS4CyclicGeometry.chartInfinity_target weighted

private theorem chart_sources_cover :
    RoundS4CyclicGeometry.chartZeroOPH.source ∪
      RoundS4CyclicGeometry.chartInfinityOPH.source = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true,
    RoundS4CyclicGeometry.chartZero_source, RoundS4CyclicGeometry.chartInfinity_source]
  by_contra h
  push_neg at h
  have hn : RoundS4CyclicGeometry.north ≠ -RoundS4CyclicGeometry.north := by
    intro heq
    have := congrArg (fun z : E5 => z 0) heq
    norm_num [RoundS4CyclicGeometry.north] at this
  exact hn (h.2.symm.trans h.1)

private theorem restrictions_eq_of_chart (e : OpenPartialHomeomorph S4 E4)
    (htarget : e.target = Set.univ) (μ ν : Measure S4)
    (h : Measure.map e (μ.restrict e.source) =
      Measure.map e (ν.restrict e.source)) : μ.restrict e.source = ν.restrict e.source := by
  calc
    μ.restrict e.source = Measure.map e.symm (Measure.map e (μ.restrict e.source)) :=
      (recover_restriction e htarget μ).symm
    _ = Measure.map e.symm (Measure.map e (ν.restrict e.source)) := by rw [h]
    _ = ν.restrict e.source := recover_restriction e htarget ν

theorem roundVolume_unique (μ : Measure S4) (hμ : RoundVolumeCondition μ) : μ = roundVolume := by
  have h0 := restrictions_eq_of_chart RoundS4CyclicGeometry.chartZeroOPH
    RoundS4CyclicGeometry.chartZero_target μ roundVolume (hμ.1.trans roundVolume_chart_laws.1.symm)
  have h1 := restrictions_eq_of_chart RoundS4CyclicGeometry.chartInfinityOPH
    RoundS4CyclicGeometry.chartInfinity_target μ roundVolume (hμ.2.trans roundVolume_chart_laws.2.symm)
  let U := RoundS4CyclicGeometry.chartZeroOPH.source
  let V := RoundS4CyclicGeometry.chartInfinityOPH.source
  have hd : Disjoint U (V \ U) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.2 hx
  have hm : MeasurableSet (V \ U) :=
    RoundS4CyclicGeometry.chartInfinityOPH.open_source.measurableSet.diff
      RoundS4CyclicGeometry.chartZeroOPH.open_source.measurableSet
  have hu : U ∪ (V \ U) = Set.univ := by
    simpa [U, V, Set.union_sdiff_self] using chart_sources_cover
  have hdiff : μ.restrict (V \ U) = roundVolume.restrict (V \ U) := by
    have := congrArg (fun m : Measure S4 => m.restrict (Uᶜ)) h1
    rw [Measure.restrict_restrict (RoundS4CyclicGeometry.chartZeroOPH.open_source.measurableSet.compl),
      Measure.restrict_restrict (RoundS4CyclicGeometry.chartZeroOPH.open_source.measurableSet.compl)] at this
    simpa [U, V, Set.sdiff_eq, Set.inter_comm] using this
  calc
    μ = μ.restrict (U ∪ (V \ U)) := by rw [hu, Measure.restrict_univ]
    _ = μ.restrict U + μ.restrict (V \ U) := Measure.restrict_union hd hm
    _ = roundVolume.restrict U + roundVolume.restrict (V \ U) := by rw [h0, hdiff]
    _ = roundVolume.restrict (U ∪ (V \ U)) := (Measure.restrict_union hd hm).symm
    _ = roundVolume := by rw [hu, Measure.restrict_univ]


/-- The uniqueness quantifier ranges over every Borel measure, without a
finite or sigma-finite hypothesis. -/
theorem roundVolume_unique_explicit (μ : Measure S4)
    (h0 : Measure.map RoundS4CyclicGeometry.chartZeroOPH
      (μ.restrict RoundS4CyclicGeometry.chartZeroOPH.source) = weighted)
    (h1 : Measure.map RoundS4CyclicGeometry.chartInfinityOPH
      (μ.restrict RoundS4CyclicGeometry.chartInfinityOPH.source) = weighted) :
    μ = roundVolume := roundVolume_unique μ ⟨h0, h1⟩
def northPole : S4 := ⟨RoundS4CyclicGeometry.north, by
  simpa [Metric.mem_sphere, dist_zero_right] using RoundS4CyclicGeometry.north_norm⟩
def southPole : S4 := ⟨-RoundS4CyclicGeometry.north, by
  simpa [Metric.mem_sphere, dist_zero_right] using RoundS4CyclicGeometry.neg_north_norm⟩

theorem density_eq_gram (c : Bool) (x : E4) :
    density x = ENNReal.ofReal (Real.sqrt (Matrix.det (S4StereographicMetric.gram c x))) := by
  rw [(S4StereographicMetric.gram_volume c x 0).2.2.2]
  rfl

theorem southPole_null : roundVolume {southPole} = 0 := by
  have hr : roundVolume.restrict RoundS4CyclicGeometry.chartZeroOPH.source = roundVolume := by
    change (Measure.map sigma0 weighted).restrict _ = Measure.map sigma0 weighted
    rw [sigma0_eq_inverse]
    exact inverse_map_restrict _ RoundS4CyclicGeometry.chartZero_target weighted
  have hn : southPole ∉ RoundS4CyclicGeometry.chartZeroOPH.source := by
    rw [RoundS4CyclicGeometry.chartZero_source]
    simp [southPole]
  rw [← hr, Measure.restrict_apply (measurableSet_singleton southPole)]
  have h : {southPole} ∩ RoundS4CyclicGeometry.chartZeroOPH.source = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hx⟩
    exact hn hx
  simp [h]

theorem northPole_null : roundVolume {northPole} = 0 := by
  have hr : roundVolume.restrict RoundS4CyclicGeometry.chartInfinityOPH.source = roundVolume := by
    change (Measure.map sigma0 weighted).restrict _ = Measure.map sigma0 weighted
    rw [both_inverse_pushforwards, sigmaInf_eq_inverse]
    exact inverse_map_restrict _ RoundS4CyclicGeometry.chartInfinity_target weighted
  have hn : northPole ∉ RoundS4CyclicGeometry.chartInfinityOPH.source := by
    rw [RoundS4CyclicGeometry.chartInfinity_source]
    simp [northPole]
  rw [← hr, Measure.restrict_apply (measurableSet_singleton northPole)]
  have h : {northPole} ∩ RoundS4CyclicGeometry.chartInfinityOPH.source = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hx⟩
    exact hn hx
  simp [h]

theorem roundVolume_lintegral_zero (g : S4 → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, g p ∂roundVolume) =
      ∫⁻ x, g (sigma0 x) * density x ∂(volume : Measure E4) := by
  change (∫⁻ p, g p ∂Measure.map sigma0 weighted) = _
  rw [MeasureTheory.lintegral_map hg sigma0_measurable]
  change (∫⁻ x, (g ∘ sigma0) x ∂((volume : Measure E4).withDensity density)) = _
  rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ density_measurable
      (hg.comp sigma0_measurable)]
  apply lintegral_congr
  intro x
  exact mul_comm _ _

theorem roundVolume_lintegral_infinity (g : S4 → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, g p ∂roundVolume) =
      ∫⁻ x, g (sigmaInf x) * density x ∂(volume : Measure E4) := by
  change (∫⁻ p, g p ∂Measure.map sigma0 weighted) = _
  rw [both_inverse_pushforwards, MeasureTheory.lintegral_map hg sigmaInf_measurable]
  change (∫⁻ x, (g ∘ sigmaInf) x ∂((volume : Measure E4).withDensity density)) = _
  rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ density_measurable
      (hg.comp sigmaInf_measurable)]
  apply lintegral_congr
  intro x
  exact mul_comm _ _

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_ROUND_VOLUME:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.S4RoundVolume




