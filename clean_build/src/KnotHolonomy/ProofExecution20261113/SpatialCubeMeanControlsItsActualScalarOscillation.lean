import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff ENNReal Topology
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261113.SpatialCubeMeanControlsItsActualScalarOscillation

def ExpectedWholeB2406 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  ∀ r : ℝ, 0 < r →
    let Q := {x : E | ∀ i : Fin 3, x i ∈ Icc (-r) r}
    ∀ f : E → ℝ, ContDiff ℝ 1 f →
      let avg := (∫ x in Q, f x ∂μ) / (μ Q).toReal
      0 < (μ Q).toReal ∧
      (∫ x in Q, ‖f x - avg‖ ^ 2 ∂μ) ≤
        (12 * r ^ 2) * ∑ i : Fin 3,
          (∫ x in Q, ‖fderiv ℝ f x (basis i)‖ ^ 2 ∂μ)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Triple := ℝ × (ℝ × ℝ)
private abbrev Sample := (Triple × Triple) × ℝ

private def segment (r : ℝ) : Set ℝ := Icc (-r) r
private def rectangle (r : ℝ) : Set Triple := segment r ×ˢ (segment r ×ˢ segment r)
private def cube (r : ℝ) : Set E3 := {x | ∀ i : Fin 3, x i ∈ segment r}
private def rawInterval (r : ℝ) : Measure ℝ := volume.restrict (segment r)
private def side (r : ℝ) : ℝ := 2 * r
private def probability (r : ℝ) : Measure ℝ := (ENNReal.ofReal (side r))⁻¹ • rawInterval r

private theorem interval_mass (r : ℝ) : rawInterval r univ = ENNReal.ofReal (side r) := by
  simp [rawInterval, segment, Real.volume_Icc, side, sub_neg_eq_add, two_mul]

private theorem interval_probability (r : ℝ) (hr : 0 < r) : IsProbabilityMeasure (probability r) := by
  constructor
  rw [probability, Measure.smul_apply, smul_eq_mul, interval_mass]
  have hSide : 0 < side r := by unfold side; positivity
  exact ENNReal.inv_mul_cancel (show ENNReal.ofReal (side r) ≠ 0 from ne_of_gt (by positivity)) ENNReal.ofReal_ne_top

private theorem ae_interval (r : ℝ) : ∀ᵐ t ∂probability r, t ∈ segment r := by
  exact (ae_restrict_mem measurableSet_Icc).filter_mono (Measure.ae_smul_measure_le _)

private theorem integrable_compact_ae
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : Set X} (hs : IsCompact s)
    (ha : ∀ᵐ x ∂μ, x ∈ s) {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨B, hB⟩ := (hs.image hf.norm).bddAbove
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ha.mono fun x hx => hB (mem_image_of_mem _ hx))

private theorem sq_integral_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (f : X → ℝ)
    (hf : Integrable f μ) (hsq : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let m := ∫ x, f x ∂μ
  have hSquare : (fun x => (f x - m) ^ 2) =
      (fun x => (f x ^ 2 - (2 * m) * f x) + m ^ 2) := by
    funext x
    ring
  have hn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hlin : Integrable (fun x => (2 * m) * f x) μ := hf.const_mul _
  have hEqA : (∫ x, (f x ^ 2 - (2 * m) * f x) + m ^ 2 ∂μ) =
      (∫ x, f x ^ 2 - (2 * m) * f x ∂μ) + (∫ _x : X, m ^ 2 ∂μ) :=
    integral_add (hsq.sub hlin) (integrable_const _)
  have hEqB : (∫ x, f x ^ 2 - (2 * m) * f x ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - ∫ x, (2 * m) * f x ∂μ := integral_sub hsq hlin
  rw [hSquare, hEqA, hEqB, integral_const_mul, integral_const] at hn
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hn
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - (2 * m) * m + m ^ 2 at hn
  change m ^ 2 ≤ _
  nlinarith

private theorem integral_probability (r : ℝ) (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ t in segment r, g t) = side r * ∫ t, g t ∂probability r := by
  have hSide : 0 < side r := by unfold side; positivity
  rw [probability, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hSide.le,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hSide.ne', one_mul]
  rfl

private theorem line_bound (r : ℝ) (hr : 0 < r) {f g : ℝ → ℝ}
    (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t)
    {a b : ℝ} (ha : a ∈ segment r) (hb : b ∈ segment r) :
    ‖f b - f a‖ ^ 2 ≤ side r ^ 2 * ∫ t, ‖g t‖ ^ 2 ∂probability r := by
  let : IsProbabilityMeasure (probability r) := interval_probability r hr
  have hh : ‖f b - f a‖ ≤ ∫ t in segment r, ‖g t‖ := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hg.intervalIntegrable a b)]
    apply (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans
    let : IsFiniteMeasure (rawInterval r) := ⟨by rw [interval_mass]; exact ENNReal.ofReal_lt_top⟩
    have hi : IntegrableOn (fun t => ‖g t‖) (segment r) :=
      integrable_compact_ae isCompact_Icc (ae_restrict_mem measurableSet_Icc) hg.norm
    apply setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    exact Filter.Eventually.of_forall fun t ht =>
      ⟨(le_min ha.1 hb.1).trans ht.1.le, ht.2.trans (max_le ha.2 hb.2)⟩
  have hm := integrable_compact_ae isCompact_Icc (ae_interval r) hg.norm
  have hsq := integrable_compact_ae isCompact_Icc (ae_interval r) (hg.norm.pow 2)
  calc
    ‖f b - f a‖ ^ 2 ≤ (∫ t in segment r, ‖g t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hh 2
    _ = side r ^ 2 * (∫ t, ‖g t‖ ∂probability r) ^ 2 := by rw [integral_probability r hr, mul_pow]
    _ ≤ side r ^ 2 * ∫ t, ‖g t‖ ^ 2 ∂probability r :=
      mul_le_mul_of_nonneg_left (sq_integral_bound _ hm hsq) (sq_nonneg _)

private abbrev tripleMeasure (ν : Measure ℝ) : Measure Triple := ν.prod (ν.prod ν)

private def tripleEquiv : Triple ≃ᵐ E3 :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)))).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

private def triplePoint (p : Triple) : E3 := WithLp.toLp 2 (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ)

private theorem tripleEquiv_apply (p : Triple) : tripleEquiv p = triplePoint p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private theorem triple_volume : MeasurePreserving tripleEquiv (tripleMeasure volume) volume := by
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e2 := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
  have h1 : MeasurePreserving e1 volume
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ => volume) 0
  have h2 : MeasurePreserving e2
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) (tripleMeasure volume) :=
    (MeasurePreserving.id volume).prod (measurePreserving_piFinTwo (fun _ => volume))
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp (h1.trans h2).symm

private theorem cube_preimage (r : ℝ) : tripleEquiv ⁻¹' cube r = rectangle r := by
  ext p
  rw [mem_preimage, tripleEquiv_apply]
  change (∀ i : Fin 3, (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ) i ∈ segment r) ↔
     p.1 ∈ segment r ∧ p.2.1 ∈ segment r ∧ p.2.2 ∈ segment r
  exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2⟩

private theorem continuous_triplePoint : Continuous triplePoint := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private theorem triple_restricted (r : ℝ) :
    MeasurePreserving tripleEquiv (tripleMeasure (rawInterval r)) (volume.restrict (cube r)) := by
  refine ⟨tripleEquiv.measurable, ?_⟩
  rw [← triple_volume.map_eq, tripleEquiv.restrict_map, cube_preimage]
  simp only [tripleMeasure, rectangle, ← Measure.prod_restrict, rawInterval]

private theorem triple_normalized (r : ℝ) :
    tripleMeasure (probability r) =
      ((ENNReal.ofReal (side r))⁻¹ ^ 3) • tripleMeasure (rawInterval r) := by
  let : IsFiniteMeasure (rawInterval r) := ⟨by rw [interval_mass]; exact ENNReal.ofReal_lt_top⟩
  dsimp only [tripleMeasure, probability]
  rw [Measure.prod_smul_left, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_smul_right, Measure.prod_smul_right]
  simp only [smul_smul, pow_succ, pow_zero, one_mul, mul_assoc]

private theorem cube_mass (r : ℝ) :
    (volume : Measure E3) (cube r) = ENNReal.ofReal (side r) ^ 3 := by
  have h := congrArg (fun m : Measure E3 => m univ) (triple_restricted r).map_eq
  rw [Measure.map_apply tripleEquiv.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
  rw [← h]
  let : IsFiniteMeasure (rawInterval r) := ⟨by rw [interval_mass]; exact ENNReal.ofReal_lt_top⟩
  dsimp only [tripleMeasure]
  rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod, interval_mass]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

private theorem cube_integral (r : ℝ) (hr : 0 < r) (g : E3 → ℝ) :
    (∫ z in cube r, g z) = side r ^ 3 * ∫ p, g (triplePoint p) ∂tripleMeasure (probability r) := by
  have hSide : 0 < side r := by unfold side; positivity
  rw [triple_normalized r, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hSide.le, smul_eq_mul, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hSide.ne', one_pow, one_mul]
  simp only [← tripleEquiv_apply]
  exact ((triple_restricted r).integral_comp' g).symm

private theorem ae_rectangle (r : ℝ) (hr : 0 < r) :
    ∀ᵐ p ∂tripleMeasure (probability r), p ∈ rectangle r := by
  let ν := probability r
  let : IsProbabilityMeasure ν := interval_probability r hr
  have h01 : ∀ᵐ p : ℝ × ℝ ∂ν.prod ν, p ∈ segment r ×ˢ segment r :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).2
      ((ae_interval r).mono fun x hx => (ae_interval r).mono fun y hy => ⟨hx,hy⟩)
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).2
    ((ae_interval r).mono fun x hx => h01.mono fun y hy => ⟨hx,hy⟩)

private theorem integral_comp_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {g : Y → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

private def lineSample0 (p : Sample) : Triple := (p.2, p.1.1.2)
private def lineSample1 (p : Sample) : Triple := (p.1.2.1, p.2, p.1.1.2.2)
private def lineSample2 (p : Sample) : Triple := (p.1.2.1, p.1.2.2.1, p.2)

private theorem preserving_sample0 (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving lineSample0 (((tripleMeasure ν).prod (tripleMeasure ν)).prod ν) (tripleMeasure ν) := by
  let η := tripleMeasure ν
  have hTail := (measurePreserving_snd (μ := ν) (ν := ν.prod ν)).comp
    (measurePreserving_fst (μ := η) (ν := η))
  exact Measure.measurePreserving_swap.comp (hTail.prod (MeasurePreserving.id ν))

private theorem preserving_sample1 (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving lineSample1 (((tripleMeasure ν).prod (tripleMeasure ν)).prod ν) (tripleMeasure ν) := by
  have hLast := (measurePreserving_snd (μ := ν) (ν := ν)).comp
    (measurePreserving_snd (μ := ν) (ν := ν.prod ν))
  have hPair := (measurePreserving_fst (μ := ν) (ν := ν.prod ν)).prod hLast
  have hSwap : MeasurePreserving Prod.swap ((tripleMeasure ν).prod (tripleMeasure ν))
      ((tripleMeasure ν).prod (tripleMeasure ν)) := Measure.measurePreserving_swap
  have h := ((hPair.comp hSwap).prod (MeasurePreserving.id ν))
  exact ((MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := ν) (ν := ν))).comp
    ((measurePreserving_prodAssoc ν ν ν).comp h)

private theorem preserving_sample2 (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving lineSample2 (((tripleMeasure ν).prod (tripleMeasure ν)).prod ν) (tripleMeasure ν) := by
  let η := tripleMeasure ν
  have hReverse := (measurePreserving_prodAssoc ν ν ν).symm
  have hFirst := (measurePreserving_fst (μ := ν.prod ν) (ν := ν)).comp hReverse
  have hTail := hFirst.comp (measurePreserving_snd (μ := η) (ν := η))
  exact (measurePreserving_prodAssoc ν ν ν).comp (hTail.prod (MeasurePreserving.id ν))

private theorem line_integral_product (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (S : Sample → Triple)
    (hS : MeasurePreserving S (((tripleMeasure ν).prod (tripleMeasure ν)).prod ν) (tripleMeasure ν))
    (g : Triple → ℝ) (hg : Integrable g (tripleMeasure ν)) :
    Integrable (fun p : Triple × Triple => ∫ t, g (S (p,t)) ∂ν)
      ((tripleMeasure ν).prod (tripleMeasure ν)) ∧
      (∫ p, (∫ t, g (S (p,t)) ∂ν) ∂(tripleMeasure ν).prod (tripleMeasure ν)) =
        ∫ z, g z ∂tripleMeasure ν := by
  have h := hS.integrable_comp_of_integrable hg
  refine ⟨h.integral_prod_left, ?_⟩
  rw [← integral_prod (fun a : Sample => g (S a)) h]
  exact integral_comp_preserving hS hg.aestronglyMeasurable

private def vary (p : Triple) (i : Fin 3) (t : ℝ) : Triple :=
  if i = 0 then (t, p.2) else if i = 1 then (p.1, t, p.2.2) else (p.1, p.2.1, t)

private def axis (i : Fin 3) : E3 := EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem vary_eq (p : Triple) (i : Fin 3) (t : ℝ) :
    triplePoint (vary p i t) = triplePoint p + (t - triplePoint p i) • axis i := by
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [vary, triplePoint, axis, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private def slope (f : E3 → ℝ) (i : Fin 3) (p : Triple) : ℝ :=
  fderiv ℝ f (triplePoint p) (axis i)

private theorem continuous_slope {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (slope f i) :=
  ((hf.continuous_fderiv (by decide)).comp continuous_triplePoint).clm_apply continuous_const

private theorem triple_line_bound (r : ℝ) (hr : 0 < r)
    {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (p : Triple) (i : Fin 3)
    {a b : ℝ} (ha : a ∈ segment r) (hb : b ∈ segment r) :
    ‖f (triplePoint (vary p i b)) - f (triplePoint (vary p i a))‖ ^ 2 ≤
      side r ^ 2 * ∫ t, ‖slope f i (vary p i t)‖ ^ 2 ∂probability r := by
  apply line_bound r hr _ _ ha hb
  · apply (continuous_slope hf i).comp
    fin_cases i
    · exact (continuous_id.prodMk continuous_const)
    · exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
    · exact continuous_const.prodMk (continuous_const.prodMk continuous_id)
  · intro t
    let L : ℝ →L[ℝ] E3 := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)
    have hLine : HasDerivAt (fun s => L (s - triplePoint p i)) (axis i) t := by
      simpa [L, Function.comp_def] using
        L.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).sub_const (triplePoint p i))
    have hc : HasDerivAt (fun s => triplePoint p + (s - triplePoint p i) • axis i) (axis i) t :=
      hLine.const_add (triplePoint p)
    simp only [vary_eq, slope]
    exact ((hf.differentiable (by decide) _).hasFDerivAt).comp_hasDerivAt t hc

private def slopeSquare (f : E3 → ℝ) (i : Fin 3) (p : Triple) : ℝ := ‖slope f i p‖ ^ 2

private theorem telescope (r : ℝ) (hr : 0 < r) {f : E3 → ℝ} (hf : ContDiff ℝ 1 f)
    (x y : Triple) (hx : x ∈ rectangle r) (hy : y ∈ rectangle r) :
    (f (triplePoint x) - f (triplePoint y)) ^ 2 ≤ (3 * side r ^ 2) *
      (((∫ t, slopeSquare f 0 (lineSample0 ((x,y),t)) ∂probability r) +
        (∫ t, slopeSquare f 1 (lineSample1 ((x,y),t)) ∂probability r)) +
        (∫ t, slopeSquare f 2 (lineSample2 ((x,y),t)) ∂probability r)) := by
  let u : Triple := (y.1, x.2)
  let v : Triple := (y.1, y.2.1, x.2.2)
  let a := f (triplePoint u) - f (triplePoint x)
  let b := f (triplePoint v) - f (triplePoint u)
  let c := f (triplePoint y) - f (triplePoint v)
  have h0 := triple_line_bound r hr hf x 0 hx.1 hy.1
  have h1 := triple_line_bound r hr hf u 1 hx.2.1 hy.2.1
  have h2 := triple_line_bound r hr hf v 2 hx.2.2 hy.2.2
  change ‖a‖ ^ 2 ≤ side r ^ 2 *
    (∫ t, slopeSquare f 0 (lineSample0 ((x,y),t)) ∂probability r) at h0
  change ‖b‖ ^ 2 ≤ side r ^ 2 *
    (∫ t, slopeSquare f 1 (lineSample1 ((x,y),t)) ∂probability r) at h1
  change ‖c‖ ^ 2 ≤ side r ^ 2 *
    (∫ t, slopeSquare f 2 (lineSample2 ((x,y),t)) ∂probability r) at h2
  simp only [Real.norm_eq_abs, sq_abs] at h0 h1 h2
  have happ : f (triplePoint x) - f (triplePoint y) = -(a + b + c) := by
    dsimp [a, b, c]
    ring
  rw [happ, neg_sq]
  calc
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]
    _ ≤ _ := by linarith [h0, h1, h2]

private theorem normalized_cube_bound (r : ℝ) (hr : 0 < r)
    {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) :
    let η := tripleMeasure (probability r)
    let F := fun p : Triple => f (triplePoint p)
    let m := ∫ p, F p ∂η
    (∫ p, (F p - m) ^ 2 ∂η) ≤
      (3 * side r ^ 2) * ((∫ p, slopeSquare f 0 p ∂η) +
        (∫ p, slopeSquare f 1 p ∂η) + (∫ p, slopeSquare f 2 p ∂η)) := by
  intro η F m
  let ν := probability r
  let : IsProbabilityMeasure ν := interval_probability r hr
  let : IsProbabilityMeasure η := by change IsProbabilityMeasure (ν.prod (ν.prod ν)); infer_instance
  have hRect : IsCompact (rectangle r) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hRectMeas : MeasurableSet (rectangle r) :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hAE := ae_rectangle r hr
  have hAEPair : ∀ᵐ p : Triple × Triple ∂η.prod η, p ∈ rectangle r ×ˢ rectangle r :=
    (Measure.ae_prod_iff_ae_ae (hRectMeas.prod hRectMeas)).2
      (hAE.mono fun x hx => hAE.mono fun y hy => ⟨hx,hy⟩)
  have hCont : Continuous F := hf.continuous.comp continuous_triplePoint
  have hF := integrable_compact_ae hRect hAE hCont
  let D : Triple × Triple → ℝ := fun p => (F p.1 - F p.2) ^ 2
  have hD : Integrable D (η.prod η) :=
    integrable_compact_ae (hRect.prod hRect) hAEPair
      (((hCont.comp continuous_fst).sub (hCont.comp continuous_snd)).pow 2)
  have hCentered : Integrable (fun p => (F p - m) ^ 2) η :=
    integrable_compact_ae hRect hAE ((hCont.sub continuous_const).pow 2)
  have hJensen (p : Triple) :
      (F p - m) ^ 2 ≤ ∫ q, D (p,q) ∂η := by
    have hi : (∫ q, F p - F q ∂η) = F p - m := by
      rw [integral_sub (integrable_const _) hF, integral_const]
      simp [m, Measure.real]
      rfl
    rw [← hi]
    exact sq_integral_bound (fun q => F p - F q) ((integrable_const _).sub hF)
      (integrable_compact_ae hRect hAE ((continuous_const.sub hCont).pow 2))
  let g0 := slopeSquare f 0
  let g1 := slopeSquare f 1
  let g2 := slopeSquare f 2
  have gInt (i : Fin 3) : Integrable (slopeSquare f i) η :=
    integrable_compact_ae hRect hAE ((continuous_slope hf i).norm.pow 2)
  let A0 (p : Triple × Triple) := ∫ t, g0 (lineSample0 (p,t)) ∂ν
  let A1 (p : Triple × Triple) := ∫ t, g1 (lineSample1 (p,t)) ∂ν
  let A2 (p : Triple × Triple) := ∫ t, g2 (lineSample2 (p,t)) ∂ν
  have hA0 := line_integral_product ν lineSample0 (preserving_sample0 ν) g0 (gInt 0)
  have hA1 := line_integral_product ν lineSample1 (preserving_sample1 ν) g1 (gInt 1)
  have hA2 := line_integral_product ν lineSample2 (preserving_sample2 ν) g2 (gInt 2)
  change Integrable A0 (η.prod η) ∧ (∫ p, A0 p ∂η.prod η) = ∫ p, g0 p ∂η at hA0
  change Integrable A1 (η.prod η) ∧ (∫ p, A1 p ∂η.prod η) = ∫ p, g1 p ∂η at hA1
  change Integrable A2 (η.prod η) ∧ (∫ p, A2 p ∂η.prod η) = ∫ p, g2 p ∂η at hA2
  have hPoint : ∀ᵐ p ∂η.prod η, D p ≤ (3 * side r ^ 2) * (A0 p + A1 p + A2 p) :=
    hAEPair.mono fun p hp => telescope r hr hf p.1 p.2 hp.1 hp.2
  calc
    (∫ p, (F p - m) ^ 2 ∂η) ≤ ∫ x, (∫ y, D (x,y) ∂η) ∂η :=
      integral_mono hCentered hD.integral_prod_left hJensen
    _ = ∫ p, D p ∂η.prod η := (integral_prod D hD).symm
    _ ≤ ∫ p, (3 * side r ^ 2) * (A0 p + A1 p + A2 p) ∂η.prod η :=
      integral_mono_ae hD (((hA0.1.add hA1.1).add hA2.1).const_mul _) hPoint
    _ = _ := by
      have h01 : (∫ p, A0 p + A1 p ∂η.prod η) =
          (∫ p, A0 p ∂η.prod η) + (∫ p, A1 p ∂η.prod η) :=
        integral_add hA0.1 hA1.1
      have h012 : (∫ p, A0 p + A1 p + A2 p ∂η.prod η) =
          (∫ p, A0 p + A1 p ∂η.prod η) + (∫ p, A2 p ∂η.prod η) :=
        integral_add (hA0.1.add hA1.1) hA2.1
      rw [integral_const_mul, h012, h01, hA0.2, hA1.2, hA2.2]

/-- The centered mean on the actual Euclidean cube controls its scalar oscillation. -/
theorem the_spatial_cube_mean_controls_its_actual_scalar_oscillation : ExpectedWholeB2406 := by
  intro r hr Q f hf avg
  have hSide : 0 < side r := by unfold side; positivity
  have hMass : ((volume : Measure E3) Q).toReal = side r ^ 3 := by
    change ((volume : Measure E3) (cube r)).toReal = _
    rw [cube_mass, ENNReal.toReal_pow, ENNReal.toReal_ofReal hSide.le]
  refine ⟨by rw [hMass]; exact pow_pos hSide 3, ?_⟩
  let η := tripleMeasure (probability r)
  have hAvg : avg = ∫ p, f (triplePoint p) ∂η := by
    change (∫ p in cube r, f p) / ((volume : Measure E3) Q).toReal = _
    rw [hMass, cube_integral r hr]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hSide.ne')
  have hBound := normalized_cube_bound r hr hf
  have hScale : 3 * side r ^ 2 = 12 * r ^ 2 := by unfold side; ring
  change (∫ z in cube r, ‖f z - avg‖ ^ 2) ≤
    (12 * r ^ 2) * ∑ i : Fin 3, (∫ z in cube r, ‖fderiv ℝ f z (axis i)‖ ^ 2)
  have hInput (i : Fin 3) :
      (∫ z in cube r, ‖fderiv ℝ f z (axis i)‖ ^ 2) =
        side r ^ 3 * (∫ p, slopeSquare f i p ∂η) := cube_integral r hr _
  have hOutput : (∫ p, ‖f (triplePoint p) - avg‖ ^ 2 ∂η) =
      ∫ p, (f (triplePoint p) - ∫ q, f (triplePoint q) ∂η) ^ 2 ∂η := by
    simp only [hAvg, Real.norm_eq_abs, sq_abs]
  rw [cube_integral r hr, Fin.sum_univ_three, hInput 0, hInput 1, hInput 2, hOutput]
  change side r ^ 3 * (∫ p, (f (triplePoint p) - ∫ q, f (triplePoint q) ∂η) ^ 2 ∂η) ≤
    (12 * r ^ 2) * (side r ^ 3 * (∫ p, slopeSquare f 0 p ∂η) +
      side r ^ 3 * (∫ p, slopeSquare f 1 p ∂η) + side r ^ 3 * (∫ p, slopeSquare f 2 p ∂η))
  rw [hScale] at hBound
  calc
    _ ≤ side r ^ 3 * ((12 * r ^ 2) * ((∫ p, slopeSquare f 0 p ∂η) +
        (∫ p, slopeSquare f 1 p ∂η) + (∫ p, slopeSquare f 2 p ∂η))) :=
      mul_le_mul_of_nonneg_left hBound (pow_nonneg hSide.le 3)
    _ = _ := by ring


end KnotHolonomy.ProofExecution20261113.SpatialCubeMeanControlsItsActualScalarOscillation
