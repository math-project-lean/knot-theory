import KnotHolonomy.ProofExecution20261113.OriginalTheScalarProductReadGivesEveryOpenTimeSlice
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Abel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOpenScalarSlicesHaveOneContinuousClosedPrimitive

universe u

section Strip

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The strip Cauchy–Schwarz estimate keeps the mass of the actual time
measure. This will also handle coincident endpoints. -/
private theorem finite_measure_integral_bound
    (η : Measure ℝ) [IsFiniteMeasure η]
    (v : ℝ → H) (hv : MemLp v 2 η) :
    ‖∫ r, v r ∂η‖ ≤
      Real.sqrt (η.real Set.univ) * Real.sqrt (∫ r, ‖v r‖ ^ 2 ∂η) := by
  have hHolder : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have hNorm : MemLp (fun r => ‖v r‖) (ENNReal.ofReal (2 : ℝ)) η := by
    simpa using hv.norm
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) η :=
    memLp_const 1
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg hHolder
    (Eventually.of_forall fun r => norm_nonneg (v r))
    (Eventually.of_forall fun _ : ℝ => zero_le_one) hNorm hOne
  refine (norm_integral_le_integral_norm (μ := η) v).trans ?_
  have hPow (r : ℝ) : ‖v r‖ ^ (2 : ℝ) = ‖v r‖ ^ (2 : ℕ) := Real.rpow_two _
  simpa only [one_mul,mul_one,hPow,Real.rpow_two,one_pow,Real.one_rpow,
    one_div,Real.sqrt_eq_rpow,integral_const,smul_eq_mul,mul_comm] using hCS

/-- The initial endpoint may be exactly one. The half-open strip has the same
mass for the restricted and unrestricted measures, with no boundary atom. -/
private theorem ordered_closed_strip
    (D : Lp H 2 AxialLength) (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun r => D r) AxialLength a b ∧
    ‖∫ r in a..b, D r ∂AxialLength‖ ≤ Real.sqrt (b-a) *
      Real.sqrt (∫ r in Ioc a b, ‖D r‖ ^ 2 ∂AxialLength) := by
  let η := (volume : Measure ℝ).restrict (Ioc a b)
  have hη : AxialLength.restrict (Ioc a b) = η :=
    Measure.restrict_restrict_of_subset (fun _ h => ha.trans_lt h.1)
  let _ : IsFiniteMeasure η := ⟨by simp [η,Real.volume_Ioc]⟩
  have hD : MemLp (fun r => D r) 2 η := by
    rw [← hη]
    exact (Lp.memLp D).restrict (Ioc a b)
  have hVol : η.real Set.univ = b-a := by
    rw [MeasureTheory.measureReal_def]
    simp [η,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    change Integrable (fun r => D r) (AxialLength.restrict (Ioc a b))
    rw [hη]
    exact hD.integrable (by norm_num)
  · rw [intervalIntegral.integral_of_le hab]
    change ‖∫ r, D r ∂(AxialLength.restrict (Ioc a b))‖ ≤ Real.sqrt (b-a) *
      Real.sqrt (∫ r, ‖D r‖ ^ 2 ∂(AxialLength.restrict (Ioc a b)))
    rw [hη,← hVol]
    exact finite_measure_integral_bound η (fun r => D r) hD

end Strip

theorem actual_closed_halfline_integral_of_the_same_L2_row_has_its_strip_bound :
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (D : Lp H 2 AxialLength) (s t : ℝ), 1 ≤ s → 1 ≤ t →
      IntervalIntegrable (fun r => D r) AxialLength s t ∧
      ‖∫ r in s..t, D r ∂AxialLength‖ ≤ Real.sqrt |t-s| *
        Real.sqrt (∫ r in Ioc (min s t) (max s t), ‖D r‖ ^ 2 ∂AxialLength) := by
  intro H _ _ _ D s t hs ht
  rcases le_total s t with h | h
  · have hst := ordered_closed_strip D s t hs h
    simpa only [abs_of_nonneg (sub_nonneg.mpr h),min_eq_left h,max_eq_right h] using hst
  · have hts := ordered_closed_strip D t s ht h
    refine ⟨hts.1.symm,?_⟩
    have hFlip : (∫ r in s..t, D r ∂AxialLength) =
        -(∫ r in t..s, D r ∂AxialLength) :=
      intervalIntegral.integral_symm t s
    rw [hFlip,norm_neg,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,min_eq_right h,max_eq_left h]
    exact hts.2

section Primitive

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem closed_interval_integrable
    (G : Lp H 2 AxialLength) (s t : ClosedNativeRadius) :
    IntervalIntegrable (fun r => G r) AxialLength s.val t.val :=
  (actual_closed_halfline_integral_of_the_same_L2_row_has_its_strip_bound
    G s.val t.val s.property t.property).1

theorem nativeOrientedIncrement_add
    (G : Lp H 2 AxialLength) (r s t : ClosedNativeRadius) :
    nativeOrientedIncrement G r s + nativeOrientedIncrement G s t =
      nativeOrientedIncrement G r t :=
  intervalIntegral.integral_add_adjacent_intervals
    (closed_interval_integrable G r s) (closed_interval_integrable G s t)

omit [CompleteSpace H] in
private theorem strip_energy_le_row_norm
    (G : Lp H 2 AxialLength) (S : Set ℝ) :
    Real.sqrt (∫ r in S, ‖G r‖ ^ 2 ∂AxialLength) ≤ ‖G‖ := by
  calc
    _ ≤ Real.sqrt (∫ r, ‖G r‖ ^ 2 ∂AxialLength) :=
      Real.sqrt_le_sqrt (setIntegral_le_integral (μ := AxialLength)
        (Lp.memLp G).norm.integrable_sq (Eventually.of_forall fun r => sq_nonneg ‖G r‖))
    _ = ‖G‖ := by
      rw [← Pro002Resume.ProductL2Profile.toLp_norm_sq (Lp.memLp G),
        Lp.toLp_coeFn,Real.sqrt_sq (norm_nonneg _)]

theorem nativeOrientedIncrement_has_global_L2_bound
    (G : Lp H 2 AxialLength) (s t : ClosedNativeRadius) :
    ‖nativeOrientedIncrement G s t‖ ≤ Real.sqrt |t.val-s.val| * ‖G‖ := by
  have hstrip :=
    (actual_closed_halfline_integral_of_the_same_L2_row_has_its_strip_bound
      G s.val t.val s.property t.property).2
  exact hstrip.trans (mul_le_mul_of_nonneg_left
    (strip_energy_le_row_norm G (Ioc (min s.val t.val) (max s.val t.val)))
    (Real.sqrt_nonneg _))

def sameNativeClosedPrimitive (G : Lp H 2 AxialLength) (s : ClosedNativeRadius)
    (c : H) (r : ClosedNativeRadius) : H :=
  c + nativeOrientedIncrement G s r

private theorem closed_primitive_difference
    (G : Lp H 2 AxialLength) (a s t : ClosedNativeRadius) (c : H) :
    sameNativeClosedPrimitive G a c t - sameNativeClosedPrimitive G a c s =
      nativeOrientedIncrement G s t := by
  unfold sameNativeClosedPrimitive
  rw [← nativeOrientedIncrement_add G a s t]
  abel

theorem sameNativeClosedPrimitive_is_continuous
    (G : Lp H 2 AxialLength) (a : ClosedNativeRadius) (c : H) :
    Continuous (sameNativeClosedPrimitive G a c) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hup : Tendsto
      (fun t : ClosedNativeRadius => Real.sqrt |t.val-s.val| * ‖G‖) (𝓝 s) (𝓝 0) := by
    have hc : Continuous (fun t : ClosedNativeRadius => Real.sqrt |t.val-s.val| * ‖G‖) :=
      (Real.continuous_sqrt.comp
        ((continuous_subtype_val.sub continuous_const).abs)).mul continuous_const
    simpa only [sub_self,abs_zero,Real.sqrt_zero,zero_mul] using hc.tendsto s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ => norm_nonneg _)
  intro t
  change ‖sameNativeClosedPrimitive G a c t - sameNativeClosedPrimitive G a c s‖ ≤
    Real.sqrt |t.val-s.val| * ‖G‖
  rw [closed_primitive_difference]
  exact nativeOrientedIncrement_has_global_L2_bound G s t

end Primitive

def energyTailNorm {H : Type u} [NormedAddCommGroup H]
    (F : Lp H 2 AxialLength) (r : ℝ) : ℝ :=
  Real.sqrt (∫ s in Ioi r, ‖F s‖ ^ 2 ∂AxialLength)

theorem actual_native_tail_energy_tendsto_zero
    {H : Type u} [NormedAddCommGroup H] (F : Lp H 2 AxialLength) :
    Tendsto (energyTailNorm F) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => ∫ s in Ioi r, ‖F s‖ ^ 2 ∂AxialLength)
      atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (μ := AxialLength) (f := fun s => ‖F s‖ ^ 2)
      (b := fun r : ℝ => r) tendsto_id
  change Tendsto (fun r : ℝ => Real.sqrt (∫ s in Ioi r, ‖F s‖ ^ 2 ∂AxialLength))
    atTop (𝓝 0)
  simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h

section ActualSamples

variable {Y : Type u} [MeasurableSpace Y] {μ : Measure Y}

/-- Moving the anchor between two true samples gives the same primitive
everywhere on the closed ray. In particular the endpoint at one is
independent of the open radius used to evaluate the sample. -/
private theorem reanchor_true_scalar_primitive
    (G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (a b : ClosedNativeRadius) (v w : Lp ℝ 2 μ)
    (hvw : w - v = nativeOrientedIncrement G a b) :
    sameNativeClosedPrimitive G a v = sameNativeClosedPrimitive G b w := by
  funext t
  change v + nativeOrientedIncrement G a t = w + nativeOrientedIncrement G b t
  rw [← nativeOrientedIncrement_add G a b t,← hvw]
  abel

private theorem primitive_at_its_anchor
    (G : Lp (Lp ℝ 2 μ) 2 AxialLength) (a : ClosedNativeRadius) (v : Lp ℝ 2 μ) :
    sameNativeClosedPrimitive G a v a = v := by
  change v + (∫ r in a.val..a.val, G r ∂AxialLength) = v
  rw [intervalIntegral.integral_same,add_zero]

/-- A single selection of the actual classes supplies all open values and the
a.e. representative. The point two need not lie in the full-measure set. -/
private theorem identify_anchored_open_values
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (actual : ∀ r : ℝ, 1 < r → Lp ℝ 2 μ)
    (hRow : ∀ᵐ r ∂AxialLength, ∃ hr : 1 < r, actual r hr = F r)
    (hDiff : ∀ (s t : ℝ) (hs : 1 < s) (ht : 1 < t),
      actual t ht - actual s hs = nativeOrientedIncrement G ⟨s,hs.le⟩ ⟨t,ht.le⟩)
    (a : ℝ) (ha : 1 < a) :
    let T := sameNativeClosedPrimitive G ⟨a,ha.le⟩ (actual a ha)
    (∀ (r : ℝ) (hr : 1 < r), T ⟨r,hr.le⟩ = actual r hr) ∧
    (∀ᵐ r ∂AxialLength, T (closedRadius r) = F r) := by
  intro T
  have hAt (r : ℝ) (hr : 1 < r) : T ⟨r,hr.le⟩ = actual r hr := by
    have hAnchor : T = sameNativeClosedPrimitive G ⟨r,hr.le⟩ (actual r hr) :=
      reanchor_true_scalar_primitive G ⟨a,ha.le⟩ ⟨r,hr.le⟩
        (actual a ha) (actual r hr) (hDiff a r ha hr)
    rw [hAnchor]
    exact primitive_at_its_anchor G ⟨r,hr.le⟩ (actual r hr)
  refine ⟨hAt,?_⟩
  filter_upwards [hRow] with r hr
  obtain ⟨hr,hmatch⟩ := hr
  rw [closedRadius_at_open hr,hAt r hr]
  exact hmatch

end ActualSamples

/-- Fix the open sample at two and integrate the same jet in either direction.
Only the integral from two is used to assign a value at the closed endpoint. -/
theorem the_open_scalar_slices_have_one_continuous_closed_primitive :
  ∀ {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    (f g : ℝ → Y → ℝ)
    (_hf : MemLp (fun z : ℝ × Y => f z.1 z.2) 2 (AxialLength.prod μ))
    (_hg : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (AxialLength.prod μ))
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (_hF : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, F r y = f r y)
    (_hG : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, G r y = g r y)
    (_hMeas : ∀ r, 1 < r → AEStronglyMeasurable (f r) μ)
    (_hDer : ∀ r, 1 < r → ∀ y, HasDerivAt (fun t => f t y) (g r y) r)
    (_hCont : ∀ y, ContinuousOn (fun r => g r y) (Ioi 1)),
    ∃ T : ClosedNativeRadius → Lp ℝ 2 μ,
      (∀ᵐ r ∂AxialLength, T (closedRadius r) = F r) ∧
      (∀ s t, T t - T s = nativeOrientedIncrement G s t) ∧
      Continuous T ∧
      (∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f r) 2 μ,
        T ⟨r,hr.le⟩ = hL.toLp (f r)) := by
  intro Y _ μ _ f g hf hg F G hF hG hMeas hDer hCont
  obtain ⟨actual,hActual,hRow,hDiff⟩ :=
    the_scalar_product_read_gives_every_open_time_slice
      f g hf hg F G hF hG hMeas hDer hCont
  have ha : (1 : ℝ) < 2 := by norm_num
  let a : ClosedNativeRadius := ⟨2,ha.le⟩
  let c := actual 2 ha
  let T := sameNativeClosedPrimitive G a c
  obtain ⟨hAt,hRead⟩ := identify_anchored_open_values F G actual hRow hDiff 2 ha
  refine ⟨T,hRead,?_,sameNativeClosedPrimitive_is_continuous G a c,?_⟩
  · intro s t
    exact closed_primitive_difference G a s t c
  · intro r hr
    obtain ⟨hL,hvalue⟩ := hActual r hr
    exact ⟨hL,(hAt r hr).trans hvalue⟩

private theorem checkedExpected :
  ∀ {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    (f g : ℝ → Y → ℝ)
    (_hf : MemLp (fun z : ℝ × Y => f z.1 z.2) 2 (AxialLength.prod μ))
    (_hg : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (AxialLength.prod μ))
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (_hF : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, F r y = f r y)
    (_hG : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, G r y = g r y)
    (_hMeas : ∀ r, 1 < r → AEStronglyMeasurable (f r) μ)
    (_hDer : ∀ r, 1 < r → ∀ y, HasDerivAt (fun t => f t y) (g r y) r)
    (_hCont : ∀ y, ContinuousOn (fun r => g r y) (Ioi 1)),
    ∃ T : ClosedNativeRadius → Lp ℝ 2 μ,
      (∀ᵐ r ∂AxialLength, T (closedRadius r) = F r) ∧
      (∀ s t, T t - T s = nativeOrientedIncrement G s t) ∧
      Continuous T ∧
      (∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f r) 2 μ,
        T ⟨r,hr.le⟩ = hL.toLp (f r)) := the_open_scalar_slices_have_one_continuous_closed_primitive.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOpenScalarSlicesHaveOneContinuousClosedPrimitive
