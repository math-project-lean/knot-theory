import KnotHolonomy.ProofExecution20261113.OriginalBodyProductH2HasItsActualStrongL2Trace
import Pro002Resume.ProductL2LinearRead
import Pro002Resume.ProductL2Profile
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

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
open OriginalBodyTemporalSobolevTraceAuthoring
  (all_axial_slices_have_same_native_L2_of_true_product_jets)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheScalarProductReadGivesEveryOpenTimeSlice

abbrev AxialLength : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))

abbrev ClosedNativeRadius := ↥(Set.Ici (1 : ℝ))

def closedRadius (r : ℝ) : ClosedNativeRadius :=
  ⟨max (1 : ℝ) r,le_max_left 1 r⟩

theorem closedRadius_at_open {r : ℝ} (hr : 1 < r) :
    closedRadius r = ⟨r,hr.le⟩ :=
  Subtype.ext (max_eq_right hr.le)

theorem closedRadius_is_continuous : Continuous closedRadius := by
  have hc : Continuous (fun r : ℝ => max (1 : ℝ) r) :=
    continuous_const.max continuous_id
  exact hc.subtype_mk (fun r => show (1 : ℝ) ≤ max (1 : ℝ) r from le_max_left 1 r)

theorem closed_nativeRadius_to_real_tendsto_atTop :
    Tendsto (Subtype.val : ClosedNativeRadius → ℝ) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [eventually_ge_atTop (closedRadius b)] with x hx
  change (closedRadius b).val ≤ x.val at hx
  exact (le_max_right (1 : ℝ) b).trans hx

def nativeOrientedIncrement.{u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : Lp H 2 AxialLength) (s t : ClosedNativeRadius) : H :=
  ∫ r in s.val..t.val, G r ∂AxialLength

end KnotHolonomy.ProofExecution20261113.OriginalTheScalarProductReadGivesEveryOpenTimeSlice

namespace KnotHolonomy.ProofExecution20261113.OriginalTheScalarProductReadGivesEveryOpenTimeSlice

universe u

section ProductRead

universe v

variable {Y : Type u} [MeasurableSpace Y] {E : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] {μ : Measure Y} [SFinite μ] [IsSeparable μ]

/-- The spatial reader expects the spatial coordinate first. Keep the physical
measure in its original order until applying this isometry. -/
private def radiusSpaceSwap :
    Lp E 2 (AxialLength.prod μ) →ₗᵢ[ℝ] Lp E 2 (μ.prod AxialLength) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.swap
    (Measure.measurePreserving_swap (μ := μ) (ν := AxialLength))

def originalNativeTimeProfile :
    Lp E 2 (AxialLength.prod μ) →ₗᵢ[ℝ] Lp (Lp E 2 μ) 2 AxialLength :=
  Pro002Resume.ProductL2LinearRead.linearRead.comp radiusSpaceSwap

theorem originalNativeTimeProfile_reads_all_same_original_coefficients
    (U : Lp E 2 (AxialLength.prod μ)) :
    ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, originalNativeTimeProfile U t y = U (t,y) := by
  let W := radiusSpaceSwap U
  have hSwap : (fun z : Y × ℝ => W z) =ᵐ[μ.prod AxialLength]
      (fun z : Y × ℝ => U (z.2,z.1)) :=
    Lp.coeFn_compMeasurePreserving U
      (Measure.measurePreserving_swap (μ := μ) (ν := AxialLength))
  have hF : ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, W (y,t) = U (t,y) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := AxialLength) (ν := μ)).quasiMeasurePreserving.ae
        hSwap)
  filter_upwards [Pro002Resume.ProductL2LinearRead.read_coefficients W,hF] with t ht hts
  filter_upwards [ht,hts] with y hy hys
  change Pro002Resume.ProductL2LinearRead.read W t y = U (t,y)
  exact hy.trans hys

private theorem profile_norm_sq_ae
    (U : Lp E 2 (AxialLength.prod μ)) :
    ∀ᵐ t ∂AxialLength, ‖originalNativeTimeProfile U t‖ ^ 2 =
      ∫ y, ‖U (t,y)‖ ^ 2 ∂μ := by
  filter_upwards [originalNativeTimeProfile_reads_all_same_original_coefficients U] with t ht
  let F := originalNativeTimeProfile U t
  calc
    ‖F‖ ^ 2 = inner ℝ F F := by rw [real_inner_self_eq_norm_sq]
    _ = ∫ y, inner ℝ (F y) (F y) ∂μ := L2.inner_def F F
    _ = ∫ y, ‖U (t,y)‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ht] with y hy
      rw [real_inner_self_eq_norm_sq,show F y = U (t,y) from hy]

/-- Keep the time restriction on the physical product when measuring energy. -/
theorem originalNativeTimeProfile_preserves_same_measured_restricted_energy
    (U : Lp E 2 (AxialLength.prod μ)) (s : Set ℝ) (_hs : MeasurableSet s) :
    (∫ t in s, ‖originalNativeTimeProfile U t‖ ^ 2 ∂AxialLength) =
      ∫ z : ℝ × Y, ‖U z‖ ^ 2 ∂((AxialLength.restrict s).prod μ) := by
  have hMono : (AxialLength.restrict s).prod μ ≤ AxialLength.prod μ :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hInt : Integrable (fun z : ℝ × Y => ‖U z‖ ^ 2) ((AxialLength.restrict s).prod μ) :=
    ((Lp.memLp U).norm.integrable_sq).mono_measure hMono
  calc
    _ = ∫ t, (∫ y, ‖U (t,y)‖ ^ 2 ∂μ) ∂(AxialLength.restrict s) :=
      integral_congr_ae (ae_restrict_of_ae (profile_norm_sq_ae U))
    _ = _ := (integral_prod (fun z : ℝ × Y => ‖U z‖ ^ 2) hInt).symm

end ProductRead

section ScalarStrip

variable {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]

/-- On a finite strip the constant-in-time test vector has finite product
energy. This permits both orders of integration of its pairing with the jet. -/
private theorem strip_pairing_integrable
    (η : Measure ℝ) [IsFiniteMeasure η] (g : ℝ × Y → ℝ)
    (hg : MemLp g 2 (η.prod μ)) (w : Lp ℝ 2 μ) :
    Integrable (fun z : ℝ × Y => inner ℝ (w z.2) (g z)) (η.prod μ) := by
  have hw : MemLp (fun z : ℝ × Y => w z.2) 2 (η.prod μ) :=
    (Lp.memLp w).comp_snd η
  refine (L2.integrable_inner (𝕜 := ℝ)
    (hw.toLp (fun z : ℝ × Y => w z.2)) (hg.toLp g)).congr ?_
  filter_upwards [hw.coeFn_toLp,hg.coeFn_toLp] with z hz hg'
  simp only [hz,hg']

/-- Test against an arbitrary spatial L² function before integrating in time.
A chosen representative of a Bochner integral need never be evaluated. -/
private theorem scalar_strip_pairing
    (η : Measure ℝ) [IsFiniteMeasure η] (g : ℝ → Y → ℝ)
    (G : Lp (Lp ℝ 2 μ) 2 AxialLength) (hη : η ≤ AxialLength)
    (hg : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (AxialLength.prod μ))
    (hG : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, G r y = g r y)
    (hEach : ∀ y : Y, Integrable (fun r => g r y) η)
    (w : Lp ℝ 2 μ) :
    (∫ y, inner ℝ (w y) (∫ r, g r y ∂η) ∂μ) = inner ℝ w (∫ r, G r ∂η) := by
  have hGI : Integrable (fun r => G r) η :=
    ((Lp.memLp G).mono_measure hη).integrable (by norm_num)
  have hgI : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (η.prod μ) :=
    hg.mono_measure (Measure.prod_mono hη le_rfl)
  let J : ℝ × Y → ℝ := fun z => inner ℝ (w z.2) (g z.1 z.2)
  have hJ : Integrable J (η.prod μ) :=
    strip_pairing_integrable η _ hgI w
  calc
    _ = ∫ y, (∫ r, J (r,y) ∂η) ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      have hh := (innerSL ℝ (w y)).integral_comp_comm (hEach y)
      simpa only [J,innerSL_apply_apply] using hh.symm
    _ = ∫ z, J z ∂(η.prod μ) := (integral_prod_symm _ hJ).symm
    _ = ∫ r, (∫ y, J (r,y) ∂μ) ∂η := integral_prod _ hJ
    _ = ∫ r, inner ℝ w (G r) ∂η := by
      apply integral_congr_ae
      filter_upwards [ae_mono hη hG] with r hr
      rw [L2.inner_def]
      exact integral_congr_ae (hr.mono fun y hy => by simp only [J,hy])
    _ = _ := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ w).integral_comp_comm hGI

omit [MeasurableSpace Y] in
/-- Each literal scalar line satisfies FTC on the strip, including both
endpoints. Its integral uses the ordinary interval measure. -/
private theorem actual_scalar_line_integral
    (f g : ℝ → Y → ℝ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hDer : ∀ r, 1 < r → ∀ y, HasDerivAt (fun t => f t y) (g r y) r)
    (hCont : ∀ y, ContinuousOn (fun r => g r y) (Ioi 1)) (y : Y) :
    Integrable (fun r => g r y) ((volume : Measure ℝ).restrict (Ioc a b)) ∧
    f b y - f a y = ∫ r in Ioc a b, g r y := by
  have hd : ContinuousOn (fun r => g r y) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (hCont y).mono (fun _ hr => ha.trans_le hr.1)
  have hi : IntervalIntegrable (fun r => g r y) volume a b :=
    hd.intervalIntegrable
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi,?_⟩
  rw [← intervalIntegral.integral_of_le hab]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro r hr
  rw [uIcc_of_le hab] at hr
  exact hDer r (ha.trans_le hr.1) y

omit [SFinite μ] in
private theorem literal_endpoint_difference
    (f : ℝ → Y → ℝ) {a b : ℝ}
    (haLp : MemLp (f a) 2 μ) (hbLp : MemLp (f b) 2 μ) :
    ∀ᵐ y ∂μ, (hbLp.toLp (f b) - haLp.toLp (f a)) y = f b y - f a y := by
  filter_upwards [Lp.coeFn_sub (hbLp.toLp (f b)) (haLp.toLp (f a)),
    hbLp.coeFn_toLp,haLp.coeFn_toLp] with y hsub hb ha
  rw [hsub]
  change (hbLp.toLp (f b)) y - (haLp.toLp (f a)) y = f b y - f a y
  rw [hb,ha]

private theorem ordered_scalar_increment
    (f g : ℝ → Y → ℝ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (haLp : MemLp (f a) 2 μ) (hbLp : MemLp (f b) 2 μ)
    (hg : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (AxialLength.prod μ))
    (G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (hG : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, G r y = g r y)
    (hDer : ∀ r, 1 < r → ∀ y, HasDerivAt (fun t => f t y) (g r y) r)
    (hCont : ∀ y, ContinuousOn (fun r => g r y) (Ioi 1)) :
    hbLp.toLp (f b) - haLp.toLp (f a) = ∫ r in a..b, G r ∂AxialLength := by
  let η := (volume : Measure ℝ).restrict (Ioc a b)
  have hηEq : AxialLength.restrict (Ioc a b) = η :=
    Measure.restrict_restrict_of_subset (fun _ h => ha.trans h.1)
  let _ : IsFiniteMeasure η := ⟨by simp [η,Real.volume_Ioc]⟩
  have hη : η ≤ AxialLength := by
    rw [← hηEq]
    exact Measure.restrict_le_self
  have hLine := actual_scalar_line_integral f g ha hab hDer hCont
  have hEach (y : Y) : Integrable (fun r => g r y) η := (hLine y).1
  let L := hbLp.toLp (f b) - haLp.toLp (f a)
  let Q := ∫ r, G r ∂η
  have hL : ∀ᵐ y ∂μ, L y = ∫ r, g r y ∂η := by
    filter_upwards [literal_endpoint_difference f haLp hbLp] with y hy
    exact hy.trans (hLine y).2
  have hTest (w : Lp ℝ 2 μ) : inner ℝ w L = inner ℝ w Q := by
    calc
      _ = ∫ y, inner ℝ (w y) (L y) ∂μ := L2.inner_def w L
      _ = ∫ y, inner ℝ (w y) (∫ r, g r y ∂η) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hL] with y hy
        rw [hy]
      _ = _ := scalar_strip_pairing η g G hη hg hG hEach w
  have hZero : inner ℝ (L - Q) (L - Q) = 0 := by
    rw [inner_sub_right,hTest (L - Q),sub_self]
  rw [intervalIntegral.integral_of_le hab]
  change L = ∫ r, G r ∂(AxialLength.restrict (Ioc a b))
  rw [hηEq]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hZero)

end ScalarStrip

/-- The product assumptions give an actual spatial L² class for every open
radius. Oriented differences of these very classes integrate the prescribed
time row, including when the endpoints are in descending order. -/
theorem the_scalar_product_read_gives_every_open_time_slice :
  ∀ {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    (f g : ℝ → Y → ℝ)
    (hf : MemLp (fun z : ℝ × Y => f z.1 z.2) 2 (AxialLength.prod μ))
    (hg : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (AxialLength.prod μ))
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (hF : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, F r y = f r y)
    (hG : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, G r y = g r y)
    (hMeas : ∀ r, 1 < r → AEStronglyMeasurable (f r) μ)
    (hDer : ∀ r, 1 < r → ∀ y, HasDerivAt (fun t => f t y) (g r y) r)
    (hCont : ∀ y, ContinuousOn (fun r => g r y) (Ioi 1)),
    ∃ actual : ∀ r : ℝ, 1 < r → Lp ℝ 2 μ,
      (∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f r) 2 μ,
        actual r hr = hL.toLp (f r)) ∧
      (∀ᵐ r ∂AxialLength, ∃ hr : 1 < r, actual r hr = F r) ∧
      (∀ (s t : ℝ) (hs : 1 < s) (ht : 1 < t),
        actual t ht - actual s hs = nativeOrientedIncrement G ⟨s,hs.le⟩ ⟨t,ht.le⟩) := by
  intro Y _ μ _ f g hf hg F G hF hG hMeas hDer hCont
  have swap : MeasurePreserving (Prod.swap : Y × ℝ → ℝ × Y)
      (μ.prod AxialLength) (AxialLength.prod μ) :=
    Measure.measurePreserving_swap (μ := μ) (ν := AxialLength)
  obtain ⟨slice,_hSliceBound⟩ :=
    all_axial_slices_have_same_native_L2_of_true_product_jets
      (μ := μ) (E := ℝ) 1 f g (hf.comp_measurePreserving swap)
      (hg.comp_measurePreserving swap) hMeas hDer hCont
  let actual (r : ℝ) (hr : 1 < r) := (slice r hr).toLp (f r)
  refine ⟨actual,fun r hr => ⟨slice r hr,rfl⟩,?_,?_⟩
  · have hopen : ∀ᵐ r ∂AxialLength, 1 < r :=
      ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi 1) measurableSet_Ioi
    filter_upwards [hopen,hF] with r hr hfr
    refine ⟨hr,?_⟩
    apply Lp.ext
    have he : (fun y => F r y) =ᵐ[μ] f r := hfr
    exact ((slice r hr).coeFn_toLp).trans he.symm
  · intro s t hs ht
    rcases le_total s t with h | h
    · exact ordered_scalar_increment f g hs h (slice s hs) (slice t ht) hg G hG hDer hCont
    · have hback : actual s hs - actual t ht = ∫ r in t..s, G r ∂AxialLength :=
        ordered_scalar_increment f g ht h (slice t ht) (slice s hs) hg G hG hDer hCont
      change actual t ht - actual s hs = ∫ r in s..t, G r ∂AxialLength
      rw [intervalIntegral.integral_symm t s,← hback,neg_sub]

private theorem checkedExpected :
  ∀ {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    (f g : ℝ → Y → ℝ)
    (hf : MemLp (fun z : ℝ × Y => f z.1 z.2) 2 (AxialLength.prod μ))
    (hg : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (AxialLength.prod μ))
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (hF : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, F r y = f r y)
    (hG : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, G r y = g r y)
    (hMeas : ∀ r, 1 < r → AEStronglyMeasurable (f r) μ)
    (hDer : ∀ r, 1 < r → ∀ y, HasDerivAt (fun t => f t y) (g r y) r)
    (hCont : ∀ y, ContinuousOn (fun r => g r y) (Ioi 1)),
    ∃ actual : ∀ r : ℝ, 1 < r → Lp ℝ 2 μ,
      (∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f r) 2 μ,
        actual r hr = hL.toLp (f r)) ∧
      (∀ᵐ r ∂AxialLength, ∃ hr : 1 < r, actual r hr = F r) ∧
      (∀ (s t : ℝ) (hs : 1 < s) (ht : 1 < t),
        actual t ht - actual s hs = nativeOrientedIncrement G ⟨s,hs.le⟩ ⟨t,ht.le⟩) := the_scalar_product_read_gives_every_open_time_slice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheScalarProductReadGivesEveryOpenTimeSlice
