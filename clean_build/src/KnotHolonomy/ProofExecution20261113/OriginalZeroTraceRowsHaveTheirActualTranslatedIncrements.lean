import KnotHolonomy.ProofExecution20261113.OriginalTheOpenScalarSlicesHaveOneContinuousClosedPrimitive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice
open OriginalTheOpenScalarSlicesHaveOneContinuousClosedPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalZeroTraceRowsHaveTheirActualTranslatedIncrements

universe u

section Helpers

variable {H : Type u} [NormedAddCommGroup H]

private theorem extension_mem (W : Lp H 2 AxialLength) :
    MemLp ((Ioi (1 : ℝ)).indicator (fun t => W t)) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioi).2 (Lp.memLp W)

private theorem extension_strong (W : Lp H 2 AxialLength) :
    StronglyMeasurable ((Ioi (1 : ℝ)).indicator (fun t => W t)) :=
  (Lp.stronglyMeasurable W).indicator measurableSet_Ioi

private theorem finite_interval {f : ℝ → H} (hf : MemLp f 2 volume) (x y : ℝ) :
    IntervalIntegrable f volume x y :=
  ⟨(hf.restrict (Ioc x y)).integrable fact_one_le_two_ennreal.elim,
    (hf.restrict (Ioc y x)).integrable fact_one_le_two_ennreal.elim⟩

private theorem extension_integral [InnerProductSpace ℝ H] (V : Lp H 2 AxialLength) (x : ℝ) :
    (∫ z in (1 : ℝ)..x, (Ioi (1 : ℝ)).indicator (fun t => V t) z) =
      nativeOrientedIncrement V ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ (closedRadius x) := by
  unfold nativeOrientedIncrement
  change _ = ∫ z in (1 : ℝ)..max 1 x, V z ∂AxialLength
  rcases le_total 1 x with hx | hx
  · rw [max_eq_right hx, intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_of_le hx, integral_indicator measurableSet_Ioi]
    unfold AxialLength
    rw [Measure.restrict_restrict measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioc, inter_comm]
  · rw [max_eq_left hx, intervalIntegral.integral_same,
      intervalIntegral.integral_of_ge hx, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hempty : Ioi (1 : ℝ) ∩ Ioc x 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (not_lt.mpr hz.2.2) hz.1
    simp [hempty]

private theorem extension_trace (U : Lp H 2 AxialLength) (T : ClosedNativeRadius → H)
    (hzero : T ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0)
    (hrep : ∀ᵐ t ∂AxialLength, T (closedRadius t) = U t) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (Ioi (1 : ℝ)).indicator (fun z => U z) t = T (closedRadius t) := by
  have hopen : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioi (1 : ℝ) → T (closedRadius t) = U t :=
    (ae_restrict_iff' measurableSet_Ioi).mp hrep
  filter_upwards [hopen] with t ht
  by_cases h : t ∈ Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem h]
    exact (ht h).symm
  · have hle : t ≤ 1 := le_of_not_gt h
    have hc : closedRadius t = ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ := by
      apply Subtype.ext
      exact max_eq_left hle
    rw [Set.indicator_of_notMem h, hc, hzero]

variable [InnerProductSpace ℝ H]

private theorem clamped_difference [CompleteSpace H] (V : Lp H 2 AxialLength) (x y : ℝ) :
    nativeOrientedIncrement V (closedRadius x) (closedRadius y) =
      ∫ z in x..y, (Ioi (1 : ℝ)).indicator (fun t => V t) z := by
  let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
  have hv : MemLp v 2 volume := extension_mem V
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (finite_interval hv 1 x) (finite_interval hv x y)
  have hnative := nativeOrientedIncrement_add V ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ (closedRadius x) (closedRadius y)
  apply add_left_cancel (a := nativeOrientedIncrement V ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ (closedRadius x))
  rw [hnative, ← extension_integral V x, ← extension_integral V y]
  exact hsum.symm

private theorem difference_ae [CompleteSpace H] (U V : Lp H 2 AxialLength) (T : ClosedNativeRadius → H)
    (hzero : T ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0)
    (hinc : ∀ s t, T t - T s = nativeOrientedIncrement V s t)
    (hrep : ∀ᵐ t ∂AxialLength, T (closedRadius t) = U t) (h : ℝ) :
    let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun z => U z)
    let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun z => V z)
    ∀ᵐ t ∂(volume : Measure ℝ), u₀ (t + h) - u₀ t = ∫ s in (0 : ℝ)..h, v (t + s) := by
  let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun z => U z)
  let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun z => V z)
  have hbase : ∀ᵐ t ∂(volume : Measure ℝ), u₀ t = T (closedRadius t) :=
    extension_trace U T hzero hrep
  have hshift : ∀ᵐ t ∂(volume : Measure ℝ), u₀ (t + h) = T (closedRadius (t + h)) :=
    (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae hbase
  change ∀ᵐ t ∂(volume : Measure ℝ), u₀ (t + h) - u₀ t = ∫ s in (0 : ℝ)..h, v (t + s)
  filter_upwards [hbase, hshift] with t ht hth
  rw [ht, hth, hinc, intervalIntegral.integral_comp_add_left v t, add_zero]
  exact clamped_difference V t (t + h)

private def timeMap (s : ℝ) : C(ℝ, ℝ) :=
  ⟨fun t => t + s, continuous_id.add continuous_const⟩

private theorem timeMap_preserves (s : ℝ) :
    MeasurePreserving (timeMap s) volume volume :=
  measurePreserving_add_right (volume : Measure ℝ) s

private theorem timeMap_continuous : Continuous timeMap :=
  ContinuousMap.continuous_of_continuous_uncurry timeMap
    (continuous_snd.add continuous_fst)

private theorem translated_pairing {f g : ℝ → H} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (s : ℝ) :
    let F := Lp.compMeasurePreserving (timeMap s) (timeMap_preserves s) (hf.toLp f)
    let G := hg.toLp g
    (fun t => ⟪F t, G t⟫_ℝ) =ᵐ[volume] (fun t => ⟪f (t + s), g t⟫_ℝ) := by
  let F := Lp.compMeasurePreserving (timeMap s) (timeMap_preserves s) (hf.toLp f)
  have hF : ∀ᵐ t ∂(volume : Measure ℝ), F t = hf.toLp f (timeMap s t) :=
    Lp.coeFn_compMeasurePreserving (hf.toLp f) (timeMap_preserves s)
  have hcomp : ∀ᵐ t ∂(volume : Measure ℝ), hf.toLp f (timeMap s t) = f (t + s) :=
    (timeMap_preserves s).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  change (fun t => ⟪F t, hg.toLp g t⟫_ℝ) =ᵐ[volume] (fun t => ⟪f (t + s), g t⟫_ℝ)
  filter_upwards [hF, hcomp, hg.coeFn_toLp] with t h₁ h₂ h₃
  simp only [h₁, h₂, h₃]

private theorem pairing_integrable {f g : ℝ → H} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (s : ℝ) :
    Integrable (fun t => ⟪f (t + s), g t⟫_ℝ) volume := by
  let F := Lp.compMeasurePreserving (timeMap s) (timeMap_preserves s) (hf.toLp f)
  exact (L2.integrable_inner (𝕜 := ℝ) F (hg.toLp g)).congr (translated_pairing hf hg s)

private theorem pairing_continuous {f g : ℝ → H} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    Continuous (fun s => ∫ t, ⟪f (t + s), g t⟫_ℝ) := by
  let F := fun s => Lp.compMeasurePreserving (timeMap s) (timeMap_preserves s) (hf.toLp f)
  have hconst : Continuous (fun _ : ℝ => hf.toLp f) := continuous_const
  have hF : Continuous F :=
    hconst.compMeasurePreservingLp timeMap_continuous timeMap_preserves ENNReal.ofNat_ne_top
  have hpair : Continuous (fun s => ⟪F s, hg.toLp g⟫_ℝ) := hF.inner continuous_const
  apply hpair.congr
  intro s
  rw [L2.inner_def]
  exact integral_congr_ae (translated_pairing hf hg s)

private theorem pairing_norm_bound {f g : ℝ → H} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (s : ℝ) :
    (∫ t, ‖⟪f (t + s), g t⟫_ℝ‖) ≤ (∫ t, ‖f t‖ ^ 2) + ∫ t, ‖g t‖ ^ 2 := by
  have hs : MemLp (fun t => f (t + s)) 2 volume :=
    hf.comp_measurePreserving (timeMap_preserves s)
  have hs₂ : Integrable (fun t => ‖f (t + s)‖ ^ 2) volume := hs.norm.integrable_sq
  have hg₂ : Integrable (fun t => ‖g t‖ ^ 2) volume := hg.norm.integrable_sq
  have hmono : ∀ t, ‖⟪f (t + s), g t⟫_ℝ‖ ≤ ‖f (t + s)‖ ^ 2 + ‖g t‖ ^ 2 := by
    intro t
    apply (norm_inner_le_norm (𝕜 := ℝ) (f (t + s)) (g t)).trans
    nlinarith [sq_nonneg (‖f (t + s)‖ - ‖g t‖), sq_nonneg ‖f (t + s)‖, sq_nonneg ‖g t‖]
  calc
    _ ≤ ∫ t, ‖f (t + s)‖ ^ 2 + ‖g t‖ ^ 2 :=
      integral_mono (pairing_integrable hf hg s).norm (hs₂.add hg₂) hmono
    _ = (∫ t, ‖f (t + s)‖ ^ 2) + ∫ t, ‖g t‖ ^ 2 := integral_add hs₂ hg₂
    _ = _ := by
      have htrans : (∫ t, ‖f (t + s)‖ ^ 2) = ∫ t, ‖f t‖ ^ 2 :=
        integral_add_right_eq_self (fun t => ‖f t‖ ^ 2) s
      rw [htrans]

private theorem pairing_product_measurable {f g : ℝ → H}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun p : ℝ × ℝ => ⟪f (p.2 + p.1), g p.2⟫_ℝ) := by
  have hplus : Measurable (fun p : ℝ × ℝ => p.2 + p.1) := measurable_snd.add measurable_fst
  have hleft : StronglyMeasurable (fun p : ℝ × ℝ => f (p.2 + p.1)) :=
    hf.comp_measurable hplus
  have hright : StronglyMeasurable (fun p : ℝ × ℝ => g p.2) :=
    hg.comp_measurable measurable_snd
  exact hleft.inner hright

private theorem pairing_product_integrable {f g : ℝ → H}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hmf : StronglyMeasurable f) (hmg : StronglyMeasurable g)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ => ⟪f (p.2 + p.1), g p.2⟫_ℝ) (μ.prod volume) := by
  let k := fun p : ℝ × ℝ => ⟪f (p.2 + p.1), g p.2⟫_ℝ
  let C := (∫ t, ‖f t‖ ^ 2) + ∫ t, ‖g t‖ ^ 2
  have hk : AEStronglyMeasurable k (μ.prod volume) :=
    (pairing_product_measurable hmf hmg).aestronglyMeasurable
  have hsection : ∀ᵐ s ∂μ, Integrable (fun t => k (s, t)) volume :=
    Eventually.of_forall (pairing_integrable hf hg)
  have hmeas : AEStronglyMeasurable (fun s => ∫ t, ‖k (s, t)‖) μ :=
    hk.norm.integral_prod_right'
  have hmajorant : Integrable (fun _ : ℝ => C) μ := integrable_const C
  refine (integrable_prod_iff hk).mpr ⟨hsection, hmajorant.mono' hmeas ?_⟩
  refine Eventually.of_forall fun s => ?_
  change ‖∫ t, ‖k (s, t)‖‖ ≤ C
  have hnonneg : 0 ≤ ∫ t, ‖k (s, t)‖ := integral_nonneg fun t => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact pairing_norm_bound hf hg s

omit [InnerProductSpace ℝ H] in
private theorem translated_intervals {v : ℝ → H} (hv : MemLp v 2 volume)
    (t a b : ℝ) : IntervalIntegrable (fun s => v (t + s)) volume a b := by
  have ht : MemLp (fun s => v (t + s)) 2 volume :=
    hv.comp_measurePreserving (measurePreserving_add_left (volume : Measure ℝ) t)
  exact finite_interval ht a b

omit [InnerProductSpace ℝ H] in
private theorem extension_norm (V : Lp H 2 AxialLength) :
    ‖(extension_mem V).toLp ((Ioi (1 : ℝ)).indicator (fun t => V t))‖ = ‖V‖ := by
  rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi]
  exact (Lp.norm_def V).symm

private theorem native_pairing_at_zero (V R : Lp H 2 AxialLength) :
    let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
    let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
    (∫ t, ⟪v (t + 0), r t⟫_ℝ) = ⟪V, R⟫_ℝ := by
  let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
  let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
  let k := fun t => ⟪V t, R t⟫_ℝ
  have hpoint : (fun t => ⟪v (t + 0), r t⟫_ℝ) = (Ioi (1 : ℝ)).indicator k := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [add_zero, v, r, Set.indicator_of_mem ht, k]
    · simp only [add_zero, v, r, Set.indicator_of_notMem ht, inner_zero_right]
  change (∫ t, ⟪v (t + 0), r t⟫_ℝ) = ⟪V, R⟫_ℝ
  rw [hpoint, integral_indicator measurableSet_Ioi]
  exact (L2.inner_def V R).symm

private theorem native_pairing_bound (V R : Lp H 2 AxialLength) (s : ℝ) :
    let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
    let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
    ‖∫ t, ⟪v (t + s), r t⟫_ℝ‖ ≤ ‖V‖ * ‖R‖ := by
  let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
  let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
  let F := Lp.compMeasurePreserving (timeMap s) (timeMap_preserves s) ((extension_mem V).toLp v)
  let G := (extension_mem R).toLp r
  have hF : ‖F‖ = ‖V‖ := by
    unfold F
    rw [Lp.norm_compMeasurePreserving]
    exact extension_norm V
  have hG : ‖G‖ = ‖R‖ := extension_norm R
  have hpair : ⟪F, G⟫_ℝ = ∫ t, ⟪v (t + s), r t⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (translated_pairing (extension_mem V) (extension_mem R) s)
  change ‖∫ t, ⟪v (t + s), r t⟫_ℝ‖ ≤ ‖V‖ * ‖R‖
  rw [← hpair, ← hF, ← hG]
  exact norm_inner_le_norm F G

private theorem pairing_reflection (f g : ℝ → H) (s : ℝ) :
    (∫ t, ⟪f (t + s), g t⟫_ℝ) = ∫ t, ⟪g (t + -s), f t⟫_ℝ := by
  let k := fun t => ⟪g (t + -s), f t⟫_ℝ
  have hshift : (∫ t, k (t + s)) = ∫ t, k t := integral_add_right_eq_self k s
  refine Eq.trans ?_ hshift
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change ⟪f (t + s), g t⟫_ℝ = ⟪g (t + s + -s), f (t + s)⟫_ℝ
  rw [add_assoc, add_neg_cancel, add_zero, real_inner_comm]

private theorem clamped_holder [CompleteSpace H] (V : Lp H 2 AxialLength) (T : ClosedNativeRadius → H)
    (hinc : ∀ s t, T t - T s = nativeOrientedIncrement V s t) (x y : ℝ) :
    ‖T (closedRadius y) - T (closedRadius x)‖ ≤ Real.sqrt |y - x| * ‖V‖ := by
  have hclamp : |(closedRadius y).val - (closedRadius x).val| ≤ |y - x| := by
    change |max 1 y - max 1 x| ≤ |y - x|
    rw [max_comm 1 y, max_comm 1 x]
    exact abs_max_sub_max_le_abs y x 1
  rw [hinc]
  exact (nativeOrientedIncrement_has_global_L2_bound V (closedRadius x)
    (closedRadius y)).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hclamp)
      (norm_nonneg V))

private theorem clamped_continuity [CompleteSpace H] (V : Lp H 2 AxialLength) (T : ClosedNativeRadius → H)
    (hzero : T ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0)
    (hinc : ∀ s t, T t - T s = nativeOrientedIncrement V s t) :
    Continuous (fun x => T (closedRadius x)) := by
  let start : ClosedNativeRadius := ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩
  have hprimitive : T = sameNativeClosedPrimitive V start 0 := by
    funext r
    have hstart : T start = 0 := hzero
    have hvalue := hinc start r
    rw [hstart, sub_zero] at hvalue
    unfold sameNativeClosedPrimitive
    rw [zero_add]
    exact hvalue
  rw [hprimitive]
  exact (sameNativeClosedPrimitive_is_continuous V start 0).comp closedRadius_is_continuous

private theorem increments_bounded_ae [CompleteSpace H] (U V : Lp H 2 AxialLength) (T : ClosedNativeRadius → H)
    (hzero : T ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0)
    (hinc : ∀ s t, T t - T s = nativeOrientedIncrement V s t)
    (hrep : ∀ᵐ t ∂AxialLength, T (closedRadius t) = U t) (h : ℝ) :
    let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun z => U z)
    ∀ᵐ t ∂(volume : Measure ℝ), ‖u₀ (t + h) - u₀ t‖ ≤ Real.sqrt |h| * ‖V‖ := by
  let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun z => U z)
  have hbase : ∀ᵐ t ∂(volume : Measure ℝ), u₀ t = T (closedRadius t) :=
    extension_trace U T hzero hrep
  have hshift : ∀ᵐ t ∂(volume : Measure ℝ), u₀ (t + h) = T (closedRadius (t + h)) :=
    (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae hbase
  change ∀ᵐ t ∂(volume : Measure ℝ), ‖u₀ (t + h) - u₀ t‖ ≤ Real.sqrt |h| * ‖V‖
  filter_upwards [hbase, hshift] with t ht hth
  rw [hth, ht]
  simpa only [add_sub_cancel_left] using clamped_holder V T hinc t (t + h)

end Helpers

theorem zero_trace_rows_have_their_actual_translated_increments :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V R : Lp H 2 AxialLength) (T : ClosedNativeRadius → H),
    T ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0 →
    (∀ s t, T t - T s = nativeOrientedIncrement V s t) →
    (∀ᵐ t ∂AxialLength, T (closedRadius t) = U t) →
    let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => U t)
    let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
    let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
    MemLp u₀ 2 volume ∧ MemLp v 2 volume ∧ MemLp r 2 volume ∧
    (∀ h : ℝ, ∀ᵐ t ∂(volume : Measure ℝ),
      u₀ (t + h) - u₀ t = ∫ s in (0 : ℝ)..h, v (t + s)) ∧
    (∀ t a b : ℝ, IntervalIntegrable (fun s => v (t + s)) volume a b) ∧
    (∀ s : ℝ, Integrable (fun t => ⟪u₀ (t + s), r t⟫_ℝ) volume) ∧
    (∀ s : ℝ, Integrable (fun t => ⟪v (t + s), r t⟫_ℝ) volume) ∧
    Continuous (fun s => ∫ t, ⟪v (t + s), r t⟫_ℝ) ∧
    (∀ a b : ℝ, Integrable (fun p : ℝ × ℝ => ⟪v (p.2 + p.1), r p.2⟫_ℝ)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod volume)) ∧
    (∀ s : ℝ, (∫ t, ‖⟪v (t + s), r t⟫_ℝ‖) ≤
      (∫ t, ‖v t‖ ^ 2) + ∫ t, ‖r t‖ ^ 2) ∧
    ((∫ t, ⟪v (t + 0), r t⟫_ℝ) = ⟪V, R⟫_ℝ) ∧
    (∀ s : ℝ, ‖∫ t, ⟪v (t + s), r t⟫_ℝ‖ ≤ ‖V‖ * ‖R‖) ∧
    (∀ s : ℝ, (∫ t, ⟪u₀ (t + s), r t⟫_ℝ) = ∫ t, ⟪r (t + -s), u₀ t⟫_ℝ) ∧
    ((∫ t, ⟪u₀ (t + 0), r t⟫_ℝ) = ⟪U, R⟫_ℝ) ∧
    (∀ s : ℝ, ‖∫ t, ⟪u₀ (t + s), r t⟫_ℝ‖ ≤ ‖U‖ * ‖R‖) ∧
    Continuous (fun x => T (closedRadius x)) ∧
    ((fun x => u₀ x) =ᵐ[volume] (fun x => T (closedRadius x))) ∧
    (∀ h : ℝ, ∀ᵐ t ∂(volume : Measure ℝ),
      ‖u₀ (t + h) - u₀ t‖ ≤ Real.sqrt |h| * ‖V‖) := by
  intro H _ _ _ U V R T hzero hinc hrep
  let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => U t)
  let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
  let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
  have hu : MemLp u₀ 2 volume := extension_mem U
  have hv : MemLp v 2 volume := extension_mem V
  have hr : MemLp r 2 volume := extension_mem R
  have hmv : StronglyMeasurable v := extension_strong V
  have hmr : StronglyMeasurable r := extension_strong R
  refine ⟨hu, hv, hr, difference_ae U V T hzero hinc hrep, translated_intervals hv,
    pairing_integrable hu hr, pairing_integrable hv hr, pairing_continuous hv hr,
    ?_, pairing_norm_bound hv hr, native_pairing_at_zero V R,
    native_pairing_bound V R, pairing_reflection u₀ r,
    native_pairing_at_zero U R, native_pairing_bound U R, clamped_continuity V T hzero hinc,
    extension_trace U T hzero hrep, increments_bounded_ae U V T hzero hinc hrep⟩
  intro a b
  exact pairing_product_integrable hv hr hmv hmr (volume.restrict (Ioc a b))

private theorem checkedExpected :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V R : Lp H 2 AxialLength) (T : ClosedNativeRadius → H),
    T ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0 →
    (∀ s t, T t - T s = nativeOrientedIncrement V s t) →
    (∀ᵐ t ∂AxialLength, T (closedRadius t) = U t) →
    let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => U t)
    let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
    let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
    MemLp u₀ 2 volume ∧ MemLp v 2 volume ∧ MemLp r 2 volume ∧
    (∀ h : ℝ, ∀ᵐ t ∂(volume : Measure ℝ),
      u₀ (t + h) - u₀ t = ∫ s in (0 : ℝ)..h, v (t + s)) ∧
    (∀ t a b : ℝ, IntervalIntegrable (fun s => v (t + s)) volume a b) ∧
    (∀ s : ℝ, Integrable (fun t => ⟪u₀ (t + s), r t⟫_ℝ) volume) ∧
    (∀ s : ℝ, Integrable (fun t => ⟪v (t + s), r t⟫_ℝ) volume) ∧
    Continuous (fun s => ∫ t, ⟪v (t + s), r t⟫_ℝ) ∧
    (∀ a b : ℝ, Integrable (fun p : ℝ × ℝ => ⟪v (p.2 + p.1), r p.2⟫_ℝ)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod volume)) ∧
    (∀ s : ℝ, (∫ t, ‖⟪v (t + s), r t⟫_ℝ‖) ≤
      (∫ t, ‖v t‖ ^ 2) + ∫ t, ‖r t‖ ^ 2) ∧
    ((∫ t, ⟪v (t + 0), r t⟫_ℝ) = ⟪V, R⟫_ℝ) ∧
    (∀ s : ℝ, ‖∫ t, ⟪v (t + s), r t⟫_ℝ‖ ≤ ‖V‖ * ‖R‖) ∧
    (∀ s : ℝ, (∫ t, ⟪u₀ (t + s), r t⟫_ℝ) = ∫ t, ⟪r (t + -s), u₀ t⟫_ℝ) ∧
    ((∫ t, ⟪u₀ (t + 0), r t⟫_ℝ) = ⟪U, R⟫_ℝ) ∧
    (∀ s : ℝ, ‖∫ t, ⟪u₀ (t + s), r t⟫_ℝ‖ ≤ ‖U‖ * ‖R‖) ∧
    Continuous (fun x => T (closedRadius x)) ∧
    ((fun x => u₀ x) =ᵐ[volume] (fun x => T (closedRadius x))) ∧
    (∀ h : ℝ, ∀ᵐ t ∂(volume : Measure ℝ),
      ‖u₀ (t + h) - u₀ t‖ ≤ Real.sqrt |h| * ‖V‖) := zero_trace_rows_have_their_actual_translated_increments.{u}

end KnotHolonomy.ProofExecution20261113.OriginalZeroTraceRowsHaveTheirActualTranslatedIncrements
