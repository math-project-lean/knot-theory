import KnotHolonomy.ProofExecution20261113.OriginalZeroTraceRowsHaveTheirActualTranslatedIncrements
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp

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
open OriginalZeroTraceRowsHaveTheirActualTranslatedIncrements

namespace KnotHolonomy.ProofExecution20261113.OriginalZeroTraceCorrelationsDifferentiateAlongActualTimeTranslations

universe u

section Helpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem pairing_of_interval (f : ℝ → H) (z : H) (a b : ℝ)
    (hf : IntervalIntegrable f volume a b) :
    ⟪(∫ s in a..b, f s), z⟫_ℝ = ∫ s in a..b, ⟪f s, z⟫_ℝ := by
  have hcomm : (fun s => ⟪f s, z⟫_ℝ) = (fun s => ⟪z, f s⟫_ℝ) := by
    funext s
    exact real_inner_comm z (f s)
  have hread : (∫ s in a..b, ⟪z, f s⟫_ℝ) = ⟪z, (∫ s in a..b, f s)⟫_ℝ :=
    (innerSL ℝ z).intervalIntegral_comp_comm hf
  rw [hcomm, hread]
  exact real_inner_comm z _

private theorem paired_increment_ae (u₀ v r : ℝ → H) (h : ℝ)
    (hinc : ∀ᵐ t ∂(volume : Measure ℝ), u₀ (t + h) - u₀ t =
      ∫ s in (0 : ℝ)..h, v (t + s))
    (hint : ∀ t : ℝ, IntervalIntegrable (fun s => v (t + s)) volume 0 h) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      ⟪u₀ (t + h), r t⟫_ℝ - ⟪u₀ t, r t⟫_ℝ =
        ∫ s in (0 : ℝ)..h, ⟪v (t + s), r t⟫_ℝ := by
  filter_upwards [hinc] with t ht
  rw [← inner_sub_left, ht]
  exact pairing_of_interval (fun s => v (t + s)) (r t) 0 h (hint t)

omit [CompleteSpace H] in
private theorem swap_on_oriented_strip (v r : ℝ → H) (h : ℝ)
    (hprod : ∀ a b : ℝ, Integrable (fun p : ℝ × ℝ => ⟪v (p.2 + p.1), r p.2⟫_ℝ)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod volume)) :
    (∫ t, ∫ s in (0 : ℝ)..h, ⟪v (t + s), r t⟫_ℝ) =
      ∫ s in (0 : ℝ)..h, ∫ t, ⟪v (t + s), r t⟫_ℝ := by
  let k := fun s t : ℝ => ⟪v (t + s), r t⟫_ℝ
  have hk : Integrable (Function.uncurry k)
      (((volume : Measure ℝ).restrict (Set.uIoc 0 h)).prod volume) :=
    hprod (min 0 h) (max 0 h)
  exact (intervalIntegral_integral_swap (a := 0) (b := h) (f := k) hk).symm

private theorem correlation_increment (u₀ v r : ℝ → H)
    (hinc : ∀ h : ℝ, ∀ᵐ t ∂(volume : Measure ℝ),
      u₀ (t + h) - u₀ t = ∫ s in (0 : ℝ)..h, v (t + s))
    (hint : ∀ t a b : ℝ, IntervalIntegrable (fun s => v (t + s)) volume a b)
    (hpair : ∀ s : ℝ, Integrable (fun t => ⟪u₀ (t + s), r t⟫_ℝ) volume)
    (hprod : ∀ a b : ℝ, Integrable (fun p : ℝ × ℝ => ⟪v (p.2 + p.1), r p.2⟫_ℝ)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod volume))
    (h : ℝ) :
    (∫ t, ⟪u₀ (t + h), r t⟫_ℝ) - (∫ t, ⟪u₀ t, r t⟫_ℝ) =
      ∫ s in (0 : ℝ)..h, ∫ t, ⟪v (t + s), r t⟫_ℝ := by
  have hbase : Integrable (fun t => ⟪u₀ t, r t⟫_ℝ) volume := by
    simpa only [add_zero] using hpair 0
  have hpoint := paired_increment_ae u₀ v r h (hinc h) (fun t => hint t 0 h)
  calc
    _ = ∫ t, ⟪u₀ (t + h), r t⟫_ℝ - ⟪u₀ t, r t⟫_ℝ :=
      (integral_sub (hpair h) hbase).symm
    _ = ∫ t, ∫ s in (0 : ℝ)..h, ⟪v (t + s), r t⟫_ℝ :=
      integral_congr_ae hpoint
    _ = _ := swap_on_oriented_strip v r h hprod

private theorem difference_between_shifts (F G : ℝ → ℝ) (c : ℝ)
    (hG : Continuous G)
    (hdiff : ∀ h : ℝ, F h - c = ∫ s in (0 : ℝ)..h, G s) (a b : ℝ) :
    F b - F a = ∫ s in a..b, G s := by
  have hb : IntervalIntegrable G volume 0 b := hG.intervalIntegrable 0 b
  have ha : IntervalIntegrable G volume 0 a := hG.intervalIntegrable 0 a
  calc
    _ = (F b - c) - (F a - c) := by ring
    _ = (∫ s in (0 : ℝ)..b, G s) - (∫ s in (0 : ℝ)..a, G s) := by
      rw [hdiff b, hdiff a]
    _ = _ := intervalIntegral.integral_interval_sub_left hb ha

private theorem derivative_at_shift (F G : ℝ → ℝ) (hG : Continuous G)
    (hdiff : ∀ a b : ℝ, F b - F a = ∫ s in a..b, G s) (a : ℝ) :
    HasDerivAt F (G a) a := by
  have hprimitive : HasDerivAt (fun b => ∫ s in a..b, G s) (G a) a :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable a a)
      (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt
  have heq : F = (fun b => (∫ s in a..b, G s) + F a) := by
    funext b
    exact sub_eq_iff_eq_add.mp (hdiff a b)
  have hsum : HasDerivAt (fun b => (∫ s in a..b, G s) + F a) (G a) a :=
    hprimitive.add_const (F a)
  rw [← heq] at hsum
  exact hsum

private theorem continuous_derivative (F G : ℝ → ℝ) (hG : Continuous G)
    (hderiv : ∀ a, HasDerivAt F (G a) a) :
    ContDiff ℝ 1 F := by
  have hdiff : Differentiable ℝ F := fun a => (hderiv a).differentiableAt
  have hread : deriv F = G := by
    funext a
    exact (hderiv a).deriv
  exact contDiff_one_iff_deriv.mpr ⟨hdiff, hread.symm ▸ hG⟩

private theorem native_lipschitz_bound (F G : ℝ → ℝ) (C : ℝ)
    (hdiff : ∀ a b : ℝ, F b - F a = ∫ s in a..b, G s)
    (hbound : ∀ s, ‖G s‖ ≤ C) (a b : ℝ) :
    ‖F b - F a‖ ≤ C * |b - a| := by
  rw [hdiff]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hbound s)

private theorem first_order_remainder (F G : ℝ → ℝ) (hG : Continuous G)
    (hdiff : ∀ a b : ℝ, F b - F a = ∫ s in a..b, G s) (a b : ℝ) :
    F b - F a - (b - a) * G a = ∫ s in a..b, G s - G a := by
  have hconst : IntervalIntegrable (fun _ => G a) volume a b := intervalIntegrable_const
  rw [hdiff, intervalIntegral.integral_sub (hG.intervalIntegrable a b) hconst,
    intervalIntegral.integral_const, smul_eq_mul]

private theorem between_zero_and_shift (s h : ℝ) (hs : s ∈ Set.uIoc 0 h) :
    |s| ≤ |h| := by
  rcases Set.mem_uIoc.mp hs with hpos | hneg
  · have hs₀ : 0 ≤ s := hpos.1.le
    have hh₀ : 0 ≤ h := hs₀.trans hpos.2
    rw [abs_of_nonneg hs₀, abs_of_nonneg hh₀]
    exact hpos.2
  · have hs₀ : s ≤ 0 := hneg.2
    have hh₀ : h ≤ 0 := hneg.1.le.trans hs₀
    rw [abs_of_nonpos hs₀, abs_of_nonpos hh₀]
    exact neg_le_neg hneg.1.le

private theorem local_control_of_translated_pairing (G : ℝ → ℝ)
    (hG : Continuous G) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ∀ s ∈ Set.uIoc 0 h, ‖G s - G 0‖ ≤ ε := by
  have hcont : ContinuousAt G 0 := hG.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨δ, hδ, ?_⟩
  intro h hh s hs
  have hd : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    exact (between_zero_and_shift s h hs).trans_lt hh
  have hnear : dist (G s) (G 0) < ε := hclose hd
  rw [dist_eq_norm] at hnear
  exact hnear.le

private theorem remainder_at_zero (F G : ℝ → ℝ) (c : ℝ)
    (hG : Continuous G) (hzero : G 0 = c)
    (hrem : ∀ a b : ℝ, F b - F a - (b - a) * G a = ∫ s in a..b, G s - G a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ‖F h - F 0 - h * c‖ ≤ ε * |h| := by
  obtain ⟨δ, hδ, hstrip⟩ := local_control_of_translated_pairing G hG ε hε
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  have heq : F h - F 0 - h * c = ∫ s in (0 : ℝ)..h, G s - G 0 := by
    simpa only [sub_zero, hzero] using hrem 0 h
  have hbound : ‖∫ s in (0 : ℝ)..h, G s - G 0‖ ≤ ε * |h - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (hstrip h hh)
  rw [heq]
  simpa only [sub_zero] using hbound

private theorem centered_increment_bound (F : ℝ → ℝ) (c : ℝ)
    (hrem : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ h : ℝ, |h| < δ → ‖F h - F 0 - h * c‖ ≤ ε * |h|)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
      ‖F h - F (-h) - (2 * h) * c‖ ≤ 2 * (ε * |h|) := by
  obtain ⟨δ, hδ, hclose⟩ := hrem ε hε
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  let e := fun x => F x - F 0 - x * c
  have hp : ‖e h‖ ≤ ε * |h| := hclose h hh
  have hn : ‖e (-h)‖ ≤ ε * |h| := by
    have hneg : |-h| < δ := by simpa only [abs_neg] using hh
    simpa only [abs_neg, e] using hclose (-h) hneg
  have hidentity : F h - F (-h) - (2 * h) * c = e h - e (-h) := by
    unfold e
    ring
  calc
    _ = ‖e h - e (-h)‖ := congrArg norm hidentity
    _ ≤ ‖e h‖ + ‖e (-h)‖ := norm_sub_le _ _
    _ ≤ ε * |h| + ε * |h| := add_le_add hp hn
    _ = _ := (two_mul _).symm

private theorem reflected_pairing (F J : ℝ → ℝ)
    (hreflect : ∀ h : ℝ, F h = J (-h)) (h : ℝ) :
    J h = F (-h) := by
  have heq := hreflect (-h)
  rw [neg_neg] at heq
  exact heq.symm

private theorem reflected_derivative (F J : ℝ → ℝ) (c : ℝ)
    (hderiv : HasDerivAt F c 0) (hreflect : ∀ h : ℝ, J h = F (-h)) :
    HasDerivAt J (-c) 0 := by
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  have houter : HasDerivAt F c (-(0 : ℝ)) := by
    rw [neg_zero]
    exact hderiv
  have hcomp : HasDerivAt (F ∘ (fun x : ℝ => -x)) (c * (-1)) 0 :=
    houter.comp 0 hneg
  have heq : J = F ∘ (fun x : ℝ => -x) := funext hreflect
  rw [heq]
  simpa only [mul_neg_one] using hcomp

end Helpers

theorem zero_trace_correlations_differentiate_along_actual_time_translations :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V R : Lp H 2 AxialLength) (T : ClosedNativeRadius → H),
    T ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0 →
    (∀ s t, T t - T s = nativeOrientedIncrement V s t) →
    (∀ᵐ t ∂AxialLength, T (closedRadius t) = U t) →
    let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => U t)
    let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
    let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
    let F := fun h : ℝ => ∫ t, ⟪u₀ (t + h), r t⟫_ℝ
    let G := fun h : ℝ => ∫ t, ⟪v (t + h), r t⟫_ℝ
    (∀ h : ℝ, F h - (∫ t, ⟪u₀ t, r t⟫_ℝ) = ∫ s in (0 : ℝ)..h, G s) ∧
    HasDerivAt F ⟪V, R⟫_ℝ 0 ∧
    (∀ a b : ℝ, F b - F a = ∫ s in a..b, G s) ∧
    (∀ a : ℝ, HasDerivAt F (G a) a) ∧
    ContDiff ℝ 1 F ∧
    (∀ a b : ℝ, ‖F b - F a‖ ≤ ‖V‖ * ‖R‖ * |b - a|) ∧
    (∀ a b : ℝ, F b - F a - (b - a) * G a = ∫ s in a..b, G s - G a) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ h : ℝ, |h| < δ → ‖F h - F 0 - h * ⟪V, R⟫_ℝ‖ ≤ ε * |h|) ∧
    (∀ h : ℝ, (∫ t, ⟪r (t + h), u₀ t⟫_ℝ) = F (-h)) ∧
    HasDerivAt (fun h : ℝ => ∫ t, ⟪r (t + h), u₀ t⟫_ℝ) (-⟪V, R⟫_ℝ) 0 ∧
    F 0 = ⟪U, R⟫_ℝ ∧
    (∀ h : ℝ, ‖F h‖ ≤ ‖U‖ * ‖R‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ h : ℝ, |h| < δ →
        ‖F h - F (-h) - (2 * h) * ⟪V, R⟫_ℝ‖ ≤ 2 * (ε * |h|)) := by
  intro H _ _ _ U V R T hzero hinc hrep
  let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => U t)
  let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
  let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
  let F := fun h : ℝ => ∫ t, ⟪u₀ (t + h), r t⟫_ℝ
  let G := fun h : ℝ => ∫ t, ⟪v (t + h), r t⟫_ℝ
  let J := fun h : ℝ => ∫ t, ⟪r (t + h), u₀ t⟫_ℝ
  obtain ⟨_hu, _hv, _hr, hdiff, hinterval, hpair, _hvpair, hcont, hprod, _habs,
      hGzero, hbound, hreflect, hFzero, hFbound, _htrace, _hrep, _hmod⟩ :=
    zero_trace_rows_have_their_actual_translated_increments H U V R T hzero hinc hrep
  have hbase : ∀ h : ℝ, F h - (∫ t, ⟪u₀ t, r t⟫_ℝ) = ∫ s in (0 : ℝ)..h, G s :=
    correlation_increment u₀ v r hdiff hinterval hpair hprod
  have htranslate : ∀ a b : ℝ, F b - F a = ∫ s in a..b, G s :=
    difference_between_shifts F G (∫ t, ⟪u₀ t, r t⟫_ℝ) hcont hbase
  have hd : ∀ a : ℝ, HasDerivAt F (G a) a :=
    derivative_at_shift F G hcont htranslate
  have hd₀ : HasDerivAt F ⟪V, R⟫_ℝ 0 := by
    have hvalue : G 0 = ⟪V, R⟫_ℝ := hGzero
    rw [← hvalue]
    exact hd 0
  have hC : ContDiff ℝ 1 F := continuous_derivative F G hcont hd
  have hlip : ∀ a b : ℝ, ‖F b - F a‖ ≤ ‖V‖ * ‖R‖ * |b - a| :=
    native_lipschitz_bound F G (‖V‖ * ‖R‖) htranslate hbound
  have hrem : ∀ a b : ℝ, F b - F a - (b - a) * G a = ∫ s in a..b, G s - G a :=
    first_order_remainder F G hcont htranslate
  have hsmall := remainder_at_zero F G ⟪V, R⟫_ℝ hcont hGzero hrem
  have hrev : ∀ h : ℝ, J h = F (-h) := reflected_pairing F J hreflect
  have hrev₀ : HasDerivAt J (-⟪V, R⟫_ℝ) 0 :=
    reflected_derivative F J ⟪V, R⟫_ℝ hd₀ hrev
  exact ⟨hbase, hd₀, htranslate, hd, hC, hlip, hrem, hsmall, hrev, hrev₀, hFzero,
    hFbound, centered_increment_bound F ⟪V, R⟫_ℝ hsmall⟩

private theorem checkedExpected :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V R : Lp H 2 AxialLength) (T : ClosedNativeRadius → H),
    T ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0 →
    (∀ s t, T t - T s = nativeOrientedIncrement V s t) →
    (∀ᵐ t ∂AxialLength, T (closedRadius t) = U t) →
    let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => U t)
    let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
    let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
    let F := fun h : ℝ => ∫ t, ⟪u₀ (t + h), r t⟫_ℝ
    let G := fun h : ℝ => ∫ t, ⟪v (t + h), r t⟫_ℝ
    (∀ h : ℝ, F h - (∫ t, ⟪u₀ t, r t⟫_ℝ) = ∫ s in (0 : ℝ)..h, G s) ∧
    HasDerivAt F ⟪V, R⟫_ℝ 0 ∧
    (∀ a b : ℝ, F b - F a = ∫ s in a..b, G s) ∧
    (∀ a : ℝ, HasDerivAt F (G a) a) ∧
    ContDiff ℝ 1 F ∧
    (∀ a b : ℝ, ‖F b - F a‖ ≤ ‖V‖ * ‖R‖ * |b - a|) ∧
    (∀ a b : ℝ, F b - F a - (b - a) * G a = ∫ s in a..b, G s - G a) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ h : ℝ, |h| < δ → ‖F h - F 0 - h * ⟪V, R⟫_ℝ‖ ≤ ε * |h|) ∧
    (∀ h : ℝ, (∫ t, ⟪r (t + h), u₀ t⟫_ℝ) = F (-h)) ∧
    HasDerivAt (fun h : ℝ => ∫ t, ⟪r (t + h), u₀ t⟫_ℝ) (-⟪V, R⟫_ℝ) 0 ∧
    F 0 = ⟪U, R⟫_ℝ ∧
    (∀ h : ℝ, ‖F h‖ ≤ ‖U‖ * ‖R‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ h : ℝ, |h| < δ →
        ‖F h - F (-h) - (2 * h) * ⟪V, R⟫_ℝ‖ ≤ 2 * (ε * |h|)) := zero_trace_correlations_differentiate_along_actual_time_translations.{u}

end KnotHolonomy.ProofExecution20261113.OriginalZeroTraceCorrelationsDifferentiateAlongActualTimeTranslations
