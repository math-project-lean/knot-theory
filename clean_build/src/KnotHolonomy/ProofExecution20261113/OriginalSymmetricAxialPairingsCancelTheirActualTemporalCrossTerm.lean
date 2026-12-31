import KnotHolonomy.ProofExecution20261113.OriginalZeroTraceCorrelationsDifferentiateAlongActualTimeTranslations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope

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
open OriginalZeroTraceCorrelationsDifferentiateAlongActualTimeTranslations

namespace KnotHolonomy.ProofExecution20261113.OriginalSymmetricAxialPairingsCancelTheirActualTemporalCrossTerm

universe u

section Helpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem extend_pair_symmetry
    (U R : Fin 3 → Lp H 2 AxialLength)
    (good : ℝ → Prop)
    (hsym : ∀ t s, good t → good s →
      (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ)
    (t s : ℝ) (ht : t ∈ Ioi (1 : ℝ) → good t) (hs : s ∈ Ioi (1 : ℝ) → good s) :
    let u₀ : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun x => U i x)
    let r : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun x => R i x)
    (∑ i, ⟪u₀ i t, r i s⟫_ℝ) = ∑ i, ⟪u₀ i s, r i t⟫_ℝ := by
  dsimp only
  by_cases h₁ : t ∈ Ioi (1 : ℝ)
  · by_cases h₂ : s ∈ Ioi (1 : ℝ)
    · simp only [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂]
      exact hsym t s (ht h₁) (hs h₂)
    · simp only [Set.indicator_of_notMem h₂, inner_zero_left, inner_zero_right]
  · simp only [Set.indicator_of_notMem h₁, inner_zero_left, inner_zero_right]

-- The exceptional set can depend on the shift. Only the two times on
-- the indicated line must avoid the exceptional set of the original rows.
private theorem shifted_pair_symmetry
    (U R : Fin 3 → Lp H 2 AxialLength)
    (good : ℝ → Prop) (hgood : ∀ᵐ t ∂AxialLength, good t)
    (hsym : ∀ t s, good t → good s →
      (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ)
    (h : ℝ) :
    let u₀ : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun x => U i x)
    let r : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun x => R i x)
    ∀ᵐ t ∂(volume : Measure ℝ),
      (∑ i, ⟪u₀ i (t + h), r i t⟫_ℝ) = ∑ i, ⟪u₀ i t, r i (t + h)⟫_ℝ := by
  have hbase : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioi (1 : ℝ) → good t :=
    (ae_restrict_iff' measurableSet_Ioi).mp hgood
  have hshift : ∀ᵐ t ∂(volume : Measure ℝ), t + h ∈ Ioi (1 : ℝ) → good (t + h) :=
    (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae hbase
  dsimp only
  filter_upwards [hbase, hshift] with t ht ht'
  exact extend_pair_symmetry U R good hsym (t + h) t ht' ht

private theorem integrate_rows
    (u₀ r : Fin 3 → ℝ → H)
    (hint : ∀ i (h : ℝ), Integrable (fun t => ⟪u₀ i (t + h), r i t⟫_ℝ) volume)
    (h : ℝ) :
    (∑ i, ∫ t, ⟪u₀ i (t + h), r i t⟫_ℝ) =
      ∫ t, ∑ i, ⟪u₀ i (t + h), r i t⟫_ℝ :=
  (integral_finsetSum Finset.univ
    (f := fun i t => ⟪u₀ i (t + h), r i t⟫_ℝ) (fun i _ => hint i h)).symm

private theorem even_by_translation
    (u₀ r : Fin 3 → ℝ → H)
    (hint : ∀ i (h : ℝ), Integrable (fun t => ⟪u₀ i (t + h), r i t⟫_ℝ) volume)
    (hsym : ∀ h : ℝ, ∀ᵐ t ∂(volume : Measure ℝ),
      (∑ i, ⟪u₀ i (t + h), r i t⟫_ℝ) = ∑ i, ⟪u₀ i t, r i (t + h)⟫_ℝ)
    (h : ℝ) :
    (∑ i, ∫ t, ⟪u₀ i (t + -h), r i t⟫_ℝ) =
      ∑ i, ∫ t, ⟪u₀ i (t + h), r i t⟫_ℝ := by
  let k := fun t : ℝ => ∑ i, ⟪u₀ i (t + -h), r i t⟫_ℝ
  have htranslate : (∫ t, k (t + h)) = ∫ t, k t := integral_add_right_eq_self k h
  rw [integrate_rows u₀ r hint (-h), integrate_rows u₀ r hint h]
  refine htranslate.symm.trans (integral_congr_ae ?_)
  filter_upwards [hsym h] with t ht
  simpa only [k, add_assoc, add_neg_cancel, add_zero] using ht.symm

private theorem derivative_of_sum
    (f : Fin 3 → ℝ → ℝ) (d : Fin 3 → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (f i) (d i) x) :
    HasDerivAt (fun y => ∑ i, f i y) (∑ i, d i) x :=
  HasDerivAt.fun_sum (u := Finset.univ) (A := f) (A' := d) (fun i _ => hd i)

private theorem reflected_derivative
    (F : ℝ → ℝ) (heven : ∀ h, F (-h) = F h)
    (a c : ℝ) (hd : HasDerivAt F c (-a)) :
    HasDerivAt F (-c) a := by
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) a := (hasDerivAt_id' a).neg
  have hcomp : HasDerivAt (F ∘ (fun x : ℝ => -x)) (c * (-1)) a :=
    hd.comp a hneg
  have heq : F ∘ (fun x : ℝ => -x) = F := funext heven
  rw [heq, mul_neg_one] at hcomp
  exact hcomp

private theorem cancel_at_zero
    (F : ℝ → ℝ) (heven : ∀ h, F (-h) = F h)
    (c : ℝ) (hd : HasDerivAt F c 0) :
    c = 0 ∧ HasDerivAt F 0 0 := by
  have hd' : HasDerivAt F c (-(0 : ℝ)) := by simpa only [neg_zero] using hd
  have hnegative := reflected_derivative F heven 0 c hd'
  have hc : c = -c := hd.unique hnegative
  have hz : c = 0 := by linarith
  rw [hz] at hd
  exact ⟨hz, hd⟩

private theorem odd_shift_pairing
    (F G : ℝ → ℝ) (heven : ∀ h, F (-h) = F h)
    (hd : ∀ h, HasDerivAt F (G h) h) (a : ℝ) :
    G (-a) = -G a := by
  have hnegative := reflected_derivative F heven a (G (-a)) (hd (-a))
  have heq : G a = -G (-a) := (hd a).unique hnegative
  linarith

private theorem finite_lipschitz_bound
    (f : Fin 3 → ℝ → ℝ) (C : Fin 3 → ℝ)
    (hbound : ∀ i a b, ‖f i b - f i a‖ ≤ C i * |b - a|) (a b : ℝ) :
    ‖(∑ i, f i b) - ∑ i, f i a‖ ≤ (∑ i, C i) * |b - a| := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => hbound i a b

private theorem sum_increments
    (f g : Fin 3 → ℝ → ℝ) (hcont : ∀ i, Continuous (g i))
    (hdiff : ∀ i a b, f i b - f i a = ∫ s in a..b, g i s)
    (a b : ℝ) :
    (∑ i, f i b) - (∑ i, f i a) = ∫ s in a..b, ∑ i, g i s := by
  have hint : ∀ i ∈ Finset.univ, IntervalIntegrable (g i) volume a b :=
    fun i _ => (hcont i).intervalIntegrable a b
  rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum (f := g) hint]
  exact Finset.sum_congr rfl fun i _ => hdiff i a b

private theorem row_integrals [CompleteSpace H]
    (U V R : Lp H 2 AxialLength) (T : ClosedNativeRadius → H)
    (hzero : T ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0)
    (hinc : ∀ s t, T t - T s = nativeOrientedIncrement V s t)
    (hrep : ∀ᵐ t ∂AxialLength, T (closedRadius t) = U t) :
    let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => U t)
    let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
    let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
    (∀ h : ℝ, Integrable (fun t => ⟪u₀ (t + h), r t⟫_ℝ) volume) ∧
    Continuous (fun h : ℝ => ∫ t, ⟪v (t + h), r t⟫_ℝ) := by
  obtain ⟨_, _, _, _, _, hint, _, hc, _⟩ :=
    zero_trace_rows_have_their_actual_translated_increments H U V R T hzero hinc hrep
  exact ⟨hint, hc⟩

private theorem row_derivatives [CompleteSpace H]
    (U V R : Lp H 2 AxialLength) (T : ClosedNativeRadius → H)
    (hzero : T ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0)
    (hinc : ∀ s t, T t - T s = nativeOrientedIncrement V s t)
    (hrep : ∀ᵐ t ∂AxialLength, T (closedRadius t) = U t) :
    let u₀ : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => U t)
    let v : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => V t)
    let r : ℝ → H := (Ioi (1 : ℝ)).indicator (fun t => R t)
    let f := fun h : ℝ => ∫ t, ⟪u₀ (t + h), r t⟫_ℝ
    let g := fun h : ℝ => ∫ t, ⟪v (t + h), r t⟫_ℝ
    HasDerivAt f ⟪V, R⟫_ℝ 0 ∧
    (∀ a b : ℝ, f b - f a = ∫ s in a..b, g s) ∧
    (∀ a : ℝ, HasDerivAt f (g a) a) ∧
    (∀ a b : ℝ, ‖f b - f a‖ ≤ ‖V‖ * ‖R‖ * |b - a|) ∧
    f 0 = ⟪U, R⟫_ℝ ∧
    (∀ h : ℝ, ‖f h‖ ≤ ‖U‖ * ‖R‖) := by
  obtain ⟨_, hd, hdiff, hdall, _, hlip, _, _, _, _, hbase, hbound, _⟩ :=
    zero_trace_correlations_differentiate_along_actual_time_translations
      H U V R T hzero hinc hrep
  exact ⟨hd, hdiff, hdall, hlip, hbase, hbound⟩


private theorem scale_row_norms
    (V : Fin 3 → Lp H 2 AxialLength) (a : ℝ) :
    (∑ i, ‖a • V i‖ ^ 2) = a ^ 2 * ∑ i, ‖V i‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem scale_row_pairings
    (V R : Fin 3 → Lp H 2 AxialLength)
    (hcancel : (∑ i, ⟪V i, R i⟫_ℝ) = 0)
    (a b : ℝ) :
    (∑ i, ⟪a • V i, b • R i⟫_ℝ) = 0 := by
  calc
    _ = ∑ i, a * (b * ⟪V i, R i⟫_ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [real_inner_smul_left, real_inner_smul_right]
    _ = a * (b * ∑ i, ⟪V i, R i⟫_ℝ) := by
      simp only [Finset.mul_sum]
    _ = 0 := by rw [hcancel, mul_zero, mul_zero]

-- Cancellation is only known after summing all three rows.
private theorem scaled_residual_energy
    (V R : Fin 3 → Lp H 2 AxialLength)
    (hcancel : (∑ i, ⟪V i, R i⟫_ℝ) = 0)
    (a b : ℝ) :
    (∑ i, ‖a • V i - b • R i‖ ^ 2) =
      a ^ 2 * (∑ i, ‖V i‖ ^ 2) + b ^ 2 * ∑ i, ‖R i‖ ^ 2 := by
  have hpair := scale_row_pairings V R hcancel a b
  calc
    _ = ∑ i, (‖a • V i‖ ^ 2 - 2 * ⟪a • V i, b • R i⟫_ℝ + ‖b • R i‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ => norm_sub_sq_real _ _
    _ = (∑ i, ‖a • V i‖ ^ 2) - 2 * (∑ i, ⟪a • V i, b • R i⟫_ℝ) +
          (∑ i, ‖b • R i‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
      rw [hpair, mul_zero, sub_zero, scale_row_norms, scale_row_norms]

private theorem difference_quotient
    (u₀ r : Fin 3 → ℝ → H)
    (hint : ∀ i (h : ℝ), Integrable (fun t => ⟪u₀ i (t + h), r i t⟫_ℝ) volume)
    (hd : HasDerivAt (fun h : ℝ => ∑ i, ∫ t, ⟪u₀ i (t + h), r i t⟫_ℝ) 0 0) :
    Tendsto (fun h : ℝ => h⁻¹ * (∑ i, ∫ t, ⟪u₀ i (t + h) - u₀ i t, r i t⟫_ℝ))
      (𝓝[≠] 0) (𝓝 0) := by
  have hslope := hd.tendsto_slope_zero
  refine hslope.congr' (Eventually.of_forall ?_)
  intro h
  simp only [zero_add, smul_eq_mul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← integral_sub (hint i h) (hint i 0)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [inner_sub_left, add_zero]

end Helpers

theorem symmetric_axial_pairings_cancel_their_actual_temporal_cross_term :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V R : Fin 3 → Lp H 2 AxialLength) (T : Fin 3 → ClosedNativeRadius → H),
    (∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) →
    (∀ i s t, T i t - T i s = nativeOrientedIncrement (V i) s t) →
    (∀ i, ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t) →
    (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
      ∀ t s, good t → good s →
        (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) →
    let u₀ : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun t => U i t)
    let r : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun t => R i t)
    let v : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun t => V i t)
    let F := fun h : ℝ => ∑ i, ∫ t, ⟪u₀ i (t + h), r i t⟫_ℝ
    let G := fun h : ℝ => ∑ i, ∫ t, ⟪v i (t + h), r i t⟫_ℝ
    (∀ h, F (-h) = F h) ∧
    HasDerivAt F (∑ i, ⟪V i, R i⟫_ℝ) 0 ∧
    (∑ i, ⟪V i, R i⟫_ℝ) = 0 ∧
    HasDerivAt F 0 0 ∧
    (∀ h, HasDerivAt F (G h) h) ∧
    (∀ h, G (-h) = -G h) ∧
    G 0 = 0 ∧
    F 0 = (∑ i, ⟪U i, R i⟫_ℝ) ∧
    (∀ h, ‖F h‖ ≤ ∑ i, ‖U i‖ * ‖R i‖) ∧
    (∀ a b, ‖F b - F a‖ ≤ (∑ i, ‖V i‖ * ‖R i‖) * |b - a|) ∧
    (∀ a b, F b - F a = ∫ s in a..b, G s) ∧
    (∀ h, (∫ s in (-h)..h, G s) = 0) ∧
    (∀ a b : ℝ, (∑ i, ‖a • V i - b • R i‖ ^ 2) =
      a ^ 2 * (∑ i, ‖V i‖ ^ 2) + b ^ 2 * ∑ i, ‖R i‖ ^ 2) ∧
    Tendsto (fun h : ℝ => h⁻¹ * (∑ i, ∫ t, ⟪u₀ i (t + h) - u₀ i t, r i t⟫_ℝ))
      (𝓝[≠] 0) (𝓝 0) := by
  intro H _ _ _ U V R T hzero hinc hrep hpairs
  obtain ⟨good, hgood, hsym⟩ := hpairs
  let u₀ : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun t => U i t)
  let r : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun t => R i t)
  let v : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun t => V i t)
  let f := fun (i : Fin 3) (h : ℝ) => ∫ t, ⟪u₀ i (t + h), r i t⟫_ℝ
  let g := fun (i : Fin 3) (h : ℝ) => ∫ t, ⟪v i (t + h), r i t⟫_ℝ
  let F := fun h : ℝ => ∑ i, f i h
  let G := fun h : ℝ => ∑ i, g i h
  have hi := fun i => row_integrals (U i) (V i) (R i) (T i)
    (hzero i) (hinc i) (hrep i)
  have hd := fun i => row_derivatives (U i) (V i) (R i) (T i)
    (hzero i) (hinc i) (hrep i)
  have hint : ∀ i (h : ℝ), Integrable (fun t => ⟪u₀ i (t + h), r i t⟫_ℝ) volume :=
    fun i => (hi i).1
  have hcont : ∀ i, Continuous (g i) := fun i => (hi i).2
  have hshift : ∀ h : ℝ, ∀ᵐ t ∂(volume : Measure ℝ),
      (∑ i, ⟪u₀ i (t + h), r i t⟫_ℝ) = ∑ i, ⟪u₀ i t, r i (t + h)⟫_ℝ :=
    shifted_pair_symmetry U R good hgood hsym
  have heven : ∀ h, F (-h) = F h :=
    even_by_translation u₀ r hint hshift
  have hzeroDeriv : HasDerivAt F (∑ i, ⟪V i, R i⟫_ℝ) 0 :=
    derivative_of_sum f (fun i => ⟪V i, R i⟫_ℝ) 0 (fun i => (hd i).1)
  obtain ⟨hcancel, hstationary⟩ :=
    cancel_at_zero F heven (∑ i, ⟪V i, R i⟫_ℝ) hzeroDeriv
  have hall : ∀ h, HasDerivAt F (G h) h := fun h =>
    derivative_of_sum f (fun i => g i h) h (fun i => (hd i).2.2.1 h)
  have hodd : ∀ h, G (-h) = -G h :=
    odd_shift_pairing F G heven hall
  have hvanish : G 0 = 0 := (hall 0).unique hstationary
  have hbase : F 0 = ∑ i, ⟪U i, R i⟫_ℝ := by
    change (∑ i, f i 0) = ∑ i, ⟪U i, R i⟫_ℝ
    refine Finset.sum_congr rfl ?_
    intro i _
    exact (hd i).2.2.2.2.1
  have hbound : ∀ h, ‖F h‖ ≤ ∑ i, ‖U i‖ * ‖R i‖ := by
    intro h
    refine (norm_sum_le Finset.univ (fun i => f i h)).trans ?_
    exact Finset.sum_le_sum fun i _ => (hd i).2.2.2.2.2 h
  have hlip : ∀ a b, ‖F b - F a‖ ≤ (∑ i, ‖V i‖ * ‖R i‖) * |b - a| :=
    finite_lipschitz_bound f (fun i => ‖V i‖ * ‖R i‖)
      (fun i => (hd i).2.2.2.1)
  have hdiff : ∀ a b, F b - F a = ∫ s in a..b, G s :=
    sum_increments f g hcont (fun i => (hd i).2.1)
  have hcenter : ∀ h, (∫ s in (-h)..h, G s) = 0 := by
    intro h
    rw [← hdiff, heven, sub_self]
  exact ⟨heven, hzeroDeriv, hcancel, hstationary, hall, hodd, hvanish,
    hbase, hbound, hlip, hdiff, hcenter,
    scaled_residual_energy V R hcancel, difference_quotient u₀ r hint hstationary⟩

private theorem checkedExpected :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V R : Fin 3 → Lp H 2 AxialLength) (T : Fin 3 → ClosedNativeRadius → H),
    (∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) →
    (∀ i s t, T i t - T i s = nativeOrientedIncrement (V i) s t) →
    (∀ i, ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t) →
    (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
      ∀ t s, good t → good s →
        (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) →
    let u₀ : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun t => U i t)
    let r : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun t => R i t)
    let v : Fin 3 → ℝ → H := fun i => (Ioi (1 : ℝ)).indicator (fun t => V i t)
    let F := fun h : ℝ => ∑ i, ∫ t, ⟪u₀ i (t + h), r i t⟫_ℝ
    let G := fun h : ℝ => ∑ i, ∫ t, ⟪v i (t + h), r i t⟫_ℝ
    (∀ h, F (-h) = F h) ∧
    HasDerivAt F (∑ i, ⟪V i, R i⟫_ℝ) 0 ∧
    (∑ i, ⟪V i, R i⟫_ℝ) = 0 ∧
    HasDerivAt F 0 0 ∧
    (∀ h, HasDerivAt F (G h) h) ∧
    (∀ h, G (-h) = -G h) ∧
    G 0 = 0 ∧
    F 0 = (∑ i, ⟪U i, R i⟫_ℝ) ∧
    (∀ h, ‖F h‖ ≤ ∑ i, ‖U i‖ * ‖R i‖) ∧
    (∀ a b, ‖F b - F a‖ ≤ (∑ i, ‖V i‖ * ‖R i‖) * |b - a|) ∧
    (∀ a b, F b - F a = ∫ s in a..b, G s) ∧
    (∀ h, (∫ s in (-h)..h, G s) = 0) ∧
    (∀ a b : ℝ, (∑ i, ‖a • V i - b • R i‖ ^ 2) =
      a ^ 2 * (∑ i, ‖V i‖ ^ 2) + b ^ 2 * ∑ i, ‖R i‖ ^ 2) ∧
    Tendsto (fun h : ℝ => h⁻¹ * (∑ i, ∫ t, ⟪u₀ i (t + h) - u₀ i t, r i t⟫_ℝ))
      (𝓝[≠] 0) (𝓝 0) := symmetric_axial_pairings_cancel_their_actual_temporal_cross_term.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSymmetricAxialPairingsCancelTheirActualTemporalCrossTerm
