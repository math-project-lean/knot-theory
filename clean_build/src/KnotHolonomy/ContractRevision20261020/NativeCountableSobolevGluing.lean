import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Actual countable-cover integration for the global Sobolev estimates.
The same nonnegative integrand and the same local energy are retained in
every patch. The cover and its overlap bound are explicit geometric inputs
to this consumer, to be supplied by the original normal and end charts. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
namespace KnotHolonomy.ContractRevision20261020.NativeCountableSobolevGluing

theorem nativeENNReal_tsum_sq_le (a : ℕ → ℝ≥0∞) :
    (∑' n, (a n)^2) ≤ (∑' n, a n)^2 := by
  calc
    _ = ∑' n, a n * a n := tsum_congr (fun _ => pow_two _)
    _ ≤ ∑' n, a n * ∑' j, a j :=
      ENNReal.tsum_le_tsum (fun n => mul_le_mul_right (ENNReal.le_tsum n) (a n))
    _ = _ := by rw [ENNReal.tsum_mul_right,pow_two]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem nativeLIntegral_le_patch_tsum
    (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hcover : ∀ x, ∃ n, x ∈ U n)
    (f : X → ℝ≥0∞) (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ≤ ∑' n, ∫⁻ x in U n, f x ∂μ := by
  calc
    _ ≤ ∫⁻ x, ∑' n, (U n).indicator f x ∂μ := by
      apply lintegral_mono
      intro x
      obtain ⟨n,hn⟩ := hcover x
      calc
        f x = (U n).indicator f x := (indicator_of_mem hn f).symm
        _ ≤ _ := by
          change (U n).indicator f x ≤ ∑' j, (U j).indicator f x
          exact ENNReal.le_tsum (f := fun j : ℕ => (U j).indicator f x) n
    _ = ∑' n, ∫⁻ x, (U n).indicator f x ∂μ :=
      lintegral_tsum (fun n => hf.indicator (hU n))
    _ = _ := tsum_congr (fun n => lintegral_indicator (hU n) f)

theorem nativePatchEnergy_tsum_le_of_overlap
    (V : ℕ → Set X) (hV : ∀ n, MeasurableSet (V n))
    (e : X → ℝ≥0∞) (he : AEMeasurable e μ) (M : ℝ≥0∞)
    (hoverlap : ∀ᵐ x ∂μ, (∑' n, (V n).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ M) :
    (∑' n, ∫⁻ x in V n, e x ∂μ) ≤ M * ∫⁻ x, e x ∂μ := by
  calc
    _ = ∑' n, ∫⁻ x, (V n).indicator e x ∂μ :=
      tsum_congr (fun n => (lintegral_indicator (hV n) e).symm)
    _ = ∫⁻ x, ∑' n, (V n).indicator e x ∂μ :=
      (lintegral_tsum (fun n => he.indicator (hV n))).symm
    _ ≤ ∫⁻ x, M * e x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hoverlap] with x hx
      have hpoint (n : ℕ) : (V n).indicator e x =
          (V n).indicator (fun _ => (1 : ℝ≥0∞)) x * e x := by
        by_cases hmem : x ∈ V n <;> simp [hmem]
      calc
        _ = (∑' n, (V n).indicator (fun _ => (1 : ℝ≥0∞)) x) * e x := by
          simp_rw [hpoint]
          exact ENNReal.tsum_mul_right
        _ ≤ _ := mul_le_mul_left hx (e x)
    _ = _ := lintegral_const_mul'' M he

/-- A countable family of actual local quadratic integral estimates gives
the global estimate with its literal overlap constant. This avoids summing
a global norm once per cylinder slab, which would give no finite bound. -/
theorem nativeGlobalIntegral_bound_of_local_quadratic
    (U V : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hV : ∀ n, MeasurableSet (V n)) (hcover : ∀ x, ∃ n, x ∈ U n)
    (f e : X → ℝ≥0∞) (hf : AEMeasurable f μ) (he : AEMeasurable e μ)
    (C M : ℝ≥0∞)
    (hoverlap : ∀ᵐ x ∂μ, (∑' n, (V n).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ M)
    (hlocal : ∀ n, (∫⁻ x in U n, f x ∂μ) ≤ C * (∫⁻ x in V n, e x ∂μ)^2) :
    (∫⁻ x, f x ∂μ) ≤ C * (M * ∫⁻ x, e x ∂μ)^2 := by
  have hsum := nativePatchEnergy_tsum_le_of_overlap μ V hV e he M hoverlap
  have hsumSq : (∑' n, ∫⁻ x in V n, e x ∂μ)^2 ≤
      (M * ∫⁻ x, e x ∂μ)^2 := by
    rw [pow_two,pow_two]
    exact (mul_le_mul_left hsum _).trans (mul_le_mul_right hsum _)
  calc
    _ ≤ ∑' n, ∫⁻ x in U n, f x ∂μ := nativeLIntegral_le_patch_tsum μ U hU hcover f hf
    _ ≤ ∑' n, C * (∫⁻ x in V n, e x ∂μ)^2 := ENNReal.tsum_le_tsum hlocal
    _ = C * ∑' n, (∫⁻ x in V n, e x ∂μ)^2 := ENNReal.tsum_mul_left
    _ ≤ C * (∑' n, ∫⁻ x in V n, e x ∂μ)^2 :=
      mul_le_mul_right (nativeENNReal_tsum_sq_le _) C
    _ ≤ _ := mul_le_mul_right hsumSq C

theorem nativeGlobalIntegral_finite_of_local_quadratic
    (U V : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hV : ∀ n, MeasurableSet (V n)) (hcover : ∀ x, ∃ n, x ∈ U n)
    (f e : X → ℝ≥0∞) (hf : AEMeasurable f μ) (he : AEMeasurable e μ)
    (C M : ℝ≥0∞) (hC : C < ⊤) (hM : M < ⊤) (henergy : (∫⁻ x, e x ∂μ) < ⊤)
    (hoverlap : ∀ᵐ x ∂μ, (∑' n, (V n).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ M)
    (hlocal : ∀ n, (∫⁻ x in U n, f x ∂μ) ≤ C * (∫⁻ x in V n, e x ∂μ)^2) :
    (∫⁻ x, f x ∂μ) < ⊤ := by
  apply (nativeGlobalIntegral_bound_of_local_quadratic μ U V hU hV hcover f e hf he
    C M hoverlap hlocal).trans_lt
  have hME := ENNReal.mul_lt_top hM henergy
  simpa only [pow_two] using ENNReal.mul_lt_top hC (ENNReal.mul_lt_top hME hME)

end KnotHolonomy.ContractRevision20261020.NativeCountableSobolevGluing
