import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
open scoped _root_.Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMidpointIdentityGivesTheUniformCovariantTimePoincareBound

universe u v

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b : ℝ}

private theorem midpoint_cross_term
    {t : ℝ} (ht : t ∈ Icc a b) (x y : E) :
    ((a + b) / 2 - t) * (2 * ⟪x, y⟫_ℝ) ≤
      (b - a) * (‖x‖ * ‖y‖) := by
  have hmid : |2 * ((a + b) / 2 - t)| ≤ b - a := by
    rw [abs_le]
    constructor <;> linarith only [ht.1, ht.2]
  calc
    _ = (2 * ((a + b) / 2 - t)) * ⟪x, y⟫_ℝ := by ring
    _ ≤ |(2 * ((a + b) / 2 - t)) * ⟪x, y⟫_ℝ| := le_abs_self _
    _ = |2 * ((a + b) / 2 - t)| * |⟪x, y⟫_ℝ| := abs_mul _ _
    _ ≤ (b - a) * (‖x‖ * ‖y‖) :=
      mul_le_mul hmid (abs_real_inner_le_norm x y) (abs_nonneg _)
        (sub_nonneg.mpr (ht.1.trans ht.2))

private theorem midpoint_derivative_bound
    (U d : ℝ → E) {t : ℝ} (ht : t ∈ Icc a b)
    (hd : HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d t⟫_ℝ) t) :
    2 * deriv (fun s => ((a + b) / 2 - s) * ‖U s‖ ^ 2) t + ‖U t‖ ^ 2 ≤
      (b - a) ^ 2 * ‖d t‖ ^ 2 := by
  have hw : HasDerivAt (fun s => (a + b) / 2 - s) (-1) t :=
    (hasDerivAt_id' t).const_sub _
  have heq :
      deriv (fun s => ((a + b) / 2 - s) * ‖U s‖ ^ 2) t =
      (-1) * ‖U t‖ ^ 2 + ((a + b) / 2 - t) * (2 * ⟪U t, d t⟫_ℝ) :=
    (hw.mul hd).deriv
  rw [heq]
  nlinarith only [midpoint_cross_term ht (U t) (d t),
    sq_nonneg (‖U t‖ - (b - a) * ‖d t‖)]

omit [InnerProductSpace ℝ E] in
private theorem weighted_square_ac
    (U : ℝ → E)
    (hac : AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b) :
    AbsolutelyContinuousOnInterval
      (fun t => ((a + b) / 2 - t) * ‖U t‖ ^ 2) a b := by
  have hw : ContDiff ℝ 1 (fun t : ℝ => (a + b) / 2 - t) :=
    contDiff_const.sub contDiff_id
  have hw' : AbsolutelyContinuousOnInterval (fun t => (a + b) / 2 - t) a b :=
    hw.contDiffOn.absolutelyContinuousOnInterval
  exact hw'.mul hac

omit [InnerProductSpace ℝ E] in
private theorem zero_flux
    (hab : a ≤ b) (U : ℝ → E) (ha : U a = 0) (hb : U b = 0)
    (hac : AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b) :
    (∫ t in Icc a b, deriv (fun s => ((a + b) / 2 - s) * ‖U s‖ ^ 2) t) = 0 := by
  have h := (weighted_square_ac U hac).integral_deriv_eq_sub
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simpa only [ha, hb, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, sub_zero] using h

private theorem time_slice
    (hab : a ≤ b) (U d : ℝ → E) (ha : U a = 0) (hb : U b = 0)
    (hac : AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d t⟫_ℝ) t)
    (hi : Integrable (fun t => ‖d t‖ ^ 2) (volume.restrict (Icc a b))) :
    (∫ t in Icc a b, ‖U t‖ ^ 2) ≤
      (b - a) ^ 2 * ∫ t in Icc a b, ‖d t‖ ^ 2 := by
  let F := fun s => ((a + b) / 2 - s) * ‖U s‖ ^ 2
  have hF : Integrable (deriv F) (volume.restrict (Icc a b)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (weighted_square_ac U hac).intervalIntegrable_deriv
  have hU : Integrable (fun t => ‖U t‖ ^ 2) (volume.restrict (Icc a b)) := by
    have hc := hac.continuousOn
    rw [uIcc_of_le hab] at hc
    exact hc.integrableOn_Icc
  have hzero : (∫ t in Icc a b, deriv F t) = 0 := zero_flux hab U ha hb hac
  have hle :
      (∫ t in Icc a b, 2 * deriv F t + ‖U t‖ ^ 2) ≤
        ∫ t in Icc a b, (b - a) ^ 2 * ‖d t‖ ^ 2 := by
    apply integral_mono_ae ((hF.const_mul 2).add hU) (hi.const_mul _)
    filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with t hdt ht
    exact midpoint_derivative_bound U d ht hdt
  rw [integral_add (hF.const_mul 2) hU, integral_const_mul, hzero,
    mul_zero, zero_add, integral_const_mul] at hle
  exact hle

private theorem representative_estimate
    (hab : a ≤ b) (j d : ℝ → E)
    (hi : Integrable (fun t => ‖d t‖ ^ 2) (volume.restrict (Icc a b)))
    (hrep : ∃ U : ℝ → E,
      U =ᵐ[volume.restrict (Icc a b)] j ∧ U a = 0 ∧ U b = 0 ∧
      AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d t⟫_ℝ) t) :
    (∫ t in Icc a b, ‖j t‖ ^ 2) ≤
      (b - a) ^ 2 * ∫ t in Icc a b, ‖d t‖ ^ 2 := by
  obtain ⟨U, hU, ha, hb, hac, hd⟩ := hrep
  have heq : (∫ t in Icc a b, ‖j t‖ ^ 2) = ∫ t in Icc a b, ‖U t‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hU] with t ht
    rw [ht]
  rw [heq]
  exact time_slice hab U d ha hb hac hd hi

variable {X : Type v} [MeasurableSpace X]

private theorem squared_L2_integral
    {ν : Measure X} (f : Lp E 2 ν) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq (f x))

omit [InnerProductSpace ℝ E] in
private theorem squared_L2_integrable
    {ν : Measure X} (f : Lp E 2 ν) :
    Integrable (fun x => ‖f x‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private theorem integrate_spatial_estimate
    (ν : Measure ℝ) [SigmaFinite ν] (μ : Measure X) [SigmaFinite μ]
    (j d : ℝ × X → ℝ) (K : ℝ)
    (hj : Integrable j (ν.prod μ)) (hd : Integrable d (ν.prod μ))
    (hrow : ∀ᵐ y ∂μ, (∫ t, j (t, y) ∂ν) ≤ K * ∫ t, d (t, y) ∂ν) :
    (∫ p, j p ∂ν.prod μ) ≤ K * ∫ p, d p ∂ν.prod μ := by
  rw [integral_prod_symm _ hj, integral_prod_symm _ hd, ← integral_const_mul]
  exact integral_mono_ae hj.integral_prod_right (hd.integral_prod_right.const_mul K) hrow

private theorem product_estimate
    (hab : a ≤ b) (μ : Measure X) [SigmaFinite μ]
    (j d : Lp E 2 ((volume.restrict (Icc a b)).prod μ))
    (hrow : (∀ᵐ y ∂μ, ∃ U : ℝ → E,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => j (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t)) :
    ‖j‖ ^ 2 ≤ (b - a) ^ 2 * ‖d‖ ^ 2 := by
  have hj := squared_L2_integrable j
  have hd := squared_L2_integrable d
  rw [squared_L2_integral j, squared_L2_integral d]
  apply integrate_spatial_estimate _ μ _ _ _ hj hd
  filter_upwards [hrow, hd.prod_left_ae] with y hy hdy
  exact representative_estimate hab (fun t => j (t, y)) (fun t => d (t, y)) hdy hy

end

private theorem squared_absolute_continuity
    {a b : ℝ} {U : ℝ → Quaternion ℝ}
    (hU : AbsolutelyContinuousOnInterval U a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b := by
  have hn : AbsolutelyContinuousOnInterval (fun t => ‖U t‖) a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hU
  simp only [sq]
  exact hn.mul hn

private theorem two_sided_derivative
    (B A : Matrix2) (hB : B ∈ su2) (hA : A ∈ su2)
    (U : ℝ → Quaternion ℝ) (t : ℝ) (h : Quaternion ℝ)
    (hh : HasDerivAt U h t) :
    let readQ := fun P : Matrix2 =>
      (⟨(P 0 0).re, (P 0 0).im, (P 0 1).re, (P 0 1).im⟩ : Quaternion ℝ)
    HasDerivAt (fun s => ‖U s‖ ^ 2)
      (2 * ⟪U t, h + readQ B * U t - U t * readQ A⟫_ℝ) t := by
  obtain ⟨ρ, ψ, _, hread, _, _, _, _, _, _, _, hD⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames B A hB hA
  have hderiv : HasDerivAt (fun s => ‖U s‖ ^ 2)
      (2 * ⟪U t, h + ψ B * U t - U t * ψ A⟫_ℝ) t :=
    (hD.2.2.2.2 U t h hh).1
  rw [hread B, hread A] at hderiv
  exact hderiv

private theorem actual_rows
    {X : Type v} [MeasurableSpace X] {μ : Measure X} {a b : ℝ}
    (B A : ℝ × X → Matrix2)
    (j d : Lp (Quaternion ℝ) 2 ((volume.restrict (Icc a b)).prod μ)) :
    let readQ := fun P : Matrix2 =>
      (⟨(P 0 0).re, (P 0 0).im, (P 0 1).re, (P 0 1).im⟩ : Quaternion ℝ)
    (∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => j (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧ AbsolutelyContinuousOnInterval U a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          B (t, y) ∈ su2 ∧ A (t, y) ∈ su2 ∧
          ∃ h : Quaternion ℝ, HasDerivAt U h t ∧
            d (t, y) = h + readQ (B (t, y)) * U t - U t * readQ (A (t, y))) →
    (∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => j (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t) := by
  intro readQ hrows
  filter_upwards [hrows] with y hy
  obtain ⟨U, hrep, ha, hb, hac, htime⟩ := hy
  refine ⟨U, hrep, ha, hb, squared_absolute_continuity hac, ?_⟩
  filter_upwards [htime] with t ht
  obtain ⟨hB, hA, h, hh, hd⟩ := ht
  rw [hd]
  exact two_sided_derivative (B (t, y)) (A (t, y)) hB hA U t h hh

theorem the_midpoint_identity_gives_the_uniform_covariant_time_poincare_bound :
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type v) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ), a < b →
    (∀ (U d : ℝ → E), U a = 0 → U b = 0 →
      AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b →
      (∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d t⟫_ℝ) t) →
      Integrable (fun t => ‖d t‖ ^ 2) (volume.restrict (Icc a b)) →
      (∫ t in Icc a b, ‖U t‖ ^ 2) ≤
        (b - a) ^ 2 * ∫ t in Icc a b, ‖d t‖ ^ 2) ∧
    (∀ j d : Lp E 2 ((volume.restrict (Icc a b)).prod μ),
      (∀ᵐ y ∂μ, ∃ U : ℝ → E,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => j (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t) →
      ‖j‖ ^ 2 ≤ (b - a) ^ 2 * ‖d‖ ^ 2 ∧
      ‖j‖ ≤ (b - a) * ‖d‖) ∧
    let readQ := fun P : Matrix2 =>
      (⟨(P 0 0).re, (P 0 0).im, (P 0 1).re, (P 0 1).im⟩ : Quaternion ℝ)
    ∀ (B A : ℝ × X → Matrix2)
      (j d : Lp (Quaternion ℝ) 2 ((volume.restrict (Icc a b)).prod μ)),
      (∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => j (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧ AbsolutelyContinuousOnInterval U a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          B (t, y) ∈ su2 ∧ A (t, y) ∈ su2 ∧
          ∃ h : Quaternion ℝ, HasDerivAt U h t ∧
            d (t, y) = h + readQ (B (t, y)) * U t - U t * readQ (A (t, y))) →
      (∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => j (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t) ∧
      ‖j‖ ^ 2 ≤ (b - a) ^ 2 * ‖d‖ ^ 2 ∧
      ‖j‖ ≤ (b - a) * ‖d‖ := by
  intro E _ _ X _ μ _ a b hab
  refine ⟨time_slice hab.le, ?_, ?_⟩
  · intro j d hrow
    have hs := product_estimate hab.le μ j d hrow
    refine ⟨hs, ?_⟩
    apply (sq_le_sq₀ (norm_nonneg j)
      (mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg d))).mp
    rw [mul_pow]
    exact hs
  · intro readQ B A j d hrow
    have hactual := actual_rows B A j d hrow
    have hs := product_estimate hab.le μ j d hactual
    refine ⟨hactual, hs, ?_⟩
    apply (sq_le_sq₀ (norm_nonneg j)
      (mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg d))).mp
    rw [mul_pow]
    exact hs

private theorem checkedExpected :
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type v) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ), a < b →
    (∀ (U d : ℝ → E), U a = 0 → U b = 0 →
      AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b →
      (∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d t⟫_ℝ) t) →
      Integrable (fun t => ‖d t‖ ^ 2) (volume.restrict (Icc a b)) →
      (∫ t in Icc a b, ‖U t‖ ^ 2) ≤
        (b - a) ^ 2 * ∫ t in Icc a b, ‖d t‖ ^ 2) ∧
    (∀ j d : Lp E 2 ((volume.restrict (Icc a b)).prod μ),
      (∀ᵐ y ∂μ, ∃ U : ℝ → E,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => j (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t) →
      ‖j‖ ^ 2 ≤ (b - a) ^ 2 * ‖d‖ ^ 2 ∧
      ‖j‖ ≤ (b - a) * ‖d‖) ∧
    let readQ := fun P : Matrix2 =>
      (⟨(P 0 0).re, (P 0 0).im, (P 0 1).re, (P 0 1).im⟩ : Quaternion ℝ)
    ∀ (B A : ℝ × X → Matrix2)
      (j d : Lp (Quaternion ℝ) 2 ((volume.restrict (Icc a b)).prod μ)),
      (∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => j (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧ AbsolutelyContinuousOnInterval U a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          B (t, y) ∈ su2 ∧ A (t, y) ∈ su2 ∧
          ∃ h : Quaternion ℝ, HasDerivAt U h t ∧
            d (t, y) = h + readQ (B (t, y)) * U t - U t * readQ (A (t, y))) →
      (∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        U =ᵐ[volume.restrict (Icc a b)] (fun t => j (t, y)) ∧
        U a = 0 ∧ U b = 0 ∧
        AbsolutelyContinuousOnInterval (fun t => ‖U t‖ ^ 2) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, d (t, y)⟫_ℝ) t) ∧
      ‖j‖ ^ 2 ≤ (b - a) ^ 2 * ‖d‖ ^ 2 ∧
      ‖j‖ ≤ (b - a) * ‖d‖ := the_midpoint_identity_gives_the_uniform_covariant_time_poincare_bound.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTheMidpointIdentityGivesTheUniformCovariantTimePoincareBound
