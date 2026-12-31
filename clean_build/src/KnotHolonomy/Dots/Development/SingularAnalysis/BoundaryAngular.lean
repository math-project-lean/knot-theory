import KnotHolonomy.Analysis.TwistedCircleInverse
import KnotHolonomy.Analysis.SU2BoundaryAngular

/-!
# The literal boundary angular operator on the complete common graph

This module keeps the frozen Fourier graph norm `max (norm c) (norm d)`.
It proves the negative root shift, its coercivity, explicit inverse, and
skew symmetry. These are angular statements, not four-dimensional Fredholm
or full su(2) coercivity statements. The diagonal constant stabilizer remains.
-/
noncomputable section
open scoped lp InnerProductSpace
open MeasureTheory
open KnotHolonomy.Analysis.TwistedCircleGap
open KnotHolonomy.Analysis.TwistedCircleDomain
open KnotHolonomy.Analysis.TwistedCircleInverse
open KnotHolonomy.Analysis.SU2BoundaryAngular

namespace KnotHolonomy.Dots.Development.SingularAnalysis

/-- The root-space gap in the literal negative boundary convention. -/
def boundaryGap (a b : ℝ) : ℝ := intervalGap (2 * a) (2 * b)

theorem boundaryGap_pos {a b : ℝ} (ha : 0 < a) (hb : b < 1 / 2) :
    0 < boundaryGap a b := intervalGap_pos (by linarith) (by linarith)

theorem boundaryGap_le_frequency {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (n : ℤ) :
    boundaryGap a b ≤ ‖twistedSymbol (-2 * ω) n‖ := by
  have h := intervalGap_le_abs_frequency (a := 2 * a) (b := 2 * b)
    (α := 2 * ω) (by linarith) (by linarith) ⟨by linarith [hω.1], by linarith [hω.2]⟩ (-n)
  rw [norm_twistedSymbol]
  change boundaryGap a b ≤ |((-n : ℤ) : ℝ) + 2 * ω| at h
  have heq : -(n : ℝ) + 2 * ω = -((n : ℝ) + -2 * ω) := by ring
  simpa only [Int.cast_neg, heq, abs_neg] using h

/-- Same graph domain for every holonomy; the literal root shift is `-2ω`. -/
def boundaryOperator (ω : ℝ) : FourierH1 →L[ℂ] FourierL2 := twistedOperator (-2 * ω)

@[simp] theorem boundaryOperator_frequency (ω : ℝ) (u : FourierH1) (n : ℤ) :
    boundaryOperator ω u n = twistedSymbol (-2 * ω) n * valueProjection u n :=
  twistedOperator_apply_frequency _ _ _

theorem boundary_value_coercive {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (u : FourierH1) :
    boundaryGap a b * ‖valueProjection u‖ ≤ ‖boundaryOperator ω u‖ := by
  have hδ := boundaryGap_pos ha hb
  have hp : ∀ n : ℤ, ‖(boundaryGap a b • valueProjection u : FourierL2) n‖ ≤
      ‖boundaryOperator ω u n‖ := by
    intro n
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ, boundaryOperator_frequency, norm_mul]
    exact mul_le_mul_of_nonneg_right (boundaryGap_le_frequency ha hb hω n) (norm_nonneg _)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hδ] using
    lp.norm_mono (p := 2) (by norm_num) hp

theorem boundary_derivative_bound (ω : ℝ) (u : FourierH1) :
    ‖derivativeProjection u‖ ≤ ‖boundaryOperator ω u‖ + |2 * ω| * ‖valueProjection u‖ := by
  have heq : derivativeProjection u = boundaryOperator ω u -
      (Complex.I * ((-2 * ω : ℝ) : ℂ)) • valueProjection u := by
    simp [boundaryOperator, twistedOperator_apply]
  rw [heq]
  calc
    _ ≤ ‖boundaryOperator ω u‖ +
        ‖(Complex.I * ((-2 * ω : ℝ) : ℂ)) • valueProjection u‖ := norm_sub_le _ _
    _ = _ := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h : -2 * ω = -(2 * ω) := by ring
      rw [h, abs_neg]

/-- The gap controls the full frozen max graph norm, uniformly on a compact chamber. -/
theorem boundary_graph_coercive {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (u : FourierH1) :
    boundaryGap a b * ‖u‖ ≤ ‖boundaryOperator ω u‖ := by
  have hδ := boundaryGap_pos ha hb
  have hωpos : 0 < ω := ha.trans_le hω.1
  have hv := boundary_value_coercive ha hb hω u
  have hd := boundary_derivative_bound ω u
  have hg : boundaryGap a b + 2 * ω ≤ 1 := by
    have h := min_le_right (2 * a) (1 - 2 * b)
    change boundaryGap a b ≤ 1 - 2 * b at h
    linarith [hω.2]
  rw [abs_of_pos (by linarith : 0 < 2 * ω)] at hd
  have hder : boundaryGap a b * ‖derivativeProjection u‖ ≤ ‖boundaryOperator ω u‖ := by
    have h1 := mul_le_mul_of_nonneg_left hd hδ.le
    have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * ω by positivity)
    have h3 := mul_le_mul_of_nonneg_right hg (norm_nonneg (boundaryOperator ω u))
    nlinarith
  rw [norm_fourierH1, mul_max_of_nonneg _ _ hδ.le]
  exact max_le hv hder

theorem boundary_graph_bound {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (u : FourierH1) :
    ‖u‖ ≤ (boundaryGap a b)⁻¹ * ‖boundaryOperator ω u‖ := by
  have h := boundary_graph_coercive ha hb hω u
  have hδ := boundaryGap_pos ha hb
  calc
    ‖u‖ = (boundaryGap a b)⁻¹ * (boundaryGap a b * ‖u‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hδ.le)

theorem boundaryOperator_injective {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    Function.Injective (boundaryOperator ω) := by
  exact ((boundaryOperator ω).antilipschitz_of_bound
    (K := ⟨(boundaryGap ω ω)⁻¹, inv_nonneg.mpr (boundaryGap_pos hω0 hω1).le⟩)
    (boundary_graph_bound hω0 hω1 ⟨le_rfl, le_rfl⟩)).injective

theorem norm_boundaryOperator_sub_le (ω ν : ℝ) :
    ‖boundaryOperator ω - boundaryOperator ν‖ ≤ 2 * |ω - ν| := by
  have h := norm_twistedOperator_sub_le (-2 * ω) (-2 * ν)
  have heq : -2 * ω - -2 * ν = -2 * (ω - ν) := by ring
  rw [heq, abs_mul] at h
  norm_num at h
  simpa only [boundaryOperator, neg_mul] using h

/-- The negative-symbol denominator is actually nonzero at each integer frequency. -/
theorem boundarySymbol_ne_zero {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1 / 2) (n : ℤ) :
    twistedSymbol (-2 * ω) n ≠ 0 :=
  norm_pos_iff.mp ((boundaryGap_pos hω0 hω1).trans_le
    (boundaryGap_le_frequency hω0 hω1 ⟨le_rfl, le_rfl⟩ n))

theorem boundary_inverseCoefficients_mem {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1 / 2)
    (g : FourierL2) : Memℓp (fun n => g n / twistedSymbol (-2 * ω) n) 2 := by
  have hδ := boundaryGap_pos hω0 hω1
  apply ((lp.memℓp g).const_smul ((boundaryGap ω ω)⁻¹)).mono'
  intro n
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hδ.le), norm_div]
  calc
    ‖g n‖ / ‖twistedSymbol (-2 * ω) n‖ ≤ ‖g n‖ / boundaryGap ω ω :=
      div_le_div_of_nonneg_left (norm_nonneg _) hδ
        (boundaryGap_le_frequency hω0 hω1 ⟨le_rfl, le_rfl⟩ n)
    _ = _ := by ring

/-- Explicit Fourier division, not a selected surjectivity witness. -/
def boundaryInverseCoefficients (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2)
    (g : FourierL2) : FourierL2 :=
  ⟨fun n => g n / twistedSymbol (-2 * ω) n, boundary_inverseCoefficients_mem hω0 hω1 g⟩

@[simp] theorem boundaryInverseCoefficients_apply (ω : ℝ) (hω0 : 0 < ω)
    (hω1 : ω < 1 / 2) (g : FourierL2) (n : ℤ) :
    boundaryInverseCoefficients ω hω0 hω1 g n = g n / twistedSymbol (-2 * ω) n := rfl

/-- Value and derivative of the explicit inverse in the existing common graph. -/
def boundaryInverseGraph (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2)
    (g : FourierL2) : FourierH1 :=
  ⟨(boundaryInverseCoefficients ω hω0 hω1 g,
    g - (Complex.I * ((-2 * ω : ℝ) : ℂ)) • boundaryInverseCoefficients ω hω0 hω1 g), by
      apply (mem_commonGraph_iff _).mpr
      intro n
      change g n - Complex.I * ((-2 * ω : ℝ) : ℂ) *
        boundaryInverseCoefficients ω hω0 hω1 g n = _
      have hm : twistedSymbol (-2 * ω) n * boundaryInverseCoefficients ω hω0 hω1 g n = g n := by
        rw [boundaryInverseCoefficients_apply]
        exact mul_div_cancel₀ _ (boundarySymbol_ne_zero hω0 hω1 n)
      rw [← hm, twistedSymbol_shift (-2 * ω) n]
      ring⟩

@[simp] theorem boundaryInverseGraph_right (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2)
    (g : FourierL2) : boundaryOperator ω (boundaryInverseGraph ω hω0 hω1 g) = g := by
  apply lp.ext
  funext n
  rw [boundaryOperator_frequency]
  change twistedSymbol (-2 * ω) n * (g n / twistedSymbol (-2 * ω) n) = g n
  exact mul_div_cancel₀ _ (boundarySymbol_ne_zero hω0 hω1 n)

@[simp] theorem boundaryInverseGraph_left (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2)
    (u : FourierH1) : boundaryInverseGraph ω hω0 hω1 (boundaryOperator ω u) = u := by
  apply boundaryOperator_injective hω0 hω1
  exact boundaryInverseGraph_right _ _ _ _

def boundaryInverseLinearMap (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    FourierL2 →ₗ[ℂ] FourierH1 where
  toFun := boundaryInverseGraph ω hω0 hω1
  map_add' g h := by
    apply boundaryOperator_injective hω0 hω1
    simp only [boundaryInverseGraph_right, map_add]
  map_smul' c g := by
    apply boundaryOperator_injective hω0 hω1
    simp only [boundaryInverseGraph_right, map_smul, RingHom.id_apply]

def boundaryBoundedInverse (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    FourierL2 →L[ℂ] FourierH1 :=
  (boundaryInverseLinearMap ω hω0 hω1).mkContinuous (boundaryGap ω ω)⁻¹ (fun g => by
    change ‖boundaryInverseGraph ω hω0 hω1 g‖ ≤ _
    simpa only [boundaryInverseGraph_right] using
      boundary_graph_bound hω0 hω1 ⟨le_rfl, le_rfl⟩ (boundaryInverseGraph ω hω0 hω1 g))

@[simp] theorem boundaryBoundedInverse_apply (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2)
    (g : FourierL2) : boundaryBoundedInverse ω hω0 hω1 g = boundaryInverseGraph ω hω0 hω1 g := rfl

theorem norm_boundaryBoundedInverse_le {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    ‖boundaryBoundedInverse ω hω0 hω1‖ ≤ (boundaryGap a b)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (boundaryGap_pos ha hb).le)
  intro g
  simpa only [boundaryBoundedInverse_apply, boundaryInverseGraph_right] using
    boundary_graph_bound ha hb hω (boundaryInverseGraph ω hω0 hω1 g)

/-- The explicit angular inverse on the fixed graph. No four-dimensional index is asserted. -/
def boundaryAngularEquiv (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    FourierH1 ≃L[ℂ] FourierL2 :=
  ContinuousLinearEquiv.equivOfInverse (boundaryOperator ω) (boundaryBoundedInverse ω hω0 hω1)
    (boundaryInverseGraph_left ω hω0 hω1) (boundaryInverseGraph_right ω hω0 hω1)

/-- Integration by parts at the actual Fourier-graph level; complex inner product convention fixed. -/
theorem boundaryOperator_skew (ω : ℝ) (u v : FourierH1) :
    inner ℂ (boundaryOperator ω u) (valueProjection v) =
      -inner ℂ (valueProjection u) (boundaryOperator ω v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
  apply tsum_congr
  intro n
  rw [boundaryOperator_frequency, boundaryOperator_frequency]
  simp only [RCLike.inner_apply', map_mul, twistedSymbol]
  simp [map_ofNat]
  ring

end KnotHolonomy.Dots.Development.SingularAnalysis
