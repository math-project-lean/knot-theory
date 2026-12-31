import KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Constructive two-dimensional local winding comparisons. Every map and
homotopy below is explicit; no winding or fundamental-group equality is data. -/
noncomputable section
open Set Function Filter Topology CategoryTheory
open scoped unitInterval ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Topology.ComplexLinearLocalWinding
open FourPuncturedPlaneSinglePoint FourPuncturedPlaneBasedMaps CircleFundamentalGroup

/-- The actual complex-linear and conjugate-linear parts of a real differential. -/
def linearCoefficient (J : ℂ →L[ℝ] ℂ) : ℂ := (J 1 - Complex.I * J Complex.I) / 2
def conjugateCoefficient (J : ℂ →L[ℝ] ℂ) : ℂ := (J 1 + Complex.I * J Complex.I) / 2

def realMatrix (J : ℂ →L[ℝ] ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(J 1).re, (J Complex.I).re; (J 1).im, (J Complex.I).im]

theorem realLinear_decomposition (J : ℂ →L[ℝ] ℂ) (z : ℂ) :
    J z = linearCoefficient J * z + conjugateCoefficient J * conj z := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    J z = J (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg J hz
    _ = z.re • J 1 + z.im • J Complex.I := by rw [map_add, map_smul, map_smul]
    _ = _ := by
      apply Complex.ext <;>
        simp [linearCoefficient, conjugateCoefficient, Complex.mul_re, Complex.mul_im,
] <;> ring

theorem realMatrix_det (J : ℂ →L[ℝ] ℂ) :
    (realMatrix J).det = Complex.normSq (linearCoefficient J) - Complex.normSq (conjugateCoefficient J) := by
  simp [realMatrix, Matrix.det_fin_two, linearCoefficient, conjugateCoefficient,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem determinant_pos_iff (J : ℂ →L[ℝ] ℂ) :
    0 < (realMatrix J).det ↔ ‖conjugateCoefficient J‖ < ‖linearCoefficient J‖ := by
  rw [realMatrix_det, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have ha := norm_nonneg (linearCoefficient J)
  have hb := norm_nonneg (conjugateCoefficient J)
  constructor <;> intro h <;> nlinarith

theorem determinant_neg_iff (J : ℂ →L[ℝ] ℂ) :
    (realMatrix J).det < 0 ↔ ‖linearCoefficient J‖ < ‖conjugateCoefficient J‖ := by
  rw [realMatrix_det, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have ha := norm_nonneg (linearCoefficient J)
  have hb := norm_nonneg (conjugateCoefficient J)
  constructor <;> intro h <;> nlinarith

/-- Lower bound used in the actual derivative-error homotopy. -/
def linearGap (J : ℂ →L[ℝ] ℂ) : ℝ := |‖linearCoefficient J‖ - ‖conjugateCoefficient J‖|

theorem linearGap_pos (J : ℂ →L[ℝ] ℂ) (hJ : (realMatrix J).det ≠ 0) : 0 < linearGap J := by
  apply abs_pos.mpr
  intro h
  have he : ‖linearCoefficient J‖ = ‖conjugateCoefficient J‖ := sub_eq_zero.mp h
  apply hJ
  rw [realMatrix_det, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, he, sub_self]

theorem linearGap_norm_le (J : ℂ →L[ℝ] ℂ) (z : ℂ) : linearGap J * ‖z‖ ≤ ‖J z‖ := by
  have ha : ‖linearCoefficient J * z‖ ≤ ‖J z‖ + ‖conjugateCoefficient J * conj z‖ := by
    calc
      _ = ‖J z - conjugateCoefficient J * conj z‖ := by rw [realLinear_decomposition]; simp
      _ ≤ _ := norm_sub_le _ _
  have hb : ‖conjugateCoefficient J * conj z‖ ≤ ‖J z‖ + ‖linearCoefficient J * z‖ := by
    calc
      _ = ‖J z - linearCoefficient J * z‖ := by rw [realLinear_decomposition]; simp
      _ ≤ _ := norm_sub_le _ _
  rw [norm_mul, norm_mul, Complex.norm_conj] at ha hb
  by_cases h : ‖conjugateCoefficient J‖ ≤ ‖linearCoefficient J‖
  · rw [linearGap, abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith
  · rw [linearGap, abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    nlinarith

def complexCircleMap (a b : ℂ) (h : ‖a‖ ≠ ‖b‖) : C(Circle, NonzeroComplex) :=
  ⟨fun z => ⟨a * (z : ℂ) + b * conj (z : ℂ), by
    intro hz
    have he : a * (z : ℂ) = -(b * conj (z : ℂ)) := eq_neg_of_add_eq_zero_left hz
    have hn := congrArg norm he
    apply h
    simpa [norm_mul, Circle.norm_coe] using hn⟩, by fun_prop⟩

/-- Removing the smaller conjugate part never crosses zero. -/
theorem positive_dominant_nonzero (a b : ℂ) (h : ‖b‖ < ‖a‖) (t : I) (z : Circle) :
    a * (z : ℂ) + (1 - (t : ℝ)) • (b * conj (z : ℂ)) ≠ 0 := by
  intro hz
  have he : a * (z : ℂ) = -((1 - (t : ℝ)) • (b * conj (z : ℂ))) := eq_neg_of_add_eq_zero_left hz
  have hn := congrArg norm he
  have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ht1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
    norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one] at hn
  nlinarith [norm_nonneg b]

/-- Removing the smaller complex-linear part never crosses zero. -/
theorem negative_dominant_nonzero (a b : ℂ) (h : ‖a‖ < ‖b‖) (t : I) (z : Circle) :
    (1 - (t : ℝ)) • (a * (z : ℂ)) + b * conj (z : ℂ) ≠ 0 := by
  intro hz
  have he : b * conj (z : ℂ) = -((1 - (t : ℝ)) • (a * (z : ℂ))) := eq_neg_of_add_eq_zero_right hz
  have hn := congrArg norm he
  have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ht1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
    norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one] at hn
  nlinarith [norm_nonneg a]

def positiveDominantHomotopy (a b : ℂ) (h : ‖b‖ < ‖a‖) :
    (complexCircleMap a b h.ne').Homotopy (complexCircleMap a 0 (by simpa using (lt_of_le_of_lt (norm_nonneg b) h).ne')) where
  toFun q := ⟨a * (q.2 : ℂ) + (1 - (q.1 : ℝ)) • (b * conj (q.2 : ℂ)),
    positive_dominant_nonzero a b h q.1 q.2⟩
  continuous_toFun := by fun_prop
  map_zero_left z := by apply Subtype.ext; simp [complexCircleMap]
  map_one_left z := by apply Subtype.ext; simp [complexCircleMap]

def negativeDominantHomotopy (a b : ℂ) (h : ‖a‖ < ‖b‖) :
    (complexCircleMap a b h.ne).Homotopy (complexCircleMap 0 b (by simpa using (lt_of_le_of_lt (norm_nonneg a) h).ne)) where
  toFun q := ⟨(1 - (q.1 : ℝ)) • (a * (q.2 : ℂ)) + b * conj (q.2 : ℂ),
    negative_dominant_nonzero a b h q.1 q.2⟩
  continuous_toFun := by fun_prop
  map_zero_left z := by apply Subtype.ext; simp [complexCircleMap]
  map_one_left z := by apply Subtype.ext; simp [complexCircleMap]

/-- The small-error estimate is derived from the actual Frechet derivative. -/
theorem exists_derivative_error_radius {f : ℂ → ℂ} {J : ℂ →L[ℝ] ℂ}
    (hf : HasFDerivAt f J 0) (h0 : f 0 = 0) (hJ : (realMatrix J).det ≠ 0) :
    ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → ‖f z - J z‖ ≤ (linearGap J / 2) * ‖z‖ := by
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z - J z‖ ≤ (linearGap J / 2) * ‖z‖ := by
    have hl := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf)
    have hp : 0 < linearGap J / 2 := div_pos (linearGap_pos J hJ) (by norm_num)
    filter_upwards [Asymptotics.isLittleO_iff.mp hl hp] with z hz
    simpa [h0] using hz
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨δ, hδ, fun z hz => hd (by simpa using hz)⟩

/-- Explicit straight homotopy from f to its differential, away from zero,
under the error bound actually obtained above. -/
theorem derivative_error_nonzero {f : ℂ → ℂ} {J : ℂ →L[ℝ] ℂ}
    (hJ : (realMatrix J).det ≠ 0) (t : I) {z : ℂ} (hz : z ≠ 0)
    (herr : ‖f z - J z‖ ≤ (linearGap J / 2) * ‖z‖) :
    (1 - (t : ℝ)) • f z + (t : ℝ) • J z ≠ 0 := by
  intro he
  have hv : J z = -((1 - (t : ℝ)) • (f z - J z)) := by
    have hc : (1 - (t : ℝ)) • f z + (t : ℝ) • J z =
        J z + (1 - (t : ℝ)) • (f z - J z) := by module
    rw [hc] at he
    exact eq_neg_of_add_eq_zero_left he
  have hn := congrArg norm hv
  have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ht1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hn
  have hg := linearGap_pos J hJ
  have hzpos := norm_pos_iff.mpr hz
  have hlower := linearGap_norm_le J z
  have hscale : (1 - (t : ℝ)) * ‖f z - J z‖ ≤ ‖f z - J z‖ :=
    mul_le_of_le_one_left (norm_nonneg _) ht1
  nlinarith



/-- The differential on an actual radius-r circle, with proved nonzero values. -/
def linearCircleMap (J : ℂ →L[ℝ] ℂ) (hJ : (realMatrix J).det ≠ 0)
    (r : ℝ) (hr : 0 < r) : C(Circle, NonzeroComplex) :=
  ⟨fun z => ⟨J (r • (z : ℂ)), by
    intro hzero
    have hlower := linearGap_norm_le J (r • (z : ℂ))
    have hgap := linearGap_pos J hJ
    have hn : ‖r • (z : ℂ)‖ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
    have hz : J (r • (z : ℂ)) = 0 := hzero
    rw [hz, norm_zero, hn] at hlower
    nlinarith⟩, by fun_prop⟩

/-- The nonlinear actual circle map, from a proved neighborhood estimate. -/
def derivativeCircleMap (f : ℂ → ℂ) (J : ℂ →L[ℝ] ℂ)
    (hJ : (realMatrix J).det ≠ 0) (δ r : ℝ) (hr : 0 < r) (hrδ : r < δ)
    (hc : ContinuousOn f (Metric.ball (0 : ℂ) δ))
    (he : ∀ z : ℂ, ‖z‖ < δ → ‖f z - J z‖ ≤ (linearGap J / 2) * ‖z‖) :
    C(Circle, NonzeroComplex) :=
  ⟨fun z => ⟨f (r • (z : ℂ)), by
    have hz : r • (z : ℂ) ≠ 0 := smul_ne_zero hr.ne' (Circle.coe_ne_zero z)
    have herr := he (r • (z : ℂ)) (by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hrδ)
    simpa using derivative_error_nonzero hJ (0 : I) hz herr⟩,
    by
      apply Continuous.subtype_mk
      exact hc.comp_continuous (by fun_prop : Continuous (fun z : Circle => r • (z : ℂ)))
        (fun z => by simpa [Metric.mem_ball, Real.norm_eq_abs, abs_of_pos hr] using hrδ)⟩

/-- Explicit actual small-error circle homotopy, with zero avoidance at every time. -/
def derivativeErrorCircleHomotopy (f : ℂ → ℂ) (J : ℂ →L[ℝ] ℂ)
    (hJ : (realMatrix J).det ≠ 0) (δ r : ℝ) (hr : 0 < r) (hrδ : r < δ)
    (hc : ContinuousOn f (Metric.ball (0 : ℂ) δ))
    (he : ∀ z : ℂ, ‖z‖ < δ → ‖f z - J z‖ ≤ (linearGap J / 2) * ‖z‖) :
    (derivativeCircleMap f J hJ δ r hr hrδ hc he).Homotopy (linearCircleMap J hJ r hr) where
  toFun q := ⟨(1 - (q.1 : ℝ)) • f (r • (q.2 : ℂ)) + (q.1 : ℝ) • J (r • (q.2 : ℂ)),
    derivative_error_nonzero hJ q.1 (smul_ne_zero hr.ne' (Circle.coe_ne_zero q.2))
      (he _ (by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hrδ))⟩
  continuous_toFun := by
    have hf : Continuous (fun z : Circle => f (r • (z : ℂ))) :=
      hc.comp_continuous (by fun_prop : Continuous (fun z : Circle => r • (z : ℂ)))
        (fun z => by simpa [Metric.mem_ball, norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hrδ)
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hf.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (J.continuous.comp (by fun_prop : Continuous (fun q : I × Circle => r • (q.2 : ℂ)))))
  map_zero_left z := by apply Subtype.ext; simp [derivativeCircleMap]
  map_one_left z := by apply Subtype.ext; simp [linearCircleMap]

/-- Normalization is the actual first projection of the punctured-plane polar homeomorphism. -/
def unitDirection (z : NonzeroComplex) : Circle := (homeomorphUnitSphereProd ℂ z).1

theorem unitDirection_continuous : Continuous unitDirection :=
  continuous_fst.comp (homeomorphUnitSphereProd ℂ).continuous

/-- Remove the actual initial phase so that the normalized map is based at 1. -/
def basedDirectionMap (f : C(Circle, NonzeroComplex)) : C(Circle, Circle) :=
  ⟨fun z => unitDirection (f z) * (unitDirection (f 1))⁻¹,
    (unitDirection_continuous.comp f.continuous).mul continuous_const⟩

@[simp] theorem basedDirectionMap_one (f : C(Circle, NonzeroComplex)) : basedDirectionMap f 1 = 1 := by
  simp [basedDirectionMap]

/-- The actual zero-avoiding homotopy supplies a literal based phase-normalized homotopy. -/
def basedDirectionHomotopy {f g : C(Circle, NonzeroComplex)} (H : f.Homotopy g) :
    (basedDirectionMap f).Homotopy (basedDirectionMap g) where
  toFun q := unitDirection (H q) * (unitDirection (H (q.1, 1)))⁻¹
  continuous_toFun := (unitDirection_continuous.comp H.continuous).mul
    ((unitDirection_continuous.comp (H.continuous.comp (continuous_fst.prodMk continuous_const))).inv)
  map_zero_left z := by simp [basedDirectionMap]
  map_one_left z := by simp [basedDirectionMap]

@[simp] theorem basedDirectionHomotopy_one {f g : C(Circle, NonzeroComplex)}
    (H : f.Homotopy g) (t : I) : basedDirectionHomotopy H (t, 1) = 1 := by
  change unitDirection (H (t, 1)) * (unitDirection (H (t, 1)))⁻¹ = 1
  exact mul_inv_cancel _

/-- This equality is proved by the constructed actual based homotopy, rather than
supplied as a local-winding hypothesis. -/
theorem basedDirectionHom_homotopy_eq {f g : C(Circle, NonzeroComplex)} (H : f.Homotopy g) :
    FundamentalGroup.mapOfEq (basedDirectionMap f) (basedDirectionMap_one f) =
      FundamentalGroup.mapOfEq (basedDirectionMap g) (basedDirectionMap_one g) :=
  mapOfEq_homotopy_eq (1 : Circle) (1 : Circle) _ _ _ _ (basedDirectionHomotopy H)
    (basedDirectionHomotopy_one H)




@[simp] theorem unitDirection_coe (z : NonzeroComplex) :
    (unitDirection z : ℂ) = ‖z.1‖⁻¹ • z.1 := by
  change (1 : ℝ) • ‖z.1‖⁻¹ • z.1 = _
  simp

/-- Multiplication by a nonzero complex number cancels after actual initial-phase normalization. -/
theorem multiplication_direction_phase (c : ℂ) (hc : c ≠ 0) (z : Circle) :
    unitDirection ⟨c * (z : ℂ), by simpa using mul_ne_zero hc (Circle.coe_ne_zero z)⟩ *
      (unitDirection ⟨c, by simpa using hc⟩)⁻¹ = z := by
  apply Circle.ext
  simp only [Circle.coe_mul, Circle.coe_inv, unitDirection_coe, norm_mul, Circle.norm_coe, mul_one]
  simp only [Complex.real_smul, Complex.ofReal_inv]
  have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
  field_simp [hc, hn]

/-- Positive dominant endpoint is literally the identity based circle map. -/
theorem basedDirection_positive_endpoint (a : ℂ) (ha : ‖a‖ ≠ ‖(0 : ℂ)‖) :
    basedDirectionMap (complexCircleMap a 0 ha) = ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro z
  have hc : a ≠ 0 := by simpa using ha
  change unitDirection ⟨a * (z : ℂ) + 0 * conj (z : ℂ), _⟩ *
    (unitDirection ⟨a * (1 : ℂ) + 0 * conj (1 : ℂ), _⟩)⁻¹ = z
  simpa only [zero_mul, add_zero, mul_one] using multiplication_direction_phase a hc z

/-- Negative dominant endpoint is literally inverse (conjugation) of the actual circle. -/
def circleInverseMap : C(Circle, Circle) := ⟨Inv.inv, continuous_inv⟩

@[simp] theorem circleInverseMap_one : circleInverseMap 1 = 1 := by simp [circleInverseMap]

theorem basedDirection_negative_endpoint (b : ℂ) (hb : ‖(0 : ℂ)‖ ≠ ‖b‖) :
    basedDirectionMap (complexCircleMap 0 b hb) = circleInverseMap := by
  apply ContinuousMap.ext
  intro z
  have hc : b ≠ 0 := by simpa [ne_comm] using hb
  change unitDirection ⟨0 * (z : ℂ) + b * conj (z : ℂ), _⟩ *
    (unitDirection ⟨0 * (1 : ℂ) + b * conj (1 : ℂ), _⟩)⁻¹ = z⁻¹
  have h := multiplication_direction_phase b hc z⁻¹
  simpa only [Circle.coe_inv_eq_conj, basedDirectionMap, complexCircleMap, zero_mul,
    zero_add, Circle.coe_one, map_one, mul_one, circleInverseMap] using h

/-- Actual inverse-circle map reverses the actual normalized positive loop. -/
theorem circleInverse_positiveLoop :
    ((positiveLoop.map circleInverseMap.continuous).cast circleInverseMap_one.symm circleInverseMap_one.symm) = positiveLoop.symm := by
  apply Path.ext
  funext t
  change (Circle.exp (2 * Real.pi * (t : ℝ)))⁻¹ = Circle.exp (2 * Real.pi * (1 - (t : ℝ)))
  rw [← Circle.exp_neg]
  have h : 2 * Real.pi * (1 - (t : ℝ)) = 2 * Real.pi + -(2 * Real.pi * (t : ℝ)) := by ring
  rw [h, Circle.exp_add, Circle.exp_two_pi, one_mul]

theorem circleInverse_positiveClass :
    FundamentalGroup.mapOfEq circleInverseMap circleInverseMap_one positiveClass = positiveClass⁻¹ := by
  rw [FundamentalGroup.mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk positiveLoop).map circleInverseMap).cast
    circleInverseMap_one.symm circleInverseMap_one.symm = Path.Homotopic.Quotient.mk positiveLoop.symm
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast, circleInverse_positiveLoop]

/-- The winding +1 is proved through the explicit dominant-part homotopy. -/
theorem positive_dominant_winding (a b : ℂ) (h : ‖b‖ < ‖a‖) :
    FundamentalGroup.mapOfEq (basedDirectionMap (complexCircleMap a b h.ne'))
      (basedDirectionMap_one _) positiveClass = positiveClass := by
  have hh := basedDirectionHom_homotopy_eq (positiveDominantHomotopy a b h)
  have hc := DFunLike.congr_fun hh positiveClass
  simpa only [basedDirection_positive_endpoint, mapOfEq_id, MonoidHom.id_apply] using hc

/-- The winding -1 is proved through the explicit conjugate-dominant homotopy. -/
theorem negative_dominant_winding (a b : ℂ) (h : ‖a‖ < ‖b‖) :
    FundamentalGroup.mapOfEq (basedDirectionMap (complexCircleMap a b h.ne))
      (basedDirectionMap_one _) positiveClass = positiveClass⁻¹ := by
  have hh := basedDirectionHom_homotopy_eq (negativeDominantHomotopy a b h)
  have hc := DFunLike.congr_fun hh positiveClass
  simp only [basedDirection_negative_endpoint] at hc
  exact hc.trans circleInverse_positiveClass

/-- The genuine differential on a positive radius circle has winding +1. -/
theorem positive_linear_winding (J : ℂ →L[ℝ] ℂ) (hJ : 0 < (realMatrix J).det)
    (r : ℝ) (hr : 0 < r) :
    FundamentalGroup.mapOfEq (basedDirectionMap (linearCircleMap J hJ.ne' r hr))
      (basedDirectionMap_one _) positiveClass = positiveClass := by
  let a := r • linearCoefficient J
  let b := r • conjugateCoefficient J
  have h : ‖b‖ < ‖a‖ := by
    simpa only [a, b, norm_smul, Real.norm_eq_abs, abs_of_pos hr] using
      mul_lt_mul_of_pos_left ((determinant_pos_iff J).mp hJ) hr
  have he : linearCircleMap J hJ.ne' r hr = complexCircleMap a b h.ne' := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change J (r • (z : ℂ)) = a * (z : ℂ) + b * conj (z : ℂ)
    rw [map_smul, realLinear_decomposition, smul_add, smul_mul_assoc, smul_mul_assoc]
  rw [he]
  exact positive_dominant_winding a b h

/-- The genuine differential on a positive radius circle has winding -1. -/
theorem negative_linear_winding (J : ℂ →L[ℝ] ℂ) (hJ : (realMatrix J).det < 0)
    (r : ℝ) (hr : 0 < r) :
    FundamentalGroup.mapOfEq (basedDirectionMap (linearCircleMap J hJ.ne r hr))
      (basedDirectionMap_one _) positiveClass = positiveClass⁻¹ := by
  let a := r • linearCoefficient J
  let b := r • conjugateCoefficient J
  have h : ‖a‖ < ‖b‖ := by
    simpa only [a, b, norm_smul, Real.norm_eq_abs, abs_of_pos hr] using
      mul_lt_mul_of_pos_left ((determinant_neg_iff J).mp hJ) hr
  have he : linearCircleMap J hJ.ne r hr = complexCircleMap a b h.ne := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change J (r • (z : ℂ)) = a * (z : ℂ) + b * conj (z : ℂ)
    rw [map_smul, realLinear_decomposition, smul_add, smul_mul_assoc, smul_mul_assoc]
  rw [he]
  exact negative_dominant_winding a b h

/-- Actual small nonlinear circle: the proved error homotopy gives winding +1. -/
theorem positive_derivative_circle_winding (f : ℂ → ℂ) (J : ℂ →L[ℝ] ℂ)
    (hJ : 0 < (realMatrix J).det) (δ r : ℝ) (hr : 0 < r) (hrδ : r < δ)
    (hc : ContinuousOn f (Metric.ball (0 : ℂ) δ))
    (he : ∀ z : ℂ, ‖z‖ < δ → ‖f z - J z‖ ≤ (linearGap J / 2) * ‖z‖) :
    FundamentalGroup.mapOfEq (basedDirectionMap (derivativeCircleMap f J hJ.ne' δ r hr hrδ hc he))
      (basedDirectionMap_one _) positiveClass = positiveClass := by
  have hh := basedDirectionHom_homotopy_eq (derivativeErrorCircleHomotopy f J hJ.ne' δ r hr hrδ hc he)
  exact (DFunLike.congr_fun hh positiveClass).trans (positive_linear_winding J hJ r hr)

/-- Actual small nonlinear circle: the proved error homotopy gives winding -1. -/
theorem negative_derivative_circle_winding (f : ℂ → ℂ) (J : ℂ →L[ℝ] ℂ)
    (hJ : (realMatrix J).det < 0) (δ r : ℝ) (hr : 0 < r) (hrδ : r < δ)
    (hc : ContinuousOn f (Metric.ball (0 : ℂ) δ))
    (he : ∀ z : ℂ, ‖z‖ < δ → ‖f z - J z‖ ≤ (linearGap J / 2) * ‖z‖) :
    FundamentalGroup.mapOfEq (basedDirectionMap (derivativeCircleMap f J hJ.ne δ r hr hrδ hc he))
      (basedDirectionMap_one _) positiveClass = positiveClass⁻¹ := by
  have hh := basedDirectionHom_homotopy_eq (derivativeErrorCircleHomotopy f J hJ.ne δ r hr hrδ hc he)
  exact (DFunLike.congr_fun hh positiveClass).trans (negative_linear_winding J hJ r hr)





/-- Moving basepoints are transported by the literal trace of the actual homotopy.
This keeps shrinking/error/dominant comparisons genuinely based. -/
theorem homotopy_based_transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt x)
      (FundamentalGroup.map f x a) = FundamentalGroup.map g x a := by
  let F := FundamentalGroupoid.map f
  let G := FundamentalGroupoid.map g
  let η := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  let e : F.obj (FundamentalGroupoid.mk x) ≅ G.obj (FundamentalGroupoid.mk x) :=
    (CategoryTheory.Groupoid.isoEquivHom (F.obj (FundamentalGroupoid.mk x))
      (G.obj (FundamentalGroupoid.mk x))).symm ⟦H.evalAt x⟧
  have hn : F.map a ≫ e.hom = e.hom ≫ G.map a := η.naturality a
  change e.inv ≫ F.map a ≫ e.hom = G.map a
  rw [hn, ← CategoryTheory.Category.assoc, e.inv_hom_id,
    CategoryTheory.Category.id_comp]

end KnotHolonomy.Topology.ComplexLinearLocalWinding


