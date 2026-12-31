import KnotHolonomy.Analysis.TwistedCircleDomain
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# An explicit inverse for the actual twisted circle operator

For `0 < α < 1`, Fourier division by `i(n+α)` constructs the inverse on
actual ℓ² sequences. Its derivative component is proved to lie in the
closed Fourier H¹ graph. The resulting continuous linear equivalence
proves actual Mathlib Fredholmness and integer index zero for this
one-dimensional circle operator. This file makes no claim about the
four-dimensional singular cone/cylinder operator.
-/

noncomputable section

open scoped lp
open KnotHolonomy.Analysis.TwistedCircleGap
open KnotHolonomy.Analysis.TwistedCircleDomain

namespace KnotHolonomy.Analysis.TwistedCircleInverse

/-- The denominator is proved nonzero at every actual integer frequency. -/
theorem twistedSymbol_ne_zero {α : ℝ} (ha : 0 < α) (hb : α < 1) (n : ℤ) :
    twistedSymbol α n ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_twistedSymbol]
  exact (intervalGap_pos ha hb).trans_le
    (intervalGap_le_abs_frequency ha hb ⟨le_rfl, le_rfl⟩ n)

/-- Uniform bound for actual Fourier division on a compact holonomy interval. -/
theorem norm_div_twistedSymbol_le {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b) (z : ℂ) (n : ℤ) :
    ‖z / twistedSymbol α n‖ ≤ (intervalGap a b)⁻¹ * ‖z‖ := by
  rw [norm_div, norm_twistedSymbol]
  calc
    ‖z‖ / |(n : ℝ) + α| ≤ ‖z‖ / intervalGap a b :=
      div_le_div_of_nonneg_left (norm_nonneg z) (intervalGap_pos ha hb)
        (intervalGap_le_abs_frequency ha hb hα n)
    _ = (intervalGap a b)⁻¹ * ‖z‖ := by ring

/-- Square-summability of the explicitly divided Fourier coefficients. -/
theorem inverseCoefficients_mem {α : ℝ} (ha : 0 < α) (hb : α < 1) (g : FourierL2) :
    Memℓp (fun n => g n / twistedSymbol α n) 2 := by
  have hδ := intervalGap_pos ha hb
  have hbounded : Memℓp ((intervalGap α α)⁻¹ • (g : ℤ → ℂ)) 2 :=
    (lp.memℓp g).const_smul _
  apply hbounded.mono'
  intro n
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hδ.le)]
  exact norm_div_twistedSymbol_le ha hb ⟨le_rfl, le_rfl⟩ (g n) n

/-- The actual inverse coefficient sequence, not a chosen surjectivity witness. -/
def inverseCoefficients (α : ℝ) (ha : 0 < α) (hb : α < 1) (g : FourierL2) : FourierL2 :=
  ⟨fun n => g n / twistedSymbol α n, inverseCoefficients_mem ha hb g⟩

@[simp] theorem inverseCoefficients_apply (α : ℝ) (ha : 0 < α) (hb : α < 1)
    (g : FourierL2) (n : ℤ) :
    inverseCoefficients α ha hb g n = g n / twistedSymbol α n := rfl

theorem norm_inverseCoefficients_le {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (haα : 0 < α) (hbα : α < 1) (g : FourierL2) :
    ‖inverseCoefficients α haα hbα g‖ ≤ (intervalGap a b)⁻¹ * ‖g‖ := by
  have hδ := intervalGap_pos ha hb
  have hpoint : ∀ n : ℤ, ‖inverseCoefficients α haα hbα g n‖ ≤
      ‖((intervalGap a b)⁻¹ • g : FourierL2) n‖ := by
    intro n
    change ‖g n / twistedSymbol α n‖ ≤ ‖(intervalGap a b)⁻¹ • g n‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact norm_div_twistedSymbol_le ha hb hα (g n) n
  have hnorm := lp.norm_mono (p := 2) (by norm_num) hpoint
  simpa only [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hδ.le)] using hnorm

/-- The explicit pair has its second component equal to `i n` times the first. -/
theorem inverse_pair_mem_commonGraph (α : ℝ) (ha : 0 < α) (hb : α < 1)
    (g : FourierL2) :
    (inverseCoefficients α ha hb g,
      g - (Complex.I * (α : ℂ)) • inverseCoefficients α ha hb g) ∈ commonGraph := by
  apply (mem_commonGraph_iff _).mpr
  intro n
  change g n - Complex.I * (α : ℂ) * inverseCoefficients α ha hb g n = _
  have hmul : twistedSymbol α n * inverseCoefficients α ha hb g n = g n := by
    rw [inverseCoefficients_apply]
    field_simp [twistedSymbol_ne_zero ha hb n]
  rw [← hmul, twistedSymbol_shift α n]
  ring

/-- The actual inverse, as an element of the fixed complete Fourier H¹ graph. -/
def inverseGraph (α : ℝ) (ha : 0 < α) (hb : α < 1) (g : FourierL2) : FourierH1 :=
  ⟨(inverseCoefficients α ha hb g,
    g - (Complex.I * (α : ℂ)) • inverseCoefficients α ha hb g),
    inverse_pair_mem_commonGraph α ha hb g⟩

@[simp] theorem valueProjection_inverseGraph (α : ℝ) (ha : 0 < α) (hb : α < 1)
    (g : FourierL2) :
    valueProjection (inverseGraph α ha hb g) = inverseCoefficients α ha hb g := rfl

@[simp] theorem derivativeProjection_inverseGraph (α : ℝ) (ha : 0 < α) (hb : α < 1)
    (g : FourierL2) :
    derivativeProjection (inverseGraph α ha hb g) =
      g - (Complex.I * (α : ℂ)) • inverseCoefficients α ha hb g := rfl

theorem inverseGraph_derivative_frequency (α : ℝ) (ha : 0 < α) (hb : α < 1)
    (g : FourierL2) (n : ℤ) :
    derivativeProjection (inverseGraph α ha hb g) n =
      Complex.I * (n : ℂ) * (g n / twistedSymbol α n) := by
  rw [derivativeProjection_apply_frequency, valueProjection_inverseGraph,
    inverseCoefficients_apply]
  simp only [twistedSymbol, add_zero]
  push_cast
  ring

/-- A uniform graph-norm bound for the inverse on `[a,b]⊂(0,1)`. -/
def inverseBound (a b : ℝ) : ℝ :=
  max (intervalGap a b)⁻¹ (1 + b * (intervalGap a b)⁻¹)

theorem inverseBound_nonneg {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    0 ≤ inverseBound a b :=
  (inv_nonneg.mpr (intervalGap_pos ha hb).le).trans (le_max_left _ _)

theorem norm_inverseGraph_le {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (haα : 0 < α) (hbα : α < 1) (g : FourierL2) :
    ‖inverseGraph α haα hbα g‖ ≤ inverseBound a b * ‖g‖ := by
  have hc := norm_inverseCoefficients_le ha hb hα haα hbα g
  have hδinv : 0 ≤ (intervalGap a b)⁻¹ := inv_nonneg.mpr (intervalGap_pos ha hb).le
  have hd : ‖derivativeProjection (inverseGraph α haα hbα g)‖ ≤
      (1 + b * (intervalGap a b)⁻¹) * ‖g‖ := by
    rw [derivativeProjection_inverseGraph]
    calc
      ‖g - (Complex.I * (α : ℂ)) • inverseCoefficients α haα hbα g‖ ≤
          ‖g‖ + ‖(Complex.I * (α : ℂ)) • inverseCoefficients α haα hbα g‖ :=
        norm_sub_le g ((Complex.I * (α : ℂ)) • inverseCoefficients α haα hbα g)
      _ = ‖g‖ + α * ‖inverseCoefficients α haα hbα g‖ := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos haα]
      _ ≤ ‖g‖ + α * ((intervalGap a b)⁻¹ * ‖g‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hc haα.le)
      _ ≤ ‖g‖ + b * ((intervalGap a b)⁻¹ * ‖g‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hα.2
          (mul_nonneg hδinv (norm_nonneg g)))
      _ = (1 + b * (intervalGap a b)⁻¹) * ‖g‖ := by ring
  rw [norm_fourierH1, valueProjection_inverseGraph]
  apply max_le
  · exact hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg g))
  · exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g))

/-- The inverse solves the equation at every Fourier frequency. -/
theorem inverseGraph_right_inverse (α : ℝ) (ha : 0 < α) (hb : α < 1) (g : FourierL2) :
    twistedOperator α (inverseGraph α ha hb g) = g := by
  apply lp.ext
  funext n
  rw [twistedOperator_apply_frequency, valueProjection_inverseGraph, inverseCoefficients_apply]
  field_simp [twistedSymbol_ne_zero ha hb n]

/-- The Fourier graph value projection is injective. -/
theorem valueProjection_injective : Function.Injective valueProjection := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · apply lp.ext
    funext n
    change derivativeProjection x n = derivativeProjection y n
    rw [derivativeProjection_apply_frequency, derivativeProjection_apply_frequency, h]

theorem twistedOperator_injective (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    Function.Injective (twistedOperator α) := by
  intro x y h
  apply valueProjection_injective
  apply lp.ext
  funext n
  have hfreq := congrArg (fun g : FourierL2 => g n) h
  rw [twistedOperator_apply_frequency, twistedOperator_apply_frequency] at hfreq
  exact mul_left_cancel₀ (twistedSymbol_ne_zero ha hb n) hfreq

theorem inverseGraph_left_inverse (α : ℝ) (ha : 0 < α) (hb : α < 1) (x : FourierH1) :
    inverseGraph α ha hb (twistedOperator α x) = x := by
  apply twistedOperator_injective α ha hb
  exact inverseGraph_right_inverse α ha hb _

/-- Linearity follows from the proved inverse identities, not a surjectivity assumption. -/
def inverseLinearMap (α : ℝ) (ha : 0 < α) (hb : α < 1) : FourierL2 →ₗ[ℂ] FourierH1 where
  toFun := inverseGraph α ha hb
  map_add' g h := by
    apply twistedOperator_injective α ha hb
    rw [inverseGraph_right_inverse, map_add, inverseGraph_right_inverse, inverseGraph_right_inverse]
  map_smul' z g := by
    apply twistedOperator_injective α ha hb
    rw [inverseGraph_right_inverse, map_smul, inverseGraph_right_inverse]
    simp only [RingHom.id_apply]

/-- The explicit inverse is a genuine bounded complex-linear map. -/
def boundedInverse (α : ℝ) (ha : 0 < α) (hb : α < 1) : FourierL2 →L[ℂ] FourierH1 :=
  (inverseLinearMap α ha hb).mkContinuous (inverseBound α α)
    (norm_inverseGraph_le ha hb ⟨le_rfl, le_rfl⟩ ha hb)

@[simp] theorem boundedInverse_apply (α : ℝ) (ha : 0 < α) (hb : α < 1) (g : FourierL2) :
    boundedInverse α ha hb g = inverseGraph α ha hb g := rfl

/-- The inverse norm estimate is uniform across the whole compact holonomy interval. -/
theorem norm_boundedInverse_le {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (haα : 0 < α) (hbα : α < 1) :
    ‖boundedInverse α haα hbα‖ ≤ inverseBound a b := by
  apply (boundedInverse α haα hbα).opNorm_le_bound (inverseBound_nonneg ha hb)
  intro g
  exact norm_inverseGraph_le ha hb hα haα hbα g

/-- A continuous linear equivalence constructed from the explicit two-sided inverse. -/
def twistedEquiv (α : ℝ) (ha : 0 < α) (hb : α < 1) : FourierH1 ≃L[ℂ] FourierL2 :=
  ContinuousLinearEquiv.equivOfInverse (twistedOperator α) (boundedInverse α ha hb)
    (inverseGraph_left_inverse α ha hb) (inverseGraph_right_inverse α ha hb)

@[simp] theorem twistedEquiv_apply (α : ℝ) (ha : 0 < α) (hb : α < 1) (x : FourierH1) :
    twistedEquiv α ha hb x = twistedOperator α x := rfl

@[simp] theorem twistedEquiv_symm_apply (α : ℝ) (ha : 0 < α) (hb : α < 1) (g : FourierL2) :
    (twistedEquiv α ha hb).symm g = inverseGraph α ha hb g := rfl

/-- The inverse continuous linear map of the equivalence is the constructed coefficient inverse. -/
@[simp] theorem twistedEquiv_symm_toContinuousLinearMap
    (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    (twistedEquiv α ha hb).symm.toContinuousLinearMap = boundedInverse α ha hb := by
  apply ContinuousLinearMap.ext
  intro g
  rfl

/-- The explicit Fourier formula for the actual inverse continuous linear equivalence. -/
theorem twistedEquiv_symm_frequency (α : ℝ) (ha : 0 < α) (hb : α < 1)
    (g : FourierL2) (n : ℤ) :
    valueProjection ((twistedEquiv α ha hb).symm g) n = g n / twistedSymbol α n := by
  simp only [twistedEquiv_symm_apply, valueProjection_inverseGraph, inverseCoefficients_apply]

/-- Uniform norm bound for the inverse of the actual continuous linear equivalence. -/
theorem norm_twistedEquiv_symm_le {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (haα : 0 < α) (hbα : α < 1) :
    ‖(twistedEquiv α haα hbα).symm.toContinuousLinearMap‖ ≤ inverseBound a b := by
  rw [twistedEquiv_symm_toContinuousLinearMap]
  exact norm_boundedInverse_le ha hb hα haα hbα
theorem twistedOperator_isInvertible (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    (twistedOperator α).IsInvertible := ⟨twistedEquiv α ha hb, rfl⟩

/-- Actual Mathlib Fredholmness of the actual one-dimensional circle operator. -/
theorem twistedOperator_isFredholm (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    (twistedOperator α).IsFredholm :=
  (twistedOperator_isInvertible α ha hb).isFredholm

/-- The actual integer-valued Mathlib index, with sign dim ker minus dim coker, is zero. -/
theorem twistedOperator_index_eq_zero (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    (twistedOperator α).toLinearMap.index = 0 :=
  LinearMap.index_of_bijective (twistedOperator_isInvertible α ha hb).bijective

/-- The graph-norm bound simplifies to the exact uniform reciprocal angular gap. -/
theorem inverseBound_eq_gap_inv {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    inverseBound a b = (intervalGap a b)⁻¹ := by
  have hδ := intervalGap_pos ha hb
  have hgap_le : intervalGap a b ≤ 1 - b := min_le_right _ _
  have hsum : intervalGap a b + b ≤ 1 := by linarith
  have hle := mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr hδ.le)
  simp only [add_mul, mul_inv_cancel₀ hδ.ne', one_mul] at hle
  exact max_eq_left hle

/-- The constructed bounded inverse has uniform norm at most the reciprocal gap. -/
theorem norm_boundedInverse_le_gap_inv {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (haα : 0 < α) (hbα : α < 1) :
    ‖boundedInverse α haα hbα‖ ≤ (intervalGap a b)⁻¹ := by
  simpa only [inverseBound_eq_gap_inv ha hb] using
    norm_boundedInverse_le ha hb hα haα hbα

/-- The actual equivalence inverse satisfies the same uniform reciprocal-gap bound. -/
theorem norm_twistedEquiv_symm_le_gap_inv {a b α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hα : α ∈ Set.Icc a b)
    (haα : 0 < α) (hbα : α < 1) :
    ‖(twistedEquiv α haα hbα).symm.toContinuousLinearMap‖ ≤ (intervalGap a b)⁻¹ := by
  simpa only [inverseBound_eq_gap_inv ha hb] using
    norm_twistedEquiv_symm_le ha hb hα haα hbα
end KnotHolonomy.Analysis.TwistedCircleInverse


