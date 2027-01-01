import KnotHolonomy.ContractRevision20261109.SourceContractiblePairBoundary

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourcePuncturedComplexRadial
open SourceContractiblePairBoundary

theorem punctured_ne_zero (z : complexPuncturedPair.snd) : (z.val : ℂ) ≠ 0 :=
  z.property

theorem circle_ne_zero (c : Circle) : (c : ℂ) ≠ 0 := by
  intro h
  have hn := Circle.norm_coe c
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

def unitCircleInclusion : C(Circle, complexPuncturedPair.snd) where
  toFun c := ⟨(c : ℂ), circle_ne_zero c⟩
  continuous_toFun :=
    (continuous_subtype_val : Continuous (fun c : Circle => (c : ℂ))).subtype_mk
      (fun c => show (c : ℂ) ∈ ({0}ᶜ : Set ℂ) from circle_ne_zero c)

def puncturedNormalized (z : complexPuncturedPair.snd) : ℂ := z.val / (‖z.val‖ : ℂ)

theorem puncturedNormalized_mem (z : complexPuncturedPair.snd) :
    puncturedNormalized z ∈ Submonoid.unitSphere ℂ := by
  apply mem_sphere_zero_iff_norm.mpr
  dsimp [puncturedNormalized]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (punctured_ne_zero z))]

theorem puncturedNormalized_continuous : Continuous puncturedNormalized :=
  (continuous_subtype_val : Continuous (fun z : complexPuncturedPair.snd => z.val)).div
    (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
    (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (punctured_ne_zero z)))

def puncturedRadial : C(complexPuncturedPair.snd, Circle) where
  toFun z := ⟨puncturedNormalized z, puncturedNormalized_mem z⟩
  continuous_toFun := puncturedNormalized_continuous.subtype_mk puncturedNormalized_mem

theorem puncturedRadial_scaled_unit (r : ℝ) (hr : 0 < r) (c : Circle)
    (z : complexPuncturedPair.snd) (hz : z.val = (r : ℂ) * (c : ℂ)) :
    puncturedRadial z = c := by
  apply Subtype.ext
  change z.val / (‖z.val‖ : ℂ) = (c : ℂ)
  rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Circle.norm_coe, mul_one]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')

theorem puncturedRadial_unitCircleInclusion :
    puncturedRadial.comp unitCircleInclusion = ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro c
  exact puncturedRadial_scaled_unit 1 zero_lt_one c (unitCircleInclusion c) (by simp [unitCircleInclusion])

#print axioms puncturedRadial
#print axioms puncturedRadial_scaled_unit
#print axioms puncturedRadial_unitCircleInclusion
end KnotHolonomy.ContractRevision20261109.SourcePuncturedComplexRadial
