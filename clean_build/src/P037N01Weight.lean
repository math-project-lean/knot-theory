import P037MatchingWeightAlgebra
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The scalar common-band weight used by the actual N01 receiving
application. The measure density is its literal square. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037N01Weight
variable {Y : Type*}

def logWeight (δ : ℝ) (p : Y × ℝ) : ℝ := δ*p.2

def weight (δ : ℝ) (p : Y × ℝ) : ℝ := Real.exp (logWeight δ p)

def squaredDensity (δ : ℝ) (p : Y × ℝ) : ℝ≥0∞ := ENNReal.ofReal ((weight δ p)^2)

theorem weight_positive (δ : ℝ) (p : Y × ℝ) : 0<weight δ p := Real.exp_pos _

theorem log_weight (δ : ℝ) (p : Y × ℝ) : Real.log (weight δ p)=logWeight δ p := Real.log_exp _

theorem reciprocal_weight (δ : ℝ) (p : Y × ℝ) : (weight δ p)⁻¹=weight (-δ) p := by
  simp only [weight,logWeight,neg_mul,Real.exp_neg]

variable [MeasurableSpace Y]

theorem squaredDensity_measurable (δ : ℝ) : Measurable (squaredDensity (Y:=Y) δ) :=
  (((measurable_const.mul measurable_snd).exp).pow_const 2).ennreal_ofReal

#print axioms weight_positive
#print axioms squaredDensity_measurable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037N01Weight
