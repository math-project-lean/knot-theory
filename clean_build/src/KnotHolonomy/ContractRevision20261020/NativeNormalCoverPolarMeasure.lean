import KnotHolonomy.ContractRevision20261020.NativeFourDimensionalNormalJacobian
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Full Lebesgue measure preservation of the ORIGINAL radius-preserving
normal map. The literal polar formula separates radius from the actual
angular additive circle. Multiplication by the nonzero integer degree
preserves that circle's Haar measure, so the full map preserves planar
Lebesgue measure. No branch selector or injective substitute is used. -/
noncomputable section
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverPolarMeasure
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The genuine polar point with its angle on the actual additive circle. -/
def actualAngularPoint (r : ℝ) (θ : AddCircle (2 * Real.pi)) : E2 :=
  r • circlePoint (AddCircle.toCircle θ)

theorem actualAngularPoint_coe (r t : ℝ) :
    actualAngularPoint r (t : AddCircle (2 * Real.pi)) = polarPoint (r,t) := by
  simp only [actualAngularPoint,AddCircle.toCircle_apply_mk,
    div_self Real.two_pi_pos.ne',one_mul,polarPoint]

theorem actualAngularPoint_continuous (r : ℝ) : Continuous (actualAngularPoint r) := by
  change Continuous (fun θ : AddCircle (2 * Real.pi) =>
    r • Complex.orthonormalBasisOneI.repr (AddCircle.toCircle θ : ℂ))
  have hc : Continuous (fun θ : AddCircle (2 * Real.pi) => (AddCircle.toCircle θ : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hv : Continuous (fun θ : AddCircle (2 * Real.pi) =>
      Complex.orthonormalBasisOneI.repr (AddCircle.toCircle θ : ℂ)) :=
    Complex.orthonormalBasisOneI.repr.continuous.comp hc
  exact (continuous_const : Continuous (fun _ : AddCircle (2 * Real.pi) => r)).smul hv

theorem actualPolarPoint_continuous : Continuous polarPoint :=
  continuous_iff_continuousAt.mpr fun p => (polarPoint_hasFDerivAt p).continuousAt

theorem actualPolarPoint_eq_complex (p : ℝ × ℝ) :
    polarPoint p = Complex.orthonormalBasisOneI.repr (Complex.polarCoord.symm p) := by
  change p.1 • Complex.orthonormalBasisOneI.repr (Circle.exp p.2 : ℂ) = _
  rw [← map_smul]
  congr 1
  simp [Complex.polarCoord_symm_apply,Circle.coe_exp,Complex.exp_mul_I,Complex.real_smul]
  ring

/-- The exact pinned complex polar change of variables transported by
the actual fixed normal-plane linear isometry. -/
theorem actualPolarPoint_lintegral (f : E2 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * f (polarPoint p)) = ∫⁻ z, f z := by
  have hpolar := Complex.lintegral_comp_polarCoord_symm
    (fun z : ℂ => f (Complex.orthonormalBasisOneI.repr z))
  have hnormal := Complex.orthonormalBasisOneI.repr.measurePreserving.lintegral_comp hf
  simpa only [polarCoord_target,smul_eq_mul,← actualPolarPoint_eq_complex]
    using hpolar.trans hnormal

/-- One whole angular period has the original additive-circle Haar
measure. Endpoint changes are justified by Lebesgue-null singletons. -/
theorem actualAngularPoint_lintegral (r : ℝ) (f : E2 → ℝ≥0∞) :
    (∫⁻ t in Ioo (-Real.pi) Real.pi, f (polarPoint (r,t))) =
      ∫⁻ θ : AddCircle (2 * Real.pi), f (actualAngularPoint r θ) := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have h := AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi)
    (fun θ => f (actualAngularPoint r θ))
  simpa only [actualAngularPoint_coe,show -Real.pi + 2*Real.pi = Real.pi by ring] using h

/-- Full polar integration through the SAME radius and actual angular
circle. This identity covers every nonnegative measurable integrand. -/
theorem actualCirclePolar_lintegral (f : E2 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      ∫⁻ θ : AddCircle (2 * Real.pi), f (actualAngularPoint r θ)) = ∫⁻ z, f z := by
  rw [← actualPolarPoint_lintegral f hf]
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (polarPoint p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hf.comp actualPolarPoint_continuous.measurable)
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
    setLIntegral_prod _ hmeas.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r _hr
  change ENNReal.ofReal r *
      (∫⁻ θ : AddCircle (2 * Real.pi), f (actualAngularPoint r θ)) =
    ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * f (polarPoint (r,t))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,actualAngularPoint_lintegral]

/-- This is the original coverMap, identified on genuine polar points. -/
theorem actualCoverMap_angularPoint (nu : ℕ) (r : ℝ) (hr : 0 < r)
    (θ : AddCircle (2 * Real.pi)) :
    coverMap nu (actualAngularPoint r θ) = actualAngularPoint r (nu • θ) := by
  have hn : ‖actualAngularPoint r θ‖ = r := by
    simp [actualAngularPoint,norm_smul,abs_of_pos hr]
  have hu : radialUnit (actualAngularPoint r θ) = circlePoint (AddCircle.toCircle θ) := by
    rw [radialUnit,hn,actualAngularPoint,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  rw [coverMap,hn,hu,normalComplexCLM_circle,actualAngularPoint,AddCircle.toCircle_nsmul]
  rfl

/-- The actual nonzero integer angular multiplication preserves Haar
measure; it is used only after the literal coverMap identity above. -/
theorem actualAngle_nsmul_measurePreserving (nu : ℕ) (hnu : 0 < nu) :
    MeasurePreserving (fun θ : AddCircle (2 * Real.pi) => nu • θ) := by
  have hn : (nu : ℤ) ≠ 0 := by exact_mod_cast hnu.ne'
  simpa only [natCast_zsmul] using
    (Measure.measurePreserving_zsmul (volume : Measure (AddCircle (2 * Real.pi))) hn)

/-- All sheets together preserve actual planar Lebesgue integrals. -/
theorem actualCoverMap_lintegral (nu : ℕ) (hnu : 0 < nu)
    (f : E2 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (coverMap nu z)) = ∫⁻ y, f y := by
  have hc : Measurable (fun z : E2 => f (coverMap nu z)) :=
    hf.comp (ASDGeometry.normalCoverMap_continuous nu).measurable
  rw [← actualCirclePolar_lintegral (fun z => f (coverMap nu z)) hc,
    ← actualCirclePolar_lintegral f hf]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  apply congrArg (fun t : ℝ≥0∞ => ENNReal.ofReal r * t)
  simp_rw [actualCoverMap_angularPoint nu r hr]
  exact (actualAngle_nsmul_measurePreserving nu hnu).lintegral_comp
    (hf.comp (actualAngularPoint_continuous r).measurable)

/-- Genuine global measure preservation of the same retained normal
map, including its origin. This is stronger than individual-sheet COV. -/
theorem actualCoverMap_measurePreserving (nu : ℕ) (hnu : 0 < nu) :
    MeasurePreserving (coverMap nu) := by
  refine ⟨(ASDGeometry.normalCoverMap_continuous nu).measurable,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (ASDGeometry.normalCoverMap_continuous nu).measurable]
  exact actualCoverMap_lintegral nu hnu f hf

theorem actualCoverMap_lintegral_preimage (nu : ℕ) (hnu : 0 < nu)
    (S : Set E2) (hS : MeasurableSet S) (f : E2 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in coverMap nu ⁻¹' S, f (coverMap nu z)) = ∫⁻ y in S, f y :=
  (actualCoverMap_measurePreserving nu hnu).setLIntegral_comp_preimage hS hf

#print axioms actualCoverMap_measurePreserving
#print axioms actualCoverMap_lintegral_preimage

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverPolarMeasure
