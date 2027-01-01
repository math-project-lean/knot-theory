import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E10Energy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators ENNReal
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeIntegerFourierJets
open NativeEuclideanL2 NativeFiniteFourier

theorem besselEnergy_integrable (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    Integrable (fun ξ => (1 + ‖ξ‖^2)^m * ‖f ξ‖^2) volume := by
  have hg := (coordinateWeightEnergy_integrable d r m f).const_mul ((2 : ℝ)^m)
  have hc : Continuous (fun ξ : NativeE d => (1 + ‖ξ‖^2)^m * ‖f ξ‖^2) := by
    fun_prop
  apply hg.mono' hc.aestronglyMeasurable
  filter_upwards [] with ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_right (coordinateJetWeight_lower d m ξ)
    (sq_nonneg ‖f ξ‖)
  nlinarith

/-- The literal Bessel weight energy on the Fourier transform of the
original real Schwartz coefficient field. No weak completion is assumed. -/
def besselCoreNormSq (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) : ℝ :=
  ∫ ξ, (1 + ‖ξ‖^2)^m *
    ‖FourierTransform.fourier (complexifySchwartz d r f) ξ‖^2

theorem realCoreJetNormSq_le_bessel (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    realCoreJetNormSq d r m f ≤ fourierJetScale^m * besselCoreNormSq d r m f := by
  let g := FourierTransform.fourier (complexifySchwartz d r f)
  have hP := coordinateWeightEnergy_integrable d r m g
  have hB := besselEnergy_integrable d r m g
  rw [realCoreJetNormSq_integral]
  change (∫ ξ, coordinateJetWeight d m ξ * ‖g ξ‖^2) ≤
    fourierJetScale^m * (∫ ξ, (1 + ‖ξ‖^2)^m * ‖g ξ‖^2)
  calc
    _ ≤ ∫ ξ, fourierJetScale^m * ((1 + ‖ξ‖^2)^m * ‖g ξ‖^2) := by
      apply integral_mono hP (hB.const_mul _)
      intro ξ
      have h := mul_le_mul_of_nonneg_right (coordinateJetWeight_upper d m ξ)
        (sq_nonneg ‖g ξ‖)
      nlinarith
    _ = _ := integral_const_mul _ _

theorem besselCoreNormSq_le_realJet (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    besselCoreNormSq d r m f ≤ (2 : ℝ)^m * realCoreJetNormSq d r m f := by
  let g := FourierTransform.fourier (complexifySchwartz d r f)
  have hP := coordinateWeightEnergy_integrable d r m g
  have hB := besselEnergy_integrable d r m g
  rw [realCoreJetNormSq_integral]
  change (∫ ξ, (1 + ‖ξ‖^2)^m * ‖g ξ‖^2) ≤
    (2 : ℝ)^m * (∫ ξ, coordinateJetWeight d m ξ * ‖g ξ‖^2)
  calc
    _ ≤ ∫ ξ, (2 : ℝ)^m * (coordinateJetWeight d m ξ * ‖g ξ‖^2) := by
      apply integral_mono hB (hP.const_mul _)
      intro ξ
      have h := mul_le_mul_of_nonneg_right (coordinateJetWeight_lower d m ξ)
        (sq_nonneg ‖g ξ‖)
      nlinarith
    _ = _ := integral_const_mul _ _

theorem actual_finite_core_constants (d r m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ f : SchwartzMap (NativeE d) (NativeE r),
        besselCoreNormSq d r m f ≤ c * realCoreJetNormSq d r m f ∧
        realCoreJetNormSq d r m f ≤ C * besselCoreNormSq d r m f := by
  refine ⟨(2 : ℝ)^m, fourierJetScale^m, by positivity, ?_, ?_⟩
  · have hs := fourierJetScale_one_le
    positivity
  · intro f
    exact ⟨besselCoreNormSq_le_realJet d r m f, realCoreJetNormSq_le_bessel d r m f⟩

end NativeIntegerFourierJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.besselEnergy_integrable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.realCoreJetNormSq_le_bessel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.actual_finite_core_constants
