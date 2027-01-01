import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E10Symbols
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators ENNReal
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeIntegerFourierJets
open NativeEuclideanL2 NativeFiniteFourier

theorem schwartzEnergy_integrable (d r : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    Integrable (fun ξ => ‖f ξ‖^2) volume := by
  exact (f.memLp 2 volume).integrable_norm_pow (by norm_num)

theorem schwartz_norm_toLp_sq (d r : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    ‖f.toLp 2 volume‖^2 = ∫ ξ, ‖f ξ‖^2 := by
  have he : ‖f.toLp 2 volume‖ = Real.sqrt (∫ ξ, ‖f ξ‖^2) := by
    rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
    norm_num [Real.sqrt_eq_rpow]
  rw [he, Real.sq_sqrt (integral_nonneg (fun ξ => sq_nonneg ‖f ξ‖))]

def coordinateJetEnergy (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) (ξ : NativeE d) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Fin d,
    ‖orderedFourierMultiplier d r (coordinateDirections d n a) f ξ‖^2

theorem coordinateJetEnergy_integrable (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    Integrable (coordinateJetEnergy d r m f) volume := by
  exact integrable_finset_sum _ (fun n hn =>
    integrable_finset_sum _ (fun a ha =>
      schwartzEnergy_integrable d r
        (orderedFourierMultiplier d r (coordinateDirections d n a) f)))

theorem coordinateWeightEnergy_integrable (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    Integrable (fun ξ => coordinateJetWeight d m ξ * ‖f ξ‖^2) volume := by
  have he : coordinateJetEnergy d r m f =
      (fun ξ => coordinateJetWeight d m ξ * ‖f ξ‖^2) := by
    funext ξ
    exact allCoordinateMultiplier_sum_norm_sq d r m f ξ
  rw [← he]
  exact coordinateJetEnergy_integrable d r m f

theorem coordinateJetEnergy_integral (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) :
    (∫ ξ, coordinateJetEnergy d r m f ξ) =
      ∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Fin d,
        ‖(orderedFourierMultiplier d r (coordinateDirections d n a) f).toLp 2 volume‖^2 := by
  unfold coordinateJetEnergy
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro a ha
      exact (schwartz_norm_toLp_sq d r _).symm
    · intro a ha
      exact schwartzEnergy_integrable d r _
  · intro n hn
    exact integrable_finset_sum _ (fun a ha => schwartzEnergy_integrable d r _)

/-- Actual real-core graph norm equals the integral of the produced
frequency polynomial times the same finite coefficient Fourier norm. -/
theorem realCoreJetNormSq_integral (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    realCoreJetNormSq d r m f =
      ∫ ξ, coordinateJetWeight d m ξ *
        ‖FourierTransform.fourier (complexifySchwartz d r f) ξ‖^2 := by
  rw [realCoreJetNormSq_eq_fourier]
  unfold fourierCoreJetNormSq
  rw [← coordinateJetEnergy_integral]
  apply integral_congr_ae
  filter_upwards [] with ξ
  exact allCoordinateMultiplier_sum_norm_sq d r m _ ξ

end NativeIntegerFourierJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.schwartz_norm_toLp_sq
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.coordinateWeightEnergy_integrable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.realCoreJetNormSq_integral
