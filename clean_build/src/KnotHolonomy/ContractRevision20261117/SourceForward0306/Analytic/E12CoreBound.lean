import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12FiniteEnergySum
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

/-- Actual finite coordinate jet energy, not an original weak-space carrier. -/
def finiteGraphEnergy (d r m : ℕ) (f : NativeE d → NativeE r) : ℝ :=
  ∫ x, totalTensorJetEnergy d r m f x

theorem matrixProduct_tensorEnergy_integrable (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ m f) (n : ℕ) (hn : n ≤ m) :
    Integrable (tensorJetEnergy d s n (fun y => P y (f y))) volume := by
  have hm := matrixProduct_jet_memLp d r s m K hK P hPK hP f hf n hn
  have hc := (tensorCoefficientCLM d s n).comp_memLp' hm
  have hi := hc.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  change Integrable (fun x => tensorCoordinateEnergy d s n
    (iteratedFDeriv ℝ n (fun y => P y (f y)) x)) volume
  simpa only [Function.comp_apply, tensorCoefficient_norm_sq] using hi

theorem matrixProduct_totalEnergy_integrable (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ m f) :
    Integrable (totalTensorJetEnergy d s m (fun y => P y (f y))) volume := by
  exact integrable_finset_sum _ (fun n hn =>
    matrixProduct_tensorEnergy_integrable d r s m K hK P hPK hP f hf n
      (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))

theorem realSchwartz_totalEnergy_integrable (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    Integrable (totalTensorJetEnergy d r m (fun x => f x)) volume := by
  exact integrable_finset_sum _ (fun n hn => realSchwartz_tensorEnergy_integrable d r n f)

theorem finiteGraphEnergy_realCore (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    finiteGraphEnergy d r m (fun x => f x) = realCoreJetNormSq d r m f := by
  unfold finiteGraphEnergy totalTensorJetEnergy tensorJetEnergy
  rw [integral_finset_sum]
  · exact (realCoreJetNormSq_tensorIntegral d r m f).symm
  · intro n hn
    exact realSchwartz_tensorEnergy_integrable d r n f

/-- Bounded multiplication on the actual real Schwartz core with actual
finite-jet output. Constants are produced from only coefficient jets <=m.
No extension to the original weak Sobolev space is assumed or asserted. -/
theorem compactMatrix_realCoreBound (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : SchwartzMap (NativeE d) (NativeE r),
      finiteGraphEnergy d s m (fun y => P y (f y)) ≤ B * realCoreJetNormSq d r m f := by
  obtain ⟨C,hC,hbound⟩ := compactMatrix_totalEnergy d r s m K hK P hPK hP
  refine ⟨matrixCoreEnergyConstant d r s m C,
    matrixCoreEnergyConstant_positive d r s m C, ?_⟩
  intro f
  have hfinfty : ContDiff ℝ ∞ (fun x => f x) := by fun_prop
  have hf : ContDiff ℝ m (fun x => f x) := hfinfty.of_le (by simp)
  have hprod := matrixProduct_totalEnergy_integrable d r s m K hK P hPK hP _ hf
  have hsrc := realSchwartz_totalEnergy_integrable d r m f
  calc
    finiteGraphEnergy d s m (fun y => P y (f y)) ≤
        ∫ x, matrixCoreEnergyConstant d r s m C * totalTensorJetEnergy d r m
          (fun y => f y) x :=
      integral_mono hprod (hsrc.const_mul _) (hbound _ hf)
    _ = matrixCoreEnergyConstant d r s m C * finiteGraphEnergy d r m (fun y => f y) :=
      integral_const_mul _ _
    _ = _ := by rw [finiteGraphEnergy_realCore]

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixProduct_totalEnergy_integrable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.finiteGraphEnergy_realCore
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.compactMatrix_realCoreBound
