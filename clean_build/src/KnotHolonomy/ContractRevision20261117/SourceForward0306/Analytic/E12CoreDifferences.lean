import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12CoreBound
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

theorem compactMatrix_realCoreDifferenceBound (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P) :
    ∃ B : ℝ, 0 < B ∧ ∀ f g : SchwartzMap (NativeE d) (NativeE r),
      finiteGraphEnergy d s m (fun y => P y (f y) - P y (g y)) ≤
        B * realCoreJetNormSq d r m (f - g) := by
  obtain ⟨B,hB,hbound⟩ := compactMatrix_realCoreBound d r s m K hK P hPK hP
  refine ⟨B,hB,?_⟩
  intro f g
  simpa only [SchwartzMap.sub_apply, map_sub] using hbound (f-g)

theorem finiteGraphEnergy_nonneg (d r m : ℕ) (f : NativeE d → NativeE r) :
    0 ≤ finiteGraphEnergy d r m f := by
  apply MeasureTheory.integral_nonneg
  intro x
  unfold totalTensorJetEnergy tensorJetEnergy tensorCoordinateEnergy
  exact Finset.sum_nonneg (fun n hn => Finset.sum_nonneg (fun a ha => sq_nonneg _))

/-- Actual graph-energy zero sequences are preserved by the same physical
pointwise matrix product on the real core. No weak-space identification. -/
theorem compactMatrix_coreZeroLimit (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P)
    (f g : ℕ → SchwartzMap (NativeE d) (NativeE r))
    (hfg : Filter.Tendsto (fun k => realCoreJetNormSq d r m (f k - g k))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => finiteGraphEnergy d s m
      (fun y => P y (f k y) - P y (g k y))) Filter.atTop (𝓝 0) := by
  obtain ⟨B,hB,hbound⟩ := compactMatrix_realCoreDifferenceBound d r s m K hK P hPK hP
  have hup := hfg.const_mul B
  simp only [mul_zero] at hup
  exact squeeze_zero (fun k => finiteGraphEnergy_nonneg _ _ _ _)
    (fun k => hbound (f k) (g k)) hup

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.compactMatrix_realCoreDifferenceBound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.compactMatrix_coreZeroLimit
