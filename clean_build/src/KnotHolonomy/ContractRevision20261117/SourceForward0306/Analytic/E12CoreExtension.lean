import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12JetNorm
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

/-- SAME real Schwartz functions, equipped with the actual finite-jet L2
insertion seminorm instead of their original Frechet topology. -/
def SchwartzGraphCore (d r m : ℕ) := SchwartzMap (NativeE d) (NativeE r)
instance (d r m : ℕ) : AddCommGroup (SchwartzGraphCore d r m) :=
  inferInstanceAs (AddCommGroup (SchwartzMap (NativeE d) (NativeE r)))
instance (d r m : ℕ) : Module ℝ (SchwartzGraphCore d r m) :=
  inferInstanceAs (Module ℝ (SchwartzMap (NativeE d) (NativeE r)))
def schwartzReadout (d r m : ℕ) : SchwartzGraphCore d r m →ₗ[ℝ]
    SchwartzMap (NativeE d) (NativeE r) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (d r m : ℕ) : SeminormedAddCommGroup (SchwartzGraphCore d r m) :=
  SeminormedAddCommGroup.induced _ _ ((schwartzJetLinear d r m).comp (schwartzReadout d r m))
instance (d r m : ℕ) : NormedSpace ℝ (SchwartzGraphCore d r m) :=
  NormedSpace.induced ℝ _ _ ((schwartzJetLinear d r m).comp (schwartzReadout d r m))

instance (d r m : ℕ) : UniformContinuousConstSMul ℝ (SchwartzGraphCore d r m) where
  uniformContinuous_const_smul c :=
    (c • ContinuousLinearMap.id ℝ (SchwartzGraphCore d r m)).uniformContinuous

theorem schwartzGraphCore_norm (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    ‖f‖ = ‖schwartzJetLinear d r m (schwartzReadout d r m f)‖ := rfl

theorem schwartzGraphCore_energy_comparison (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    ‖f‖^2 ≤ realCoreJetNormSq d r m (schwartzReadout d r m f) ∧
      realCoreJetNormSq d r m (schwartzReadout d r m f) ≤ (m+1 : ℕ) * ‖f‖^2 := by
  rw [schwartzGraphCore_norm, ← schwartzJet_sum_norm_sq]
  exact ⟨matrixJetTarget_norm_sq_le_sum d r m _, matrixJetTarget_sum_le_norm_sq d r m _⟩

/-- Separated completion of the actual finite jet core, not an asserted
identification with the original native weak Sobolev carrier. -/
abbrev SchwartzGraphCompletion (d r m : ℕ) := UniformSpace.Completion (SchwartzGraphCore d r m)

instance (d r m : ℕ) : CompleteSpace (SchwartzGraphCompletion d r m) := inferInstance

theorem schwartzGraphCompletion_dense (d r m : ℕ) :
    DenseRange (fun f : SchwartzGraphCore d r m => (f : SchwartzGraphCompletion d r m)) :=
  UniformSpace.Completion.denseRange_coe

variable (d r s m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P)

/-- Actual bounded pointwise matrix multiplication on the finite-jet core. -/
def matrixGraphCoreCLM : SchwartzGraphCore d r m →L[ℝ] MatrixJetTarget d s m := by
  let L : SchwartzGraphCore d r m →ₗ[ℝ] MatrixJetTarget d s m :=
    (matrixCoreJetLinear d r s m K hK P hPK hP).comp (schwartzReadout d r m)
  let h := matrixCoreJet_norm_bound d r s m K hK P hPK hP
  exact L.mkContinuous (Classical.choose h) (fun f => (Classical.choose_spec h).2 (schwartzReadout d r m f))

theorem matrixGraphCoreCLM_apply (f : SchwartzGraphCore d r m) :
    matrixGraphCoreCLM d r s m K hK P hPK hP f =
      matrixCoreJetLinear d r s m K hK P hPK hP (schwartzReadout d r m f) := by
  rfl

/-- Continuous linear extension to the constructed separated core completion,
with actual rank-wise L2 target. No native weak-space readback is assumed. -/
def completedMatrixCLM : SchwartzGraphCompletion d r m →L[ℝ] MatrixJetTarget d s m :=
  (matrixGraphCoreCLM d r s m K hK P hPK hP).fromCompletion

theorem completedMatrixCLM_coe (f : SchwartzGraphCore d r m) :
    completedMatrixCLM d r s m K hK P hPK hP (f : SchwartzGraphCompletion d r m) =
      matrixCoreJetLinear d r s m K hK P hPK hP (schwartzReadout d r m f) := by
  rw [completedMatrixCLM, ContinuousLinearMap.fromCompletion_apply_coe, matrixGraphCoreCLM_apply]

theorem completedMatrixCLM_core_ae (f : SchwartzGraphCore d r m) (n : Fin (m+1)) :
    (fun x => completedMatrixCLM d r s m K hK P hPK hP
      (f : SchwartzGraphCompletion d r m) n x) =ᵐ[volume]
      matrixProductCoefficient d r s n.val P (schwartzReadout d r m f) := by
  rw [completedMatrixCLM_coe]
  exact matrixProductJetTarget_ae d r s m K hK P hPK hP (schwartzReadout d r m f)
    (schwartz_order_smooth d r m (schwartzReadout d r m f)) n

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixGraphCoreCLM
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.completedMatrixCLM_coe
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.completedMatrixCLM_core_ae
