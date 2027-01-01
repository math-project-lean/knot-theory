import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03NativeCore

/-! Actual E03 smoothing of full-chart native compact-stage coefficients.
The convergence is in the original finite graph norm. Applying the original
E12 matrix operator gives convergence of every classical derivative through
any fixed smooth compactly supported coefficient matrix. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalCoefficientSmoothing
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers

/-- The actual compact smooth function in the original finite graph core. -/
def compactGraphCore (d r m : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) : SchwartzGraphCore d r m :=
  hK.toSchwartzMap hf

@[simp] theorem compactGraphCore_readout (d r m : ℕ)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) :
    (schwartzReadout d r m (compactGraphCore d r m f hf hK) : NativeE d → NativeE r) = f := rfl

/-- The adopted compact weak-jet producer and the actual Schwartz graph
producer agree; zeroth-slot faithfulness determines all derivative slots. -/
theorem finiteCompactWeakJet_eq_graph (d r m : ℕ)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) :
    finiteCompactWeakJet d r m f (hf.of_le (by exact_mod_cast le_top)) hK =
      graphCoreWeakJet d r m (compactGraphCore d r m f hf hK) := by
  apply weakJet_zeroSlot_injective d r m
  dsimp only
  rw [graphCoreWeakJet_zero]
  simp only [finiteCompactWeakJet, zeroJetIndex, finiteWeakCoefficient,
    iteratedFDeriv_zero_apply]
  rfl

/-- The literal adopted E03 inverse returns the class of the same compact
function, rather than a separately supplied target element. -/
theorem finiteCompact_completion (d r m : ℕ)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) :
    weakJetToGraphCompletion d r m
      (finiteCompactWeakJet d r m f (hf.of_le (by exact_mod_cast le_top)) hK) =
      (compactGraphCore d r m f hf hK : SchwartzGraphCompletion d r m) := by
  rw [finiteCompactWeakJet_eq_graph, ← completedWeakJet_core,
    weakJetToGraphCompletion_inverse]

/-- E03's actual mollified, diagonally cut off sequence. -/
def compactDiagonal (d r m : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) (j : ℕ) :
    SchwartzGraphCore d r m :=
  weakJetDiagonalCore d r m
    (finiteCompactWeakJet d r m f (hf.of_le (by exact_mod_cast le_top)) hK) j

theorem compactDiagonal_tendsto (d r m : ℕ)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) :
    Tendsto (fun j => (compactDiagonal d r m f hf hK j : SchwartzGraphCompletion d r m))
      atTop (𝓝 (compactGraphCore d r m f hf hK : SchwartzGraphCompletion d r m)) := by
  have h := weakJetDiagonal_core_tendsto d r m
    (finiteCompactWeakJet d r m f (hf.of_le (by exact_mod_cast le_top)) hK)
  rw [finiteCompact_completion] at h
  exact h

/-- All finite classical derivatives converge after a variable compact
coefficient matrix, with the very same E03 sequence for every derivative. -/
theorem compactDiagonal_matrix_tendsto (d r s m : ℕ)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f) (hfK : HasCompactSupport f)
    (K : Set (NativeE d)) (hK : IsCompact K)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ (m : ℕ∞) P) :
    Tendsto
      (fun j => completedMatrixCLM d r s m K hK P hPK hP
        (compactDiagonal d r m f hf hfK j : SchwartzGraphCompletion d r m))
      atTop
      (𝓝 (completedMatrixCLM d r s m K hK P hPK hP
        (compactGraphCore d r m f hf hfK : SchwartzGraphCompletion d r m))) :=
  (completedMatrixCLM d r s m K hK P hPK hP).continuous.tendsto _ |>.comp
    (compactDiagonal_tendsto d r m f hf hfK)

theorem compactDiagonal_matrix_slot_tendsto (d r s m : ℕ)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f) (hfK : HasCompactSupport f)
    (K : Set (NativeE d)) (hK : IsCompact K)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ (m : ℕ∞) P) (n : Fin (m + 1)) :
    Tendsto
      (fun j => completedMatrixCLM d r s m K hK P hPK hP
        (compactDiagonal d r m f hf hfK j : SchwartzGraphCompletion d r m) n)
      atTop
      (𝓝 (completedMatrixCLM d r s m K hK P hPK hP
        (compactGraphCore d r m f hf hfK : SchwartzGraphCompletion d r m) n)) :=
  (continuous_apply n).tendsto _ |>.comp
    (compactDiagonal_matrix_tendsto d r s m f hf hfK K hK P hPK hP)

/-- The limiting coefficient is the classical derivative of the original
matrix times the original actual coefficient. -/
theorem compactGraphCore_matrix_ae (d r s m : ℕ)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f) (hfK : HasCompactSupport f)
    (K : Set (NativeE d)) (hK : IsCompact K)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ (m : ℕ∞) P) (n : Fin (m + 1)) :
    (fun x => (completedMatrixCLM d r s m K hK P hPK hP
        (compactGraphCore d r m f hf hfK : SchwartzGraphCompletion d r m) n :
          NativeE d → TensorCoefficientHilbert d s n) x) =ᵐ[volume]
      fun x => tensorCoefficientCLM d s n
        (iteratedFDeriv ℝ n (fun y => P y (f y)) x) := by
  exact completedMatrixCLM_core_ae d r s m K hK P hPK hP
    (compactGraphCore d r m f hf hfK) n

/-- Each approximating coefficient is also the actual classical derivative,
not merely an abstract slot assigned to the approximant. -/
theorem compactDiagonal_matrix_ae (d r s m : ℕ)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f) (hfK : HasCompactSupport f)
    (K : Set (NativeE d)) (hK : IsCompact K)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ (m : ℕ∞) P) (n : Fin (m + 1)) (j : ℕ) :
    (fun x => (completedMatrixCLM d r s m K hK P hPK hP
        (compactDiagonal d r m f hf hfK j : SchwartzGraphCompletion d r m) n :
          NativeE d → TensorCoefficientHilbert d s n) x) =ᵐ[volume]
      fun x => tensorCoefficientCLM d s n
        (iteratedFDeriv ℝ n (fun y => P y
          (schwartzReadout d r m (compactDiagonal d r m f hf hfK j) y)) x) := by
  exact completedMatrixCLM_core_ae d r s m K hK P hPK hP
    (compactDiagonal d r m f hf hfK j) n

section NativeStage
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
  (R : NativeOrderedTensorData A V B q) (i : A.Chart) (w : Fin q → A.Model)
  (c : ℝ) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R.toNativeLinearTransport i K)
open NativeChartWeakJets

/-- The compact-stage source is exactly the original native colour coefficient. -/
def nativeCoefficientDiagonal (j : ℕ) : SchwartzGraphCore A.dimension 3 m :=
  compactDiagonal A.dimension 3 m (coefficientField R i w c K hK hKU a)
    (coefficientField_smooth R i w c K hK hKU a)
    (coefficientField_compact R i w c K hK hKU a) j

theorem nativeCoefficientDiagonal_original (j : ℕ) :
    nativeCoefficientDiagonal R i w c K hK hKU m a j =
      weakJetDiagonalCore A.dimension 3 m (coefficientWeakJet R i w c K hK hKU m a) j := rfl

theorem nativeCoefficientGraphCompletion_exact :
    coefficientGraphCompletion R i w c K hK hKU m a =
      (compactGraphCore A.dimension 3 m (coefficientField R i w c K hK hKU a)
        (coefficientField_smooth R i w c K hK hKU a)
        (coefficientField_compact R i w c K hK hKU a) :
          SchwartzGraphCompletion A.dimension 3 m) :=
  finiteCompact_completion A.dimension 3 m _ _ _

theorem nativeCoefficientDiagonal_matrix_tendsto
    (out : ℕ) (C : Set A.Model) (hC : IsCompact C)
    (P : A.Model → NativeE 3 →L[ℝ] NativeE out)
    (hPC : tsupport P ⊆ C) (hP : ContDiff ℝ (m : ℕ∞) P) :
    Tendsto
      (fun j => completedMatrixCLM A.dimension 3 out m C hC P hPC hP
        (nativeCoefficientDiagonal R i w c K hK hKU m a j :
          SchwartzGraphCompletion A.dimension 3 m))
      atTop
      (𝓝 (completedMatrixCLM A.dimension 3 out m C hC P hPC hP
        (coefficientGraphCompletion R i w c K hK hKU m a))) := by
  rw [nativeCoefficientGraphCompletion_exact]
  exact compactDiagonal_matrix_tendsto A.dimension 3 out m _ _ _ C hC P hPC hP

/-- The limit reads back to the exact physical native colour contraction
from the adopted core, including points on a normal-chart axis. -/
theorem nativeCoefficient_matrix_limit_ae
    (out : ℕ) (C : Set A.Model) (hC : IsCompact C)
    (P : A.Model → NativeE 3 →L[ℝ] NativeE out)
    (hPC : tsupport P ⊆ C) (hP : ContDiff ℝ (m : ℕ∞) P) (n : Fin (m + 1)) :
    (fun x => (completedMatrixCLM A.dimension 3 out m C hC P hPC hP
        (coefficientGraphCompletion R i w c K hK hKU m a) n :
          A.Model → TensorCoefficientHilbert A.dimension out n) x) =ᵐ[volume]
      fun x => tensorCoefficientCLM A.dimension out n
        (iteratedFDeriv ℝ n (fun y => P y
          (c • NativeCompactTestStages.nativeColourReadout B i w (a.val.val i y))) x) := by
  rw [nativeCoefficientGraphCompletion_exact]
  simpa only [coefficientField_value] using
    compactGraphCore_matrix_ae A.dimension 3 out m
      (coefficientField R i w c K hK hKU a)
      (coefficientField_smooth R i w c K hK hKU a)
      (coefficientField_compact R i w c K hK hKU a) C hC P hPC hP n
end NativeStage

#print axioms finiteCompactWeakJet_eq_graph
#print axioms compactDiagonal_matrix_slot_tendsto
#print axioms nativeCoefficientDiagonal_matrix_tendsto
#print axioms nativeCoefficient_matrix_limit_ae
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalCoefficientSmoothing
