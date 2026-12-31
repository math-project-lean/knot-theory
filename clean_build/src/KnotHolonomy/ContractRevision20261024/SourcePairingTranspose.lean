import KnotHolonomy.ContractRevision20261024.SourcePairingSlide
import KnotHolonomy.ContractRevision20261024.SourceOppositeSideSeparation

/-!
The SOURCE all-loop transpose theorem, with the actual geometric separation
proved internally upstream. The only realization premise is the UNCHANGED
original task03.03 raw all-loop realization already present in task03.06 Input.
No tube/separation, SOURCE degree, SOURCE pairing or signature result has become
a new task input.

The actual SOURCE four-entry matrix below is defined from the constructed
positive-time Gauss maps, not assigned the transposed raw values. Its equality
to the transpose is proved from the actual two-sided slide and actual H2 signs.
Its Hermitian inertia is consequently the actual SOURCE Gauss-form inertia.
External marked-knot identification and ASD/bulk/index comparison remain separate.
-/
noncomputable section
open CategoryTheory ContinuousMap Set
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261024.SourcePairingTranspose
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open IntegralSingularLoopClass IntegralHurewiczPhysicalBasis
open TargetLinkingGaussMap TargetSeifertPairing
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Dots.Interface
open SourcePairingContract SourcePairingSlide SourceOppositeSideSeparation



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePairingTranspose.LAST.txt" "SourcePairingTranspose_START_NOT_PASS")
  Lean.logInfo "SourcePairingTranspose_START_NOT_PASS"

/-- No additional geometric premise: the uniform radius is produced from the actual carrier. -/
theorem sourcePairingAt_of_raw (hraw : ActualPairingRealizationGoal)
    (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)
    (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    sourceCandidatePairing m hm (loopClassZ α) (loopClassZ β) =
      gaussCoordinate (actualSourcePositiveLoopGaussMap m hm α β ε hε) := by
  obtain ⟨δ, hδ, hSep⟩ := rawNormalOffset_uniform_opposite_separation m hm
  exact sourcePairingAt_of_raw_and_oppositeSide m hm hm2 hraw δ hδ hSep α β ε hε

/-- Full original loop and offset quantifiers; actual map existence is included. -/
theorem sourcePairingRealization_of_raw (hraw : ActualPairingRealizationGoal) :
    SourcePairingRealizationGoal := by
  intro m hm hm2 a b α β ε hε
  exact ⟨actualSourcePositiveLoopGaussMap m hm α β ε hε,
    actualSourcePositiveLoopGaussMap_spec m hm α β ε hε,
    sourcePairingAt_of_raw hraw m hm hm2 α β ε hε⟩



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePairingTranspose.LAST.txt" "SourcePairingTranspose_ACTUAL_MATRIX_BEGIN_NOT_PASS")
  Lean.logInfo "SourcePairingTranspose_ACTUAL_MATRIX_BEGIN_NOT_PASS"

/-- Actual positive SOURCE degrees on the same ordered physical core loops. -/
def actualSourceGaussMatrixZ (m : ℕ) (hm : 0 < m) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => gaussCoordinate (actualSourcePositiveLoopGaussMap m hm
    (carrierLoop m hm i) (carrierLoop m hm j)
    (positiveGaussSize m hm) (positiveGaussSize_mem m hm))

/-- The transpose is proved for an independently constructed actual Gauss matrix. -/
theorem actualSourceGaussMatrixZ_eq_transpose (hraw : ActualPairingRealizationGoal)
    (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m) :
    actualSourceGaussMatrixZ m hm = (actualGaussMatrixZ m hm).transpose := by
  ext i j
  change gaussCoordinate (actualSourcePositiveLoopGaussMap m hm
      (carrierLoop m hm i) (carrierLoop m hm j)
      (positiveGaussSize m hm) (positiveGaussSize_mem m hm)) = actualGaussMatrixZ m hm j i
  rw [← sourcePairingAt_of_raw hraw m hm hm2,
    ← targetCarrierIntegralBasis_loopClass, ← targetCarrierIntegralBasis_loopClass]
  fin_cases i <;> fin_cases j <;> simp [sourceCandidatePairing, Matrix.toBilin_apply]

def actualSourceLTMatrix (m : ℕ) (hm : 0 < m) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (1 - z) * (actualSourceGaussMatrixZ m hm i j : ℂ) +
    (1 - star z) * (actualSourceGaussMatrixZ m hm j i : ℂ)

theorem actualSourceLTMatrix_isHermitian (m : ℕ) (hm : 0 < m) (z : ℂ) :
    (actualSourceLTMatrix m hm z).IsHermitian := by
  change (actualSourceLTMatrix m hm z).conjTranspose = actualSourceLTMatrix m hm z
  ext i j
  simp [Matrix.conjTranspose_apply, actualSourceLTMatrix, add_comm]

def actualSourceLTSignature (m : ℕ) (hm : 0 < m) (z : ℂ) : ℤ :=
  let ev := (actualSourceLTMatrix_isHermitian m hm z).eigenvalues
  ((Finset.univ.filter (fun i => 0 < ev i)).card : ℤ) -
    ((Finset.univ.filter (fun i => ev i < 0)).card : ℤ)

theorem actualSourceLTMatrix_eq_candidate (hraw : ActualPairingRealizationGoal)
    (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m) (z : ℂ) :
    actualSourceLTMatrix m hm z = sourceCandidateLTMatrix m hm z := by
  unfold actualSourceLTMatrix sourceCandidateLTMatrix
  rw [actualSourceGaussMatrixZ_eq_transpose hraw m hm hm2]
  rfl

private theorem signature_congr {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (heq : A = B) :
    SeifertMatrixAlgebra.signature hA = SeifertMatrixAlgebra.signature hB := by
  cases heq
  rfl

/-- Equality of the actual Hermitian inertia, not equality of arbitrary ordered eigenvalue lists. -/
theorem actualSourceLTSignature_eq_candidate (hraw : ActualPairingRealizationGoal)
    (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m) (z : ℂ) :
    actualSourceLTSignature m hm z = sourceCandidateLTSignature m hm z := by
  exact signature_congr (actualSourceLTMatrix_isHermitian m hm z)
    (sourceCandidateLTMatrix_isHermitian m hm z)
    (actualSourceLTMatrix_eq_candidate hraw m hm hm2 z)



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePairingTranspose.LAST.txt" "SourcePairingTranspose_FULL_REAL_LT_RECEIVER_BEGIN_NOT_PASS")
  Lean.logInfo "SourcePairingTranspose_FULL_REAL_LT_RECEIVER_BEGIN_NOT_PASS"

/-- Whole real (birth,upper], now for the matrix generated by actual SOURCE maps. -/
def ActualSourceFullRealLTGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    ∀ x : ParameterInterval m, birthFrequency (m : ℝ) < (x : ℝ) →
      actualSourceLTSignature m hm (spectralUnit (x : ℝ)) = -2

theorem actualSourceFullRealLT_of_rawSuppliers
    (hraw : ActualPairingRealizationGoal)
    (hLT : ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
      ∀ x : ParameterInterval m, birthFrequency (m : ℝ) < (x : ℝ) →
        actualSurfaceLTSignature m hm (spectralUnit (x : ℝ)) = -2) :
    ActualSourceFullRealLTGoal := by
  intro m hm hm2 x hx
  rw [actualSourceLTSignature_eq_candidate hraw m hm hm2]
  exact sourceCandidateLTSignature_eq_neg_two_of_raw m hm (spectralUnit (x : ℝ))
    (hLT m hm hm2 x hx)



/- Private current-context typed Data and whole-RHS readback only.
   Public original Prop contracts and Data values remain unchanged.
   Prop-valued definitions below are not proofs of their defined goals. -/

private def data_actualSourceGaussMatrixZ_type :
    ∀ (m : ℕ) (hm : 0 < m),
    Matrix (Fin 2) (Fin 2) ℤ :=
  @actualSourceGaussMatrixZ

private theorem data_actualSourceGaussMatrixZ_value :
    data_actualSourceGaussMatrixZ_type =
      (fun (m : ℕ) (hm : 0 < m) =>
        fun i j => gaussCoordinate (actualSourcePositiveLoopGaussMap m hm
            (carrierLoop m hm i) (carrierLoop m hm j)
            (positiveGaussSize m hm) (positiveGaussSize_mem m hm))) := rfl

private def data_actualSourceLTMatrix_type :
    ∀ (m : ℕ) (hm : 0 < m) (z : ℂ),
    Matrix (Fin 2) (Fin 2) ℂ :=
  @actualSourceLTMatrix

private theorem data_actualSourceLTMatrix_value :
    data_actualSourceLTMatrix_type =
      (fun (m : ℕ) (hm : 0 < m) (z : ℂ) =>
        fun i j => (1 - z) * (actualSourceGaussMatrixZ m hm i j : ℂ) +
            (1 - star z) * (actualSourceGaussMatrixZ m hm j i : ℂ)) := rfl

private def data_actualSourceLTSignature_type :
    ∀ (m : ℕ) (hm : 0 < m) (z : ℂ),
    ℤ :=
  @actualSourceLTSignature

private theorem data_actualSourceLTSignature_value :
    data_actualSourceLTSignature_type =
      (fun (m : ℕ) (hm : 0 < m) (z : ℂ) =>
        let ev := (actualSourceLTMatrix_isHermitian m hm z).eigenvalues
        ((Finset.univ.filter (fun i => 0 < ev i)).card : ℤ) -
          ((Finset.univ.filter (fun i => ev i < 0)).card : ℤ)) := rfl

private def data_ActualSourceFullRealLTGoal_type :
    Prop :=
  @ActualSourceFullRealLTGoal

private theorem data_ActualSourceFullRealLTGoal_value :
    data_ActualSourceFullRealLTGoal_type =
      (∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
          ∀ x : ParameterInterval m, birthFrequency (m : ℝ) < (x : ℝ) →
            actualSourceLTSignature m hm (spectralUnit (x : ℝ)) = -2) := rfl


/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePairingTranspose.LAST.txt" "SourcePairingTranspose_DATA_READBACKS_DONE_NOT_PASS")
  Lean.logInfo "SourcePairingTranspose_DATA_READBACKS_DONE_NOT_PASS"



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePairingTranspose.LAST.txt" "SourcePairingTranspose_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "SourcePairingTranspose_SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ContractRevision20261024.SourcePairingTranspose
