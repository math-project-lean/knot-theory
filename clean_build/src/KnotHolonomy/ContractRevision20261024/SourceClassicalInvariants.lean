import KnotHolonomy.ContractRevision20261024.SourcePairingTranspose

/-!
Alexander determinant of the independently constructed actual positive SOURCE
Gauss matrix. Its equality to the unchanged raw determinant is derived from the
proved geometric transpose theorem. No determinant or signature is installed
as a definition of the physical Gauss entries.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261024.SourceClassicalInvariants
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Dots.Interface
open SourcePairingTranspose



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceClassicalInvariants.LAST.txt" "SourceClassicalInvariants_START_NOT_PASS")
  Lean.logInfo "SourceClassicalInvariants_START_NOT_PASS"

def actualSourceAlexanderValue (m : ℕ) (hm : 0 < m) (z : ℂ) : ℂ :=
  Matrix.det (fun i j : Fin 2 => (actualSourceGaussMatrixZ m hm i j : ℂ) -
    z * (actualSourceGaussMatrixZ m hm j i : ℂ))

/-- Same z and exact determinant; no free normalizing unit is inserted. -/
theorem actualSourceAlexanderValue_eq_raw (hraw : ActualPairingRealizationGoal)
    (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m) (z : ℂ) :
    actualSourceAlexanderValue m hm z = actualSurfaceAlexanderValue m hm z := by
  unfold actualSourceAlexanderValue
  rw [actualSourceGaussMatrixZ_eq_transpose hraw m hm hm2]
  exact Matrix.det_transpose _



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceClassicalInvariants.LAST.txt" "SourceClassicalInvariants_WRITTEN_POLYNOMIAL_RECEIVER_BEGIN_NOT_PASS")
  Lean.logInfo "SourceClassicalInvariants_WRITTEN_POLYNOMIAL_RECEIVER_BEGIN_NOT_PASS"

theorem actualSourceAlexanderValue_eq_written
    (hPairing : ActualPairingRealizationGoal) (hGauss : ActualGaussFourGoal)
    (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m) (z : ℂ) :
    actualSourceAlexanderValue m hm z = writtenAlexanderValue m z := by
  rw [actualSourceAlexanderValue_eq_raw hPairing m hm hm2]
  obtain ⟨h00, h01, h10, h11⟩ := hGauss m hm hm2
  simp [actualSurfaceAlexanderValue, writtenAlexanderValue, Matrix.det_fin_two,
    h00, h01, h10, h11]
  ring

/-- Exact reuse of any proved raw nonvanishing output on its original domain. -/
theorem actualSourceAlexanderValue_ne_zero_of_raw
    (hPairing : ActualPairingRealizationGoal)
    (hNonzero : ActualSurfaceAlexanderNonvanishingGoal)
    (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m)
    (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    actualSourceAlexanderValue m hm (spectralUnit (x : ℝ)) ≠ 0 := by
  rw [actualSourceAlexanderValue_eq_raw hPairing m hm hm2]
  exact hNonzero m hm hm2 x hx



/- Private current-context typed Data and whole-RHS readback only.
   Public original Prop contracts and Data values remain unchanged.
   Prop-valued definitions below are not proofs of their defined goals. -/

private def data_actualSourceAlexanderValue_type :
    ∀ (m : ℕ) (hm : 0 < m) (z : ℂ),
    ℂ :=
  @actualSourceAlexanderValue

private theorem data_actualSourceAlexanderValue_value :
    data_actualSourceAlexanderValue_type =
      (fun (m : ℕ) (hm : 0 < m) (z : ℂ) =>
        Matrix.det (fun i j : Fin 2 => (actualSourceGaussMatrixZ m hm i j : ℂ) -
            z * (actualSourceGaussMatrixZ m hm j i : ℂ))) := rfl


/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceClassicalInvariants.LAST.txt" "SourceClassicalInvariants_DATA_READBACKS_DONE_NOT_PASS")
  Lean.logInfo "SourceClassicalInvariants_DATA_READBACKS_DONE_NOT_PASS"



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceClassicalInvariants.LAST.txt" "SourceClassicalInvariants_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "SourceClassicalInvariants_SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ContractRevision20261024.SourceClassicalInvariants
