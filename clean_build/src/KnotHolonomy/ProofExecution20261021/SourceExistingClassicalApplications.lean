import KnotHolonomy.ContractRevision20261024.SourceClassicalInvariants
import KnotHolonomy.ProofExecution20261018.Task0302ActualGaussFourValue
import KnotHolonomy.ProofExecution20261020.Task0303FinalPairing
import KnotHolonomy.ProofExecution20261020.Task0305AlexanderNonvanishing
import KnotHolonomy.ProofExecution20261021.Task0304FullOriginalContract
import KnotHolonomy.ProofContracts20261013.GeometryUpper
import KnotHolonomy.ProofContracts20261013.GeometryBase
import KnotHolonomy.Family.DoubleTwistUpperDisk
import KnotHolonomy.Family.DoubleTwistSeifertGenusUpper
import KnotHolonomy.Handoff20261011.TargetUpperGenus

/-!
기존 완료 결과를 실제 SOURCE에 대입하는 좁은 연결 초안이다.
Pro actualSourceGaussMatrixZ는 positive SOURCE maps에서 정의됐으며 이미 raw transpose다.
새 signature 가정·새 raw 계산·새03.06/ASD/원D0 증명은 없다.
Pro 부모의 정확한 local source/artifact 공급과 Root gate/register 전 Native 실행 금지.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
open scoped ENat
universe u

namespace KnotHolonomy.ProofExecution20261021.SourceExistingClassicalApplications
open KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Interface KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SurfaceGenus
open KnotHolonomy.Handoff20261011
open ClassicalGenusComparison
open KnotHolonomy.ProofContracts20261013
open Classical
open KnotHolonomy.ContractRevision20261024
open SourcePairingContract SourcePairingTranspose SourceClassicalInvariants

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceExistingClassicalApplications.LAST.txt" "SOURCE_EXISTING_CLASSICAL_APPLICATIONS_START")
  Lean.logInfo "SOURCE_EXISTING_CLASSICAL_APPLICATIONS_START"


/-- 실제 모든 SOURCE representative를 허용하는 기존 upper disk다. -/
theorem source_upper_disk (m : ℕ) :
    ∃ K : Representative, mk K = OrientedDoubleTwistEmbedding.actualKnot m ∧
      ∃ D : ImmersedDisk K, totalDoublePointCount D = m ∧ positiveDoublePointCount D ≤ m :=
  DoubleTwistUpperDisk.actual_upper_disk m

/-- 같은 실제 SOURCE knot, 임의 universe의 native genus-one 후보. -/
theorem source_genus_one_candidates (m : ℕ) (hm : 2 ≤ m) :
    SeifertGenusCandidate.{u} (OrientedDoubleTwistEmbedding.actualKnot m) 1 ∧
      SliceGenusCandidate.{u} (OrientedDoubleTwistEmbedding.actualKnot m) 1 := by
  have hm0 : 0 < m := by omega
  exact ⟨DoubleTwistSeifertGenusUpper.actual_seifert_genus_one_candidate_universe m hm0,
    DoubleTwistSeifertGenusUpper.actual_slice_genus_one_candidate_universe m hm0⟩

/-- 같은 actual SOURCE의 기존 geometric unknotting cost 상한. -/
theorem source_unknotting_upper (m : ℕ) :
    KnotHolonomy.Unknotting.unknottingCost (OrientedDoubleTwistEmbedding.actualKnot m) ≤ (m : ℕ∞) :=
  DoubleTwistUpperDisk.unknottingCost_le m

private theorem raw_pairing_realization : ActualPairingRealizationGoal :=
  KnotHolonomy.ProofExecution20261020.Task0303FinalPairing.actualSeifertPairing.2.1

/-- 새 separation/degree 전제 없이 원03.03 전체 실제 공급자를 대입한다. -/
theorem source_pairing_realization : SourcePairingRealizationGoal :=
  sourcePairingRealization_of_raw raw_pairing_realization

/-- 독립 구성된 positive SOURCE 행렬은 이미 raw의 전치다. -/
theorem source_matrix_eq_raw_transpose (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) :
    actualSourceGaussMatrixZ m hm = (actualGaussMatrixZ m hm).transpose :=
  actualSourceGaussMatrixZ_eq_transpose raw_pairing_realization m hm h2

/-- 원 수치 계산을 재실행하지 않고 SOURCE entries만 순서에 맞춰 소비한다. -/
theorem source_matrix_entries (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) :
    actualSourceGaussMatrixZ m hm 0 0 = -(m : ℤ) ∧
    actualSourceGaussMatrixZ m hm 0 1 = -1 ∧
    actualSourceGaussMatrixZ m hm 1 0 = 0 ∧
    actualSourceGaussMatrixZ m hm 1 1 = -(m : ℤ) := by
  rw [source_matrix_eq_raw_transpose m hm h2]
  obtain ⟨h00, h01, h10, h11⟩ :=
    KnotHolonomy.ProofExecution20261018.Task0302.ActualGaussFourValue.actualGaussFour_goal m hm h2
  exact ⟨h00, h10, h01, h11⟩

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceExistingClassicalApplications.LAST.txt" "SOURCE_RAW_TRANSPOSE_AND_ENTRIES_DONE")
  Lean.logInfo "SOURCE_RAW_TRANSPOSE_AND_ENTRIES_DONE"

/-- 양의 SOURCE Gauss form의 실제 symmetric matrix; 원하는 signature를 정의하지 않는다. -/
def sourceOrdinaryMatrix (m : ℕ) (hm : 0 < m) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (actualSourceGaussMatrixZ m hm i j : ℝ) +
    (actualSourceGaussMatrixZ m hm j i : ℝ)

def sourceOrdinaryForm (m : ℕ) (hm : 0 < m) : QuadraticForm ℝ (Fin 2 → ℝ) :=
  (sourceOrdinaryMatrix m hm).toQuadraticForm'

def sourceOrdinarySignature (m : ℕ) (hm : 0 < m) : ℤ :=
  (sigPos (sourceOrdinaryForm m hm) : ℤ) - (sigNeg (sourceOrdinaryForm m hm) : ℤ)

private def data_sourceOrdinaryMatrix_type :
    ∀ (m : ℕ) (hm : 0 < m), Matrix (Fin 2) (Fin 2) ℝ :=
  @sourceOrdinaryMatrix

private theorem data_sourceOrdinaryMatrix_value :
    @sourceOrdinaryMatrix =
      (fun (m : ℕ) (hm : 0 < m) (i j : Fin 2) =>
      (actualSourceGaussMatrixZ m hm i j : ℝ) +
        (actualSourceGaussMatrixZ m hm j i : ℝ)) := rfl

private def data_sourceOrdinaryForm_type :
    ∀ (m : ℕ) (hm : 0 < m), QuadraticForm ℝ (Fin 2 → ℝ) :=
  @sourceOrdinaryForm

private theorem data_sourceOrdinaryForm_value :
    @sourceOrdinaryForm =
      (fun (m : ℕ) (hm : 0 < m) =>
      (sourceOrdinaryMatrix m hm).toQuadraticForm') := rfl

private def data_sourceOrdinarySignature_type :
    ∀ (m : ℕ) (hm : 0 < m), ℤ :=
  @sourceOrdinarySignature

private theorem data_sourceOrdinarySignature_value :
    @sourceOrdinarySignature =
      (fun (m : ℕ) (hm : 0 < m) =>
      (sigPos (sourceOrdinaryForm m hm) : ℤ) - (sigNeg (sourceOrdinaryForm m hm) : ℤ)) := rfl

/-- Vsource=Vraw^T 이므로 sym(Vsource)=sym(Vraw), 추가 전치 없음. -/
theorem sourceOrdinaryMatrix_eq_raw (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) :
    sourceOrdinaryMatrix m hm = actualSurfaceOrdinaryMatrix m hm := by
  unfold sourceOrdinaryMatrix actualSurfaceOrdinaryMatrix
  rw [source_matrix_eq_raw_transpose m hm h2]
  ext i j
  exact add_comm _ _

theorem sourceOrdinaryForm_eq_raw (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) :
    sourceOrdinaryForm m hm = actualSurfaceOrdinaryForm m hm := by
  change (sourceOrdinaryMatrix m hm).toQuadraticForm' =
    (actualSurfaceOrdinaryMatrix m hm).toQuadraticForm'
  rw [sourceOrdinaryMatrix_eq_raw m hm h2]

theorem sourceOrdinarySignature_eq_raw (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) :
    sourceOrdinarySignature m hm = actualSurfaceOrdinarySignature m hm := by
  simp only [sourceOrdinarySignature, actualSurfaceOrdinarySignature,
    sourceOrdinaryForm_eq_raw m hm h2]

/-- 기존 실제 ordinary 계산을 적용한다. signature=-2를 입력으로 받지 않는다. -/
theorem sourceOrdinarySignature_neg_two (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) :
    sourceOrdinarySignature m hm = -2 := by
  rw [sourceOrdinarySignature_eq_raw m hm h2]
  exact KnotHolonomy.ProofExecution20261020.Task0304ActualOrdinarySignature.actualSurfaceOrdinarySignature_goal
    m hm h2

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceExistingClassicalApplications.LAST.txt" "SOURCE_ORDINARY_SIGNATURE_BRANCH_DONE")
  Lean.logInfo "SOURCE_ORDINARY_SIGNATURE_BRANCH_DONE"

private theorem legacy_input : Task0304.Input.{u} :=
  ⟨KnotHolonomy.ProofExecution20261018.Task0302.ActualGaussFourValue.actualGaussFour_goal,
    KnotHolonomy.ProofExecution20261020.Task0303FinalPairing.actualSeifertPairing,
    GeometryUpper.targetClassicalGenusUpper⟩

private theorem legacy_genus_equalities : TargetGenusEqualitiesGoal.{u} :=
  (KnotHolonomy.ProofExecution20261021.Task0304FullOriginalContract.full_original_contract
    legacy_input).2.2.2.2.2

/-- 원03.04의 모든 입력은 기존 증명으로 공급하고, 실제 reflection genus equality를 쓴다. -/
theorem source_genus_equalities (m : ℕ) (hm : 2 ≤ m) :
    classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
      classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) := by
  have hOld := legacy_genus_equalities.{u} m hm
  have hS : homologicalSeifertGenus.{u} (TargetConvention.targetKnot m) =
      homologicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) := by
    simpa only [TargetConvention.targetKnot_eq_Tran] using
      (TargetUpperGenus.intended_homologicalSeifertGenus_eq_source.{u} m hm)
  have hB : homologicalSliceGenus.{u} (TargetConvention.targetKnot m) =
      homologicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) := by
    simpa only [TargetConvention.targetKnot_eq_Tran] using
      (TargetUpperGenus.intended_homologicalSliceGenus_eq_source.{u} m hm)
  constructor
  · calc
      classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) =
          homologicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) :=
        (GeometryBase.genusComparison _).1
      _ = homologicalSeifertGenus.{u} (TargetConvention.targetKnot m) := hS.symm
      _ = classicalSeifertGenus.{u} (TargetConvention.targetKnot m) :=
        (GeometryBase.genusComparison _).1.symm
      _ = 1 := hOld.1
  · calc
      classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) =
          homologicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) :=
        (GeometryBase.genusComparison _).2
      _ = homologicalSliceGenus.{u} (TargetConvention.targetKnot m) := hB.symm
      _ = classicalSliceGenus.{u} (TargetConvention.targetKnot m) :=
        (GeometryBase.genusComparison _).2.symm
      _ = 1 := hOld.2

/-- 01.06의 classical upper 결론도 같은 실제 SOURCE에 명시한다. -/
theorem source_classical_genus_upper (m : ℕ) (hm : 2 ≤ m) :
    classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) ≤ (1 : ℕ∞) ∧
      classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) ≤ (1 : ℕ∞) :=
  ⟨(source_genus_equalities m hm).1.le, (source_genus_equalities m hm).2.le⟩

/-- 모든 원 broad slice witness, 같은 실제 SOURCE 및 임의 universe. -/
theorem source_all_slice_genus_lower (m : ℕ) (hm : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (OrientedDoubleTwistEmbedding.actualKnot m))
    (g : ℕ) (hg : HasClassicalGenus w.surface.core g) : 1 ≤ g := by
  have h : classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) ≤ (g : ℕ∞) := by
    unfold classicalSliceGenus
    exact iInf_le_of_le g (iInf_le_of_le ⟨w, hg⟩ le_rfl)
  rw [(source_genus_equalities m hm).2] at h
  exact ENat.natCast_le_natCast.mp h

theorem source_all_seifert_genus_lower (m : ℕ) (hm : 2 ≤ m)
    (w : ClassicalSeifertWitness.{u} (OrientedDoubleTwistEmbedding.actualKnot m))
    (g : ℕ) (hg : HasClassicalGenus w.surface.core g) : 1 ≤ g := by
  have h : classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) ≤ (g : ℕ∞) := by
    unfold classicalSeifertGenus
    exact iInf_le_of_le g (iInf_le_of_le ⟨w, hg⟩ le_rfl)
  rw [(source_genus_equalities m hm).1] at h
  exact ENat.natCast_le_natCast.mp h

theorem source_all_slice_signature_bound (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (OrientedDoubleTwistEmbedding.actualKnot m))
    (g : ℕ) (hg : HasClassicalGenus w.surface.core g) :
    |sourceOrdinarySignature m hm| ≤ 2 * (g : ℤ) := by
  have hlower := source_all_slice_genus_lower m h2 w g hg
  rw [sourceOrdinarySignature_neg_two m hm h2]
  norm_num
  omega

theorem source_all_seifert_signature_bound (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSeifertWitness.{u} (OrientedDoubleTwistEmbedding.actualKnot m))
    (g : ℕ) (hg : HasClassicalGenus w.surface.core g) :
    |sourceOrdinarySignature m hm| ≤ 2 * (g : ℤ) := by
  have hlower := source_all_seifert_genus_lower m h2 w g hg
  rw [sourceOrdinarySignature_neg_two m hm h2]
  norm_num
  omega

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceExistingClassicalApplications.LAST.txt" "SOURCE_GENUS_AND_SIGNATURE_BOUNDS_DONE")
  Lean.logInfo "SOURCE_GENUS_AND_SIGNATURE_BOUNDS_DONE"

/-- 동일 z의 정확한 실제 SOURCE determinant, 임의 normalization unit 없음. -/
theorem source_alexander_eq_raw (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) (z : ℂ) :
    actualSourceAlexanderValue m hm z = actualSurfaceAlexanderValue m hm z :=
  actualSourceAlexanderValue_eq_raw raw_pairing_realization m hm h2 z

theorem source_alexander_eq_written (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m) (z : ℂ) :
    actualSourceAlexanderValue m hm z = writtenAlexanderValue m z :=
  actualSourceAlexanderValue_eq_written raw_pairing_realization
    KnotHolonomy.ProofExecution20261018.Task0302.ActualGaussFourValue.actualGaussFour_goal m hm h2 z

/-- 원 rational strict-interior 범위 그대로; 실제 SOURCE local-H1 정리로 확대하지 않는다. -/
theorem source_alexander_nonzero (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    actualSourceAlexanderValue m hm (spectralUnit (x : ℝ)) ≠ 0 :=
  actualSourceAlexanderValue_ne_zero_of_raw raw_pairing_realization
    KnotHolonomy.ProofExecution20261020.Task0305AlexanderNonvanishing.actualSurfaceAlexanderNonvanishing_goal
    m hm h2 x hx

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceExistingClassicalApplications.LAST.txt" "SOURCE_EOF")
  Lean.logInfo "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261021.SourceExistingClassicalApplications
