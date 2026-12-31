import KnotHolonomy.ProofContracts20261013.GeometryBase
import KnotHolonomy.Handoff20261011.TargetUpperGenus
import ActualMirrorSignedDisk12.Receivers

/-!
# Target-specific literal consumers of existing geometry (01.04 and 01.06)

The source knot has the opposite signed Conway convention. The actual reflection
supplies the target, preserves total count and exchanges positive/negative count.
No unproved assignment of a sign to the chosen crossing events is made here.
-/
noncomputable section
open scoped ENat
set_option autoImplicit false
universe u
namespace KnotHolonomy.ProofContracts20261013.GeometryUpper
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Geometry
open ClassicalGenusComparison ProperEmbeddingPersistence
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family
open ActualMirrorSignedDisk12 ActualTranEqualBoxAmbient12
open OrthogonalKnotTransport

/-- Full actual reflected map and signed-count statement for the fixed target. -/
def TargetSignedUpperDiskGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∃ K : Representative, mk K = TargetConvention.targetKnot m ∧
      ∃ D : ImmersedDisk K,
        D.map = reflection ∘ (DoubleTwistUpperDisk.upperDisk m).map ∧
        totalDoublePointCount D = m ∧
        positiveDoublePointCount D = negativeDoublePointCount (DoubleTwistUpperDisk.upperDisk m) ∧
        negativeDoublePointCount D = positiveDoublePointCount (DoubleTwistUpperDisk.upperDisk m)

theorem targetSignedUpperDisk : TargetSignedUpperDiskGoal := by
  intro m hm
  simpa only [TargetConvention.targetKnot_eq_Tran] using
    ActualMirrorSignedDisk12Receiver.intended_actual_upper_disk m hm

/-- The small public upper-disk output used by the later finite-Gamma window. -/
def TargetUpperDiskGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∃ K : Representative, mk K = TargetConvention.targetKnot m ∧
      ∃ D : ImmersedDisk K,
        totalDoublePointCount D = m ∧ positiveDoublePointCount D ≤ m

theorem targetUpperDisk : TargetUpperDiskGoal := by
  intro m hm
  obtain ⟨K, hK, D, _hmap, htotal, _hpositive, _hnegative⟩ := targetSignedUpperDisk m hm
  exact ⟨K, hK, D, htotal, (positiveDoublePointCount_le_total D).trans_eq htotal⟩

/-- Literal unsigned U for the same target convention as every lower supplier. -/
def TargetUnknottingUpperGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m → geometricUnknottingNumber (TargetConvention.targetKnot m) ≤ m

theorem targetUnknottingUpper : TargetUnknottingUpperGoal := by
  intro m hm
  rw [TargetConvention.targetKnot_eq_Tran, ← mirror_actualKnot_eq_intended m hm,
    ← reflection_knot_exact, geometricUnknottingNumber_transport]
  exact DoubleTwistUpperDisk.geometricUnknottingNumber_le m

/-- Existing actual genus-one candidates in both original native surface classes. -/
def TargetGenusCandidatesGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    SurfaceGenus.SeifertGenusCandidate.{u} (TargetConvention.targetKnot m) 1 ∧
    SurfaceGenus.SliceGenusCandidate.{u} (TargetConvention.targetKnot m) 1

theorem targetGenusCandidates : TargetGenusCandidatesGoal.{u} := by
  intro m hm
  rw [TargetConvention.targetKnot_eq_Tran]
  exact ⟨TargetUpperGenus.intended_seifert_genus_one_candidate m hm,
    TargetUpperGenus.intended_slice_genus_one_candidate m hm⟩

/-- The final classical infima, including all broad proper embedded slice surfaces. -/
def TargetClassicalGenusUpperGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    classicalSeifertGenus.{u} (TargetConvention.targetKnot m) ≤ 1 ∧
    classicalSliceGenus.{u} (TargetConvention.targetKnot m) ≤ 1

theorem targetClassicalGenusUpper : TargetClassicalGenusUpperGoal.{u} := by
  intro m hm
  rw [classicalSeifertGenus_eq_native, classicalSliceGenus_eq_native,
    TargetConvention.targetKnot_eq_Tran]
  exact ⟨TargetUpperGenus.intended_homologicalSeifertGenus_le_one m hm,
    TargetUpperGenus.intended_homologicalSliceGenus_le_one m hm⟩

end KnotHolonomy.ProofContracts20261013.GeometryUpper
