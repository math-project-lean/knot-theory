import KnotHolonomy.ProofExecution20261021.Source0702NormalizationProbe
import KnotHolonomy.ProofExecution20261021.SourceExistingClassicalApplications
import KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
open scoped ENat
universe u
namespace KnotHolonomy.ProofExecution20261113.DirectPhaseFinal
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Geometry.SurfaceGenus
open KnotHolonomy.Family
open KnotHolonomy.ContractRevision20261024.SourceClassicalInvariants
open KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants


run_cmd do Lean.logInfo "DIRECT_FINAL:BEGIN_NOT_PASS"

def DirectPhaseWorkingCost : Prop :=
  ∀ (x : KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint) (d : x.WorkingDisk),
    x.phaseAction ≤ 8 * (KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint.workingPositiveCount d : ℝ) *
      (x.parameter : ℝ)^2

def DirectPhaseProperCost : Prop :=
  ∀ (x : KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint) (d : x.OriginalProperDisk),
    x.phaseAction ≤ 8 * (KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint.originalPositiveCount d : ℝ) *
      (x.parameter : ℝ)^2


theorem DirectPhaseWorkingCost_value :
    DirectPhaseWorkingCost =
      (∀ (x : KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint)
        (d : x.WorkingDisk), x.phaseAction ≤
        8 * (KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint.workingPositiveCount d : ℝ) *
          (x.parameter : ℝ)^2) := rfl

theorem DirectPhaseProperCost_value :
    DirectPhaseProperCost =
      (∀ (x : KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint)
        (d : x.OriginalProperDisk), x.phaseAction ≤
        8 * (KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint.originalPositiveCount d : ℝ) *
          (x.parameter : ℝ)^2) := rfl

theorem directPhaseProperCost (hworking : DirectPhaseWorkingCost) : DirectPhaseProperCost := by
  intro x d
  obtain ⟨G, hG⟩ :=
    KnotHolonomy.ProofExecution20261021.Source0702NormalizationProbe.canonical_normalization
      d.representative d.disk
  let w : x.WorkingDisk := ⟨d.representative, d.knot_eq, G⟩
  calc
    x.phaseAction ≤ 8 * (KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint.workingPositiveCount w : ℝ) *
        (x.parameter : ℝ)^2 := hworking x w
    _ ≤ 8 * (KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint.originalPositiveCount d : ℝ) *
        (x.parameter : ℝ)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      change (positiveDoublePointCount G : ℝ) ≤
        (intrinsicPositiveDoublePointCount d.disk : ℝ)
      exact_mod_cast hG

run_cmd do Lean.logInfo "DIRECT_FINAL:PROPER_DECLARED_NOT_PASS"

theorem allProperLower (hcost : DirectPhaseProperCost) : KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.AllProperLowerGoal := by
  intro m hm K hK d
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  apply KnotHolonomy.nat_ceiling_bound
  apply KnotHolonomy.crossing_lower_from_dense_identification
    (m : ℝ) (KnotHolonomy.birthFrequency (m : ℝ))
    (intrinsicPositiveDoublePointCount d : ℝ)
    (KnotHolonomy.concretePhaseModel m hm).action hmR
    (KnotHolonomy.birthFrequency_lt_endpoint hmR).le
    ((KnotHolonomy.concretePhaseModel m hm).action_continuousOn hmR)
    (spectralParameters m) (spectralParameters_dense m hm)
    (fun a => (KnotHolonomy.concretePhaseModel m hm).action a)
    (fun _ _ => rfl) ?_
    ((KnotHolonomy.concretePhaseModel m hm).action_lower hmR)
  intro a ha
  let x : KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint := ⟨m, hm, a, ha⟩
  let proper : x.OriginalProperDisk := ⟨K, hK, d⟩
  exact hcost x proper

run_cmd do Lean.logInfo "DIRECT_FINAL:LOWER_DECLARED_NOT_PASS"

theorem sourceFinal (hworking : DirectPhaseWorkingCost) (m : ℕ) (hm : 2 ≤ m) :
    classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m := by
  have hg := KnotHolonomy.ProofExecution20261021.SourceExistingClassicalApplications.source_genus_equalities.{u} m hm
  refine ⟨hg.1, hg.2, ?_, ?_, ?_, ?_⟩
  · exact (le_properPositiveClaspNumber_iff _ _).2 (allProperLower (directPhaseProperCost hworking) m hm)
  · exact properPositiveClaspNumber_le_properClaspNumber _
  · exact properClaspNumber_le_geometricUnknottingNumber _
  · exact DoubleTwistUpperDisk.geometricUnknottingNumber_le m

run_cmd do Lean.logInfo "DIRECT_FINAL:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.DirectPhaseFinal


