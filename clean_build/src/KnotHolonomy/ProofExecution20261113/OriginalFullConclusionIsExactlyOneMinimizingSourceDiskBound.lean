import KnotHolonomy.ProofExecution20261113.OriginalPositiveProperMinimumIsAttainedOnEveryPrescribedRepresentative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open scoped ENat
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
open Filter Topology KnotHolonomy
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy.ProofExecution20261113
open OriginalCollaredDisksTransportToEveryActualRepresentativeWithBothCounts
open KnotHolonomy.ProofExecution20261021.Source0702NormalizationProbe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9900000
set_option maxRecDepth 8192
open OriginalPositiveProperMinimumIsAttainedOnEveryPrescribedRepresentative
open KnotHolonomy.ProofExecution20261021.SourceExistingClassicalApplications

namespace KnotHolonomy.ProofExecution20261113.OriginalFullConclusionIsExactlyOneMinimizingSourceDiskBound

universe u

theorem the_six_original_conclusions_and_the_all_proper_lower_bound_are_each_equivalent_to_the_same_minimizing_source_disk_estimate :
  ∀ (m : ℕ) (_hm : 2 ≤ m),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let k := OrientedDoubleTwistEmbedding.actualKnot m
    ∃ D : ImmersedDisk K,
      positiveDoublePointCount D = properPositiveClaspNumber k ∧
      (∀ L : Representative, KnotHolonomy.Unknotting.KnotType.mk L = k →
        ∀ d : IntrinsicProperImmersedDisk L,
          positiveDoublePointCount D ≤ intrinsicPositiveDoublePointCount d) ∧
      (((m : ℝ) / 87 ≤ (positiveDoublePointCount D : ℝ)) ↔
        ∀ L : Representative, KnotHolonomy.Unknotting.KnotType.mk L = k →
          ∀ d : IntrinsicProperImmersedDisk L,
            Nat.ceil ((m : ℝ) / 87) ≤ intrinsicPositiveDoublePointCount d) ∧
      (((m : ℝ) / 87 ≤ (positiveDoublePointCount D : ℝ)) ↔
        classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
        classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
        Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
        properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
        properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
        geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m) := by
  intro m hm K k
  obtain ⟨D, hD, hmin⟩ :=
    (every_actual_proper_disk_is_dominated_on_the_prescribed_representative_and_there_is_an_exact_positive_minimizer
      (OrientedDoubleTwistEmbedding.actualRepresentative m)).2
  have heq : positiveDoublePointCount D = properPositiveClaspNumber k := hD
  have hceil : ((m : ℝ) / 87 ≤ (positiveDoublePointCount D : ℝ)) ↔
      Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber k := by
    rw [heq]
    exact Nat.ceil_le.symm
  refine ⟨D, heq, hmin, hceil.trans (le_properPositiveClaspNumber_iff k _), ?_⟩
  constructor
  · intro h
    have hg := source_genus_equalities.{u} m hm
    exact ⟨hg.1, hg.2, hceil.mp h, properPositiveClaspNumber_le_properClaspNumber k,
      properClaspNumber_le_geometricUnknottingNumber k,
      DoubleTwistUpperDisk.geometricUnknottingNumber_le m⟩
  · intro h
    exact hceil.mpr h.2.2.1

end KnotHolonomy.ProofExecution20261113.OriginalFullConclusionIsExactlyOneMinimizingSourceDiskBound
