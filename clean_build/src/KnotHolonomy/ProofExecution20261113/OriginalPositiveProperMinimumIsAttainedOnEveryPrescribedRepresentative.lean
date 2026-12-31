import KnotHolonomy.ProofExecution20261113.OriginalCollaredDisksTransportToEveryActualRepresentativeWithBothCounts
import KnotHolonomy.ProofExecution20261113.DirectPhaseFinal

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveProperMinimumIsAttainedOnEveryPrescribedRepresentative

theorem every_actual_proper_disk_is_dominated_on_the_prescribed_representative_and_there_is_an_exact_positive_minimizer :
  ∀ K : Representative,
    (∀ L : Representative, KnotHolonomy.Unknotting.KnotType.mk L = KnotHolonomy.Unknotting.KnotType.mk K →
      ∀ d : IntrinsicProperImmersedDisk L,
        ∃ D : ImmersedDisk K, positiveDoublePointCount D ≤ intrinsicPositiveDoublePointCount d) ∧
    ∃ D : ImmersedDisk K,
      positiveDoublePointCount D = properPositiveClaspNumber (KnotHolonomy.Unknotting.KnotType.mk K) ∧
      ∀ (L : Representative), KnotHolonomy.Unknotting.KnotType.mk L = KnotHolonomy.Unknotting.KnotType.mk K →
        ∀ d : IntrinsicProperImmersedDisk L,
          positiveDoublePointCount D ≤ intrinsicPositiveDoublePointCount d := by
  intro K
  let k := KnotHolonomy.Unknotting.KnotType.mk K
  have hmove (L : Representative) (hL : KnotHolonomy.Unknotting.KnotType.mk L = k)
      (d : IntrinsicProperImmersedDisk L) :
      ∃ D : ImmersedDisk K, positiveDoublePointCount D ≤ intrinsicPositiveDoublePointCount d := by
    obtain ⟨G, hG⟩ := canonical_normalization L d
    obtain ⟨D, _, hD⟩ :=
      every_actual_collared_disk_transports_to_the_chosen_representative_preserving_both_counts
        L K hL G
    exact ⟨D, hD.le.trans hG⟩
  refine ⟨hmove, ?_⟩
  obtain ⟨w, hw⟩ := exists_positive_proper_minimizer k
  obtain ⟨D, hD⟩ := hmove w.representative w.knot_eq w.disk
  have hmin : positiveDoublePointCount D = properPositiveClaspNumber k := by
    refine le_antisymm (hD.trans hw.le) ?_
    exact (properPositiveClaspNumber_le_count
      (k := k) ⟨K, rfl, collaredDiskToProper D⟩).trans (collaredDiskToProper_positive D).le
  refine ⟨D, hmin, ?_⟩
  intro L hL d
  exact hmin.le.trans (properPositiveClaspNumber_le_count (k := k) ⟨L, hL, d⟩)

end KnotHolonomy.ProofExecution20261113.OriginalPositiveProperMinimumIsAttainedOnEveryPrescribedRepresentative
