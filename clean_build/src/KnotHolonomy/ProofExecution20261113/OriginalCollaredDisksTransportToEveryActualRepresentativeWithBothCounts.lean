import KnotHolonomy.ProofExecution20261113.OriginalDiskSourceChangesPreserveTheTwoActualDoubleImageCounts
import KnotHolonomy.ProofExecution20261113.OriginalSourceDiffeomorphismExtendsAcrossTheActualFullDisk

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
open KnotHolonomy.ProofExecution20261113
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11200000
set_option maxRecDepth 8192
open scoped EuclideanSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Geometry.ImmersedDiskReparametrization
open KnotHolonomy.Geometry.RadialDiskReparametrization
open KnotHolonomy.Geometry.DoublePointTransversality
set_option maxHeartbeats 14500000
open KnotHolonomy.Unknotting.DiagramEquivalence.ImageReparametrization
open KnotHolonomy.Geometry.CollaredIsotopyAttachment
open OriginalDiskSourceChangesPreserveTheTwoActualDoubleImageCounts
open OriginalSourceDiffeomorphismExtendsAcrossTheActualFullDisk

namespace KnotHolonomy.ProofExecution20261113.OriginalCollaredDisksTransportToEveryActualRepresentativeWithBothCounts

theorem every_actual_collared_disk_transports_to_the_chosen_representative_preserving_both_counts :
  ∀ (K L : Representative), KnotHolonomy.Unknotting.KnotType.mk K =
    KnotHolonomy.Unknotting.KnotType.mk L →
    ∀ D : ImmersedDisk K, ∃ D' : ImmersedDisk L, totalDoublePointCount D' = totalDoublePointCount D ∧
      positiveDoublePointCount D' = positiveDoublePointCount D := by
  intro K L h D
  obtain ⟨Φ, hΦ⟩ := (mk_eq_mk_iff K L).mp h
  obtain ⟨D₁, ht₁, hp₁⟩ := exists_disk_after_diffeotopy D Φ
  have hr : Set.range (K.transDiffeomorph Φ.final) = Set.range L := by
    rw [TauCeti.SmoothEmbedding.range_transDiffeomorph]
    exact hΦ
  obtain ⟨e, he⟩ := exists_sourceDiffeomorph_of_range_eq (K.transDiffeomorph Φ.final) L hr
  obtain ⟨H, hn, hc⟩ :=
    any_smooth_reparametrization_of_the_boundary_extends_radially_near_the_boundary_and_smoothly_over_the_disk e
  obtain ⟨D₂, ht₂, hp₂⟩ :=
    an_actual_radial_source_diffeomorphism_preserves_both_double_image_counts_in_either_orientation
      (K.transDiffeomorph Φ.final) L D₁ e he H hn hc
  exact ⟨D₂, ht₂.trans ht₁, hp₂.trans hp₁⟩

end KnotHolonomy.ProofExecution20261113.OriginalCollaredDisksTransportToEveryActualRepresentativeWithBothCounts
