import P037IncomingAuxiliaryMeasure
import GG40ActualOutgoingAuxiliaryHausdorff
import GG40ActualOutgoingProjectionCompactPullback
import GG39bActualCoarseBoundary
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Quotient topology of the actual four auxiliary physical projections.
The cap proofs use their proved compact-preimage bounds; the cylinders use
the actual open finite boundary quotient and the unchanged real clock. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function Topology Metric
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient
open Geometry Geometry.GG41Original
open P037IncomingGeometry P037IncomingAuxiliary GG40OutgoingAuxiliary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
open SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def unitDirection (v : E4) (hv : v ≠ 0) : UnitS3 :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩

theorem radius_unitDirection (v : E4) (hv : v ≠ 0) :
    ‖v‖ • (unitDirection v hv).val = v := by
  change ‖v‖ • (‖v‖⁻¹ • v) = v
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

include hn in
theorem incomingCover_surjective : Surjective (incomingNativeCover n) := by
  intro v
  by_cases hv : v = 0
  · subst v
    refine ⟨0, norm_eq_zero.mp ?_⟩
    exact (incomingNativeCover_norm n 0).trans (norm_zero)
  · obtain ⟨y,hy⟩ := incomingNativeSphereMap_surjective n hn (unitDirection v hv)
    refine ⟨‖v‖ • y.val, ?_⟩
    rw [incomingNativeCover_nonneg_smul n _ (norm_nonneg v)]
    have he : incomingNativeCover n y.val = (unitDirection v hv).val :=
      congrArg Subtype.val hy
    rw [he]
    exact radius_unitDirection v hv

include hn in
theorem incomingCap_surjective : Surjective (physicalProjection x d n) := by
  intro p
  obtain ⟨v,hv⟩ := incomingCover_surjective n hn (radialHomeomorph x d p)
  refine ⟨(radialHomeomorph x d).symm v, ?_⟩
  apply (radialHomeomorph x d).injective
  rw [physicalProjection_radial, Homeomorph.apply_symm_apply, hv]

include hn in
theorem incomingCap_quotient : IsQuotientMap (physicalProjection x d n) := by
  letI := actualIncoming_t2Space x d
  have hp : IsProperMap (physicalProjection x d n) :=
    isProperMap_iff_isCompact_preimage.mpr
      ⟨physicalProjection_continuous x d n,
        fun _ hK => P037IncomingMeasure.physicalProjection_compact_preimage x d n _ hK⟩
  exact hp.isClosedMap.isQuotientMap hp.continuous (incomingCap_surjective x d n hn)

theorem outgoingPhysical_weaklyLocallyCompact :
    WeaklyLocallyCompactSpace (ActualOutgoingAuxiliaryPhysicalCap x d) where
  exists_compact_mem_nhds z := by
    letI : LocallyCompactSpace (capAttachmentBall x d) :=
      (capAttachmentBall x d).isOpen.locallyCompactSpace
    letI : LocallyCompactSpace (outwardClockDomain x d) :=
      (outwardClockDomain x d).isOpen.locallyCompactSpace
    obtain ⟨q, rfl⟩ := collarQuotient_surjective (outgoingAuxiliaryOverlap x d) z
    rcases q with a | t
    · obtain ⟨K, hK, ha⟩ := exists_compact_mem_nhds a
      have hL := leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)
      exact ⟨leftInclusion (outgoingAuxiliaryOverlap x d) '' K,
        hK.image hL.continuous, hL.isOpenMap.image_mem_nhds ha⟩
    · obtain ⟨K, hK, ht⟩ := exists_compact_mem_nhds t
      have hR := rightInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)
      exact ⟨rightInclusion (outgoingAuxiliaryOverlap x d) '' K,
        hK.image hR.continuous, hR.isOpenMap.image_mem_nhds ht⟩

theorem outgoingPhysical_locallyCompact :
    LocallyCompactSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := by
  letI := outgoingAuxiliary_hausdorff x d
  letI := outgoingPhysical_weaklyLocallyCompact x d
  infer_instance

theorem outgoingCap_quotient : IsQuotientMap (outgoingNativeToPhysical x d n hn) := by
  letI := outgoingAuxiliary_hausdorff x d
  letI := outgoingPhysical_locallyCompact x d
  have hp : IsProperMap (outgoingNativeToPhysical x d n hn) :=
    isProperMap_iff_isCompact_preimage.mpr
      ⟨outgoingNativeToPhysical_continuous x d n hn,
        fun _ hK => outgoingNativeToPhysical_compact_preimage x d n hn _ hK⟩
  exact hp.isClosedMap.isQuotientMap hp.continuous
    (outgoingNativeToPhysical_surjective x d n hn)

include hn in
theorem incomingCylinder_quotient :
    IsQuotientMap (Prod.map (incomingNativeSphereMap n) (id : ℝ → ℝ)) := by
  apply ((GG39bCoarseBoundary.incomingOpen n hn).prodMap
    (show IsOpenMap (id : ℝ → ℝ) from fun U hU => by simpa only [Set.image_id] using hU)).isQuotientMap
  · exact (incomingNativeSphereMap n).continuous.prodMap continuous_id
  · rintro ⟨p,t⟩
    obtain ⟨y,hy⟩ := incomingNativeSphereMap_surjective n hn p
    exact ⟨(y,t),Prod.ext hy rfl⟩

include hn in
theorem outgoingCylinder_quotient :
    IsQuotientMap (Prod.map (GG39bBoundaryDescent.outgoingProjection x d n) (id : ℝ → ℝ)) := by
  apply ((GG39bCoarseBoundary.outgoingOpen n hn x d).prodMap
    (show IsOpenMap (id : ℝ → ℝ) from fun U hU => by simpa only [Set.image_id] using hU)).isQuotientMap
  · exact (GG39bBoundaryDescent.outgoingProjection_continuous x d n).prodMap continuous_id
  · rintro ⟨p,t⟩
    obtain ⟨y,hy⟩ := GG39bBoundaryDescent.outgoingProjection_surjective x d n p
    exact ⟨(y,t),Prod.ext hy rfl⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient.incomingCap_quotient
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient.outgoingCap_quotient
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient.incomingCylinder_quotient
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient.outgoingCylinder_quotient
