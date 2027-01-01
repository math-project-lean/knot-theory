import GG40ActualOutgoingSignedPhysicalMeasure
import GG40ActualOutgoingNativeProperHeight
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Compactness.LocallyCompact

/-! Local finiteness and sigma-finiteness of the literal outgoing native
and normalized physical cap measures. Compact sublevels of the actual
height supply an exhaustion; no globally finite measure is asserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function Topology Filter MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingMeasure
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceOpenCollarGluing SourceCapBranchedTopology
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01 Geometry.GG41Original

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem outgoingNative_weaklyLocallyCompact :
    WeaklyLocallyCompactSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) where
  exists_compact_mem_nhds z := by
    let H := actualOutgoingNativeEndHeight x d n hn
    refine ⟨H ⁻¹' Iic (H z + 1), actualOutgoingNativeEndHeight_sublevel_compact x d n hn _, ?_⟩
    exact (actualOutgoingNativeEndHeight_continuous x d n hn).continuousAt.preimage_mem_nhds
      (Iic_mem_nhds (by linarith))

theorem outgoingNative_locallyCompact :
    LocallyCompactSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := by
  letI := outgoingNativeAuxiliary_hausdorff x d n hn
  letI := outgoingNative_weaklyLocallyCompact x d n hn
  infer_instance

/-- The same actual height supplies a countable compact exhaustion of the
whole unbounded auxiliary cap. -/
theorem outgoingNative_sigmaCompact :
    SigmaCompactSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := by
  apply SigmaCompactSpace_iff_exists_compact_covering.mpr
  refine ⟨fun k : ℕ => (actualOutgoingNativeEndHeight x d n hn) ⁻¹' Iic (k : ℝ),
    fun k => actualOutgoingNativeEndHeight_sublevel_compact x d n hn (k : ℝ), ?_⟩
  apply Set.Subset.antisymm (subset_univ _)
  intro z _
  obtain ⟨k, hk⟩ := exists_nat_gt (actualOutgoingNativeEndHeight x d n hn z)
  exact mem_iUnion.mpr ⟨k, hk.le⟩


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingMeasure

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bActualCaps
/-- The actual proper height supplies a countable compact covering. -/
theorem sigmaCompact_of_height {M : Type*} [TopologicalSpace M]
    (H : M → ℝ) (hcompact : ∀ r, IsCompact (H ⁻¹' Iic r)) : SigmaCompactSpace M := by
  apply SigmaCompactSpace_iff_exists_compact_covering.mpr
  refine ⟨fun k : ℕ => H ⁻¹' Iic (k : ℝ),fun k => hcompact k,?_⟩
  apply eq_univ_iff_forall.mpr
  intro z
  obtain ⟨k,hk⟩ := exists_nat_gt (H z)
  exact mem_iUnion.mpr ⟨k,hk.le⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bActualCaps
