import P053AuxiliaryQuotientTopology
import P053E29AuxiliaryGeometry

/-! Properness of each literal physical auxiliary projection. The compact
preimage input for the caps is the original proved geometry; finite boundary
compactness and the unchanged clock give properness on the cylinders. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 100000
open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG41Original P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary P037IncomingAuxiliary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (hn : 0 < n)

theorem physicalProjection_isProper (part : AuxiliaryComponent) :
    IsProperMap (physicalProjection x d hn part) := by
  cases part with
  | outgoingCap =>
      change IsProperMap (outgoingNativeToPhysical x d n hn)
      letI := outgoingAuxiliary_hausdorff x d
      letI := P053AuxiliaryQuotient.outgoingPhysical_locallyCompact x d
      exact isProperMap_iff_isCompact_preimage.mpr
        ⟨outgoingNativeToPhysical_continuous x d n hn,
          fun _ hK => outgoingNativeToPhysical_compact_preimage x d n hn _ hK⟩
  | incomingCap =>
      change IsProperMap (P037IncomingGeometry.physicalProjection x d n)
      letI := P037IncomingGeometry.actualIncoming_t2Space x d
      exact isProperMap_iff_isCompact_preimage.mpr
        ⟨P037IncomingGeometry.physicalProjection_continuous x d n,
          fun _ hK => P037IncomingMeasure.physicalProjection_compact_preimage x d n _ hK⟩
  | outgoingCylinder =>
      change IsProperMap (Prod.map (GG39bBoundaryDescent.outgoingProjection x d n) (id : ℝ → ℝ))
      letI := GG39bActualBoundary.outgoingCompact x d n hn
      exact (GG39bBoundaryDescent.outgoingProjection_continuous x d n).isProperMap.prodMap
        (isProperMap_id (X := ℝ))
  | incomingCylinder =>
      change IsProperMap (Prod.map (incomingNativeSphereMap n) (id : ℝ → ℝ))
      exact (incomingNativeSphereMap n).continuous.isProperMap.prodMap
        (isProperMap_id (X := ℝ))

theorem physicalProjection_compact_preimage (part : AuxiliaryComponent)
    (K : Set (PhysicalCarrier x d part)) (hK : IsCompact K) :
    IsCompact ((physicalProjection x d hn part) ⁻¹' K) :=
  (physicalProjection_isProper x d hn part).isCompact_preimage hK

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap.physicalProjection_isProper
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap.physicalProjection_compact_preimage
