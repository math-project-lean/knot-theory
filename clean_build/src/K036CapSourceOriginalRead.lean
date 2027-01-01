import P053KernelApplication
import P043OutgoingColumnLinearMap
import P043CapSourceComponentLinearity
import P043SourceLocalInversePrefixAssembly02
import P043SourceIncomingPhysicalReadPrefix
import P043CanonicalOutgoingColumnRead
import P043InverseOutgoingPhysicalColumn
import P043SourceLocalInversePhysicalEndsAssembly
import P043SourceLocalInversePhysicalEndsTail
import P043SourceLocalInversePhysical024
import P043SourceLocalInversePhysical025_026
import P043SourceLocalInversePhysical027
import P043GlobalCapCylinderPhysicalReadback
import P043SourceLocalInversePhysical028
import P043SourceLocalInversePhysical029_032
import P043SourceLocalInversePhysical033_039
import P043SourceLocalInversePhysical040_045
import P043SourceLocalInversePhysical046_050
import P043SourceLocalInversePhysical051_053
import P043SourceLocalInversePhysical061_062
import P043SourceLocalInversePhysical054_060
import P043SourceLocalInverseOutgoingColumnFinalAssembly
import P043SourceLocalInverseOriginalFactoryPrefix
import P043SourceLocalInverseOriginalTensorReadbacks
import P043SourceLocalInverseOriginalCompactCore
import P043SubmoduleLinearConstructor
import P043OriginalColumnScalarTransport
import K036OriginalColumnActions
import K036OriginalColumnLinear
import P043SourceLocalInverseOriginalColumnAssembly
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
section P043SourceLocalInverseAssemblyPart3

/-! Original helper P043RotationCompactToOutgoingReadbacks; exact post-import bytes follow. -/
section SourceAssemblyPart7

/-! The actual gC→outgoing-cap inverse column on the unchanged same-Q
selected compact core and the original outgoing physical quotient channel. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalFlat P037ActualNative
open Geometry.GG02.Outgoing809 Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29

local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "Q" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "frame" => initialFrame S hS hAb anchor
local notation "data" s => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s
local notation "capLaw" => (fun A z=>(D).D29.ordinary.caps_prescribed.2 A z)

theorem cap_oldCore_read (s : Core) :
    letI := CS
    P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26
      (core x d n S hS hAb anchor hn w pos hR D26 s) =
      P043RotationOutgoingInverse.oldCore x d n hn S hS hAb anchor w.B
        w.Q.D7.charts.beta QF (data s) capLaw := by
  p053_kernel_application (oldCore_read x d n S hS hAb anchor hn w pos hR s) []

theorem source_one_read (s : Core) (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn q).domain) (v : E4) :
    (P043RotationOutgoingPhysicalSource.sourceSection x d n S hS hAb anchor hn w D26 pos hR
      (core x d n S hS hAb anchor hn w pos hR D26 s)).one q z v=
      P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
        ((Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn q).projection z) •
        (data s).value (.inl q) z (fun _=>v) := by
  letI := CS
  let hLift := cap_oldCore_read x d n S hS hAb anchor hn w pos hR D26 s
  let hOld := congrArg (fun t => P043RotationNativeSourceFields.one
    x d S hS hAb anchor (𝓡 4) C cover (param q) t z v) hLift
  let oldVal := P043RotationOutgoingInverse.oldCore x d n hn S hS hAb anchor w.B
    w.Q.D7.charts.beta QF (data s) capLaw
  let hNative := P043RotationNativeSourceFields.one_apply
    x d S hS hAb anchor (𝓡 4) C cover (param q) oldVal z v
  let hField := P043RotationOutgoingInverse.oldCore_local_read x d n hn S hS hAb anchor w.B
    w.Q.D7.charts.beta QF (data s) capLaw q z hz (fun _=>v)
  let a := P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
    ((Geometry.GG02.OriginalWeight809.outgoing809NormalizedChart x d n S hn q).projection z)
  let b := (data s).value (.inl q) z (fun _=>v)
  let hFrame := (congrArg (frame).symm hField).trans
    ((map_smul (frame).symm a (frame b)).trans
      (congrArg (fun u => a • u) ((frame).symm_apply_apply b)))
  p053_kernel_application (hOld.trans (hNative.trans hFrame)) []

#print axioms source_one_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing

end
end SourceAssemblyPart7

/-! Original helper P043RotationCompactCapsRoundtrip; exact post-import bytes follow. -/
end P043SourceLocalInverseAssemblyPart3
