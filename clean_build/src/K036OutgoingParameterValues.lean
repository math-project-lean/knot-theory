import P053KernelApplication
import K036CapSourceOriginalRead
import K036ColumnFullData
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section SourceAssemblyPart5

/-! Actual normalized outgoing cap readings of the compact inverse
column. Both zero regions are consequences of the preserved cutoff and
the compact support in the actual cap interior. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing (leftInclusion)
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037OutgoingOriginalCap P037NativeCapArrows P037Postings
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P043OriginalOutgoingCylinderTensor
open P043RotationNativeCoordinates P043RotationNativeLocalField
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D26 : GG26Data x d S hS hAb anchor)
local instance outParam1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance outParam2 : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance outParam3 : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance outParam4 : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance outParam5 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "old" => P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "data" => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor w.B hS
local notation "gN" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "frame" => initialFrame S hS hAb anchor
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance outParam6 : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance outParam7 : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "Bg" => P043RotationCompactToOutgoing.linear x d n S hS hAb anchor hn w pos hR D26

theorem cap_f_read (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) : letI := CS;
    fN (param q z)=fC x d n S hn anchor w.B ((outgoing809NormalizedChart x d n S hn q).projection z) := by
  letI := CS
  let hParam := P043RotationOutgoingCapParameter.parameter_value x d n hn S anchor w.B hS q z
  let hCap := P043RotationOutgoingCapCutoff.f_cap x d n S hn anchor w.B hS
    (outgoingParameter x d n hn S q z)
  let hPost := P043RotationOutgoingInterior.parameter_projection x d n hn S q z hz
  p053_kernel_application ((congrArg (fN) hParam).trans
    (hCap.trans (congrArg (fC x d n S hn anchor w.B) hPost).symm)) []

theorem cap_g_read (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) : letI := CS;
    gN (param q z)=gC x d n S hn anchor w.B ((outgoing809NormalizedChart x d n S hn q).projection z) := by
  letI := CS
  let hParam := P043RotationOutgoingCapParameter.parameter_value x d n hn S anchor w.B hS q z
  let hCap := P043RotationOutgoingCapCutoff.g_cap x d n S hn anchor w.B hS
    (outgoingParameter x d n hn S q z)
  let hPost := P043RotationOutgoingInterior.parameter_projection x d n hn S q z hz
  p053_kernel_application ((congrArg (gN) hParam).trans
    (hCap.trans (congrArg (gC x d n S hn anchor w.B) hPost).symm)) []

theorem parameter_cover (p : N) (hp : p∈range (leftInclusion (outgoingActualNativeOverlap x d n hn))) :
    letI := CS;∃(q : actual962FullPiece x d n)(z : E4),
      z∈(outgoing809NormalizedChart x d n S hn q).domain ∧ param q z=p := by
  letI := CS
  obtain ⟨b,rfl⟩ := hp
  let q : actual962FullPiece x d n := b
  refine ⟨q,normalizedCenter x d n hn S q,normalizedCenter_mem x d n hn S q,?_⟩
  rw [P043RotationOutgoingCapParameter.parameter_value,
    outgoingParameter_point x d n hn S q _ (normalizedCenter_mem x d n hn S q),
    normalizedPoint_at_center x d n hn S q]
  exact congrArg (leftInclusion (outgoingActualNativeOverlap x d n hn)) (Subtype.ext rfl)

theorem compact_cap_local (s : Core) (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) (v : Fin 1→E4) : letI := CS;
    localField x d S hS hAb anchor (𝓡 4) C cv (old (Bg s)) (param q) z v=
      gC x d n S hn anchor w.B ((outgoing809NormalizedChart x d n S hn q).projection z) •
        frame ((data s).value (.inl q) z v) := by
  letI := CS
  let hLift := P043RotationCompactToOutgoing.cap_oldCore_read
    x d n S hS hAb anchor hn w pos hR D26 s
  let hRead := congrArg (fun t =>
    localField x d S hS hAb anchor (𝓡 4) C cv t (param q) z v) hLift
  let hOld := P043RotationOutgoingInverse.oldCore_local_read x d n hn S hS hAb anchor w.B
    w.Q.D7.charts.beta QF (data s) (fun A z=>(D).D29.ordinary.caps_prescribed.2 A z) q z hz v
  p053_kernel_application (hRead.trans hOld) []

theorem compact_cap_tangent_zero_outside (s : Core) (p : N)
    (hp : p∉range (leftInclusion (outgoingActualNativeOverlap x d n hn))) (v : Fin 1→E4) : letI := CS;
    tangent x d S hS hAb anchor (𝓡 4) C cv (old (Bg s)) p v=0 := by
  letI := CS
  let hLift := P043RotationCompactToOutgoing.cap_oldCore_read
    x d n S hS hAb anchor hn w pos hR D26 s
  let hRead := congrArg (fun t =>
    tangent x d S hS hAb anchor (𝓡 4) C cv t p v) hLift
  let hOld := P043RotationOutgoingInverse.oldCore_tangent_zero x d n hn S hS hAb anchor w.B
    w.Q.D7.charts.beta QF (data s) (fun A z=>(D).D29.ordinary.caps_prescribed.2 A z) p hp v
  p053_kernel_application (hRead.trans hOld) []

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed

end
end SourceAssemblyPart5
end K036ReusedSlice0
