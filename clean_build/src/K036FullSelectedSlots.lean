import P053KernelApplication
import K036CapColumns
import K036LocalPhysicalSquare
import K036CapSourceOriginalRead
import K036IncomingCapSquare
import K036OutgoingCapSquare
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice1

/-! Original helper P043RotationCompactDiagonal; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The actual compact diagonal of R Rinv. Each inverse factory reads as
the original fC or gC times the same full selected field. Full-arrow
transport and the actual cutoff circle identity close the whole core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactDiagonal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance compactSlotTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "full" s => P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s
local notation "data" s => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "proj" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection
local notation "dom" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)

theorem data_read (s : Core) (i : Normalized809Index x d n S) (z : E4) (v : Fin 1→E4) :
    (data s).value i z v=(full s).one i z (v 0) :=
  P043RotationFullOrderedSection.one_read _ _ i z v

theorem full_selected_read (s : Core) (i : w.Q.D7.native.Chart) (z : E4)
    (hz : z∈w.Q.D7.native.domain i) (v : E4) :
    (full s).one (w.Q.D7.charts.finite.index i) z v=
      selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i (s.val i z (fun _=>v)) := by
  change canonicalOne
    (P043RotationSelectedSource.sourceSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s)
    (w.Q.D7.charts.finite.index i) z v=_
  let hSelected := P043RotationCanonicalSection.one_on_source
    (P043RotationSelectedSource.sourceSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s) i z
    (P043RotationSelectedSource.sourceDomain_all x d n S hn w.Q.D7 w.Q.g w.Q.D5
      (w.Q.D7.charts.finite.index i) z hz)
  let hSlot := DFunLike.congr_fun hSelected v
  p053_kernel_application (hSlot.trans (P043RotationSelectedSource.one_apply x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s i z v)) []

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactDiagonal

end
end SourceAssemblyPart3
end K036ReusedSlice1
