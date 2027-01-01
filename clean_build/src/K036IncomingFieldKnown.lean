import P053KernelApplication
import K036CapColumns
import K036CapSourceOriginalRead
import K036OutgoingCapOnly
import K036IncomingCapOnly
import K036IncomingCrossEnd
import K036OutgoingCrossEnd
import K036CylinderDiagonal
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0

/-! Original helper P043RotationIncomingMixedCap; exact post-import bytes follow. -/
section SourceAssemblyPart8

/-! The incoming cap mixed identity on the literal physical N01 source
core. The actual band identity is extended through the native axis by
the preserved dense regular set; both zero regions use proved cutoffs. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open Geometry.GG41Original Geometry.GG41Product
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037IncomingGeometry P037IncomingAuxiliary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance fieldKnown1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "R" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor w.B
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance fieldKnown2 : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance fieldKnown3 : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1) (delta mu : ℝ) (a0 : incomingCapBall)
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "Bg" => P043RotationCompactToIncoming.linear x d n S hS hAb anchor hn w pos hR D26 a0
local notation "G" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "TC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor w.B D26 delta mu delta mu

private theorem afterWeight {V : Type*} [SMul ℝ V]
    (r : ℝ) (actual : V) {field old : V} (hfield : field = r • old)
    (hold : old = actual) : field = r • actual :=
  hfield.trans (congrArg (fun y => r • y) hold)

theorem forward_toCap_field_known (s : OriginalCore S 1 R1) (z : E4)
    (hp : letI := ICS;(F).symm ((R).symm z)∈O) (v : Fin 1→E4) : letI := ICS;
    (TC (G s)).val () z v=fN ((R).symm z) •
      tensor x d n S hS hAb anchor hR tau R1 s hn w.B ((F).symm ((R).symm z))
        (fun a=>mfderiv (𝓡 4) SphereTimeModel (F).symm ((R).symm z)
          (mfderiv (𝓡 4) (𝓡 4) (R).symm z (v a))) := by
  letI := ICS
  let slots := fun a : Fin 1 => mfderiv (𝓡 4) SphereTimeModel (F).symm ((R).symm z)
    (mfderiv (𝓡 4) (𝓡 4) (R).symm z (v a))
  let read := tensor x d n S hS hAb anchor hR tau R1 s hn w.B ((F).symm ((R).symm z)) slots
  p053_kernel_application (afterWeight (V := V0) (fN ((R).symm z)) read
    (P043CoreCapCylinderIncomingFieldRead.toCap_field
      x d n hn S hS hAb anchor w.B D26 delta mu delta mu (G s) z v))
    [P043OriginalIncomingPhysicalForward.source_tangent_read
       x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s
       ((F).symm ((R).symm z)) hp slots]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
end
end SourceAssemblyPart8
end K036ReusedSlice0
