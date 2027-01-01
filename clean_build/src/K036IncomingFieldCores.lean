import P053KernelApplication
import K036IncomingFieldExt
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
local notation "V0" => InitialFibre x d S hS hAb anchor


variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1) (delta mu : ℝ) (a0 : incomingCapBall)
attribute [local instance] readBandField1 readBandField2 readBandField3
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "Bg" => P043RotationCompactToIncoming.linear x d n S hS hAb anchor hn w pos hR D26 a0
local notation "G" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "TC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor w.B D26 delta mu delta mu

local notation "CapCover" => P043IncomingPhysicalAtlas.cover x d n
local notation "CapAdjoint" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 CapCover
local notation "CapOrdered" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 CapCover 1
local notation "CompactCap" => P043RotationQuotientAtlas.OrderedCore CapCover V0 CapAdjoint CapOrdered

def leftCapSection (s : OriginalCore S 1 R1) : CompactCap := by
  p053_kernel_application (Bg (Cf s)) []

def rightCapSection (s : OriginalCore S 1 R1) : CompactCap := by
  p053_kernel_application (TC (G s)) []

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed

end
end SourceAssemblyPart8

end K036ReusedSlice0
