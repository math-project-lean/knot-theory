import K036IncomingBandField
import K036IncomingZeroField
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
local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "R" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor w.B
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n

local notation "H" => fullCoordinate x d n S anchor hn w

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1) (delta mu : ℝ) (a0 : incomingCapBall)
attribute [local instance] readBandField1 readBandField2 readBandField3
local notation "G" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu

theorem cap_from_original_known (s : OriginalCore S 1 R1) (z : E4)
    (hz : z∈(H).target) (hp : (H).symm z∈O) :
    (leftCapSection x d n S hS hAb pos anchor hR hn w D26 R1 a0 s).val () z=(rightCapSection x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s).val () z := by
  letI := ICS
  have ht := (fullCoordinate_target x d n S anchor hn w z).mp hz
  have hp' : (F).symm ((R).symm z)∈O :=
    Eq.mp (congrArg (fun q : IncomingCylinder => q∈O)
      (fullCoordinate_inverse x d n S anchor hn w z)) hp
  by_cases hf : fN ((R).symm z)=0
  · p053_kernel_application ((original_cap_zero_of_f x d n S hS hAb pos anchor hR hn w D26 R1 a0 s z hf).trans
      (P043CoreCapCylinderIncomingFieldRead.toCap_zero
        x d n hn S hS hAb anchor w.B D26 delta mu delta mu (G s) z hf).symm) []
  by_cases hg : gN ((R).symm z)=0
  · exact incoming_cap_eq_of_g_zero x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu a0
      s z ht hp' hg
  have hzL := band_target_of_product x d n S anchor hn w z hf hg
  exact incoming_cap_eq_on_band x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu a0
    s z ht hzL hp'
#print axioms cap_from_original_known
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
end
end SourceAssemblyPart8
end K036ReusedSlice0
