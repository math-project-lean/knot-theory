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
local instance windowIn1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "R" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor w.B
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance windowIn2 : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance windowIn3 : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem band_target_of_product (z : E4)
    (hf : letI := ICS;fN ((R).symm z)≠0) (hg : letI := ICS;gN ((R).symm z)≠0) :
    z∈(L).target := by
  letI := ICS
  let hBoth := P043CoreCapCylinderTransitionBand.Incoming.cap_band
    x d n S hn anchor w.B ((R).symm z) hf hg
  let hp := hBoth.1
  let hSource := P043OriginalIncomingBandParameter.coordinate_source x d n S hn anchor w.B
  let u := (F).symm ((R).symm z)
  have hq : u∈(L).source :=
    Eq.mpr (congrArg (fun s : Set IncomingCylinder => u ∈ s) hSource) hBoth.2
  have hForward := P043CoreIncomingBandCoordinates.coordinate_forward
    x d n S hn anchor w.B ((F).symm ((R).symm z)) hq
  have hRight := congrArg (fun p : ActualIncomingNativeCap x d => R p) ((F).right_inv hp)
  have he : L ((F).symm ((R).symm z)) = z :=
    hForward.symm.trans (hRight.trans ((R).apply_symm_apply z))
  exact Eq.mp (congrArg (fun y : E4 => y∈(L).target) he) ((L).map_source hq)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
end
end SourceAssemblyPart8
end K036ReusedSlice0
