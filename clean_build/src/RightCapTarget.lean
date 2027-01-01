import K036CapSquareReads
import K036TargetAllOrders
import RightCapDual
import CapsFromCylinder
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
open Set Function Filter Topology Manifold
open scoped Manifold
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001


open Geometry.GG02 P037BandFields P037PairedSourceMetric P037Hodge P030ExactHodge
open ASDCharacteristicNumbers ASDNormalConventions P026OriginalContext
open P043RotationFullOrderedSection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (s : P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR


open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre
open SourceActualIncomingUnknotCollar001
open P037SameWitness P037OriginalFlat P037NativeCapArrows
open P043RotationIncomingInverseSupport
open P043RotationPhysicalCutoff
open Knot036.Back
variable [NeZero n] (D26 : GG26Data x d S hS hAb anchor)
local notation "v2" => twoData x d n S hS hAb anchor hn w pos hR s
local notation "v0" => scalarData x d n S hS hAb anchor hn w pos hR s

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG41Original
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing SourceCapFilledHausdorff
open P037OutgoingOriginalCap P037NativeAtlas P043RotationNativeCoordinates
open P043RotationOutgoingPositiveParameter P037OrientedCharts

local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "G" => P037ActualNative.outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "pg" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "oldq" => P043RotationOutgoingInverse.oldCore x d n hn S hS hAb anchor w.B
  w.Q.D7.charts.beta (QF)
local notation "applyT" => fun {q t : actual962FullPiece x d n}
    (A : Arrow x d n S hn w.Q.D7.charts.beta (.inl q) (.inl t)) z => (P).D29.ordinary.caps_prescribed.2 A z


local notation "R" => capOld x d n S hS hAb anchor hn w pos hR
local notation "twoQ" => (R) (v2)
local notation "zeroQ" => (R) (v0)

variable (δ : ℝ)
local notation "CN" => P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor w.B δ
local notation "CP" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)
local notation "sig" => OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv G
local notation "inc" => NativeTargetJets.alternatingCoreToOrdered (CN).alternating2 ((CN).ordered 2)
local notation "upN" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "outer" => P043NativeEnergyIntegration.targetTwo (CP)

theorem right_dual : dual (CN) (twoQ) := by
  letI := CS
  intro i z hz
  have hc := Cover.standard_on_cover x d S hS hAb anchor (𝓡 4) C cv
    (P037OutgoingOriented.laws x d n hn S anchor w.B hS) pg (twoQ)
    (right_standard x d n S hS hAb anchor hn w pos hR s) i z hz
  let a := hc.choose
  have hA := hc.choose_spec.2
  refine ⟨a,hc.choose_spec.1,?_⟩
  k036_done (P039ActualCapHodge.nativeData_actual x d S hS hAb anchor
    (P037OutgoingOriented.nativeAtlas x d n hn S anchor w.B hS) pg nativeBasis i z a).trans hA

def rightNative : (CN).TargetCore :=
  pack (CN) (zeroQ) (twoQ) (right_dual x d n S hS hAb anchor hn w pos hR s δ)
local notation "nt" => rightNative x d n S hS hAb anchor hn w pos hR s δ

theorem right_two : (inc) (nt).2.val = (twoQ) := by
  k036_done pack_two (CN) (zeroQ) (twoQ) (right_dual x d n S hS hAb anchor hn w pos hR s δ)

theorem right_signed :
    letI := CS
    (sig) (nt).1 ∧ (sig) ((inc) (nt).2.val) := by
  letI := CS
  have he := right_two x d n S hS hAb anchor hn w pos hR s δ
  exact ⟨capOld_signed x d n S hS hAb anchor hn w pos hR D26 (v0),
    Eq.mpr (congrArg (sig) he) (capOld_signed x d n S hS hAb anchor hn w pos hR D26 (v2))⟩
local notation "signs" => right_signed x d n S hS hAb anchor hn w pos hR s D26 δ

def rightTarget : (CP).TargetCore :=
  Back.Outgoing.postCap x d n hn S hS hAb anchor w.B D26 δ (nt) (signs).1 (signs).2

theorem rightTarget_read :
    let t := rightTarget x d n S hS hAb anchor hn w pos hR s D26 δ
    (upN) t.1 = (zeroQ) ∧ (upN) ((outer) t.2) = (twoQ) := by
  have h := Back.Outgoing.postCap_read x d n hn S hS hAb anchor w.B D26 δ (nt) (signs).1 (signs).2
  exact ⟨h.1,h.2.trans (right_two x d n S hS hAb anchor hn w pos hR s δ)⟩

#print axioms right_dual
#print axioms rightNative
#print axioms right_two
#print axioms right_signed
#print axioms rightTarget
#print axioms rightTarget_read
end Knot036.SelectedOutput
end
