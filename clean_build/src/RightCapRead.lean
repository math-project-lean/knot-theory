import FrameTransfer
import CalibratedInverse
import AlignedCharts
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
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
variable [NeZero n] (D26 : GG26Data x d S hS hAb anchor)
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG41Original
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing SourceCapFilledHausdorff
open P037OutgoingOriginalCap P037NativeAtlas P043RotationNativeCoordinates
open P043RotationOutgoingPositiveParameter P037OrientedCharts

local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "ICharts" => P043RotationOutgoingInterior.charts x d n hn S
local notation "ICover" => P043RotationOutgoingInterior.charts_cover x d n hn S
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "G" => P037ActualNative.outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "IX" => actual962FullPiece x d n
local notation "c₀" => outgoing809NormalizedChart x d n S hn
local notation "oldq" => P043RotationOutgoingInverse.oldCore x d n hn S hS hAb anchor w.B
  w.Q.D7.charts.beta (QF)
local notation "applyT" => fun {q t : actual962FullPiece x d n}
    (A : Arrow x d n S hn w.Q.D7.charts.beta (.inl q) (.inl t)) z => (P).D29.ordinary.caps_prescribed.2 A z

variable {r : ℕ} (η : Data (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) r)

def capOld : letI := CS; OrderedCore x d S hS hAb anchor (𝓡 4) C cv r := by
  letI := CS
  k036_done (oldq) η (applyT)
local notation "R" => capOld x d n S hS hAb anchor hn w pos hR
local notation "localT" => P043RotationNativeLocalField.localField x d S hS hAb anchor (𝓡 4) C cv

theorem capOld_signed :
    letI := CS
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv G ((R) η) := by
  letI := CS
  k036_done P043RotationOutgoingInverse.oldCore_signed x d n hn S hS hAb anchor w.B D26
    w.Q.D7.charts.beta (QF) η (applyT)

theorem capOld_zero (p : N) (hp : p ∉ range L) (v : Fin r → E4) :
    letI := CS
    tangent x d S hS hAb anchor (𝓡 4) C cv ((R) η) p v = 0 := by
  letI := CS
  k036_done P043RotationOutgoingInverse.oldCore_tangent_zero x d n hn S hS hAb anchor w.B
    w.Q.D7.charts.beta (QF) η (applyT) p hp v

theorem capOld_read (q : IX) (z : E4) (hz : z ∈ (c₀ q).domain) (v : Fin r → E4) :
    letI := CS
    (localT) ((R) η) (param q) z v = g ((c₀ q).projection z) • F (η.value (.inl q) z v) := by
  letI := CS
  k036_done P043RotationOutgoingInverse.oldCore_local_read x d n hn S hS hAb anchor w.B
    w.Q.D7.charts.beta (QF) η (applyT) q z hz v

theorem right_cover (p : N) (hp : p ∈ range L) :
    letI := CS
    ∃ q : IX, ∃ z : E4, z ∈ (c₀ q).domain ∧ param q z = p := by
  letI := CS
  have hr : ∃ a : nativeAuxCapInterior x d n, L a = p := hp
  let a := hr.choose
  have ha : L a = p := hr.choose_spec
  have hc := (ICover) a
  let q := hc.choose
  have hq : a ∈ (ICharts q).source := hc.choose_spec
  let z : E4 := ICharts q a
  have ht : z ∈ (ICharts q).target := (ICharts q).map_source hq
  have hz : z ∈ (c₀ q).domain :=
    Eq.mp (congrArg (fun t : Set E4 => z ∈ t)
      (P043RotationOutgoingInterior.charts_target x d n hn S q)) ht
  have hi : outgoingParameter x d n hn S q z = a := (ICharts q).left_inv hq
  have he := P043RotationOutgoingCapParameter.parameter_value x d n hn S anchor w.B hS q z
  exact ⟨q, z, hz, he.trans ((congrArg (L) hi).trans ha)⟩

#print axioms capOld
#print axioms capOld_signed
#print axioms capOld_zero
#print axioms capOld_read
#print axioms right_cover
end Knot036.SelectedOutput
end
