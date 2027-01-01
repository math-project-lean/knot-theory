import P043RotationNativeSourceFields
import P043RotationOutgoingCapParameter
import P037PairedAllRetainedSourceFields
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

set_option linter.unusedSectionVars false

/-! A genuine full signed auxiliary outgoing core produces its original
normalized outgoing SOURCE section on the identical D29 family. The map
uses the original auxiliary tangent tensor and the actual normalized cap
parameter in every tangent slot. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapSource
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open Geometry.GG26CanonicalFibre GG28Construction P026FullBundle P026FullFamilyGroupoid
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037OriginalSourceSections P037PairedNative P037ActualNative
open P043RotationNativeCoordinates P043RotationNativeLocalField

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)

local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "frame" => initialFrame S hS hAb anchor
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS

abbrev CapCore (r : ℕ) :=
  letI := CS
  OrderedCore x d S hS hAb anchor (𝓡 4) C cover r


def CapSigned {r : ℕ} (s : CapCore x d n S hS hAb anchor hn w r) : Prop :=
  letI := CS
  OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cover base s


variable (s : CapCore x d n S hS hAb anchor hn w 1)
  (hs : CapSigned x d n S hS hAb anchor hn w D26 s)

def one (q : actual962FullPiece x d n) (z : E4) : E4→L[ℝ]AdjointModel := by
  letI := CS
  exact P043RotationNativeSourceFields.one x d S hS hAb anchor (𝓡 4) C cover (param q) s z


theorem one_smooth (q : actual962FullPiece x d n) :
    ContDiffOn ℝ ∞ (one x d n S hS hAb anchor hn w s q)
      (outgoing809NormalizedChart x d n S hn q).domain := by
  letI := CS
  exact (P043RotationNativeSourceFields.one_smooth x d S hS hAb anchor (𝓡 4) C cover
    (param q) s).mono (fun z hz =>
      P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q z hz)



#print axioms one_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapSource
end
