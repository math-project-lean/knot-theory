import SelectedOutput
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1030000
set_option maxRecDepth 9600
open Set Function Filter Topology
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D28 : GG28Data x d n S hS hAb anchor hn D7)
  (D29 : GG29Data x d n S hS hAb anchor hn D7 D28)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "R" => D29.tensor.ordered
local notation "O[" q "]" => NativeCompactCore.Core D7.native
  (fun i => NativeOrdered 4 q (F i)) ((R) q).toNativeLinearTransport

variable (H : NativeHodgeTwoData D7.native (selectedFibre x d n S hS hAb anchor hn D7))
   (s : ActualNativeCores.Target D7.native (selectedFibre x d n S hS hAb anchor hn D7)
     D28.native (D29.tensor.alternating 2) H (D29.tensor.ordered 0))

local notation "sel" => sectionOut x d n S hS hAb anchor hn D7 D28 D29 H s

def full : SourceSection x d n S hn D7.charts.beta D29.ordinary.family
    (Normalized809Index x d n S) id := P043RotationCanonicalSection.fullSection (sel)

local notation "outF" => full x d n S hS hAb anchor hn D7 D28 D29 H s
variable (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g D7.charts.beta)
include g D5 in
theorem full0_smooth (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ ((outF).scalar i)
      (normalized809Family x d n S hn D7.charts.beta i).domain :=
  (P043RotationCanonicalSection.canonicalScalar_smooth (sel) (smooth0 x d n S hS hAb anchor hn D7 D28 D29 H s) i).mono
    (fun z hz => P043RotationSelectedSource.sourceDomain_all x d n S hn D7 g D5 i z hz)

include g D5 in
theorem full2_smooth (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ ((outF).two i)
      (normalized809Family x d n S hn D7.charts.beta i).domain :=
  (P043RotationCanonicalSection.canonicalTwo_smooth (sel) (smooth2 x d n S hS hAb anchor hn D7 D28 D29 H s) i).mono
    (fun z hz => P043RotationSelectedSource.sourceDomain_all x d n S hn D7 g D5 i z hz)

def data0 : P043RotationFullOrderedSection.Data D29.ordinary.family 0 :=
  P043RotationFullOrderedSection.scalar (outF) (full0_smooth x d n S hS hAb anchor hn D7 D28 D29 H s g D5)

def data2 : P043RotationFullOrderedSection.Data D29.ordinary.family 2 :=
  P043RotationFullOrderedSection.two (outF) (full2_smooth x d n S hS hAb anchor hn D7 D28 D29 H s g D5)

#print axioms full
#print axioms full0_smooth
#print axioms full2_smooth
#print axioms data0
#print axioms data2
end Knot036.SelectedOutput
end
