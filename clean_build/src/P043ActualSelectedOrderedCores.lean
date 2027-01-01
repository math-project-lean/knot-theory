import P043RotationSelectedOrdered
import P043RotationAlternatingCore
import P043RotationHodgePostcompose
import P043RotationSelectedTargetMetric
import P053N12OriginalClosedChannel

/-! Actual same-Q selected scalar and genuine self-dual two-form cores.
The alternating projection is the identity on every source two-form; the
metric and Hodge are the original N11 compact channel's literal fields. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections P043RotationFullOrderedSection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
open P030ExactHodge P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance selectedTargetAttachmentTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance selectedTargetAttachmentCompactSpace : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7


variable (s : SourceSection x d n S hn w.Q.D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id)
variable (h0 : ∀i,ContDiffOn ℝ ∞ (s.scalar i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (h2 : ∀i,ContDiffOn ℝ ∞ (s.two i)
    (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)

def scalarCore : P043RotationSelectedOrdered.Core x d n S hS hAb anchor hn
    w.Q.D7 (P).D28 (P).D29 0 :=
  P043RotationSelectedOrdered.core x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29
    (P043RotationFullOrderedSection.scalar s h0) univ isCompact_univ
    (fun _ _ _ hp=>False.elim (hp (mem_univ _)))

def orderedTwo : P043RotationSelectedOrdered.Core x d n S hS hAb anchor hn
    w.Q.D7 (P).D28 (P).D29 2 :=
  P043RotationSelectedOrdered.core x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29
    (P043RotationFullOrderedSection.two s h2) univ isCompact_univ
    (fun _ _ _ hp=>False.elim (hp (mem_univ _)))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
