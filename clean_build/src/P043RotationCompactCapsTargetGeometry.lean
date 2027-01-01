import P043OriginalProductCores
import P053N12OriginalActualChannels
import P043CoreCapCylinderPhysicalTarget
import P043CapOutgoingFieldRead
import P043SourceCapsAssembly
import P043OriginalOutgoingPhysicalForward
import P043OriginalIncomingPhysicalTarget
import P043N04OriginalTargetLinearityPrefixAssembly
import P043N04CapTargetAssembly
import P043N04OriginalTargetFieldProofAssembly

set_option linter.unusedSectionVars false

/-! Exact original compact-cap target geometry, isolated from its subsequent
linearity assembly. Public namespaces and complete original body are retained. -/
section P043WholeTargetAssemblyPart1
set_option maxErrors 1

/-! Preserved helper module: P043RotationCompactCapsTarget. -/
section P043N04CompactTargetAssemblyPart2


/-! The actual two-cap scalar plus genuine SD2 target column. The same
g cutoff joins the two disjoint cap families on the full compact carrier. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget
open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P037OriginalSourceSections P037PairedNative P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor) (di mi dout mout : ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
variable (si : (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di mi).TargetCore)
  (so : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 dout mout).TargetCore)

def source : SourceSection x d n S hn w.Q.D7.charts.beta QF
    (P043RotationCapSources.Index x d n) (P043RotationCapSources.index x d n S) :=
  P043RotationCapSources.union QF
    (P043RotationOutgoingPhysicalTargetSource.sourceSection x d n S hS hAb anchor hn w D26
      dout mout pos hR so)
    (P043RotationIncomingTargetSource.sourceSection n x d S hS hAb anchor hn w pos hR D26 di mi si)

theorem source_scalar_smooth (i : P043RotationCapSources.Index x d n) :
    ContDiffOn ℝ ∞ ((source x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so).scalar i)
      (normalized809Family x d n S hn w.Q.D7.charts.beta (P043RotationCapSources.index x d n S i)).domain := by
  cases i with
  | inl q => exact (P043RotationOutgoingPhysicalTargetSource.scalar_smooth x d n S hS hAb anchor hn w
      D26 dout mout pos hR so q)
  | inr a => exact (P043RotationIncomingTargetSource.scalar_smooth n x d S hS hAb anchor hn w
      D26 di mi si a).contDiffOn

theorem source_two_smooth (i : P043RotationCapSources.Index x d n) :
    ContDiffOn ℝ ∞ ((source x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so).two i)
      (normalized809Family x d n S hn w.Q.D7.charts.beta (P043RotationCapSources.index x d n S i)).domain := by
  cases i with
  | inl q => exact (P043RotationOutgoingPhysicalTargetSource.two_smooth x d n S hS hAb anchor hn w
      D26 dout mout pos hR so q)
  | inr a => exact (P043RotationIncomingTargetSource.two_smooth n x d S hS hAb anchor hn w
      D26 di mi si a).contDiffOn

theorem source_two_selfDual (i : P043RotationCapSources.Index x d n) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (P043RotationCapSources.index x d n S i)).domain) :
    calibratedHodge nativeBasis
      (sourceTensor x d n S hn anchor w hS (P043RotationCapSources.index x d n S i) z) 1
      ((source x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so).two i z)=
      (source x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so).two i z := by
  cases i with
  | inl q => exact (P043RotationOutgoingTargetSelfDual.two_selfDual x d n S hS hAb anchor hn w
      D26 dout mout pos hR so q z hz)
  | inr a => exact (P043RotationIncomingTargetSelfDual.two_selfDual x d n S hS hn anchor w
      hAb D26 di mi si a z hz)

def full : SourceSection x d n S hn w.Q.D7.charts.beta QF (Normalized809Index x d n S) id :=
  P043RotationCanonicalSection.multipliedFull w.Q.D7.charts
    (source x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so) g

theorem scalar_smooth (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ ((full x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so).scalar i)
      (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain :=
  P043RotationCanonicalSection.multipliedScalar_smooth w.Q.D7.charts w.Q.g w.Q.D5 g
    (P043RotationCompactCaps.cutoff_smooth x d n S anchor hn w)
    (P043RotationCompactCaps.support_source x d n S anchor hn w)
    (source x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    (source_scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so) i

theorem two_smooth (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ ((full x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so).two i)
      (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain :=
  P043RotationCanonicalSection.multipliedTwo_smooth w.Q.D7.charts w.Q.g w.Q.D5 g
    (P043RotationCompactCaps.cutoff_smooth x d n S anchor hn w)
    (P043RotationCompactCaps.support_source x d n S anchor hn w)
    (source x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    (source_two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so) i

theorem two_selfDual (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain) :
    calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1
      ((full x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so).two i z)=
      (full x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so).two i z :=
  P043RotationCanonicalSelfDual.multiplied x d n S hn anchor w hS
    (source x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    (source_two_selfDual x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so) g i z hz

def core : P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR :=
  P043RotationSelectedTarget.core x d n S hS hAb anchor hn w pos hR
    (full x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    (scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    (two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)
    (two_selfDual x d n S hS hAb anchor hn w pos hR D26 di mi dout mout si so)

#print axioms core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget

end
end P043N04CompactTargetAssemblyPart2

end P043WholeTargetAssemblyPart1
