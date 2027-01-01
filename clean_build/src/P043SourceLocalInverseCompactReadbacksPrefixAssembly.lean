import P043SumElimPointwiseTransport
import P043SumElimTransport
import P043ProductSumElimPointwiseTransport
import P043CapProductUnionOneOperationTransport
import P043SourceCapsAssembly
import P043CapOutgoingFieldRead
import P043SourceLocalInverseFullDataLinearityPrefixAssembly
import P043SourceLocalInversePrefixAssembly01

set_option linter.unusedSectionVars false


section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactReadbacks; exact post-import bytes follow. -/
section SourceAssemblyPart9

/-! Bundled actual compact forward and inverse columns on the same Paired/Q/B. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactReadbacks
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29



variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)

p043_full_data_linearity_observe "compact_readbacks_001_original_full_one"
theorem original_full_one (s : OriginalCore S 1 R1)
    (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain) :
    (P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
      (P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1 s)).one i z=
        P043RotationCompactOriginal.one x d n S hn anchor w hS hAb pos hR R1 s i z :=
  P043RotationSelectedRoundtrip.full_one x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
    w.Q.g w.Q.D5 (P043RotationCompactOriginal.one x d n S hn anchor w hS hAb pos hR R1 s)
    (P043RotationCompactOriginal.one_smooth x d n S hn anchor w hS hAb pos hR R1 s)
    (P043RotationCompactOriginal.one_covariant x d n S hn anchor w hS hAb pos hR R1 s)
    univ isCompact_univ (fun _ _ _ hp=>False.elim (hp (mem_univ _))) i z hz

p043_full_data_linearity_observe "compact_readbacks_002_caps_full_one"
theorem caps_full_one
    (si : P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)
    (so : P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1)
    (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain) :
    (P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
      (P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 si so)).one i z=
        P043RotationCompactCaps.one x d n S hS hAb anchor hn w pos hR D26 si so i z :=
  P043RotationSelectedRoundtrip.full_one x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
    w.Q.g w.Q.D5 (P043RotationCompactCaps.one x d n S hS hAb anchor hn w pos hR D26 si so)
    (P043RotationCompactCaps.one_smooth x d n S hS hAb anchor hn w pos hR D26 si so)
    (P043RotationCompactCaps.one_covariant x d n S hS hAb anchor hn w pos hR D26 si so)
    univ isCompact_univ (fun _ _ _ hp=>False.elim (hp (mem_univ _))) i z hz

#print axioms original_full_one
#print axioms caps_full_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactReadbacks

end
end SourceAssemblyPart9


end P043SourceLocalInverseAssemblyPart1
