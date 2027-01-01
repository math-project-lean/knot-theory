import P043ChannelEnergyIncomingChart
import P043ChannelEnergyOutgoingOrdered
/-! Preserved helper: P043GlobalSelectedSourceEnergy. -/
section P043GlobalChannelEnergyAssemblyPart4


/-! Reconstructing the unchanged selected source on its full normalized
family and selecting it back preserves every actual core field. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSelectedSourceEnergy
open Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043NativeTensorAlgebra NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
def fullData
    (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) :=
  P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s

#print axioms fullData

variable (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
  (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
  (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)

local notation "family" => fullData x d n S hn anchor w hS hAb pos hR s

/-- The unchanged original selected-chart readback, independently checked before the final core equality. -/
def full_source_readback (i : w.Q.D7.native.Chart) (z : E4)
    (hz : z∈w.Q.D7.native.domain i) (v : Fin 1→E4) :=
  let src := P043RotationSelectedSource.sourceSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s
  let hOrdered := P043RotationFullOrderedSection.one_read
    (P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s)
    (P043RotationSelectedSource.full_one_smooth x d n S hS hAb anchor hn w.Q.D7
      (D).D28 (D).D29 s w.Q.g w.Q.D5)
    (w.Q.D7.charts.finite.index i) z v
  let hOwnDomain := P043RotationCanonicalSection.sourceDomain_own
    (index := w.Q.D7.charts.finite.index)
    w.Q.D7.charts w.Q.g w.Q.D5 i z hz
  let hCanonicalSource := P043RotationCanonicalSection.one_on_source src i z hOwnDomain
  let hSource := congrArg (fun L : E4→L[ℝ]AdjointModel => L (v 0)) hCanonicalSource
  let hSelected := P043RotationSelectedSource.one_apply
    x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s i z (v 0)
  let hSlots : (fun _ : Fin 1=>v 0)=v := by
    funext k
    exact congrArg v (Subsingleton.elim 0 k)
  let hInput := congrArg
    (fun vv : Fin 1→E4=>selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i (s.val i z vv))
    hSlots
  (hOrdered.trans (hSource.trans (hSelected.trans hInput))).symm

#print axioms full_source_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSelectedSourceEnergy

end
end P043GlobalChannelEnergyAssemblyPart4
