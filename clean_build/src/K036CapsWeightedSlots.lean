import K036FullSelectedSlots
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice1

/-! Original helper P043RotationCompactDiagonal; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The actual compact diagonal of R Rinv. Each inverse factory reads as
the original fC or gC times the same full selected field. Full-arrow
transport and the actual cutoff circle identity close the whole core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactDiagonal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
attribute [local instance] compactSlotTopology
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "full" s => P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s
local notation "data" s => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "proj" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection
local notation "dom" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)

theorem caps_one_inverse (s : Core) (a : incomingCapBall)
    (i : Normalized809Index x d n S) (z : E4) (hz : z∈dom i) :
    P043RotationCompactCaps.one x d n S hS hAb anchor hn w pos hR D26
      (P043RotationCompactToIncoming.core x d n S hS hAb anchor hn w pos hR D26 s a)
      (P043RotationCompactToOutgoing.core x d n S hS hAb anchor hn w pos hR D26 s) i z=
      g ((proj i) z) • g ((proj i) z) • (full s).one i z := by
  refine P043RotationCanonicalSection.multipliedOne_weighted w.Q.D7.charts _ (full s) g g ?_ ?_ i z hz
  · intro j y hy
    apply ContinuousLinearMap.ext
    intro v
    cases j with
    | inl q =>
      change (P043RotationOutgoingPhysicalSource.sourceSection x d n S hS hAb anchor hn w D26 pos hR
        (P043RotationCompactToOutgoing.core x d n S hS hAb anchor hn w pos hR D26 s)).one q y v=
          g ((proj (.inl q)) y) • (full s).one (.inl q) y v
      have hSource := P043RotationCompactToOutgoing.source_one_read
        x d n S hS hAb anchor hn w pos hR D26 s q y hy v
      have hData := data_read x d n S hS hAb anchor hn w pos hR s (.inl q) y
        (fun _ : Fin 1 => v)
      exact hSource.trans (congrArg (fun colour : AdjointModel =>
        g ((proj (.inl q)) y) • colour) hData)
    | inr b =>
      change (P043RotationIncomingCapSource.sourceSection n x d S hS hAb anchor hn w pos hR D26
        (P043RotationCompactToIncoming.core x d n S hS hAb anchor hn w pos hR D26 s a)).one b y v=
          g ((proj (.inr (.inl b))) y) • (full s).one (.inr (.inl b)) y v
      have hSource := P043RotationCompactToIncoming.source_one_read
        x d n S hS hAb anchor hn w pos hR D26 s a b y hy v
      have hData := data_read x d n S hS hAb anchor hn w pos hR s (.inr (.inl b)) y
        (fun _ : Fin 1 => v)
      exact hSource.trans (congrArg (fun colour : AdjointModel =>
        g ((proj (.inr (.inl b))) y) • colour) hData)
  · exact P043RotationCompactCaps.support_source x d n S anchor hn w
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactDiagonal

end
end SourceAssemblyPart3
end K036ReusedSlice1
