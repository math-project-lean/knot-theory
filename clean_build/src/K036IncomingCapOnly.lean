import P053KernelApplication
import P043SourceLocalInversePrefixAssembly02
import K036ColumnFullData
import P043SourceLocalInversePhysical029_032
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section SourceAssemblyPart6

/-! A single incoming cap contributes zero in every normalized chart
whose physical projection is outside the actual incoming cap image.
This is a property of the original canonical extension itself. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapOnly
open Geometry.GG02.Outgoing809
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections
open P043RotationCanonicalSection P026FullBundle P026FullFamilyGroupoid
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (s : P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)
local notation "OC" => P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1
local notation "src" => P043RotationCompactCaps.source x d n S hS hAb anchor hn w pos hR D26 s (0:OC)
local notation "Cg" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 s (0:OC)
local notation "data" => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR Cg
local notation "proj" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection
local notation "dom" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain
local notation "inc" => P043RotationActualCapSupports.incoming x d n S

set_option synthInstance.maxHeartbeats 400000 in
theorem outgoing_zero (q : actual962FullPiece x d n) (z : E4) :
    (P043RotationOutgoingPhysicalSource.sourceSection x d n S hS hAb anchor hn w D26 pos hR (0:OC)).one q z=0 := by
  have h := P043RotationCapSourceLinearity.outgoing_smul x d n S hS hAb anchor hn w D26 pos hR
    0 (0:OC) q z
  have hCoreZero : (0 : ℝ) • (0 : OC) = 0 := zero_smul ℝ _
  have hOne := congrArg (fun core : OC =>
    (P043RotationOutgoingPhysicalSource.sourceSection x d n S hS hAb anchor hn w D26 pos hR core).one q z)
    hCoreZero
  let read : E4 →L[ℝ] AdjointModel :=
    (P043RotationOutgoingPhysicalSource.sourceSection x d n S hS hAb anchor hn w D26 pos hR (0 : OC)).one q z
  have hScaleZero : (0 : ℝ) • read = (0 : E4 →L[ℝ] AdjointModel) := by
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℝ) • read v = (0 : AdjointModel)
    exact zero_smul ℝ (read v)
  exact hOne.symm.trans (h.trans hScaleZero)

theorem canonical_zero_outside (i : Normalized809Index x d n S) (z : E4)
    (hp : (proj i) z∉range inc) : canonicalOne src i z=0 := by
  classical
  by_cases hs : z∈sourceDomain (hn:=hn) (β:=w.Q.D7.charts.beta) (P043RotationCapSources.index x d n S) i
  · obtain ⟨j,A,hA⟩ := hs
    cases j with
    | inl q =>
      apply ContinuousLinearMap.ext
      intro v
      have hFixed := congrArg (fun L : E4→L[ℝ]AdjointModel => L v)
        (canonicalOne_eqOn_fixed src (.inl q) A hA)
      have hZero := congrArg
        (fun L : E4→L[ℝ]AdjointModel => L (fderiv ℝ A.base z v))
        (outgoing_zero x d n S hS hAb anchor hn w pos hR D26 q (A.base z))
      have hRead := congrArg
        (fun value : AdjointModel =>
          ((originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z).symm value)
        hZero
      exact hFixed.trans (hRead.trans
        (map_zero ((originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z).symm))
    | inr a =>
      exfalso
      apply hp
      refine ⟨incomingNativeBallMap n (incoming863InverseChart a (A.base z)),?_⟩
      change (normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inl a))).projection (A.base z)=(proj i) z
      exact A.projection z hA
  · exact one_zero src i z hs

theorem fullData_zero_outside (i : Normalized809Index x d n S) (z : E4) (hz : z∈dom i)
    (hp : (proj i) z∉range inc) : (data).value i z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  let hData := P043RotationCompactReadbacks.caps_full_data x d n S hS hAb anchor hn w pos hR D26 s (0:OC) i z hz v
  let hValue := congrArg (fun L : E4 →L[ℝ] AdjointModel => L (v 0))
    (canonical_zero_outside x d n S hS hAb anchor hn w pos hR D26 s i z hp)
  let r := P043RotationPhysicalCutoff.gC x d n S hn anchor w.B ((proj i) z)
  let hZero := congrArg (fun a : AdjointModel => r • a)
    (hValue.trans (ContinuousLinearMap.zero_apply (v 0)))
  p053_kernel_application (hData.trans (hZero.trans (smul_zero r))) []

#print axioms canonical_zero_outside
#print axioms fullData_zero_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapOnly

end
end SourceAssemblyPart6
end K036ReusedSlice0
