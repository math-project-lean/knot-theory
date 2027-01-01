import P053KernelApplication
import P043SourceLocalInversePrefixAssembly02
import K036ColumnFullData
import P043SourceLocalInversePhysical029_032
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section SourceAssemblyPart7

/-! A single actual outgoing cap has zero canonical reading in every
normalized chart whose projection is outside that physical cap image. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapOnly
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.Outgoing809
open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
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
local notation "IC" => P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26
variable (s : P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1)
local notation "src" => P043RotationCompactCaps.source x d n S hS hAb anchor hn w pos hR D26 (0:IC) s
local notation "Cg" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 (0:IC) s
local notation "data" => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR Cg
local notation "proj" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection
local notation "dom" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain
local notation "inc" => P043RotationActualCapSupports.outgoing x d n S

set_option synthInstance.maxHeartbeats 400000 in
theorem incoming_zero (q : incomingCapBall) (z : E4) :
    P043RotationIncomingCapSource.one n x d S hS hAb anchor D26 (0:IC) q z=0 := by
  have h := P043RotationCapSourceLinearity.incoming_smul x d n S hS hAb anchor D26 0 (0:IC) q z
  have hCoreZero : (0 : ℝ) • (0 : IC) = 0 := zero_smul ℝ _
  have hOne := congrArg (fun core : IC =>
    P043RotationIncomingCapSource.one n x d S hS hAb anchor D26 core q z) hCoreZero
  let read : E4 →L[ℝ] AdjointModel :=
    P043RotationIncomingCapSource.one n x d S hS hAb anchor D26 (0 : IC) q z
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
      exfalso
      apply hp
      refine ⟨GG40OutgoingAuxiliary.outgoingNativeInteriorToPhysical x d n
        (P037NativeCapArrows.outgoingParameter x d n hn S q (A.base z)),?_⟩
      have hz := A.target (A.base.map_source hA)
      have he := P043RotationOutgoingInterior.parameter_projection x d n hn S q (A.base z) hz
      exact he.symm.trans (A.projection z hA)
    | inr a =>
      apply ContinuousLinearMap.ext
      intro v
      have hFixed := congrArg (fun L : E4→L[ℝ]AdjointModel => L v)
        (canonicalOne_eqOn_fixed src (.inr a) A hA)
      have hZero := congrArg
        (fun L : E4→L[ℝ]AdjointModel => L (fderiv ℝ A.base z v))
        (incoming_zero x d n S hS hAb anchor D26 a (A.base z))
      have hRead := congrArg
        (fun value : AdjointModel =>
          ((originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z).symm value)
        hZero
      exact hFixed.trans (hRead.trans
        (map_zero ((originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z).symm))
  · exact one_zero src i z hs

theorem fullData_zero_outside (i : Normalized809Index x d n S) (z : E4) (hz : z∈dom i)
    (hp : (proj i) z∉range inc) : (data).value i z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  let hData := P043RotationCompactReadbacks.caps_full_data x d n S hS hAb anchor hn w pos hR D26 (0:IC) s i z hz v
  let hValue := congrArg (fun L : E4 →L[ℝ] AdjointModel => L (v 0))
    (canonical_zero_outside x d n S hS hAb anchor hn w pos hR D26 s i z hp)
  let r := P043RotationPhysicalCutoff.gC x d n S hn anchor w.B ((proj i) z)
  let hZero := congrArg (fun a : AdjointModel => r • a)
    (hValue.trans (ContinuousLinearMap.zero_apply (v 0)))
  p053_kernel_application (hData.trans (hZero.trans (smul_zero r))) []

#print axioms canonical_zero_outside
#print axioms fullData_zero_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapOnly

end
end SourceAssemblyPart7
end K036ReusedSlice0
