import P053KernelApplication
import K036OutgoingParameterValues
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section SourceAssemblyPart5

/-! Actual normalized outgoing cap readings of the compact inverse
column. Both zero regions are consequences of the preserved cutoff and
the compact support in the actual cap interior. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing (leftInclusion)
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037OutgoingOriginalCap P037NativeCapArrows P037Postings
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P043OriginalOutgoingCylinderTensor
open P043RotationNativeCoordinates P043RotationNativeLocalField
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D26 : GG26Data x d S hS hAb anchor)
local instance outZeroTangent1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance outZeroTangent2 : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance outZeroTangent3 : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance outZeroTangent4 : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance outZeroTangent5 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "old" => P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "data" => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor w.B hS
local notation "gN" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "frame" => initialFrame S hS hAb anchor
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance outZeroTangent6 : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance outZeroTangent7 : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "Bg" => P043RotationCompactToOutgoing.linear x d n S hS hAb anchor hn w pos hR D26

private theorem compact_cap_parameter_tangent (s : Core) (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) (v : Fin 1→E4) :
    letI := CS
    tangent x d S hS hAb anchor (𝓡 4) C cv (old (Bg s)) (param q z) v =
      localField x d S hS hAb anchor (𝓡 4) C cv (old (Bg s)) (param q) z
        (fun i => mfderiv (𝓡 4) (𝓡 4) (param q).symm (param q z) (v i)) := by
  letI := CS
  have hs := P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q z hz
  have hTangent := tangent_of_localField x d S hS hAb anchor (𝓡 4) C cv
    (old (Bg s)) (param q) (param q z) ((param q).map_source hs) v
  have hCoordinate := (param q).left_inv hs
  exact hTangent.trans (congrArg (fun coordinate : E4 =>
    localField x d S hS hAb anchor (𝓡 4) C cv (old (Bg s)) (param q) coordinate
      (fun i => mfderiv (𝓡 4) (𝓡 4) (param q).symm (param q z) (v i))) hCoordinate)


theorem compact_cap_tangent_zero_of_g (s : Core) (p : N) (hg : gN p=0) (v : Fin 1→E4) : letI := CS;
    tangent x d S hS hAb anchor (𝓡 4) C cv (old (Bg s)) p v=0 := by
  letI := CS
  by_cases hp : p∈range (leftInclusion (outgoingActualNativeOverlap x d n hn))
  · let pts := parameter_cover x d n S hS anchor hn w p hp
    let q := pts.choose
    let z := pts.choose_spec.choose
    let hz := pts.choose_spec.choose_spec.1
    let hpt := pts.choose_spec.choose_spec.2
    let hReadPt := congrArg (fun y : N => tangent x d S hS hAb anchor (𝓡 4) C cv
      (old (Bg s)) y v) hpt.symm
    have hTangent := compact_cap_parameter_tangent x d n S hS hAb pos anchor hn w hR D26 s q z hz v
    have hValue := compact_cap_local x d n S hS hAb pos anchor hn w hR D26 s q z hz
      (fun i => mfderiv (𝓡 4) (𝓡 4) (param q).symm (param q z) (v i))
    have hgC := (cap_g_read x d n S hS anchor hn w q z hz).symm.trans ((congrArg gN hpt).trans hg)
    have hScale := congrArg (fun scalar : ℝ =>
      scalar • frame ((data s).value (.inl q) z
        (fun i => mfderiv (𝓡 4) (𝓡 4) (param q).symm (param q z) (v i)))) hgC
    p053_kernel_application (hReadPt.trans (hTangent.trans (hValue.trans (hScale.trans (zero_smul ℝ _))))) []
  · exact compact_cap_tangent_zero_outside x d n S hS hAb pos anchor hn w hR D26 s p hp v

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1

theorem original_cap_tangent_zero_of_f (s : OriginalCore S 1 R1) (p : N)
    (hf : fN p=0) (v : Fin 1→E4) : letI := CS;
    tangent x d S hS hAb anchor (𝓡 4) C cv (old (Bg (Cf s))) p v=0 := by
  letI := CS
  by_cases hp : p∈range (leftInclusion (outgoingActualNativeOverlap x d n hn))
  · let pts := parameter_cover x d n S hS anchor hn w p hp
    let q := pts.choose
    let z := pts.choose_spec.choose
    let hz := pts.choose_spec.choose_spec.1
    let hpt := pts.choose_spec.choose_spec.2
    let hReadPt := congrArg (fun y : N => tangent x d S hS hAb anchor (𝓡 4) C cv
      (old (Bg (Cf s))) y v) hpt.symm
    have hfC : fC x d n S hn anchor w.B ((outgoing809NormalizedChart x d n S hn q).projection z)=0 :=
      (cap_f_read x d n S hS anchor hn w q z hz).symm.trans ((congrArg fN hpt).trans hf)
    have hTangent := compact_cap_parameter_tangent
      x d n S hS hAb pos anchor hn w hR D26 (Cf s) q z hz v
    have hDataZero := P043RotationCompactReadbacks.original_full_data_zero
      x d n S hS hAb anchor hn w pos hR R1 s (.inl q) z hz hfC
    have hLocalZero (slots : Fin 1→E4) :
        localField x d S hS hAb anchor (𝓡 4) C cv (old (Bg (Cf s))) (param q) z slots=0 := by
      have hValue := compact_cap_local x d n S hS hAb pos anchor hn w hR D26 (Cf s) q z hz slots
      have hValueZero := (congrArg (fun t => t slots) hDataZero).trans
        (ContinuousMultilinearMap.zero_apply slots)
      exact hValue.trans ((congrArg (fun value : AdjointModel =>
        gC x d n S hn anchor w.B ((outgoing809NormalizedChart x d n S hn q).projection z) •
          frame value) hValueZero).trans (by simp only [map_zero, smul_zero]))
    p053_kernel_application (hReadPt.trans (hTangent.trans (hLocalZero _))) []
  · exact compact_cap_tangent_zero_outside x d n S hS hAb pos anchor hn w hR D26 (Cf s) p hp v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed

end
end SourceAssemblyPart5
end K036ReusedSlice0
