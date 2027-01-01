import K036OutgoingKnownCap
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 240000

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0

/-! Original helper P043RotationOutgoingMixedCap; the chart argument is generalized over the cover and posting. -/
section SourceAssemblyPart11

/-! The actual outgoing cap mixed identity. Equality is proved from the
original tensor on the real transition band, with both cutoff zero
regions handled pointwise, then extended through the branch axis. -/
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
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (delta mu : ℝ)
local instance capMixed1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance capMixed2 : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance capMixed3 : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance capMixed4 : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance capMixed5 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "old" => P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor w.B hS
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor w.B hS
local notation "gN" => P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS
local notation "O" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "J" => OutgoingNativeProductModel
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "Bg" => P043RotationCompactToOutgoing.linear x d n S hS hAb anchor hn w pos hR D26
local notation "G" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "TC" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance capMixed6 : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance capMixed7 : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

universe v
private theorem of_tangent_match
    {M : Type v} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M]
    {ι : Type v}
    (charts : ι → PartialDiffeomorph (𝓡 4) (𝓡 4) M E4 ∞)
    (covers : ∀ p : M, ∃ i, p ∈ (charts i).source)
    {U : Type*} [TopologicalSpace U]
    (posting : OpenPartialHomeomorph U M) (knownSet : Set U) (cutoff : M → ℝ)
    (hSupport : tsupport cutoff ⊆ posting.target) (hDense : Dense knownSet)
    (left right : P043RotationNativeCoordinates.OrderedCore x d S hS hAb anchor
      (𝓡 4) charts covers 1)
    (hl : ∀ p : M, cutoff p = 0 → ∀ v : Fin 1 → E4,
      tangent x d S hS hAb anchor (𝓡 4) charts covers left p v = 0)
    (hr : ∀ p : M, cutoff p = 0 → ∀ v : Fin 1 → E4,
      tangent x d S hS hAb anchor (𝓡 4) charts covers right p v = 0)
    (hknown : ∀ p : M, p ∈ posting.target → posting.symm p ∈ knownSet →
      ∀ v : Fin 1 → E4,
      tangent x d S hS hAb anchor (𝓡 4) charts covers left p v =
      tangent x d S hS hAb anchor (𝓡 4) charts covers right p v) : left = right := by
  apply NativeCompactCore.ext_on
  intro i z hz
  let p := (charts i).symm z
  by_cases hf : cutoff p=0
  · apply ContinuousMultilinearMap.ext
    intro v
    have hLeft := tangent_chart x d S hS hAb anchor (𝓡 4) charts covers left i z hz v
    have hRight := tangent_chart x d S hS hAb anchor (𝓡 4) charts covers right i z hz v
    let slots := fun a : Fin 1 => mfderiv (𝓡 4) (𝓡 4) (charts i).symm z (v a)
    have hZeroLeft := hl p hf slots
    have hZeroRight := hr p hf slots
    exact hLeft.symm.trans (hZeroLeft.trans (hRight.symm.trans hZeroRight).symm)
  have hpF : p ∈ posting.target := hSupport (subset_tsupport _ hf)
  let H := posting.trans (charts i).toOpenPartialHomeomorph
  have hzH : z∈H.target := ⟨hz,hpF⟩
  have hd := KnotHolonomy.P043OriginalEndRegularDensity.chart_dense
    H knownSet hDense H.target H.open_target (Subset.refl _)
  have ha : ContinuousOn (fun y=>left.val i y) H.target :=
    (NativeCompactCore.core_smooth left i).continuousOn.mono (fun _ hy=>hy.1)
  have hb : ContinuousOn (fun y=>right.val i y) H.target :=
    (NativeCompactCore.core_smooth right i).continuousOn.mono (fun _ hy=>hy.1)
  have he : EqOn (fun y=>left.val i y) (fun y=>right.val i y)
      (H.target∩(H.target∩H.symm⁻¹' knownSet)) := by
    intro y hy
    apply ContinuousMultilinearMap.ext
    intro v
    have hLeft := tangent_chart x d S hS hAb anchor (𝓡 4) charts covers
      left i y hy.1.1 v
    have hRight := tangent_chart x d S hS hAb anchor (𝓡 4) charts covers
      right i y hy.1.1 v
    let slots := fun a : Fin 1 => mfderiv (𝓡 4) (𝓡 4) (charts i).symm y (v a)
    exact hLeft.symm.trans ((hknown ((charts i).symm y) hy.1.2 hy.2.2 slots).trans hRight)
  exact he.of_subset_closure ha hb inter_subset_left hd hzH

theorem cap_from_original (s : OriginalCore S 1 R1) : Bg (Cf s)=TC (G s) := by
  letI := CS
  suffices hRead : old (Bg (Cf s)) = old (TC (G s)) by
    p053_kernel_application (P043RotationCapPhysicalReadbacks.outgoing_oldCore_injective
      x d n S hS hAb anchor hn w D26 (r := 1)) [Bg (Cf s), TC (G s), hRead]
  p053_kernel_application (of_tangent_match x d n S hS hAb anchor
    C cv (F).toOpenPartialHomeomorph O fN)
    [P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor w.B hS,
     P043OriginalOutgoingCylinderLocal.known_dense x d n S hS anchor hn w,
     old (Bg (Cf s)), old (TC (G s)),
     original_cap_tangent_zero_of_f x d n S hS hAb pos anchor hn w hR D26 R1 s,
     P043CoreCapCylinderOutgoingFieldRead.toCap_zero
       x d n hn S hS hAb anchor w D26 delta mu delta mu (G s),
     cap_from_original_known x d n S hS hAb pos anchor hn w hR D26 R1 delta mu s]

#print axioms cap_from_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed

end
end SourceAssemblyPart11
end K036ReusedSlice0
