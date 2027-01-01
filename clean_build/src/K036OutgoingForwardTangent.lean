import K036CapColumns
import K036CapSourceOriginalRead
import K036OutgoingCapOnly
import K036IncomingCapOnly
import K036IncomingCrossEnd
import K036OutgoingCrossEnd
import K036CylinderDiagonal
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 240000

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0

/-! Original helper P043RotationOutgoingMixedCap; exact post-import bytes follow. -/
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
local instance outTangent1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance outTangent2 : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance outTangent3 : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance outTangent4 : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance outTangent5 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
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
local instance outTangent6 : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance outTangent7 : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem forward_toCap_tangent_known (s : OriginalCore S 1 R1) (p : N)
    (hp : letI := CS;(F).symm p∈O) (v : Fin 1→E4) : letI := CS;
    tangent x d S hS hAb anchor (𝓡 4) C cv (old (TC (G s))) p v=
      fN p • tensor x d n S hS hAb anchor R1 s hn w.B ((F).symm p)
        (fun a=>mfderiv (𝓡 4) J (F).symm p (v a)) := by
  letI := CS
  have hc := P043CoreCapCylinderOutgoingFieldRead.toCap_tangent
    x d n hn S hS hAb anchor w D26 delta mu delta mu (G s) p v
  have hr := P043OriginalOutgoingPhysicalForward.source_tangent_read
    x d n S hS hAb pos anchor hn w D26 R1 delta mu s ((F).symm p) hp
    (fun a=>mfderiv (𝓡 4) J (F).symm p (v a))
  exact hc.trans (congrArg (fun a : V0=>fN p • a) hr)

theorem tensor_zero_of_g (s : OriginalCore S 1 R1) (p : OutgoingCylinder x d n)
    (hg : gOutgoing x d n S hn anchor w.B p=0) :
    tensor x d n S hS hAb anchor R1 s hn w.B p=0 := by
  classical
  by_cases hp : p∈active x d n
  · let read := regularTensor x d n S hS hAb anchor R1 s ⟨p,hp⟩
    have hRead := tensor_active x d n S hS hAb anchor R1 s hn w.B ⟨p,hp⟩
    have hScale := congrArg (fun r : ℝ => r • read) hg
    have hZero : (0 : ℝ) • read = 0 := by
      apply ContinuousMultilinearMap.ext
      intro slots
      change (0 : ℝ) • read slots = (0 : V0)
      exact _root_.zero_smul ℝ (read slots)
    exact hRead.trans (hScale.trans hZero)
  · exact dif_neg hp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed

end
end SourceAssemblyPart11
end K036ReusedSlice0
