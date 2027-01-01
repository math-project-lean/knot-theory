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
local instance outWeightedRead1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance outWeightedRead2 : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance outWeightedRead3 : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance outWeightedRead4 : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance outWeightedRead5 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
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
local instance outWeightedRead6 : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance outWeightedRead7 : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "Bg" => P043RotationCompactToOutgoing.linear x d n S hS hAb anchor hn w pos hR D26

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1

variable (q : actual962FullPiece x d n)
local notation "L" => P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q
variable (z0 : E4) (hp0 : (P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q).symm z0∈active x d n)
local notation "G" => P043OriginalOutgoingCylinderRegular.chart x d n L z0 hp0

theorem original_cap_band (s : OriginalCore S 1 R1) (z : E4) (hz : z∈(G).source) (v : Fin 1→E4) :
    letI := CS;
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    localField x d S hS hAb anchor (𝓡 4) C cv (old (Bg (Cf s))) (param q) z v=
      fOutgoing x d n S hn anchor w.B ((L).symm z) •
        tensor x d n S hS hAb anchor R1 s hn w.B ((L).symm z)
          (fun a=>mfderiv (𝓡 4) OutgoingNativeProductModel (L).symm z (v a)) := by
  letI := CS
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have hzD := P043OriginalOutgoingCanonicalRead.native_domain x d n S hS hn anchor w q z hz.1
  have hValue := compact_cap_local x d n S hS hAb pos anchor hn w hR D26 (Cf s) q z hzD v
  have hData := P043RotationCompactReadbacks.original_full_data
    x d n S hS hAb anchor hn w pos hR R1 s (.inl q) z hzD v
  have hRead := congrArg (fun value : AdjointModel =>
    gC x d n S hn anchor w.B ((outgoing809NormalizedChart x d n S hn q).projection z) •
      frame value) hData
  have hv : (fun a=>mfderiv (𝓡 4) OutgoingNativeProductModel (L).symm z (v a))=
      (fun _ : Fin 1=>mfderiv (𝓡 4) OutgoingNativeProductModel (L).symm z (v 0)) := by
    funext a
    rw [Subsingleton.elim a 0]
  have h := P043RotationOutgoingMixedSeam.weighted_canonical
    x d n S hS hn anchor w q z0 hp0 hAb pos hR R1 s z hz (v 0)
  have hDirections := congrArg (fun dirs =>
    fOutgoing x d n S hn anchor w.B ((L).symm z) •
      tensor x d n S hS hAb anchor R1 s hn w.B ((L).symm z) dirs) hv.symm
  exact hValue.trans (hRead.trans (h.trans hDirections))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed

end
end SourceAssemblyPart5
end K036ReusedSlice0
