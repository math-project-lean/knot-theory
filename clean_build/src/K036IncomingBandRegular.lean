import P053KernelApplication
import K036CapSourceOriginalRead
import K036IncomingCapSquare
import K036OutgoingCapSquare
import K036LocalOutgoingBand
import K036LocalPhysicalSquare
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
private theorem frame_nested_smul {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (frame : E ≃ₗᵢ[ℝ] G) (a b : ℝ) (v : G) :
    frame (a • b • frame.symm v) = a • b • v := by
  rw [map_smul,map_smul,LinearIsometryEquiv.apply_symm_apply]

section SourceAssemblyPart12


/-! The incoming original-from-cap mixed identity on the actual open
transition band. Both columns use the preserved canonical cap reading,
the original connection frame, and the true posting derivative. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037IncomingAuxiliary P037IncomingGeometry P037MetricGluing P026Ordinary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor P043OriginalIncomingInverseGeometry
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (delta mu : ℝ)
local instance inCapRegular1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "CS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "IC" => P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26
local notation "OC" => P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Cg" b => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 b (0:OC)
local notation "GI" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "L" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "R" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "fZ" => fIncoming x d n S hn anchor w.B
local notation "gZ" => gIncoming x d n S hn anchor w.B
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance inCapRegular2 : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance inCapRegular3 : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "frame" => initialFrame S hS hAb anchor

set_option maxHeartbeats 3200000 in
theorem backward_cap_regular (b : IC) (a0 : incomingCapBall) (z0 : E4)
    (hp0 : (L).symm z0∈active) (z : E4)
    (hz : z∈(P043OriginalIncomingCylinderRegular.chart L z0 hp0).source)
    (hf : fZ ((L).symm z)≠0) (v : E4) :
    regularTensor x d n S hS hAb anchor hR tau R1 (Af (Cg b))
      (P043OriginalIncomingCylinderRegular.chart L z0 hp0 z)
      (fun _=>mfderiv (𝓡 4) SphereTimeModel (L).symm z v)=
      fZ ((L).symm z) • gZ ((L).symm z) • b.val () z (fun _=>v) := by
  let i : Normalized809Index x d n S := .inr (.inl a0)
  have hzD := P043OriginalIncomingCanonicalRead.native_domain x d n S hn anchor w a0 z hz.1
  have hF := P043RotationIncomingMixedSeam.cutoff_f x d n S hn anchor w a0 z0 hp0 z hz
  have hGcut := P043RotationIncomingMixedSeam.cutoff_g x d n S hn anchor w a0 z0 hp0 z hz
  have hfC : fC x d n S hn anchor w.B ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)≠0 :=
    fun h => hf (hF.symm.trans h)
  have hCanonical := congrArg (fun T : E4→L[ℝ]AdjointModel => T v)
    (P043RotationCompactInverseCanonicalRead.canonical_read_of_f
      x d n S hS hAb anchor hn w pos hR (Cg b) R1 i z hzD hfC)
  have hData := P043RotationCompactToOriginal.fullData_read
    x d n S hS hAb anchor hn w pos hR (Cg b) i z (fun _=>v)
  have hForward := P043RotationCompactCapsRoundtrip.forward_data_incoming
    x d n S hS hAb anchor hn w pos hR D26 b (0:OC) a0 z hzD (fun _=>v)
  let fProj := fC x d n S hn anchor w.B ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)
  let gProj := gC x d n S hn anchor w.B ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)
  let field := b.val () z (fun _=>v)
  have hNative := P043OriginalIncomingCanonicalRead.canonical_native
    x d n S hn anchor w a0 z0 hp0 hS hAb pos hR R1 (Af (Cg b)) tau z hz v
  have hValue := hCanonical.trans (congrArg (fun a : AdjointModel => fProj • a) (hData.symm.trans hForward))
  exact hNative.symm.trans
    ((congrArg frame hValue).trans
      ((frame_nested_smul frame fProj gProj field).trans
        (congrArg₂ (fun a c : ℝ => a • c • field) hF hGcut)))


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed

end
end SourceAssemblyPart12

