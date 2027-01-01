import K036IncomingBandRegular
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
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
local instance inNativeBand1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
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
local instance inNativeBand2 : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance inNativeBand3 : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "frame" => initialFrame S hS hAb anchor

theorem backward_cap_native_band (b : IC) (p : active)
    (hf : fZ p.val≠0) (hg : gZ p.val≠0) (v : Model 3×ℝ) :
    regularTensor x d n S hS hAb anchor hR tau R1 (Af (Cg b)) p (fun _=>v)=
      fZ p.val • gZ p.val • b.val () (L p.val)
        (fun _=>mfderiv SphereTimeModel (𝓡 4) L p.val v) := by
  have hpL := P043RotationIncomingMixedSeam.cylinder_overlap x d n S hn anchor w p.val hf hg
  let z := L p.val
  have hzL : z∈(L).target := (L).map_source hpL
  have hp0 : (L).symm z∈active := 
    Eq.mpr (congrArg (fun t : IncomingCylinder => t ∈ active) ((L).left_inv hpL)) p.property
  let G := P043OriginalIncomingCylinderRegular.chart L z hp0
  have hzG : z∈G.source := P043OriginalIncomingCylinderRegular.chart_mem L z hzL hp0
  have hG : G z=p := by
    apply Subtype.ext
    exact (P043OriginalIncomingCylinderRegular.chart_read L z hp0 z hzG).trans ((L).left_inv hpL)
  have hdG : mfderiv (𝓡 4) SphereTimeModel (L).symm z
      (mfderiv SphereTimeModel (𝓡 4) L p.val v)=v :=
    partial_right_tangent (𝓡 4) SphereTimeModel (L).symm p.val hpL v
  have hLeft : (L).symm z=p.val := (L).left_inv hpL
  have hf0 : fZ ((L).symm z)≠0 := fun h => hf ((congrArg fZ hLeft).symm.trans h)
  let a0 : incomingCapBall := ⟨0,by simp [incomingCapBall, Metric.mem_ball, dist_zero_right]⟩
  have h := backward_cap_regular x d n S hS hAb pos anchor hR tau hn w D26 R1 b a0 z hp0 z hzG hf0
    (mfderiv SphereTimeModel (𝓡 4) L p.val v)
  let hReturn := congrArg₂ (fun q : active => fun t : Model 3 × ℝ =>
    regularTensor x d n S hS hAb anchor hR tau R1 (Af (Cg b)) q (fun _ => t)) hG hdG
  let hRight := congrArg (fun t : IncomingCylinder =>
    fZ t • gZ t • b.val () z (fun _ => mfderiv SphereTimeModel (𝓡 4) L p.val v)) hLeft
  p053_kernel_application (hReturn.symm.trans (h.trans hRight)) []

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed

end
end SourceAssemblyPart12

