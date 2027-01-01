import OutgoingRetainedBand

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.SelectedOutput

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing (leftInclusion)
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037OutgoingOriginalCap P037NativeCapArrows P037Postings P037MetricGluing
open P037BandPoints P037FullOriginalCapCenters P026Ordinary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043RotationPhysicalCutoff P043OriginalOutgoingCylinderTensor
open P043RotationNativeCoordinates P043RotationNativeLocalField

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (hn : 0 < n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction) [NeZero n]
  {r : ℕ}
  (v : P043RotationFullOrderedSection.Data
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) r)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : NormedAddCommGroup (InitialFibre x d S hS hAb anchor) :=
  P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ (InitialFibre x d S hS hAb anchor) :=
  P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "oModel" => OutgoingNativeProductModel
local notation "capCharts" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "capCover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "capParam" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "post" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor w.B hS
local notation "fZ" => fOutgoing x d n S hn anchor w.B
local notation "gZ" => gOutgoing x d n S hn anchor w.B
local notation "initial" => initialFrame S hS hAb anchor
local notation "retained" => retain x d n S hS hAb anchor hn w pos hR v R
local notation "cap" => capOld x d n S hS hAb anchor hn w pos hR v
local notation "capTangent" => tangent x d S hS hAb anchor (𝓡 4) capCharts capCover cap

local notation "cylCharts" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cylCover" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "regularSet" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "originalCore" => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w R retained
local notation "capCore" => Knot036.Atlas.runLinear
  (P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor w.B r) cap
local notation "cylTangent" => tangent x d S hS hAb anchor oModel cylCharts cylCover
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor w.B hS
local notation "capInterior" => leftInclusion (outgoingActualNativeOverlap x d n hn)

private theorem to_cylinder_tangent (p : OutgoingCylinder x d n) (u : Fin r → BoundaryCoord × ℝ) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    cylTangent capCore p u =
      fZ p • capTangent (post p) (fun j => mfderiv oModel (𝓡 4) post p (u j)) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  k036_done P043PartialCopyReadbacks.pairedCore_tangent x d S hS hAb anchor
    (𝓡 4) oModel capCharts capCover cylCharts cylCover post cap fZ fN
    (outgoing_f_smooth x d n S hn anchor w.B hS)
    (P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor w.B hS)
    (P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor w.B hS)
    (P043CoreCapCylinderOutgoing.match_source x d n S hn hS anchor w.B) p u

private theorem cap_tangent_zero (p : ActualOutgoingAuxiliaryNativeCap x d n hn)
    (hg : P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS p = 0)
    (u : Fin r → E4) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    capTangent p u = 0 := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  by_cases hp : p ∈ range capInterior
  · have hc := right_cover x d n S hS anchor hn w p hp
    let q := hc.choose
    let z := hc.choose_spec.choose
    have hz := hc.choose_spec.choose_spec.1
    have he : capParam q z = p := hc.choose_spec.choose_spec.2
    have hMove := congrArg (fun y => capTangent y u) he
    have hg' := (congrArg (P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS) he).trans hg
    let A := capParam q
    have hs := P043RotationOutgoingCapParameter.parameter_source x d n hn S anchor w.B hS q z hz
    let slots : Fin r → E4 := fun a => mfderiv (𝓡 4) (𝓡 4) A.symm (A z) (u a)
    have hRead := tangent_of_localField x d S hS hAb anchor (𝓡 4) capCharts capCover cap A
      (A z) (A.map_source hs) u
    have hPoint := congrArg (fun y : E4 =>
      localField x d S hS hAb anchor (𝓡 4) capCharts capCover cap A y slots) (A.left_inv hs)
    have hLocal := capOld_read x d n S hS hAb anchor hn w pos hR v q z hz slots
    have hG := (P043RotationOutgoingMixed.cap_g_read x d n S hS anchor hn w q z hz).symm.trans hg'
    let value := initial (v.value (.inl q) z slots)
    have hZero := (congrArg (fun c : ℝ => c • value) hG).trans (zero_smul ℝ value)
    k036_done hMove.symm.trans (hRead.trans (hPoint.trans (hLocal.trans hZero)))
  · k036_done capOld_zero x d n S hS hAb anchor hn w pos hR v p hp u

private theorem cross_eval_zero {E V : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    {t : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V} (h : t = 0) (u : Fin r → E) :
    t u = 0 :=
  (congrArg (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V => m u) h).trans
    (ContinuousMultilinearMap.zero_apply u)

private theorem retained_tensor_zero (p : P043OriginalOutgoingCylinderTensor.active x d n)
    (hf : fOutgoing x d n S hn anchor w.B p.val = 0) (u : Fin r → BoundaryCoord × ℝ) :
    regularTensor x d n S hS hAb anchor R retained p u = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hp := point_eq_source x d n S p
  have hEnd := outgoing_f_read x d n S hn anchor w.B (p.val.1, ⟨p.val.2, p.property.2⟩)
  have hF : fA x d n S hn anchor w.B (point x d n S p).val = 0 := by
    k036_done (congrArg (fun q : Complement S.completion => fA x d n S hn anchor w.B q.val) hp).trans
      (hEnd.symm.trans hf)
  let betaEq := w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
  let family := originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
  let t := P043RotationTensorPhysical.tensor x d n S hn w.B.D.charts
    (P043RotationBetaTransport.family betaEq family)
    (P043RotationBetaTransport.ordered betaEq family v) (point x d n S p)
  have hRet := congrFun (retain_physical x d n S hS hAb anchor hn w pos hR v R) (point x d n S p)
  have hZero : physicalTensor S R retained (point x d n S p) = 0 := by
    k036_done hRet.trans ((congrArg (fun c : ℝ => c • t) hF).trans (zero_smul ℝ t))
  let slots := fun a : Fin r => mfderiv oModel (𝓡 4) (point x d n S) p (u a)
  let F := (physicalFrame x d n S hS hAb anchor p).symm
  have hEval := cross_eval_zero hZero slots
  have hRead := regularTensor_apply x d n S hS hAb anchor R retained p u
  k036_done hRead.trans ((congrArg F hEval).trans (map_zero F))

private theorem cross_known (p : OutgoingCylinder x d n)
    (hp : p ∈ P043OriginalOutgoingCylinderLocal.known x d n) (u : Fin r → BoundaryCoord × ℝ) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    cylTangent originalCore p u = cylTangent capCore p u := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  have hOriginal := P043OriginalOutgoingCylinderCore.core_tangent_read
    x d n S hS hAb pos anchor hn w R retained p hp u
  have hCopy := to_cylinder_tangent x d n S hS hAb anchor hn w pos hR v p u
  let capValue := capTangent (post p) (fun j => mfderiv oModel (𝓡 4) post p (u j))
  by_cases hg : gZ p = 0
  · have hZero : P043OriginalOutgoingCylinderTensor.tensor x d n S hS hAb anchor R retained hn w.B p = 0 := by
      classical
      by_cases hpActive : p ∈ P043OriginalOutgoingCylinderTensor.active x d n
      · let pp : P043OriginalOutgoingCylinderTensor.active x d n := ⟨p, hpActive⟩
        let t := regularTensor x d n S hS hAb anchor R retained pp
        have hRead := P043OriginalOutgoingCylinderTensor.tensor_active
          x d n S hS hAb anchor R retained hn w.B pp
        k036_done hRead.trans ((congrArg (fun c : ℝ => c • t) hg).trans (zero_smul ℝ t))
      · unfold P043OriginalOutgoingCylinderTensor.tensor
        exact dif_neg hpActive
    have hLeft : cylTangent originalCore p u = 0 :=
      hOriginal.trans (cross_eval_zero hZero u)
    have hRight : fZ p • capValue = 0 := by
      by_cases hf : fZ p = 0
      · exact (congrArg (fun c : ℝ => c • capValue) hf).trans (zero_smul ℝ capValue)
      · have hSource := P043CoreCapCylinderSupport.Outgoing.cylinder_f_support
          x d n S hn anchor w.B hS (subset_tsupport fZ hf)
        have hTime : p.2 < 2 + w.B.gamma := by
          simpa only [P043RotationOutgoingCylinderPosting.toCap_source, mem_setOf_eq] using hSource
        have hG := (P043CoreCapCylinderTransitionBand.Outgoing.g_match
          x d n S hn anchor w.B hS p hTime).symm.trans hg
        have hCapZero := cap_tangent_zero x d n S hS hAb anchor hn w pos hR v
          (post p) hG (fun j => mfderiv oModel (𝓡 4) post p (u j))
        k036_done (congrArg (fun y : InitialFibre x d S hS hAb anchor => fZ p • y)
          hCapZero).trans (smul_zero (fZ p))
    exact hLeft.trans (hCopy.trans hRight).symm
  have hTime : ¬p.2 < 2 := by
    intro hlow
    have h₀ : p.2 ≤ 2 + w.B.gamma / 3 :=
      hlow.le.trans (le_add_of_nonneg_right (div_nonneg w.B.gamma_pos.le (by norm_num)))
    exact hg (outgoing_lower x d n S hn anchor w.B p h₀).2
  have hPos : 0 < p.2 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_of_not_gt hTime)
  let pp : P043OriginalOutgoingCylinderTensor.active x d n := ⟨p, hp.resolve_left hTime, hPos⟩
  have hRead := P043OriginalOutgoingCylinderTensor.tensor_active x d n S hS hAb anchor R retained hn w.B pp
  have hLeft : cylTangent originalCore p u =
      gZ p • regularTensor x d n S hS hAb anchor R retained pp u := by
    k036_done hOriginal.trans (congrArg (fun t : ContinuousMultilinearMap ℝ
      (fun _ : Fin r => BoundaryCoord × ℝ) (InitialFibre x d S hS hAb anchor) => t u) hRead)
  by_cases hf : fZ p = 0
  · have hZero := retained_tensor_zero x d n S hS hAb anchor hn w pos hR v R pp hf u
    have hWeights : gZ p • regularTensor x d n S hS hAb anchor R retained pp u =
        fZ p • capValue := by
      have hL := (congrArg (fun y : InitialFibre x d S hS hAb anchor => gZ p • y)
        hZero).trans (smul_zero (gZ p))
      have hRhs := (congrArg (fun c : ℝ => c • capValue) hf).trans (zero_smul ℝ capValue)
      k036_done hL.trans hRhs.symm
    exact hLeft.trans (hWeights.trans hCopy.symm)
  · have hBand := outgoing_retained_band x d n S hS hAb anchor hn w pos hR v R pp hf hg u
    k036_done hLeft.trans (hBand.trans hCopy.symm)

theorem outgoing_retained_cross :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w R
        (retain x d n S hS hAb anchor hn w pos hR v R) =
      Knot036.Atlas.runLinear (P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor w.B r)
        (capOld x d n S hS hAb anchor hn w pos hR v) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  apply P043NativeLocalTensorCore.core_ext_on_tangent x d S hS hAb anchor oModel
    cylCharts cylCover regularSet (P043OriginalOutgoingCylinderCore.chart_dense x d n S hS anchor hn w)
  intro p hp
  apply ContinuousMultilinearMap.ext
  intro u
  exact cross_known x d n S hS hAb anchor hn w pos hR v R p hp u

#print axioms outgoing_retained_cross

end Knot036.SelectedOutput

end
