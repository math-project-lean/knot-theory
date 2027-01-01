import K036TargetAllOrders
import DualOnCover
import NativePack
import RightCapRead
import CylinderToNativeCap
import GlobalTargetBack
import RetainedLift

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

section Chart

variable (q : actual962FullPiece x d n) (z0 : E4)
  (hp0 : (P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q).symm z0 ∈
    P043OriginalOutgoingCylinderTensor.active x d n)

local notation "bandChart" => P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q
local notation "regularChart" => P043OriginalOutgoingCylinderRegular.chart x d n bandChart z0 hp0
local notation "pointChart" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S bandChart z0 hp0
local notation "normalized" => normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)

private theorem retained_regular_native (z : E4)
    (hz : z ∈ (P043OriginalOutgoingCylinderRegular.chart x d n
      (P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q) z0 hp0).source)
    (slots : Fin r → E4) :
    regularTensor x d n S hS hAb anchor R retained (regularChart z)
      (fun a => mfderiv (𝓡 4) oModel regularChart z (slots a)) =
      fC x d n S hn anchor w.B ((normalized).projection z) • initial (v.value (.inl q) z slots) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let P₀ := pointChart
  let G := regularChart
  let value := v.value (.inl q) z slots
  let weight := fC x d n S hn anchor w.B ((normalized).projection z)
  let frameP := physicalFrame x d n S hS hAb anchor (G z)
  have hDomain := P043OriginalOutgoingCanonicalRead.native_domain x d n S hS hn anchor w q z hz.1
  have hLift := P043OriginalOutgoingCanonicalRead.physical_lift x d n S hS hn anchor w q z0 hp0
  have hPiece := P043OriginalOutgoingCanonicalRead.point_piece x d n S hS hn anchor w q z0 hp0 z hz
  have hBeta := P043OriginalOutgoingCanonicalRead.point_beta x d n S hS hn anchor w q z0 hp0 z hz
  have hRead := retained_lift x d n S hS hAb anchor hn w pos hR v R (i := .inl q)
    z P₀ G.source G.open_source hz hDomain hLift hPiece hBeta slots
  have hModel := P043OriginalOutgoingCanonicalRead.model_frame
    x d n S hS hn anchor w q z0 hp0 hAb hR z hz (weight • value)
  have hFrame := congrArg (fun p : Fiber S.bundle (P₀ z) => frameP.symm p)
    (hModel.symm.trans hRead)
  have hCancel := frameP.symm_apply_apply (initial (weight • value))
  have hChain : (mfderiv (𝓡 4) (𝓡 4) P₀ z : E4 →L[ℝ] Model 4) =
      (mfderiv oModel (𝓡 4) (point x d n S) (G z)).comp (mfderiv (𝓡 4) oModel G z) :=
    mfderiv_comp z (((point_smooth x d n S) (G z)).mdifferentiableAt (by simp))
      (G.mdifferentiableAt (by simp) hz)
  have hSlots := congrArg
    (fun D : E4 →L[ℝ] Model 4 => frameP.symm
      (physicalTensor S R retained (P₀ z) (fun a => D (slots a)))) hChain
  have hRegular := regularTensor_apply x d n S hS hAb anchor R retained (G z)
    (fun a => mfderiv (𝓡 4) oModel G z (slots a))
  k036_done ((hCancel.symm.trans hFrame).trans (hSlots.trans hRegular.symm)).symm.trans
    (map_smul initial weight value)

end Chart

private theorem outgoing_band_regular (p : P043OriginalOutgoingCylinderTensor.active x d n)
    (u : Fin r → BoundaryCoord × ℝ) (q : actual962FullPiece x d n)
    (hpL : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B;
      p.val ∈ (P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    let L := P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q
    let z := L p.val
    let slots : Fin r → E4 := fun j => mfderiv oModel (𝓡 4) L p.val (u j)
    regularTensor x d n S hS hAb anchor R retained p u =
      fZ p.val • initial (v.value (.inl q) z slots) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  let L := P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q
  let z := L p.val
  have hzL : z ∈ L.target := L.map_source hpL
  have hInv : L.symm z = p.val := L.left_inv hpL
  have hp0 : L.symm z ∈ active x d n :=
    Eq.mp (congrArg (fun y => y ∈ active x d n) hInv.symm) p.property
  let G := P043OriginalOutgoingCylinderRegular.chart x d n L z hp0
  have hzG : z ∈ G.source := P043OriginalOutgoingCylinderRegular.chart_mem x d n L z hzL hp0
  have hG : G z = p := Subtype.ext
    ((P043OriginalOutgoingCylinderRegular.chart_read x d n L z hp0 z hzG).trans hInv)
  let slots : Fin r → E4 := fun j => mfderiv oModel (𝓡 4) L p.val (u j)
  have hSlots : (fun j => mfderiv (𝓡 4) oModel G z (slots j)) = u := by
    funext j
    have hd := P043OriginalOutgoingCylinderRegular.chart_derivative x d n L z hp0 z hzG
    exact (congrArg (fun D : E4 →L[ℝ] (BoundaryCoord × ℝ) => D (slots j)) hd).trans
      (partial_right_tangent (𝓡 4) oModel L.symm p.val hpL (u j))
  have hF := (P043RotationOutgoingMixedSeam.cutoff_f x d n S hS hn anchor w q z hp0 z hzG).trans
    (congrArg fZ hInv)
  have hNative := retained_regular_native x d n S hS hAb anchor hn w pos hR v R q z hp0 z hzG slots
  let value := initial (v.value (.inl q) z slots)
  have hMove := congrArg₂ (fun p₁ u₁ => regularTensor x d n S hS hAb anchor R retained p₁ u₁) hG hSlots
  k036_done hMove.symm.trans (hNative.trans (congrArg (fun f : ℝ => f • value) hF))

private theorem outgoing_band_cap (p : P043OriginalOutgoingCylinderTensor.active x d n)
    (u : Fin r → BoundaryCoord × ℝ) (q : actual962FullPiece x d n)
    (hpL : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B;
      p.val ∈ (P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    let L := P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q
    let z := L p.val
    let slots : Fin r → E4 := fun j => mfderiv oModel (𝓡 4) L p.val (u j)
    capTangent (post p.val) (fun j => mfderiv oModel (𝓡 4) post p.val (u j)) =
      gZ p.val • initial (v.value (.inl q) z slots) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  let L := P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q
  let z := L p.val
  have hzL : z ∈ L.target := L.map_source hpL
  have hInv : L.symm z = p.val := L.left_inv hpL
  have hp0 : L.symm z ∈ active x d n :=
    Eq.mp (congrArg (fun y => y ∈ active x d n) hInv.symm) p.property
  let G := P043OriginalOutgoingCylinderRegular.chart x d n L z hp0
  have hzG : z ∈ G.source := P043OriginalOutgoingCylinderRegular.chart_mem x d n L z hzL hp0
  let slots : Fin r → E4 := fun j => mfderiv oModel (𝓡 4) L p.val (u j)
  have hzD := P043OriginalOutgoingCanonicalRead.native_domain x d n S hS hn anchor w q z hzL
  have hGWeight := (P043RotationOutgoingMixedSeam.cutoff_g x d n S hS hn anchor w q z hp0 z hzG).trans
    (congrArg gZ hInv)
  let value := initial (v.value (.inl q) z slots)
  have hCap := capOld_read x d n S hS hAb anchor hn w pos hR v q z hzD slots
  have hCoordinate : capParam q z = post p.val :=
    (P043CoreOutgoingBandCoordinates.toCap_coordinate x d n S hn hS anchor w.B q p.val hpL).symm
  have hDerivative :
      (fun j => mfderiv (𝓡 4) (𝓡 4) (capParam q) z (slots j)) =
      (fun j => mfderiv oModel (𝓡 4) post p.val (u j)) :=
    funext (fun j => P043CoreOutgoingBandCoordinates.toCap_derivative
      x d n S hn hS anchor w.B q p.val hpL (u j))
  have hMove := congrArg₂ (fun q₁ u₁ => capTangent q₁ u₁) hCoordinate hDerivative
  k036_done hMove.symm.trans (hCap.trans (congrArg (fun g : ℝ => g • value) hGWeight))

private theorem outgoing_band_smul {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (f g : ℝ) (a b t : V) (ha : a = f • t) (hb : b = g • t) :
    g • a = f • b :=
  (congrArg (fun v : V => g • v) ha).trans
    ((smul_comm g f t).trans (congrArg (fun v : V => f • v) hb.symm))

theorem outgoing_retained_band (p : P043OriginalOutgoingCylinderTensor.active x d n)
    (hf : fOutgoing x d n S hn anchor w.B p.val ≠ 0)
    (hg : gOutgoing x d n S hn anchor w.B p.val ≠ 0) (u : Fin r → BoundaryCoord × ℝ) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    gZ p.val • regularTensor x d n S hS hAb anchor R retained p u =
      fZ p.val • capTangent (post p.val) (fun a => mfderiv oModel (𝓡 4) post p.val (u a)) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  let hb := P043RotationCylinderTransitionBand.outgoing x d n S hn anchor w.B p.val hf hg
  let a : OutgoingBoundary x d n × BandOffset w.B.gamma := (p.val.1, ⟨p.val.2 - 2, by
    change w.B.gamma / 3 < p.val.2 - 2 ∧ p.val.2 - 2 < 2 * w.B.gamma / 3
    constructor <;> linarith only [hb.1, hb.2]⟩)
  have ha : (a.1, 2 + a.2.val) = p.val := Prod.ext rfl (by change 2 + (p.val.2 - 2) = p.val.2; ring)
  let q := outgoingCenter x d n hn S anchor w.B a
  let L := P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q
  have hpL : p.val ∈ L.source := by
    exact Eq.mp (congrArg (fun y => y ∈ L.source) ha)
      (P043OriginalOutgoingBandParameter.coordinate_center x d n S hn hS anchor w.B a).1
  let z := L p.val
  let slots : Fin r → E4 := fun j => mfderiv oModel (𝓡 4) L p.val (u j)
  let value := initial (v.value (.inl q) z slots)
  have hLeft := outgoing_band_regular x d n S hS hAb anchor hn w pos hR v R p u q hpL
  have hRight := outgoing_band_cap x d n S hS hAb anchor hn w pos hR v p u q hpL
  exact outgoing_band_smul (fZ p.val) (gZ p.val)
    (regularTensor x d n S hS hAb anchor R retained p u)
    (capTangent (post p.val) (fun j => mfderiv oModel (𝓡 4) post p.val (u j)))
    value hLeft hRight

#print axioms outgoing_retained_band

end Knot036.SelectedOutput

end
