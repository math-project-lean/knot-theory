import K036ExplicitApplication
import K036TargetAllOrders
import AtlasSquare
import CylinderToNativeCap
import LeftCapTarget
import RetainedLift
import CylinderReturnSD

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.SelectedOutput

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809 (incoming949Chart)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalFrame809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product P026OriginalContext
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037IncomingGeometry P037IncomingAuxiliary P037MetricGluing
open P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor P043RotationNativeCoordinates
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (w : Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  {r : ℕ} (v : P043RotationFullOrderedSection.Data
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) r)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)

local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "radial" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "posting" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "bandCoord" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
local notation "oldCharts" => P043IncomingCylinderAtlas.oldCharts
local notation "oldCover" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "fZ" => fIncoming x d n S hn anchor w.B
local notation "gZ" => gIncoming x d n S hn anchor w.B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor w.B
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "phiA" => fA x d n S hn anchor w.B
local notation "phiC" => fC x d n S hn anchor w.B
local notation "psiC" => gC x d n S hn anchor w.B
local notation "known" => P043OriginalIncomingCylinderLocal.known x d n
local notation "V0" => InitialFibre x d S hS hAb anchor
local notation "leftChart" => incoming949Chart x d n S hn leftCenter
local notation "capCore" => capLeft x d n S hS hAb anchor hn w pos hR v D26 leftCenter
local notation "oldCap" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26
local notation "oldReturn" => Knot036.Atlas.runLinear
  (P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor w.B r) (k036_call (P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := r)) [(capCore)])
local notation "retained" => k036_call (retain x d n S hS hAb anchor hn w pos hR (r := r)) [v, R]
local notation "readTensor" => k036_call (tensor x d n S hS hAb anchor hR tau (r := r)) [R, (retained), hn, w.B]

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

section Chart

variable (z0 : E4)
  (hp0 : (P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B).symm z0 ∈
    P043OriginalIncomingCylinderTensor.active)

local notation "regularChart" => P043OriginalIncomingCylinderRegular.chart (bandCoord) z0 hp0
local notation "pointChart" => P043OriginalIncomingCylinderRegular.physicalPoint x d n S (bandCoord) z0 hp0


private theorem crossed_regular_native (z : E4)
    (hz : z ∈ (P043OriginalIncomingCylinderRegular.chart
      (P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B) z0 hp0).source)
    (slots : Fin r → E4) :
    (k036_call (regularTensor x d n S hS hAb anchor hR tau (r := r)) [R, (retained)]) ((regularChart) z)
      (fun j => mfderiv (𝓡 4) SphereTimeModel (regularChart) z (slots j)) =
      (phiC) ((leftChart).projection z) • initialFrame S hS hAb anchor
        (v.value (.inr (.inl leftCenter)) z slots) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let P := (pointChart)
  let G := (regularChart)
  let weight := (phiC) ((leftChart).projection z)
  let value := v.value (.inr (.inl leftCenter)) z slots
  let readColour := fun b : Fiber S.bundle (P z) =>
    inverseColour x d n S hS hAb anchor hR tau (G z)
      ((P026Ordinary.actualOriginalFrame S.bundle (P z)).symm b)
  have hDomain := P043OriginalIncomingCanonicalRead.native_domain x d n S hn anchor w leftCenter z hz.1
  have hLift := P043OriginalIncomingCanonicalRead.physical_lift x d n S hn anchor w leftCenter z0 hp0
  have hPiece := P043OriginalIncomingCanonicalRead.point_piece x d n S hn anchor w leftCenter z0 hp0 z hz
  have hBeta := P043OriginalIncomingCanonicalRead.point_beta x d n S hn anchor w z0 hp0 z hz
  have hRead := k036_call (retained_lift x d n S hS hAb anchor hn w pos hR v R (i := .inr (.inl leftCenter)) z)
    [P, G.source, G.open_source, hz, hDomain, hLift, hPiece, hBeta, slots]
  have hCancel := k036_call (P043OriginalIncomingCanonicalRead.model_cancel x d n S hn anchor w leftCenter
    z0 hp0 hS hAb hR tau) [z, hz, weight • value]
  have hFrame := congrArg readColour hRead
  have hChain : (mfderiv (𝓡 4) (𝓡 4) P z : E4 →L[ℝ] Model 4) =
      (mfderiv SphereTimeModel (𝓡 4) (point x d n S) (G z)).comp
        (mfderiv (𝓡 4) SphereTimeModel G z) :=
    mfderiv_comp z (((point_smooth x d n S) (G z)).mdifferentiableAt (by simp))
      (G.mdifferentiableAt (by simp) hz)
  have hSlots := congrArg
    (fun L : E4 →L[ℝ] Model 4 => readColour
      (physicalTensor S R (retained) (P z) (fun j => L (slots j)))) hChain
  have hRegular := k036_call (regularTensor_apply x d n S hS hAb anchor hR tau (r := r))
    [R, (retained), G z, fun j => mfderiv (𝓡 4) SphereTimeModel G z (slots j)]
  p053_kernel_application (hRegular.trans (hSlots.symm.trans (hFrame.symm.trans
    (hCancel.trans (map_smul (initialFrame S hS hAb anchor) weight value))))) []

end Chart


theorem incoming_crossed_band_regular (p : IncomingCylinder)
    (hpA : p ∈ P043OriginalIncomingCylinderTensor.active)
    (hs : p ∈ (bandCoord).source) (a : Fin r → Model 3 × ℝ) :
    let L := (bandCoord)
    let z := L p
    let slots : Fin r → E4 := fun j => mfderiv SphereTimeModel (𝓡 4) L p (a j)
    let value := initialFrame S hS hAb anchor (v.value (.inr (.inl leftCenter)) z slots)
    (readTensor) p a = (gZ) p • ((phiC) ((leftChart).projection z) • value) := by
  let L := (bandCoord)
  let pA : P043OriginalIncomingCylinderTensor.active := ⟨p,hpA⟩
  let z := L p
  have hzL : z ∈ L.target := L.map_source hs
  have hInv : L.symm z = p := L.left_inv hs
  have hp0 : L.symm z ∈ P043OriginalIncomingCylinderTensor.active :=
    Eq.mp (congrArg (fun q : IncomingCylinder => q ∈ P043OriginalIncomingCylinderTensor.active)
      hInv.symm) hpA
  let G := P043OriginalIncomingCylinderRegular.chart L z hp0
  have hzG : z ∈ G.source := P043OriginalIncomingCylinderRegular.chart_mem L z hzL hp0
  have hpG : G z = pA := Subtype.ext
    ((P043OriginalIncomingCylinderRegular.chart_read L z hp0 z hzG).trans hInv)
  let slots : Fin r → E4 := fun j => mfderiv SphereTimeModel (𝓡 4) L p (a j)
  have hGSlot : (fun j => mfderiv (𝓡 4) SphereTimeModel G z (slots j)) = a := by
    funext j
    have hDerivative := P043OriginalIncomingCylinderRegular.chart_derivative L z hp0 z hzG
    have hRead := congrArg (fun D : E4 →L[ℝ] (Model 3 × ℝ) => D (slots j)) hDerivative
    have hInverse := partial_right_tangent (𝓡 4) SphereTimeModel L.symm p hs (a j)
    p053_kernel_application (hRead.trans hInverse) []
  have hNative := k036_call (crossed_regular_native x d n S hS hAb anchor hn w pos hR tau (r := r)) [v, R, z, hp0, z, hzG, slots]
  let β := (leftChart).projection z
  let value := initialFrame S hS hAb anchor (v.value (.inr (.inl leftCenter)) z slots)
  have hRegular : (k036_call (regularTensor x d n S hS hAb anchor hR tau (r := r)) [R, (retained)]) pA a = (phiC) β • value := by
    have hAt := congrArg₂
      (fun q b => (k036_call (regularTensor x d n S hS hAb anchor hR tau (r := r)) [R, (retained)]) q b) hpG hGSlot
    p053_kernel_application (hAt.symm.trans hNative) []
  have hActive := DFunLike.congr_fun
    (k036_call (tensor_active x d n S hS hAb anchor hR tau (r := r)) [R, (retained), hn, w.B, pA]) a
  p053_kernel_application (hActive.trans (congrArg (fun b : V0 => (gZ) p • b) hRegular)) []

end Knot036.SelectedOutput
