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
local notation "capCore" => k036_call (capLeft x d n S hS hAb anchor hn w pos hR (r := r))
  [v, (inferInstance : NeZero n), D26, leftCenter]
local notation "returnOf" c => k036_call
  (Knot036.Atlas.runLinear (P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor w.B r))
  [k036_call (P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := r)) [c]]
local notation "readReturn" c "atPoint" y => k036_call
  (tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) (q := r))
  [(returnOf c), y]
local notation "retained" => k036_call (retain x d n S hS hAb anchor hn w pos hR (r := r)) [v, R]
local notation "readTensor" => k036_call (tensor x d n S hS hAb anchor hR tau (r := r)) [R, (retained), hn, w.B]

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem incoming_lower_clock (g : ℝ) (hg : 0 < g) : 2 < 2 + g / 3 := by
  linarith only [hg]

theorem incoming_high_active (p : IncomingCylinder) (hp : p ∈ (known)) (ht : 2 < p.2) :
    p ∈ P043OriginalIncomingCylinderTensor.active := by
  have hreg : incomingNativeSphereMap n p.1 ∉ range unknotRepresentative := by
    rcases hp with hlo | hreg
    · exact False.elim (not_lt_of_gt ht hlo)
    · exact hreg
  exact ⟨fun hi => hreg
    ((KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff
      n p.1).mpr hi), (show (0 : ℝ) < 2 by norm_num).trans ht⟩


private theorem tensor_zero_active
    (B : GG41OriginalSelection x d n S hn anchor)
    (s0 : OriginalCore S r R) (pA : P043OriginalIncomingCylinderTensor.active)
    (hZero : physicalTensor S R s0 (P043OriginalIncomingCylinderTensor.point x d n S pA) = 0)
    (a : Fin r → Model 3 × ℝ) :
    tensor x d n S hS hAb anchor hR tau R s0 hn B pA.val a = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q := P043OriginalIncomingCylinderTensor.point x d n S pA
  let slots : Fin r → E4 := fun j =>
    mfderiv SphereTimeModel (𝓡 4) (P043OriginalIncomingCylinderTensor.point x d n S) pA (a j)
  have hZeroApply := (DFunLike.congr_fun hZero slots).trans
    (ContinuousMultilinearMap.zero_apply slots)
  let unframe := (P026Ordinary.actualOriginalFrame S.bundle q).symm
  let uncolour := inverseColour x d n S hS hAb anchor hR tau pA
  have hUnframe := (congrArg unframe hZeroApply).trans (map_zero unframe)
  have hUncolour := (congrArg uncolour hUnframe).trans (map_zero uncolour)
  have hRegular : (k036_call (regularTensor x d n S hS hAb anchor hR tau (r := r)) [R, s0]) pA a = 0 := by
    have hRead := k036_call (regularTensor_apply x d n S hS hAb anchor hR tau (r := r)) [R, s0, pA, a]
    p053_kernel_application (hRead.trans hUncolour) []
  have hActive := DFunLike.congr_fun
    (k036_call (tensor_active x d n S hS hAb anchor hR tau (r := r)) [R, s0, hn, B, pA]) a
  have hWeight := (congrArg (fun b : V0 => gIncoming x d n S hn anchor B pA.val • b) hRegular).trans (smul_zero (gIncoming x d n S hn anchor B pA.val))
  p053_kernel_application (hActive.trans hWeight) []

theorem incoming_crossed_tensor_zero_f (p : IncomingCylinder) (hp : p ∈ (known))
    (hf : (fZ) p = 0) (a : Fin r → Model 3 × ℝ) :
    (readTensor) p a = 0 := by
  have ht : 2 < p.2 := lt_of_not_ge fun h =>
    zero_ne_one (hf.symm.trans
      (incoming_lower x d n S hn anchor w.B p (h.trans (incoming_lower_clock w.B.gamma w.B.gamma_pos).le)).1)
  have hpA : p ∈ P043OriginalIncomingCylinderTensor.active := incoming_high_active x d n p hp ht
  let pA : P043OriginalIncomingCylinderTensor.active := ⟨p, hpA⟩
  let q := P043OriginalIncomingCylinderTensor.point x d n S pA
  have hF := incoming_f_read x d n S hn anchor w.B (p.1, ⟨p.2, hpA.2⟩)
  have hφ : (phiA) q.val = 0 := by
    p053_kernel_application (hF.symm.trans hf) []
  let β := w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
  let D := P043RotationBetaTransport.family β
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
  let s := P043RotationBetaTransport.ordered β
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) v
  have hZero : physicalTensor S R (retained) q = 0 := by
    have hTensor := congrFun (k036_call (retain_physical x d n S hS hAb anchor hn w pos hR (r := r)) [v, R]) q
    have hWeighted := k036_call (P043RotationTensorWeighted.tensor_zero x d n S hn w.B.D.charts D
      (r := r)) [s, (phiA), q, hφ]
    p053_kernel_application (hTensor.trans hWeighted) []
  p053_kernel_application (tensor_zero_active x d n S hS hAb anchor hn hR tau (r := r))
    [R, w.B, (retained), pA, hZero, a]

private theorem weighted_dite_zero {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (P : Prop) [Decidable P] (g : ℝ) (t : P → V) (hg : g = 0) :
    (if h : P then g • t h else 0) = 0 := by
  by_cases h : P
  · rw [dif_pos h, hg, zero_smul]
  · exact dif_neg h

private theorem tensor_zero_weight
    (B : GG41OriginalSelection x d n S hn anchor)
    (s0 : OriginalCore S r R) (p : IncomingCylinder)
    (hg : gIncoming x d n S hn anchor B p = 0)
    (a : Fin r → Model 3 × ℝ) :
    tensor x d n S hS hAb anchor hR tau R s0 hn B p a = 0 := by
  classical
  have ht : tensor x d n S hS hAb anchor hR tau R s0 hn B p = 0 := by
    let T := k036_call (regularTensor x d n S hS hAb anchor hR tau (r := r)) [R, s0]
    p053_kernel_application (weighted_dite_zero
      (p ∈ P043OriginalIncomingCylinderTensor.active) (gIncoming x d n S hn anchor B p) (fun hp => T ⟨p, hp⟩) hg) []
  exact (DFunLike.congr_fun ht a).trans (ContinuousMultilinearMap.zero_apply _)

theorem incoming_crossed_tensor_zero_g (p : IncomingCylinder) (hg : (gZ) p = 0)
    (a : Fin r → Model 3 × ℝ) : (readTensor) p a = 0 := by
  p053_kernel_application (tensor_zero_weight x d n S hS hAb anchor hn hR tau (r := r))
    [R, w.B, (retained), p, hg, a]

#print axioms incoming_crossed_tensor_zero_f
#print axioms incoming_crossed_tensor_zero_g
end Knot036.SelectedOutput
