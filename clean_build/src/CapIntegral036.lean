import TraceTerm036
import CarryForm036
import PullPair036
import InteriorProbe036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SC01 Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapFilledDeckSmooth SourceActualCapInteriorModel
open SourceCapBoundaryIdentification SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074
open KnotHolonomy.ContractRevision20261114.ActualFilledCapPositiveDeckSmooth075
universe u v w
local notation "eu" => 𝓘(ℝ,Plane)
local notation "hc" => modelWithCornersEuclideanHalfSpace 4
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "n₀" => (p+1:ℕ)
local notation "h₀" => (Nat.succ_pos p)
local notation "NM" => ↥(capInteriorOpen x d n₀ h₀)
local notation "NF" => CapFilledCarrier x d n₀

local instance : ChartedSpace (EuclideanHalfSpace 4) NF := capFilledChartedSpace x d n₀ h₀
local instance : IsManifold hc ∞ NF := capFilledIsManifold x d n₀ h₀
local instance : T2Space NF := SourceCapFilledHausdorff.capFilled_t2Space x d n₀
local instance : CompactSpace NF := SourceCapFilledCompact.capFilled_compactSpace x d n₀ h₀
local instance : ChartedSpace Plane NM := capInteriorEuclideanChartedSpace x d n₀ h₀
local instance : IsManifold (eu) ∞ NM := capInteriorEuclideanIsManifold x d n₀ h₀


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037NativeAtlas P037ActualNative P037OriginalFlat P037IncomingGeometry P037IncomingAuxiliary
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P053 SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort P037Postings Geometry.GG26CanonicalFibre P036OriginalTargetDensity
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness Knot036.Neck

open SourceOpenCollarGluing
variable (S : ASDSetup.Raw.{u} d.disk (p+1) x.omega)
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d (p+1) S (Nat.succ_pos p) anchor)
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d n₀ h₀
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n₀ h₀ S anchor B
local notation "h₂" => P037OutgoingAtlas.smoothManifold x d n₀ h₀ S anchor B hS
local notation "Oₒ" => interior_change x d p

local notation "iₒ" => core_post x d p S hS anchor B
local notation "siₒ" => core_smooth x d p S hS anchor B
local notation "AO" => outgoingNativeAuxiliary_hausdorff x d n₀ h₀
set_option linter.style.haveILetI false

open SC02
local notation "idxK" q:arg => (Sum.inl ((Oₒ) q) : (↥(nativeAuxCapInterior x d n₀) ⊕ (OutgoingChartIndex x d n₀ h₀ × ℝ)))
local notation "cot" => actualCompactNativeTopForms x d n₀ h₀
local notation "cotF" => actualTopFormSupport x d n₀ h₀
local notation "μO" => actualGG40NativeSeamMeasure x d n₀ h₀ S anchor B
local notation "ncO" => P043OutgoingPhysical.charts x d n₀ h₀ S anchor B hS
local notation "gO" => P043OutgoingPhysical.metric x d n₀ h₀ S anchor B hS
local notation "ρO" => fun (i : P043OutgoingPhysical.ChartIndex x d n₀ h₀ S anchor B hS)
  (z : Plane) => density4 ((gO).tensor i z)
local notation "Fread" => top_reading (ncO) (ρO)
local instance : T2Space OO := AO
local instance : MeasurableSpace OO := borel _
local instance : BorelSpace OO := ⟨rfl⟩

local notation "ONF" k:arg => @NForm OO _ (c₂) k
local notation "ONR" k:arg => @NRaw OO _ (c₂) k

theorem full_trace (K : Set NM) (hk : IsCompact K)
    (a : ↥(cot)) : letI := c₂; letI := h₂
    ∀ A : NForm OO 4, a.val.val = (pb (siₒ) 4 A).val →
    (∀ p, A.val p ≠ 0 → p ∈ (iₒ) '' K) →
    (actualTrace x d n₀ h₀ a).re = - ∫ p, (Fread) A.val p ∂(μO) := by
  letI := c₂
  letI := h₂
  letI := exit_finite x d n₀ h₀ S hS anchor B
  intro A ha hA
  let f := (Fread) A.val
  have hF (p) (hp : f p ≠ 0) : p ∈ (iₒ) '' K :=
    hA p (fun h => hp (top_reading_zero _ _ A.val p h))
  have hC : Continuous f := top_read_cont _ _ (exit_positive x d n₀ h₀ S hS anchor B) A
  let P := (selectNativeTracePartition x d n₀ h₀ K hk hk.isClosed).snd
  have hs : (cotF) a.val ⊆ K := by
    change closure {t | a.val.val t ≠ 0} ⊆ K
    rw [ha]
    exact pb_carried (iₒ) (core_src x d p S hS anchor B) (siₒ) A K hk.isClosed hA
  rw [actualTrace_eval _ _ _ _ P a hs,actualPartitionTrace,Complex.re_sum]
  refine Eq.trans ?_ (congrArg Neg.neg (partition_integral (μO)
    (iₒ).toOpenPartialHomeomorph (core_src x d p S hS anchor B) K hk P.weights P.continuous
    P.sumsToOne f hC hF))
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ =>
    trace_term x d p S hS anchor B K hk (P.center i) (P.weights i)
      (P.continuous i) (P.subordinate i) a A ha hF)

theorem cap_integral (K : Set NM) (hk : IsCompact K) : letI := c₂; letI := h₂
    ∀ (a b : NForm OO 2), (∀ p, a.val p ≠ 0 → p ∈ (iₒ) '' K) →
    ∀ ha : IsCompact (supportF (pb (siₒ) 2 a)),
      (cap_int x d p (pb (siₒ) 2 a) (pb (siₒ) 2 b) ha).re =
        ((n₀ : ℕ) : ℝ)⁻¹ * ∫ p, (Fread) (pair22 a b).val p ∂(μO) := by
  letI := c₂
  letI := h₂
  intro a b hK ha
  let V := cap_top_product x d p (pb (siₒ) 2 a) (pb (siₒ) 2 b) ha
  have h : V.val.val = (pb (siₒ) 4 (pair22 a b)).val := by
    rw [pb_pair22]
    rfl
  have he := full_trace x d p S hS anchor B K hk V (pair22 a b) h (pair22_carried a b hK)
  change ((((-1:ℝ) / n₀ : ℝ) : ℂ) * actualTrace x d n₀ h₀ V).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he]
  ring

#print axioms full_trace
#print axioms cap_integral
end Knot036.Tail
end
