import CapCoverPull036
import RealChartTrace036
import RawIntegral036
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SC01
open Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth
open SourceActualCapInteriorModel
open SourceCapBoundaryIdentification
open SourceCapFullDiskTransition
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
local notation "incl" => (Subtype.val : NM → NF)
local notation "incl_s" => capInterior_inclusion_smooth x d n₀ h₀
local notation "ρm" => capFilledPositiveDeck x d n₀
local notation "ρo" => capInteriorPositiveDeckHomeomorph x d n₀ h₀

local instance : ChartedSpace (EuclideanHalfSpace 4) NF := capFilledChartedSpace x d n₀ h₀
local instance : IsManifold hc ∞ NF := capFilledIsManifold x d n₀ h₀
local instance : T2Space NF := SourceCapFilledHausdorff.capFilled_t2Space x d n₀
local instance : CompactSpace NF := SourceCapFilledCompact.capFilled_compactSpace x d n₀ h₀
local instance : ChartedSpace Plane NM := capInteriorEuclideanChartedSpace x d n₀ h₀
local instance : IsManifold (eu) ∞ NM := capInteriorEuclideanIsManifold x d n₀ h₀


open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment
open P037NativeAtlas
open P037ActualNative
open P037OriginalFlat
open P037IncomingGeometry
open P037IncomingAuxiliary
open Geometry.GG41Original
open GG40OutgoingAuxiliary
open Geometry.GG40OutgoingAuxiliary
open P053
open SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort
open P037Postings
open Geometry.GG26CanonicalFibre
open P036OriginalTargetDensity
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness

open SourceOpenCollarGluing
variable (S : ASDSetup.Raw.{u} d.disk (p+1) x.omega)
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d (p+1) S (Nat.succ_pos p) anchor)
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d n₀ h₀
local notation "Yₒ" => OutgoingBoundary x d n₀
local notation "Tₒ" => (↥(gg40SignedTailTime B.gamma))
local notation "Sₒ" => actualGG40SignedTailPosting x d n₀ h₀ S anchor B
local notation "Rₒ" => actualOutgoingNativeEndHeight x d n₀ h₀
local notation "Lₒ" => leftInclusion (outgoingActualNativeOverlap x d n₀ h₀)
local notation "Uₒ" => nativeAuxCapInterior x d n₀
local notation "Eₒ" => outgoingTailPosting x d n₀ h₀ S anchor B hS
local notation "Jₒ" => outgoingCapPosting x d n₀ h₀ S anchor B hS
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n₀ h₀ S anchor B
local notation "h₂" => P037OutgoingAtlas.smoothManifold x d n₀ h₀ S anchor B hS
local notation "by₂" => outgoingBoundaryChartedSpace x d n₀ h₀
local notation "Oₒ" => interior_change x d p

local notation "eₒ" => end_post x d p S hS anchor B
local notation "iₒ" => core_post x d p S hS anchor B
local notation "siₒ" => core_smooth x d p S hS anchor B
local notation "Gₒ" => outgoingCapFiniteDiffeomorph x d S hS anchor h₀ B
local notation "GO" => outgoingActualPositiveDeck x d n₀ h₀
local notation "gₒ" => capInteriorPositiveDeck_contMDiff x d n₀ h₀
local notation "θ" => P037OutgoingAtlas.smoothManifold x d n₀ h₀ S anchor B hS
local notation "AO" => outgoingNativeAuxiliary_hausdorff x d n₀ h₀
local notation "BY" => boundary_compact x d n₀ h₀
set_option linter.style.haveILetI false

open SC02
local notation "Θ" => P037OutgoingCalibration.actualCharts x d n₀ h₀ S anchor B hS
local notation "κ" => sc02Chart x d n₀ h₀
local notation "idxK" q:arg => (Sum.inl ((Oₒ) q) : (↥(nativeAuxCapInterior x d n₀) ⊕ (OutgoingChartIndex x d n₀ h₀ × ℝ)))
local notation "cot" => actualCompactNativeTopForms x d n₀ h₀
local notation "cotF" => actualTopFormSupport x d n₀ h₀
local notation "cotSC" => signedTopCoefficient x d n₀ h₀
local notation "rawK" => P037OutgoingMetric.nativeMetric x d n₀ h₀ S anchor B hS
local notation "μO" => actualGG40NativeSeamMeasure x d n₀ h₀ S anchor B
local notation "ncO" => P043OutgoingPhysical.charts x d n₀ h₀ S anchor B hS
local notation "gO" => P043OutgoingPhysical.metric x d n₀ h₀ S anchor B hS
local notation "ρO" => fun (i : P043OutgoingPhysical.ChartIndex x d n₀ h₀ S anchor B hS)
  (z : Plane) => density4 ((gO).tensor i z)
local notation "Fread" => top_reading (ncO) (ρO)
local notation "sO" => P037OutgoingCalibration.coordinateSign x d n₀ h₀
local instance : T2Space OO := AO
local instance : MeasurableSpace OO := borel _
local instance : BorelSpace OO := ⟨rfl⟩

local notation "ONF" k:arg => @NForm OO _ (c₂) k
local notation "ONR" k:arg => @NRaw OO _ (c₂) k

theorem trace_term (K : Set NM) (hk : IsCompact K) (q : NM) (w : NM → ℝ)
    (hw : Continuous w) (hs : tsupport w ⊆ ((κ) q).source)
    (a : ↥(cot)) : letI := c₂; letI := h₂
    ∀ A : NForm OO 4, a.val.val = (pb (siₒ) 4 A).val →
    (∀ p, (Fread) A.val p ≠ 0 → p ∈ (iₒ) '' K) →
    (chartTrace ((κ) q) w ((cotSC) a.val q)).re =
      - ∫ p, w ((iₒ).symm p) * (Fread) A.val p ∂(μO) := by
  letI := c₂
  letI := h₂
  intro A hA hF
  let H := (Fread) A.val
  have hC : Continuous H := top_read_cont _ _ (exit_positive x d n₀ h₀ S hS anchor B) A
  let g : OO → ℝ := fun p => w ((iₒ).symm p)
  have hgc : Continuous (fun p => g p * H p) := partition_term
    (iₒ).toOpenPartialHomeomorph (core_src x d p S hS anchor B) K hk w hw H hC hF
  have hleft (t : NM) : (iₒ).symm (iₒ t) = t :=
    (iₒ).toPartialEquiv.left_inv (show t ∈ (iₒ).source from by rw [core_src]; exact mem_univ _)
  have hgt : ∀ r, g r * H r ≠ 0 → r ∈ ((Θ) (idxK q)).source := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := hF r (right_ne_zero_of_mul hr)
    have hwt : w t ≠ 0 := (congrArg w (hleft t)) ▸ left_ne_zero_of_mul hr
    rw [link_domain]
    exact mem_image_of_mem _ (hs (subset_tsupport w hwt))
  have hraw := raw_weight_read x d n₀ h₀ S hS anchor B (idxK q) A g hgc hgt
  refine (real_chart_trace x d p a q w hw hs).trans ?_
  refine Eq.trans ?_ (congrArg Neg.neg hraw).symm
  rw [link_target,← integral_neg]
  apply setIntegral_congr_fun ((κ) q).open_target.measurableSet
  intro z hz
  have hl : g (((Θ) (idxK q)).symm z) = w (((κ) q).symm z) := by
    unfold g
    rw [link_symm x d p S hS anchor B q z hz,hleft]
  dsimp only
  rw [cap_sign_re,hA,link_pull x d p S hS anchor B q z hz,hl,mul_neg]

#print axioms trace_term
end Knot036.Tail
end
