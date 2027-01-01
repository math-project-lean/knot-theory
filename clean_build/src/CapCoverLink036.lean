import TracePartition036
import ExitCharts036
import P037OutgoingGlobalCalibration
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
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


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
open P037IncomingGeometry
open P037IncomingAuxiliary
open Geometry.GG41Original
open GG40OutgoingAuxiliary
open Geometry.GG40OutgoingAuxiliary
open SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037Postings
open Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001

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

open P037OutgoingAtlas
theorem link_sources (q t : NM) :
    t ∈ ((κ) q).source ↔ Oₒ t ∈ (P037OutgoingAtlas.capChart x d n₀ h₀ (Oₒ q)).source := by
  constructor
  · intro h
    exact ⟨mem_univ _,h.1.2,h.2⟩
  · intro h
    exact ⟨⟨mem_univ _,h.2.1⟩,h.2.2⟩

theorem link_forward (q t : NM) :
    letI := c₂; (Θ) (idxK q) (iₒ t) = ((κ) q) t := by
  letI := c₂
  rw [core_read]
  change (P037OutgoingAtlas.charts x d n₀ h₀ S anchor B (idxK q)) (Lₒ (Oₒ t)) = _
  rw [P037OutgoingAtlas.charts,OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem link_domain (q : NM) :
    letI := c₂
    ((Θ) (idxK q)).source = (iₒ) '' ((κ) q).source := by
  letI := c₂
  change (Lₒ) '' (P037OutgoingAtlas.capChart x d n₀ h₀ (Oₒ q)).source = _
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    let t := (Oₒ).symm z
    have ht : Oₒ t = z := (Oₒ).apply_symm_apply z
    exact ⟨t,(link_sources x d p q t).mpr (by rwa [ht]),
      (core_read x d p S hS anchor B t).trans (congrArg (Lₒ) ht)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨Oₒ z,(link_sources x d p q z).mp hz,(core_read x d p S hS anchor B z).symm⟩

#print axioms link_sources
#print axioms link_forward
#print axioms link_domain
end Knot036.Tail
end
