import PlotsPull036
import CapCoverLink036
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

theorem link_target (q : NM) : letI := c₂
    ((Θ) (idxK q)).target = ((κ) q).target := by
  letI := c₂
  let c := (Θ) (idxK q)
  ext z
  constructor
  · intro hz
    have hv : c.symm z ∈ c.source := c.toPartialEquiv.map_target hz
    rw [show c.source = (iₒ) '' ((κ) q).source from link_domain x d p S hS anchor B q] at hv
    obtain ⟨w,hw,he⟩ := hv
    have ht : (κ) q w = z :=
      (link_forward x d p S hS anchor B q w).symm.trans
        ((congrArg c he).trans (c.toPartialEquiv.right_inv hz))
    exact ht ▸ ((κ) q).map_source hw
  intro hz
  have hv : (iₒ) (((κ) q).symm z) ∈ c.source := by
    rw [show c.source = (iₒ) '' ((κ) q).source from link_domain x d p S hS anchor B q]
    exact mem_image_of_mem _ (((κ) q).map_target hz)
  exact ((link_forward x d p S hS anchor B q _).trans (((κ) q).right_inv hz)) ▸
    c.toPartialEquiv.map_source hv

theorem link_symm (q : NM) (z : Plane) (hz : z ∈ ((κ) q).target) : letI := c₂
    ((Θ) (idxK q)).symm z = (iₒ) (((κ) q).symm z) := by
  letI := c₂
  let c := (Θ) (idxK q)
  let y := ((κ) q).symm z
  have hv : (iₒ) y ∈ c.source := by
    rw [show c.source = (iₒ) '' ((κ) q).source from link_domain x d p S hS anchor B q]
    exact mem_image_of_mem _ (((κ) q).map_target hz)
  have he : c (iₒ y) = z := (link_forward x d p S hS anchor B q _).trans (((κ) q).right_inv hz)
  exact (congrArg c.symm he.symm).trans (c.toPartialEquiv.left_inv hv)

theorem link_pull (q : NM) (z : Plane) (hz : z ∈ ((κ) q).target) : letI := c₂; letI := h₂
    ∀ {k} (a : NForm OO k), coord (mainPatch q) (pb (siₒ) k a).val z =
      coord ((Θ) (idxK q)) a.val z := by
  letI := c₂
  letI := h₂
  intro k a
  have hh : ContMDiffAt (eu) (eu) ∞ ((mainPatch q).symm) z :=
    (mainPatch q).symm.contMDiffOn.contMDiffAt ((mainPatch q).open_target.mem_nhds hz)
  refine (face_pb a (siₒ) hh).trans (face_germ ?_ _)
  filter_upwards [((κ) q).open_target.mem_nhds hz] with t ht
  exact (link_symm x d p S hS anchor B q t ht).symm

#print axioms link_target
#print axioms link_symm
#print axioms link_pull
end Knot036.Tail
end
