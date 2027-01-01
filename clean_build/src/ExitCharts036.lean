import FastBound
import RealTimeChart036
import CollarHom036
import InteriorLabel036
import NegativePlace036
import P037ActualCapPostings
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

def end_post : letI := c₂; letI := by₂
    PartialDiffeomorph OutgoingNativeProductModel (eu) (Yₒ × ℝ) OO ∞ := by
  letI := c₂
  letI := by₂
  letI := h₂
  exact realCollar (U := gg40SignedTailTime B.gamma) (neg_lt_zero.mpr B.gamma_pos) (Eₒ)

def core_post : letI := c₂
    PartialDiffeomorph (eu) (eu) NM OO ∞ := by
  letI := c₂
  exact (Oₒ).toPartialDiffeomorph.trans (Jₒ)

local notation "eₒ" => end_post x d p S hS anchor B
local notation "iₒ" => core_post x d p S hS anchor B

theorem core_read (a : NM) : iₒ a = Lₒ (Oₒ a) := by
  k036_done outgoingCapPosting_value x d n₀ h₀ S anchor B hS (Oₒ a)

theorem core_src : (iₒ).source = univ := by
  ext q
  refine ⟨fun _ => mem_univ _,?_⟩
  intro _
  refine ⟨mem_univ _,?_⟩
  change (Oₒ q) ∈ (Jₒ).source
  rw [outgoingCapPosting_source]
  exact mem_univ _

theorem core_smooth : letI := c₂; ContMDiff (eu) (eu) ∞ (iₒ) := by
  letI := c₂
  have h := (iₒ).contMDiffOn
  rw [core_src] at h
  exact contMDiffOn_univ.mp h

theorem end_read (y : Yₒ) (t : ℝ) (ht : -B.gamma < t) :
    eₒ (y,t) = Sₒ (y,⟨t,ht⟩) := by
  letI := c₂
  letI := by₂
  letI := h₂
  let q : Yₒ × Tₒ := (y,⟨t,ht⟩)
  exact (realCollar_value (U := gg40SignedTailTime B.gamma) (neg_lt_zero.mpr B.gamma_pos)
    (Eₒ) q).trans (outgoingTailPosting_value x d n₀ h₀ S anchor B hS q)

theorem end_src : (eₒ).source = {q | -B.gamma < q.2} := by
  letI := c₂
  letI := by₂
  letI := h₂
  exact realCollar_src (U := gg40SignedTailTime B.gamma) (neg_lt_zero.mpr B.gamma_pos)
    (Eₒ) (outgoingTailPosting_source x d n₀ h₀ S anchor B hS)

#print axioms end_post
#print axioms core_post
#print axioms core_read
#print axioms core_src
#print axioms core_smooth
#print axioms end_read
#print axioms end_src
end Knot036.Tail
end
