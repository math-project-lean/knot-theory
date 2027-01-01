import Collared036
import ExitCharts036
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

theorem exit_collared : letI := c₂; letI := by₂
    collared (eₒ) B.gamma (Rₒ) := by
  letI := c₂
  letI := by₂
  letI := h₂
  refine ⟨B.gamma_pos,end_src x d p S hS anchor B,
    actualOutgoingNativeEndHeight_continuous x d n₀ h₀,
    actualOutgoingNativeEndHeight_sublevel_compact x d n₀ h₀ 0,?_,?_⟩
  · intro y t ht
    rw [end_read x d p S hS anchor B y t ht]
    exact signed_height x d n₀ h₀ S anchor B _
  intro q hq
  obtain ⟨⟨y,⟨t,ht⟩⟩,ht',he⟩ := in_signed x d n₀ h₀ S anchor B q hq
  exact ⟨y,t,ht',(end_read x d p S hS anchor B y t ht).trans he⟩

theorem mem_core_target (a : ↥(Uₒ)) : Lₒ a ∈ (iₒ).target := by
  letI := c₂
  let b := (Oₒ).symm a
  have h : iₒ b = Lₒ a :=
    (core_read x d p S hS anchor B b).trans (congrArg (Lₒ) ((Oₒ).apply_symm_apply a))
  rw [← h]
  exact (iₒ).toPartialEquiv.map_source (by rw [core_src]; exact mem_univ _)

theorem exit_inside : letI := c₂; letI := by₂
    inside_end (eₒ) B.gamma (iₒ) := by
  letI := c₂
  letI := by₂
  letI := h₂
  refine ⟨core_src x d p S hS anchor B,?_,?_⟩
  · intro q hq
    have hv : q ∈ range (Lₒ) ∪ range (Sₒ) := by
      rw [actualGG40SignedTailPosting_cover]
      exact mem_univ _
    rcases hv with ⟨a,rfl⟩|⟨⟨y,⟨t,ht⟩⟩,rfl⟩
    · exact mem_core_target x d p S hS anchor B a
    exfalso
    apply hq
    rw [← end_read x d p S hS anchor B y t ht]
    exact (eₒ).toPartialEquiv.map_source (by rw [end_src]; exact ht)
  intro y t ht ht'
  rw [end_read x d p S hS anchor B y t ht]
  obtain ⟨a,ha⟩ := signed_negative x d n₀ h₀ S anchor B (y,⟨t,ht⟩) ht'
  rw [← ha]
  exact mem_core_target x d p S hS anchor B a

theorem exit_move (a : NM) : GO (iₒ a) = iₒ (ρo a) := by
  rw [core_read,core_read,outgoingActualPositiveDeck_on_left]
  rfl

#print axioms exit_collared
#print axioms mem_core_target
#print axioms exit_inside
#print axioms exit_move
end Knot036.Tail
end
