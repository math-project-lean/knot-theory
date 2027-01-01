import LocalPair
import GG40ActualOutgoingAuxiliaryNative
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
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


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


local notation "U₀" => capInteriorOpen x d n₀ h₀
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
local notation "U₁" => nativeAuxCapInterior x d n₀

theorem interior_eq : U₀ = U₁ := by
  apply SetLike.ext
  intro q
  rw [capInteriorOpen_mem,capFilled_isInteriorPoint_iff_norm_lt_one]
  change _ ↔ nativeAuxCapProj x d n₀ q ∈ Metric.ball 0 1
  rw [Metric.mem_ball, dist_zero_right]
  rfl

def interior_relabel : (↥(U₀)) ≃ₘ^∞⟮hc, hc⟯ (↥(U₁)) where
  toFun q := ⟨q.val, by rw [← interior_eq x d p]; exact q.property⟩
  invFun q := ⟨q.val, by rw [interior_eq x d p]; exact q.property⟩
  left_inv q := rfl
  right_inv q := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (U₁) _).mp
    (contMDiff_subtype_val (U := U₀))
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (U₀) _).mp
    (contMDiff_subtype_val (U := U₁))

def interior_change : (↥(U₀)) ≃ₘ^∞⟮(eu), hc⟯ (↥(U₁)) :=
  (capInteriorModelDiffeomorph x d n₀ h₀).trans (interior_relabel x d p)

theorem interior_rel_val (q : NM) : (interior_change x d p q).val = q.val := rfl

#print axioms interior_eq
#print axioms interior_relabel
#print axioms interior_change
#print axioms interior_rel_val
end Knot036.Tail
end
