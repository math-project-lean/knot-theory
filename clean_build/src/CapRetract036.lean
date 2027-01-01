import PushIn036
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
open SourceActualCapInteriorModel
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

theorem retract_cap (K : Set NM) (hK : IsCompact K) :
    ∃ F : NF → NM, ContMDiff hc (eu) ∞ F ∧
      ∀ q ∈ K, F ∘ incl =ᶠ[𝓝 q] id := by
  let I := capInteriorOpen x d n₀ h₀
  have hi : incl '' K ⊆ (hc).interior NF := by
    rintro _ ⟨q,_,rfl⟩
    exact (capInteriorOpen_mem x d n₀ h₀ q.val).mp q.property
  obtain ⟨f,hf,hv,he⟩ := push_interior _ (hK.image continuous_subtype_val) hi
  let F : NF → NM := fun p => ⟨f p,(capInteriorOpen_mem x d n₀ h₀ _).mpr (hv p)⟩
  have hF : ContMDiff hc hc ∞ F := fun p =>
    (ContMDiffAt.subtypeVal_comp_iff (I := hc) (I' := hc) I F p).mp (hf p)
  refine ⟨F,(capInteriorModelDiffeomorph x d n₀ h₀).symm.contMDiff.comp hF,?_⟩
  intro q hq
  have hg := (he q.val ⟨q,hq,rfl⟩).comp_tendsto
    (continuous_subtype_val.continuousAt (x := q))
  exact hg.mono fun y hy => Subtype.ext hy

#print axioms retract_cap
end Knot036.Tail
end
