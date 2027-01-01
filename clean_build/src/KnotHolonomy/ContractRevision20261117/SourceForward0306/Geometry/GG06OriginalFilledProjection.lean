import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03DeckCoveredChartIdentity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingFibreBijection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceActualCapCyclicFibers
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074
open SourceCapFullDiskTransition SourceCapPositiveDeckMonodromy SourceCapFilledPositiveDeckHomeomorphism074
open GG25Canonical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
#check capBranchedProjection_divisor_iff
#check capBranchedProjection_axis
#check capCyclicCoverProjection_isCovering
#check capSheet_orbit_positive
#print capPositiveDeckOnFiber
#print capBranchedProjection
#print capFilledPositiveDeck
theorem outgoingProjection_iterate (k : ℕ) (r : CapFilledCarrier x d n) :
    capBranchedProjection x d n ((capFilledPositiveDeck x d n)^[k] r) = capBranchedProjection x d n r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact (SC03.actualPositiveDeck_project x d n _).trans ih
include hn in
theorem outgoingProjection_fibres (r s : CapFilledCarrier x d n) :
    capBranchedProjection x d n r = capBranchedProjection x d n s ↔
      ∃ k < n,(capFilledPositiveDeck x d n)^[k] r = s := by
  constructor
  · intro eq
    cases r with
    | inl r =>
      cases s with
      | inl s =>
        letI : NeZero n := ⟨hn.ne'⟩
        let b := capCyclicCoverProjection x d n r
        let u : capCyclicCoverProjection x d n ⁻¹' {b} := ⟨r,rfl⟩
        let v : capCyclicCoverProjection x d n ⁻¹' {b} := ⟨s,Subtype.ext eq.symm⟩
        obtain ⟨k,hk,h⟩ := capSheet_orbit_positive x d n u v
        let F (a : capCyclicCoverProjection x d n ⁻¹' {b}) : CapFilledCarrier x d n := .inl a.val
        have hf : Semiconj F (capPositiveDeckOnFiber x d n b) (capFilledPositiveDeck x d n) := fun _ => rfl
        exact ⟨k,hk,((hf.iterate_right k) u).symm.trans (congrArg F h)⟩
      | inr s =>
        have hh := (capBranchedProjection_divisor_iff x d n (.inr s)).mpr ⟨s,rfl⟩
        rw [←eq] at hh
        obtain ⟨p,hp⟩ := (capBranchedProjection_divisor_iff x d n (.inl r)).mp hh
        cases hp
    | inr r =>
      cases s with
      | inl s =>
        have hh := (capBranchedProjection_divisor_iff x d n (.inr r)).mpr ⟨r,rfl⟩
        rw [eq] at hh
        obtain ⟨p,hp⟩ := (capBranchedProjection_divisor_iff x d n (.inl s)).mp hh
        cases hp
      | inr s =>
        have hv := congrArg Subtype.val eq
        change (sourceCap x d).map r = (sourceCap x d).map s at hv
        obtain rfl := (sourceCap x d).map.isEmbedding.injective hv
        exact ⟨0,hn,rfl⟩
  · rintro ⟨k,_,rfl⟩
    exact (outgoingProjection_iterate x d n k r).symm
#print axioms outgoingProjection_fibres
#print axioms outgoingProjection_iterate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
