import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalDeckNormalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25LocalSheetLabel

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.Family KnotComplement
open GG20 GG22 GG24 GG21WithinGlobalReturn GG21ConjugationFunctor GG26CanonicalFibre
open GG21DiagonalAdjoint GG21AdjointConjugation GG01
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)

open Filter
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open scoped _root_.Topology
local notation "F" => actualCanonicalPhysicalFrame x d S hS hAb anchor
local notation "R" => rho S hS hAb anchor
local notation "D" => actualOutgoingPositiveDeck x d S.completion n

include hPositive D20 in
theorem actualFrame_iterate_signedForward (k : ℕ) (e : ActualPulledEndCover x d S)
    (v : V S hS hAb anchor) :
    HEq (F ((D : _ → _)^[k] e) (R (k : ZMod n) v)) (F e v) := by
  induction k with
  | zero => simp only [Nat.cast_zero, Function.iterate_zero_apply, rho_zero]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_comm (k : ZMod n) 1, rho_add]
    exact (heq_of_eq (actualCanonicalPhysicalFrame_positiveDeck x d S hS hAb hPositive anchor D20 _ _)).trans ih

include hPositive D20 in
theorem actualFrame_iterate_signedReverse (k : ℕ) (e : ActualPulledEndCover x d S)
    (v : V S hS hAb anchor) :
    HEq (F e (R (-(k : ZMod n)) v)) (F ((D : _ → _)^[k] e) v) := by
  have H := actualFrame_iterate_signedForward x d S hS hAb hPositive anchor D20 k e
    (R (-(k : ZMod n)) v)
  rw [← rho_add, add_neg_cancel, rho_zero] at H
  exact H.symm

include hPositive D20 in
theorem actualFrame_overlap_signedLabel [NeZero n]
    (a b q : physicalEndOpen S.completion true)
    (ha : q ∈ actualPhysicalBranchDomain x d S.completion n a)
    (hb : q ∈ actualPhysicalBranchDomain x d S.completion n b) :
    ∃ k : ℕ, k < n ∧ ∀ᶠ z in 𝓝 q, ∀ v : V S hS hAb anchor,
      F (actualBranchSheet x d S b z) (R (k : ZMod n) v) = F (actualBranchSheet x d S a z) v ∧
      F (actualBranchSheet x d S a z) (R (-(k : ZMod n)) v) = F (actualBranchSheet x d S b z) v := by
  obtain ⟨k,hk,H⟩ := actualOverlapSheetLabel_positive x d S a b q ha hb
  refine ⟨k,hk,?_⟩
  filter_upwards [H] with z hz
  intro v
  have h₁ := actualFrame_iterate_signedForward x d S hS hAb hPositive anchor D20 k
    (actualBranchSheet x d S a z) v
  have h₂ := actualFrame_iterate_signedReverse x d S hS hAb hPositive anchor D20 k
    (actualBranchSheet x d S a z) v
  rw [hz] at h₁ h₂
  exact ⟨eq_of_heq h₁,eq_of_heq h₂⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualFrame_iterate_signedForward
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualFrame_iterate_signedReverse
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualFrame_overlap_signedLabel
