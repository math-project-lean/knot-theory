import GeometryTargetInverse

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

/-- The actual inverse target frame takes values in the original genuine
self-dual fibre, before its physical half-density scaling. -/
theorem originalTargetInverse_selfDual (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (w : EuclideanSpace ℝ (Fin 12)) :
    (H).star i z (originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z w).2 =
      (originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z w).2 := by
  let p := (originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i ⟨z,hz⟩).symm w
  have h := originalTargetFrame_inverse_value x d n S hS hAb pos anchor hn Q hReduction i ⟨z,hz⟩ w
  change (p.1,p.2.val) = originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z w at h
  rw [← h]
  exact p.2.property

/-- The physical inverse, with the SAME single inverse half-density, is
still in the literal original GG35 self-dual fibre. -/
theorem originalPhysicalTargetInverse_selfDual (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (w : EuclideanSpace ℝ (Fin 12)) :
    (H).star i z (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z w).2 =
      (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z w).2 := by
  change (H).star i z (originalInverseHalfDensity x d n S anchor hn Q i z •
    (originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z w).2) =
      originalInverseHalfDensity x d n S anchor hn Q i z •
        (originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z w).2
  rw [map_smul,originalTargetInverse_selfDual x d n S hS hAb pos anchor hn Q hReduction i z hz w]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
