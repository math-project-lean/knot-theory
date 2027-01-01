import GeometryLocalizationFrames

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

theorem originalTarget_readout_inverse (i : (A).Chart) (z : (A).domain i)
    (w : EuclideanSpace ℝ (Fin 12)) :
    originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i z.val
      (originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z.val w) = w := by
  let p := (originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z).symm w
  have hr := originalTargetFrame_readout x d n S hS hAb pos anchor hn Q hReduction i z p
  have hv := originalTargetFrame_inverse_value x d n S hS hAb pos anchor hn Q hReduction i z w
  change (p.1,p.2.val) = _ at hv
  rw [hv] at hr
  exact hr.symm.trans ((originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i z).apply_symm_apply w)

theorem originalTarget_inverse_readout (i : (A).Chart) (z : (A).domain i)
    (p : NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z) :
    originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z.val
      (originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i z.val (p.1,p.2.val)) =
      (p.1,p.2.val) := by
  rw [← originalTargetFrame_readout x d n S hS hAb pos anchor hn Q hReduction i z p,
    ← originalTargetFrame_inverse_value x d n S hS hAb pos anchor hn Q hReduction i z,
    ContinuousLinearEquiv.symm_apply_apply]

theorem originalPhysicalTarget_target_inverse (i : (A).Chart) (z : (A).domain i)
    (w : EuclideanSpace ℝ (Fin 12)) :
    originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i z.val
      (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z.val w) = w := by
  change originalHalfDensity x d n S anchor hn Q i z.val •
    originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i z.val
      (originalInverseHalfDensity x d n S anchor hn Q i z.val •
        originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z.val w) = w
  rw [map_smul, originalTarget_readout_inverse x d n S hS hAb pos anchor hn Q hReduction i z,
    smul_smul, originalHalfDensity_mul_inverse x d n S anchor hn Q i z.val z.property, one_smul]

theorem originalPhysicalTarget_inverse_target (i : (A).Chart) (z : (A).domain i)
    (p : NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i z) :
    originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z.val
      (originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i z.val (p.1,p.2.val)) =
      (p.1,p.2.val) := by
  change originalInverseHalfDensity x d n S anchor hn Q i z.val •
    originalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z.val
      (originalHalfDensity x d n S anchor hn Q i z.val •
        originalTargetReadout x d n S hS hAb pos anchor hn Q hReduction i z.val (p.1,p.2.val)) = _
  rw [map_smul, originalTarget_inverse_readout x d n S hS hAb pos anchor hn Q hReduction i z,
    smul_smul]
  change (_⁻¹ * _) • (p.1,p.2.val) = _
  rw [inv_mul_cancel₀ (originalHalfDensity_pos x d n S anchor hn Q i z.val z.property).ne', one_smul]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
