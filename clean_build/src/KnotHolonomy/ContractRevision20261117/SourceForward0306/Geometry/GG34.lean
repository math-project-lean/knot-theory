import P030GG34Schema

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction NativeInvariantSmoothing P026Hodge P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "e" => selectedBasis x d n S hn Q.D7
local notation "B" => (P).D28.native
local notation "R" => (P).D29.tensor.alternating 2
local notation "Family" => NativeCompactCore.RawFamily A
  (fun i => NativeAlternating (A).dimension 2 (F i))

namespace Geometry.GG34

/-- Construct every frozen GG34 field on the actual C0 atlas, metric and
selected P026 fibre. The earlier qualified Hodge construction is reused. -/
def actualData : GG34Data x d n S hS hAb anchor hn Q where
  coefficient_formula := selectedStar_coefficients x d n S hn Q.g Q.D7 Q.D8 F
  oriented_frame_formula := originalHodge_orientedFrame_coefficients x d n S hS hAb anchor hn Q
  inverse_metric_jets := originalInverseGram_finiteSmooth x d n S anchor hn Q
  density_jets := originalMetricDensity_finiteSmooth x d n S anchor hn Q
  original_metric := Q.D8.actualTensor
  selfdual_fixed := nativeSelfDualProjection_fixed A F H
  antiselfdual_fixed := originalAntiSelfDualValue_star x d n S hS hAb anchor hn Q
  selfdual_idempotent := originalSelfDualValue_idempotent x d n S hS hAb anchor hn Q
  antiselfdual_idempotent := originalAntiSelfDualValue_idempotent x d n S hS hAb anchor hn Q
  self_after_anti_zero := originalSelfDual_after_AntiSelfDual x d n S hS hAb anchor hn Q
  anti_after_self_zero := originalAntiSelfDual_after_SelfDual x d n S hS hAb anchor hn Q
  projector_decomposition := originalSelfDual_add_AntiSelfDual x d n S hS hAb anchor hn Q

end Geometry.GG34
end KnotHolonomy.ContractRevision20261117.SourceForward0306
