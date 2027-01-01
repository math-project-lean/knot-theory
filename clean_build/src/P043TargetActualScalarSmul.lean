import P043TargetActualAtAddition

set_option linter.unusedSectionVars false
section P043N04OriginalTargetAssemblyPart5


/-! Pointwise linearity of the actual scalar and genuine SD2 compact target. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections P043RotationFullOrderedSection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
open P030ExactHodge P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget.selectedTargetAttachmentTopology
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget.selectedTargetAttachmentCompactSpace
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn (p043_linear_original_Q% w) hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7

variable (s t u : SourceSection x d n S hn (p043_linear_original_Q% w).D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id)
  (hs0 : SmoothScalar x d n S hS hAb anchor hn w pos hR s)
  (ht0 : SmoothScalar x d n S hS hAb anchor hn w pos hR t)
  (hu0 : SmoothScalar x d n S hS hAb anchor hn w pos hR u)
  (hs2 : SmoothTwo x d n S hS hAb anchor hn w pos hR s)
  (ht2 : SmoothTwo x d n S hS hAb anchor hn w pos hR t)
  (hu2 : SmoothTwo x d n S hS hAb anchor hn w pos hR u)
  (hsd : SelfDual x d n S hS hAb anchor hn w pos hR s)
  (htd : SelfDual x d n S hS hAb anchor hn w pos hR t)
  (hud : SelfDual x d n S hS hAb anchor hn w pos hR u)

section
variable (D7 : GG07Data x d n S hn)
    (D28 : GG28Data x d n S hS hAb anchor hn D7)
    (D29 : GG29Data x d n S hS hAb anchor hn D7 D28)
private theorem scalar_from_reads (c : ℝ)
    (v y : P043RotationSelectedOrdered.Core x d n S hS hAb anchor hn D7 D28 D29 0)
    (h : ∀ i z, z ∈ D7.native.domain i → ∀ a : Fin 0 → E4,
      selectedCoordinates x d n S hS hAb anchor hn D7 i (y.val i z a) =
        c • selectedCoordinates x d n S hS hAb anchor hn D7 i (v.val i z a)) :
    y = c • v := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro a
  apply (selectedCoordinates x d n S hS hAb anchor hn D7 i).injective
  exact (h i z hz a).trans
    (map_smul (selectedCoordinates x d n S hS hAb anchor hn D7 i) c (v.val i z a)).symm
end

/-! Independently checked original scalar component of the complete scalar-multiplication equality. -/
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 600000 in
p043_original_target_observe "core_smul_scalar_component_private"
private def p043OriginalCoreSmulScalarComponentProof (c : ℝ) (h0 : ∀i z,t.scalar i z=c•s.scalar i z) :=
  scalar_from_reads x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7 (P).D28 (P).D29 c
    (core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).1
    (core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd).1 (fun i z hz v =>
      let htRead := core_scalar_read x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd i z hz v
      let hsRead := core_scalar_read x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd i z hz v
      let hScalar := h0 ((p043_linear_original_Q% w).D7.charts.finite.index i) z
      htRead.trans (hScalar.trans (congrArg (fun value : AdjointModel => c • value) hsRead).symm))

p043_original_target_observe "core_smul_scalar_component"
theorem core_smul_scalar_component :
    p043_original_scalar_whole_type% (@p043OriginalCoreSmulScalarComponentProof.{u}) :=
  @p043OriginalCoreSmulScalarComponentProof.{u}

p043_original_target_observe "core_smul_scalar_component_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OriginalCoreSmulScalarComponentProof
  let publicInfo ← Lean.getConstInfo ``core_smul_scalar_component
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original smul component must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Original smul component changed full type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Original smul component is not the complete private proof constant"

p043_original_target_observe "core_smul_scalar_component_literal_original_api"
#check (fun (c : ℝ) (h0 : ∀i z,t.scalar i z=c•s.scalar i z) =>
  (core_smul_scalar_component x d n S hS hAb anchor hn w pos hR s t hs0 ht0 hs2 ht2 hsd htd c h0 :
    (core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd).1 = c • (core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).1))
#print axioms p043OriginalCoreSmulScalarComponentProof
#print axioms core_smul_scalar_component
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget

end
end P043N04OriginalTargetAssemblyPart5
