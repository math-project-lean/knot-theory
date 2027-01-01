import P043N04OriginalTargetSmulProofAssembly

set_option maxErrors 1

/-! Preserved helper module: P043RotationSelectedTargetLinearity. -/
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
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7

variable (s t u : SourceSection x d n S hn w.Q.D7.charts.beta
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

/-! Read the exact original homogeneous HSMul dictionary from the fully applied
already checked whole theorem. No instance is synthesized or reconstructed here. -/
namespace OriginalHSMulFromWholeProof
open Lean Meta Elab Term in
elab "p043_original_target_hsmul% " supplied:term:max : term => do
  let proofExpression ← instantiateMVars (← elabTerm supplied none)
  if proofExpression.hasMVar || proofExpression.hasLooseBVars then
    throwError "Original whole smul supplier remains unresolved or has loose variables"
  let proofExpression := proofExpression.consumeMData
  let proofArguments := proofExpression.getAppArgs
  unless proofExpression.getAppFn.isConstOf ``core_smul_of && proofArguments.size == 22 do
    throwError "HSMul reuse requires the exact fully applied original core_smul_of with22 arguments"
  let proofType ← instantiateMVars (← inferType proofExpression)
  if proofType.hasMVar || proofType.hasLooseBVars then
    throwError "Original whole smul supplier type remains unresolved or has loose variables"
  pure ()
  let equation := proofType.consumeMData
  let equationArguments := equation.getAppArgs
  unless equation.getAppFn.isConstOf ``Eq && equationArguments.size == 3 do
    throwError "Original whole smul supplier must conclude its complete equality"
  let isOriginalCore (termExpression : Expr) (tailExpressions : Array Expr) : Bool := Id.run do
    let termExpression := termExpression.consumeMData
    let coreArguments := termExpression.getAppArgs
    if !termExpression.getAppFn.isConstOf ``core || coreArguments.size != 15 then
      return false
    for index in [:11] do
      if coreArguments[index]!.consumeMData != proofArguments[index]!.consumeMData then
        return false
    return (coreArguments.extract 11 15).map Expr.consumeMData ==
      tailExpressions.map Expr.consumeMData
  unless isOriginalCore equationArguments[1]!
      #[proofArguments[12]!, proofArguments[14]!, proofArguments[16]!, proofArguments[18]!] do
    throwError "Original whole smul supplier changed t or its original scalar/two/self-duality witnesses"
  let rhsExpression := equationArguments[2]!.consumeMData
  let rhsArguments := rhsExpression.getAppArgs
  unless rhsExpression.getAppFn.isConstOf ``HSMul.hSMul && rhsArguments.size == 6 do
    throwError "Original whole smul result must retain its exact HSMul.hSMul application"
  unless rhsArguments[0]!.consumeMData.isConstOf ``Real do
    throwError "Original whole smul scalar carrier must remain Real"
  unless rhsArguments[1]!.consumeMData == rhsArguments[2]!.consumeMData do
    throwError "Original whole smul dictionary reuse requires raw-equal homogeneous carrier expressions"
  unless rhsArguments[4]!.consumeMData == proofArguments[19]!.consumeMData do
    throwError "Original whole smul supplier changed the original scalar c"
  unless isOriginalCore rhsArguments[5]!
      #[proofArguments[11]!, proofArguments[13]!, proofArguments[15]!, proofArguments[17]!] do
    throwError "Original whole smul supplier changed s or its original scalar/two/self-duality witnesses"
  -- Return this exact stored subexpression, with no new instance construction.
  let originalDictionary := rhsArguments[3]!
  if originalDictionary.hasMVar || originalDictionary.hasLooseBVars then
    throwError "Original HSMul dictionary contains unresolved or loose variables"
  let dictionaryType ← instantiateMVars (← inferType originalDictionary)
  if dictionaryType.hasMVar || dictionaryType.hasLooseBVars then
    throwError "Original HSMul dictionary type contains unresolved or loose variables"
  let dictionaryType := dictionaryType.consumeMData
  let dictionaryArguments := dictionaryType.getAppArgs
  unless dictionaryType.getAppFn.isConstOf ``HSMul && dictionaryArguments.size == 3 do
    throwError "Original HSMul dictionary must have its original HSMul type"
  for index in [:3] do
    unless dictionaryArguments[index]!.consumeMData == rhsArguments[index]!.consumeMData do
      throwError "Original HSMul dictionary type changed a scalar or carrier expression"
  pure ()
  return originalDictionary
end OriginalHSMulFromWholeProof

p043_original_target_observe "core_smul_original_type_readback"
#check (fun (c : ℝ) (h0 : ∀i z,t.scalar i z=c•s.scalar i z)
    (h2 : ∀i z,t.two i z=c•s.two i z) =>
  letI originalTargetHSMul : HSMul ℝ
      (TargetCore x d n S hS hAb anchor hn w pos hR)
      (TargetCore x d n S hS hAb anchor hn w pos hR) :=
    p043_original_target_hsmul% (core_smul_of x d n S hS hAb anchor hn w pos hR
      s t hs0 ht0 hs2 ht2 hsd htd c h0 h2);
  (core_smul_of x d n S hS hAb anchor hn w pos hR s t hs0 ht0 hs2 ht2 hsd htd c h0 h2 :
    core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd=
      ((c•core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd) :
        TargetCore x d n S hS hAb anchor hn w pos hR)))
#print axioms core_smul_of

#print axioms core_scalar_read
#print axioms core_two_read
#print axioms core_add_of
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget

end
end P043N04OriginalTargetAssemblyPart5
