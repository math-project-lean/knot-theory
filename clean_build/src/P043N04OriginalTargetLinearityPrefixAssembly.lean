import P043TargetActualScalarSmul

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

private theorem two_from_reads {M : Type*} [TopologicalSpace M]
    {A : NativeAtlasData M} {Y : A.Chart → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    {B : NativeAdjointData A Y} {R : NativeAlternatingTensorData A Y B 2}
    {H : NativeHodgeTwoData A Y}
    (c : ℝ) (a b : ActualNativeCores.SelfDual A Y B R H)
    (h : ∀ i z, z ∈ A.domain i → ∀ v : Fin 2 → A.Model,
      b.val.val i z v = c • a.val.val i z v) : b = c • a := by
  apply Subtype.ext
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousAlternatingMap.ext
  exact h i z hz

/-! Independently checked original two component of the complete scalar-multiplication equality. -/
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 600000 in
p043_original_target_observe "core_smul_two_component_private"
private def two_by_sector_reads (c : ℝ) (h2 : ∀i z,t.two i z=c•s.two i z) :=
  two_from_reads c
    (core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).2
    (core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd).2 (fun i z hz v =>
    let htRead := DFunLike.congr_fun
      (core_two_read x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd i z hz) v
    let hsRead := DFunLike.congr_fun
      (core_two_read x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd i z hz) v
    let hField := congrArg (e i).symm
      (DFunLike.congr_fun (h2 ((p043_linear_original_Q% w).D7.charts.finite.index i) z) v)
    let hEval := congrArg (e i).symm
      (show (c • s.two ((p043_linear_original_Q% w).D7.charts.finite.index i) z) v =
        c • s.two ((p043_linear_original_Q% w).D7.charts.finite.index i) z v from rfl)
    let hMap := map_smul (e i).symm c
      (s.two ((p043_linear_original_Q% w).D7.charts.finite.index i) z v)
    let hInput := congrArg (fun value => c • value) hsRead
    htRead.trans (hField.trans (hEval.trans (hMap.trans hInput.symm))))

private theorem p043OriginalCoreSmulTwoComponentProof :
    p043_original_scalar_whole_type% (@two_by_sector_reads.{u}) :=
  @two_by_sector_reads.{u}

p043_original_target_observe "core_smul_two_component"
theorem core_smul_two_component :
    p043_original_scalar_whole_type% (@p043OriginalCoreSmulTwoComponentProof.{u}) :=
  @p043OriginalCoreSmulTwoComponentProof.{u}

p043_original_target_observe "core_smul_two_component_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OriginalCoreSmulTwoComponentProof
  let publicInfo ← Lean.getConstInfo ``core_smul_two_component
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original smul component must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Original smul component changed full type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Original smul component is not the complete private proof constant"

p043_original_target_observe "core_smul_two_component_literal_original_api"
#check (fun (c : ℝ) (h2 : ∀i z,t.two i z=c•s.two i z) =>
  (core_smul_two_component x d n S hS hAb anchor hn w pos hR s t hs0 ht0 hs2 ht2 hsd htd c h2 :
    (core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd).2 = c • (core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd).2))
#print axioms p043OriginalCoreSmulTwoComponentProof
#print axioms core_smul_two_component

#print axioms core_scalar_read
#print axioms core_two_read
#print axioms core_add_of
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget

end
end P043N04OriginalTargetAssemblyPart5
