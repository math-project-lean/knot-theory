import P043RotationCompactOriginalReadback
import P043RotationCompactOriginalOneLinearity
import P043RotationSelectedCoreLinearity

set_option linter.unusedSectionVars false




/-! Guarded compact projections of the exact original paired witness.
The ordinary comparison getter is reconstructed from the resolved original
witness type, so it has exactly the same universes, eight parameters and self.
No field-notation inference, assignments, new axioms, or kernel changes occur. -/
namespace P043OriginalLinearProjectionReview
open Lean Meta Elab Term

private def projectionPhase (label : String) : TermElabM Unit := do
  pure ()

private def guardedProjection (structureName projectionName : Name) (index : Nat)
    (value : Expr) : TermElabM Expr := do
  projectionPhase "PROJECTION:GUARD_ENTER"
  let value ← instantiateMVars value
  let valueType ← instantiateMVars (← whnf (← inferType value))
  projectionPhase "PROJECTION:WITNESS_TYPE_RESOLVED"
  let witnessFlags := Json.mkObj [
    ("value_has_mvars", toJson value.hasMVar),
    ("value_type_has_mvars", toJson valueType.hasMVar)]
  pure ()
  unless !value.hasMVar && !valueType.hasMVar do
    throwError "Original projection witness unresolved: value={value.hasMVar}, type={valueType.hasMVar}"
  let .const actualStructure levels := valueType.getAppFn
    | throwError "Original witness type has no constant structure head"
  unless actualStructure == structureName && valueType.getAppNumArgs == 8 do
    throwError "Original witness is not the exact eight-parameter PairedShape"
  let env ← getEnv
  let some info := env.getProjectionFnInfo? projectionName
    | throwError "Missing original projection metadata: {projectionName}"
  unless info.ctorName == structureName ++ `mk && info.numParams == 8 &&
      info.i == index && !info.fromClass do
    throwError "Unexpected original projection metadata: {projectionName}"
  let .ctorInfo ctor ← getConstInfo info.ctorName
    | throwError "Original projection constructor is not a constructor"
  unless ctor.induct == structureName && ctor.cidx == 0 &&
      ctor.numParams == 8 && ctor.numFields == 8 do
    throwError "Unexpected original PairedShape constructor metadata"
  let structureInfo ← getConstInfo structureName
  let projectionInfo ← getConstInfo projectionName
  unless projectionInfo.levelParams == structureInfo.levelParams &&
      levels.length == structureInfo.levelParams.length do
    throwError "Original projection universe parameter order does not match its structure"
  projectionPhase "PROJECTION:METADATA_CHECKED"
  let ordinaryField := mkAppN (mkConst projectionName levels) (valueType.getAppArgs.push value)
  unless !ordinaryField.hasMVar do
    throwError "Reconstructed original field retains unresolved metavariables"
  let projected := Expr.proj structureName index value
  projectionPhase "PROJECTION:BEFORE_PRIMITIVE_TYPE_INFERENCE"
  let projectedType ← instantiateMVars (← inferType projected)
  projectionPhase "PROJECTION:PRIMITIVE_TYPE_INFERRED"
  let ordinaryType ← instantiateMVars (← inferType ordinaryField)
  unless !projectedType.hasMVar && !ordinaryType.hasMVar do
    throwError "Original projection inferred types retain unresolved metavariables"
  projectionPhase "PROJECTION:ORDINARY_TYPE_INFERRED"
  unless ← isDefEq projectedType ordinaryType do
    throwError "Primitive original projection has a different type"
  projectionPhase "PROJECTION:TYPES_DEFEQ"
  unless ← isDefEq projected ordinaryField do
    throwError "Primitive original projection differs from the ordinary original field"
  projectionPhase "PROJECTION:VALUES_DEFEQ"
  let record := Json.mkObj [
    ("kind", toJson "GUARDED_PRIMITIVE_PROJECTION_OF_SAME_ORIGINAL_WITNESS"),
    ("structure", toJson structureName.toString),
    ("projection", toJson projectionName.toString),
    ("field_index", toJson index),
    ("constructor", toJson ctor.name.toString),
    ("parameter_count", toJson ctor.numParams),
    ("field_count", toJson ctor.numFields),
    ("universe_parameters", toJson (structureInfo.levelParams.map Name.toString)),
    ("original_getter_universe_order_matches_structure", toJson true),
    ("ordinary_getter_uses_exact_witness_type_parameters_and_same_witness", toJson true),
    ("witness_is_free_variable", toJson value.isFVar),
    ("witness_field_and_inferred_types_have_no_metavariables", toJson true),
    ("inferred_type_definitionally_equal", toJson true),
    ("ordinary_original_field_definitionally_equal", toJson true),
    ("ordinary_kernel_check_still_required", toJson true)]
  pure ()
  logInfo record.compress
  return projected

elab "p043_linear_original_B% " w:term:max : term => do
  projectionPhase "PROJECTION:MACRO_ENTER"
  let value ← elabTerm w none
  synthesizeSyntheticMVarsNoPostponing
  projectionPhase "PROJECTION:WITNESS_SYNTHESIZED"
  guardedProjection
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.B
    1 value

elab "p043_linear_original_Q% " w:term:max : term => do
  projectionPhase "PROJECTION:MACRO_ENTER"
  let value ← elabTerm w none
  synthesizeSyntheticMVarsNoPostponing
  projectionPhase "PROJECTION:WITNESS_SYNTHESIZED"
  guardedProjection
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.Q
    0 value

end P043OriginalLinearProjectionReview


/-! Exact linearity and selected-chart readback of the actual retained
column of the compact rotation. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalSourceSections P037PairedNative P037SameWitness
private theorem add_of_exact_reads {α : Type*} [Add α]
    {a a' b b' c c' : α} (ha : a=a') (hb : b=b') (hc : c=c')
    (h : a'=b'+c') : a=b+c :=
  ha.trans (h.trans (congrArg₂ (fun x y : α => x+y) hb hc).symm)

private theorem smul_of_exact_reads {α : Type*} [SMul ℝ α]
    (r : ℝ) {a a' b b' : α} (ha : a=a') (hb : b=b')
    (h : a'=r•b') : a=r•b :=
  ha.trans (h.trans (congrArg (fun x : α => r•x) hb).symm)


section AbstractFieldReadback
universe uRead vRead
variable (xR : TargetSpectralPoint) (dR : SourceWorkingDisk xR) (nR : ℕ)
  (SR : ASDSetup.Raw.{uRead} dR.disk nR xR.omega)
  (hSR : SR.GeometryConditions) (hAbR : EndpointIndexContracts.AbelianBoundary SR)
  (anchorR : Circle) (hnR : 0<nR) (D7R : GG07Data xR dR nR SR hnR)
local instance : TopologicalSpace (ActualTwoCapAttachment xR dR SR.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology xR dR SR.completion
variable (D28R : GG28Data xR dR nR SR hSR hAbR anchorR hnR D7R)
  (D29R : GG29Data xR dR nR SR hSR hAbR anchorR hnR D7R D28R)
local notation "ReadCore" => P043RotationSelectedCore.Core xR dR nR SR hSR hAbR anchorR hnR D7R D28R D29R
local instance : SMul ℝ ReadCore := (Submodule.module ReadCore).toSMul

private theorem core_add_from_field_read {V : Type vRead} [Add V]
    (F : V → ReadCore)
    (g : V → Normalized809Index xR dR nR SR → E4 → (E4 →L[ℝ] AdjointModel))
    (hRead : ∀ a i z, z∈D7R.native.domain i → ∀ v : Fin 1→E4,
      selectedCoordinates xR dR nR SR hSR hAbR anchorR hnR D7R i ((F a).val i z v) =
        g a (D7R.charts.finite.index i) z (v 0))
    (hAdd : ∀ s t i z, g (s+t) i z=g s i z+g t i z)
    (s t : V) : F (s+t)=F s+F t := by
  apply P043RotationSelectedCore.eq_add_of_read xR dR nR SR hSR hAbR anchorR hnR D7R D28R D29R
    (F s) (F t) (F (s+t))
  intro i z hz v
  have hOne : g (s+t) (D7R.charts.finite.index i) z (v 0) =
      g s (D7R.charts.finite.index i) z (v 0)+g t (D7R.charts.finite.index i) z (v 0) :=
    congrArg (fun L : E4→L[ℝ]AdjointModel => L (v 0)) (hAdd s t (D7R.charts.finite.index i) z)
  exact add_of_exact_reads (hRead (s+t) i z hz v) (hRead s i z hz v) (hRead t i z hz v) hOne


private theorem core_smul_from_field_read {V : Type vRead} [SMul ℝ V]
    (F : V → ReadCore)
    (g : V → Normalized809Index xR dR nR SR → E4 → (E4 →L[ℝ] AdjointModel))
    (hRead : ∀ a i z, z∈D7R.native.domain i → ∀ v : Fin 1→E4,
      selectedCoordinates xR dR nR SR hSR hAbR anchorR hnR D7R i ((F a).val i z v) =
        g a (D7R.charts.finite.index i) z (v 0))
    (hSmul : ∀ (c : ℝ) s i z, g (c•s) i z=c•g s i z)
    (c : ℝ) (s : V) : F (c•s)=c•F s := by
  apply P043RotationSelectedCore.eq_smul_of_read xR dR nR SR hSR hAbR anchorR hnR D7R D28R D29R c
    (F s) (F (c•s))
  intro i z hz v
  have hOne : g (c•s) (D7R.charts.finite.index i) z (v 0) =
      c•g s (D7R.charts.finite.index i) z (v 0) :=
    congrArg (fun L : E4→L[ℝ]AdjointModel => L (v 0)) (hSmul c s (D7R.charts.finite.index i) z)
  exact smul_of_exact_reads c (hRead (c•s) i z hz v) (hRead s i z hz v) hOne


end AbstractFieldReadback
#print axioms core_add_from_field_read
#print axioms core_smul_from_field_read

/-- Bundle the already proved laws over abstract module carriers. The public
map below instantiates this helper with the same actual source/selected core. -/
def bundleOriginalCoreLinearMap {V W : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]
    (f : V → W)
    (hAdd : ∀ s t, f (s+t)=f s+f t)
    (hSmul : ∀ (c : ℝ) s, f (c•s)=c•f s) : V →ₗ[ℝ] W where
  toFun := f
  map_add' := hAdd
  map_smul' := hSmul


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn (p043_linear_original_Q% w) hR
local notation "Dnative" => P026Original.ofOriginal x d n S hS hAb pos anchor hn (p043_linear_original_Q% w) hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
local notation "NativeSelectedCore" =>
  P043RotationSelectedCore.Core x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7
    (D).D28 (D).D29

local instance : SMul ℝ NativeSelectedCore :=
  (Submodule.module NativeSelectedCore).toSMul

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

private def core_add_proof (s t : OriginalCore S 1 R) :=
  core_add_from_field_read x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7 (Dnative).D28 (Dnative).D29
    (core x d n S hn anchor w hS hAb pos hR R)
    (one x d n S hn anchor w hS hAb pos hR R)
    (core_read x d n S hn anchor w hS hAb pos hR R)
    (one_add x d n S hn anchor w hS hAb pos hR R) s t


#check (core_add_proof x d n S hn anchor w hS hAb pos hR R :
    ∀ s t : OriginalCore S 1 R,
    core x d n S hn anchor w hS hAb pos hR R (s+t)=
      core x d n S hn anchor w hS hAb pos hR R s+core x d n S hn anchor w hS hAb pos hR R t)

theorem core_add (s t : OriginalCore S 1 R) :
    @Eq NativeSelectedCore
      (core x d n S hn anchor w hS hAb pos hR R (s+t))
      (@Add.add NativeSelectedCore (inferInstance : Add NativeSelectedCore)
        (core x d n S hn anchor w hS hAb pos hR R s)
        (core x d n S hn anchor w hS hAb pos hR R t)) :=
  core_add_proof x d n S hn anchor w hS hAb pos hR R s t


#check (core_add x d n S hn anchor w hS hAb pos hR R :
    ∀ s t : OriginalCore S 1 R,
    core x d n S hn anchor w hS hAb pos hR R (s+t)=
      core x d n S hn anchor w hS hAb pos hR R s+core x d n S hn anchor w hS hAb pos hR R t)

private def core_smul_proof (c : ℝ) (s : OriginalCore S 1 R) :=
  core_smul_from_field_read x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7 (Dnative).D28 (Dnative).D29
    (core x d n S hn anchor w hS hAb pos hR R)
    (one x d n S hn anchor w hS hAb pos hR R)
    (core_read x d n S hn anchor w hS hAb pos hR R)
    (one_smul x d n S hn anchor w hS hAb pos hR R) c s


#check (letI : SMul ℝ (P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) := (Submodule.module (P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)).toSMul; (core_smul_proof x d n S hn anchor w hS hAb pos hR R : ∀ (c : ℝ) (s : OriginalCore S 1 R), core x d n S hn anchor w hS hAb pos hR R (c•s)= c•core x d n S hn anchor w hS hAb pos hR R s))

theorem core_smul (c : ℝ) (s : OriginalCore S 1 R) :
    @Eq NativeSelectedCore
      (core x d n S hn anchor w hS hAb pos hR R (c•s))
      (@SMul.smul ℝ NativeSelectedCore (Submodule.module NativeSelectedCore).toSMul c
        (core x d n S hn anchor w hS hAb pos hR R s)) :=
  core_smul_proof x d n S hn anchor w hS hAb pos hR R c s


#check (letI : SMul ℝ (P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) := (Submodule.module (P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)).toSMul; (core_smul x d n S hn anchor w hS hAb pos hR R : ∀ (c : ℝ) (s : OriginalCore S 1 R), core x d n S hn anchor w hS hAb pos hR R (c•s)= c•core x d n S hn anchor w hS hAb pos hR R s))

#check (Submodule.addCommMonoid (OriginalCore S 1 R))

#check (Submodule.module (OriginalCore S 1 R))

#check (Submodule.addCommMonoid NativeSelectedCore)

#check (Submodule.module NativeSelectedCore)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal

-- No private/generated/kind filtering: audit every local stored declaration.
run_cmd do
  let env := (← Lean.getEnv).setExporting false
  let infos ← env.getLocalConstantInfos (skipTheoremSubDecls := false)
  unless !infos.isEmpty do throwError "No local declarations found for complete axiom audit"
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut badNames : Array Lean.Name := #[]
  for ci in infos do
    pure ()
    let axs ← Lean.collectAxioms ci.name
    let bad := axs.filter (fun a => !allowed.contains a)
    let record := Lean.Json.mkObj [
      ("declaration", Lean.toJson ci.name.toString),
      ("axioms", Lean.toJson (axs.toList.map Lean.Name.toString)),
      ("forbidden", Lean.toJson (bad.toList.map Lean.Name.toString))]
    IO.println ("P043_ALL_LOCAL_AXIOMS " ++ record.compress)
    if !bad.isEmpty then badNames := badNames.push ci.name
  IO.println ("P043_ALL_LOCAL_COUNT " ++ toString infos.size)
  unless badNames.isEmpty do
    throwError "Forbidden recursive axioms in local declarations: {badNames}"
  pure ()
  IO.println "P043_ALL_LOCAL_AXIOMS_OK"
