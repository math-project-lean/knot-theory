import KnotHolonomy.ProofExecution20261113.S4OriginalRotationRoundL2Isometry
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open Set Filter MeasureTheory Function Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativePlusParentQuotientAction

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B638:{stage}:NOT_PASS {← IO.monoMsNow}"
  let e ← IO.getStderr
  e.putStrLn message
  e.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c1181589e51e_B638_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B638" then
    IO.FS.withFile "B638_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private def exprHeadDescription (expr : Lean.Expr) : Lean.MetaM String := do
  let expr := expr.consumeMData
  let head := expr.getAppFn'
  let suffix := if expr.isApp then s!"/{expr.getAppNumArgs}" else ""
  let label ← match head.consumeMData with
    | .bvar index => pure s!"bvar[{index}]"
    | .fvar id => do
        let decl ← id.getDecl
        pure s!"fvar({decl.userName}, let={decl.isLet}, binder={reprStr decl.binderInfo})"
    | .mvar _ => pure "mvar"
    | .sort level => pure s!"sort({reprStr level})"
    | .const name levels => pure s!"const({name}, levels={reprStr levels})"
    | .app .. => pure "app"
    | .lam name _ _ info => pure s!"lambda({name}, {reprStr info})"
    | .forallE name _ _ info => pure s!"forall({name}, {reprStr info})"
    | .letE name _ _ _ nondep => pure s!"let({name}, nondep={nondep})"
    | .lit _ => pure "literal"
    | .mdata _ _ => pure "metadata"
    | .proj name index _ => pure s!"projection({name}, {index})"
  return label ++ suffix

private def preferFirstShapeDifference (a b : Lean.MetaM (Option String)) :
    Lean.MetaM (Option String) := do
  if let some message ← a then
    return some message
  b

private partial def firstShapeDifference
    (expected inferred : Lean.Expr) (path : String) (fuel : Nat) :
    Lean.MetaM (Option String) := do
  let expected := expected.consumeMData
  let inferred := inferred.consumeMData
  if expected.equal inferred then
    return none
  if fuel == 0 then
    return some s!"{path}: depth limit"
  let next part a b := do
    let result ← firstShapeDifference a b (path ++ "/" ++ part) (fuel - 1)
    if let some s := result then
      if s.length < 1500 then
        let e ← exprHeadDescription expected
        let i ← exprHeadDescription inferred
        return some (s ++ "\nthrough " ++ part ++ " of " ++ e ++ " against " ++ i)
    pure result
  let describe : Lean.MetaM (Option String) := do
    let e ← exprHeadDescription expected
    let i ← exprHeadDescription inferred
    return some s!"{path}: expected={e}; inferred={i}"
  match expected, inferred with
  | .app f a, .app g b =>
      preferFirstShapeDifference (next "fn" f g) (next "arg" a b)
  | .lam _ a b i, .lam _ c d j
  | .forallE _ a b i, .forallE _ c d j =>
      if i != j then describe
      else preferFirstShapeDifference (next "domain" a c) (next "body" b d)
  | .letE _ a v b i, .letE _ c w d j =>
      if i != j then describe
      else
        let valuesAndBodies := preferFirstShapeDifference (next "letValue" v w) (next "letBody" b d)
        preferFirstShapeDifference (next "letType" a c) valuesAndBodies
  | .proj s i a, .proj t j b =>
      if s == t && i == j then next "projection" a b else describe
  | _, _ => describe

local elab "b638_exact_native_parent_prefix " rawTerm:term : term => do
  let raw ← Lean.Elab.Term.elabTerm rawTerm none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let raw ← Lean.instantiateMVars raw
  let raw := (← Lean.Meta.zetaReduce raw).consumeMData
  unless raw.isAppOfArity ``S4NativeRoundL2Quotient.RoundL2Raw 3 do
    throwError ("B638 Raw type: " ++ (← exprHeadDescription raw))
  let rawArgs := raw.getAppArgs
  let (group, inner) ← Lean.Meta.lambdaTelescope rawArgs[1]! fun points norm => do
    let some group := norm.find? (fun e => e.isAppOfArity ``TensorProduct.instNormedAddCommGroup 8)
      | throwError "B638 original Raw norm does not expose the native tensor dictionary"
    let .const _ levels := group.getAppFn.consumeMData
      | throwError "B638 malformed native tensor normed group"
    let inner := Lean.mkAppN (Lean.mkConst ``TensorProduct.instInnerProductSpace levels)
      group.getAppArgs
    pure (← Lean.Meta.mkLambdaFVars points group, ← Lean.Meta.mkLambdaFVars points inner)
  liftM (recordBoundary "ORIGINAL_RAW_FIBRE_AND_TOPOLOGY_READY")
  let proof := Lean.mkAppN
    (Lean.mkConst
      ``S4OriginalRotationRoundL2Isometry.original_native_action_isometric_on_the_same_round_l2_quotient
      [.param `u])
    #[rawArgs[0]!, group, inner, rawArgs[2]!]
  if proof.hasMVar || proof.hasSorry then
    throwError "B638 the actual native B565 specialization has an unresolved input"
  liftM (recordBoundary "ACTUAL_B565_NATIVE_PREFIX_SUBMITTED")
  pure proof

set_option linter.defProp false in
private noncomputable def actualB565NativePlusPrefix
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4) :=
  letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  b638_exact_native_parent_prefix (S4NativeRoundL2Quotient.RoundL2Raw (TwistedPlus E))

run_cmd do
  let some declaration := (← Lean.getEnv).find? ``actualB565NativePlusPrefix
    | throwError "B638 missing the independently declared B565 prefix"
  let some proof := declaration.value? (allowOpaque := true)
    | throwError "B638 missing the checked native B565 specialization value"
  if declaration.isAxiom || declaration.type.hasSorry || proof.hasSorry then
    throwError "B638 incomplete native B565 specialization"
  liftM (recordBoundary "ACTUAL_B565_NATIVE_PREFIX_DECLARATION_AVAILABLE")

local elab "b638_fully_apply_native_parent " bundleTerm:term : term => do
  let bundle ← Lean.Elab.Term.elabTerm bundleTerm none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let bundle ← Lean.instantiateMVars bundle
  let some prefixDeclaration := (← Lean.getEnv).find? ``actualB565NativePlusPrefix
    | throwError "B638 the independently checked native B565 prefix is unavailable"
  let some prefixProof := prefixDeclaration.value? (allowOpaque := true)
    | throwError "B638 cannot recover the exact native B565 prefix expression"
  let prefixProof := prefixProof.instantiateLevelParams prefixDeclaration.levelParams [.param `u]
  let parent := (← Lean.Meta.zetaReduce (Lean.mkApp prefixProof bundle).headBeta).consumeMData
  unless parent.isAppOfArity
    ``S4OriginalRotationRoundL2Isometry.original_native_action_isometric_on_the_same_round_l2_quotient 4 do
    throwError "B638 expected the direct published B565 specialization through its four actual inputs"
  let parentType ← Lean.Meta.inferType parent
  Lean.Meta.forallTelescopeReducing parentType fun parameters conclusion => do
    unless parameters.size == 9 && conclusion.consumeMData.isAppOfArity ``Exists 2 do
      throwError "B638 the exact B565 input telescope or literal parent result changed"
    let inverseType := (← Lean.Meta.zetaReduce (← Lean.Meta.inferType parameters[5]!)).consumeMData
    unless inverseType.isAppOfArity ``Continuous 5 do
      throwError "B638 expected the exact parent-compatible inverse continuity argument"
    liftM (recordBoundary "B565_ALL_EXPLICIT_NATIVE_PARAMETERS_READY")
    let applied := Lean.mkAppN parent parameters
    let proof ← Lean.Meta.mkLambdaFVars parameters applied
    if proof.hasMVar || proof.hasSorry then
      throwError "B638 cannot check the fully applied actual B565 term"
    liftM (recordBoundary "FULLY_SATURATED_ACTUAL_B565_TERM_SUBMITTED")
    pure proof

set_option linter.defProp false in
private noncomputable def actualB565NativePlusApplied
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4) :=
  b638_fully_apply_native_parent E

run_cmd do
  let some declaration := (← Lean.getEnv).find? ``actualB565NativePlusApplied
    | throwError "B638 missing the independently declared fully applied parent"
  let some proof := declaration.value? (allowOpaque := true)
    | throwError "B638 missing the fully applied actual B565 value"
  if declaration.isAxiom || declaration.type.hasSorry || proof.hasSorry then
    throwError "B638 did not accept the fully applied actual B565 value"
  liftM (recordBoundary "FULLY_SATURATED_ACTUAL_B565_DECLARATION_AVAILABLE")

private def normalizedNativeResultShape (type : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let type ← Lean.Meta.zetaReduce (← Lean.instantiateMVars type)
  let sameSphere := type.replace fun e =>
    if e.isConstOf ``S4NativeSpinBundles.S4 || e.isConstOf ``S4NativeClifford.S4 then
      some (Lean.mkConst ``S4StereographicMetric.S4)
    else none
  pure <| sameSphere.replace fun e => do
    let e := e.consumeMData
    if !(e.isAppOfArity ``Eq.rec 6 || e.isAppOfArity ``Eq.ndrec 6) then
      none
    else
      let .app cast proof := e | none
      let normalized := proof.headBeta
      if normalized.equal proof then none else some (Lean.mkApp cast normalized)

private theorem continuousOfAgreedNativeInverseValues {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (original parent : X → Y) (agree : ∀ q, original q = parent q)
    (hOriginal : Continuous original) : Continuous parent :=
  Eq.mp (congrArg (fun f : X → Y => Continuous f) (funext agree)) hOriginal

private def exactNativeTensorModuleEq (native parent : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let moduleType ← Lean.Meta.inferType native
  let .sort level ← Lean.Meta.whnf (← Lean.Meta.inferType moduleType)
    | throwError "B638 expected the exact tensor Module sort"
  let expected := Lean.mkAppN (Lean.mkConst ``Eq [level]) #[moduleType, native, parent]
  let refl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [level]) moduleType native
  let proof := Lean.mkApp (.lam `sameModule expected (.bvar 0) .default) refl
  liftM (recordBoundary "POINTWISE_MODULE_EQUALITY_KERNEL_BEGIN")
  match Lean.Kernel.check (← Lean.getEnv) (← Lean.getLCtx) proof with
  | .ok _ =>
      liftM (recordBoundary "POINTWISE_MODULE_EQUALITY_KERNEL_ACCEPTED")
      pure proof
  | .error error =>
      throwError m!"B638 exact Module argument: {error.toMessageData (← Lean.getOptions)}"

private partial def nativeInversePointwiseHEq
    (native parent : Lean.Expr) (remaining : Nat) : Lean.MetaM Lean.Expr := do
  let native := native.headBeta.consumeMData
  let parent := parent.headBeta.consumeMData
  if native.equal parent then
    return ← Lean.Meta.mkHEqRefl native
  if remaining == 0 then
    throwError "B638 original inverse at a shared point exceeded congruence depth"
  let nativeHead := native.getAppFn
  let parentHead := parent.getAppFn
  if nativeHead.isConstOf ``TensorProduct.instModule && parentHead.isConstOf ``NormedSpace.toModule then
    return ← Lean.Meta.mkHEqOfEq (← exactNativeTensorModuleEq native parent)
  if nativeHead.isConstOf ``NormedSpace.toModule && parentHead.isConstOf ``TensorProduct.instModule then
    let proof ← exactNativeTensorModuleEq parent native
    return ← Lean.Meta.mkHEqOfEq (← Lean.Meta.mkEqSymm proof)
  if (← Lean.Meta.isProof native) && (← Lean.Meta.isProof parent) then
    let proof ← Lean.Meta.mkAppM ``Subsingleton.elim #[native, parent]
    return ← Lean.Meta.mkHEqOfEq proof
  let left := native.getAppArgs
  let right := parent.getAppArgs
  if nativeHead.equal parentHead && left.size == right.size && !left.isEmpty then
    let mut start := 0
    while start < left.size && left[start]!.equal right[start]! do
      start := start + 1
    if start < left.size then
      let common := Lean.mkAppN nativeHead (left.extract 0 start)
      let rule ← Lean.Meta.mkHCongrWithArity common (left.size - start)
      let mut proof := rule.proof
      for index in [start:left.size] do
        let a := left[index]!
        let b := right[index]!
        let relation ← nativeInversePointwiseHEq a b (remaining - 1)
        let argument ←
          match rule.argKinds[index - start]! with
          | .eq => Lean.Meta.mkEqOfHEq relation (check := false)
          | .heq => pure relation
          | _ => throwError "B638 unexpected argument in the pointwise congruence theorem"
        proof := Lean.mkApp3 proof a b argument
      return proof
  let first ← normalizedNativeResultShape native
  let second ← normalizedNativeResultShape parent
  if (← firstShapeDifference first second "inverse-at-q" 72).isNone then
    return ← Lean.Meta.mkHEqRefl native
  let difference ← firstShapeDifference first second "inverse-at-q" 72
  throwError ("B638 unmatched argument of the evaluated inverse: " ++ difference.getD "unknown")

private def literalNativeInverseMaps (sourceType : Lean.Expr)
    (bundle angle action : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let sourceType := (← Lean.Meta.zetaReduce sourceType).consumeMData
  unless sourceType.isAppOfArity ``Continuous 5 do
    throwError "B638 expected the exact original inverse continuity proposition"
  let partialParent := Lean.mkAppN (Lean.mkConst ``actualB565NativePlusApplied [.param `u])
    #[bundle, angle, action]
  let parentType ← Lean.Meta.forallTelescopeReducing
      (← Lean.Meta.inferType partialParent) fun remaining _ => do
    unless remaining.size == 7 do
      throwError "B638 the actual B565 remaining inverse premise telescope changed"
    let inverseType := (← Lean.Meta.zetaReduce (← Lean.Meta.inferType remaining[3]!)).consumeMData
    unless inverseType.isAppOfArity ``Continuous 5 do
      throwError "B638 expected the exact parent inverse continuity proposition"
    if (inverseType.find? (fun e => remaining.any (fun p => p.equal e))).isSome then
      throwError "B638 inverse continuity unexpectedly depends on quotient premises"
    pure inverseType
  let .app _ originalMap := sourceType
    | throwError "B638 missing the exact original inverse map"
  let .app _ parentMap := parentType
    | throwError "B638 missing the exact parent inverse map"
  pure (sourceType, originalMap, parentMap)

local elab "b638_exact_native_inverse_pointwise "
    "[" bundleTerm:term "," angleTerm:term "," actionTerm:term "," sourceTypeTerm:term "]" : term => do
  let bundle ← Lean.Elab.Term.elabTerm bundleTerm none
  let angle ← Lean.Elab.Term.elabTerm angleTerm none
  let action ← Lean.Elab.Term.elabTerm actionTerm none
  let sourceType ← Lean.Elab.Term.elabTerm sourceTypeTerm (some (Lean.mkSort .zero))
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let (_, originalMap, parentMap) ← literalNativeInverseMaps sourceType bundle angle action
  let .lam _ domain _ _ := originalMap.consumeMData
    | throwError "B638 expected the original inverse as a lambda on its exact total space"
  Lean.Meta.withLocalDeclD `q domain fun q => do
    let originalValue := (Lean.mkApp originalMap q).headBeta.consumeMData
    let parentValue := (Lean.mkApp parentMap q).headBeta.consumeMData
    unless originalValue.getAppFn.isConstOf ``Bundle.TotalSpace.mk' &&
        parentValue.getAppFn.isConstOf ``Bundle.TotalSpace.mk' do
      throwError "B638 expected the exact original total-space constructor on both sides"
    liftM (recordBoundary "POINTWISE_ORIGINAL_AND_PARENT_INVERSE_VALUES_READY")
    let congruent ← nativeInversePointwiseHEq originalValue parentValue 64
    let pointwise ← Lean.Meta.mkEqOfHEq congruent (check := false)
    let proof ← Lean.Meta.mkLambdaFVars #[q] pointwise
    let proof ← Lean.instantiateMVars proof
    if proof.hasMVar then
      let unresolved ← Lean.Meta.getMVars proof
      let subjects ← unresolved.mapM fun id => do
        pure (← Lean.Meta.ppExpr (← id.getType)).pretty
      throwError ("B638 unresolved pointwise inverse proof fields: " ++ String.intercalate "\n" subjects.toList)
    if proof.hasSorry then
      throwError "B638 pointwise inverse equality contains a placeholder"
    liftM (recordBoundary "POINTWISE_ORIGINAL_AND_PARENT_INVERSE_EQUALITY_SUBMITTED")
    pure proof

set_option linter.defProp false in
private noncomputable def actualB565NativeInversePointwiseEquality
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4) (θ : ℝ) :=
  letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  let S4 := S4StereographicMetric.S4
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let R := RoundS4CyclicGeometry.sphereRotate θ
  let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ)
  let V := TwistedPlus E
  fun (Dparent : ∀ p : S4, V p ≃ₗᵢ[ℂ] V (R p)) =>
    let hR : ∀ p : S4, R (Rinv p) = p := fun p => by
      change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
      rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero]
    let T := Bundle.TotalSpace TensorModel V
    let inverse := fun q : T =>
      Bundle.TotalSpace.mk' TensorModel (Rinv q.proj) ((Dparent (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd))
    b638_exact_native_inverse_pointwise [E, θ, Dparent, Continuous inverse]

run_cmd do
  let some declaration := (← Lean.getEnv).find? ``actualB565NativeInversePointwiseEquality
    | throwError "B638 missing the independently declared original pointwise inverse equality"
  let some proof := declaration.value? (allowOpaque := true)
    | throwError "B638 missing the actual same-point inverse equality value"
  if declaration.isAxiom || declaration.type.hasSorry || proof.hasSorry then
    throwError "B638 did not accept the actual same-point inverse equality"
  liftM (recordBoundary "POINTWISE_ORIGINAL_AND_PARENT_INVERSE_EQUALITY_DECLARATION_AVAILABLE")

local elab "b638_exact_native_inverse_transport "
    "[" bundleTerm:term "," angleTerm:term "," actionTerm:term "," sourceTypeTerm:term "]" : term => do
  let bundle ← Lean.Elab.Term.elabTerm bundleTerm none
  let angle ← Lean.Elab.Term.elabTerm angleTerm none
  let action ← Lean.Elab.Term.elabTerm actionTerm none
  let sourceType ← Lean.Elab.Term.elabTerm sourceTypeTerm (some (Lean.mkSort .zero))
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let (sourceType, originalMap, parentMap) ← literalNativeInverseMaps sourceType bundle angle action
  let domain := sourceType.getAppArgs
  let pointwise := Lean.mkAppN (Lean.mkConst ``actualB565NativeInversePointwiseEquality [.param `u])
    #[bundle, angle, action]
  Lean.Meta.withLocalDeclD `hOriginalInverse sourceType fun hOriginalInverse => do
    let proof := Lean.mkAppN (Lean.mkConst ``continuousOfAgreedNativeInverseValues [.param `u])
      #[domain[0]!, domain[1]!, domain[2]!, domain[3]!, originalMap, parentMap,
        pointwise, hOriginalInverse]
    let proof ← Lean.Meta.mkLambdaFVars #[hOriginalInverse] proof
    let proof ← Lean.instantiateMVars proof
    if proof.hasMVar then
      let unresolved ← Lean.Meta.getMVars proof
      let subjects ← unresolved.mapM fun id => do
        pure (← Lean.Meta.ppExpr (← id.getType)).pretty
      throwError ("B638 unresolved continuity transport proof fields: " ++ String.intercalate "\n" subjects.toList)
    if proof.hasSorry then
      throwError "B638 pointwise continuity transport contains a placeholder"
    liftM (recordBoundary "ACTUAL_NATIVE_INVERSE_CONTINUITY_VIA_FUNCTION_EQUALITY_SUBMITTED")
    pure proof

set_option linter.defProp false in
private noncomputable def actualB565InverseContinuityOfNative
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4) (θ : ℝ) :=
  letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  let S4 := S4StereographicMetric.S4
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let R := RoundS4CyclicGeometry.sphereRotate θ
  let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ)
  let V := TwistedPlus E
  fun (Dparent : ∀ p : S4, V p ≃ₗᵢ[ℂ] V (R p)) =>
    let hR : ∀ p : S4, R (Rinv p) = p := fun p => by
      change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
      rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero]
    let T := Bundle.TotalSpace TensorModel V
    let inverse := fun q : T =>
      Bundle.TotalSpace.mk' TensorModel (Rinv q.proj) ((Dparent (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd))
    b638_exact_native_inverse_transport [E, θ, Dparent, Continuous inverse]

run_cmd do
  let some declaration := (← Lean.getEnv).find? ``actualB565InverseContinuityOfNative
    | throwError "B638 missing the independently declared original inverse transport"
  let some proof := declaration.value? (allowOpaque := true)
    | throwError "B638 missing the actual inverse continuity transport value"
  if declaration.isAxiom || declaration.type.hasSorry || proof.hasSorry then
    throwError "B638 did not accept the actual inverse continuity transport"
  liftM (recordBoundary "ACTUAL_NATIVE_INVERSE_CONTINUITY_VIA_FUNCTION_EQUALITY_DECLARATION_AVAILABLE")

private def originalNativePlusQuotientJudgment : Prop :=
letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
  let V := TwistedPlus E;
  ∀ (Dparent : ∀ p : S4, V p ≃ₗᵢ[ℂ] V (R p)),
  let hR : ∀ p : S4, R (Rinv p) = p := fun p => by
    change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
    rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero];
  let T := Bundle.TotalSpace TensorModel V;
  let forward := fun q : T => Bundle.TotalSpace.mk' TensorModel (R q.proj) (Dparent q.proj q.snd);
  let inverse := fun q : T =>
    Bundle.TotalSpace.mk' TensorModel (Rinv q.proj) ((Dparent (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd));
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
  let μ := S4RoundVolume.roundVolume;
  let Raw := S4NativeRoundL2Quotient.RoundL2Raw V;
  let Q := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid V);
  let q := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid V);
  ∀ (g : NormedAddCommGroup Q),
    letI : NormedAddCommGroup Q := g;
    ∀ (i : InnerProductSpace ℂ Q),
      letI : InnerProductSpace ℂ Q := i;
      Continuous forward → Continuous inverse →
      (∀ s t : Raw, ∃ r : Raw, q r = q s + q t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
      (∀ (a : ℂ) (s : Raw), ∃ r : Raw, q r = a • q s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
      (∀ s : Raw, ‖q s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
      ∃ U : Q ≃ₗᵢ[ℂ] Q,
        (∀ s : Raw, ∃ t : Raw, U (q s) = q t ∧ ∀ p : S4, t.1 (R p) = Dparent p (s.1 p)) ∧
        (∀ s : Raw, ∃ t : Raw, U.symm (q s) = q t ∧ ∀ p : S4, t.1 p = (Dparent p).symm (s.1 (R p)))

private def withOriginalNativePremises {α : Type}
    (act : Array Lean.Expr → Lean.Expr → Lean.MetaM α) : Lean.MetaM α := do
  let judgment ← Lean.getConstInfo ``originalNativePlusQuotientJudgment
  let some value := judgment.value? | throwError "B638 missing the exact original judgment"
  Lean.Meta.forallTelescopeReducing value fun args conclusion => do
    unless args.size == 10 do
      throwError "B638 the exact original argument telescope changed"
    act args conclusion

private def nativeB565ArgumentLabels : Array String :=
  #["θ", "Dparent", "g", "i", "hForward", "hInverse", "hAdd", "hSmul", "hNorm"]

private def exactNativeB565ArgumentDomains (inputs : Array Lean.Expr) :
    Lean.MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let bundle := inputs[0]!
  let parent := Lean.mkApp (Lean.mkConst ``actualB565NativePlusApplied [.param `u]) bundle
  let mut parentType ← Lean.Meta.inferType parent
  let mut domains := #[]
  for index in [:nativeB565ArgumentLabels.size] do
    let label := nativeB565ArgumentLabels[index]!
    let type := (← Lean.Meta.whnf parentType).consumeMData
    let .forallE _ target body _ := type
      | throwError ("B638 missing a real B565 binder: " ++ label)
    let localValue := inputs[index + 1]!
    let source ← Lean.instantiateMVars (← Lean.Meta.inferType localValue)
    domains := domains.push (source, target)
    if index >= 4 && body.hasLooseBVar 0 then
      throwError ("B638 a later premise depends on the proof binder " ++ label)
    parentType := body.instantiate1 localValue
  pure domains

private def literalContinuousArguments (type : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do
  let type := (← Lean.Meta.zetaReduce type).consumeMData
  unless type.isAppOfArity ``Continuous 5 do
    throwError "B638 expected the literal total-map Continuity"
  pure type.getAppArgs

private def literalActualForwardMaps (args : Array Lean.Expr) :
    Lean.MetaM (Array Lean.Expr × Lean.Expr × Lean.Expr) := do
  let domains ← exactNativeB565ArgumentDomains args
  let (native, parent) := domains[4]!
  let original ← literalContinuousArguments native
  let actual ← literalContinuousArguments parent
  let topology := original.extract 0 4
  let originalMap := original[4]!
  let parentMap := actual[4]!
  for unused in args.extract 3 args.size do
    if (native.find? (fun e => e.equal unused)).isSome ||
        (parent.find? (fun e => e.equal unused)).isSome then
      throwError "B638 the actual forward map unexpectedly depends on a quotient premise"
  pure (topology, originalMap, parentMap)

local elab "b638_v9_actual_forward_values" : term => do
  liftM <| withOriginalNativePremises fun args _ => do
    let (_, originalMap, parentMap) ← literalActualForwardMaps args
    let .lam _ domain _ _ := originalMap.consumeMData
      | throwError "B638 missing the exact forward total-space input"
    Lean.Meta.withLocalDeclD `q domain fun point => do
      let originalValue := (Lean.mkApp originalMap point).headBeta.consumeMData
      let parentValue := (Lean.mkApp parentMap point).headBeta.consumeMData
      unless originalValue.getAppFn.isConstOf ``Bundle.TotalSpace.mk' &&
          parentValue.getAppFn.isConstOf ``Bundle.TotalSpace.mk' do
        throwError "B638 forward probe lost either original total-space value"
      liftM (recordBoundary "V9_EXACT_FORWARD_VALUES_ON_SHARED_POINT")
      let comparison ← nativeInversePointwiseHEq originalValue parentValue 64
      let proof ← Lean.Meta.mkEqOfHEq comparison (check := false)
      let proof ← Lean.instantiateMVars
        (← Lean.Meta.mkLambdaFVars ((args.extract 0 3).push point) proof)
      if proof.hasMVar || proof.hasSorry then
        throwError "B638 unresolved pointwise forward proof"
      liftM (recordBoundary "V9_INDEPENDENT_FORWARD_VALUES_EQUALITY_SUBMITTED")
      pure proof

set_option linter.defProp false in
private noncomputable def actualB565NativeForwardValuesAgree :=
  b638_v9_actual_forward_values

run_cmd do
  let declaration ← Lean.getConstInfo ``actualB565NativeForwardValuesAgree
  let some value := declaration.value? (allowOpaque := true)
    | throwError "B638 missing the exact forward value proof"
  if declaration.isAxiom || declaration.type.hasSorry || value.hasSorry then
    throwError "B638 invalid exact forward value proof"
  liftM (recordBoundary "V9_INDEPENDENT_FORWARD_VALUES_EQUALITY_AVAILABLE")

local elab "b638_v9_actual_forward_continuity" : term => do
  liftM <| withOriginalNativePremises fun args _ => do
    let (topology, originalMap, parentMap) ← literalActualForwardMaps args
    let domains ← exactNativeB565ArgumentDomains args
    let sourceType := domains[4]!.1
    let agreement := Lean.mkAppN (Lean.mkConst ``actualB565NativeForwardValuesAgree [.param `u])
      (args.extract 0 3)
    Lean.Meta.withLocalDeclD `hForward sourceType fun hForward => do
      let result := Lean.mkAppN (Lean.mkConst ``continuousOfAgreedNativeInverseValues [.param `u])
        (topology ++ #[originalMap, parentMap, agreement, hForward])
      let result ← Lean.instantiateMVars
        (← Lean.Meta.mkLambdaFVars ((args.extract 0 3).push hForward) result)
      if result.hasMVar || result.hasSorry then
        throwError "B638 unresolved original forward continuity transport"
      liftM (recordBoundary "V9_INDEPENDENT_FORWARD_CONTINUITY_SUBMITTED")
      pure result

set_option linter.defProp false in
private noncomputable def actualB565NativeForwardContinuityFromOriginal :=
  b638_v9_actual_forward_continuity

run_cmd do
  let declaration ← Lean.getConstInfo ``actualB565NativeForwardContinuityFromOriginal
  let some value := declaration.value? (allowOpaque := true)
    | throwError "B638 missing the exact forward continuity transport proof"
  if declaration.isAxiom || declaration.type.hasSorry || value.hasSorry then
    throwError "B638 invalid exact forward continuity transport proof"
  liftM (recordBoundary "V9_INDEPENDENT_FORWARD_CONTINUITY_AVAILABLE")


private def nativeArgumentShape (value : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let shape ← normalizedNativeResultShape value
  Lean.Core.betaReduce shape

private def reportNativeArgumentShape (role : String) (native parent : Lean.Expr) : Lean.MetaM Unit := do
  liftM (recordBoundary ("V9_SHAPE_BEGIN:" ++ role))
  let native ← nativeArgumentShape native
  let parent ← nativeArgumentShape parent
  if let some difference ← firstShapeDifference native parent role 76 then
    liftM (recordBoundary ("V9_SHAPE_FIRST_DIFFERENCE:" ++ difference))
  else
    liftM (recordBoundary ("V9_SHAPE_MATCH:" ++ role))

private def isOriginalNativeProofConstant (field : String) : Lean.Expr → Bool
  | .const name _ =>
      name.toString.endsWith ("originalNativePlusQuotientJudgment." ++ field)
  | _ => false

private def checkObservedProofEquality (label : String)
    (old new : Lean.Expr) : Lean.MetaM Unit := do
  if old.hasLooseBVars || new.hasLooseBVars then
    throwError ("B638 observed proof leaf is not closed: " ++ label)
  let oldType ← Lean.Meta.inferType old
  let newType ← Lean.Meta.inferType new
  unless (← Lean.Meta.isProof old) && (← Lean.Meta.isProof new) do
    throwError ("B638 expected both exact proof values for " ++ label)
  let previous ← nativeArgumentShape oldType
  let current ← nativeArgumentShape newType
  if let some difference ← firstShapeDifference previous current label 76 then
    liftM (recordBoundary ("V9_OBSERVED_PROOF_TYPE_RESIDUAL_SHAPE:" ++ difference))
  else
    liftM (recordBoundary ("V9_OBSERVED_PROOF_PROPOSITIONS_MATCH:" ++ label))
  let level ← Lean.Meta.getLevel oldType
  let equality := Lean.mkAppN (Lean.mkConst ``Eq [level]) #[oldType, old, new]
  let refl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [level]) oldType old
  let typed := Lean.mkApp (.lam `hObservedProof equality (.bvar 0) .default) refl
  liftM (recordBoundary ("V9_OBSERVED_PROOF_EQUALITY_KERNEL_BEGIN:" ++ label))
  match Lean.Kernel.check (← Lean.getEnv) (← Lean.getLCtx) typed with
  | .ok _ => liftM (recordBoundary ("V9_OBSERVED_PROOF_EQUALITY_KERNEL_ACCEPTED:" ++ label))
  | .error error =>
      let options ← Lean.getOptions
      throwError m!"B638 observed {label} proof equality: {error.toMessageData options}"

private partial def checkObservedProofUnderSharedBinders
    (label field : String) (actualHead expectedClass : Lean.Name)
    (originalArity actualArity : Nat)
    (native parent : Lean.Expr) (depth : Nat) : Lean.MetaM (Option (Nat × Nat)) := do
  let native := native.consumeMData
  let parent := parent.consumeMData
  if depth == 0 || native.equal parent then
    return none
  if native.getAppNumArgs == originalArity && parent.getAppNumArgs == actualArity &&
      isOriginalNativeProofConstant field native.getAppFn && parent.getAppFn.isConstOf actualHead then
    let nativeType := (← Lean.Meta.whnf (← Lean.Meta.inferType native)).consumeMData
    let parentType := (← Lean.Meta.whnf (← Lean.Meta.inferType parent)).consumeMData
    if nativeType.getAppFn.isConstOf expectedClass && parentType.getAppFn.isConstOf expectedClass then
      liftM (recordBoundary ("V9_EXACT_APPLIED_PROOF_CLASS_BOUND:" ++ label))
      checkObservedProofEquality label native parent
      return some (originalArity, actualArity)
    liftM (recordBoundary ("V9_EXACT_ARITY_PROOF_CLASS_DIFFERENCE:" ++ label))
  let descend lhs rhs :=
    checkObservedProofUnderSharedBinders label field actualHead expectedClass
      originalArity actualArity lhs rhs (depth - 1)
  let search a b := do
    if let some found ← a then
      return some found
    b ()
  match native, parent with
  | .app f a, .app g b =>
      search (descend f g) (fun _ => descend a b)
  | .lam name d e binder, .lam _ t v _
  | .forallE name d e binder, .forallE _ t v _ =>
      search (descend d t) fun _ =>
        Lean.Meta.withLocalDecl name binder d fun shared =>
          descend (e.instantiate1 shared) (v.instantiate1 shared)
  | .letE name d value body _, .letE _ t parentValue parentBody _ =>
      search (descend d t) fun _ =>
        search (descend value parentValue) fun _ =>
          Lean.Meta.withLetDecl name d value fun shared =>
            descend (body.instantiate1 shared) (parentBody.instantiate1 shared)
  | .proj _ _ a, .proj _ _ b =>
      descend a b
  | _, _ => pure none

private def maskCheckedProofsForShapeOnly (type : Lean.Expr)
    (proofs : Array (String × Lean.Name × Nat × Nat)) : Lean.Expr :=
  type.replace fun node =>
    if proofs.any (fun (field, actualHead, originalArity, actualArity) =>
      (node.getAppNumArgs == originalArity && isOriginalNativeProofConstant field node.getAppFn) ||
        (node.getAppNumArgs == actualArity && node.getAppFn.isConstOf actualHead)) then
      some (Lean.mkConst ``True.intro)
    else none

run_elab do
  liftM <| withOriginalNativePremises fun args _ => do
    let domains ← exactNativeB565ArgumentDomains args
    let original ← literalContinuousArguments domains[4]!.1
    let actual ← literalContinuousArguments domains[4]!.2
    let left ← nativeArgumentShape original[2]!
    let right ← nativeArgumentShape actual[2]!
    let observed := #[
      ("scalar-tower", "_proof_3", ``IsScalarTower.complexToReal, ``IsScalarTower, 0, 8),
      ("scalar-action-commutes", "_proof_5", ``IsScalarTower.to_smulCommClass', ``SMulCommClass, 1, 10)]
    let mut proofs := #[]
    for (label, field, constant, expectedClass, originalArity, actualArity) in observed do
      let some (originalArity, actualArity) ← checkObservedProofUnderSharedBinders
          label field constant expectedClass originalArity actualArity left right 80
        | throwError ("B638 missing fully applied observed proof pair " ++ label)
      proofs := proofs.push (field, constant, originalArity, actualArity)
    let commonProof := fun type => maskCheckedProofsForShapeOnly type proofs
    let adaptedForward := Lean.mkAppN
      (Lean.mkConst ``actualB565NativeForwardContinuityFromOriginal [.param `u]) (args.extract 0 3 ++ #[args[5]!])
    let forwardType ← Lean.Meta.inferType adaptedForward
    reportNativeArgumentShape "hForward/explicit-forward-after-two-scoped-class-proofs"
      (commonProof forwardType) (commonProof domains[4]!.2)
    for index in #[2, 3, 6, 7, 8] do
      let label := nativeB565ArgumentLabels[index]!
      let (source, target) := domains[index]!
      reportNativeArgumentShape (label ++ "/after-two-scoped-class-proofs")
        (commonProof source) (commonProof target)
    liftM (recordBoundary "V9_QUOTIENT_ARGUMENT_SHAPES_AFTER_TWO_SCOPED_CLASS_PROOFS")


private def literalActualInverseMapsInOriginalJudgment (args : Array Lean.Expr) :
    Lean.MetaM (Array Lean.Expr × Lean.Expr × Lean.Expr) := do
  let domains ← exactNativeB565ArgumentDomains args
  let (native, parent) := domains[5]!
  let original ← literalContinuousArguments native
  let actual ← literalContinuousArguments parent
  let topology := original.extract 0 4
  let originalMap := original[4]!
  let parentMap := actual[4]!
  for unused in args.extract 3 args.size do
    if (native.find? (fun e => e.equal unused)).isSome ||
        (parent.find? (fun e => e.equal unused)).isSome then
      throwError "B638 the actual inverse map unexpectedly depends on a quotient premise"
  pure (topology, originalMap, parentMap)

local elab "b638_v10c_original_inverse_values" : term => do
  liftM <| withOriginalNativePremises fun args _ => do
    let (_, originalMap, parentMap) ← literalActualInverseMapsInOriginalJudgment args
    let .lam _ domain _ _ := originalMap.consumeMData
      | throwError "B638 missing the exact inverse total-space input"
    Lean.Meta.withLocalDeclD `q domain fun point => do
      let originalValue := (Lean.mkApp originalMap point).headBeta.consumeMData
      let parentValue := (Lean.mkApp parentMap point).headBeta.consumeMData
      unless originalValue.getAppFn.isConstOf ``Bundle.TotalSpace.mk' &&
          parentValue.getAppFn.isConstOf ``Bundle.TotalSpace.mk' do
        throwError "B638 inverse probe lost either original total-space value"
      liftM (recordBoundary "V10C_EXACT_ORIGINAL_INVERSE_VALUES_ON_SHARED_POINT")
      let comparison ← nativeInversePointwiseHEq originalValue parentValue 64
      let proof ← Lean.Meta.mkEqOfHEq comparison (check := false)
      let proof ← Lean.instantiateMVars
        (← Lean.Meta.mkLambdaFVars ((args.extract 0 3).push point) proof)
      if proof.hasMVar || proof.hasSorry then
        throwError "B638 unresolved pointwise inverse proof"
      liftM (recordBoundary "V10C_ORIGINAL_JUDGMENT_INVERSE_VALUES_EQUALITY_SUBMITTED")
      pure proof

set_option linter.defProp false in
private noncomputable def actualB565NativeInverseValuesAgreeInOriginalJudgment :=
  b638_v10c_original_inverse_values

run_cmd do
  let declaration ← Lean.getConstInfo ``actualB565NativeInverseValuesAgreeInOriginalJudgment
  let some value := declaration.value? (allowOpaque := true)
    | throwError "B638 missing the exact inverse value proof"
  if declaration.isAxiom || declaration.type.hasSorry || value.hasSorry then
    throwError "B638 invalid exact inverse value proof"
  liftM (recordBoundary "V10C_ORIGINAL_JUDGMENT_INVERSE_VALUES_EQUALITY_AVAILABLE")

local elab "b638_v10c_original_inverse_continuity" : term => do
  liftM <| withOriginalNativePremises fun args _ => do
    let (topology, originalMap, parentMap) ← literalActualInverseMapsInOriginalJudgment args
    let domains ← exactNativeB565ArgumentDomains args
    let sourceType := domains[5]!.1
    let agreement := Lean.mkAppN (Lean.mkConst ``actualB565NativeInverseValuesAgreeInOriginalJudgment [.param `u])
      (args.extract 0 3)
    Lean.Meta.withLocalDeclD `hInverse sourceType fun hInverse => do
      let result := Lean.mkAppN (Lean.mkConst ``continuousOfAgreedNativeInverseValues [.param `u])
        (topology ++ #[originalMap, parentMap, agreement, hInverse])
      let result ← Lean.instantiateMVars
        (← Lean.Meta.mkLambdaFVars ((args.extract 0 3).push hInverse) result)
      if result.hasMVar || result.hasSorry then
        throwError "B638 unresolved original inverse continuity transport"
      liftM (recordBoundary "V10C_ORIGINAL_JUDGMENT_INVERSE_CONTINUITY_SUBMITTED")
      pure result

set_option linter.defProp false in
private noncomputable def actualB565NativeInverseContinuityInOriginalJudgment :=
  b638_v10c_original_inverse_continuity

run_cmd do
  let declaration ← Lean.getConstInfo ``actualB565NativeInverseContinuityInOriginalJudgment
  let some value := declaration.value? (allowOpaque := true)
    | throwError "B638 missing the exact inverse continuity transport proof"
  if declaration.isAxiom || declaration.type.hasSorry || value.hasSorry then
    throwError "B638 invalid exact inverse continuity transport proof"
  liftM (recordBoundary "V10C_ORIGINAL_JUDGMENT_INVERSE_CONTINUITY_AVAILABLE")

private def closeNativeB565Prefix (label : String)
    (originalArgs : Array Lean.Expr) (parent : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let exactType ← Lean.instantiateMVars (← Lean.Meta.inferType parent)
  Lean.Meta.forallTelescopeReducing exactType fun remaining conclusion => do
    unless originalArgs.size + remaining.size == 10 do
      throwError ("B638 unexpected actual parent arity at " ++ label)
    let conclusion := (← Lean.Meta.whnf conclusion).consumeMData
    unless conclusion.isAppOfArity ``Exists 2 do
      throwError ("B638 original parent result is no longer the exact existential at " ++ label)
  let proof ← Lean.instantiateMVars (← Lean.Meta.mkLambdaFVars originalArgs parent)
  if proof.hasMVar || proof.hasSorry then
    throwError ("B638 unresolved actual prefix at " ++ label)
  liftM (recordBoundary ("V10_NATIVE_PREFIX_SUBMITTED:" ++ label))
  pure proof

local elab "b638_v10_actual_parent_angle" : term => do
  liftM <| withOriginalNativePremises fun args _ => do
    let originalArgs := args.extract 0 2
    let parent := Lean.mkAppN (Lean.mkConst ``actualB565NativePlusApplied [.param `u]) originalArgs
    closeNativeB565Prefix "E-theta" originalArgs parent

private def nextOriginalNativeB565Value (index : Nat) (args : Array Lean.Expr) : Lean.Expr :=
  if index == 5 then
    Lean.mkAppN (Lean.mkConst ``actualB565NativeForwardContinuityFromOriginal [.param `u])
      (args.extract 0 3 ++ #[args[5]!])
  else if index == 6 then
    Lean.mkAppN (Lean.mkConst ``actualB565NativeInverseContinuityInOriginalJudgment [.param `u])
      (args.extract 0 3 ++ #[args[6]!])
  else
    args[index]!

local elab "b638_v10_extend_actual_parent " count:num previous:ident : term => do
  let priorName ← Lean.resolveGlobalConstNoOverload previous
  let priorInfo ← Lean.getConstInfo priorName
  unless priorInfo.levelParams == [`u] do
    throwError "B638 the original native prefix universe changed"
  let prior := Lean.mkConst priorName [.param `u]
  let target := count.getNat
  unless 3 ≤ target && target ≤ 7 do
    throwError "B638 this probe permits only the successive D, g, i and two continuity boundaries"
  liftM <| withOriginalNativePremises fun args _ => do
    let index := target - 1
    let originalArgs := args.extract 0 target
    let value := nextOriginalNativeB565Value index args
    let label := nativeB565ArgumentLabels[index - 1]!
    let parent := Lean.mkAppN prior (args.extract 0 index ++ #[value])
    closeNativeB565Prefix label originalArgs parent

private def verifyActualB565PrefixDeclaration (label : String)
    (name : Lean.Name) : Lean.CoreM Unit := do
  let declaration ← Lean.getConstInfo name
  let some proof := declaration.value? (allowOpaque := true)
    | throwError ("B638 missing the accepted actual prefix " ++ label)
  if declaration.isAxiom || declaration.type.hasSorry || proof.hasSorry then
    throwError ("B638 invalid accepted actual prefix " ++ label)
  liftM (recordBoundary ("V10_NATIVE_PREFIX_DECLARATION_AVAILABLE:" ++ label))

set_option linter.defProp false in
private noncomputable def actualNativeB565AtOriginalAngle :=
  b638_v10_actual_parent_angle

run_cmd Lean.Elab.Command.liftCoreM <| verifyActualB565PrefixDeclaration "E-theta" ``actualNativeB565AtOriginalAngle

set_option linter.defProp false in
private noncomputable def actualNativeB565AtOriginalD :=
  b638_v10_extend_actual_parent 3 actualNativeB565AtOriginalAngle

run_cmd Lean.Elab.Command.liftCoreM <| verifyActualB565PrefixDeclaration "Dparent" ``actualNativeB565AtOriginalD

set_option linter.defProp false in
private noncomputable def actualNativeB565AtOriginalGroup :=
  b638_v10_extend_actual_parent 4 actualNativeB565AtOriginalD

run_cmd Lean.Elab.Command.liftCoreM <| verifyActualB565PrefixDeclaration "g" ``actualNativeB565AtOriginalGroup

set_option linter.defProp false in
private noncomputable def actualNativeB565AtOriginalInner :=
  b638_v10_extend_actual_parent 5 actualNativeB565AtOriginalGroup

run_cmd Lean.Elab.Command.liftCoreM <| verifyActualB565PrefixDeclaration "i" ``actualNativeB565AtOriginalInner

set_option linter.defProp false in
private noncomputable def actualNativeB565AtOriginalForward :=
  b638_v10_extend_actual_parent 6 actualNativeB565AtOriginalInner

run_cmd Lean.Elab.Command.liftCoreM <| verifyActualB565PrefixDeclaration "hForward" ``actualNativeB565AtOriginalForward

set_option linter.defProp false in
private noncomputable def actualNativeB565AtOriginalBothMaps :=
  b638_v10_extend_actual_parent 7 actualNativeB565AtOriginalForward

run_cmd Lean.Elab.Command.liftCoreM <| verifyActualB565PrefixDeclaration "hInverse" ``actualNativeB565AtOriginalBothMaps
run_cmd recordBoundary "V10_PROGRESSIVE_ORIGINAL_PREFIX_PROBE_EOF"

private def parentQuotientOperationDomain (args : Array Lean.Expr) (multiply : Bool) :
    Lean.MetaM Lean.Expr := do
  let partiallyApplied := Lean.mkAppN (Lean.mkConst ``actualNativeB565AtOriginalBothMaps [.param `u])
    (args.extract 0 7)
  let type := (← Lean.Meta.whnf (← Lean.Meta.inferType partiallyApplied)).consumeMData
  let .forallE _ addDomain afterAdd _ := type
    | throwError "B638 the actual prefix has no original quotient addition binder"
  unless multiply do return addDomain
  if afterAdd.hasLooseBVar 0 then
    throwError "B638 the original scalar action law depends on the addition proof"
  let .forallE _ scalarDomain _ _ := (afterAdd.instantiate1 args[7]!).consumeMData
    | throwError "B638 the actual prefix has no original quotient scalar binder"
  pure scalarDomain

private def proofOfExactRawAgreement (label : String) (carrier old new : Lean.Expr) :
    Lean.MetaM Lean.Expr := do
  let level ← Lean.Meta.getLevel carrier
  let exactType := Lean.mkAppN (Lean.mkConst ``Eq [level]) #[carrier, old, new]
  let refl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [level]) carrier old
  let proof := Lean.mkApp (.lam `hRawAgreement exactType (.bvar 0) .default) refl
  liftM (recordBoundary ("V10D_QUOTIENT_LEAF_KERNEL_BEGIN:" ++ label))
  match Lean.Kernel.check (← Lean.getEnv) (← Lean.getLCtx) proof with
  | .ok _ =>
      liftM (recordBoundary ("V10D_QUOTIENT_LEAF_KERNEL_ACCEPTED:" ++ label))
      pure proof
  | .error exception =>
      let options ← Lean.getOptions
      throwError m!"B638 actual {label} leaf: {exception.toMessageData options}"

private def transportOriginalRawAE (label : String) (oldAE newAE oldProof : Lean.Expr) :
    Lean.MetaM Lean.Expr := do
  let original := oldAE.consumeMData
  let parent := newAE.consumeMData
  unless original.isAppOfArity ``Filter.Eventually 3 && parent.isAppOfArity ``Filter.Eventually 3 do
    throwError ("B638 expected both exact original round a.e. clauses for " ++ label)
  let original := original.getAppArgs
  let parent := parent.getAppArgs
  let α := original[0]!
  let pointsLevel ← Lean.Meta.getLevel α
  let .succ pointUniverse := pointsLevel
    | throwError "B638 the original round points are not a type"
  let f := original[2]!
  let g := parent[2]!
  let filterType := Lean.mkApp (Lean.mkConst ``Filter [pointUniverse]) α
  let sameFilter ← proofOfExactRawAgreement (label ++ "/actual-ae-filter") filterType f g
  let transfer ← Lean.Meta.withLocalDeclD `p α fun point => do
    let native := (Lean.mkApp original[1]! point).headBeta.consumeMData
    let target := (Lean.mkApp parent[1]! point).headBeta.consumeMData
    unless native.isAppOfArity ``Eq 3 && target.isAppOfArity ``Eq 3 do
      throwError ("B638 expected both actual raw point equations for " ++ label)
    let a := native.getAppArgs
    let b := target.getAppArgs
    let fiber := a[0]!
    let level ← Lean.Meta.getLevel fiber
    let sameLeft ← proofOfExactRawAgreement (label ++ "/raw-point-left") fiber a[1]! b[1]!
    let sameRight ← proofOfExactRawAgreement (label ++ "/raw-point-operation") fiber a[2]! b[2]!
    Lean.Meta.withLocalDeclD `hOriginalPoint native fun hPoint => do
      let flipped := Lean.mkAppN (Lean.mkConst ``Eq.symm [level]) #[fiber, a[1]!, b[1]!, sameLeft]
      let first := Lean.mkAppN (Lean.mkConst ``Eq.trans [level])
        #[fiber, b[1]!, a[1]!, a[2]!, flipped, hPoint]
      let proof := Lean.mkAppN (Lean.mkConst ``Eq.trans [level])
        #[fiber, b[1]!, a[2]!, b[2]!, first, sameRight]
      Lean.Meta.mkLambdaFVars #[point, hPoint] proof
  let onOriginalFilter := Lean.mkAppN (Lean.mkConst ``Filter.Eventually.mono [pointUniverse])
    #[α, original[1]!, parent[1]!, f, oldProof, transfer]
  let explicitFilterChange ← Lean.Meta.withLocalDeclD `filter filterType fun filter => do
    let predicate := Lean.mkAppN (Lean.mkConst ``Filter.Eventually [pointUniverse]) #[α, parent[1]!, filter]
    Lean.Meta.mkLambdaFVars #[filter] predicate
  let filterChange ← Lean.Meta.mkAppM ``congrArg #[explicitFilterChange, sameFilter]
  let beforeFilterChange := Lean.mkAppN (Lean.mkConst ``Filter.Eventually [pointUniverse]) #[α, parent[1]!, f]
  pure <| Lean.mkAppN (Lean.mkConst ``Eq.mp [.zero]) #[beforeFilterChange, newAE, filterChange, onOriginalFilter]

private def sameOriginalRepresentativeForQuotientOperation
    (label : String) (originalType parentType nativeProof : Lean.Expr) : Lean.MetaM Lean.Expr := do
  Lean.Meta.forallTelescopeReducing originalType fun arguments oldExists => do
    unless arguments.size == 2 do
      throwError ("B638 expected the original two law arguments for " ++ label)
    let mut targetBody := parentType
    for argument in arguments do
      let type := (← Lean.Meta.whnf targetBody).consumeMData
      let .forallE _ _ body _ := type
        | throwError ("B638 missing actual B565 law argument for " ++ label)
      targetBody := body.instantiate1 argument
    let oldExists := (← Lean.Meta.whnf oldExists).consumeMData
    let target := (← Lean.Meta.whnf targetBody).consumeMData
    unless oldExists.isAppOfArity ``Exists 2 && target.isAppOfArity ``Exists 2 do
      throwError ("B638 expected the two original raw representative existences for " ++ label)
    let old := oldExists.getAppArgs
    let actual := target.getAppArgs
    let oldLevel ← Lean.Meta.getLevel old[0]!
    let actualLevel ← Lean.Meta.getLevel actual[0]!
    let choose ← Lean.Meta.withLocalDeclD `r old[0]! fun representative => do
      let oldPair := (Lean.mkApp old[1]! representative).headBeta.consumeMData
      let actualPair := (Lean.mkApp actual[1]! representative).headBeta.consumeMData
      unless oldPair.isAppOfArity ``And 2 && actualPair.isAppOfArity ``And 2 do
        throwError ("B638 expected the same raw representative with quotient and AE laws")
      let a := oldPair.getAppArgs
      let b := actualPair.getAppArgs
      Lean.Meta.withLocalDeclD `hRaw oldPair fun witness => do
        let sameQuotientEquation ← proofOfExactRawAgreement (label ++ "/quotient-equation")
          (Lean.mkSort .zero) a[0]! b[0]!
        let oldEq := Lean.mkApp3 (Lean.mkConst ``And.left) a[0]! a[1]! witness
        let newEq := Lean.mkAppN (Lean.mkConst ``Eq.mp [.zero])
          #[a[0]!, b[0]!, sameQuotientEquation, oldEq]
        let oldAE := Lean.mkApp3 (Lean.mkConst ``And.right) a[0]! a[1]! witness
        let newAE ← transportOriginalRawAE label a[1]! b[1]! oldAE
        let laws := Lean.mkAppN (Lean.mkConst ``And.intro) #[b[0]!, b[1]!, newEq, newAE]
        let proof := Lean.mkAppN (Lean.mkConst ``Exists.intro [actualLevel])
          #[actual[0]!, actual[1]!, representative, laws]
        Lean.Meta.mkLambdaFVars #[representative, witness] proof
    let originalWitness := Lean.mkAppN nativeProof arguments
    let result := Lean.mkAppN (Lean.mkConst ``Exists.elim [oldLevel])
      #[old[0]!, old[1]!, target, originalWitness, choose]
    Lean.Meta.mkLambdaFVars arguments result

local elab "b638_v10d_original_raw_operation " count:num : term => do
  let index := count.getNat
  unless index == 7 || index == 8 do
    throwError "B638 this proof is limited to the two original raw operation hypotheses"
  liftM <| withOriginalNativePremises fun args _ => do
    let label := nativeB565ArgumentLabels[index - 1]!
    let original := args[index]!
    let originalType ← Lean.Meta.inferType original
    let parentType ← parentQuotientOperationDomain args (index == 8)
    let proof ← sameOriginalRepresentativeForQuotientOperation label originalType parentType original
    let proof ← Lean.instantiateMVars
      (← Lean.Meta.mkLambdaFVars ((args.extract 0 7).push original) proof)
    if proof.hasMVar || proof.hasSorry then
      throwError ("B638 unresolved exact operation transport " ++ label)
    liftM (recordBoundary ("V10D_EXACT_QUOTIENT_OPERATION_TRANSPORT_SUBMITTED:" ++ label))
    pure proof

set_option linter.defProp false in
private noncomputable def actualB565OriginalQuotientAddition :=
  b638_v10d_original_raw_operation 7

run_cmd Lean.Elab.Command.liftCoreM <|
  verifyActualB565PrefixDeclaration "hAdd-source-to-parent" ``actualB565OriginalQuotientAddition

set_option linter.defProp false in
private noncomputable def actualB565OriginalQuotientScalarAction :=
  b638_v10d_original_raw_operation 8

run_cmd Lean.Elab.Command.liftCoreM <|
  verifyActualB565PrefixDeclaration "hSmul-source-to-parent" ``actualB565OriginalQuotientScalarAction

run_cmd recordBoundary "V10D_EXACT_QUOTIENT_OPERATION_TRANSPORT_PROBE_EOF"

local elab "b638_v10f_apply_original_quotient_operation " count:num prior:ident : term => do
  let index := count.getNat
  unless index == 7 || index == 8 do
    throwError "B638 this stage only supplies the two original quotient operations"
  let priorName ← Lean.resolveGlobalConstNoOverload prior
  let info ← Lean.getConstInfo priorName
  unless info.levelParams == [`u] do
    throwError "B638 the actual original prefix universe changed"
  let partiallyApplied := Lean.mkConst priorName [.param `u]
  liftM <| withOriginalNativePremises fun args _ => do
    let label := nativeB565ArgumentLabels[index - 1]!
    let adapter :=
      if index == 7 then
        Lean.mkConst ``actualB565OriginalQuotientAddition [.param `u]
      else
        Lean.mkConst ``actualB565OriginalQuotientScalarAction [.param `u]
    let exactLaw := Lean.mkAppN adapter (args.extract 0 7 ++ #[args[index]!])
    let parent := Lean.mkAppN partiallyApplied (args.extract 0 index ++ #[exactLaw])
    closeNativeB565Prefix label (args.extract 0 (index + 1)) parent

set_option linter.defProp false in
private noncomputable def actualNativeB565AtOriginalAdd :=
  b638_v10f_apply_original_quotient_operation 7 actualNativeB565AtOriginalBothMaps

run_cmd Lean.Elab.Command.liftCoreM <|
  verifyActualB565PrefixDeclaration "hAdd" ``actualNativeB565AtOriginalAdd

set_option linter.defProp false in
private noncomputable def actualNativeB565AtOriginalSmul :=
  b638_v10f_apply_original_quotient_operation 8 actualNativeB565AtOriginalAdd

run_cmd Lean.Elab.Command.liftCoreM <|
  verifyActualB565PrefixDeclaration "hSmul" ``actualNativeB565AtOriginalSmul
run_cmd recordBoundary "V10F_EXACT_ORIGINAL_B565_PREFIX_THROUGH_SMUL_AVAILABLE_NORM_UNAPPLIED"

private def actualNormDomainAtOriginalNativeOperations (args : Array Lean.Expr) :
    Lean.MetaM Lean.Expr := do
  let actual := Lean.mkAppN (Lean.mkConst ``actualNativeB565AtOriginalSmul [.param `u])
    (args.extract 0 9)
  let remaining := (← Lean.Meta.whnf (← Lean.Meta.inferType actual)).consumeMData
  let .forallE _ parentNorm result _ := remaining
    | throwError "B638 after the exact signed operations B565 must still take its original norm law"
  if result.hasLooseBVar 0 then
    throwError "B638 the exact parent witness unexpectedly depends on that law's proof"
  let result := (← Lean.Meta.whnf (result.instantiate1 args[9]!)).consumeMData
  unless result.isAppOfArity ``Exists 2 do
    throwError "B638 the expected original parent witness result changed"
  pure parentNorm

private def transferExactOriginalNormLaw (oldType parentType oldProof : Lean.Expr) :
    Lean.MetaM Lean.Expr := do
  Lean.Meta.forallTelescopeReducing oldType fun raw originalEquation => do
    unless raw.size == 1 do
      throwError "B638 expected the original norm law on one raw section"
    let source := raw[0]!
    let parentType := (← Lean.Meta.whnf parentType).consumeMData
    let .forallE _ _ parentBody _ := parentType
      | throwError "B638 the actual parent norm law must also take one raw section"
    let originalEquation := (← Lean.Meta.whnf originalEquation).consumeMData
    let parentEquation := (← Lean.Meta.whnf (parentBody.instantiate1 source)).consumeMData
    unless originalEquation.isAppOfArity ``Eq 3 && parentEquation.isAppOfArity ``Eq 3 do
      throwError "B638 expected the literal norm-square and original round integral equations"
    let native := originalEquation.getAppArgs
    let parent := parentEquation.getAppArgs
    let real := native[0]!
    let level ← Lean.Meta.getLevel real
    let sameNorm ← proofOfExactRawAgreement "hNorm/quotient-norm-square" real native[1]! parent[1]!
    let reversed := Lean.mkAppN (Lean.mkConst ``Eq.symm [level])
      #[real, native[1]!, parent[1]!, sameNorm]
    let given := Lean.mkApp oldProof source
    let first := Lean.mkAppN (Lean.mkConst ``Eq.trans [level])
      #[real, parent[1]!, native[1]!, native[2]!, reversed, given]
    let sameIntegral ← proofOfExactRawAgreement "hNorm/original-round-integral" real native[2]! parent[2]!
    let result := Lean.mkAppN (Lean.mkConst ``Eq.trans [level])
      #[real, parent[1]!, native[2]!, parent[2]!, first, sameIntegral]
    Lean.Meta.mkLambdaFVars raw result

local elab "b638_exact_original_quotient_norm_law" : term => do
  liftM <| withOriginalNativePremises fun args _ => do
    let old := args[9]!
    let oldType ← Lean.Meta.inferType old
    let parentType ← actualNormDomainAtOriginalNativeOperations args
    let transported ← transferExactOriginalNormLaw oldType parentType old
    let proof ← Lean.instantiateMVars (← Lean.Meta.mkLambdaFVars args transported)
    if proof.hasMVar || proof.hasSorry then
      throwError "B638 unresolved literal original norm law"
    liftM (recordBoundary "V11_EXACT_NORM_TRANSPORT_SUBMITTED")
    pure proof

set_option linter.defProp false in
private noncomputable def actualB565OriginalQuotientNormLaw :=
  b638_exact_original_quotient_norm_law

run_cmd Lean.Elab.Command.liftCoreM <|
  verifyActualB565PrefixDeclaration "hNorm-source-to-parent" ``actualB565OriginalQuotientNormLaw

local elab "b638_v11_actual_saturated_original_parent" : term => do
  liftM <| withOriginalNativePremises fun args _ => do
    let normLaw := Lean.mkAppN (Lean.mkConst ``actualB565OriginalQuotientNormLaw [.param `u]) args
    let actual := Lean.mkAppN (Lean.mkConst ``actualNativeB565AtOriginalSmul [.param `u])
      (args.extract 0 9 ++ #[normLaw])
    closeNativeB565Prefix "hNorm-actual-saturated-parent" args actual

set_option linter.defProp false in
private noncomputable def actualB565NativePlusResultGivenOriginalPremises :=
  b638_v11_actual_saturated_original_parent

run_cmd Lean.Elab.Command.liftCoreM <|
  verifyActualB565PrefixDeclaration "hNorm-actual-saturated-parent" ``actualB565NativePlusResultGivenOriginalPremises

private def exactExistsArguments (label : String) (type : Lean.Expr) :
    Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let type := (← Lean.Meta.whnf type).consumeMData
  unless type.isAppOfArity ``Exists 2 do
    throwError ("B638 expected the exact " ++ label ++ " existential")
  let args := type.getAppArgs
  pure (args[0]!, args[1]!)

private def exactRawFieldEquality (parentRow originalRow : Lean.Expr) : Lean.Expr :=
  let prop := Lean.mkSort .zero
  let expected := Lean.mkAppN (Lean.mkConst ``Eq [.succ .zero]) #[prop, parentRow, originalRow]
  let refl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) prop parentRow
  Lean.mkApp (.lam `sameRawField expected (.bvar 0) .default) refl

private def preserveActualRawRepresentative (label : String)
    (parentLaw parentLawType originalLawType : Lean.Expr) : Lean.MetaM Lean.Expr := do
  Lean.Meta.forallTelescopeReducing originalLawType fun sources originalExists => do
    unless sources.size == 1 do
      throwError ("B638 expected one original raw source for " ++ label)
    let source := sources[0]!
    let parentLawType := (← Lean.Meta.whnf parentLawType).consumeMData
    let .forallE _ _ parentBody _ := parentLawType
      | throwError ("B638 expected one parent raw source for " ++ label)
    let (parentRaw, parentPredicate) ← exactExistsArguments (label ++ " parent raw target")
      (parentBody.instantiate1 source)
    let (originalRaw, originalPredicate) ← exactExistsArguments (label ++ " original raw target")
      originalExists
    let parentLevel ← Lean.Meta.getLevel parentRaw
    let originalLevel ← Lean.Meta.getLevel originalRaw
    let next ← Lean.Meta.withLocalDeclD `t parentRaw fun target => do
      let parentRow := (Lean.mkApp parentPredicate target).headBeta.consumeMData
      let originalRow := (Lean.mkApp originalPredicate target).headBeta.consumeMData
      unless parentRow.isAppOfArity ``And 2 && originalRow.isAppOfArity ``And 2 do
        throwError ("B638 expected the exact paired quotient/pointwise row for " ++ label)
      Lean.Meta.withLocalDeclD `hRaw parentRow fun parentRowProof => do
        let agreement := exactRawFieldEquality parentRow originalRow
        let originalRowProof := Lean.mkAppN (Lean.mkConst ``Eq.mp [.zero])
          #[parentRow, originalRow, agreement, parentRowProof]
        let originalResult := Lean.mkAppN (Lean.mkConst ``Exists.intro [originalLevel])
          #[originalRaw, originalPredicate, target, originalRowProof]
        Lean.Meta.mkLambdaFVars #[target, parentRowProof] originalResult
    let keepRepresentative := Lean.mkAppN (Lean.mkConst ``Exists.elim [parentLevel])
      #[parentRaw, parentPredicate, originalExists, Lean.mkApp parentLaw source, next]
    liftM (recordBoundary ("V11_RAW_REPRESENTATIVE_BOUND:" ++ label))
    Lean.Meta.mkLambdaFVars #[source] keepRepresentative

private def originalExistsFromSameB565Witness
    (parentResultType originalResultType : Lean.Expr) (actualResult : Lean.Expr) :
    Lean.MetaM Lean.Expr := do
  let (parentWitness, parentPredicate) ← exactExistsArguments "actual B565 result" parentResultType
  let (originalWitness, originalPredicate) ← exactExistsArguments "original result" originalResultType
  let parentLevel ← Lean.Meta.getLevel parentWitness
  let originalLevel ← Lean.Meta.getLevel originalWitness
  let next ← Lean.Meta.withLocalDeclD `U parentWitness fun witness => do
    let parentRows := (Lean.mkApp parentPredicate witness).headBeta.consumeMData
    let originalRows := (Lean.mkApp originalPredicate witness).headBeta.consumeMData
    unless parentRows.isAppOfArity ``And 2 && originalRows.isAppOfArity ``And 2 do
      throwError "B638 expected both exact signed laws for the same witness"
    let left := parentRows.getAppArgs
    let right := originalRows.getAppArgs
    Lean.Meta.withLocalDeclD `hSigned parentRows fun signed => do
      let parentForward := Lean.mkApp3 (Lean.mkConst ``And.left) left[0]! left[1]! signed
      let parentInverse := Lean.mkApp3 (Lean.mkConst ``And.right) left[0]! left[1]! signed
      let forward ← preserveActualRawRepresentative "forward" parentForward left[0]! right[0]!
      let inverse ← preserveActualRawRepresentative "inverse" parentInverse left[1]! right[1]!
      let laws := Lean.mkAppN (Lean.mkConst ``And.intro) #[right[0]!, right[1]!, forward, inverse]
      let result := Lean.mkAppN (Lean.mkConst ``Exists.intro [originalLevel])
        #[originalWitness, originalPredicate, witness, laws]
      liftM (recordBoundary "V11_ORIGINAL_RESULT_BOUND_TO_SAME_B565_WITNESS")
      Lean.Meta.mkLambdaFVars #[witness, signed] result
  pure <| Lean.mkAppN (Lean.mkConst ``Exists.elim [parentLevel])
    #[parentWitness, parentPredicate, originalResultType, actualResult, next]

local elab "b638_consume_actual_parent_result" : term => do
  liftM <| withOriginalNativePremises fun args originalResultType => do
    let producer := Lean.mkAppN
      (Lean.mkConst ``actualB565NativePlusResultGivenOriginalPremises [.param `u]) args
    let parentResultType ← Lean.instantiateMVars (← Lean.Meta.inferType producer)
    Lean.Meta.withLocalDeclD `hActualB565 parentResultType fun parent => do
      liftM (recordBoundary "V11_CONSUMER_ACTUAL_B565_RESULT_ASSUMPTION_BOUND")
      let result ← originalExistsFromSameB565Witness parentResultType originalResultType parent
      let proof ← Lean.instantiateMVars (← Lean.Meta.mkLambdaFVars (args.push parent) result)
      if proof.hasMVar || proof.hasSorry then
        throwError "B638 unresolved actual witness or raw representative in the result consumer"
      liftM (recordBoundary "V11_TYPED_ORIGINAL_EXISTS_CONSUMER_SUBMITTED")
      pure proof

set_option linter.defProp false in
private noncomputable def originalNativePlusResultOfExactB565Result :=
  b638_consume_actual_parent_result

run_cmd do
  let declaration ← Lean.getConstInfo ``originalNativePlusResultOfExactB565Result
  let some value := declaration.value? (allowOpaque := true)
    | throwError "B638 missing the kernel-checked original result consumer"
  if declaration.isAxiom || declaration.type.hasSorry || value.hasSorry then
    throwError "B638 invalid independent original result consumer"
  liftM (recordBoundary "V11_TYPED_ORIGINAL_EXISTS_CONSUMER_AVAILABLE")

local elab "b638_close_exact_original_quotient_judgment" : term => do
  liftM <| withOriginalNativePremises fun args _ => do
    let actual := Lean.mkAppN
      (Lean.mkConst ``actualB565NativePlusResultGivenOriginalPremises [.param `u]) args
    let preserves := Lean.mkAppN
      (Lean.mkConst ``originalNativePlusResultOfExactB565Result [.param `u]) (args.push actual)
    let proof ← Lean.instantiateMVars (← Lean.Meta.mkLambdaFVars args preserves)
    if proof.hasMVar || proof.hasSorry then
      throwError "B638 unresolved public exact original judgment"
    liftM (recordBoundary "V11C_EXACT_ORIGINAL_JUDGMENT_CLOSURE_SUBMITTED")
    pure proof

private theorem provedExactOriginalNativePlusQuotientJudgment :
    originalNativePlusQuotientJudgment.{u} :=
  b638_close_exact_original_quotient_judgment

run_cmd Lean.Elab.Command.liftCoreM <|
  verifyActualB565PrefixDeclaration "exact-original-judgment-closure" ``provedExactOriginalNativePlusQuotientJudgment

theorem actual_parent_linear_isometry_of_native_plus_quotient :
    originalNativePlusQuotientJudgment.{u} :=
  provedExactOriginalNativePlusQuotientJudgment

run_cmd do
  let declaration ← Lean.getConstInfo ``actual_parent_linear_isometry_of_native_plus_quotient
  let some proof := declaration.value? (allowOpaque := true)
    | throwError "B638 missing the public quotient result proof"
  if declaration.isAxiom || declaration.type.hasSorry || proof.hasSorry then
    throwError "B638 invalid public quotient result proof"
  liftM (recordBoundary "V11_PUBLIC_ORIGINAL_QUOTIENT_RESULT_AVAILABLE")
run_cmd recordBoundary "ORIGINAL_PARENT_QUOTIENT_ACTION"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativePlusParentQuotientAction
