import KnotHolonomy.ProofExecution20261113.S4NativeDeckContinuityWithExplicitBaseInverse
import KnotHolonomy.ProofExecution20261113.S4NativePlusParentQuotientAction
import KnotHolonomy.ProofExecution20261113.S4NativeMinusParentQuotientAction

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

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeChiralCyclicQuotientLiftFromPublishedJudgments

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B667:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_879504a339a4_B667_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B667" then
    IO.FS.withFile "B667_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private def checkedPublishedType (name : Lean.Name) : Lean.CoreM Lean.Expr := do
  let .thmInfo info ← Lean.getConstInfo name
    | throwError "B667 expected a published proof declaration: {name}"
  unless info.levelParams == [`u] && !info.type.hasSorry do
    throwError "B667 changed published proof type: {name}"
  let deps ← Lean.collectAxioms name
  unless deps.toList.all (fun ax =>
      ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound) do
    throwError "B667 unexpected axioms in {name}"
  pure info.type

private def originalCyclicQuotientJudgment : Prop :=
letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
  let Fund := ASDSectors.SU2Model;
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  ∀ (d : ∀ p : S4, E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (P : ∀ p : S4, VP p ≃ₗᵢ[ℂ] VP (R p))
    (M : ∀ p : S4, VM p ≃ₗᵢ[ℂ] VM (R p)),
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,Fund)) ((𝓡 4).prod 𝓘(ℝ,Fund)) ∞
      (fun z : Bundle.TotalSpace Fund E.Fiber =>
        Bundle.TotalSpace.mk' Fund (R z.proj) (d z.proj z.snd)) →
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    let hR : ∀ p : S4, R (Rinv p) = p := fun p => by
      change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
      rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero];
    let TP := Bundle.TotalSpace TensorModel VP;
    let TM := Bundle.TotalSpace TensorModel VM;
    let forwardP := fun q : TP => Bundle.TotalSpace.mk' TensorModel (R q.proj) (P q.proj q.snd);
    let forwardM := fun q : TM => Bundle.TotalSpace.mk' TensorModel (R q.proj) (M q.proj q.snd);
    let inverseP := fun q : TP =>
      Bundle.TotalSpace.mk' TensorModel (Rinv q.proj) ((P (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd));
    let inverseM := fun q : TM =>
      Bundle.TotalSpace.mk' TensorModel (Rinv q.proj) ((M (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd));
    ∀ (ν : ℕ), 0 < ν →
      forwardP^[2 * ν] = id →
      forwardM^[2 * ν] = id →
      letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
      let μ := S4RoundVolume.roundVolume;
      let RP := S4NativeRoundL2Quotient.RoundL2Raw VP;
      let RM := S4NativeRoundL2Quotient.RoundL2Raw VM;
      let SP := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
      let SM := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
      let qP := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
      let qM := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
      ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
        letI : NormedAddCommGroup SP := gSP;
        letI : NormedAddCommGroup SM := gSM;
        ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
          letI : InnerProductSpace ℂ SP := iSP;
          letI : InnerProductSpace ℂ SM := iSM;
          (∀ s t : RP, ∃ r : RP, qP r = qP s + qP t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
          (∀ (a : ℂ) (s : RP), ∃ r : RP, qP r = a • qP s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
          (∀ s t : RM, ∃ r : RM, qM r = qM s + qM t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
          (∀ (a : ℂ) (s : RM), ∃ r : RM, qM r = a • qM s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
          (∀ s : RP, ‖qP s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
          (∀ s : RM, ‖qM s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
          Continuous inverseP ∧ Continuous inverseM ∧
          ∃ (UP : SP ≃ₗᵢ[ℂ] SP) (UM : SM ≃ₗᵢ[ℂ] SM),
            (∀ s : RP, ∃ t : RP, UP (qP s) = qP t ∧ ∀ p : S4, t.1 (R p) = P p (s.1 p)) ∧
            (∀ s : RP, ∃ t : RP, UP.symm (qP s) = qP t ∧ ∀ p : S4, t.1 p = (P p).symm (s.1 (R p))) ∧
            (∀ s : RM, ∃ t : RM, UM (qM s) = qM t ∧ ∀ p : S4, t.1 (R p) = M p (s.1 p)) ∧
            (∀ s : RM, ∃ t : RM, UM.symm (qM s) = qM t ∧ ∀ p : S4, t.1 p = (M p).symm (s.1 (R p)))

private theorem pairNativeIsometries {A B : Sort*}
    {f i : A → Prop} {g j : B → Prop}
    (positive : ∃ up, f up ∧ i up) (negative : ∃ um, g um ∧ j um) :
    ∃ (up : A) (um : B), f up ∧ i up ∧ g um ∧ j um :=
  positive.elim fun up hUp => negative.elim fun um hUm =>
    ⟨up, um, hUp.1, hUp.2, hUm.1, hUm.2⟩

private theorem samePropositionProof {p : Prop} (h k : p) : h = k :=
  Subsingleton.elim h k

/-- Equality of the given maps and their actual topology dictionaries transports continuity. -/
private theorem continuousOfSameNativeData {A B : Type*}
    (s s' : TopologicalSpace A) (t t' : TopologicalSpace B) (f g : A → B)
    (sameSource : s = s') (sameTarget : t = t') (sameFunction : f = g)
    (h : @Continuous A B s t f) : @Continuous A B s' t' g := by
  cases sameSource
  cases sameTarget
  cases sameFunction
  exact h

private partial def withOriginalInputs (judgment : Lean.Expr) (inputs binders : Array Lean.Expr)
    (hR : Option Lean.Expr)
    (act : Array Lean.Expr → Array Lean.Expr → Lean.Expr → Lean.Expr → Lean.MetaM Lean.Expr) :
    Lean.MetaM Lean.Expr :=
  match judgment.consumeMData with
  | .letE name type value body _ =>
      if name == `hR then
        Lean.Meta.withLetDecl name type value fun arg =>
          withOriginalInputs (body.instantiate1 arg) inputs (binders.push arg) (some arg) act
      else
        withOriginalInputs (body.instantiate1 value) inputs binders hR act
  | .forallE name type body info =>
      Lean.Meta.withLocalDecl name info type fun arg =>
        withOriginalInputs (body.instantiate1 arg) (inputs.push arg) (binders.push arg) hR act
  | _ => do
      let some hR := hR | throwError "B667 missing the original base inverse proof"
      unless inputs.size == 22 do
        throwError "B667 original native domain changed"
      act inputs binders hR judgment

private def equalOnlyAtCastProof (depth : Nat) (a b : Lean.Expr) : Lean.MetaM Lean.Expr := do
  if a == b then
    Lean.Meta.mkEqRefl a
  else if ← Lean.Meta.isProof a then
    Lean.Meta.mkAppM ``samePropositionProof #[a, b]
  else
    match depth, a.consumeMData, b.consumeMData with
    | n + 1, .app fa aa, .app fb ab =>
        if fa == fb then
          let e ← equalOnlyAtCastProof n aa ab
          Lean.Meta.mkAppM ``congrArg #[fa, e]
        else
          throwError "B667 different non-proof function in a native inverse"
    | _, _, _ => throwError "B667 unexpected native inverse cast structure"

/-- Offer reflexivity at the fully specified topology equality. Lean's kernel
checks this local certificate against both original dictionaries. -/
private def nativeTopologyCertificate (source target : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let topologies ← Lean.Meta.inferType source
  let level ← Lean.Meta.getLevel topologies
  let exactEquality := Lean.mkAppN (.const ``Eq [level]) #[topologies, source, target]
  let reflexivity := Lean.mkApp2 (.const ``Eq.refl [level]) topologies source
  pure (.letE `sameNativeTopology exactEquality reflexivity (.bvar 0) false)

private def transportNativeContinuity (h target : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let actual ← Lean.Meta.whnf (← Lean.Meta.inferType h)
  let target ← Lean.Meta.whnf target
  if actual == target then
    return h
  unless actual.isAppOfArity ``Continuous 5 && target.isAppOfArity ``Continuous 5 do
    throwError "B667 expected two original native continuity terms"
  let a := actual.getAppArgs
  let b := target.getAppArgs
  unless a[0]! == b[0]! && a[1]! == b[1]! do
    throwError "B667 continuity carrier differs: domain {a[0]!.getAppFn.constName?} / {b[0]!.getAppFn.constName?}, codomain {a[1]!.getAppFn.constName?} / {b[1]!.getAppFn.constName?}"
  let f ← Lean.Meta.whnf a[4]!
  let g ← Lean.Meta.whnf b[4]!
  let sameFunction ← if f == g then
    Lean.Meta.mkEqRefl f
  else
    Lean.Meta.withLocalDeclD `z a[0]! fun z => do
      let e ← equalOnlyAtCastProof 12 (f.beta #[z]) (g.beta #[z])
      let pointwise ← Lean.Meta.mkLambdaFVars #[z] e
      Lean.Meta.mkAppM ``funext #[pointwise]
  let sameSource ← nativeTopologyCertificate a[2]! b[2]!
  let sameTarget ← nativeTopologyCertificate a[3]! b[3]!
  let .succ u ← Lean.Meta.getLevel a[0]!
    | throwError "B667 native continuity domain must be a Type"
  let .succ v ← Lean.Meta.getLevel a[1]!
    | throwError "B667 native continuity codomain must be a Type"
  pure <| Lean.mkAppN (.const ``continuousOfSameNativeData [u, v])
    #[a[0]!, a[1]!, a[2]!, b[2]!, a[3]!, b[3]!, f, g, sameSource, sameTarget, sameFunction, h]

private def nextContinuityPremise (partialApp : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let type ← Lean.Meta.whnf (← Lean.Meta.inferType partialApp)
  let .forallE _ premise _ _ := type.consumeMData
    | throwError "B667 missing native continuity hypothesis"
  pure premise

private def unpackBinaryProp (constant : Lean.Name) (type : Lean.Expr) :
    Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let type ← Lean.Meta.whnf type
  unless type.isAppOfArity constant 2 do
    throwError "B667 unexpected native logical constructor {constant}"
  pure (type.getAppArgs[0]!, type.getAppArgs[1]!)

private def packageOriginalFields (target cP cM plus minus : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let (p, rest) ← unpackBinaryProp ``And target
  let (m, witnesses) ← unpackBinaryProp ``And rest
  let (α, bodyP) ← unpackBinaryProp ``Exists witnesses
  Lean.Meta.withLocalDeclD `up α fun up => do
    let (β, bodyM) ← unpackBinaryProp ``Exists (bodyP.beta #[up])
    unless !β.containsFVar up.fvarId! do
      throwError "B667 opposite isometry carrier cannot depend on the first witness"
    Lean.Meta.withLocalDeclD `um β fun um => do
      let (fp, ipgm) ← unpackBinaryProp ``And (bodyM.beta #[um])
      let (ip, gm) ← unpackBinaryProp ``And ipgm
      let (fm, im) ← unpackBinaryProp ``And gm
      let fp ← Lean.Meta.mkLambdaFVars #[up] fp
      let ip ← Lean.Meta.mkLambdaFVars #[up] ip
      let fm ← Lean.Meta.mkLambdaFVars #[um] fm
      let im ← Lean.Meta.mkLambdaFVars #[um] im
      unless !(#[fp, ip, fm, im].any fun field =>
        field.containsFVar up.fvarId! || field.containsFVar um.fvarId!) do
        throwError "B667 representative propositions depended on the opposite witness"
      let pair := Lean.mkAppN (.const ``pairNativeIsometries
          [← Lean.Meta.getLevel α, ← Lean.Meta.getLevel β])
        #[α, β, fp, ip, fm, im, plus, minus]
      let tail := Lean.mkAppN (.const ``And.intro []) #[m, witnesses, cM, pair]
      pure <| Lean.mkAppN (.const ``And.intro []) #[p, rest, cP, tail]

private def assembleNativeProof (deck positive negative : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let judgment ← Lean.getConstInfo ``originalCyclicQuotientJudgment
  let some type := judgment.value? | throwError "B667 missing the original whole judgment"
  withOriginalInputs type #[] #[] none fun a binders hR target => do
    let contin := Lean.mkAppN deck (a.extract 0 8 ++ #[hR] ++ a.extract 8 12)
    let continType ← Lean.Meta.inferType contin
    liftM (recordBoundary "ACTUAL_B664_APPLIED_TO_ORIGINAL_HR_TERM")
    Lean.Meta.withLetDecl `continuity continType contin fun c => do
      let hForwardP ← Lean.Meta.mkAppM ``And.left #[c]
      let tail ← Lean.Meta.mkAppM ``And.right #[c]
      let hInverseP ← Lean.Meta.mkAppM ``And.left #[tail]
      let minusContinuities ← Lean.Meta.mkAppM ``And.right #[tail]
      let hForwardM ← Lean.Meta.mkAppM ``And.left #[minusContinuities]
      let hInverseM ← Lean.Meta.mkAppM ``And.right #[minusContinuities]
      let plusInitial := Lean.mkAppN positive #[a[0]!, a[1]!, a[3]!, a[12]!, a[14]!]
      let plusForward ← transportNativeContinuity hForwardP (← nextContinuityPremise plusInitial)
      liftM (recordBoundary "ORIGINAL_PLUS_FORWARD_CONTINUITY_TOPOLOGY")
      let plusPrefix := Lean.mkApp plusInitial plusForward
      let plusInverse ← transportNativeContinuity hInverseP (← nextContinuityPremise plusPrefix)
      liftM (recordBoundary "ORIGINAL_PLUS_CAST_PROOF_TRANSPORT")
      let plusResult := Lean.mkAppN plusPrefix #[plusInverse, a[16]!, a[17]!, a[20]!]
      let plusType ← Lean.Meta.inferType plusResult
      liftM (recordBoundary "ACTUAL_B638_ORIGINAL_PLUS_RESULT_TERM")
      Lean.Meta.withLetDecl `plusResult plusType plusResult fun plus => do
        let minusInitial := Lean.mkAppN negative #[a[0]!, a[1]!, a[4]!, a[13]!, a[15]!]
        let minusForward ← transportNativeContinuity hForwardM (← nextContinuityPremise minusInitial)
        liftM (recordBoundary "ORIGINAL_MINUS_FORWARD_CONTINUITY_TOPOLOGY")
        let minusPrefix := Lean.mkApp minusInitial minusForward
        let minusInverse ← transportNativeContinuity hInverseM (← nextContinuityPremise minusPrefix)
        liftM (recordBoundary "ORIGINAL_MINUS_CAST_PROOF_TRANSPORT")
        let minusResult := Lean.mkAppN minusPrefix #[minusInverse, a[18]!, a[19]!, a[21]!]
        let minusType ← Lean.Meta.inferType minusResult
        liftM (recordBoundary "ACTUAL_B658_ORIGINAL_MINUS_RESULT_TERM")
        Lean.Meta.withLetDecl `minusResult minusType minusResult fun minus => do
          let (expectedP, targetTail) ← unpackBinaryProp ``And target
          let (expectedM, _) ← unpackBinaryProp ``And targetTail
          let exactP ← transportNativeContinuity hInverseP expectedP
          let exactM ← transportNativeContinuity hInverseM expectedM
          liftM (recordBoundary "EXACT_ORIGINAL_B586_CAST_CONTINUITY_TRANSPORTS")
          let proof ← packageOriginalFields target exactP exactM plus minus
          liftM (recordBoundary "LITERAL_ORIGINAL_WITNESS_AND_CONTINUITY_FIELDS")
          let proof ← Lean.Meta.mkLetFVars #[c, plus, minus] proof
          Lean.Meta.mkLambdaFVars binders proof (usedLetOnly := false)


local elab "b667OriginalProof" : term => do
  let parents := #[
    ``KnotHolonomy.ProofExecution20261113.S4NativeDeckContinuityWithExplicitBaseInverse.finite_native_deck_total_maps_are_continuous_with_the_explicit_base_inverse,
    ``KnotHolonomy.ProofExecution20261113.S4NativePlusParentQuotientAction.actual_parent_linear_isometry_of_native_plus_quotient,
    ``KnotHolonomy.ProofExecution20261113.S4NativeMinusParentQuotientAction.actual_parent_linear_isometry_of_native_minus_quotient]
  for name in parents do
    let _ ← liftM <| checkedPublishedType name
  let proofs := parents.map fun name => Lean.mkConst name [.param `u]
  let proof ← liftM <| assembleNativeProof proofs[0]! proofs[1]! proofs[2]!
  if proof.hasSorry || proof.hasMVar || proof.hasFVar then
    throwError "B667 unresolved exact original proof term"
  liftM (recordBoundary "EXACT_NATIVE_TOPOLOGY_AND_CAST_CERTIFICATES_SUBMITTED_TO_KERNEL")
  pure proof

theorem finite_original_chiral_deck_lifts_descend_with_exact_inverses :
    originalCyclicQuotientJudgment.{u} :=
  b667OriginalProof

run_cmd recordBoundary "EXACT_ORIGINAL_B586_PROOF_DECLARATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeChiralCyclicQuotientLiftFromPublishedJudgments
