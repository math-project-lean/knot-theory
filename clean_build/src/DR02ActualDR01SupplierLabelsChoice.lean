import DR02ActualDR01SupplierBase
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Replace
import Lean.Meta.AppBuilder
import Lean.Util.FindExpr
import Lean.Meta.Tactic.Intro

universe uRaw36

/- Source only. This supplier does not claim that all GC10 slots qualify. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Finset
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualDR01LocalSupplier
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "F" => SC01.Filled x d n
local notation "copy₁" => inclusion (actualBoundary x d n hn) true
local notation "DF" => range copy₁
local notation "P" => (rawSelected x d n hn raw)

/-- Synchronously interpret two nondependent branches of the *same* chosen
subtype. Sort*, not Type*: the original hdim witness itself is a proof. -/
private theorem sameSubtypeBranch {A : Sort*} {p : A → Prop} {B C R : Sort*}
    {f : B → R} {g : C → R} {v : Subtype p}
    {l : (a : A) → p a → B} {r : (a : A) → p a → C}
    (step : ∀ a ha, f (l a ha) = g (r a ha)) :
    f (Subtype.casesOn (motive := fun _ => B) v l) =
    g (Subtype.casesOn (motive := fun _ => C) v r) := by
  cases v with
  | mk a ha => exact step a ha

private theorem sameAndBranch {p q : Prop} {B C R : Sort*}
    {f : B → R} {g : C → R} {v : p ∧ q}
    {l : p → q → B} {r : p → q → C}
    (step : ∀ hp hq, f (l hp hq) = g (r hp hq)) :
    f (And.casesOn (motive := fun _ => B) v l) =
    g (And.casesOn (motive := fun _ => C) v r) := by
  cases v with
  | intro hp hq => exact step hp hq

private theorem leftAndBranch {p q : Prop} {B R : Sort*}
    {f : B → R} {v : p ∧ q} {l : p → q → B} {y : R}
    (step : ∀ hp hq, f (l hp hq) = y) :
    f (And.casesOn (motive := fun _ => B) v l) = y := by
  cases v with
  | intro hp hq => exact step hp hq

private theorem sameClosedProof {φ : Prop} (left right : φ) : left = right :=
  Subsingleton.elim left right

-- Apply only the same syntactic head-let step, at most fuel times,
-- using the already compiled standard fold rather than a new recursor.
private def zetaExactRecordHead (fuel : Nat) (initial : Lean.Expr) : Lean.Expr :=
  (List.range fuel).foldl (fun e _ =>
    match e with
    | .letE _ _ val body _ => body.instantiate1 val
    | .mdata _ body => body
    | _ => e) initial

set_option maxHeartbeats 1400000 in
private theorem selected_labels_of_fixed_GC (GC : GC12Data x d n hn raw) :
    (actualGC12Selection x d n hn raw GC).labels =
      (selectedPartitionOf x d n hn raw GC).a := by
  delta actualGC12Selection selectedPartitionOf
  -- Zeta exactly the head of each record argument, rebuilding the unchanged
  -- projections directly. This never visits a branch or Choice predicate.
  run_tac
    Lean.Elab.Tactic.liftMetaTactic fun goal => do
      let target ← goal.getType
      let args := target.getAppArgs
      unless target.getAppFn.isConstOf `Eq && args.size == 3 do
        throwError "Expected the exact equality target"
      let expose : Lean.Expr → Lean.MetaM Lean.Expr := fun e =>
        match e.consumeMData with
        | .app f r =>
          let r' := zetaExactRecordHead 32 r
          if r' == r then throwError "Expected a let-headed record argument"
          else pure (.app f r')
        | .proj n i r =>
          let r' := zetaExactRecordHead 32 r
          if r' == r then throwError "Expected a let-headed record argument"
          else pure (.proj n i r')
        | _ => throwError "Expected a record projection"
      let lhs ← expose args[1]!
      let rhs ← expose args[2]!
      let goal' ← goal.replaceTargetDefEq (Lean.mkApp3 target.getAppFn args[0]! lhs rhs)
      pure [goal']
  -- Read each proof atom out of the actual frozen recursor spines. The
  -- generated auxiliaries are not source dependencies by name. The resulting
  -- proof still contains ordinary typed congrArg / Eq.mp applications.
  run_tac
    Lean.Elab.Tactic.liftMetaTactic fun initialGoal => do
      let firstMajor : Lean.Expr → Lean.MetaM Lean.Expr := fun field => do
        let record ← match field.consumeMData with
          | .app _ r => pure r
          | .proj _ _ r => pure r
          | _ => throwError "DR02_LABEL_PROOF_ATOMS: expected a record projection"
        let ra := record.getAppArgs
        unless record.getAppFn.isConstOf `Subtype.casesOn && ra.size == 5 do
          throwError "DR02_LABEL_PROOF_ATOMS: expected Subtype.casesOn"
        pure ra[3]!
      let actual ← initialGoal.withContext initialGoal.getType
      let starting := actual.getAppArgs
      unless actual.getAppFn.isConstOf `Eq && starting.size == 3 do
        throwError "DR02_LABEL_PROOF_ATOMS: expected label equality"
      let lm ← firstMajor starting[1]!
      let rm ← firstMajor starting[2]!
      let leftOwner := ``DR01.actualGC12Selection
      let rightOwner := ``DR02OriginalRelativeZeroActualConsumer.selectedPartitionOf
      let indices : Array Nat := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18]
      let mut current := initialGoal
      for i in indices do
        current ← current.withContext do
          let suffix := s!"_proof_{i}"
          let some left := lm.find? (fun e => e.isConstOf (.str leftOwner suffix))
            | throwError "DR02_LABEL_PROOF_ATOMS: missing original left proof atom"
          let some right := rm.find? (fun e => e.isConstOf (.str rightOwner suffix))
            | throwError "DR02_LABEL_PROOF_ATOMS: missing original right proof atom"
          let p ← Lean.Meta.inferType left
          let rightP ← Lean.Meta.inferType right
          unless p == rightP do
            throwError "DR02_LABEL_PROOF_ATOMS: atom propositions not syntactically equal"
          let atom ← Lean.Meta.mkAppM ``sameClosedProof #[left, right]
          let target ← current.getType
          let ta := target.getAppArgs
          unless target.getAppFn.isConstOf `Eq && ta.size == 3 do
            throwError "DR02_LABEL_PROOF_ATOMS: expected unchanged label equality"
          let replaceOnRight := fun (replacement : Lean.Expr) =>
            Lean.mkApp3 target.getAppFn ta[0]! ta[1]!
              (ta[2]!.replace (fun e => if e == right then some replacement else none))
          let nextTy := replaceOnRight left
          if target == nextTy then
            throwError "DR02_LABEL_PROOF_ATOMS: expected actual atom in right reader"
          let motive ← Lean.Meta.withLocalDeclD `proofAtom p fun h =>
            Lean.Meta.mkLambdaFVars #[h] (replaceOnRight h)
          let transportedTy ← Lean.Meta.mkAppM ``congrArg #[motive, atom]
          let nextProof ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar nextTy
          let proof := Lean.mkAppN (Lean.mkConst ``Eq.mp [.zero])
            #[nextTy, target, transportedTy, nextProof]
          current.assign proof
          pure nextProof.mvarId!
      pure [current]
  -- Instantiate just the first congruence from the actual two recursor spines.
  -- In particular, test major-defeq separately from minor/motive elaboration.
  run_tac
    Lean.Elab.Tactic.liftMetaTactic fun goal => goal.withContext do
      let target ← goal.getType
      let eqArgs := target.getAppArgs
      unless target.getAppFn.isConstOf `Eq && eqArgs.size == 3 do
        throwError "DR02_LABEL_FIRST: expected an equality"
      let splitProj : Lean.Expr → Lean.MetaM (Lean.Expr × (Lean.Expr → Lean.Expr)) :=
        fun field => match field.consumeMData with
          | .app f r => pure (r, fun t => .app f t)
          | .proj n i r => pure (r, fun t => .proj n i t)
          | _ => throwError "DR02_LABEL_FIRST: expected a record projection"
      let (lRec, lProj) ← splitProj eqArgs[1]!
      let (rRec, rProj) ← splitProj eqArgs[2]!
      let ls := lRec.getAppArgs
      let rs := rRec.getAppArgs
      unless lRec.getAppFn.isConstOf `Subtype.casesOn && ls.size == 5 &&
          rRec.getAppFn.isConstOf `Subtype.casesOn && rs.size == 5 do
        throwError "DR02_LABEL_FIRST: unexpected two recursor spines"
      Lean.logInfo "DR02_LABEL_FIRST_TWO_SUBTYPE_SPINES"
      unless ls[3]! == rs[3]! do
        throwError "DR02_LABEL_FIRST: normalized choice majors not syntactically identical"
      Lean.logInfo "DR02_LABEL_FIRST_CHOICE_MAJORS_SYNTACTICALLY_IDENTICAL"
      let motiveResult : Lean.Expr → Lean.MetaM Lean.Expr := fun t =>
        match t.consumeMData with
        | .lam _ _ body _ =>
          if body.hasLooseBVars then throwError "DR02_LABEL_FIRST: dependent motive"
          else pure body
        | _ => throwError "DR02_LABEL_FIRST: expected a motive lambda"
      let lOut ← motiveResult ls[2]!
      let rOut ← motiveResult rs[2]!
      let f := Lean.mkLambda `z .default lOut (lProj (Lean.mkBVar 0))
      let g := Lean.mkLambda `z .default rOut (rProj (Lean.mkBVar 0))
      let applied ← Lean.Meta.mkAppOptM ``sameSubtypeBranch #[
        some ls[0]!, some ls[1]!, some lOut, some rOut, some eqArgs[0]!,
        some f, some g, some ls[3]!, some ls[4]!, some rs[4]!]
      let .forallE _ stepType _ _ := (← Lean.Meta.inferType applied).consumeMData
        | throwError "DR02_LABEL_FIRST: expected a concrete branch proof premise"
      let step ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar stepType
      let proof := Lean.mkApp applied step
      let proofType ← Lean.Meta.inferType proof
      unless ← Lean.Meta.isDefEq proofType target do
        throwError "DR02_LABEL_FIRST: explicit proof term did not have the original target type"
      goal.assign proof
      pure [step.mvarId!]
  intro w0 h0
  -- The first cut above is unchanged. Use the same explicit term
  -- construction for the frozen common spine and then the DR01-only tail.
  run_tac
    Lean.Elab.Tactic.liftMetaTactic fun firstGoal => do
      let splitProj : Lean.Expr → Lean.MetaM (Lean.Expr × (Lean.Expr → Lean.Expr)) :=
        fun field => match field.headBeta.consumeMData with
          | .app f record => pure (record.headBeta.consumeMData, fun t => .app f t)
          | .proj n i record => pure (record.headBeta.consumeMData, fun t => .proj n i t)
          | _ => throwError "DR02_LABEL_SPINE: expected literal record projection"
      let motiveResult : Lean.Expr → Lean.MetaM Lean.Expr := fun t =>
        match t.consumeMData with
        | .lam _ _ body _ =>
          if body.hasLooseBVars then throwError "DR02_LABEL_SPINE: unexpected dependent motive"
          else pure body
        | _ => throwError "DR02_LABEL_SPINE: expected a motive lambda"
      let steps : Array Lean.Name := #[
        `Subtype.casesOn, `Subtype.casesOn, `Subtype.casesOn, `Subtype.casesOn,
        `And.casesOn, `And.casesOn, `And.casesOn, `And.casesOn, `And.casesOn, `And.casesOn, `And.casesOn,
        `Subtype.casesOn, `Subtype.casesOn, `And.casesOn, `Subtype.casesOn, `Subtype.casesOn,
        `And.casesOn, `And.casesOn, `And.casesOn, `And.casesOn, `And.casesOn, `And.casesOn,
        `Subtype.casesOn, `And.casesOn, `And.casesOn, `And.casesOn]
      let mut current := firstGoal
      for i in [:steps.size] do
        current ← current.withContext do
          let expected := steps[i]!
          let cut := i + 1
          let target ← current.getType
          let ea := target.getAppArgs
          unless target.getAppFn.isConstOf `Eq && ea.size == 3 do
            throwError "DR02_LABEL_SPINE {cut}: expected equality"
          let (lRec, lProj) ← splitProj ea[1]!
          let ls := lRec.getAppArgs
          unless lRec.getAppFn.isConstOf expected && ls.size == 5 do
            throwError "DR02_LABEL_SPINE {cut}: original left recursor does not match"
          let lOut ← motiveResult ls[2]!
          let f := Lean.mkLambda `z .default lOut (lProj (Lean.mkBVar 0))
          let applied ← if cut < 24 then do
            let (rRec, rProj) ← splitProj ea[2]!
            let rs := rRec.getAppArgs
            unless rRec.getAppFn.isConstOf expected && rs.size == 5 do
              throwError "DR02_LABEL_SPINE {cut}: original right recursor does not match"
            unless ls[3]! == rs[3]! do
              throwError "DR02_LABEL_SPINE {cut}: shared recursor majors not syntactically identical"
            let rOut ← motiveResult rs[2]!
            let g := Lean.mkLambda `z .default rOut (rProj (Lean.mkBVar 0))
            let congrName := if expected == `Subtype.casesOn then ``sameSubtypeBranch else ``sameAndBranch
            Lean.Meta.mkAppOptM congrName #[
              some ls[0]!, some ls[1]!, some lOut, some rOut, some ea[0]!,
              some f, some g, some ls[3]!, some ls[4]!, some rs[4]!]
          else
            Lean.Meta.mkAppOptM ``leftAndBranch #[
              some ls[0]!, some ls[1]!, some lOut, some ea[0]!, some f,
              some ls[3]!, some ls[4]!, some ea[2]!.headBeta]
          let .forallE _ stepType _ _ := (← Lean.Meta.inferType applied).consumeMData
            | throwError "DR02_LABEL_SPINE {cut}: expected concrete branch premise"
          let step ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar stepType
          let proof := Lean.mkApp applied step
          let proofType ← Lean.Meta.inferType proof
          unless ← Lean.Meta.isDefEq proofType target do
            throwError "DR02_LABEL_SPINE {cut}: concrete proof term has wrong original target"
          current.assign proof
          let (_, next) ← step.mvarId!.introN 2
          Lean.logInfo m!"DR02_LABEL_EXACT_CUT {cut}"
          pure next
      pure [current]
  -- At these record constructors both projections are literally the same a.
  rfl

theorem original_GC12_selected_labels_readback :
    (actualGC12Selection x d n hn raw (GC12Data.actual x d n hn raw)).labels = (P).a := by
  unfold rawSelected
  exact selected_labels_of_fixed_GC x d n hn raw (GC12Data.actual x d n hn raw)

#print axioms original_GC12_selected_labels_readback

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualDR01LocalSupplier
