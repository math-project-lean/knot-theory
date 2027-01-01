import K036OriginalColumnLinear
set_option linter.unusedSectionVars false
private def readbackContext : Lean.Elab.Tactic.TacticM Lean.LocalContext := do
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  Lean.instantiateLCtxMVars (← Lean.getLCtx)

private def readbackCheck (context : Lean.LocalContext) (proof : Lean.Expr) :
    Lean.MetaM Lean.Expr := do
  if proof.hasMVar || proof.hasLevelMVar || proof.hasLooseBVars || proof.hasSorry then
    throwError "The readback proof is not a complete term"
  Lean.ofExceptKernelException (Lean.Kernel.check (← Lean.getEnv) context proof)

private def readbackNote (name : Lean.Name) (proof : Lean.Expr) :
    Lean.Elab.Tactic.TacticM Unit := do
  let context ← readbackContext
  let proof ← Lean.instantiateMVars proof
  let type ← readbackCheck context proof
  let (_, next) ← (← Lean.Elab.Tactic.getMainGoal).note name proof (some type)
  Lean.Elab.Tactic.replaceMainGoal [next]

private def readbackExact (proof : Lean.Expr) : Lean.Elab.Tactic.TacticM Unit := do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let context ← readbackContext
  let proof ← Lean.instantiateMVars proof
  let target ← Lean.instantiateMVars (← goal.getType)
  let type ← readbackCheck context proof
  let same ← Lean.ofExceptKernelException
    (Lean.Kernel.isDefEq (← Lean.getEnv) context type target)
  unless same do throwError "The checked readback does not have the entire original goal type"
  goal.assign proof
  Lean.Elab.Tactic.replaceMainGoal []

private def readbackCloseTrans (firstName lastName : Lean.Name) :
    Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let first := (← Lean.Meta.getLocalDeclFromUserName firstName).toExpr
  let last := (← Lean.Meta.getLocalDeclFromUserName lastName).toExpr
  let firstType := (← Lean.instantiateMVars (← Lean.Meta.inferType first)).consumeMData
  let lastType := (← Lean.instantiateMVars (← Lean.Meta.inferType last)).consumeMData
  let .const name levels := firstType.getAppFn | throwError "Expected the first readback equality"
  let a := firstType.getAppArgs
  let b := lastType.getAppArgs
  unless name == ``Eq && lastType.getAppFn.isConstOf ``Eq && a.size == 3 && b.size == 3 do
    throwError "Expected the two exact readback equalities"
  readbackExact (Lean.mkAppN (Lean.mkConst ``Eq.trans levels)
    #[a[0]!, a[1]!, a[2]!, b[2]!, first, last])

section P043SourceLocalInverseAssemblyPart4
set_option maxErrors 1

section SourceAssemblyPart2

/-! Zero readback for the actual ordinary physical descent. The hypothesis
concerns the original chart fields at every true representative of one
physical point; no new geometric coverage assumption is introduced. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorDescentZero
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809 Geometry.GG06.Rescue809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary P026FullBundle P026FullFamilyGroupoid P037SameWitness P037PairedNative
open P043RotationOrdinaryParameter P043RotationOrdinaryDescent
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem physicalValue_zero_of (A : GG06Data x d n S hn)
    (D : Family x d n S hn A.beta) {r : ℕ}
    (s : P043RotationFullOrderedSection.Data D r) (p : Complement S.completion)
    (hzero : ∀ (q : capAttachmentOriginalPiece x d S.completion)
      (a : (retained949RegularChart x d n S q).domain) (z : E4),
      z∈(retained809OrdinaryNormalizedChart x d n S A.beta q a).domain →
      ordinaryPoint x d S q a z=p → s.value (index x d n S q a) z=0) :
    P043RotationTensorDescent.physicalValue x d n S hn A D s p=0 := by
  classical
  by_cases hp : p∈region x d n S hn A
  · rw [P043RotationTensorDescent.physicalValue,dite_eq_left hp]
    let q := representative x d n S hn A p hp
    have hz := hzero q.1 q.2.1 q.2.2.val q.2.2.property.1 q.2.2.property.2
    change (s.value (index x d n S q.1 q.2.1) q.2.2.val).compContinuousLinearMap _=0
    rw [hz]
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  · rw [P043RotationTensorDescent.physicalValue,dite_eq_right hp]

variable [NeZero n] (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "C" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "betaEq" => w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
local notation "FB" => P043RotationBetaTransport.family betaEq QF
local notation "fullData" c => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR c

open GG28Construction

private theorem weighted_frame_eq_zero
    {ι : Type*} {X : ι → Type*} {Y Z : Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : ℝ) (frame : Y →L[ℝ] Z)
    {A : ContinuousMultilinearMap ℝ X Y} (hA : A = 0) :
    c • frame.compContinuousMultilinearMap A = 0 := by
  subst A
  apply ContinuousMultilinearMap.ext
  intro v
  change c • frame ((0 : ContinuousMultilinearMap ℝ X Y) v) =
    (0 : ContinuousMultilinearMap ℝ X Z) v
  simp only [zero_apply, map_zero, smul_zero]

set_option maxHeartbeats 1600000 in
theorem compact_inverse_physical_zero_of (c : C)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (p : Complement S.completion)
    (hzero : ∀ (q : capAttachmentOriginalPiece x d S.completion)
      (a : (retained949RegularChart x d n S q).domain) (z : E4),
      z∈(retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).domain →
      ordinaryPoint x d S q a z=p → (fullData c).value (index x d n S q a) z=0) :
    physicalTensor S R1 (P043RotationCompactToOriginal.core x d n S hS hAb anchor hn w pos hR c R1) p=0 := by
  have hdata := @physicalValue_zero_of.{u} x d n S hn w.B.D.charts FB 1
    (P043RotationCompactToOriginal.transportedData x d n S hS hAb anchor hn w pos hR c)
    p (fun q a z hz hp =>
      let hzQ := Eq.mpr
        (congrArg
          (fun β : ℝ => z∈(retained809OrdinaryNormalizedChart x d n S β q a).domain)
          betaEq) hz
      let hRead := P043RotationBetaTransport.ordered_read betaEq QF (fullData c)
        (index x d n S q a) z
      hRead.trans (hzero q a z hzQ hp))
  have hPhysical := congrArg (fun tensor : CovariantTensor S.bundle 1 => tensor p)
    (P043RotationCompactToOriginal.core_physical x d n S hS hAb anchor hn w pos hR c R1)
  have hWeighted := weighted_frame_eq_zero (ι := Fin 1) (X := fun _ => E4)
    (Y := AdjointModel)
    (P043RotationPhysicalCutoff.fA x d n S hn anchor w.B p.val)
    (actualOriginalFrame S.bundle p).toContinuousLinearEquiv.toContinuousLinearMap hdata
  run_tac Lean.Elab.Tactic.withMainContext do
    readbackCloseTrans `hPhysical `hWeighted

#print axioms compact_inverse_physical_zero_of
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorDescentZero

end
end SourceAssemblyPart2

section SourceAssemblyPart4

/-! The same-Q inverse compact column has the literal fC readback on
every original retained normal or ordinary SOURCE chart, including axes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOriginal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open P037SameWitness P037PairedNative P026FullFamilyGroupoid P026FullBundle P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "betaEq" => w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
local notation "FB" => P043RotationBetaTransport.family betaEq QF
local notation "χ" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
variable (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

private def readbackLocal (name : Lean.Name) : Lean.MetaM Lean.Expr :=
  return (← Lean.Meta.getLocalDeclFromUserName name).toExpr

private def readbackPhysical : Lean.MetaM (List Lean.Level × Array Lean.Expr) := do
  let params ← #[`x, `d, `n, `S, `hS, `hAb, `anchor, `hn, `w, `pos, `hR, `s].mapM readbackLocal
  let .const _ levels := (← Lean.Meta.inferType params[3]!).consumeMData.getAppFn
    | throwError "Could not recover the original setup universe"
  unless levels.length == 1 do throwError "Unexpected original setup universe"
  return (levels, params)

private def readbackOriginalArguments (supplier head : Lean.Name) (levels : List Lean.Level)
    (inputs : Array Lean.Expr) (arity : Nat) : Lean.MetaM (Array Lean.Expr) := do
  let .defnInfo info ← Lean.getConstInfo supplier
    | throwError "Missing original definition {supplier}"
  unless info.levelParams.length == levels.length do
    throwError "Unexpected universe count for {supplier}"
  let value := Lean.mkAppN
    (info.value.instantiateLevelParams info.levelParams levels) inputs
  let exposed := value.headBeta.consumeMData
  let args := exposed.getAppArgs
  unless exposed.getAppFn.isConstOf head && args.size == arity do
    throwError "The original body of {supplier} does not have the recorded application of {head}"
  return args

private def readbackFactory (rankOneData : Lean.Expr) :
    Lean.MetaM (List Lean.Level × Array Lean.Expr) := do
  let (levels, physical) ← readbackPhysical
  let args ← readbackOriginalArguments ``core ``P043RotationTensorInverseFactory.core
    levels (physical.push rankOneData) 12
  return (levels, args)

theorem noncap_read (j : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain)
    (v : Fin 1→E4) :
    P043RotationNoncap.ordered x d n S R (core x d n S hS hAb anchor hn w pos hR s R) j z v=
      χ ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
        (fullData x d n S hS hAb anchor hn w pos hR s).value (.inr (.inr j)) z v := by
  let i : Normalized809Index x d n S := .inr (.inr j)
  have hzB := Eq.mp
    (congrArg (fun β : ℝ => z∈(normalized809Family x d n S hn β i).domain) betaEq) hz
  have hPoint :=
    (congrArg (fun β : ℝ => (normalized809Family x d n S hn β i).projection z) betaEq).symm
  run_tac Lean.Elab.Tactic.withMainContext do
    let (levels, args) ← readbackFactory (← readbackLocal `R)
    let tail ← #[`j, `z, `hzB, `v].mapM (fun name => readbackLocal name)
    let proof := Lean.mkAppN
      (Lean.mkConst ``P043RotationTensorInverseReadbacks.noncap_ordered levels) (args ++ tail)
    readbackNote `hRead proof
  run_tac Lean.Elab.Tactic.withMainContext do
    let (levels, physical) ← readbackPhysical
    let args ← readbackOriginalArguments ``transportedData ``P043RotationBetaTransport.ordered
      levels physical 11
    let tail ← #[`i, `z].mapM (fun name => readbackLocal name)
    let proof := Lean.mkAppN (Lean.mkConst ``P043RotationBetaTransport.ordered_read levels)
      (args ++ tail)
    readbackNote `hOrdered proof
  have hValue := congrArg (fun T : NativeOrdered 4 1 AdjointModel => T v) hOrdered
  have hWeighted := congrArg₂ (fun q a => χ q • a) hPoint hValue
  run_tac Lean.Elab.Tactic.withMainContext do
    readbackCloseTrans `hRead `hWeighted

theorem source_one_read (i : AllRetainedIndex x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta
      (allRetainedIndex x d n S i)).domain) (v : E4) :
    (P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R
      (core x d n S hS hAb anchor hn w pos hR s R)).one i z v=
      χ ((normalized809Family x d n S hn w.Q.D7.charts.beta
        (allRetainedIndex x d n S i)).projection z) •
        (fullData x d n S hS hAb anchor hn w pos hR s).value
          (allRetainedIndex x d n S i) z (fun _=>v) := by
  rcases i with ⟨ii,⟨j,hj⟩⟩
  subst ii
  let ii : AllRetainedIndex x d n S := ⟨.inr (.inr j),⟨j,rfl⟩⟩
  have hSource := P043RotationOriginalSource.sourceSection_one x d n S hn anchor w hS hAb pos hR R
    (core x d n S hS hAb anchor hn w pos hR s R) ii z v
  have hIndex := P043RotationOriginalSource.noncapIndex_mk x d n S j
  have hEvaluation := congrArg
    (fun k : P026NoncapBundle.Index x d n S =>
      P043RotationNoncap.ordered x d n S R (core x d n S hS hAb anchor hn w pos hR s R)
        k z (fun _=>v)) hIndex
  exact hSource.trans (hEvaluation.trans
    (noncap_read x d n S hS hAb anchor hn w pos hR s R j z hz (fun _=>v)))

theorem core_zero (j : OriginalNativeChart S) (z : E4)
    (hz : z∈(originalNativeAtlas S).domain j)
    (hp : originalNativeProjection S j z∉tsupport
      (P043RotationPhysicalCutoff.thetaA x d n S hn anchor w.B)) :
    (core x d n S hS hAb anchor hn w pos hR s R).val j z=0 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let (levels, args) ← readbackFactory (← readbackLocal `R)
    let tail ← #[`j, `z, `hz, `hp].mapM (fun name => readbackLocal name)
    readbackExact (Lean.mkAppN (Lean.mkConst ``P043RotationTensorInverseFactory.core_zero levels)
      (args ++ tail))

#print axioms source_one_read
#print axioms core_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOriginal

end
end SourceAssemblyPart4

section SourceAssemblyPart5

/-! The original compact inverse column has exactly fC times the
reconstructed full normalized section as its canonical source reading.
The geometric source-domain condition is provided by the same cutoff. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactInverseCanonicalRead
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open P037SameWitness P037PairedNative P037OriginalSourceSections P043RotationCanonicalSection
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
variable (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
local notation "back" => P043RotationCompactToOriginal.core x d n S hS hAb anchor hn w pos hR s R1
local notation "src" => P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R1 back
local notation "full" => P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
local notation "proj" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection

theorem source_read (j : AllRetainedIndex x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (allRetainedIndex x d n S j)).domain) :
    (src).one j z=f ((proj (allRetainedIndex x d n S j)) z) • (full).one (allRetainedIndex x d n S j) z := by
  apply ContinuousLinearMap.ext
  intro v
  exact P043RotationCompactToOriginal.source_one_read x d n S hS hAb anchor hn w pos hR s R1 j z hz v

theorem canonical_read (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈sourceDomain (hn:=hn) (β:=w.Q.D7.charts.beta) (allRetainedIndex x d n S) i) :
    canonicalOne src i z=f ((proj i) z) • (full).one i z := by
  exact canonicalOne_weighted src full f (source_read x d n S hS hAb anchor hn w pos hR s R1) i z hz

theorem canonical_read_of_f (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
    (hf : f ((proj i) z)≠0) : canonicalOne src i z=f ((proj i) z) • (full).one i z := by
  apply canonical_read x d n S hS hAb anchor hn w pos hR s R1 i z
  exact P043RotationCompactOriginal.support_source x d n S hn anchor w.B w.Q.D7.charts.beta
    (w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)) i z hz (subset_tsupport f hf)

#print axioms canonical_read
#print axioms canonical_read_of_f
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactInverseCanonicalRead

end
end SourceAssemblyPart5

end P043SourceLocalInverseAssemblyPart4
