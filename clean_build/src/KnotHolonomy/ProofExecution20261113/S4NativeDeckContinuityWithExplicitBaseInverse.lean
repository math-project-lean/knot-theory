import KnotHolonomy.ProofExecution20261113.S4SameNativeChiralFiniteDeckTotalInverse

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

namespace KnotHolonomy.ProofExecution20261113.S4NativeDeckContinuityWithExplicitBaseInverse

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B664:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f977d0f67445_B664_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B664" then
    IO.FS.withFile "B664_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private def publishedExplicitDeckParent : Lean.Name :=
  ["KnotHolonomy", "ProofExecution20261113", "S4SameNativeChiralFiniteDeckTotalInverse", "native_deck_given_base_right_inverse"].foldl Lean.Name.str (.num `_private.KnotHolonomy.ProofExecution20261113.S4SameNativeChiralFiniteDeckTotalInverse 0)

local elab "b609ExplicitDeck" : term => do
  let .thmInfo info ← Lean.getConstInfo publishedExplicitDeckParent
    | throwError "B664 expected the published B609 explicit inverse theorem"
  unless info.levelParams == [`u] && !info.type.hasSorry do
    throwError "B664 invalid published B609 theorem signature"
  let dependencies ← Lean.collectAxioms publishedExplicitDeckParent
  unless dependencies.toList.all (fun ax =>
      ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound) do
    throwError "B664 unexpected axioms in the published B609 explicit inverse theorem"
  liftM (recordBoundary "PUBLISHED_EXPLICIT_HR_PARENT_RESOLVED")
  pure (Lean.mkConst publishedExplicitDeckParent [.param `u])

private theorem keepContinuityFields {forwardP inverseP rightInverseP forwardM inverseM rightInverseM : Prop}
    (all : forwardP ∧ inverseP ∧ rightInverseP ∧ forwardM ∧ inverseM ∧ rightInverseM) :
    forwardP ∧ inverseP ∧ forwardM ∧ inverseM :=
  ⟨all.1, all.2.1, all.2.2.2.1, all.2.2.2.2.1⟩

private def explicitDeckContinuityJudgment : Prop :=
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
    ∀ (hR : ∀ p : S4, R (Rinv p) = p),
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
      Continuous forwardP ∧ Continuous inverseP ∧ Continuous forwardM ∧ Continuous inverseM

theorem finite_native_deck_total_maps_are_continuous_with_the_explicit_base_inverse :
    explicitDeckContinuityJudgment.{u} := by
  unfold explicitDeckContinuityJudgment
  refine fun E θ d P M hd hP hM hR ν hν hPeriodP hPeriodM => ?_
  have continuity := (b609ExplicitDeck) E θ d P M hd hP hM hR ν hν hPeriodP hPeriodM
  run_tac do liftM (recordBoundary "EXACT_ORIGINAL_PARENT_APPLIED_TO_THE_SAME_HR")
  exact keepContinuityFields continuity

run_cmd recordBoundary "FOUR_ORIGINAL_TOTAL_SPACE_CONTINUITIES"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeDeckContinuityWithExplicitBaseInverse
