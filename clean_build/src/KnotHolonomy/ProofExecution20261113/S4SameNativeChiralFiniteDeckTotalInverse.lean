import KnotHolonomy.ProofExecution20261113.S4OriginalTwistedDeckActionSmoothTotal
import KnotHolonomy.ProofExecution20261113.FiniteBundleTotalSpaceLiteralInverse
import Mathlib.Logic.Function.Iterate

noncomputable section
open Set Filter MeasureTheory Function Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal


open scoped _root_.Topology

private def b609Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B609:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bc8254c59bc2_B609_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B609" then
    IO.FS.withFile "B609_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b609Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeChiralFiniteDeckTotalInverse

local elab "b609_checked " label:str body:term : term <= expected => do
  let boundary := label.getString
  liftM (b609Boundary (boundary ++ "_ELAB_BEGIN"))
  let proof ← Lean.Elab.Term.elabTermEnsuringType body expected
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← Lean.instantiateMVars proof
  if proof.hasMVar || proof.hasSorry then
    throwError "incomplete original geometric field at {boundary}"
  liftM (b609Boundary (boundary ++ "_KERNEL_BEGIN"))
  let checked ← Lean.Meta.abstractProof proof
  liftM (b609Boundary (boundary ++ "_KERNEL_DONE"))
  pure checked

private theorem inverse_of_supplied_total_maps.{u, v, w}
    (X : Type u) (F : Type v) (V : X → Type w)
    [∀ p, SeminormedAddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace F V)]
    (R Rinv : X → X) (hR : Function.RightInverse Rinv R)
    (D : (p : X) → V p ≃ₗᵢ[ℂ] V (R p))
    (forward inverse : Bundle.TotalSpace F V → Bundle.TotalSpace F V)
    (hForward : forward = fun q => Bundle.TotalSpace.mk' F (R q.proj) (D q.proj q.snd))
    (hInverse : inverse = fun q =>
      Bundle.TotalSpace.mk' F (Rinv q.proj) ((D (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd)))
    (k : ℕ) (hk : 0 < k) (hContinuous : Continuous forward) (hPeriod : forward^[k] = id) :
    Function.RightInverse inverse forward ∧ inverse = forward^[k - 1] ∧ Continuous inverse := by
  subst forward
  subst inverse
  exact @FiniteBundleTotalSpaceLiteralInverse.finite_total_bundle_lift_has_its_literal_right_inverse_and_continuity
    X F V (fun p => (inferInstance : SeminormedAddCommGroup (V p)).toAddCommGroup.toAddCommMonoid)
    inferInstance inferInstance R Rinv hR (fun p => (D p).toLinearEquiv)
    k hk hContinuous hPeriod

run_cmd b609Boundary "B617_EXPLICIT_MAP_ADAPTER"

run_cmd b609Boundary "EXACT_B570_B617_FIELD_CHECKS"

-- The proof markers identify the established geometric interfaces.
set_option linter.unusedTactic false in
private theorem native_deck_given_base_right_inverse.{u} :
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
      Continuous forwardP ∧ Continuous inverseP ∧
      Function.RightInverse inverseP forwardP ∧
      Continuous forwardM ∧ Continuous inverseM ∧
      Function.RightInverse inverseM forwardM
 := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  run_tac do
    liftM (b609Boundary "MAIN_ENTERED")
  intro S4 E θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro R Rinv Fund VP VM d P M hd hP hM
  run_tac do
    liftM (b609Boundary "NATIVE_ACTION_BINDERS")
  intro hR TP TM forwardP forwardM inverseP inverseM ν hν hPeriodP hPeriodM
  run_tac do
    liftM (b609Boundary "FINITE_PERIOD_BINDERS")
  let dLinear (p : S4) := (d p).toLinearIsometry.toContinuousLinearMap
  let plusLinear (p : S4) := (P p).toLinearEquiv.toLinearMap
  let minusLinear (p : S4) := (M p).toLinearEquiv.toLinearMap
  let originalFundamental (q : Bundle.TotalSpace Fund E.Fiber) : Bundle.TotalSpace Fund E.Fiber :=
    Bundle.TotalSpace.mk' Fund (R q.proj) (d q.proj q.snd)
  let linearFundamental (q : Bundle.TotalSpace Fund E.Fiber) : Bundle.TotalSpace Fund E.Fiber :=
    Bundle.TotalSpace.mk' Fund (R q.proj) (dLinear q.proj q.snd)
  have hFundamental : linearFundamental = originalFundamental := rfl
  have hdLinear :
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, Fund)) ((𝓡 4).prod 𝓘(ℝ, Fund)) ∞ linearFundamental := by
    rw [hFundamental]
    exact hd
  have hPLinear (p : S4) (z : NativePlus p) (x : E.Fiber p) :
      plusLinear p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] dLinear p x :=
    hP p z x
  have hMLinear (p : S4) (z : NativeMinus p) (x : E.Fiber p) :
      minusLinear p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] dLinear p x :=
    hM p z x
  run_tac do liftM (b609Boundary "ORIGINAL_B570_INPUT_MAPS")
  let plusTotal (q : TP) : TP := Bundle.TotalSpace.mk' TensorModel (R q.proj) (plusLinear q.proj q.snd)
  let minusTotal (q : TM) : TM := Bundle.TotalSpace.mk' TensorModel (R q.proj) (minusLinear q.proj q.snd)
  have hPlusTotal : Continuous plusTotal := b609_checked "ACTUAL_B570_PLUS"
    (S4OriginalTwistedDeckActionSmoothTotal.original_plus_fiber_action_smooth_and_continuous_on_same_total
      E θ dLinear plusLinear hdLinear hPLinear).2
  have hMinusTotal : Continuous minusTotal := b609_checked "ACTUAL_B570_MINUS"
    (S4OriginalTwistedDeckActionSmoothTotal.original_minus_fiber_action_smooth_and_continuous_on_same_total
      E θ dLinear minusLinear hdLinear hMLinear).2
  have hEqPlus : plusTotal = forwardP :=
    b609_checked "B570_TRANSFER_VALUE_P" rfl
  have hEqMinus : minusTotal = forwardM :=
    b609_checked "B570_TRANSFER_VALUE_M" rfl
  have hForwardP : Continuous forwardP :=
    b609_checked "B570_TRANSFER_CONTINUITY_P" (hEqPlus ▸ hPlusTotal)
  have hForwardM : Continuous forwardM :=
    b609_checked "B570_TRANSFER_CONTINUITY_M" (hEqMinus ▸ hMinusTotal)
  run_tac do liftM (b609Boundary "ACTUAL_TWO_FORWARD_TOTAL_MAPS")
  let semiP (p : S4) : SeminormedAddCommGroup (VP p) := inferInstance
  let semiM (p : S4) : SeminormedAddCommGroup (VM p) := inferInstance
  let modP (p : S4) : Module ℂ (VP p) := TensorProduct.instModule
  let modM (p : S4) : Module ℂ (VM p) := TensorProduct.instModule
  let topoP : TopologicalSpace TP := (plusRealPrebundle E).totalSpaceTopology
  let topoM : TopologicalSpace TM := (minusRealPrebundle E).totalSpaceTopology
  have positivePeriod : 0 < 2 * ν := by omega
  have hForwardFormulaP :
      forwardP = fun q : TP => Bundle.TotalSpace.mk' TensorModel (R q.proj) (P q.proj q.snd) :=
    b609_checked "LITERAL_FORWARD_P" rfl
  have hInverseFormulaP :
      inverseP = fun q : TP =>
        Bundle.TotalSpace.mk' TensorModel (Rinv q.proj)
          ((P (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd)) :=
    b609_checked "LITERAL_INVERSE_P" rfl
  have hDeckP :
      Function.RightInverse inverseP forwardP ∧ inverseP = forwardP^[2 * ν - 1] ∧
        Continuous inverseP := b609_checked "ACTUAL_B617_PLUS"
    (@inverse_of_supplied_total_maps
      S4 TensorModel VP semiP modP topoP R Rinv hR P forwardP inverseP
      hForwardFormulaP hInverseFormulaP (2 * ν)
      positivePeriod hForwardP hPeriodP)
  have hForwardFormulaM :
      forwardM = fun q : TM => Bundle.TotalSpace.mk' TensorModel (R q.proj) (M q.proj q.snd) :=
    b609_checked "LITERAL_FORWARD_M" rfl
  have hInverseFormulaM :
      inverseM = fun q : TM =>
        Bundle.TotalSpace.mk' TensorModel (Rinv q.proj)
          ((M (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd)) :=
    b609_checked "LITERAL_INVERSE_M" rfl
  have hDeckM :
      Function.RightInverse inverseM forwardM ∧ inverseM = forwardM^[2 * ν - 1] ∧
        Continuous inverseM := b609_checked "ACTUAL_B617_MINUS"
    (@inverse_of_supplied_total_maps
      S4 TensorModel VM semiM modM topoM R Rinv hR M forwardM inverseM
      hForwardFormulaM hInverseFormulaM (2 * ν)
      positivePeriod hForwardM hPeriodM)
  exact b609_checked "EXACT_NATIVE_OUTPUT"
    ⟨hForwardP, hDeckP.2.2, hDeckP.1, hForwardM, hDeckM.2.2, hDeckM.1⟩

run_cmd b609Boundary "NATIVE_TOTAL_MAPS_WITH_ABSTRACT_BASE_INVERSE"

theorem finite_original_chiral_deck_lifts_have_continuous_literal_total_inverses.{u} :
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
      Continuous forwardP ∧ Continuous inverseP ∧
      Function.RightInverse inverseP forwardP ∧
      Continuous forwardM ∧ Continuous inverseM ∧
      Function.RightInverse inverseM forwardM
 := by
  intro S4 E θ R Rinv Fund VP VM d P M hd hP hM
  intro hR TP TM forwardP forwardM inverseP inverseM ν hν hPeriodP hPeriodM
  exact native_deck_given_base_right_inverse E θ d P M hd hP hM hR ν hν hPeriodP hPeriodM


run_cmd b609Boundary "DECLARATION_1"

run_cmd b609Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeChiralFiniteDeckTotalInverse
