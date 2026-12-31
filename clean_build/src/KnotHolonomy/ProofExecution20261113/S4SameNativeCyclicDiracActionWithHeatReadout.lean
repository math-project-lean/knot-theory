import KnotHolonomy.ProofExecution20261113.S4SameNativeChiralCyclicQuotientLiftFromPublishedJudgments
import KnotHolonomy.ProofExecution20261113.S4SameMeasuredChiralPairCoordinateReadout
import KnotHolonomy.ProofExecution20261113.S4SameOriginalSignedClosedDiracDeckAction
import KnotHolonomy.ProofExecution20261113.S4SameChiralDeckCoordinateHeatAction
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Filter MeasureTheory Function Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedTactic false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
set_option linter.style.haveILetI false

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeCyclicDiracActionWithHeatReadout

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B675:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_41796f6d380d_B675_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B675" then
    IO.FS.withFile "B675_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"


private def exactOriginalActionWithReadout : Prop :=
letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (θ : ℝ),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  let F := ASDSectors.SU2Model;
  let dR := fun p : S4 => mfderiv (𝓡 4) (𝓡 4) R p;
  let SmoothFund := fun t : (p : S4) → E.Fiber p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' F p (t p));
  let SmoothPlus := fun s : (p : S4) → TwistedPlus E p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p));
  let SmoothMinus := fun s : (p : S4) → TwistedMinus E p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p));
  ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (P : (p : S4) → TwistedPlus E p ≃ₗᵢ[ℂ] TwistedPlus E (R p))
    (M : (p : S4) → TwistedMinus E p ≃ₗᵢ[ℂ] TwistedMinus E (R p)),
    (∀ (f : S4 → ℂ) (t : (p : S4) → E.Fiber p),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → SmoothFund t →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun x => f x • t x) p v =
          f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun z : Bundle.TotalSpace F E.Fiber =>
        Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd)) →
    (∀ (t : (p : S4) → E.Fiber p), SmoothFund t →
      ∃ tR : (p : S4) → E.Fiber p,
        SmoothFund tR ∧ (∀ p : S4, tR (R p) = d p (t p)) ∧
        (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A tR (R p) (dR p v) = d p (A t p v))) →
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    let μ := S4RoundVolume.roundVolume;
    let VP := TwistedPlus E;
    let VM := TwistedMinus E;
    let RP := S4NativeRoundL2Quotient.RoundL2Raw VP;
    let RM := S4NativeRoundL2Quotient.RoundL2Raw VM;
    let SP := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
    let SM := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
    let qP := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
    let qM := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
    ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
      letI : NormedAddCommGroup SP := gSP;
      letI : NormedAddCommGroup SM := gSM;
      letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
      ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
        letI : InnerProductSpace ℂ SP := iSP;
        letI : InnerProductSpace ℂ SM := iSM;
        ∀ (n : ℕ),
          let C := EuclideanSpace ℂ (Fin n);
          let V := EuclideanSpace ℂ (Fin (n+n));
          let H := WithLp 2 (SP × SM);
          ∀ (IP : ∀ p : S4, VP p →ₗᵢ[ℂ] C) (IM : ∀ p : S4, VM p →ₗᵢ[ℂ] C)
            (XP : ∀ p : S4, C →ₗ[ℂ] VP p) (XM : ∀ p : S4, C →ₗ[ℂ] VM p)
            (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] V) (J : H →ₗᵢ[ℂ] Lp V 2 μ)
            (encP : SP → Lp C 2 μ) (encM : SM → Lp C 2 μ),
            (∀ s : RP, (fun p : S4 => encP (qP s) p) =ᵐ[μ] fun p : S4 => IP p (s.1 p)) →
            (∀ s : RM, (fun p : S4 => encM (qM s) p) =ᵐ[μ] fun p : S4 => IM p (s.1 p)) →
            (∀ s t : RP, inner ℂ (qP s) (qP t) = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
            (∀ s t : RM, inner ℂ (qM s) (qM t) = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
            (∀ s : RP, ‖qP s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
            (∀ s : RM, ‖qM s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
            (∀ p z, XP p (IP p z) = z) →
            (∀ p z, XM p (IM p z) = z) →
            Continuous (fun z : Bundle.TotalSpace TensorModel VP => IP z.proj z.snd) →
            Continuous (fun z : Bundle.TotalSpace TensorModel VM => IM z.proj z.snd) →
            Continuous (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (XP y.1 y.2)) →
            Continuous (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (XM y.1 y.2)) →
            (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qP s, qM t) : H) p) =ᵐ[μ]
              fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p), IM p (t.1 p)))) →
            let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
            let hR : ∀ p : S4, R (Rinv p) = p := fun p => by
              change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
              rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero];
            let TP := Bundle.TotalSpace TensorModel VP;
            let TM := Bundle.TotalSpace TensorModel VM;
            let inverseP := fun q : TP =>
              Bundle.TotalSpace.mk' TensorModel (Rinv q.proj) ((P (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd));
            let inverseM := fun q : TM =>
              Bundle.TotalSpace.mk' TensorModel (Rinv q.proj) ((M (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd));
            let liftP := fun z : TP => Bundle.TotalSpace.mk' TensorModel (R z.proj) (P z.proj z.snd);
            let liftM := fun z : TM => Bundle.TotalSpace.mk' TensorModel (R z.proj) (M z.proj z.snd);
            ∀ (ν : ℕ), 0 < ν →
              (∀ z : TP, liftP^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
              (∀ z : TM, liftM^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
              liftP^[2 * ν] = id → liftM^[2 * ν] = id →
              let coreP : Set (SP × SM) := {x | ∃ (s : RP) (t : RM),
                SmoothPlus s.1 ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qP s, qM t)};
              let coreM : Set (SM × SP) := {x | ∃ (s : RM) (t : RP),
                SmoothMinus s.1 ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qM s, qP t)};
              let core : Set (H × H) := { z |
                ((WithLp.ofLp z.1).1,(WithLp.ofLp z.2).2) ∈ coreP ∧
                ((WithLp.ofLp z.1).2,(WithLp.ofLp z.2).1) ∈ coreM };
              ∀ (Γ : H ≃ₗᵢ[ℂ] H) (D : H →ₗ.[ℂ] H),
                (∀ x : H, WithLp.ofLp (Γ x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)) →
                closure core = (D.graph : Set (H × H)) →
                Continuous inverseP ∧ Continuous inverseM ∧
                ∃ (UP : SP ≃ₗᵢ[ℂ] SP) (UM : SM ≃ₗᵢ[ℂ] SM),
                  (∀ s : RP, ∃ t : RP, UP (qP s) = qP t ∧ ∀ p : S4, t.1 (R p) = P p (s.1 p)) ∧
                  (∀ s : RP, ∃ t : RP, UP.symm (qP s) = qP t ∧ ∀ p : S4, t.1 p = (P p).symm (s.1 (R p))) ∧
                  (∀ s : RM, ∃ t : RM, UM (qM s) = qM t ∧ ∀ p : S4, t.1 (R p) = M p (s.1 p)) ∧
                  (∀ s : RM, ∃ t : RM, UM.symm (qM s) = qM t ∧ ∀ p : S4, t.1 p = (M p).symm (s.1 (R p))) ∧
                    ∃ U : H ≃ₗᵢ[ℂ] H,
                      (∀ x : H, WithLp.ofLp (U x) = (UP (WithLp.ofLp x).1, UM (WithLp.ofLp x).2)) ∧
                      (∀ x : H, U (Γ x) = Γ (U x)) ∧
                      (∀ x : H, (fun z : H => U z)^[ν] x = -x) ∧
                      (fun z : H => U z)^[2 * ν] = id ∧
                      (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) ∧
                      (∀ x y : H, (x,y) ∈ D.graph ↔ (U x,U y) ∈ D.graph) ∧
                        ∃ T : S4 → V →L[ℂ] V,
                          Continuous R ∧ Continuous Rinv ∧ (∀ p, Rinv (R p) = p) ∧ MeasurePreserving R μ μ ∧
                          Continuous T ∧
                          (∀ (p : S4) (y z : C),
                            T (R p) (Xi (WithLp.toLp 2 (y,z))) =
                            Xi (WithLp.toLp 2
                              (IP (R p) (P p (XP p y)), IM (R p) (M p (XM p z))))) ∧
                          (∀ x : H, (fun p : S4 => J (U x) p) =ᵐ[μ]
                            fun p : S4 => T p (J x (Rinv p)))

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
          throwError "B675 different non-proof function in a native inverse"
    | _, _, _ => throwError "B675 unexpected native inverse cast structure"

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
    throwError "B675 expected two original native continuity terms"
  let a := actual.getAppArgs
  let b := target.getAppArgs
  unless a[0]! == b[0]! && a[1]! == b[1]! do
    throwError "B675 continuity carrier differs: domain {a[0]!.getAppFn.constName?} / {b[0]!.getAppFn.constName?}, codomain {a[1]!.getAppFn.constName?} / {b[1]!.getAppFn.constName?}"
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
    | throwError "B675 native continuity domain must be a Type"
  let .succ v ← Lean.Meta.getLevel a[1]!
    | throwError "B675 native continuity codomain must be a Type"
  pure <| Lean.mkAppN (.const ``continuousOfSameNativeData [u, v])
    #[a[0]!, a[1]!, a[2]!, b[2]!, a[3]!, b[3]!, f, g, sameSource, sameTarget, sameFunction, h]


local elab "b675NativeContinuity" source:ident : term <= expectedType => do
  let proof ← Lean.Elab.Term.elabTerm source none
  liftM <| transportNativeContinuity proof expectedType

local elab "b675ApplyPublished" declaration:ident "[" inputs:ident,* "]" : term => do
  let name := declaration.getId
  let .thmInfo info ← Lean.getConstInfo name
    | throwError "B675 expects a published parent theorem: {name}"
  unless info.levelParams == [`u] && !info.type.hasSorry do
    throwError "B675 unexpected published parent declaration: {name}"
  let axioms ← Lean.collectAxioms name
  unless axioms.all fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound do
    throwError "B675 unexpected published parent axioms: {name}"
  let args ← inputs.getElems.mapM fun x => Lean.Elab.Term.elabTerm x none
  pure (Lean.mkAppN (.const name [.param `u]) args)

/-- The finite-coordinate construction of B581 uses the underlying function.
This form applies the same construction to the actual normed isometry U. -/
private theorem continuous_of_basis_readouts
    {X W Z ι : Type*} [TopologicalSpace X] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Fintype ι]
    (b : Basis ι ℂ W) (A : X → W →L[ℂ] Z)
    (hA : ∀ i, Continuous (fun p => A p (b i))) : Continuous A := by
  classical
  let coord (i : ι) : W →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap
  let part (i : ι) : Z →L[ℂ] (W →L[ℂ] Z) :=
    ContinuousLinearMap.smulRightL ℂ W Z (coord i)
  have hSum : A = fun p => ∑ i : ι, part i (A p (b i)) := by
    funext p
    ext z
    calc
      A p z = A p (∑ i : ι, b.repr z i • b i) := congrArg (A p) (b.sum_repr z).symm
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, part,
          ContinuousLinearMap.smulRightL_apply_apply]
        rfl
  rw [hSum]
  exact continuous_finsetSum _ fun i _ => (part i).continuous.comp (hA i)

run_cmd recordBoundary "B581_FINITE_BASIS_CLM_CONTINUITY"

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 120000 in
private theorem readoutOfOriginalActionFunction :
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
        ∀ (n : ℕ),
          let C := EuclideanSpace ℂ (Fin n);
          let V := EuclideanSpace ℂ (Fin (n+n));
          let H := WithLp 2 (SP × SM);
          ∀ (IP : ∀ p : S4, VP p →ₗᵢ[ℂ] C) (IM : ∀ p : S4, VM p →ₗᵢ[ℂ] C)
            (XP : ∀ p : S4, C →ₗ[ℂ] VP p) (XM : ∀ p : S4, C →ₗ[ℂ] VM p)
            (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] V) (J : H →ₗᵢ[ℂ] Lp V 2 μ),
            (∀ p z, XP p (IP p z) = z) →
            (∀ p z, XM p (IM p z) = z) →
            Continuous (fun z : Bundle.TotalSpace TensorModel VP => IP z.proj z.snd) →
            Continuous (fun z : Bundle.TotalSpace TensorModel VM => IM z.proj z.snd) →
            Continuous (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (XP y.1 y.2)) →
            Continuous (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (XM y.1 y.2)) →
            (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qP s, qM t) : H) p) =ᵐ[μ]
              fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p), IM p (t.1 p)))) →
            (∀ (a : ℂ) (s : RM), ∃ s' : RM, qM s' = a • qM s ∧ ∀ᵐ p ∂μ, s'.1 p = a • s.1 p) →
            ∀ (UP : SP ≃ₗᵢ[ℂ] SP) (UM : SM ≃ₗᵢ[ℂ] SM),
              (∀ s : RP, ∃ t : RP, UP (qP s) = qP t ∧ ∀ p : S4, t.1 (R p) = P p (s.1 p)) →
              (∀ s : RM, ∃ t : RM, UM (qM s) = qM t ∧ ∀ p : S4, t.1 (R p) = M p (s.1 p)) →
              ∀ (a : ℂ) (B : H → H),
                (∀ x : H, WithLp.ofLp (B x) = (UP (WithLp.ofLp x).1, a • UM (WithLp.ofLp x).2)) →
                ∃ T : S4 → V →L[ℂ] V,
                  Continuous R ∧ Continuous Rinv ∧ (∀ p, Rinv (R p) = p) ∧ MeasurePreserving R μ μ ∧
                  Continuous T ∧
                  (∀ (p : S4) (y z : C),
                    T (R p) (Xi (WithLp.toLp 2 (y,z))) =
                    Xi (WithLp.toLp 2
                      (IP (R p) (P p (XP p y)), a • IM (R p) (M p (XM p z))))) ∧
                  (∀ x : H, (fun p : S4 => J (B x) p) =ᵐ[μ]
                    fun p : S4 => T p (J x (Rinv p)))
 := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  dsimp only
  intro E θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro d P M hd hP hM
  let S4 := S4StereographicMetric.S4
  let R := RoundS4CyclicGeometry.sphereRotate θ
  let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ)
  let VP := TwistedPlus E
  let VM := TwistedMinus E
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let μ := S4RoundVolume.roundVolume
  let SP := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VP)
  let SM := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VM)
  let qP := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VP)
  let qM := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VM)
  intro gSP gSM
  let _ : NormedAddCommGroup SP := gSP
  let _ : NormedAddCommGroup SM := gSM
  intro iSP iSM
  let _ : InnerProductSpace ℂ SP := iSP
  let _ : InnerProductSpace ℂ SM := iSM
  intro n IP IM XP XM Xi J hXP hXM hIPCont hIMCont hXPCont hXMCont hJ hSmul
    UP UM hUP hUM a B hB
  let C := EuclideanSpace ℂ (Fin n)
  let V := EuclideanSpace ℂ (Fin (n+n))
  let H := WithLp 2 (SP × SM)
  let dLinear (p : S4) := (d p).toLinearIsometry.toContinuousLinearMap
  have hTotalP : Continuous (fun q : Bundle.TotalSpace TensorModel VP =>
      Bundle.TotalSpace.mk' TensorModel (R q.proj) (P q.proj q.snd)) :=
    (S4OriginalTwistedDeckActionSmoothTotal.original_plus_fiber_action_smooth_and_continuous_on_same_total
      E θ dLinear (fun p => (P p).toLinearEquiv.toLinearMap) hd hP).2
  have hTotalM : Continuous (fun q : Bundle.TotalSpace TensorModel VM =>
      Bundle.TotalSpace.mk' TensorModel (R q.proj) (M q.proj q.snd)) :=
    (S4OriginalTwistedDeckActionSmoothTotal.original_minus_fiber_action_smooth_and_continuous_on_same_total
      E θ dLinear (fun p => (M p).toLinearEquiv.toLinearMap) hd hM).2
  have hLeft (p : S4) : Rinv (R p) = p := by
    change RoundS4CyclicGeometry.sphereRotate (-θ) (RoundS4CyclicGeometry.sphereRotate θ p) = p
    rw [RoundS4CyclicGeometry.sphereRotate_add, neg_add_cancel, RoundS4CyclicGeometry.sphereRotate_zero]
  have hRight (p : S4) : R (Rinv p) = p := by
    change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
    rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero]
  obtain ⟨_, _, _, _, _, hMeasure⟩ :=
    S4OriginalRotationPreservesRoundMeasure.original_sphere_rotation_preserves_exact_round_volume θ
  obtain ⟨_, _, _, _, _, hMeasureInv⟩ :=
    S4OriginalRotationPreservesRoundMeasure.original_sphere_rotation_preserves_exact_round_volume (-θ)
  have hR : Continuous R := (RoundS4CyclicGeometry.sphereRotate_smooth θ).continuous
  have hRinv : Continuous Rinv := (RoundS4CyclicGeometry.sphereRotate_smooth (-θ)).continuous
  run_tac do
    liftM (recordBoundary "B581_ACTUAL_TOTAL_ACTION_AND_MEASURE")
  let AP (r : S4) : C →ₗ[ℂ] C :=
    (IP (R r)).toLinearMap.comp ((P r).toLinearEquiv.toLinearMap.comp (XP r))
  let AM (r : S4) : C →ₗ[ℂ] C :=
    (IM (R r)).toLinearMap.comp ((M r).toLinearEquiv.toLinearMap.comp (XM r))
  let L (r : S4) : V →ₗ[ℂ] V := Xi.toLinearEquiv.toLinearMap.comp
    ((((AP r).prodMap (a • AM r)).withLpMap 2).comp Xi.symm.toLinearEquiv.toLinearMap)
  let S (r : S4) : V →L[ℂ] V := (L r).toContinuousLinearMap
  let T (p : S4) : V →L[ℂ] V := S (Rinv p)
  have hEval (r : S4) (y z : C) : S r (Xi (WithLp.toLp 2 (y,z))) =
      Xi (WithLp.toLp 2 (IP (R r) (P r (XP r y)), a • IM (R r) (M r (XM r z)))) := by
    change Xi (WithLp.toLp 2
      (((AP r).prodMap (a • AM r)) (WithLp.ofLp (Xi.symm (Xi (WithLp.toLp 2 (y,z))))))) = _
    rw [Xi.symm_apply_apply]
    rfl
  have hT (p : S4) (y z : C) : T (R p) (Xi (WithLp.toLp 2 (y,z))) =
      Xi (WithLp.toLp 2 (IP (R p) (P p (XP p y)), a • IM (R p) (M p (XM p z)))) := by
    change S (Rinv (R p)) (Xi (WithLp.toLp 2 (y,z))) = _
    rw [hLeft p, hEval]
  have hColP (y : C) : Continuous (fun r : S4 => IP (R r) (P r (XP r y))) :=
    hIPCont.comp (hTotalP.comp (hXPCont.comp (continuous_id.prodMk continuous_const)))
  have hColM (z : C) : Continuous (fun r : S4 => IM (R r) (M r (XM r z))) :=
    hIMCont.comp (hTotalM.comp (hXMCont.comp (continuous_id.prodMk continuous_const)))
  have hEvalCont (v : V) : Continuous (fun r : S4 => S r v) := by
    let w := Xi.symm v
    have hw : Xi (WithLp.toLp 2 ((WithLp.ofLp w).1, (WithLp.ofLp w).2)) = v := by
      rw [Prod.eta, WithLp.toLp_ofLp]
      exact Xi.apply_symm_apply v
    rw [← hw]
    simp_rw [hEval]
    have hScaled : Continuous (fun r : S4 =>
        a • IM (R r) (M r (XM r (WithLp.ofLp w).2))) := by
      have hMul : Continuous (fun z : ℂ × C => z.1 • z.2) := continuous_smul
      exact hMul.comp ((continuous_const : Continuous (fun _ : S4 => a)).prodMk
        (hColM (WithLp.ofLp w).2))
    exact Xi.continuous.comp ((WithLp.prod_continuous_toLp 2 C C).comp
      ((hColP (WithLp.ofLp w).1).prodMk hScaled))
  have hS : Continuous S :=
    continuous_of_basis_readouts (EuclideanSpace.basisFun (Fin (n+n)) ℂ).toBasis S
      (fun i => hEvalCont _)
  have hTCont : Continuous T := hS.comp hRinv
  run_tac do
    liftM (recordBoundary "B581_ACTUAL_COORDINATE_FIELD_AND_CONTINUITY")
  refine ⟨T, hR, hRinv, hLeft, hMeasure, hTCont, hT, ?_⟩
  intro x
  obtain ⟨s, hs⟩ := Quotient.exists_rep (WithLp.ofLp x).1
  obtain ⟨t, ht⟩ := Quotient.exists_rep (WithLp.ofLp x).2
  change qP s = (WithLp.ofLp x).1 at hs
  change qM t = (WithLp.ofLp x).2 at ht
  have hx : x = (WithLp.toLp 2 (qP s, qM t) : H) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, hs, ht, Prod.eta]
  obtain ⟨sR, hsR, hsVal⟩ := hUP s
  obtain ⟨tR, htR, htVal⟩ := hUM t
  obtain ⟨tA, htA, htaVal⟩ := hSmul a tR
  have hBx : B x = (WithLp.toLp 2 (qP sR, qM tA) : H) := by
    apply WithLp.ofLp_injective 2
    rw [hB, ← hs, ← ht, hsR, htR]
    exact Prod.ext rfl htA.symm
  have hIn : (fun p : S4 => J x (Rinv p)) =ᵐ[μ]
      fun p => Xi (WithLp.toLp 2 (IP (Rinv p) (s.1 (Rinv p)), IM (Rinv p) (t.1 (Rinv p)))) := by
    rw [hx]
    exact hMeasureInv.quasiMeasurePreserving.ae_eq_comp (hJ s t)
  have hOut : (fun p : S4 => J (B x) p) =ᵐ[μ]
      fun p => Xi (WithLp.toLp 2 (IP p (sR.1 p), IM p (tA.1 p))) := by
    rw [hBx]
    exact hJ sR tA
  have hAt (r p : S4) (hr : R r = p) :
      Xi (WithLp.toLp 2 (IP p (sR.1 p), IM p (a • tR.1 p))) =
        S r (Xi (WithLp.toLp 2 (IP r (s.1 r), IM r (t.1 r)))) := by
    subst p
    rw [hEval, hXP, hXM, hsVal, htVal, map_smul]
  filter_upwards [hOut, hIn, htaVal] with p ho hi ha
  rw [ho, hi, ha]
  exact hAt (Rinv p) p (hRight p)

run_cmd recordBoundary "B581_SAME_CONSTRUCTION_WITH_FUNCTION_INPUT"


theorem the_same_native_geometric_cyclic_action_preserves_the_dirac_graph_and_has_the_original_heat_readout : exactOriginalActionWithReadout.{u} := by
  unfold exactOriginalActionWithReadout
  dsimp only
  intro E A θ d P M hLeibniz hTotal hCovariance hPureP hPureM
    gSP gSM iSP iSM n IP IM XP XM Xi J encP encM hReadP hReadM hInnerP hInnerM
    hNormP hNormM hXP hXM hIPCont hIMCont hXPCont hXMCont hJ
    ν hν hHalfP hHalfM hFullP hFullM Γ D hΓ hClosedGraph
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let S4 := S4StereographicMetric.S4
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let μ := S4RoundVolume.roundVolume
  let VP := TwistedPlus E
  let VM := TwistedMinus E
  let RP := S4NativeRoundL2Quotient.RoundL2Raw VP
  let RM := S4NativeRoundL2Quotient.RoundL2Raw VM
  let SP := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VP)
  let SM := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VM)
  let qP := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VP)
  let qM := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VM)
  let _ : NormedAddCommGroup SP := gSP
  let _ : NormedAddCommGroup SM := gSM
  let _ : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : InnerProductSpace ℂ SP := iSP
  let _ : InnerProductSpace ℂ SM := iSM
  let H := WithLp 2 (SP × SM)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hAddP, hSmulP, hAddM, hSmulM⟩ :=
    b675ApplyPublished KnotHolonomy.ProofExecution20261113.S4SameMeasuredChiralPairCoordinateReadout.same_native_chiral_pair_has_exact_measured_coordinate_readout
      [E, gSP, gSM, iSP, iSM, n, IP, IM, encP, encM, hReadP, hReadM, hInnerP, hInnerM]
  run_tac do liftM (recordBoundary "B580_SAME_RAW_ARITHMETIC")
  obtain ⟨hInverseP, hInverseM, UP, UM, hForwardP, hBackwardP, hForwardM, hBackwardM⟩ :=
    b675ApplyPublished KnotHolonomy.ProofExecution20261113.S4SameNativeChiralCyclicQuotientLiftFromPublishedJudgments.finite_original_chiral_deck_lifts_descend_with_exact_inverses
      [E, θ, d, P, M, hTotal, hPureP, hPureM, ν, hν, hFullP, hFullM,
        gSP, gSM, iSP, iSM, hAddP, hSmulP, hAddM, hSmulM, hNormP, hNormM]
  run_tac do liftM (recordBoundary "B667_SAME_TWO_QUOTIENT_ISOMETRIES_AND_FOUR_REPRESENTATIVES")
  have hNegP (s : RP) : ∃ t : RP, qP t = -(qP s) ∧ ∀ᵐ p ∂μ, t.1 p = -s.1 p := by
    obtain ⟨t, ht, hpoint⟩ := hSmulP (-1 : ℂ) s
    refine ⟨t, ?_, ?_⟩
    · simpa only [neg_one_smul] using ht
    · filter_upwards [hpoint] with p hp
      exact hp.trans (neg_one_smul ℂ (s.1 p))
  have hNegM (s : RM) : ∃ t : RM, qM t = -(qM s) ∧ ∀ᵐ p ∂μ, t.1 p = -s.1 p := by
    obtain ⟨t, ht, hpoint⟩ := hSmulM (-1 : ℂ) s
    refine ⟨t, ?_, ?_⟩
    · simpa only [neg_one_smul] using ht
    · filter_upwards [hpoint] with p hp
      exact hp.trans (neg_one_smul ℂ (s.1 p))
  obtain ⟨U, hU, hGrade, hHalf, hFull, hCore, hGraph⟩ :=
    KnotHolonomy.ProofExecution20261113.S4SameOriginalSignedClosedDiracDeckAction.same_original_geometric_deck_action_on_the_closed_dirac_graph
      E A θ d P M hLeibniz hTotal hCovariance hPureP hPureM gSP gSM iSP iSM
        UP UM hForwardP hForwardM hNegP hNegM ν hν hHalfP hHalfM Γ D hΓ hClosedGraph
  run_tac do liftM (recordBoundary "B583_SAME_U_SIGNED_PERIOD_AND_DIRAC_GRAPH")
  let scalar : ℂ := 1
  let B : H → H := fun x => U x
  have hB (x : H) : WithLp.ofLp (B x) =
      (UP (WithLp.ofLp x).1, scalar • UM (WithLp.ofLp x).2) := by
    simpa only [B, scalar, one_smul] using hU x
  obtain ⟨T, hRCont, hRinvCont, hRinvR, hMeasure, hT, hTValues, hReadout⟩ :=
    readoutOfOriginalActionFunction
      E θ d P M hTotal hPureP hPureM gSP gSM iSP iSM n IP IM XP XM Xi J
        hXP hXM hIPCont hIMCont hXPCont hXMCont hJ hSmulM UP UM hForwardP hForwardM
        scalar B hB
  run_tac do liftM (recordBoundary "B581_SAME_U_AND_CALLER_COORDINATE_READOUT")
  refine ⟨?_, ?_, UP, UM, hForwardP, hBackwardP, hForwardM, hBackwardM,
    U, hU, hGrade, hHalf, hFull, hCore, hGraph,
    T, hRCont, hRinvCont, hRinvR, hMeasure, hT, ?_, ?_⟩
  · exact b675NativeContinuity hInverseP
  · exact b675NativeContinuity hInverseM
  · simpa only [scalar, one_smul] using hTValues
  · simpa only [B] using hReadout

run_cmd recordBoundary "EXACT_ORIGINAL_WHOLE_DECLARATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeCyclicDiracActionWithHeatReadout
