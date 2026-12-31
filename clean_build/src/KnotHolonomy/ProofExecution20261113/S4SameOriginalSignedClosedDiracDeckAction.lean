import KnotHolonomy.ProofExecution20261113.S4SameChiralL2SignedActionAndDiracCore
import KnotHolonomy.ProofExecution20261113.S4SameOriginalSmoothDiracCoreInvariant
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.LinearPMap

noncomputable section
open Set Filter MeasureTheory Function Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal


open scoped _root_.Topology

private def b583Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B583:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_650627de15e1_B583_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B583" then
    IO.FS.withFile "B583_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b583Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.S4SameOriginalSignedClosedDiracDeckAction

theorem same_original_geometric_deck_action_on_the_closed_dirac_graph.{u} :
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
        ∀ (UP : SP ≃ₗᵢ[ℂ] SP) (UM : SM ≃ₗᵢ[ℂ] SM),
          (∀ s : RP, ∃ t : RP, UP (qP s) = qP t ∧ ∀ p : S4, t.1 (R p) = P p (s.1 p)) →
          (∀ s : RM, ∃ t : RM, UM (qM s) = qM t ∧ ∀ p : S4, t.1 (R p) = M p (s.1 p)) →
          (∀ s : RP, ∃ t : RP, qP t = -(qP s) ∧ ∀ᵐ p ∂μ, t.1 p = -s.1 p) →
          (∀ s : RM, ∃ t : RM, qM t = -(qM s) ∧ ∀ᵐ p ∂μ, t.1 p = -s.1 p) →
          let TP := Bundle.TotalSpace TensorModel VP;
          let TM := Bundle.TotalSpace TensorModel VM;
          let liftP := fun z : TP => Bundle.TotalSpace.mk' TensorModel (R z.proj) (P z.proj z.snd);
          let liftM := fun z : TM => Bundle.TotalSpace.mk' TensorModel (R z.proj) (M z.proj z.snd);
          ∀ (ν : ℕ), 0 < ν →
            (∀ z : TP, liftP^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
            (∀ z : TM, liftM^[ν] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
            let coreP : Set (SP × SM) := {x | ∃ (s : RP) (t : RM),
              SmoothPlus s.1 ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qP s, qM t)};
            let coreM : Set (SM × SP) := {x | ∃ (s : RM) (t : RP),
              SmoothMinus s.1 ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qM s, qP t)};
            let H := WithLp 2 (SP × SM);
            let core : Set (H × H) := { z |
              ((WithLp.ofLp z.1).1,(WithLp.ofLp z.2).2) ∈ coreP ∧
              ((WithLp.ofLp z.1).2,(WithLp.ofLp z.2).1) ∈ coreM };
            ∀ (Γ : H ≃ₗᵢ[ℂ] H) (D : H →ₗ.[ℂ] H),
              (∀ x : H, WithLp.ofLp (Γ x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)) →
              closure core = (D.graph : Set (H × H)) →
              ∃ U : H ≃ₗᵢ[ℂ] H,
                (∀ x : H, WithLp.ofLp (U x) = (UP (WithLp.ofLp x).1, UM (WithLp.ofLp x).2)) ∧
                (∀ x : H, U (Γ x) = Γ (U x)) ∧
                (∀ x : H, (fun z : H => U z)^[ν] x = -x) ∧
                (fun z : H => U z)^[2 * ν] = id ∧
                (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) ∧
                (∀ x y : H, (x,y) ∈ D.graph ↔ (U x,U y) ∈ D.graph)
 := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  dsimp only
  intro E A θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro d P M hLeib hTotal hFund hP hM
  let S4 := S4StereographicMetric.S4
  let R := RoundS4CyclicGeometry.sphereRotate θ
  let VP := TwistedPlus E
  let VM := TwistedMinus E
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let μ := S4RoundVolume.roundVolume
  let RP := S4NativeRoundL2Quotient.RoundL2Raw VP
  let RM := S4NativeRoundL2Quotient.RoundL2Raw VM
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
  intro UP UM hUP hUM hNegP hNegM ν hν hLiftP hLiftM Γ D hΓ hClosure
  have hSignP : ∀ x : SP, (fun z : SP => UP z)^[ν] x = -x :=
    (S4SameChiralL2SignedActionAndDiracCore.same_native_l2_rotation_iterates_with_original_fiber_values
      VP R P gSP iSP UP ν hν hUP hNegP hLiftP).2.1
  have hSignM : ∀ x : SM, (fun z : SM => UM z)^[ν] x = -x :=
    (S4SameChiralL2SignedActionAndDiracCore.same_native_l2_rotation_iterates_with_original_fiber_values
      VM R M gSM iSM UM ν hν hUM hNegM hLiftM).2.1
  run_tac do
    liftM (b583Boundary "ACTUAL_TWO_NATIVE_SIGNS")
  let coreP : Set (SP × SM) := {x | ∃ (s : RP) (t : RM),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
    (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qP s, qM t)}
  let coreM : Set (SM × SP) := {x | ∃ (s : RM) (t : RP),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
    (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qM s, qP t)}
  have hCore :
      (∀ x y, (x,y) ∈ coreP → (UP x,UM y) ∈ coreP) ∧
      (∀ x y, (x,y) ∈ coreM → (UM x,UP y) ∈ coreM) :=
    S4SameOriginalSmoothDiracCoreInvariant.same_native_quotient_action_preserves_both_original_smooth_dirac_cores
      E A θ d P M hLeib hTotal hFund hP hM gSP gSM iSP iSM UP UM hUP hUM
  run_tac do
    liftM (b583Boundary "ACTUAL_TWO_SMOOTH_CORE_INCLUSIONS")
  obtain ⟨U, hCoordinates, hCommutes, hSign, hPeriod, hPreserves⟩ :=
    S4SameChiralL2SignedActionAndDiracCore.same_chiral_unitaries_supply_actual_block_grading_and_core
      SP SM UP UM Γ ν hν hSignP hSignM hΓ
  obtain ⟨hCoreMap, hGraph⟩ := hPreserves coreP coreM D hClosure hCore.1 hCore.2
  exact ⟨U, hCoordinates, hCommutes, hSign, hPeriod, hCoreMap, hGraph⟩

run_cmd b583Boundary "DECLARATION_1"

run_cmd b583Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameOriginalSignedClosedDiracDeckAction
