import KnotHolonomy.ProofExecution20261113.S4SameNativeRoundASDHeatAndCyclicCharacter
import KnotHolonomy.ProofExecution20261113.S4SameGradedNativeHeatHasItsActualRotatingGenerator

import KnotHolonomy.ProofExecution20261113.S4SameNativeRoundASDHeatActualGeometricCyclicActionWholeType

noncomputable section

set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedTactic false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192

open scoped _root_.Topology

/-- Real scalar multiplication on the original complex block endomorphisms is
continuous by restriction of the complex scalar action. -/
local instance b2452ProofContinuousRealSMulComplexBlockEndomorphisms
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ X] [InnerProductSpace ℂ Y] :
    ContinuousSMul ℝ (WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y)) := by
  constructor
  change Continuous (fun z : ℝ × (WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X × Y)) =>
    (z.1 : ℂ) • z.2)
  exact continuous_smul.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeRoundASDHeatHasItsActualGeometricCyclicAction

universe u v

open Set
open Bundle
open Manifold
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open Function
open MeasureTheory
open Filter
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open _root_.KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles (NativePlus NativeMinus)
open _root_.KnotHolonomy.ProofExecution20261113.S4RoundL2Projection (roundL2FieldOperator)
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped MeasureTheory
open scoped ENNReal
open scoped Topology
open scoped Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume
open scoped NNReal

private theorem nativeHeatRead
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hComplex : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q)
    (hMetric : ∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v))
    (hASD : ∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
      S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hComplex a p hp = 0) :
    type_of% (@S4SameNativeRoundASDHeatAndCyclicCharacter.exists_same_native_round_asd_heat_and_cyclic_character.{u,v}
      E A hA hComplex hMetric hASD) :=
  @S4SameNativeRoundASDHeatAndCyclicCharacter.exists_same_native_round_asd_heat_and_cyclic_character.{u,v}
    E A hA hComplex hMetric hASD

set_option maxHeartbeats 6000000 in
set_option linter.unusedVariables false in
private theorem rotateSameNativeHeat :
  let S4 := S4StereographicMetric.S4;
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  ∀ (order : ℕ), 0 < order →
  let θ : ℝ := 2 * Real.pi / (order : ℝ);
  let Rotate := RoundS4CyclicGeometry.sphereRotate θ;
  let RotateInv := RoundS4CyclicGeometry.sphereRotate (-θ);
  let SmoothFund := fun t : (p : S4) → E.Fiber p =>
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (t p));
  ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Rotate p))
    (liftPlus : (p : S4) → TwistedPlus E p ≃ₗᵢ[ℂ] TwistedPlus E (Rotate p))
    (liftMinus : (p : S4) → TwistedMinus E p ≃ₗᵢ[ℂ] TwistedMinus E (Rotate p)),
    let F0 := ASDSectors.SU2Model;
    let TPᵣ := fun z : Bundle.TotalSpace TensorModel (TwistedPlus E) =>
      Bundle.TotalSpace.mk' TensorModel (Rotate z.proj) (liftPlus z.proj z.snd);
    let TMᵣ := fun z : Bundle.TotalSpace TensorModel (TwistedMinus E) =>
      Bundle.TotalSpace.mk' TensorModel (Rotate z.proj) (liftMinus z.proj z.snd);
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,F0)) ((𝓡 4).prod 𝓘(ℝ,F0)) ∞
      (fun z : Bundle.TotalSpace F0 E.Fiber => Bundle.TotalSpace.mk' F0 (Rotate z.proj) (d z.proj z.snd)) →
    (∀ s : (p : S4) → E.Fiber p, SmoothFund s →
      ∃ t : (p : S4) → E.Fiber p, SmoothFund t ∧
        (∀ p, t (Rotate p) = d p (s p)) ∧
        ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A t (Rotate p) (mfderiv (𝓡 4) (𝓡 4) Rotate p v) = d p (A s p v)) →
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      liftPlus p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      liftMinus p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ z, TPᵣ^[order] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
    (∀ z, TMᵣ^[order] z = Bundle.TotalSpace.mk' TensorModel z.proj (-z.snd)) →
    TPᵣ^[2 * order] = id → TMᵣ^[2 * order] = id →
  let ν := S4RoundVolume.roundVolume;
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  let RP := RoundL2Raw VP;
  let RM := RoundL2Raw VM;
  let sP := roundL2SectionSetoid VP;
  let sM := roundL2SectionSetoid VM;
  let SP := Quotient sP;
  let SM := Quotient sM;
  let qp := Quotient.mk sP;
  let qm := Quotient.mk sM;
  let WeakP := fun (s : RP) (t : RM) =>
    ∀ η : (y : S4) → VM y,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (η y)) →
      Integrable (fun y : S4 => inner ℂ (η y) (t.1 y)) ν ∧
      Integrable (fun y : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η y) (s.1 y)) ν ∧
      (∫ y : S4, inner ℂ (η y) (t.1 y) ∂ν) =
        ∫ y : S4, inner ℂ (S4TwistedDirac.diracMinus E A η y) (s.1 y) ∂ν;
  let WeakM := fun (s : RM) (t : RP) =>
    ∀ η : (y : S4) → VP y,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (η y)) →
      Integrable (fun y : S4 => inner ℂ (η y) (t.1 y)) ν ∧
      Integrable (fun y : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η y) (s.1 y)) ν ∧
      (∫ y : S4, inner ℂ (η y) (t.1 y) ∂ν) =
        ∫ y : S4, inner ℂ (S4TwistedDirac.diracPlus E A η y) (s.1 y) ∂ν;
  let MaxP : Set (SP × SM) := {x | ∃ (s : RP) (t : RM), x = (qp s,qm t) ∧ WeakP s t};
  let MaxM : Set (SM × SP) := {x | ∃ (s : RM) (t : RP), x = (qm s,qp t) ∧ WeakM s t};
  ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
    letI : NormedAddCommGroup SP := gSP;
    letI : NormedAddCommGroup SM := gSM;
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
      letI : InnerProductSpace ℂ SP := iSP;
      letI : InnerProductSpace ℂ SM := iSM;
      let H := WithLp 2 (SP × SM);
      ∀ (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP) (D : H →ₗ.[ℂ] H),
        MaxP = (TP.graph : Set (SP × SM)) →
        MaxM = (TM.graph : Set (SM × SP)) →
        (∀ x y : H, (x,y) ∈ D.graph ↔
          ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
          ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) →
        (∀ s : RP, ‖qp s‖ ^ 2 = ∫ y : S4, ‖s.1 y‖ ^ 2 ∂ν) →
        (∀ t : RM, ‖qm t‖ ^ 2 = ∫ y : S4, ‖t.1 y‖ ^ 2 ∂ν) →
        (∀ s t : RP, inner ℂ (qp s) (qp t) = ∫ y : S4, inner ℂ (s.1 y) (t.1 y) ∂ν) →
        (∀ s t : RM, inner ℂ (qm s) (qm t) = ∫ y : S4, inner ℂ (s.1 y) (t.1 y) ∂ν) →
        let coreP : Set (SP × SM) := {x | ∃ (s : RP) (t : RM),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
          (∀ᵐ p ∂ν, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qp s,qm t)};
        let coreM : Set (SM × SP) := {x | ∃ (s : RM) (t : RP),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
          (∀ᵐ p ∂ν, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qm s,qp t)};
        let core : Set (H × H) := {z |
          ((WithLp.ofLp z.1).1,(WithLp.ofLp z.2).2) ∈ coreP ∧
          ((WithLp.ofLp z.1).2,(WithLp.ofLp z.2).1) ∈ coreM};
        closure core = (D.graph : Set (H × H)) →
        ∀ (hComplete : CompleteSpace H),
          letI : CompleteSpace H := hComplete;
          ∀ (ι : Type v) [Countable ι] (b : HilbertBasis ι ℂ H) (ev : ι → ℝ)
            (Ccount : ℝ) (HT : NNReal → H →L[ℂ] H) (Γ : H ≃ₗᵢ[ℂ] H),
            (∀ z : H, WithLp.ofLp (Γ z) = ((WithLp.ofLp z).1, -(WithLp.ofLp z).2)) →
            (∀ j, (b j,(ev j : ℂ) • b j) ∈ D.graph) →
            0 ≤ Ccount →
            (∀ Λ : ℝ, 0 ≤ Λ →
              let band : Set ι := {j | |ev j| ≤ Λ};
              band.Finite ∧ (band.ncard : ℝ) ≤ Ccount * (1 + Λ) ^ 4) →
            (∀ (t : NNReal) (f : H) (j : ι),
              b.repr (HT t f) j = (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr f j) →
            RotatingHeatPacket.{u,v} E order liftPlus liftMinus gSP gSM iSP iSM
              D core ι b ev HT Γ := by
  intro S4 E A
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeibniz hHermitian order hOrder θ Rotate RotateInv SmoothFund d liftPlus liftMinus
    F0 TPᵣ TMᵣ hTotal hCovariance hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
    ν VP VM RP RM sP sM SP SM qp qm WeakP WeakM MaxP MaxM gSP gSM
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro H TP TM D hMaxP hMaxM hSplit hNormP hNormM hInnerP hInnerM coreP coreM core hClosed hComplete
  letI : CompleteSpace H := hComplete
  intro ι hCountable b ev Ccount HT Γ hΓ hEigen hCountNonneg hCounting hHeatCoeff
  exact @S4SameGradedNativeHeatHasItsActualRotatingGenerator.the_same_graded_native_heat_has_its_actual_rotating_generator.{u,v}
    E A hA hLeibniz hHermitian order hOrder d liftPlus liftMinus hTotal hCovariance
    hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
    gSP gSM iSP iSM TP TM D hMaxP hMaxM hSplit hNormP hNormM hInnerP hInnerM
    hClosed hComplete ι hCountable b ev Ccount HT Γ hΓ hEigen hCountNonneg hCounting hHeatCoeff

set_option maxHeartbeats 15000000 in
theorem the_same_native_round_asd_heat_has_its_actual_geometric_cyclic_action :
    ExpectedWholeB2452.{u,v} := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric hASD order hOrder θ Rotate RotateInv SmoothFund d liftPlus liftMinus
    F₀ TPᵣ TMᵣ hTotal hCovariance hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
  have hNative :=
    @nativeHeatRead.{u,v}
      E A hA hComplex hMetric hASD
  obtain ⟨n, gSP, gSM, gJP, gJM, iSP, iSM, iJP, iJM, cSP, cSM, cJP, cJM, hMeasured⟩ :=
    hNative
  intro VP VM SP SM JP JM DP DM μ X
  refine ⟨n, gSP, gSM, gJP, gJM, iSP, iSM, iJP, iJM, cSP, cSM, cJP, cJM, ?_⟩
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : NormedAddCommGroup JP := gJP
  letI : NormedAddCommGroup JM := gJM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  letI : InnerProductSpace ℂ JP := iJP
  letI : InnerProductSpace ℂ JM := iJM
  obtain ⟨IP, IM, encP, encM, evP, evM, hMeasurements⟩ := hMeasured
  refine ⟨IP, IM, encP, encM, evP, evM, ?_⟩
  obtain ⟨hEncP, hInnerP, hNormP, hJetInnerP, hJetNormP, hEvalP, hGClosedP, hHCompleteP, hHNormP,
    hMeasurements⟩ := hMeasurements
  refine ⟨hEncP, hInnerP, hNormP, hJetInnerP, hJetNormP, hEvalP, hGClosedP, hHCompleteP, hHNormP, ?_⟩
  obtain ⟨hEncM, hInnerM, hNormM, hJetInnerM, hJetNormM, hEvalM, hGClosedM, hHCompleteM, hHNormM,
    hContraction⟩ := hMeasurements
  refine ⟨hEncM, hInnerM, hNormM, hJetInnerM, hJetNormM, hEvalM, hGClosedM, hHCompleteM, hHNormM, ?_⟩
  obtain ⟨CP, CM, hCPBound, hCP, hCMBound, hCM, hOperators⟩ := hContraction
  refine ⟨CP, CM, hCPBound, hCP, hCMBound, hCM, ?_⟩
  obtain ⟨FP, FM, TP, TM, hOperators⟩ := hOperators
  refine ⟨FP, FM, TP, TM, ?_⟩
  obtain ⟨hFP, hFPBound, hDomP, hDenseP, hGraphP, hSmoothP, hOperators⟩ := hOperators
  refine ⟨hFP, hFPBound, hDomP, hDenseP, hGraphP, hSmoothP, ?_⟩
  obtain ⟨hFM, hFMBound, hDomM, hDenseM, hGraphM, hSmoothM, hP, hM, hInclusion⟩ := hOperators
  refine ⟨hFM, hFMBound, hDomM, hDenseM, hGraphM, hSmoothM, hP, hM, ?_⟩
  obtain ⟨iP, iM, hiP, hiM, hInjectiveP, hInjectiveM, hDenseRangeP, hDenseRangeM,
    hProjectionGraphP, hProjectionGraphM, hCompactP, hCompactM, hAdjointFredholm⟩ := hInclusion
  refine ⟨iP, iM, hiP, hiM, hInjectiveP, hInjectiveM, hDenseRangeP, hDenseRangeM,
    hProjectionGraphP, hProjectionGraphM, hCompactP, hCompactM, ?_⟩
  obtain ⟨completeP, completeM, hAdjP, hAdjM, hFredholm, hBlock⟩ := hAdjointFredholm
  refine ⟨completeP, completeM, hAdjP, hAdjM, hFredholm, ?_⟩
  letI : CompleteSpace SP := completeP
  letI : CompleteSpace SM := completeM
  obtain ⟨D, i, AF, hBlockDomain, hBlockGraph, hBlockDense, hBlockClosed, hSelfAdjoint,
    hRemainder⟩ := hBlock
  refine ⟨D, i, AF, hBlockDomain, hBlockGraph, hBlockDense, hBlockClosed, hSelfAdjoint, ?_⟩
  obtain ⟨hCore, hSmoothCore, hCrossedValue, hCompact, hGraphAndResolvents⟩ := hRemainder
  refine ⟨hCore, hSmoothCore, hCrossedValue, hCompact, ?_⟩
  obtain ⟨e, hEquiv, hGraphProjection, hCompactProjection, hShifts, hSpectral⟩ := hGraphAndResolvents
  refine ⟨e, hEquiv, hGraphProjection, hCompactProjection, hShifts, ?_⟩
  obtain ⟨SPlus, SMinus, RPlus, RMinus, hShiftPlus, hShiftMinus, hSpectral⟩ := hSpectral
  refine ⟨SPlus, SMinus, RPlus, RMinus, hShiftPlus, hShiftMinus, ?_⟩
  obtain ⟨hAdjointR, hCommuteR, hPositiveK, hSelfAdjointK, hCompactK, hInjectiveK,
    hInnerK, hNormK, hGraphK, hSpectral⟩ := hSpectral
  refine ⟨hAdjointR, hCommuteR, hPositiveK, hSelfAdjointK, hCompactK, hInjectiveK,
    hInnerK, hNormK, hGraphK, ?_⟩
  obtain ⟨hCountable, hFinitePositive, b, ev, hEigen, hCount⟩ := hSpectral
  refine ⟨hCountable, hFinitePositive, b, ev, hEigen, ?_⟩
  obtain ⟨nAtlas, C₀, Ccount, approx, hC₀, hCcount, hFiniteDim, hRank, hError, hBand, hSummable,
    hDiracGraph, hDiracDomain, hHeat⟩ := hCount
  refine ⟨nAtlas, C₀, Ccount, approx, hC₀, hCcount, hFiniteDim, hRank,
    hError, hBand, hSummable, hDiracGraph, hDiracDomain, ?_⟩
  obtain ⟨P, HT, hComposition, hClosed, hSquareGraph, hSquareDomain,
    hPositive, hCoeff, hBasis, hZero, hSemigroup, hContinuous, hIntoSquare, hAllPowers, hUnique, hTrace⟩ :=
    hHeat
  refine ⟨P, HT, hComposition, hClosed, hSquareGraph, hSquareDomain, hPositive, hCoeff, hBasis, hZero,
    hSemigroup, hContinuous, hIntoSquare, hAllPowers, hUnique, ?_⟩
  obtain ⟨Pker, hPker, hPkerSquare, hPkerSquareFixed, hTrace, hPaired⟩ := hTrace
  refine ⟨Pker, hPker, hPkerSquare, hPkerSquareFixed, hTrace, ?_⟩
  obtain ⟨Γ, hΓValue, hΓSquare, hΓInner, hΓD, hΓP, hKernel⟩ := hPaired
  refine ⟨Γ, hΓValue, hΓSquare, hΓInner, hΓD, hΓP, ?_, hKernel⟩
  have hComplete : CompleteSpace (WithLp 2 (SP × SM)) := inferInstance
  exact @rotateSameNativeHeat.{u,0}
    E A hA hComplex hMetric order hOrder d liftPlus liftMinus hTotal hCovariance
    hPurePlus hPureMinus hHalfPlus hHalfMinus hFullPlus hFullMinus
    gSP gSM iSP iSM TP TM D hP.2.2 hM.2.2 hBlockGraph hNormP hNormM hInnerP hInnerM
    hSmoothCore hComplete _ hCountable b ev Ccount HT Γ hΓValue
    (fun j => (hEigen j).2.1) hCcount hBand hCoeff

end KnotHolonomy.ProofExecution20261113.S4SameNativeRoundASDHeatHasItsActualGeometricCyclicAction
