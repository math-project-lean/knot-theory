import KnotHolonomy.ProofExecution20261113.S4TwistedPlusHermitianPairingSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedPlusEnergyFlux
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedProjectedHessianTrace
import KnotHolonomy.ProofExecution20261113.S4OrientedRoundBasis
import KnotHolonomy.ProofExecution20261113.S4PositiveDiracSquareRoundASD
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4ClosedRoundDivergenceIntegral
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import KnotHolonomy.ProofExecution20261113.S4RoundVolume

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

open Set Function Filter Bundle Manifold Module Topology MeasureTheory
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedClifford S4StereographicMetric
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.S4PositiveDiracIntegratedEnergy

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev roundMeasure := S4RoundVolume.roundVolume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B219:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d0db36a52bff_B219_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B219" then
    IO.FS.withFile "B219_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem reInner_self {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℂ F] (s : F) :
    (inner ℂ s s).re = ‖s‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) s

private theorem reInner_neg_add_three {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℂ F] (t s : F) :
    (inner ℂ (-t + (3 : ℂ) • s) s).re = -(inner ℂ t s).re + 3 * ‖s‖ ^ 2 := by
  have hThree : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  have hScale : inner ℂ ((3 : ℂ) • s) s = (3 : ℝ) • inner ℂ s s := by
    rw [hThree]
    exact inner_smul_real_left (𝕜 := ℂ) s s 3
  rw [inner_add_left, inner_neg_left, hScale, Complex.add_re, Complex.neg_re, Complex.smul_re]
  change -(inner ℂ t s).re + 3 * (inner ℂ s s).re = _
  rw [reInner_self s]

private theorem integrate_energy (q g n div : S4 → ℝ)
    (hPoint : ∀ p, q p = -div p + g p + 3 * n p)
    (hDivContinuous : Continuous div) (hDivIntegrable : Integrable div roundMeasure)
    (hDivZero : (∫ p, div p ∂roundMeasure) = 0)
    (hG : Continuous g) (hN : Continuous n) :
    (Continuous q ∧ Integrable q roundMeasure) ∧
      (Continuous g ∧ Integrable g roundMeasure) ∧
      (Continuous n ∧ Integrable n roundMeasure) ∧
      ((∫ p, q p ∂roundMeasure) = (∫ p, g p ∂roundMeasure) + 3 * (∫ p, n p ∂roundMeasure)) := by
  letI : IsFiniteMeasure roundMeasure :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hq : q = fun p => -div p + g p + 3 * n p := funext hPoint
  have hQ : Continuous q := by
    rw [hq]
    exact (hDivContinuous.neg.add hG).add (continuous_const.mul hN)
  have hGI : Integrable g roundMeasure :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNI : Integrable n roundMeasure :=
    hN.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQI : Integrable q roundMeasure :=
    hQ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hN3 : Integrable (fun p => (3 : ℝ) * n p) roundMeasure := hNI.const_mul 3
  have hDivPlus : (∫ p : S4, -div p + g p ∂roundMeasure) = ∫ p, g p ∂roundMeasure := by
    calc
      _ = (∫ p : S4, -div p ∂roundMeasure) + ∫ p, g p ∂roundMeasure :=
        integral_add hDivIntegrable.neg hGI
      _ = _ := by rw [integral_neg, hDivZero, neg_zero, zero_add]
  refine ⟨⟨hQ, hQI⟩, ⟨hG, hGI⟩, ⟨hN, hNI⟩, ?_⟩
  calc
    (∫ p, q p ∂roundMeasure) = ∫ p, (-div p + g p) + 3 * n p ∂roundMeasure := by
      simp only [hPoint]
    _ = (∫ p, -div p + g p ∂roundMeasure) + (∫ p, (3 : ℝ) * n p ∂roundMeasure) :=
      integral_add (hDivIntegrable.neg.add hGI) hN3
    _ = _ := congrArg₂ (· + ·) hDivPlus (integral_const_mul 3 n)

run_cmd recordBoundary "SCALAR_ENERGY_INTEGRATION_END"

theorem twistedPlus_integrated_energy_of_roundASD :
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
  ∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v =
          f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
  (∀ (s t : (q : S4) → E.Fiber q),
   ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
   ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
   ∀ (p:S4)(u:TangentSpace (𝓡 4) p),
   mvfderiv (𝓡 4) (fun q:S4=>inner ℂ (s q) (t q)) p u =
   inner ℂ (A s p u) (t p) + inner ℂ (s p) (A t p u)) →
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
    S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0) →
  ∀ (σ : (q : S4) → TwistedPlus E q),
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let X := fun (i : Fin 5) (q : S4) =>
    S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
  let q := fun p : S4 => (inner ℂ
    (S4TwistedDirac.diracMinus E A (fun x => S4TwistedDirac.diracPlus E A σ x) p) (σ p)).re;
  let g := fun p : S4 => ∑ i : Fin 5, ‖D σ p (X i p)‖ ^ 2;
  let n := fun p : S4 => ‖σ p‖ ^ 2;
  (Continuous q ∧ Integrable q S4RoundVolume.roundVolume) ∧
  (Continuous g ∧ Integrable g S4RoundVolume.roundVolume) ∧
  (Continuous n ∧ Integrable n S4RoundVolume.roundVolume) ∧
  ((∫ p, q p ∂S4RoundVolume.roundVolume) =
    (∫ p, g p ∂S4RoundVolume.roundVolume) + 3 * (∫ p, n p ∂S4RoundVolume.roundVolume)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro hA hC hUnit hASD σ hσ
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let X (i : Fin 5) (p : S4) :=
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
  let L := S4NativeProjectedConnection.projectedConnection
  let J := S4TwistedPlusEnergyFlux.twistedPlusEnergyFlux E A σ
  let div := S4RoundWeightedDivergence.roundDivergence J
  let q (p : S4) := (inner ℂ
    (S4TwistedDirac.diracMinus E A (fun x => S4TwistedDirac.diracPlus E A σ x) p) (σ p)).re
  let g (p : S4) := ∑ i : Fin 5, ‖D σ p (X i p)‖ ^ 2
  let n (p : S4) := ‖σ p‖ ^ 2
  let trace (p : S4) : TwistedPlus E p :=
    ∑ i : Fin 5, (D (fun x : S4 => D σ x (X i x)) p (X i p) - D σ p (L (X i) p (X i p)))

  have hFlux := S4TwistedPlusEnergyFlux.twistedPlusEnergyFlux_exact E A hA hC hUnit σ hσ
  have hJsmooth : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 p (J p)) := hFlux.1
  obtain ⟨hDivContinuous, hDivIntegrable, hDivZero⟩ :=
    S4ClosedRoundDivergenceIntegral.round_integral_divergence_eq_zero J hJsmooth

  have hNormSq (τ : (p : S4) → TwistedPlus E p)
      (hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ p))) :
      Continuous (fun p : S4 => ‖τ p‖ ^ 2) := by
    have hPair := S4TwistedPlusHermitianPairingSmooth.twistedPlus_inner_smooth E τ τ hτ hτ
    have hRe : Continuous (fun p : S4 => (inner ℂ (τ p) (τ p)).re) :=
      Complex.continuous_re.comp hPair.continuous
    have hNorm : (fun p : S4 => (inner ℂ (τ p) (τ p)).re) = (fun p => ‖τ p‖ ^ 2) :=
      funext fun p => reInner_self (τ p)
    rw [hNorm] at hRe
    exact hRe
  have hN : Continuous n := hNormSq σ hσ
  have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) Set.univ := by
    simpa using hσ.contMDiffOn
  have hJet := contMDiffOn_univ.mp
    (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1 E A hA hC σ hσOn)
  have hTerm (i : Fin 5) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (D σ p (X i p))) :=
    hJet.clm_bundle_apply (S4TwistedDiracSmooth.projected_constant_field_smooth
      (EuclideanSpace.single i (1 : ℝ)))
  have hG : Continuous g :=
    continuous_finsetSum Finset.univ (fun i _ => hNormSq (fun p => D σ p (X i p)) (hTerm i))

  have hPoint (p : S4) : q p = -div p + g p + 3 * n p := by
    have hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E p).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt ASDSectors.SU2Model E.Fiber p
    obtain ⟨b, _, hb⟩ := S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
    obtain ⟨H₁, hH₁, _, hSquare⟩ :=
      S4PositiveDiracSquareRoundASD.twistedDiracSquarePlus_eq_neg_trace_add_three_of_roundASD
        E A hA hC σ hσ p p hp (hASD p p hp)
    obtain ⟨H₂, hH₂, _, hTrace⟩ :=
      S4TwistedProjectedHessianTrace.twistedPlusHessian_tensor_and_trace E A hA hC σ hσ p
    have hSame (u v : TangentSpace (𝓡 4) p) : H₁ u v = H₂ u v :=
      (hH₁ u v).trans (hH₂ u v).symm
    have hTr : trace p = ∑ i : Fin 4, H₁ (b i) (b i) := by
      simp only [hSame]
      exact hTrace b hb
    have hSquare' :
        S4TwistedDirac.diracMinus E A (fun x => S4TwistedDirac.diracPlus E A σ x) p =
          -trace p + (3 : ℂ) • σ p := by
      rw [hTr]
      exact hSquare b hb
    have hDiv : div p = (inner ℂ (trace p) (σ p)).re + g p := hFlux.2.2 p
    change (inner ℂ
      (S4TwistedDirac.diracMinus E A (fun x => S4TwistedDirac.diracPlus E A σ x) p) (σ p)).re = _
    rw [hSquare', hDiv]
    calc
      _ = -(inner ℂ (trace p) (σ p)).re + 3 * n p :=
        reInner_neg_add_three (trace p) (σ p)
      _ = _ := by ring

  exact integrate_energy q g n div hPoint hDivContinuous hDivIntegrable hDivZero hG hN

run_cmd recordBoundary "ACTUAL_POSITIVE_ENERGY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4PositiveDiracIntegratedEnergy
