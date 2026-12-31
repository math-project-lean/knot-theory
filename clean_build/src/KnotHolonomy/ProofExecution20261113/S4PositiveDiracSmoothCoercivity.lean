import KnotHolonomy.ProofExecution20261113.S4PositiveDiracIntegratedEnergy
import KnotHolonomy.ProofExecution20261113.S4DiracGreenFlux
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4PositiveDiracSquareRoundASD
import KnotHolonomy.ProofExecution20261113.S4ClosedRoundDivergenceIntegral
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

namespace KnotHolonomy.ProofExecution20261113.S4PositiveDiracSmoothCoercivity

open Set Function Filter Bundle Manifold Module Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

open MeasureTheory
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B223:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ffd668b54e8a_B223_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B223" then
    IO.FS.withFile "B223_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

theorem twistedPlus_smooth_energy_and_coercive_of_roundASD :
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
  let g := fun p : S4 => ∑ i : Fin 5, ‖D σ p (X i p)‖ ^ 2;
  let n := fun p : S4 => ‖σ p‖ ^ 2;
  let m := fun p : S4 => ‖S4TwistedDirac.diracPlus E A σ p‖ ^ 2;
  Continuous m ∧ Integrable m S4RoundVolume.roundVolume ∧
  ((∫ p, m p ∂S4RoundVolume.roundVolume) =
    (∫ p, g p ∂S4RoundVolume.roundVolume) + 3 * (∫ p, n p ∂S4RoundVolume.roundVolume)) ∧
  (3 * (∫ p, n p ∂S4RoundVolume.roundVolume) ≤ (∫ p, m p ∂S4RoundVolume.roundVolume)) := by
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
  intro hA hC hUnitary hASD σ hσ
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let X := fun (i : Fin 5) (p : S4) =>
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
  let τ : (p : S4) → TwistedMinus E p := fun p => S4TwistedDirac.diracPlus E A σ p
  let q := fun p : S4 => (inner ℂ (S4TwistedDirac.diracMinus E A τ p) (σ p)).re
  let g := fun p : S4 => ∑ i : Fin 5, ‖D σ p (X i p)‖ ^ 2
  let n := fun p : S4 => ‖σ p‖ ^ 2
  let m := fun p : S4 => ‖τ p‖ ^ 2
  have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ p)) :=
    S4TwistedDiracSmooth.dirac_smooth_sections.1 E A hA hC σ hσ
  obtain ⟨J, _, hJ, hGreen⟩ :=
    S4DiracGreenFlux.dirac_green_flux E A hA hC hUnitary σ τ hσ hτ
  obtain ⟨hDivContinuous, hDivIntegrable, hDivZero⟩ :=
    S4ClosedRoundDivergenceIntegral.round_integral_divergence_eq_zero J hJ
  obtain ⟨⟨hQContinuous, hQIntegrable⟩, _, _, hEnergy⟩ :=
    S4PositiveDiracIntegratedEnergy.twistedPlus_integrated_energy_of_roundASD E A hA hC hUnitary hASD σ hσ

  let div := S4RoundWeightedDivergence.roundDivergence J
  have hPoint (p : S4) : div p = m p - q p := by
    have h := hGreen p
    change div p = (inner ℂ (τ p) (τ p)).re -
      (inner ℂ (σ p) (S4TwistedDirac.diracMinus E A τ p)).re at h
    have hSelf : (inner ℂ (τ p) (τ p)).re = m p :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (τ p)
    have hSwap : (inner ℂ (σ p) (S4TwistedDirac.diracMinus E A τ p)).re = q p :=
      inner_re_symm (𝕜 := ℂ) (σ p) (S4TwistedDirac.diracMinus E A τ p)
    rw [hSelf, hSwap] at h
    exact h
  have hDensity : m = fun p : S4 => div p + q p := by
    funext p
    linarith only [hPoint p]
  have hMContinuous : Continuous m := by
    rw [hDensity]
    exact hDivContinuous.add hQContinuous
  have hMIntegrable : Integrable m S4RoundVolume.roundVolume := by
    rw [hDensity]
    exact hDivIntegrable.add hQIntegrable
  have hIntegral : (∫ p, m p ∂S4RoundVolume.roundVolume) =
      (∫ p, q p ∂S4RoundVolume.roundVolume) := by
    calc
      _ = ∫ p, (div p + q p) ∂S4RoundVolume.roundVolume :=
        integral_congr_ae (Filter.Eventually.of_forall (congrFun hDensity))
      _ = _ := by
        rw [integral_add hDivIntegrable hQIntegrable, hDivZero, zero_add]
  have hExact : (∫ p, m p ∂S4RoundVolume.roundVolume) =
      (∫ p, g p ∂S4RoundVolume.roundVolume) + 3 * (∫ p, n p ∂S4RoundVolume.roundVolume) :=
    hIntegral.trans hEnergy
  have hNonnegative : 0 ≤ ∫ p, g p ∂S4RoundVolume.roundVolume :=
    integral_nonneg fun p => Finset.sum_nonneg fun i _ => sq_nonneg (‖D σ p (X i p)‖)
  refine ⟨hMContinuous, hMIntegrable, hExact, ?_⟩
  rw [hExact]
  exact le_add_of_nonneg_left hNonnegative

run_cmd recordBoundary "SMOOTH_COERCIVE_ESTIMATE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4PositiveDiracSmoothCoercivity
