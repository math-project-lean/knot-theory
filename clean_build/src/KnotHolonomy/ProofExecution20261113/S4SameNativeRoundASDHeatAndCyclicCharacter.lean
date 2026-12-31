import KnotHolonomy.ProofExecution20261113.S4SameNativeHeatAndPairedCharacter
import KnotHolonomy.ProofExecution20261113.S4PositiveNativeDiracASDKernelVanishing
import KnotHolonomy.ProofExecution20261113.S4PositiveDiracSquareRoundASD
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.S4TwistedDirac
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.ZMod.Basic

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
local instance b561ContinuousRealSMulComplexBlockEndomorphisms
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

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeRoundASDHeatAndCyclicCharacter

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

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B561:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a4c2989a9e6e_B561_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B561" then
    IO.FS.withFile "B561_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem exists_same_native_round_asd_heat_and_cyclic_character :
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
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q),
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
    S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0) →
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  let SP := Quotient (roundL2SectionSetoid VP);
  let SM := Quotient (roundL2SectionSetoid VM);
  let JP := Quotient (roundJetSetoid VP TensorModel);
  let JM := Quotient (roundJetSetoid VM TensorModel);
  let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let μ := S4RoundVolume.roundVolume;
  let X := fun (p : S4) (i : Fin 5) =>
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
  ∃ n : ℕ,
    let C := EuclideanSpace ℂ (Fin n);
    ∃ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM)
      (gJP : NormedAddCommGroup JP) (gJM : NormedAddCommGroup JM),
    letI : NormedAddCommGroup SP := gSP;
    letI : NormedAddCommGroup SM := gSM;
    letI : NormedAddCommGroup JP := gJP;
    letI : NormedAddCommGroup JM := gJM;
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∃ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM)
      (iJP : InnerProductSpace ℂ JP) (iJM : InnerProductSpace ℂ JM),
    letI : InnerProductSpace ℂ SP := iSP;
    letI : InnerProductSpace ℂ SM := iSM;
    letI : InnerProductSpace ℂ JP := iJP;
    letI : InnerProductSpace ℂ JM := iJM;
    CompleteSpace SP ∧ CompleteSpace SM ∧ CompleteSpace JP ∧ CompleteSpace JM ∧
    ∃ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
      (encP : SP → Lp C 2 μ) (encM : SM → Lp C 2 μ)
      (evP : Fin 5 → JP →L[ℂ] SP) (evM : Fin 5 → JM →L[ℂ] SM),
      let GP := S4NativeWeakCovariantGraph.roundWeakCovariantGraph VP DP evP;
      let GM := S4NativeWeakCovariantGraph.roundWeakCovariantGraph VM DM evM;
      let HP := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VP DP evP;
      let HM := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VM DM evM;
      let qsP := Quotient.mk (roundL2SectionSetoid VP);
      let qsM := Quotient.mk (roundL2SectionSetoid VM);
      let qjP := Quotient.mk (roundJetSetoid VP TensorModel);
      let qjM := Quotient.mk (roundJetSetoid VM TensorModel);
      (∀ s : RoundL2Raw VP,
        (fun p : S4 => encP (qsP s) p) =ᵐ[μ] fun p : S4 => IP p (s.1 p)) ∧
      (∀ s t : RoundL2Raw VP, inner ℂ (qsP s) (qsP t) =
        ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) ∧
      (∀ s : RoundL2Raw VP, ‖qsP s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ∧
      (∀ j k : RoundJetRaw VP TensorModel, inner ℂ (qjP j) (qjP k) =
        ∫ p : S4, ∑ i : Fin 5, inner ℂ (j.1 p (X p i)) (k.1 p (X p i)) ∂μ) ∧
      (∀ j : RoundJetRaw VP TensorModel, ‖qjP j‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ∧
      (∀ (i : Fin 5) (j : RoundJetRaw VP TensorModel), ∃ r : RoundL2Raw VP,
        evP i (qjP j) = qsP r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) ∧
      IsClosed (GP : Set (SP × JP)) ∧ CompleteSpace HP ∧
      (∀ x : HP, ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) ∧
      (∀ s : RoundL2Raw VM,
        (fun p : S4 => encM (qsM s) p) =ᵐ[μ] fun p : S4 => IM p (s.1 p)) ∧
      (∀ s t : RoundL2Raw VM, inner ℂ (qsM s) (qsM t) =
        ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) ∧
      (∀ s : RoundL2Raw VM, ‖qsM s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ∧
      (∀ j k : RoundJetRaw VM TensorModel, inner ℂ (qjM j) (qjM k) =
        ∫ p : S4, ∑ i : Fin 5, inner ℂ (j.1 p (X p i)) (k.1 p (X p i)) ∂μ) ∧
      (∀ j : RoundJetRaw VM TensorModel, ‖qjM j‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ∧
      (∀ (i : Fin 5) (j : RoundJetRaw VM TensorModel), ∃ r : RoundL2Raw VM,
        evM i (qjM j) = qsM r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) ∧
      IsClosed (GM : Set (SM × JM)) ∧ CompleteSpace HM ∧
      (∀ x : HM, ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) ∧
      ∃ (CP : JP →L[ℂ] SM) (CM : JM →L[ℂ] SP),
        (∀ j : JP, ‖CP j‖ ≤ 2 * ‖j‖) ∧
        (∀ j : RoundJetRaw VP TensorModel, ∃ r : RoundL2Raw VM,
          CP (qjP j) = qsM r ∧
          ∀ᵐ p ∂μ, r.1 p = S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p)) ∧
        (∀ j : JM, ‖CM j‖ ≤ 2 * ‖j‖) ∧
        (∀ j : RoundJetRaw VM TensorModel, ∃ r : RoundL2Raw VP,
          CM (qjM j) = qsP r ∧
          ∀ᵐ p ∂μ, r.1 p = S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p)) ∧
        ∃ (FP : HP →L[ℂ] SM) (FM : HM →L[ℂ] SP) (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP),
          (∀ x : HP, FP x = CP (WithLp.ofLp x.1).2) ∧
          (∀ x : HP, ‖FP x‖ ≤ 2 * ‖x‖) ∧
          TP.domain = GP.map (LinearMap.fst ℂ SP JP) ∧ Dense (TP.domain : Set SP) ∧
          (∀ (s : SP) (t : SM), (s, t) ∈ TP.graph ↔
            ∃ j : JP, (s, j) ∈ GP ∧ CP j = t) ∧
          (∀ (σ : (p : S4) → VP p),
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
            ∃ (r : RoundL2Raw VP) (t : RoundL2Raw VM),
              (∀ p : S4, r.1 p = σ p) ∧
              (qsP r, qsM t) ∈ TP.graph ∧
              ∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A σ p) ∧
          (∀ x : HM, FM x = CM (WithLp.ofLp x.1).2) ∧
          (∀ x : HM, ‖FM x‖ ≤ 2 * ‖x‖) ∧
          TM.domain = GM.map (LinearMap.fst ℂ SM JM) ∧ Dense (TM.domain : Set SM) ∧
          (∀ (s : SM) (t : SP), (s, t) ∈ TM.graph ↔
            ∃ j : JM, (s, j) ∈ GM ∧ CM j = t) ∧
          (∀ (σ : (p : S4) → VM p),
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
            ∃ (r : RoundL2Raw VM) (t : RoundL2Raw VP),
              (∀ p : S4, r.1 p = σ p) ∧
              (qsM r, qsP t) ∈ TM.graph ∧
              ∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A σ p) ∧
          (
      let smoothDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qsP s, qsM t)};
      let maximalDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
        x = (qsP s, qsM t) ∧
        ∀ η : (p : S4) → VM p,
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
          Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μ ∧
          Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p)) μ ∧
          (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μ) =
            ∫ p : S4, inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p) ∂μ};
      IsClosed (TP.graph : Set (SP × SM)) ∧
      closure smoothDiracP = (TP.graph : Set (SP × SM)) ∧
      maximalDiracP = (TP.graph : Set (SP × SM))
          ) ∧
          (
      let smoothDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qsM s, qsP t)};
      let maximalDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
        x = (qsM s, qsP t) ∧
        ∀ η : (p : S4) → VP p,
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
          Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μ ∧
          Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p)) μ ∧
          (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μ) =
            ∫ p : S4, inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p) ∂μ};
      IsClosed (TM.graph : Set (SM × SP)) ∧
      closure smoothDiracM = (TM.graph : Set (SM × SP)) ∧
      maximalDiracM = (TM.graph : Set (SM × SP))
          ) ∧
          ∃ (iP : HP →L[ℂ] SP) (iM : HM →L[ℂ] SM),
            (∀ x : HP, iP x = (WithLp.ofLp x.1).1) ∧
            (∀ x : HM, iM x = (WithLp.ofLp x.1).1) ∧
            Function.Injective iP ∧ Function.Injective iM ∧
            DenseRange iP ∧ DenseRange iM ∧
            (∀ s t, (s, t) ∈ TP.graph ↔ ∃ x : HP, iP x = s ∧ FP x = t) ∧
            (∀ s t, (s, t) ∈ TM.graph ↔ ∃ x : HM, iM x = s ∧ FM x = t) ∧
            (∀ x : ℕ → HP, (∀ n, ‖x n‖ ≤ 1) →
              ∃ (y : SP) (φ : ℕ → ℕ), StrictMono φ ∧
                Tendsto (fun n => iP (x (φ n))) atTop (𝓝 y)) ∧
            (∀ x : ℕ → HM, (∀ n, ‖x n‖ ≤ 1) →
              ∃ (y : SM) (φ : ℕ → ℕ), StrictMono φ ∧
                Tendsto (fun n => iM (x (φ n))) atTop (𝓝 y)) ∧
            ∃ (completeP : CompleteSpace SP) (completeM : CompleteSpace SM),
              letI : CompleteSpace SP := completeP;
              letI : CompleteSpace SM := completeM;
              TP.adjoint = TM ∧ TM.adjoint = TP ∧
              (
    let WP := FP.ker.map iP.toLinearMap;
    let WM := FM.ker.map iM.toLinearMap;
    let NP := WPᗮ.comap iP.toLinearMap;
    let NM := WMᗮ.comap iM.toLinearMap;
    FiniteDimensional ℂ FP.ker ∧ FiniteDimensional ℂ FM.ker ∧
    FiniteDimensional ℂ WP ∧ FiniteDimensional ℂ WM ∧
    IsClosed (WP : Set SP) ∧ IsClosed (WM : Set SM) ∧
    IsClosed (NP : Set HP) ∧ IsClosed (NM : Set HM) ∧
    IsClosed (FP.range : Set SM) ∧ IsClosed (FM.range : Set SP) ∧
    FP.rangeᗮ = WM ∧ FM.rangeᗮ = WP ∧
    FP.range = WMᗮ ∧ FM.range = WPᗮ ∧
    (∃ e : FP.ker ≃L[ℂ] WP, ∀ x : FP.ker, (e x : SP) = iP x) ∧
    (∃ e : FM.ker ≃L[ℂ] WM, ∀ x : FM.ker, (e x : SM) = iM x) ∧
    (∃ (P : HP →L[ℂ] HP) (R : FP.range →L[ℂ] HP) (B : ℝ), 0 < B ∧
      (∀ x : HP, P x ∈ FP.ker ∧ x - P x ∈ NP) ∧
      (∀ x : HP, x ∈ FP.ker → P x = x) ∧
      (∀ x : HP, P x = 0 ↔ x ∈ NP) ∧
      (∀ x : HP, x ∈ NP → ‖x‖ ≤ B * ‖FP x‖) ∧
      (∀ y : FP.range, R y ∈ NP ∧ FP (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
      (∀ x : HP, ∀ h : FP x ∈ FP.range, R ⟨FP x, h⟩ = x - P x)) ∧
    (∃ (P : HM →L[ℂ] HM) (R : FM.range →L[ℂ] HM) (B : ℝ), 0 < B ∧
      (∀ x : HM, P x ∈ FM.ker ∧ x - P x ∈ NM) ∧
      (∀ x : HM, x ∈ FM.ker → P x = x) ∧
      (∀ x : HM, P x = 0 ↔ x ∈ NM) ∧
      (∀ x : HM, x ∈ NM → ‖x‖ ≤ B * ‖FM x‖) ∧
      (∀ y : FM.range, R y ∈ NM ∧ FM (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
      (∀ x : HM, ∀ h : FM x ∈ FM.range, R ⟨FM x, h⟩ = x - P x))
              ) ∧
              (
      let smoothDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qsP s, qsM t)};
      let smoothDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qsM s, qsP t)};
      let H := WithLp 2 (SP × SM);
      let V := WithLp 2 (HP × HM);
      ∃ (D : H →ₗ.[ℂ] H) (i AF : V →L[ℂ] H),
        (∀ x : H, x ∈ D.domain ↔ (WithLp.ofLp x).1 ∈ TP.domain ∧ (WithLp.ofLp x).2 ∈ TM.domain) ∧
        (∀ x y : H, (x,y) ∈ D.graph ↔
          ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
          ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) ∧
        Dense (D.domain : Set H) ∧ IsClosed (D.graph : Set (H × H)) ∧ D.adjoint = D ∧
        (∀ (coreP : Set (SP × SM)) (coreM : Set (SM × SP)),
          closure coreP = (TP.graph : Set (SP × SM)) → closure coreM = (TM.graph : Set (SM × SP)) →
          closure { z : H × H |
            ((WithLp.ofLp z.1).1,(WithLp.ofLp z.2).2) ∈ coreP ∧
            ((WithLp.ofLp z.1).2,(WithLp.ofLp z.2).1) ∈ coreM } = (D.graph : Set (H × H))) ∧
        closure { z : H × H |
          ((WithLp.ofLp z.1).1,(WithLp.ofLp z.2).2) ∈ smoothDiracP ∧
          ((WithLp.ofLp z.1).2,(WithLp.ofLp z.2).1) ∈ smoothDiracM } = (D.graph : Set (H × H)) ∧
        (∀ z : V, WithLp.ofLp (i z) = (iP (WithLp.ofLp z).1,iM (WithLp.ofLp z).2) ∧
          WithLp.ofLp (AF z) = (FM (WithLp.ofLp z).2,FP (WithLp.ofLp z).1)) ∧
        IsCompactOperator i ∧
        let G := D.graph;
        let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL;
        let F : G →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp G.subtypeL;
        ∃ e : V ≃L[ℂ] G,
          (∀ z : V, (e z : H × H) = (i z,AF z)) ∧
          j = i.comp e.symm.toContinuousLinearMap ∧ IsCompactOperator j ∧
          (∀ a : ℂ, a = Complex.I ∨ a = -Complex.I →
        ∃ (S : H →L[ℂ] G) (R : H →L[ℂ] H),
          (∀ x : H, F (S x) + a • j (S x) = x) ∧
          (∀ w : G, S (F w + a • j w) = w) ∧
          (∀ x : H, ‖S x‖ ≤ ‖x‖) ∧
          R = j.comp S ∧ IsCompactOperator R ∧
          (∀ x : H, (R x, x - a • R x) ∈ D.graph) ∧
          (∀ x : H, ‖R x‖ ≤ ‖x‖)) ∧
          (let Shift := fun (a : ℂ) (S : H →L[ℂ] G) (R : H →L[ℂ] H) =>
      (∀ x : H, F (S x) + a • j (S x) = x) ∧
      (∀ w : G, S (F w + a • j w) = w) ∧
      (∀ x : H, ‖S x‖ ≤ ‖x‖) ∧
      R = j.comp S ∧ IsCompactOperator R ∧
      (∀ x : H, (R x, x - a • R x) ∈ D.graph) ∧
      (∀ x : H, ‖R x‖ ≤ ‖x‖);
            ∃ (SPlus SMinus : H →L[ℂ] G) (RPlus RMinus : H →L[ℂ] H),
      Shift Complex.I SPlus RPlus ∧ Shift (-Complex.I) SMinus RMinus ∧
      let K := RMinus.comp RPlus;
    RPlus.adjoint = RMinus ∧
    RPlus.comp RMinus = K ∧
    K.IsPositive ∧ IsSelfAdjoint K ∧ IsCompactOperator K ∧ Function.Injective K ∧
    (∀ x : H, inner ℂ x (K x) = inner ℂ (RPlus x) (RPlus x)) ∧
    (∀ x : H, ‖K x‖ ≤ ‖x‖) ∧
    (∀ x y : H, K x = y ↔
      ∃ z : H, (y, z) ∈ D.graph ∧ (z, x - y) ∈ D.graph) ∧
    (let E := fun t : ℝ => Module.End.eigenspace K.toLinearMap (t : ℂ);
    let T := {t : ℝ // 0 < t ∧ t ≤ 1 ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)};
    let I := Σ t : T, Fin (Module.finrank ℂ (E t.1));
    Countable I ∧
    (∀ ε : ℝ, 0 < ε → Set.Finite {t : ℝ | ε ≤ t ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)}) ∧
    ∃ (b : HilbertBasis I ℂ H) (ev : I → ℝ),
      (∀ j : I,
        K (b j) = (j.1.1 : ℂ) • b j ∧
        (b j, (ev j : ℂ) • b j) ∈ D.graph ∧
        (ev j) ^ 2 = (j.1.1)⁻¹ - 1) ∧
      ∃ (n : ℕ) (C₀ Ccount : ℝ) (approx : ℕ → G →L[ℂ] H),
        0 ≤ C₀ ∧ 0 ≤ Ccount ∧
        (∀ R : ℕ, FiniteDimensional ℂ (approx R).range) ∧
        (∀ R : ℕ, 1 ≤ R → Module.finrank ℂ (approx R).range ≤ (8 * n) * (2 * R + 1) ^ 4) ∧
        (∀ R : ℕ, 1 ≤ R → ∀ z : G, ‖j z - approx R z‖ ≤ (C₀ / (R : ℝ)) * ‖z‖) ∧
        (∀ Λ : ℝ, 0 ≤ Λ →
          let band : Set I := {i | |ev i| ≤ Λ};
          band.Finite ∧ (band.ncard : ℝ) ≤ Ccount * (1 + Λ) ^ 4) ∧
        (∀ (t : ℝ), 0 < t → ∀ r : ℕ,
          Summable (fun i : I => (1 + |ev i|) ^ r * Real.exp (-t * (ev i) ^ 2))) ∧
        (∀ x y : H, (x,y) ∈ D.graph ↔
          ∀ j : I, b.repr y j = (ev j : ℂ) * b.repr x j) ∧
        (∀ x : H, x ∈ D.domain ↔
          Summable (fun j : I => ‖(ev j : ℂ) * b.repr x j‖ ^ 2)) ∧
        ∃ (P : H →ₗ.[ℂ] H) (HT : ℝ≥0 → H →L[ℂ] H),
          (∀ x y : H, (x,y) ∈ P.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) ∧
          IsClosed (P.graph : Set (H × H)) ∧
          (∀ x y : H, (x,y) ∈ P.graph ↔
            ∀ j : I, b.repr y j = (ev j : ℂ) ^ 2 * b.repr x j) ∧
          (∀ x : H, x ∈ P.domain ↔
            Summable (fun j : I => ‖(ev j : ℂ) ^ 2 * b.repr x j‖ ^ 2)) ∧
          (∀ t : ℝ≥0, ‖HT t‖ ≤ 1 ∧ (HT t).IsPositive ∧ (HT t).adjoint = HT t) ∧
          (∀ (t : ℝ≥0) (x : H) (j : I), b.repr (HT t x) j =
            (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) * b.repr x j) ∧
          (∀ (t : ℝ≥0) (j : I), HT t (b j) =
            (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) • b j) ∧
          HT 0 = ContinuousLinearMap.id ℂ H ∧
          (∀ s t : ℝ≥0, HT (s + t) = (HT s).comp (HT t)) ∧
          (∀ x : H, Continuous (fun t : ℝ≥0 => HT t x)) ∧
          (∀ t : ℝ≥0, 0 < t →
            ∃ U : H →L[ℂ] H,
              ‖U‖ ≤ ((t : ℝ)⁻¹) ∧
              (∀ x : H, (HT t x,U x) ∈ P.graph) ∧
              (∀ (x : H) (j : I), b.repr (U x) j =
                ((ev j : ℂ) ^ 2 * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)) * b.repr x j)) ∧
          (∃ W : ℕ → ℝ≥0 → H →L[ℂ] H,
      W 0 = HT ∧
      ∀ (n : ℕ) (t : ℝ≥0), 0 < t →
        ‖W n t‖ ≤ (n.factorial : ℝ) * ((t : ℝ)⁻¹) ^ n ∧
        (∀ (x : H) (j : I), b.repr (W n t x) j =
          (((ev j : ℂ) ^ 2) ^ n * (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ)) * b.repr x j) ∧
        (∀ x : H, (W n t x, W (n + 1) t x) ∈ P.graph) ∧
        HasDerivAt (fun s : ℝ => W n s.toNNReal) (-(W (n + 1) t)) (t : ℝ)) ∧
          (∀ (x : H) (f : ℝ → H),
      ContinuousOn f (Set.Ici (0 : ℝ)) →
      f 0 = x →
      (∀ t : ℝ, 0 < t → ∃ y : H, (f t,y) ∈ P.graph ∧ HasDerivAt f (-y) t) →
      ∀ t : ℝ, 0 ≤ t → f t = HT t.toNNReal x) ∧
          (∃ Pker : H →L[ℂ] H,
            (∀ (x : H) (i : I), b.repr (Pker x) i =
              if ev i = 0 then b.repr x i else 0) ∧
            (∀ x : H, (Pker x, 0) ∈ P.graph) ∧
            (∀ x : H, (x, 0) ∈ P.graph → Pker x = x) ∧
            (∀ (A : H →L[ℂ] H) (J : Type v) (f : HilbertBasis J ℂ H),
              (∀ t : ℝ≥0, 0 < t →
                Summable (fun k : J => ‖inner ℂ (f k) (A (HT t (f k)))‖) ∧
                (∑' k : J, inner ℂ (f k) (A (HT t (f k)))) =
                  ∑' i : I, (Real.exp (-(t : ℝ) * (ev i) ^ 2) : ℂ) * inner ℂ (b i) (A (b i))) ∧
              Summable (fun k : J => ‖inner ℂ (f k) (A (Pker (f k)))‖) ∧
              (∑' k : J, inner ℂ (f k) (A (Pker (f k)))) =
                ∑' i : I, (if ev i = 0 then inner ℂ (b i) (A (b i)) else 0) ∧
              Tendsto (fun t : ℝ => ∑' k : J, inner ℂ (f k) (A (HT t.toNNReal (f k))))
                atTop (𝓝 (∑' k : J, inner ℂ (f k) (A (Pker (f k)))))) ∧
            (∃ Γ : H ≃ₗᵢ[ℂ] H,
              (∀ x : H, WithLp.ofLp (Γ x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)) ∧
              (∀ x : H, Γ (Γ x) = x) ∧
              (∀ x y : H, inner ℂ (Γ x) y = inner ℂ x (Γ y)) ∧
              (∀ x y : H, (x,y) ∈ D.graph ↔ (Γ x,-Γ y) ∈ D.graph) ∧
              (∀ x y : H, (x,y) ∈ P.graph ↔ (Γ x,Γ y) ∈ P.graph) ∧
              (∃ (Vplus Vminus : Submodule ℂ H)
                (finitePlus : FiniteDimensional ℂ Vplus) (finiteMinus : FiniteDimensional ℂ Vminus),
                letI : FiniteDimensional ℂ Vplus := finitePlus
                letI : FiniteDimensional ℂ Vminus := finiteMinus
                (∀ x : H, x ∈ Vplus ↔ (x,0) ∈ D.graph ∧ Γ x = x) ∧
                (∀ x : H, x ∈ Vminus ↔ (x,0) ∈ D.graph ∧ Γ x = -x) ∧
                (∀ (x : H) (i : I), b.repr (Pker x) i = if ev i = 0 then b.repr x i else 0) ∧
                (∀ x : H, (Pker x,0) ∈ D.graph) ∧
                (∀ x : H, (x,0) ∈ D.graph → Pker x = x) ∧
                (∀ L : H →L[ℂ] H,
                  (∀ x y : H, (x,y) ∈ D.graph → (L x,L y) ∈ D.graph) →
                  (∀ x : H, L (Γ x) = Γ (L x)) →
                  ∃ (Lp : Vplus →ₗ[ℂ] Vplus) (Lm : Vminus →ₗ[ℂ] Vminus),
                    (∀ x : Vplus, (Lp x : H) = L (x : H)) ∧
                    (∀ x : Vminus, (Lm x : H) = L (x : H)) ∧
                    ∀ (J : Type v) (f : HilbertBasis J ℂ H),
                      (∀ t : ℝ≥0, 0 < t →
                        Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (HT t (f k))))‖) ∧
                        (∑' k : J, inner ℂ (f k) (Γ (L (HT t (f k))))) =
                          LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
                      Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (Pker (f k))))‖) ∧
                      (∑' k : J, inner ℂ (f k) (Γ (L (Pker (f k))))) =
                        LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
                (∀ x : Vplus, (x : H) = 0) ∧
                (∀ (ν : ℕ), 0 < ν → ∀ (U : H ≃ₗᵢ[ℂ] H) (core : Set (H × H)),
                  closure core = (D.graph : Set (H × H)) →
                  (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) →
                  (∀ x : H, U (Γ x) = Γ (U x)) →
                  (∀ x : H, ((fun z : H => U z)^[ν]) x = -x) →
                  ∃ ρ : Representation ℂ (Multiplicative (ZMod (2 * ν))) Vminus,
                    (∀ (r : ℕ) (x : Vminus),
                      (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) x : H) =
                        ((fun z : H => U z)^[r]) (x : H)) ∧
                    (∀ (g : Multiplicative (ZMod (2 * ν))) (x y : Vminus),
                      inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
                    (∀ x : Vminus, ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν))) x = -x) ∧
                    LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν)))) =
                      -(Module.finrank ℂ Vminus : ℂ) ∧
                    ∀ (J : Type v) (f : HilbertBasis J ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
                      Summable (fun k : J => ‖inner ℂ (f k)
                        (Γ (((fun z : H => U z)^[r]) (HT t (f k))))‖) ∧
                      (∑' k : J, inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))) =
                        -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))))))))))
              ) := by
  run_tac do
    liftM (recordBoundary "PROOF_ENTERED")
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric hSD
  have native :=
    @S4SameNativeHeatAndPairedCharacter.exists_original_native_paired_heat_with_same_kernel_and_cyclic_character.{u,v}
      E A hA hComplex hMetric
  obtain ⟨n, gSP, gSM, gJP, gJM, iSP, iSM, iJP, iJM, cSP, cSM, cJP, cJM, hNative⟩ := native
  intro VP VM SP SM JP JM DP DM μ X
  refine ⟨n, gSP, gSM, gJP, gJM, iSP, iSM, iJP, iJM, ?_⟩
  refine ⟨cSP, cSM, cJP, cJM, ?_⟩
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
  run_tac do
    liftM (recordBoundary "SAME_NATIVE_HILBERT_WITNESSES")
  obtain ⟨IP, IM, encP, encM, evP, evM, hMeasurements⟩ := hNative
  refine ⟨IP, IM, encP, encM, evP, evM, ?_⟩
  obtain ⟨hEncP, hInnerP, hNormP, hJetInnerP, hJetNormP, hEvalP, hGClosedP, hHCompleteP, hHNormP,
    hMeasurements⟩ := hMeasurements
  refine ⟨hEncP, hInnerP, hNormP, hJetInnerP, hJetNormP, hEvalP, hGClosedP, hHCompleteP,
    hHNormP, ?_⟩
  obtain ⟨hEncM, hInnerM, hNormM, hJetInnerM, hJetNormM, hEvalM, hGClosedM, hHCompleteM, hHNormM,
    hContraction⟩ := hMeasurements
  refine ⟨hEncM, hInnerM, hNormM, hJetInnerM, hJetNormM, hEvalM, hGClosedM, hHCompleteM,
    hHNormM, ?_⟩
  run_tac do
    liftM (recordBoundary "RETAINED_ORIGINAL_MEASURED_FIELDS")
  obtain ⟨CP, CM, hCPBound, hCP, hCMBound, hCM, hOperators⟩ := hContraction
  refine ⟨CP, CM, hCPBound, hCP, hCMBound, hCM, ?_⟩
  obtain ⟨FP, FM, TP, TM, hOperators⟩ := hOperators
  refine ⟨FP, FM, TP, TM, ?_⟩
  obtain ⟨hFP, hFPBound, hDomP, hDenseP, hGraphP, hSmoothP, hOperators⟩ := hOperators
  refine ⟨hFP, hFPBound, hDomP, hDenseP, hGraphP, hSmoothP, ?_⟩
  obtain ⟨hFM, hFMBound, hDomM, hDenseM, hGraphM, hSmoothM, hP, hM, hInclusion⟩ := hOperators
  refine ⟨hFM, hFMBound, hDomM, hDenseM, hGraphM, hSmoothM, hP, hM, ?_⟩
  have hTPzero :=
    (@S4PositiveNativeDiracASDKernelVanishing.original_positive_native_closed_dirac_asd_vanishing.{u}
      E A hA hComplex hMetric hSD gSP gSM iSP iSM TP hNormP hNormM hP.2.1).2
  run_tac do
    liftM (recordBoundary "ASD_VANISHING_FOR_SAME_POSITIVE_GRAPH")
  obtain ⟨iP, iM, hiP, hiM, hInjectiveP, hInjectiveM, hDenseRangeP, hDenseRangeM,
    hProjectionGraphP, hProjectionGraphM, hCompactP, hCompactM, hAdjointFredholm⟩ := hInclusion
  refine ⟨iP, iM, hiP, hiM, hInjectiveP, hInjectiveM, hDenseRangeP, hDenseRangeM,
    hProjectionGraphP, hProjectionGraphM, hCompactP, hCompactM, ?_⟩
  obtain ⟨completeP, completeM, hAdjP, hAdjM, hFredholm, hBlock⟩ := hAdjointFredholm
  refine ⟨completeP, completeM, hAdjP, hAdjM, hFredholm, ?_⟩
  letI : CompleteSpace SP := completeP
  letI : CompleteSpace SM := completeM
  run_tac do
    liftM (recordBoundary "RETAINED_SAME_ADJOINT_AND_FREDHOLM")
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
  run_tac do
    liftM (recordBoundary "SAME_DIRAC_AND_EIGENBASIS")
  obtain ⟨nAtlas, C₀, Ccount, approx, hC₀, hCcount, hFiniteDim, hRank, hError, hBand, hSummable,
    hDiracGraph, hDiracDomain, hHeat⟩ := hCount
  refine ⟨nAtlas, C₀, Ccount, approx, hC₀, hCcount, hFiniteDim, hRank,
    hError, hBand, hSummable, hDiracGraph, hDiracDomain, ?_⟩
  let H := WithLp 2 (SP × SM)
  obtain ⟨P, HT, hComposition, hClosed, hSquareGraph, hSquareDomain,
    hPositive, hCoeff, hBasis, hZero, hSemigroup, hContinuous, hIntoSquare, hAllPowers, hUnique, hTrace⟩ := hHeat
  run_tac do
    liftM (recordBoundary "RETAINED_SAME_HEAT_POWERS_AND_IVP")
  obtain ⟨Pker, hPker, hPkerSquare, hPkerSquareFixed, hTrace, hPaired⟩ := hTrace
  refine ⟨P, HT, hComposition, hClosed, hSquareGraph, hSquareDomain, hPositive, hCoeff, hBasis, hZero,
    hSemigroup, hContinuous, hIntoSquare, hAllPowers, hUnique, ?_⟩
  refine ⟨Pker, hPker, hPkerSquare, hPkerSquareFixed, hTrace, ?_⟩
  obtain ⟨Γ, hΓValue, hΓSquare, hΓInner, hΓD, hΓP, hKernel⟩ := hPaired
  obtain ⟨Vplus, Vminus, finitePlus, finiteMinus, hVplus, hVminus, hPkerCoord, hPkerD, hPkerDFixed,
    hHeatCharacter, hCyclicCharacter⟩ := hKernel
  run_tac do
    liftM (recordBoundary "SAME_PAIRED_HEAT_AND_CHARACTER_WITNESSES")
  have hVplusZero (z : Vplus) : (z : H) = 0 := by
    obtain ⟨hzGraph, hzChirality⟩ := (hVplus (z : H)).mp z.property
    have hPlusGraph : ((WithLp.ofLp (z : H)).1, (0 : SM)) ∈ TP.graph :=
      ((hBlockGraph (z : H) (0 : H)).mp hzGraph).1
    have hPlusZero : (WithLp.ofLp (z : H)).1 = 0 := (hTPzero _).mp hPlusGraph
    have hMinusSign : -(WithLp.ofLp (z : H)).2 = (WithLp.ofLp (z : H)).2 :=
      (congrArg Prod.snd (hΓValue (z : H))).symm.trans
        (congrArg (fun w : H => (WithLp.ofLp w).2) hzChirality)
    have hMinusZero : (WithLp.ofLp (z : H)).2 = 0 := by
      have hTwo : (2 : ℂ) • (WithLp.ofLp (z : H)).2 = 0 := by
        rw [two_smul]
        exact (congrArg (fun w : SM => w + (WithLp.ofLp (z : H)).2) hMinusSign.symm).trans
          (neg_add_cancel _)
      exact (smul_eq_zero.mp hTwo).resolve_left two_ne_zero
    apply WithLp.ofLp_injective 2
    exact Prod.ext hPlusZero hMinusZero
  run_tac do
    liftM (recordBoundary "SAME_POSITIVE_CHIRAL_KERNEL_ZERO")
  refine ⟨Γ, hΓValue, hΓSquare, hΓInner, hΓD, hΓP, Vplus, Vminus, finitePlus, finiteMinus,
    hVplus, hVminus, hPkerCoord, hPkerD, hPkerDFixed, hHeatCharacter, hVplusZero, ?_⟩
  intro ν hν U core hClosure hCoreInvariant hCommute hOrder
  exact hCyclicCharacter ν hν U core hClosure hCoreInvariant hCommute hOrder hVplusZero

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeRoundASDHeatAndCyclicCharacter
