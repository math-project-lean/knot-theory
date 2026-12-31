import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.S4TwistedDirac
import KnotHolonomy.ProofExecution20261113.S4NativeSameDiracCompleteEigensystem
import KnotHolonomy.ProofExecution20261113.S4ActualNativeDenseSmoothComplexGraphCore
import KnotHolonomy.ProofExecution20261113.S4SameNativeDiracGraphControlsActualSmoothEnergy
import KnotHolonomy.ProofExecution20261113.S4ActualChosenL2EncodingAndRawArithmetic
import KnotHolonomy.ProofExecution20261113.S4SameNativeDiracActualFourierApproximationAssembly
import KnotHolonomy.ProofExecution20261113.SameDiracQuarticSpectralCountFromExactApproximation
import KnotHolonomy.ProofExecution20261113.SameSpectralPolynomialCountHeatSeriesSummable
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section

open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.ambiguousOpen false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeDiracActualQuarticCountAndHeatWeights

universe u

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

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B523:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_772d7023f20b_B523_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B523" then
    IO.FS.withFile "B523_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem exists_same_original_native_dirac_with_actual_quartic_count_and_summable_heat_weights :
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
          ∀ (t : ℝ), 0 < t → ∀ r : ℕ,
            Summable (fun i : I => (1 + |ev i|) ^ r * Real.exp (-t * (ev i) ^ 2))))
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
  intro hA hComplex hMetric
  have native :=
    @S4NativeSameDiracCompleteEigensystem.exists_original_native_same_dirac_with_complete_hilbert_eigensystem.{u}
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
  obtain ⟨hCountable, hFinitePositive, b, ev, hEigen⟩ := hSpectral
  refine ⟨hCountable, hFinitePositive, b, ev, hEigen, ?_⟩
  run_tac do
    liftM (recordBoundary "SAME_DIRAC_AND_EIGENBASIS")
  let HP := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VP DP evP
  let HM := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VM DM evM
  let H := WithLp 2 (SP × SM)
  let V := WithLp 2 (HP × HM)
  let qsP := Quotient.mk (roundL2SectionSetoid VP)
  let qsM := Quotient.mk (roundL2SectionSetoid VM)
  let smoothDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
      (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qsP s, qsM t)}
  let smoothDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
      (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qsM s, qsP t)}
  let core : Set (H × H) := {z |
    ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).2) ∈ smoothDiracP ∧
    ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).1) ∈ smoothDiracM}
  have hCoreReadout (z : H × H) (hz : z ∈ core) :
      ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (t.1 p)) ∧
        WithLp.ofLp z.1 = (qsP s, qsM t) := by
    obtain ⟨hzP, hzM⟩ := hz
    obtain ⟨s, _, hs, _, hEqP⟩ := hzP
    obtain ⟨t, _, ht, _, hEqM⟩ := hzM
    have hFirstP : (WithLp.ofLp z.1).1 = qsP s :=
      congrArg (fun x : SP × SM => x.1) hEqP
    have hFirstM : (WithLp.ofLp z.1).2 = qsM t :=
      congrArg (fun x : SM × SP => x.1) hEqM
    exact ⟨s, t, hs, ht, Prod.ext hFirstP hFirstM⟩
  obtain ⟨_, _, hZeroP, hAddP, hSmulP⟩ :=
    S4ActualChosenL2EncodingAndRawArithmetic.original_same_chosen_native_hilbert_encoding_has_exact_raw_arithmetic
      VP gSP n IP encP hEncP hInnerP
  obtain ⟨_, _, hZeroM, hAddM, hSmulM⟩ :=
    S4ActualChosenL2EncodingAndRawArithmetic.original_same_chosen_native_hilbert_encoding_has_exact_raw_arithmetic
      VM gSM n IM encM hEncM hInnerM
  obtain ⟨S, hSDense, hSMem⟩ :=
    S4ActualNativeDenseSmoothComplexGraphCore.original_same_native_dirac_graph_has_exact_dense_smooth_complex_submodule
      E A hA hComplex gSP gSM hZeroP hZeroM hAddP hAddM hSmulP hSmulM D core hSmoothCore hCoreReadout
  run_tac do
    liftM (recordBoundary "SAME_DENSE_COMPLEX_GRAPH_CORE")
  have heFirst (v : V) : (e v : H × H).1 = i v := congrArg Prod.fst (hEquiv v)
  have hiFirst (v : V) : WithLp.ofLp (i v) =
      ((WithLp.ofLp (WithLp.ofLp v).1.1).1, (WithLp.ofLp (WithLp.ofLp v).2.1).1) :=
    (hCrossedValue v).1.trans (Prod.ext (hiP _) (hiM _))
  obtain ⟨M, hMPos, hEnergy⟩ :=
    S4SameNativeDiracGraphControlsActualSmoothEnergy.original_same_native_dirac_graph_controls_both_actual_covariant_energies
      E A hA hComplex hMetric gSP gSM gJP gJM evP evM
      hInnerP hInnerM hNormP hNormM hJetNormP hJetNormM hEvalP hEvalM hHNormP hHNormM D i e heFirst hiFirst
  obtain ⟨nAtlas, C₀, approx, hC₀, hFiniteDim, hRank, hError⟩ :=
    S4SameNativeDiracActualFourierApproximationAssembly.original_same_native_dirac_has_actual_finite_atlas_fourier_approximations
      E A hA hComplex hMetric gSP gSM hZeroP hZeroM hAddP hAddM hSmulP hSmulM hNormP hNormM
      D S hSDense M hMPos (fun z => by
        obtain ⟨s, t, hs, ht, hReadout⟩ := (hSMem (z : D.graph)).1 z.property
        exact ⟨s, t, hReadout, hs, ht, hEnergy (z : D.graph) s t hReadout hs ht⟩)
  run_tac do
    liftM (recordBoundary "ACTUAL_SAME_GRAPH_FOURIER_APPROXIMATIONS")
  classical
  let Ccount : ℝ := ((8 * nAtlas : ℕ) : ℝ) * (4 * C₀ + 5) ^ 4
  have hCcount : 0 ≤ Ccount := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) 4)
  have hBand :=
    SameDiracQuarticSpectralCountFromExactApproximation.original_same_dirac_spectral_band_is_finite_with_quartic_count
      H _ D b ev b.orthonormal (fun k => (hEigen k).2.1)
      (8 * nAtlas) C₀ hC₀ approx hFiniteDim hRank hError
  refine ⟨nAtlas, C₀, Ccount, approx, hC₀, hCcount, hFiniteDim, hRank, hError, ?_, ?_⟩
  · intro Λ hΛ
    exact hBand Λ hΛ
  · apply SameSpectralPolynomialCountHeatSeriesSummable.original_polynomial_spectral_count_gives_all_heat_weights_summable
      _ ev Ccount hCcount
    intro N
    simpa only [add_comm (1 : ℝ) (N : ℝ)] using hBand (N : ℝ) (Nat.cast_nonneg N)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeDiracActualQuarticCountAndHeatWeights
