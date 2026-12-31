import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredDiracContraction
import KnotHolonomy.ProofExecution20261113.S4NativeSobolevGraphHilbert
import KnotHolonomy.ProofExecution20261113.S4NativeDiracOnSobolevGraph
import KnotHolonomy.ProofExecution20261113.S4NativeChiralWeakGraphSmoothDensity
import KnotHolonomy.ProofExecution20261113.S4NativeMinimalMaximalDiracGraphs
import KnotHolonomy.ProofExecution20261113.S4NativeRoundGraphRellich
import Mathlib.Topology.Sequences

noncomputable section

open scoped _root_.Topology
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativePairedDiracWithCompactInclusion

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
open S4RoundL2Projection S4NativeRoundL2Hilbert

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B405:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev roundMeasure := S4RoundVolume.roundVolume
private abbrev projected (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
private abbrev fieldRange (n : ℕ) (P : S4 → Coordinates n →L[ℂ] Coordinates n)
    (hP : Continuous P) (hNorm : ∀ p y, ‖P p y‖ ≤ ‖y‖) :=
  LinearMap.range (roundL2FieldOperator n P hP hNorm).toLinearMap

private theorem dense_representatives_symm {R H : Type u} [TopologicalSpace H]
    {q : R → H} {P : R → Prop}
    (h : Dense {x : H | ∃ r : R, P r ∧ q r = x}) :
    Dense {x : H | ∃ r : R, P r ∧ x = q r} := by
  have hSet : {x : H | ∃ r : R, P r ∧ x = q r} =
      {x : H | ∃ r : R, P r ∧ q r = x} := by
    ext x
    constructor <;> rintro ⟨r, hr, he⟩ <;> exact ⟨r, hr, he.symm⟩
  rwa [hSet]

private theorem sobolev_set_eq_dirac_graph {S J T : Type u} {G : Set (S × J)}
    {C : J → T} {graph : Set (S × T)}
    (h : ∀ (s : S) (t : T), (s, t) ∈ graph ↔ ∃ j : J, (s, j) ∈ G ∧ C j = t) :
    {x : S × T | ∃ j : J, (x.1, j) ∈ G ∧ C j = x.2} = graph := by
  ext x
  obtain ⟨s, t⟩ := x
  exact (h s t).symm

private theorem transfer_closed_graph_comparisons {H : Type u} [TopologicalSpace H]
    {smooth maximal sobolev graph : Set H}
    (heq : sobolev = graph)
    (h : closure smooth = sobolev ∧ maximal = sobolev ∧ IsClosed sobolev) :
    IsClosed graph ∧ closure smooth = graph ∧ maximal = graph := by
  subst graph
  exact ⟨h.2.2, h.1, h.2.1⟩

run_cmd recordBoundary "EXACT_NATIVE_WITNESS_INTERFACES_END"

private theorem dirac_graph_eq_of_projections {S J T H : Type u}
    {graph : Set (S × T)} {jetGraph : Set (S × J)}
    {contract : J → T} {sectionMap : H → S} {jetMap : H → J} {action : H → T}
    (hGraph : ∀ (s : S) (t : T), (s, t) ∈ graph ↔
      ∃ j : J, (s, j) ∈ jetGraph ∧ contract j = t)
    (hLift : ∀ (s : S) (j : J), (s, j) ∈ jetGraph ↔
      ∃ x : H, sectionMap x = s ∧ jetMap x = j)
    (hAction : ∀ x : H, action x = contract (jetMap x)) :
    ∀ (s : S) (t : T), (s, t) ∈ graph ↔ ∃ x : H, sectionMap x = s ∧ action x = t := by
  intro s t
  rw [hGraph]
  constructor
  · rintro ⟨j, hj, ht⟩
    obtain ⟨x, hs, hxj⟩ := (hLift s j).mp hj
    exact ⟨x, hs, (hAction x).trans ((congrArg contract hxj).trans ht)⟩
  · rintro ⟨x, hs, ht⟩
    exact ⟨jetMap x, (hLift s (jetMap x)).mpr ⟨x, hs, rfl⟩, (hAction x).symm.trans ht⟩

theorem exists_actual_paired_closed_native_dirac_with_compact_inclusions :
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
                  Tendsto (fun n => iM (x (φ n))) atTop (𝓝 y)) := by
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
  let VP := TwistedPlus E
  let VM := TwistedMinus E
  let SP := Quotient (roundL2SectionSetoid VP)
  let SM := Quotient (roundL2SectionSetoid VM)
  let JP := Quotient (roundJetSetoid VP TensorModel)
  let JM := Quotient (roundJetSetoid VM TensorModel)
  let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  have hNative :=
    S4NativeChiralWeakGraphSmoothDensity.exists_closed_original_chiral_weak_covariant_graphs_with_smooth_core
      E A hA hComplex hMetric
  refine Exists.elim hNative (fun n hCoordinates => ?_)
  obtain ⟨IP, invP, IM, invM, projP, projM, cP, bP, cM, bM, hEquivs⟩ := hCoordinates
  obtain ⟨eP, eM, hFacts⟩ := hEquivs
  rcases hFacts with ⟨_, hLeftP, hProjP, hSmoothIP, hSmoothInvP, hEncP, _, _, _,
    _, hLeftM, hProjM, hSmoothIM, hSmoothInvM, hEncM, _, _, _,
    _, _, hSectionLawsP, hSectionLawsM, hJetChoiceP, hJetChoiceM⟩
  let RP := fieldRange n projP cP bP
  let RM := fieldRange n projM cM bM
  letI gSP : NormedAddCommGroup SP := eP.normedAddCommGroup
  letI gSM : NormedAddCommGroup SM := eM.normedAddCommGroup
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI iSP : InnerProductSpace ℂ SP := quotientInnerProductSpace eP
  letI iSM : InnerProductSpace ℂ SM := quotientInnerProductSpace eM
  letI hSCompleteP : CompleteSpace SP := hSectionLawsP.1
  letI hSCompleteM : CompleteSpace SM := hSectionLawsM.1
  have hSInnerP := hSectionLawsP.2.2.2.2.1
  have hSInnerM := hSectionLawsM.2.2.2.2.1
  have hSNormP := hSectionLawsP.2.2.2.2.2.1
  have hSNormM := hSectionLawsM.2.2.2.2.2.1
  refine Exists.elim hJetChoiceP (fun _ hJetDecoderP => ?_)
  refine Exists.elim hJetDecoderP (fun _ hJetProjectorP => ?_)
  refine Exists.elim hJetProjectorP (fun _ hJetFlattenP => ?_)
  refine Exists.elim hJetFlattenP.2.2 (fun _ hJetNormChoiceP => ?_)
  refine Exists.elim hJetNormChoiceP (fun _ hJetProjectorDataP => ?_)
  refine Exists.elim hJetProjectorDataP.2.2.2 (fun ejP hJetDataP => ?_)
  letI gJP : NormedAddCommGroup JP := ejP.normedAddCommGroup
  letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI iJP : InnerProductSpace ℂ JP := quotientInnerProductSpace ejP
  have hJetLawsP := hJetDataP.2.2.2.2
  letI hJCompleteP : CompleteSpace JP := hJetLawsP.1
  have hJInnerP := hJetLawsP.2.2.2.2.1
  have hJNormP := hJetLawsP.2.2.2.2.2.1
  refine Exists.elim hJetLawsP.2.2.2.2.2.2 (fun evalP hEvalDataP => ?_)
  refine Exists.elim hEvalDataP.2.2.2.2 (fun evP hSectionEvalP => ?_)
  have hRawEvalP := hSectionEvalP.2.1
  have hGraphP := hSectionEvalP.2.2.2.2.2
  obtain ⟨hClosedP, _, hSingleP, hDenseP, hSmoothPairP, hCoreP, hDenseCoreP⟩ := hGraphP
  refine Exists.elim hJetChoiceM (fun _ hJetDecoderM => ?_)
  refine Exists.elim hJetDecoderM (fun _ hJetProjectorM => ?_)
  refine Exists.elim hJetProjectorM (fun _ hJetFlattenM => ?_)
  refine Exists.elim hJetFlattenM.2.2 (fun _ hJetNormChoiceM => ?_)
  refine Exists.elim hJetNormChoiceM (fun _ hJetProjectorDataM => ?_)
  refine Exists.elim hJetProjectorDataM.2.2.2 (fun ejM hJetDataM => ?_)
  letI gJM : NormedAddCommGroup JM := ejM.normedAddCommGroup
  letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI iJM : InnerProductSpace ℂ JM := quotientInnerProductSpace ejM
  have hJetLawsM := hJetDataM.2.2.2.2
  letI hJCompleteM : CompleteSpace JM := hJetLawsM.1
  have hJInnerM := hJetLawsM.2.2.2.2.1
  have hJNormM := hJetLawsM.2.2.2.2.2.1
  refine Exists.elim hJetLawsM.2.2.2.2.2.2 (fun evalM hEvalDataM => ?_)
  refine Exists.elim hEvalDataM.2.2.2.2 (fun evM hSectionEvalM => ?_)
  have hRawEvalM := hSectionEvalM.2.1
  have hGraphM := hSectionEvalM.2.2.2.2.2
  obtain ⟨hClosedM, _, hSingleM, hDenseM, hSmoothPairM, hCoreM, hDenseCoreM⟩ := hGraphM
  let eAddP : SP ≃+ RP := eP.addEquiv
  let esP : SP ≃ₗᵢ[ℂ] RP :=
    { toLinearEquiv := eAddP.linearEquiv ℂ
      norm_map' := fun _ => rfl }
  let encP (s : SP) : Lp (Coordinates n) 2 roundMeasure := (esP s).1
  have hEvalAeP (i : Fin 5) (j : RoundJetRaw VP TensorModel) :
      (fun p : S4 => (esP (evP i (Quotient.mk (roundJetSetoid VP TensorModel) j))).1 p)
        =ᵐ[roundMeasure] fun p => IP p (j.1 p (projected p i)) := by
    change (fun p : S4 => (eP (evP i (Quotient.mk (roundJetSetoid VP TensorModel) j))).1 p)
      =ᵐ[roundMeasure] _
    rw [hSectionEvalP.1 i (Quotient.mk (roundJetSetoid VP TensorModel) j)]
    exact hEvalDataP.1 i j
  let eAddM : SM ≃+ RM := eM.addEquiv
  let esM : SM ≃ₗᵢ[ℂ] RM :=
    { toLinearEquiv := eAddM.linearEquiv ℂ
      norm_map' := fun _ => rfl }
  let encM (s : SM) : Lp (Coordinates n) 2 roundMeasure := (esM s).1
  have hEvalAeM (i : Fin 5) (j : RoundJetRaw VM TensorModel) :
      (fun p : S4 => (esM (evM i (Quotient.mk (roundJetSetoid VM TensorModel) j))).1 p)
        =ᵐ[roundMeasure] fun p => IM p (j.1 p (projected p i)) := by
    change (fun p : S4 => (eM (evM i (Quotient.mk (roundJetSetoid VM TensorModel) j))).1 p)
      =ᵐ[roundMeasure] _
    rw [hSectionEvalM.1 i (Quotient.mk (roundJetSetoid VM TensorModel) j)]
    exact hEvalDataM.1 i j
  trace "B405:SAME_ORIGINAL_SECTION_AND_JET_STRUCTURES:NOT_PASS"
  have hContractions := @S4NativeMeasuredDiracContraction.native_round_measured_dirac_contractions
    E n IP invP IM invM projP projM cP bP cM bM
    hLeftP hLeftM hProjP hProjM hSmoothIP hSmoothIM hSmoothInvP hSmoothInvM
    gSP gSM gJP gJM iSP iSM iJP iJM esP esM evP evM
    hEncP hEncM hSNormP hSNormM hEvalAeP hEvalAeM hJNormP hJNormM
  obtain ⟨CP, CM, hCPRaw, hCMRaw, hCPBound, hCMBound⟩ := hContractions
  trace "B405:BOTH_MEASURED_CONTRACTIONS_CONNECTED:NOT_PASS"
  let HP := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VP DP evP
  have hHP := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph_complete_norm_projections
    VP DP evP hClosedP hSingleP hDenseP
  obtain ⟨_, hHCompleteP, sHP, jHP, hsHP, hjHP, hInjectHP, hDenseHP, _, hHNormP, _, hLiftHP⟩ := hHP
  have hNormHP (x : HP) :
      ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2 := by
    simpa only [hsHP, hjHP] using hHNormP x
  have hDP := S4NativeDiracOnSobolevGraph.native_diracPlus_same_sobolev_graph
    E A hA hComplex evP CP hClosedP hSingleP hDenseP hSmoothPairP hCPBound hCPRaw
  obtain ⟨FP, TP, hFP, hFNormP, hDomP, hDomDenseP, hGraphEqP, hSmoothDiracP⟩ := hDP
  let HM := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VM DM evM
  have hHM := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph_complete_norm_projections
    VM DM evM hClosedM hSingleM hDenseM
  obtain ⟨_, hHCompleteM, sHM, jHM, hsHM, hjHM, hInjectHM, hDenseHM, _, hHNormM, _, hLiftHM⟩ := hHM
  have hNormHM (x : HM) :
      ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2 := by
    simpa only [hsHM, hjHM] using hHNormM x
  have hDM := S4NativeDiracOnSobolevGraph.native_diracMinus_same_sobolev_graph
    E A hA hComplex evM CM hClosedM hSingleM hDenseM hSmoothPairM hCMBound hCMRaw
  obtain ⟨FM, TM, hFM, hFNormM, hDomM, hDomDenseM, hGraphEqM, hSmoothDiracM⟩ := hDM
  trace "B405:BOTH_ORIGINAL_HILBERT_AND_DIRAC_GRAPHS_CONNECTED:NOT_PASS"
  let GP := S4NativeWeakCovariantGraph.roundWeakCovariantGraph VP DP evP
  let GM := S4NativeWeakCovariantGraph.roundWeakCovariantGraph VM DM evM
  have hOppMeasP (τ : RoundL2Raw VM)
      (hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ.1 p))) :
      ∃ r : RoundL2Raw VP, ∀ᵐ p ∂roundMeasure, r.1 p = S4TwistedDirac.diracMinus E A τ.1 p := by
    obtain ⟨_, r, _, _, hValue⟩ := hSmoothDiracM τ.1 hτ
    exact ⟨r, hValue⟩
  have hOppMeasM (τ : RoundL2Raw VP)
      (hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ.1 p))) :
      ∃ r : RoundL2Raw VM, ∀ᵐ p ∂roundMeasure, r.1 p = S4TwistedDirac.diracPlus E A τ.1 p := by
    obtain ⟨_, r, _, _, hValue⟩ := hSmoothDiracP τ.1 hτ
    exact ⟨r, hValue⟩
  have hSectionDenseP := dense_representatives_symm hSectionLawsP.2.2.2.2.2.2
  have hSectionDenseM := dense_representatives_symm hSectionLawsM.2.2.2.2.2.2
  have hComparisonsP :=
    @S4NativeMinimalMaximalDiracGraphs.twistedPlus_native_minimal_maximal_dirac_graphs
      E A hA hComplex hMetric gSP gJP gSM iSP iJP iSM hJCompleteP
      n IP invP hLeftP hSmoothIP.continuous hSmoothInvP.continuous
      hSectionLawsP.2.2.1 hSectionLawsP.2.2.2.1 hSNormP
      hJetLawsP.2.2.1 hJetLawsP.2.2.2.1 hJNormP
      IM encP encM evP CP hEncP hEncM hSInnerP hSInnerM
      hCoreP hSectionDenseM hOppMeasP hCPRaw
  have hComparisonsM :=
    @S4NativeMinimalMaximalDiracGraphs.twistedMinus_native_minimal_maximal_dirac_graphs
      E A hA hComplex hMetric gSM gJM gSP iSM iJM iSP hJCompleteM
      n IM invM hLeftM hSmoothIM.continuous hSmoothInvM.continuous
      hSectionLawsM.2.2.1 hSectionLawsM.2.2.2.1 hSNormM
      hJetLawsM.2.2.1 hJetLawsM.2.2.2.1 hJNormM
      IP encM encP evM CM hEncM hEncP hSInnerM hSInnerP
      hCoreM hSectionDenseP hOppMeasM hCMRaw
  have hGraphPSet : {x : SP × SM | ∃ j : JP, (x.1, j) ∈ GP ∧ CP j = x.2} =
      (TP.graph : Set (SP × SM)) :=
    sobolev_set_eq_dirac_graph hGraphEqP
  have hGraphMSet : {x : SM × SP | ∃ j : JM, (x.1, j) ∈ GM ∧ CM j = x.2} =
      (TM.graph : Set (SM × SP)) :=
    sobolev_set_eq_dirac_graph hGraphEqM
  have hRealizationP := transfer_closed_graph_comparisons hGraphPSet hComparisonsP
  have hRealizationM := transfer_closed_graph_comparisons hGraphMSet hComparisonsM
  trace "B405:BOTH_ACTUAL_MINIMAL_MAXIMAL_GRAPH_EQUALITIES_CONNECTED:NOT_PASS"
  have hActionP (x : HP) : FP x = CP (jHP x) := by
    rw [hjHP, hFP]
  have hActionM (x : HM) : FM x = CM (jHM x) := by
    rw [hjHM, hFM]
  have hProjectionGraphP :
      ∀ (s : SP) (t : SM), (s, t) ∈ TP.graph ↔ ∃ x : HP, sHP x = s ∧ FP x = t :=
    dirac_graph_eq_of_projections hGraphEqP hLiftHP hActionP
  have hProjectionGraphM :
      ∀ (s : SM) (t : SP), (s, t) ∈ TM.graph ↔ ∃ x : HM, sHM x = s ∧ FM x = t :=
    dirac_graph_eq_of_projections hGraphEqM hLiftHM hActionM
  trace "B405:SAME_DIRAC_GRAPH_PROJECTION_PAIRS:NOT_PASS"
  have hCompactP :
      ∀ x : ℕ → HP, (∀ n, ‖x n‖ ≤ 1) →
        ∃ (y : SP) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (fun n => sHP (x (φ n))) atTop (𝓝 y) := by
    exact @S4NativeRoundGraphRellich.plus_actual_native_round_graph_rellich
      E A hA hComplex hMetric gSP gJP iSP iJP hSCompleteP evP
      hSectionLawsP.2.1 hSectionLawsP.2.2.1 hSectionLawsP.2.2.2.1
      hSNormP hJNormP hNormHP hDenseCoreP sHP hsHP
  have hCompactM :
      ∀ x : ℕ → HM, (∀ n, ‖x n‖ ≤ 1) →
        ∃ (y : SM) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (fun n => sHM (x (φ n))) atTop (𝓝 y) := by
    exact @S4NativeRoundGraphRellich.minus_actual_native_round_graph_rellich
      E A hA hComplex hMetric gSM gJM iSM iJM hSCompleteM evM
      hSectionLawsM.2.1 hSectionLawsM.2.2.1 hSectionLawsM.2.2.2.1
      hSNormM hJNormM hNormHM hDenseCoreM sHM hsHM
  trace "B405:BOTH_ACTUAL_NATIVE_GRAPH_COMPACT_INCLUSIONS:NOT_PASS"
  have hInclusions :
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
            Tendsto (fun n => iM (x (φ n))) atTop (𝓝 y)) :=
    ⟨sHP, sHM, hsHP, hsHM, hInjectHP, hInjectHM, hDenseHP, hDenseHM,
      hProjectionGraphP, hProjectionGraphM, hCompactP, hCompactM⟩
  refine ⟨n, gSP, gSM, gJP, gJM, iSP, iSM, iJP, iJM, ?_⟩
  refine ⟨hSCompleteP, hSCompleteM, hJCompleteP, hJCompleteM,
    IP, IM, encP, encM, evP, evM, ?_⟩
  refine ⟨hEncP, hSInnerP, hSNormP, hJInnerP, hJNormP, hRawEvalP, hClosedP, hHCompleteP, hNormHP,
    hEncM, hSInnerM, hSNormM, hJInnerM, hJNormM, hRawEvalM, hClosedM, hHCompleteM, hNormHM, ?_⟩
  refine ⟨CP, CM, hCPBound, hCPRaw, hCMBound, hCMRaw, FP, FM, TP, TM,
    hFP, hFNormP, hDomP, hDomDenseP, hGraphEqP, hSmoothDiracP,
    hFM, hFNormM, hDomM, hDomDenseM, hGraphEqM, hSmoothDiracM, hRealizationP, hRealizationM, hInclusions⟩

run_cmd recordBoundary "ACTUAL_PAIRED_CLOSED_DIRAC_WITH_COMPACT_INCLUSIONS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativePairedDiracWithCompactInclusion

