import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedProjectedCovariantIntegrationByParts
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantGraph

noncomputable section

open scoped _root_.Topology

set_option linter.ambiguousOpen false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualSmoothMeasuredJetsInSameWeakCovariantGraph

universe u

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open scoped BigOperators
open scoped Topology
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
open scoped ComplexConjugate
open scoped S4RoundVolume

private abbrev S4 := S4StereographicMetric.S4
private abbrev μ := S4RoundVolume.roundVolume
private abbrev X (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
private abbrev weight (p : S4) (i : Fin 5) : ℝ :=
  4 * inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ))

section OriginalProjectedTest

variable (V : S4 → Type u)
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, InnerProductSpace ℂ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
  [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]

private abbrev Sec := Quotient (roundL2SectionSetoid V)
private abbrev Jet := Quotient (roundJetSetoid V TensorModel)
private abbrev qs := Quotient.mk (roundL2SectionSetoid V)
private abbrev qj := Quotient.mk (roundJetSetoid V TensorModel)
private abbrev SmoothRaw (t : RoundL2Raw V) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (t.1 p))

variable [gS : NormedAddCommGroup (Sec V)] [gJ : NormedAddCommGroup (Jet V)]
  [InnerProductSpace ℂ (Sec V)] [InnerProductSpace ℂ (Jet V)]

private theorem actual_raw_jet_mem_of_projected_parts
    (D : CovariantDerivative (𝓡 4) TensorModel V) :
    letI : TopologicalSpace (Sec V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace (Jet V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (ev : Fin 5 → Jet V →L[ℂ] Sec V),
      (∀ s t : RoundL2Raw V, inner ℂ (qs V s) (qs V t) =
        ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
      (∀ (i : Fin 5) (j : RoundJetRaw V TensorModel), ∃ r : RoundL2Raw V,
        ev i (qj V j) = qs V r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) →
      ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
        (∀ p : S4, j.1 p = D s.1 p) →
        (∀ (i : Fin 5) (t : RoundL2Raw V), SmoothRaw V t →
          (∫ p : S4, inner ℂ (D s.1 p (X p i)) (t.1 p) ∂μ) =
            ∫ p : S4, inner ℂ (s.1 p) ((weight p i) • t.1 p - D t.1 p (X p i)) ∂μ) →
        (qs V s, qj V j) ∈ S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev := by
  letI : TopologicalSpace (Sec V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Jet V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro ev hInner hEvaluation s j hJet hParts
  apply (S4NativeWeakCovariantGraph.roundWeakCovariantGraph_value V D ev (qs V s) (qj V j)).2
  intro i t a ht hAdjoint
  obtain ⟨r, hr, hrAE⟩ := hEvaluation i j
  rw [hr, hInner r t, hInner s a]
  calc
    (∫ p : S4, inner ℂ (r.1 p) (t.1 p) ∂μ) =
        ∫ p : S4, inner ℂ (D s.1 p (X p i)) (t.1 p) ∂μ := by
      apply integral_congr_ae
      exact hrAE.mono fun p hp => by
        change inner ℂ (r.1 p) (t.1 p) = inner ℂ (D s.1 p (X p i)) (t.1 p)
        rw [hp, hJet p]
    _ = ∫ p : S4, inner ℂ (s.1 p) ((weight p i) • t.1 p - D t.1 p (X p i)) ∂μ :=
      hParts i t ht
    _ = ∫ p : S4, inner ℂ (s.1 p) (a.1 p) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        change inner ℂ (s.1 p) ((weight p i) • t.1 p - D t.1 p (X p i)) =
          inner ℂ (s.1 p) (a.1 p)
        rw [hAdjoint p]

end OriginalProjectedTest

run_cmd Lean.logInfo "B514_ACTUAL_MEASURED_QUOTIENT_TEST"

theorem plus_same_measured_smooth_jet_mem_actual_original_weak_graph :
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
    let V := TwistedPlus E;
    let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
    let μ := S4RoundVolume.roundVolume;
    let X := fun (p : S4) (i : Fin 5) =>
      S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    let qs := Quotient.mk (roundL2SectionSetoid V);
    let qj := Quotient.mk (roundJetSetoid V TensorModel);
    ∀ (gS : NormedAddCommGroup Sec) (gJ : NormedAddCommGroup Jet),
      letI : NormedAddCommGroup Sec := gS;
      letI : NormedAddCommGroup Jet := gJ;
      letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
      ∀ [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
      ∀ (ev : Fin 5 → Jet →L[ℂ] Sec),
        (∀ s t : RoundL2Raw V, inner ℂ (qs s) (qs t) =
          ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
        (∀ (i : Fin 5) (j : RoundJetRaw V TensorModel), ∃ r : RoundL2Raw V,
          ev i (qj j) = qs r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) →
        ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) →
          (∀ p : S4, j.1 p = D s.1 p) →
          (qs s, qj j) ∈ S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev := by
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
  dsimp only
  let V := TwistedPlus E
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  intro gS gJ
  letI : NormedAddCommGroup (Sec V) := gS
  letI : NormedAddCommGroup (Jet V) := gJ
  letI : TopologicalSpace (Sec V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Jet V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro _ _ ev hInner hEvaluation s j hs hJet
  refine actual_raw_jet_mem_of_projected_parts V D ev hInner hEvaluation s j hJet ?_
  intro i t ht
  have hParts :=
    S4TwistedProjectedCovariantIntegrationByParts.round_twisted_projected_covariant_integration_by_parts
      E A hA hComplex hMetric i
  exact (hParts.1 s.1 t.1 hs ht).2.2.2

run_cmd Lean.logInfo "B514_PLUS_ACTUAL_SMOOTH_JET_GRAPH"

theorem minus_same_measured_smooth_jet_mem_actual_original_weak_graph :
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
    let V := TwistedMinus E;
    let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
    let μ := S4RoundVolume.roundVolume;
    let X := fun (p : S4) (i : Fin 5) =>
      S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    let qs := Quotient.mk (roundL2SectionSetoid V);
    let qj := Quotient.mk (roundJetSetoid V TensorModel);
    ∀ (gS : NormedAddCommGroup Sec) (gJ : NormedAddCommGroup Jet),
      letI : NormedAddCommGroup Sec := gS;
      letI : NormedAddCommGroup Jet := gJ;
      letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
      ∀ [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
      ∀ (ev : Fin 5 → Jet →L[ℂ] Sec),
        (∀ s t : RoundL2Raw V, inner ℂ (qs s) (qs t) =
          ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
        (∀ (i : Fin 5) (j : RoundJetRaw V TensorModel), ∃ r : RoundL2Raw V,
          ev i (qj j) = qs r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) →
        ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) →
          (∀ p : S4, j.1 p = D s.1 p) →
          (qs s, qj j) ∈ S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev := by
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
  dsimp only
  let V := TwistedMinus E
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  intro gS gJ
  letI : NormedAddCommGroup (Sec V) := gS
  letI : NormedAddCommGroup (Jet V) := gJ
  letI : TopologicalSpace (Sec V) := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Jet V) := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro _ _ ev hInner hEvaluation s j hs hJet
  refine actual_raw_jet_mem_of_projected_parts V D ev hInner hEvaluation s j hJet ?_
  intro i t ht
  have hParts :=
    S4TwistedProjectedCovariantIntegrationByParts.round_twisted_projected_covariant_integration_by_parts
      E A hA hComplex hMetric i
  exact (hParts.2 s.1 t.1 hs ht).2.2.2

run_cmd Lean.logInfo "B514_MINUS_ACTUAL_SMOOTH_JET_GRAPH"

end KnotHolonomy.ProofExecution20261113.S4ActualSmoothMeasuredJetsInSameWeakCovariantGraph

run_cmd Lean.logInfo "B514_SOURCE_EOF"
