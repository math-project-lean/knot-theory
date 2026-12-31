import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.S4TwistedDirac
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4NativeSobolevGraphHilbert
import KnotHolonomy.ProofExecution20261113.S4ActualSmoothMeasuredJetsInSameWeakCovariantGraph
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.InnerProductSpace.LinearPMap

noncomputable section

open scoped _root_.Topology

set_option linter.ambiguousOpen false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeDiracGraphControlsActualSmoothEnergy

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

private abbrev S4 := S4StereographicMetric.S4
private abbrev μ := S4RoundVolume.roundVolume
private abbrev X (p : S4) (k : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single k (1 : ℝ))

section NativeClasses

variable (V : S4 → Type u) [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
  [VectorBundle ℝ TensorModel V]

private abbrev Sec := Quotient (roundL2SectionSetoid V)
private abbrev Jet := Quotient (roundJetSetoid V TensorModel)
private abbrev qs := Quotient.mk (roundL2SectionSetoid V)
private abbrev qj := Quotient.mk (roundJetSetoid V TensorModel)

end NativeClasses

private theorem first_graph_coordinate_injective {H : Type u}
    [AddCommGroup H] [Module ℂ H] (D : H →ₗ.[ℂ] H) :
    Function.Injective (fun w : D.graph => (w : H × H).1) := by
  intro x y h
  exact Subtype.ext (Prod.ext h (D.mem_graph_snd_inj' x.property y.property h))

run_cmd Lean.logInfo "B515_SAME_PARTIAL_LINEAR_GRAPH_FIRST_COORDINATE"

theorem original_same_native_dirac_graph_controls_both_actual_covariant_energies :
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
    ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM)
      (gJP : NormedAddCommGroup JP) (gJM : NormedAddCommGroup JM),
    letI : NormedAddCommGroup SP := gSP;
    letI : NormedAddCommGroup SM := gSM;
    letI : NormedAddCommGroup JP := gJP;
    letI : NormedAddCommGroup JM := gJM;
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ [InnerProductSpace ℂ SP] [InnerProductSpace ℂ SM]
      [InnerProductSpace ℂ JP] [InnerProductSpace ℂ JM],
    ∀ (evP : Fin 5 → JP →L[ℂ] SP) (evM : Fin 5 → JM →L[ℂ] SM),
      let HP := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VP DP evP;
      let HM := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VM DM evM;
      let qsP := Quotient.mk (roundL2SectionSetoid VP);
      let qsM := Quotient.mk (roundL2SectionSetoid VM);
      let qjP := Quotient.mk (roundJetSetoid VP TensorModel);
      let qjM := Quotient.mk (roundJetSetoid VM TensorModel);
      (∀ s t : RoundL2Raw VP, inner ℂ (qsP s) (qsP t) =
        ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
      (∀ s t : RoundL2Raw VM, inner ℂ (qsM s) (qsM t) =
        ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
      (∀ s : RoundL2Raw VP, ‖qsP s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
      (∀ s : RoundL2Raw VM, ‖qsM s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
      (∀ j : RoundJetRaw VP TensorModel, ‖qjP j‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) →
      (∀ j : RoundJetRaw VM TensorModel, ‖qjM j‖ ^ 2 =
        ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) →
      (∀ (i : Fin 5) (j : RoundJetRaw VP TensorModel), ∃ r : RoundL2Raw VP,
        evP i (qjP j) = qsP r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) →
      (∀ (i : Fin 5) (j : RoundJetRaw VM TensorModel), ∃ r : RoundL2Raw VM,
        evM i (qjM j) = qsM r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) →
      (∀ x : HP, ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) →
      (∀ x : HM, ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) →
      let H := WithLp 2 (SP × SM);
      let V := WithLp 2 (HP × HM);
      ∀ (D : H →ₗ.[ℂ] H) (i : V →L[ℂ] H) (e : V ≃L[ℂ] D.graph),
        (∀ v : V, ((e v : H × H).1) = i v) →
        (∀ v : V, WithLp.ofLp (i v) =
          ((WithLp.ofLp (WithLp.ofLp v).1.1).1,(WithLp.ofLp (WithLp.ofLp v).2.1).1)) →
        ∃ C : ℝ, 0 < C ∧
          ∀ (w : D.graph) (s : RoundL2Raw VP) (t : RoundL2Raw VM),
            WithLp.ofLp (w : H × H).1 = (qsP s,qsM t) →
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) →
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (t.1 p)) →
            ((∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) +
                (∫ p : S4, ∑ k : Fin 5, ‖DP s.1 p (X p k)‖ ^ 2 ∂μ)) +
              ((∫ p : S4, ‖t.1 p‖ ^ 2 ∂μ) +
                (∫ p : S4, ∑ k : Fin 5, ‖DM t.1 p (X p k)‖ ^ 2 ∂μ)) ≤ C * ‖w‖ ^ 2 := by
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
  let VP := TwistedPlus E
  let VM := TwistedMinus E
  let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let SP := Sec VP
  let SM := Sec VM
  let JP := Jet VP
  let JM := Jet VM
  intro gSP gSM gJP gJM
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : NormedAddCommGroup JP := gJP
  letI : NormedAddCommGroup JM := gJM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro _ _ _ _ evP evM hInnerP hInnerM hNormSP hNormSM hNormJP hNormJM hEvalP hEvalM hNormHP hNormHM
  let HP := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VP DP evP
  let HM := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VM DM evM
  let H := WithLp 2 (SP × SM)
  let V := WithLp 2 (HP × HM)
  intro D i e he hi
  let K : ℝ := max 1 ‖e.symm.toContinuousLinearMap‖
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left 1 _)
  refine ⟨K ^ 2, pow_pos hK 2, ?_⟩
  intro w s t hw hs ht
  have hMeasured :=
    S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hComplex
  obtain ⟨_, jP, _, hjP⟩ := hMeasured.1 s.1 hs
  obtain ⟨_, jM, _, hjM⟩ := hMeasured.2 t.1 ht
  have hWeakP :=
    S4ActualSmoothMeasuredJetsInSameWeakCovariantGraph.plus_same_measured_smooth_jet_mem_actual_original_weak_graph
      E A hA hComplex hMetric gSP gJP evP hInnerP hEvalP s jP hs hjP
  have hWeakM :=
    S4ActualSmoothMeasuredJetsInSameWeakCovariantGraph.minus_same_measured_smooth_jet_mem_actual_original_weak_graph
      E A hA hComplex hMetric gSM gJM evM hInnerM hEvalM t jM ht hjM
  let xP : WithLp 2 (SP × JP) := WithLp.toLp 2 (qs VP s, qj VP jP)
  let xM : WithLp 2 (SM × JM) := WithLp.toLp 2 (qs VM t, qj VM jM)
  let vP : HP :=
    ⟨xP, (S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph_value VP DP evP xP).2 hWeakP⟩
  let vM : HM :=
    ⟨xM, (S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph_value VM DM evM xM).2 hWeakM⟩
  let v : V := WithLp.toLp 2 (vP, vM)
  have hFirst : (e v : H × H).1 = (w : H × H).1 := by
    apply WithLp.ofLp_injective 2
    calc
      WithLp.ofLp (e v : H × H).1 = WithLp.ofLp (i v) := congrArg WithLp.ofLp (he v)
      _ = (qs VP s, qs VM t) := hi v
      _ = WithLp.ofLp (w : H × H).1 := hw.symm
  have hSame : e v = w := first_graph_coordinate_injective D hFirst
  have hv : v = e.symm w := by
    calc
      v = e.symm (e v) := (e.symm_apply_apply v).symm
      _ = _ := congrArg e.symm hSame
  have hEnergy : ‖v‖ ^ 2 =
      ((∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) +
          (∫ p : S4, ∑ k : Fin 5, ‖DP s.1 p (X p k)‖ ^ 2 ∂μ)) +
        ((∫ p : S4, ‖t.1 p‖ ^ 2 ∂μ) +
          (∫ p : S4, ∑ k : Fin 5, ‖DM t.1 p (X p k)‖ ^ 2 ∂μ)) := by
    calc
      ‖v‖ ^ 2 = ‖vP‖ ^ 2 + ‖vM‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v
      _ = (‖qs VP s‖ ^ 2 + ‖qj VP jP‖ ^ 2) + (‖qs VM t‖ ^ 2 + ‖qj VM jM‖ ^ 2) :=
        congrArg₂ (fun a b : ℝ => a + b) (hNormHP vP) (hNormHM vM)
      _ = _ := by
        rw [hNormSP s, hNormJP jP, hNormSM t, hNormJM jM]
        simp only [hjP, hjM, DP, DM, X, μ]
  have hBound : ‖v‖ ≤ K * ‖w‖ := by
    rw [hv]
    exact (e.symm.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg w))
  calc
    _ = ‖v‖ ^ 2 := hEnergy.symm
    _ ≤ (K * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hBound 2
    _ = K ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ _

run_cmd Lean.logInfo "B515_BOTH_ACTUAL_COVARIANT_ENERGIES"

end KnotHolonomy.ProofExecution20261113.S4SameNativeDiracGraphControlsActualSmoothEnergy

run_cmd Lean.logInfo "B515_SOURCE_EOF"
