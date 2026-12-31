import KnotHolonomy.ProofExecution20261113.S4TwistedDirac
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantGraph
import KnotHolonomy.ProofExecution20261113.S4NativeSobolevGraphHilbert
import Mathlib.LinearAlgebra.LinearPMap

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped _root_.Topology
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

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

namespace KnotHolonomy.ProofExecution20261113.S4NativeDiracOnSobolevGraph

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
open KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped MeasureTheory
open scoped ENNReal
open scoped Bundle

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B255:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3e35a641e3bb_B255_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B255" then
    IO.FS.withFile "B255_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private theorem graph_contraction {Sec Jet Out : Type u}
    [NormedAddCommGroup Sec] [NormedAddCommGroup Jet] [NormedAddCommGroup Out]
    [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet] [InnerProductSpace ℂ Out]
    (G : Submodule ℂ (Sec × Jet)) (H1 : Submodule ℂ (WithLp 2 (Sec × Jet)))
    (d : H1 →L[ℂ] Jet) (C : Jet →L[ℂ] Out)
    (hd : ∀ x : H1, d x = (WithLp.ofLp x.1).2) (hdBound : ∀ x : H1, ‖d x‖ ≤ ‖x‖)
    (hSingle : ∀ (s : Sec) (j k : Jet), (s, j) ∈ G → (s, k) ∈ G → j = k)
    (hDense : Dense {s : Sec | ∃ j : Jet, (s, j) ∈ G})
    (hBound : ∀ j : Jet, ‖C j‖ ≤ 2 * ‖j‖) :
    ∃ (F : H1 →L[ℂ] Out) (T : Sec →ₗ.[ℂ] Out),
      (∀ x : H1, F x = C (WithLp.ofLp x.1).2) ∧
      (∀ x : H1, ‖F x‖ ≤ 2 * ‖x‖) ∧
      T.domain = G.map (LinearMap.fst ℂ Sec Jet) ∧
      Dense (T.domain : Set Sec) ∧
      (∀ (s : Sec) (t : Out), (s, t) ∈ T.graph ↔ ∃ j : Jet, (s, j) ∈ G ∧ C j = t) := by
  let F := C.comp d
  let U : Sec →ₗ.[ℂ] Jet := G.toLinearPMap
  let T : Sec →ₗ.[ℂ] Out :=
    { domain := U.domain
      toFun := C.toLinearMap.comp U.toFun }
  have hVertical (x : Sec × Jet) (hx : x ∈ G) (hx₀ : x.1 = 0) : x.2 = 0 := by
    rcases x with ⟨s, j⟩
    change s = 0 at hx₀
    subst s
    exact hSingle 0 j 0 hx G.zero_mem
  have hU (w : U.domain) : (w.1, U w) ∈ G :=
    Submodule.mem_graph_toLinearPMap hVertical w
  have hDomain (s : Sec) (j : Jet) (h : (s, j) ∈ G) : s ∈ U.domain :=
    Submodule.mem_map.2 ⟨(s, j), h, rfl⟩
  refine ⟨F, T, ?_, ?_, rfl, ?_, ?_⟩
  · intro x
    change C (d x) = C (WithLp.ofLp x.1).2
    rw [hd]
  · intro x
    change ‖C (d x)‖ ≤ 2 * ‖x‖
    exact (hBound (d x)).trans (mul_le_mul_of_nonneg_left (hdBound x) (by norm_num))
  · apply hDense.mono
    rintro s ⟨j, hj⟩
    exact hDomain s j hj
  · intro s t
    rw [LinearPMap.mem_graph_iff T]
    constructor
    · rintro ⟨w, hws, hwt⟩
      have hw : (w.1, U w) ∈ G := hU w
      change w.1 = s at hws
      change C (U w) = t at hwt
      exact ⟨U w, hws ▸ hw, hwt⟩
    · rintro ⟨j, hj, ht⟩
      let w : U.domain := ⟨s, hDomain s j hj⟩
      have hw : (s, U w) ∈ G := hU w
      have hValue : U w = j := hSingle s (U w) j hw hj
      refine ⟨w, rfl, ?_⟩
      change C (U w) = t
      rw [hValue, ht]

run_cmd recordBoundary "LITERAL_DENSE_PARTIAL_GRAPH_AND_BOUND_END"

theorem native_diracPlus_same_sobolev_graph :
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
    let V := TwistedPlus E;
    let W := TwistedMinus E;
    let Sec := Quotient (roundL2SectionSetoid V);
    let Out := Quotient (roundL2SectionSetoid W);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    ∀ [gS : NormedAddCommGroup Sec] [gO : NormedAddCommGroup Out] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Out] [InnerProductSpace ℂ Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Out := gO.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ [CompleteSpace Sec] [CompleteSpace Jet],
    let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
    ∀ (ev : Fin 5 → Jet →L[ℂ] Sec) (C : Jet →L[ℂ] Out),
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    let H1 := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph V D ev;
    IsClosed (G : Set (Sec × Jet)) →
    (∀ (s : Sec) (j k : Jet), (s, j) ∈ G → (s, k) ∈ G → j = k) →
    Dense {s : Sec | ∃ j : Jet, (s, j) ∈ G} →
    (∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) →
      (∀ p : S4, j.1 p = D s.1 p) →
      (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G) →
    (∀ j : Jet, ‖C j‖ ≤ 2 * ‖j‖) →
    (∀ j : RoundJetRaw V TensorModel, ∃ t : RoundL2Raw W,
      C (Quotient.mk (roundJetSetoid V TensorModel) j) =
        Quotient.mk (roundL2SectionSetoid W) t ∧
      ∀ᵐ p ∂S4RoundVolume.roundVolume, t.1 p = S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p)) →
    ∃ (F : H1 →L[ℂ] Out) (T : Sec →ₗ.[ℂ] Out),
      (∀ x : H1, F x = C (WithLp.ofLp x.1).2) ∧
      (∀ x : H1, ‖F x‖ ≤ 2 * ‖x‖) ∧
      T.domain = G.map (LinearMap.fst ℂ Sec Jet) ∧
      Dense (T.domain : Set Sec) ∧
      (∀ (s : Sec) (t : Out), (s, t) ∈ T.graph ↔ ∃ j : Jet, (s, j) ∈ G ∧ C j = t) ∧
      (∀ (σ : (p : S4) → V p),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
        ∃ (s : RoundL2Raw V) (t : RoundL2Raw W),
          (∀ p : S4, s.1 p = σ p) ∧
          (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundL2SectionSetoid W) t) ∈ T.graph ∧
          ∀ᵐ p ∂S4RoundVolume.roundVolume, t.1 p = S4TwistedDirac.diracPlus E A σ p) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC V W Sec Out Jet gS gO gJ _ _ _
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Out := gO.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  dsimp only
  intro _ _ ev C hClosed hSingle hDense hSmoothPair hBound hContract
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let G : Submodule ℂ (Sec × Jet) := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev
  let H1 : Submodule ℂ (WithLp 2 (Sec × Jet)) :=
    S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph V D ev
  obtain ⟨_, _, _, d, _, hd, _, _, hdBounds, _⟩ :=
    S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph_complete_norm_projections
      V D ev hClosed hSingle hDense
  obtain ⟨F, T, hF, hFN, hDom, hDomDense, hGraph⟩ :=
    graph_contraction G H1 d C hd (fun x => (hdBounds x).2) hSingle hDense hBound
  refine ⟨F, T, hF, hFN, hDom, hDomDense, hGraph, ?_⟩
  intro σ hσ
  obtain ⟨s, j, hS, hJ⟩ :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hC).1 σ hσ
  have hSvalue : s.1 = σ := funext hS
  have hSSmooth : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) := by
    rw [hSvalue]
    exact hσ
  have hJvalue (p : S4) : j.1 p = D s.1 p := by
    rw [hSvalue]
    exact hJ p
  have hMember : (Quotient.mk (roundL2SectionSetoid V) s,
      Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G :=
    hSmoothPair s j hSSmooth hJvalue
  obtain ⟨t, hTvalue, hTAe⟩ := hContract j
  refine ⟨s, t, hS, ?_, ?_⟩
  · exact (hGraph _ _).2 ⟨Quotient.mk (roundJetSetoid V TensorModel) j, hMember, hTvalue⟩
  · filter_upwards [hTAe] with p hp
    calc
      t.1 p = S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p) := hp
      _ = S4TwistedDiracContraction.cliffordContractPlus E p (D σ p) :=
        congrArg (S4TwistedDiracContraction.cliffordContractPlus E p) (hJ p)
      _ = S4TwistedDirac.diracPlus E A σ p :=
        (congrFun (congrFun (S4TwistedDirac.dirac_data_values.1 E A) σ) p).symm

run_cmd recordBoundary "ACTUAL_SMOOTH_DIRAC_1_END"

theorem native_diracMinus_same_sobolev_graph :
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
    let V := TwistedMinus E;
    let W := TwistedPlus E;
    let Sec := Quotient (roundL2SectionSetoid V);
    let Out := Quotient (roundL2SectionSetoid W);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    ∀ [gS : NormedAddCommGroup Sec] [gO : NormedAddCommGroup Out] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Out] [InnerProductSpace ℂ Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Out := gO.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ [CompleteSpace Sec] [CompleteSpace Jet],
    let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
    ∀ (ev : Fin 5 → Jet →L[ℂ] Sec) (C : Jet →L[ℂ] Out),
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    let H1 := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph V D ev;
    IsClosed (G : Set (Sec × Jet)) →
    (∀ (s : Sec) (j k : Jet), (s, j) ∈ G → (s, k) ∈ G → j = k) →
    Dense {s : Sec | ∃ j : Jet, (s, j) ∈ G} →
    (∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) →
      (∀ p : S4, j.1 p = D s.1 p) →
      (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G) →
    (∀ j : Jet, ‖C j‖ ≤ 2 * ‖j‖) →
    (∀ j : RoundJetRaw V TensorModel, ∃ t : RoundL2Raw W,
      C (Quotient.mk (roundJetSetoid V TensorModel) j) =
        Quotient.mk (roundL2SectionSetoid W) t ∧
      ∀ᵐ p ∂S4RoundVolume.roundVolume, t.1 p = S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p)) →
    ∃ (F : H1 →L[ℂ] Out) (T : Sec →ₗ.[ℂ] Out),
      (∀ x : H1, F x = C (WithLp.ofLp x.1).2) ∧
      (∀ x : H1, ‖F x‖ ≤ 2 * ‖x‖) ∧
      T.domain = G.map (LinearMap.fst ℂ Sec Jet) ∧
      Dense (T.domain : Set Sec) ∧
      (∀ (s : Sec) (t : Out), (s, t) ∈ T.graph ↔ ∃ j : Jet, (s, j) ∈ G ∧ C j = t) ∧
      (∀ (σ : (p : S4) → V p),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
        ∃ (s : RoundL2Raw V) (t : RoundL2Raw W),
          (∀ p : S4, s.1 p = σ p) ∧
          (Quotient.mk (roundL2SectionSetoid V) s, Quotient.mk (roundL2SectionSetoid W) t) ∈ T.graph ∧
          ∀ᵐ p ∂S4RoundVolume.roundVolume, t.1 p = S4TwistedDirac.diracMinus E A σ p) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC V W Sec Out Jet gS gO gJ _ _ _
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Out := gO.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  dsimp only
  intro _ _ ev C hClosed hSingle hDense hSmoothPair hBound hContract
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let G : Submodule ℂ (Sec × Jet) := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev
  let H1 : Submodule ℂ (WithLp 2 (Sec × Jet)) :=
    S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph V D ev
  obtain ⟨_, _, _, d, _, hd, _, _, hdBounds, _⟩ :=
    S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph_complete_norm_projections
      V D ev hClosed hSingle hDense
  obtain ⟨F, T, hF, hFN, hDom, hDomDense, hGraph⟩ :=
    graph_contraction G H1 d C hd (fun x => (hdBounds x).2) hSingle hDense hBound
  refine ⟨F, T, hF, hFN, hDom, hDomDense, hGraph, ?_⟩
  intro σ hσ
  obtain ⟨s, j, hS, hJ⟩ :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hC).2 σ hσ
  have hSvalue : s.1 = σ := funext hS
  have hSSmooth : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) := by
    rw [hSvalue]
    exact hσ
  have hJvalue (p : S4) : j.1 p = D s.1 p := by
    rw [hSvalue]
    exact hJ p
  have hMember : (Quotient.mk (roundL2SectionSetoid V) s,
      Quotient.mk (roundJetSetoid V TensorModel) j) ∈ G :=
    hSmoothPair s j hSSmooth hJvalue
  obtain ⟨t, hTvalue, hTAe⟩ := hContract j
  refine ⟨s, t, hS, ?_, ?_⟩
  · exact (hGraph _ _).2 ⟨Quotient.mk (roundJetSetoid V TensorModel) j, hMember, hTvalue⟩
  · filter_upwards [hTAe] with p hp
    calc
      t.1 p = S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p) := hp
      _ = S4TwistedDiracContraction.cliffordContractMinus E p (D σ p) :=
        congrArg (S4TwistedDiracContraction.cliffordContractMinus E p) (hJ p)
      _ = S4TwistedDirac.diracMinus E A σ p :=
        (congrFun (congrFun (S4TwistedDirac.dirac_data_values.2 E A) σ) p).symm

run_cmd recordBoundary "ACTUAL_SMOOTH_DIRAC_2_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeDiracOnSobolevGraph
