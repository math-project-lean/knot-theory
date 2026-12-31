import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantGraph
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped _root_.Topology
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.S4NativeSobolevGraphHilbert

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

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B253:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dc5ed14dfae3_B253_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B253" then
    IO.FS.withFile "B253_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

def roundWeakCovariantHilbertGraph :
  ∀ (V : S4StereographicMetric.S4 → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V],
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (D : CovariantDerivative (𝓡 4) TensorModel V)
      (ev : Fin 5 → Jet →L[ℂ] Sec),
    Submodule ℂ (WithLp 2 (Sec × Jet)) := by
  intro V _ _ _ _ _ Sec Jet gS gJ _ _
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro D ev
  exact (S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev).comap
    (WithLp.linearEquiv 2 ℂ (Sec × Jet)).toLinearMap

theorem roundWeakCovariantHilbertGraph_value :
  ∀ (V : S4StereographicMetric.S4 → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V],
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (D : CovariantDerivative (𝓡 4) TensorModel V)
      (ev : Fin 5 → Jet →L[ℂ] Sec),
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    let H1 := roundWeakCovariantHilbertGraph V D ev;
    ∀ x : WithLp 2 (Sec × Jet), x ∈ H1 ↔ WithLp.ofLp x ∈ G := by
  intros
  rfl

run_cmd recordBoundary "LITERAL_WITHLP_GRAPH_AND_VALUE_END"


private theorem closed_graph_hilbert_structure {Sec Jet : Type u}
    [NormedAddCommGroup Sec] [NormedAddCommGroup Jet]
    [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet]
    [CompleteSpace Sec] [CompleteSpace Jet]
    (G : Submodule ℂ (Sec × Jet))
    (hClosed : IsClosed (G : Set (Sec × Jet)))
    (hSingle : ∀ (u : Sec) (j k : Jet), (u, j) ∈ G → (u, k) ∈ G → j = k)
    (hDense : Dense {u : Sec | ∃ j : Jet, (u, j) ∈ G}) :
    let H1 := G.comap (WithLp.linearEquiv 2 ℂ (Sec × Jet)).toLinearMap;
    IsClosed (H1 : Set (WithLp 2 (Sec × Jet))) ∧ CompleteSpace H1 ∧
    ∃ («section» : H1 →L[ℂ] Sec) (derivative : H1 →L[ℂ] Jet),
      (∀ x : H1, «section» x = (WithLp.ofLp x.1).1) ∧
      (∀ x : H1, derivative x = (WithLp.ofLp x.1).2) ∧
      Function.Injective «section» ∧ DenseRange «section» ∧
      (∀ x : H1, ‖«section» x‖ ≤ ‖x‖ ∧ ‖derivative x‖ ≤ ‖x‖) ∧
      (∀ x : H1, ‖x‖ ^ 2 = ‖«section» x‖ ^ 2 + ‖derivative x‖ ^ 2) ∧
      (∀ x y : H1, inner ℂ x y = inner ℂ («section» x) («section» y) +
        inner ℂ (derivative x) (derivative y)) ∧
      (∀ u : Sec, ∀ j : Jet, (u, j) ∈ G ↔
        ∃ x : H1, «section» x = u ∧ derivative x = j) := by
  let H1 := G.comap (WithLp.linearEquiv 2 ℂ (Sec × Jet)).toLinearMap
  have hMember (x : WithLp 2 (Sec × Jet)) : x ∈ H1 ↔ WithLp.ofLp x ∈ G := Iff.rfl
  have hHClosed : IsClosed (H1 : Set (WithLp 2 (Sec × Jet))) := by
    have hOfLp : Continuous (@WithLp.ofLp 2 (Sec × Jet)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ Sec Jet).continuous
    change IsClosed (WithLp.ofLp ⁻¹' (G : Set (Sec × Jet)))
    exact hClosed.preimage hOfLp
  have hHComplete : CompleteSpace H1 := hHClosed.isComplete.completeSpace_coe
  let sectionMap : H1 →L[ℂ] Sec := (WithLp.fstL 2 ℂ Sec Jet).domRestrict H1
  let derivativeMap : H1 →L[ℂ] Jet := (WithLp.sndL 2 ℂ Sec Jet).domRestrict H1
  have hSection (x : H1) : sectionMap x = (WithLp.ofLp x.1).1 := rfl
  have hDerivative (x : H1) : derivativeMap x = (WithLp.ofLp x.1).2 := rfl
  have hRep (u : Sec) (j : Jet) : (u, j) ∈ G ↔
      ∃ x : H1, sectionMap x = u ∧ derivativeMap x = j := by
    constructor
    · intro hu
      let x : H1 := ⟨WithLp.toLp 2 (u, j), hu⟩
      exact ⟨x, rfl, rfl⟩
    · rintro ⟨x, hxS, hxJ⟩
      have hx : WithLp.ofLp x.1 ∈ G := (hMember x.1).1 x.2
      have hPair : WithLp.ofLp x.1 = (u, j) := Prod.ext hxS hxJ
      exact hPair ▸ hx
  have hInjective : Function.Injective sectionMap := by
    intro x y hxy
    have hFirst : (WithLp.ofLp x.1).1 = (WithLp.ofLp y.1).1 := hxy
    have hx : WithLp.ofLp x.1 ∈ G := (hMember x.1).1 x.2
    have hy : WithLp.ofLp y.1 ∈ G := (hMember y.1).1 y.2
    have hMatch : ((WithLp.ofLp x.1).1, (WithLp.ofLp y.1).2) ∈ G := by
      rw [hFirst]
      exact hy
    have hSecond : (WithLp.ofLp x.1).2 = (WithLp.ofLp y.1).2 :=
      hSingle _ _ _ hx hMatch
    apply Subtype.ext
    exact WithLp.ofLp_injective 2 (Prod.ext hFirst hSecond)
  have hDenseSection : DenseRange sectionMap := by
    change Dense (Set.range sectionMap)
    apply hDense.mono
    rintro u ⟨j, hu⟩
    obtain ⟨x, hx, _⟩ := (hRep u j).1 hu
    exact ⟨x, hx⟩
  refine ⟨hHClosed, hHComplete, sectionMap, derivativeMap, hSection, hDerivative,
    hInjective, hDenseSection, ?_, ?_, ?_, hRep⟩
  · intro x
    exact ⟨WithLp.norm_fst_le (α := Sec) x.1, WithLp.norm_snd_le (α := Sec) x.1⟩
  · intro x
    exact WithLp.prod_norm_sq_eq_of_L2 x.1
  · intro x y
    exact WithLp.prod_inner_apply (𝕜 := ℂ) x.1 y.1

run_cmd recordBoundary "HILBERT_PRODUCT_PROJECTIONS_AND_COMPLETENESS_END"

theorem roundWeakCovariantHilbertGraph_complete_norm_projections :
  ∀ (V : S4StereographicMetric.S4 → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V],
    let Sec := Quotient (roundL2SectionSetoid V);
    let Jet := Quotient (roundJetSetoid V TensorModel);
    ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
      [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
    letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (D : CovariantDerivative (𝓡 4) TensorModel V)
      (ev : Fin 5 → Jet →L[ℂ] Sec),
    let G := S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev;
    let H1 := roundWeakCovariantHilbertGraph V D ev;
    ∀ [CompleteSpace Sec] [CompleteSpace Jet],
    IsClosed (G : Set (Sec × Jet)) →
    (∀ (u : Sec) (j k : Jet), (u, j) ∈ G → (u, k) ∈ G → j = k) →
    Dense {u : Sec | ∃ j : Jet, (u, j) ∈ G} →
    IsClosed (H1 : Set (WithLp 2 (Sec × Jet))) ∧ CompleteSpace H1 ∧
    ∃ («section» : H1 →L[ℂ] Sec) (derivative : H1 →L[ℂ] Jet),
      (∀ x : H1, «section» x = (WithLp.ofLp x.1).1) ∧
      (∀ x : H1, derivative x = (WithLp.ofLp x.1).2) ∧
      Function.Injective «section» ∧ DenseRange «section» ∧
      (∀ x : H1, ‖«section» x‖ ≤ ‖x‖ ∧ ‖derivative x‖ ≤ ‖x‖) ∧
      (∀ x : H1, ‖x‖ ^ 2 = ‖«section» x‖ ^ 2 + ‖derivative x‖ ^ 2) ∧
      (∀ x y : H1, inner ℂ x y = inner ℂ («section» x) («section» y) +
        inner ℂ (derivative x) (derivative y)) ∧
      (∀ u : Sec, ∀ j : Jet, (u, j) ∈ G ↔
        ∃ x : H1, «section» x = u ∧ derivative x = j) := by
  intro V _ _ _ _ _ Sec Jet gS gJ _ _
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  dsimp only
  intro D ev _ _ hClosed hSingle hDense
  exact closed_graph_hilbert_structure
    (S4NativeWeakCovariantGraph.roundWeakCovariantGraph V D ev) hClosed hSingle hDense

run_cmd recordBoundary "EXACT_NATIVE_QUOTIENT_HILBERT_GRAPH_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeSobolevGraphHilbert
