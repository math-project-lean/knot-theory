import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume

noncomputable section

open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantGraph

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
open scoped Topology
open scoped Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

universe u

private abbrev Sphere4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B248:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_15de5906dd86_B248_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B248" then
    IO.FS.withFile "B248_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

/-- The weak covariant derivative graph with the literal projected adjoint tests. -/
def roundWeakCovariantGraph :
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
      Submodule ℂ (Sec × Jet) := by
  intro V _ _ _ _ _ Sec Jet gS gJ _ _
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro D ev
  let X (p : Sphere4) (i : Fin 5) :=
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
  let c (p : Sphere4) (i : Fin 5) :=
    inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ))
  let Smooth (t : RoundL2Raw V) :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : Sphere4 => Bundle.TotalSpace.mk' TensorModel p (t.1 p))
  let Adjoint (i : Fin 5) (t a : RoundL2Raw V) :=
    ∀ p : Sphere4, a.1 p = (4 * c p i) • t.1 p - D t.1 p (X p i)
  let tests (z : Sec × Jet) :=
    ∀ (i : Fin 5) (t a : RoundL2Raw V), Smooth t → Adjoint i t a →
      inner ℂ (ev i z.2) (Quotient.mk (roundL2SectionSetoid V) t) =
        inner ℂ z.1 (Quotient.mk (roundL2SectionSetoid V) a)
  refine
    { carrier := {z | tests z}
      zero_mem' := ?_
      add_mem' := ?_
      smul_mem' := ?_ }
  · intro z w hz hw
    change tests z at hz
    change tests w at hw
    change tests (z + w)
    intro i t a ht ha
    have hz' := hz i t a ht ha
    have hw' := hw i t a ht ha
    change inner ℂ (ev i (z.2 + w.2)) (Quotient.mk (roundL2SectionSetoid V) t) =
      inner ℂ (z.1 + w.1) (Quotient.mk (roundL2SectionSetoid V) a)
    simp only [map_add, inner_add_left, hz', hw']
  · change tests (0 : Sec × Jet)
    intro i t a _ _
    simp
  · intro r z hz
    change tests z at hz
    change tests (r • z)
    intro i t a ht ha
    have hz' := hz i t a ht ha
    change inner ℂ (ev i (r • z.2)) (Quotient.mk (roundL2SectionSetoid V) t) =
      inner ℂ (r • z.1) (Quotient.mk (roundL2SectionSetoid V) a)
    simp only [map_smul, inner_smul_left, hz']

theorem roundWeakCovariantGraph_value :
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
      let S4 := S4StereographicMetric.S4;
      let X := fun (p : S4) (i : Fin 5) =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
      let c := fun (p : S4) (i : Fin 5) =>
        inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ));
      let G := roundWeakCovariantGraph V D ev;
      let Smooth := fun t : RoundL2Raw V =>
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (t.1 p));
      let Adjoint := fun (i : Fin 5) (t a : RoundL2Raw V) =>
        ∀ p : S4, a.1 p = (4 * c p i) • t.1 p - D t.1 p (X p i);
      ∀ (u : Sec) (j : Jet), (u, j) ∈ G ↔
        ∀ (i : Fin 5) (t a : RoundL2Raw V), Smooth t → Adjoint i t a →
          inner ℂ (ev i j) (Quotient.mk (roundL2SectionSetoid V) t) =
            inner ℂ u (Quotient.mk (roundL2SectionSetoid V) a) := by
  intros
  rfl

run_cmd recordBoundary "LITERAL_NATIVE_WEAK_GRAPH_DATA_AND_VALUE_END"

theorem roundWeakCovariantGraph_closed_complete_singleValued :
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
      let S4 := S4StereographicMetric.S4;
      let X := fun (p : S4) (i : Fin 5) =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
      let c := fun (p : S4) (i : Fin 5) =>
        inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ));
      let G := roundWeakCovariantGraph V D ev;
      let Smooth := fun t : RoundL2Raw V =>
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (t.1 p));
      let Adjoint := fun (i : Fin 5) (t a : RoundL2Raw V) =>
        ∀ p : S4, a.1 p = (4 * c p i) • t.1 p - D t.1 p (X p i);
      ∀ [CompleteSpace Sec] [CompleteSpace Jet],
      (∀ (i : Fin 5) (t : RoundL2Raw V), Smooth t → ∃ a : RoundL2Raw V, Adjoint i t a) →
      Dense {x : Sec | ∃ t : RoundL2Raw V, Smooth t ∧ Quotient.mk (roundL2SectionSetoid V) t = x} →
      (∀ j : Jet, ‖j‖ ^ 2 = ∑ i : Fin 5, ‖ev i j‖ ^ 2) →
      IsClosed (G : Set (Sec × Jet)) ∧ CompleteSpace G ∧
        ∀ (u : Sec) (j k : Jet), (u, j) ∈ G → (u, k) ∈ G → j = k := by
  intro V _ _ _ _ _ Sec Jet gS gJ _ _
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  dsimp only
  intro D ev _ _ hAdjointExists hDense hNorm
  let G : Submodule ℂ (Sec × Jet) := roundWeakCovariantGraph V D ev
  let X (p : Sphere4) (i : Fin 5) :=
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
  let c (p : Sphere4) (i : Fin 5) :=
    inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ))
  let Smooth (t : RoundL2Raw V) :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : Sphere4 => Bundle.TotalSpace.mk' TensorModel p (t.1 p))
  let Adjoint (i : Fin 5) (t a : RoundL2Raw V) :=
    ∀ p : Sphere4, a.1 p = (4 * c p i) • t.1 p - D t.1 p (X p i)
  let cls (t : RoundL2Raw V) : Sec := Quotient.mk (roundL2SectionSetoid V) t
  have hMember (z : Sec × Jet) : z ∈ G ↔
      ∀ (i : Fin 5) (t a : RoundL2Raw V), Smooth t → Adjoint i t a →
        inner ℂ (ev i z.2) (cls t) = inner ℂ z.1 (cls a) := by
    rcases z with ⟨s, j⟩
    exact roundWeakCovariantGraph_value V D ev s j
  have hClosed : IsClosed (G : Set (Sec × Jet)) := by
    have hIntersection : (G : Set (Sec × Jet)) =
        ⋂ (i : Fin 5), ⋂ (t : RoundL2Raw V), ⋂ (a : RoundL2Raw V),
        ⋂ (_ : Smooth t), ⋂ (_ : Adjoint i t a),
          {z : Sec × Jet | inner ℂ (ev i z.2) (cls t) = inner ℂ z.1 (cls a)} := by
      apply Set.ext
      intro z
      simpa only [SetLike.mem_coe, Set.mem_iInter, Set.mem_setOf_eq] using hMember z
    rw [hIntersection]
    refine isClosed_iInter fun i => isClosed_iInter fun t => isClosed_iInter fun a =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    have ht : Continuous (fun z : Sec × Jet => inner ℂ (ev i z.2) (cls t)) :=
      ((ev i).continuous.comp continuous_snd).inner continuous_const
    have ha : Continuous (fun z : Sec × Jet => inner ℂ z.1 (cls a)) :=
      continuous_fst.inner continuous_const
    exact isClosed_eq ht ha
  refine ⟨hClosed, hClosed.isComplete.completeSpace_coe, ?_⟩
  intro s j k hj hk
  have hjTest := (hMember (s, j)).1 hj
  have hkTest := (hMember (s, k)).1 hk
  have hEval (i : Fin 5) : ev i (j - k) = 0 := by
    let test (x : Sec) := inner ℂ (ev i (j - k)) x
    have hContinuous : Continuous test := continuous_const.inner continuous_id
    have hZero : test = fun _ : Sec => (0 : ℂ) :=
      Continuous.ext_on hDense hContinuous continuous_const (by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := hx
        obtain ⟨a, ha⟩ := hAdjointExists i t ht
        change inner ℂ (ev i (j - k)) (cls t) = 0
        rw [map_sub, inner_sub_left, hjTest i t a ht ha, hkTest i t a ht ha, sub_self])
    exact (inner_self_eq_zero (𝕜 := ℂ)).1 (congrFun hZero (ev i (j - k)))
  have hSquare : ‖j - k‖ ^ 2 = 0 := by
    rw [hNorm]
    simp only [hEval, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
  have hNormZero : ‖j - k‖ = 0 := by
    by_contra hne
    exact (pow_ne_zero 2 hne) hSquare
  exact sub_eq_zero.mp (norm_eq_zero.mp hNormZero)

run_cmd recordBoundary "ACTUAL_GRAPH_CLOSED_COMPLETE_AND_SINGLE_VALUED_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeWeakCovariantGraph
