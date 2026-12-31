import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarSlicesEnterTheirActualClosedGraph
import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualTrivialKernelAndGap

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators Matrix InnerProductSpace Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndBoundedPhysicalSlicesHaveTheSameClosedGraphGap

set_option linter.unusedVariables false in
def ExpectedWholeB2453 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let H := Lp L 2 μ
    let H₁ := Lp V 2 μ
    let W := H × Lp ℝ 2 μ
    let E := ℝ × E2
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    let liftOnAxis := fun (a : F) =>
      ∀ s : Circle,
        ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
          let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
          ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
            (∀ c x, x ∈ U → ∀ v : E, α (R c x) (R c v) = α x v) ∧
            ∀ x ∈ U, x.2 ≠ 0 →
              ∃ hx : Φ s x ∉ range K, ∀ v : E,
                let q : P := ⟨Φ s x,hx⟩
                α x v = a q
                  ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                    (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let Core := {a : F // CovariantSobolev.SmoothTensor ℝ (T a) ∧ liftOnAxis a ∧
      MemLp (readZero a) 2 μ ∧ MemLp (readJet a) 2 μ}
    let graph := fun a : Core => (WithLp.toLp 2
      (a.property.2.2.1.toLp (readZero a.val), a.property.2.2.2.toLp (readJet a.val)) :
        WithLp 2 (H × H₁))
    let X := (Submodule.span ℝ (range graph)).topologicalClosure
    let inGraph := fun a : Core => (⟨graph a,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,rfl⟩)⟩ : X)
    let value := fun (x : X) => (WithLp.ofLp x.val).1
    let jet := fun (x : X) => (WithLp.ofLp x.val).2
    let rows := fun j : V => (WithLp.toLp 2
      ((WithLp.toLp 2 (![j (1,2) - j (2,1), j (2,0) - j (0,2), j (0,1) - j (1,0)] :
        Fin 3 → ℝ) : L), -(∑ i : Fin 3, j (i,i))) : WithLp 2 (L × ℝ))
    let projectCurl := (WithLp.fstL 2 ℝ L ℝ).compLpL 2 μ
    let projectDiv := (WithLp.sndL 2 ℝ L ℝ).compLpL 2 μ
    let cut := fun j : ℕ =>
      DiagonalCutoff.nativeCutoff K (DiagonalCutoff.nativeCutoffWidth K j)
    ∃ (Q : X →L[ℝ] WithLp 2 W) (D δ : ℝ),
      0 < D ∧ 0 < δ ∧
      (∀ x : X, ∀ᵐ q ∂μ,
        (WithLp.ofLp (Q x)).1 q = (WithLp.ofLp (rows (jet x q))).1 ∧
        (WithLp.ofLp (Q x)).2 q = (WithLp.ofLp (rows (jet x q))).2) ∧
      (∀ x : X, Q x = 0 → x = 0) ∧
      (∀ x : X, ‖x‖ ≤ D * ‖Q x‖) ∧
      (∀ x : X, δ * ‖value x‖ ^ 2 ≤ ‖Q x‖ ^ 2) ∧
      ∀ a : F, CovariantSobolev.SmoothTensor ℝ (T a) →
        ∀ (h₀ : MemLp (readZero a) 2 μ) (h₁ : MemLp (readJet a) 2 μ),
          (∃ M : ℝ, ∀ q : P, ‖readZero a q‖ ≤ M) →
          let y := (WithLp.toLp 2 (h₀.toLp (readZero a), h₁.toLp (readJet a)) :
            WithLp 2 (H × H₁))
          let row := fun q => rows (readJet a q)
          ∃ (x : X) (aCut : ℕ → Core), x.val = y ∧
            (∀ j q, (aCut j).val q = cut j q • a q) ∧
            Tendsto (fun j => graph (aCut j)) atTop (𝓝 y) ∧
            (∀ᵐ q ∂μ,
              (WithLp.ofLp (Q x)).1 q = (WithLp.ofLp (row q)).1 ∧
              (WithLp.ofLp (Q x)).2 q = (WithLp.ofLp (row q)).2) ∧
            ‖Q x‖ ^ 2 = (∫ q, ‖(WithLp.ofLp (row q)).1‖ ^ 2 +
              ((WithLp.ofLp (row q)).2) ^ 2 ∂μ) ∧
            ‖y‖ ≤ D * ‖Q x‖ ∧
            δ * ‖h₀.toLp (readZero a)‖ ^ 2 ≤ (∫ q, ‖(WithLp.ofLp (row q)).1‖ ^ 2 +
              ((WithLp.ofLp (row q)).2) ^ 2 ∂μ)

open OriginalEndBoundedScalarSlicesEnterTheirActualClosedGraph
  (the_same_original_end_bounded_scalar_slices_enter_their_actual_closed_graph)
open OriginalEndClosedScalarGraphHasItsActualTrivialKernelAndGap
  (the_same_original_end_closed_scalar_graph_has_its_actual_trivial_kernel_and_gap)

/-- The same bounded physical slices inherit the actual closed graph's curl/div energy and gap. -/
theorem the_same_bounded_physical_slices_have_their_actual_closed_graph_gap : ExpectedWholeB2453 := by
  intro K n hnPos hn P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core
    graph X inGraph value jet rows projectCurl projectDiv cut
  obtain ⟨_, Q, hRows, _, hEnergy, _, _, _, _, _, _, hInjective, D, δ, hD, hδ, hNorm, hGap⟩ :=
    the_same_original_end_closed_scalar_graph_has_its_actual_trivial_kernel_and_gap K n hnPos hn
  refine ⟨Q, D, δ, hD, hδ, hRows, hInjective, hNorm, hGap, ?_⟩
  intro a ha h₀ h₁ hBound y row
  obtain ⟨x, aCut, hx, hCut, hLimit⟩ :=
    the_same_original_end_bounded_scalar_slices_enter_their_actual_closed_graph
      K n hnPos hn a ha h₀ h₁ hBound
  have hJetLp : jet x = h₁.toLp (readJet a) :=
    congrArg (fun z : WithLp 2 (H × H₁) => (WithLp.ofLp z).2) hx
  have hValueLp : value x = h₀.toLp (readZero a) :=
    congrArg (fun z : WithLp 2 (H × H₁) => (WithLp.ofLp z).1) hx
  have hJet : ∀ᵐ q ∂μ, jet x q = readJet a q := by
    rw [hJetLp]
    exact h₁.coeFn_toLp
  have hPhysicalRows : ∀ᵐ q ∂μ,
      (WithLp.ofLp (Q x)).1 q = (WithLp.ofLp (row q)).1 ∧
      (WithLp.ofLp (Q x)).2 q = (WithLp.ofLp (row q)).2 := by
    filter_upwards [hRows x, hJet] with q hRowsAt hJetAt
    have hRowAt : rows (jet x q) = row q := congrArg rows hJetAt
    exact ⟨hRowsAt.1.trans (congrArg (fun z => (WithLp.ofLp z).1) hRowAt),
      hRowsAt.2.trans (congrArg (fun z => (WithLp.ofLp z).2) hRowAt)⟩
  have hPhysicalEnergy : ‖Q x‖ ^ 2 = ∫ q, ‖(WithLp.ofLp (row q)).1‖ ^ 2 +
      ((WithLp.ofLp (row q)).2) ^ 2 ∂μ := by
    refine (hEnergy x).trans (integral_congr_ae ?_)
    filter_upwards [hPhysicalRows] with q h
    rw [h.1, h.2]
  have hxNorm : ‖x‖ = ‖y‖ :=
    congrArg (fun z : WithLp 2 (H × H₁) => ‖z‖) hx
  refine ⟨x, aCut, hx, hCut, hLimit, hPhysicalRows, hPhysicalEnergy, ?_, ?_⟩
  · rw [← hxNorm]
    exact hNorm x
  · rw [← hValueLp, ← hPhysicalEnergy]
    exact hGap x

end KnotHolonomy.ProofExecution20261113.OriginalEndBoundedPhysicalSlicesHaveTheSameClosedGraphGap
