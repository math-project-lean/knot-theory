import KnotHolonomy.ProofExecution20261113.OriginalEndCompactValueSuppliesItsSameActualGapInput
import KnotHolonomy.ProofExecution20261113.OriginalEndClosedKernelHasItsActualGlobalWeakPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalEndGlobalWeakPrimitiveHasItsActualCompactTests
import KnotHolonomy.ProofExecution20261113.OriginalEndWeakCoclosedValuesVanishByTheirActualCompactTests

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualTrivialKernelAndGap

set_option linter.unusedVariables false in
def ExpectedWholeB2451 : Prop :=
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
    let grad := fun (f : P → ℝ) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q (e q i)) : L)
    IsCompactOperator value ∧
    ∃ Q : X →L[ℝ] WithLp 2 W,
      (∀ x : X, ∀ᵐ q ∂μ,
        (WithLp.ofLp (Q x)).1 q = (WithLp.ofLp (rows (jet x q))).1 ∧
        (WithLp.ofLp (Q x)).2 q = (WithLp.ofLp (rows (jet x q))).2) ∧
      (∀ a : Core,
        let row := fun q => rows (readJet a.val q)
        ∃ hRow : MemLp row 2 μ,
          (WithLp.ofLp (Q (inGraph a))).1 = projectCurl (hRow.toLp row) ∧
          (WithLp.ofLp (Q (inGraph a))).2 = projectDiv (hRow.toLp row) ∧
          ‖Q (inGraph a)‖ = Real.sqrt (∫ q, ‖row q‖ ^ 2 ∂μ)) ∧
      (∀ x : X, ‖Q x‖ ^ 2 = ∫ q, ‖(WithLp.ofLp (Q x)).1 q‖ ^ 2 +
        ((WithLp.ofLp (Q x)).2 q) ^ 2 ∂μ) ∧
      (∀ (f : P → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
        MemLp (grad f) 2 μ →
        let δ := fun (x : X) => (WithLp.ofLp (Q x)).2
        MemLp f 2 μ ∧
        ∀ x : X,
          Integrable (fun q => ⟪value x q, grad f q⟫_ℝ) μ ∧
          Integrable (fun q => f q * δ x q) μ ∧
          (∫ q, ⟪value x q, grad f q⟫_ℝ ∂μ) = (∫ q, f q * δ x q ∂μ)) ∧
      (∀ (_p₀ : S3) (a : Core), Q (inGraph a) = 0 → (∀ q : P, a.val q = 0) ∧ inGraph a = 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x : X, ‖jet x‖ ≤ C * (‖Q x‖ + ‖value x‖)) ∧
      (∀ b : F, CovariantSobolev.SmoothTensor ℝ (T b) →
        (∀ i : Fin 3, HasCompactSupport (fun q : P => b q (e q i))) →
        let curlQ := fun x : X => (WithLp.ofLp (Q x)).1
        let readCurl := fun q : P => (WithLp.ofLp (rows (readJet b q))).1
        MemLp (readZero b) 2 μ ∧ MemLp readCurl 2 μ ∧
        (∀ x : X,
          Integrable (fun q => ⟪value x q, readCurl q⟫_ℝ) μ ∧
          Integrable (fun q => ⟪curlQ x q, readZero b q⟫_ℝ) μ ∧
          (∫ q, ⟪value x q, readCurl q⟫_ℝ ∂μ) = (∫ q, ⟪curlQ x q, readZero b q⟫_ℝ ∂μ)) ∧
        ∀ x : X, Q x = 0 → (∫ q, ⟪value x q, readCurl q⟫_ℝ ∂μ) = 0) ∧
      (∀ x : X, Q x = 0 ↔
        (∀ᵐ q ∂μ, (WithLp.ofLp (rows (jet x q))).1 = 0 ∧
          (WithLp.ofLp (rows (jet x q))).2 = 0)) ∧
      (∀ Q' : X →L[ℝ] WithLp 2 W,
        (∀ x : X, ∀ᵐ q ∂μ,
          (WithLp.ofLp (Q' x)).1 q = (WithLp.ofLp (rows (jet x q))).1 ∧
          (WithLp.ofLp (Q' x)).2 q = (WithLp.ofLp (rows (jet x q))).2) → Q' = Q) ∧
      (∀ x : X, Q x = 0 → x = 0) ∧
      ∃ (D δ : ℝ), 0 < D ∧ 0 < δ ∧
        (∀ x : X, ‖x‖ ≤ D * ‖Q x‖) ∧
        ∀ x : X, δ * ‖value x‖ ^ 2 ≤ ‖Q x‖ ^ 2

open KnotHolonomy.Family.KnotComplement
open SingularAnalysis SphereIntegration DiagonalCutoff ReferenceConnection
open OriginalEndCompactValueSuppliesItsSameActualGapInput
open OriginalEndClosedKernelHasItsActualGlobalWeakPrimitive
open OriginalEndGlobalWeakPrimitiveHasItsActualCompactTests
open OriginalEndWeakCoclosedValuesVanishByTheirActualCompactTests

/-- The original compact physical graph has trivial kernel and a positive gap for its same curl/div operator. -/
theorem the_same_original_end_closed_scalar_graph_has_its_actual_trivial_kernel_and_gap :
    ExpectedWholeB2451 := by
  classical
  intro K n hnPos hn P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core
    graph X inGraph value jet rows projectCurl projectDiv grad
  obtain ⟨hCompact, Q, hRows, hCore, hEnergy, hGreen, hCoreZero, hEstimate, hCurl,
    hKernel, hUnique, hGap⟩ :=
    the_same_original_end_compact_value_supplies_its_same_actual_gap_input K n hnPos hn
  have hEstimateCopy := hEstimate
  obtain ⟨C, _, hBound⟩ := hEstimateCopy
  have hInjective (x : X) (hx : Q x = 0) : x = 0 := by
    let curl (v : V) := (![v (1,2) - v (2,1), v (2,0) - v (0,2), v (0,1) - v (1,0)] :
      Fin 3 → ℝ)
    let div (v : V) := -(∑ i : Fin 3, v (i,i))
    have hActualKernel : ∀ᵐ p ∂μ, (∀ i : Fin 3, curl (jet x p) i = 0) ∧ div (jet x p) = 0 := by
      filter_upwards [(hKernel x).1 hx] with p hp
      refine ⟨?_,hp.2⟩
      intro i
      have hCoordinate := congrArg (fun v : L => v i) hp.1
      exact hCoordinate
    obtain ⟨f, _, hLocal⟩ :=
      the_same_original_end_closed_kernel_has_its_actual_global_weak_primitive
        K n hnPos hn x hActualKernel (innerRadius K) (innerRadius_pos K) le_rfl (K (1 : Circle))
    have hTrials :=
      the_original_end_global_weak_primitive_has_its_actual_compact_tests
        K n hnPos hn (value x) f hLocal
    have hδ : (WithLp.ofLp (Q x)).2 = (0 : Lp ℝ 2 μ) := by
      have h := congrArg (fun q : WithLp 2 W => (WithLp.ofLp q).2) hx
      exact h
    have hCoclosed (φ : P → ℝ) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ φ)
        (hK : HasCompactSupport φ) (hLp : MemLp (grad φ) 2 μ) :
        (∫ q, ⟪value x q, grad φ q⟫_ℝ ∂μ) = 0 := by
      have h : (∫ q, ⟪value x q, grad φ q⟫_ℝ ∂μ) =
          ∫ q, φ q * (WithLp.ofLp (Q x)).2 q ∂μ :=
        ((hGreen φ hφ hK hLp).2 x).2.2
      rw [hδ] at h
      refine h.trans ?_
      calc
        (∫ q, φ q * ((0 : Lp ℝ 2 μ) : P → ℝ) q ∂μ) = ∫ _ : P, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_zero ℝ 2 μ] with q hq
          change ((0 : Lp ℝ 2 μ) : P → ℝ) q = (0 : ℝ) at hq
          rw [hq, mul_zero]
        _ = 0 := integral_zero _ _
    have hValue : value x = 0 :=
      (the_original_end_weak_coclosed_values_vanish_by_their_actual_compact_tests
        K n hnPos (value x) f hCoclosed hTrials).1
    have hJetNorm : ‖jet x‖ ≤ 0 := by
      have h : ‖jet x‖ ≤ C * (‖Q x‖ + ‖value x‖) := hBound x
      simpa only [hx, hValue, norm_zero, add_zero, mul_zero] using h
    have hJet : jet x = 0 := norm_eq_zero.mp (le_antisymm hJetNorm (norm_nonneg _))
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact hValue
    · exact hJet
  exact ⟨hCompact, Q, hRows, hCore, hEnergy, hGreen, hCoreZero, hEstimate, hCurl,
    hKernel, hUnique, hInjective, hGap hInjective⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualTrivialKernelAndGap
