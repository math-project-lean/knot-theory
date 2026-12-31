import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasOneActualCurlDivAndItsPositiveGap
import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactValueProjection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEndCompactValueSuppliesItsSameActualGapInput

set_option linter.unusedVariables false in
def ExpectedWholeB2414 : Prop :=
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
      ((∀ x : X, Q x = 0 → x = 0) →
        ∃ (D δ : ℝ), 0 < D ∧ 0 < δ ∧
          (∀ x : X, ‖x‖ ≤ D * ‖Q x‖) ∧
          ∀ x : X, δ * ‖value x‖ ^ 2 ≤ ‖Q x‖ ^ 2)

private theorem paired_lp_ext
    {P U V : Type*} [MeasurableSpace P] [NormedAddCommGroup U] [NormedAddCommGroup V]
    {μ : Measure P} {a b : WithLp 2 (Lp U 2 μ × Lp V 2 μ)}
    (h : ∀ᵐ q ∂μ, (WithLp.ofLp a).1 q = (WithLp.ofLp b).1 q ∧
      (WithLp.ofLp a).2 q = (WithLp.ofLp b).2 q) : a = b := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (Lp.ext (h.mono fun _ hq => hq.1)) (Lp.ext (h.mono fun _ hq => hq.2))

/-- The compact projection supplies the compactness input for the gap of the
same curl-div operator, whose kernel is read by its two physical rows. -/
theorem the_same_original_end_compact_value_supplies_its_same_actual_gap_input :
    ExpectedWholeB2414 := by
  classical
  intro K n hn hnu P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core
    graph X inGraph value jet rows projectCurl projectDiv grad
  have hCompact : IsCompactOperator value :=
    OriginalEndClosedScalarGraphHasItsActualCompactValueProjection.the_same_original_end_closed_scalar_graph_has_its_actual_compact_value_projection
      K n hn hnu
  obtain ⟨Q, hRows, hCoreRows, hEnergy, hGreen, hCoreZero, hGraphEstimate, hCurl, hGap⟩ :=
    OriginalEndClosedScalarGraphHasOneActualCurlDivAndItsPositiveGap.the_original_end_closed_scalar_graph_has_one_actual_curl_div_and_its_positive_gap
      K n hn hnu
  refine ⟨hCompact, ⟨Q, hRows, hCoreRows, hEnergy, hGreen, hCoreZero, hGraphEstimate, hCurl,
    ?_, ?_, hGap hCompact⟩⟩
  · intro x
    constructor
    · intro hx
      have hFirst : (fun q => (WithLp.ofLp (Q x)).1 q) =ᵐ[μ] (0 : P → L) := by
        rw [hx]
        exact Lp.coeFn_zero L 2 μ
      have hSecond : (fun q => (WithLp.ofLp (Q x)).2 q) =ᵐ[μ] (0 : P → ℝ) := by
        rw [hx]
        exact Lp.coeFn_zero ℝ 2 μ
      filter_upwards [hRows x, hFirst, hSecond] with q hq h₁ h₂
      exact ⟨hq.1.symm.trans h₁, hq.2.symm.trans h₂⟩
    · intro hZero
      apply paired_lp_ext
      filter_upwards [hRows x, hZero, Lp.coeFn_zero L 2 μ, Lp.coeFn_zero ℝ 2 μ] with q hq hz h₁ h₂
      exact ⟨hq.1.trans (hz.1.trans h₁.symm), hq.2.trans (hz.2.trans h₂.symm)⟩
  · intro Q' hQ'
    apply ContinuousLinearMap.ext
    intro x
    apply paired_lp_ext
    filter_upwards [hQ' x, hRows x] with q hq' hq
    exact ⟨hq'.1.trans hq.1.symm, hq'.2.trans hq.2.symm⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndCompactValueSuppliesItsSameActualGapInput
