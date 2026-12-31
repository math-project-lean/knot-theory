import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarGraphHasItsActualCompactGreenIdentity
import KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalEndFiniteCoverGivesItsActualScalarJetGraphEstimate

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualContinuousCurlDiv


def ExpectedWholeB2391 : Prop :=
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
      ∃ C : ℝ, 0 < C ∧ ∀ x : X, ‖jet x‖ ≤ C * (‖Q x‖ + ‖value x‖)

open OriginalEndScalarOneFormGraphHasItsActualLinearCore
  (the_original_end_scalar_one_form_graph_has_its_actual_linear_core)
open OriginalEndScalarGraphHasItsActualCompactGreenIdentity
  (the_same_original_end_scalar_graph_has_its_actual_compact_green_identity)
open OriginalEndFiniteCoverGivesItsActualScalarJetGraphEstimate
  (the_same_original_end_finite_cover_gives_its_actual_scalar_jet_graph_estimate)
open private rows rowsCLM rowsCLM_eq from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows
open private toLp_sq_norm_integral from
  KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet

private abbrev L3 := EuclideanSpace ℝ (Fin 3)
private abbrev V3 := EuclideanSpace ℝ (Fin 3 × Fin 3)

private def curlCLM : V3 →L[ℝ] L3 := (WithLp.fstL 2 ℝ L3 ℝ).comp rowsCLM
private def divCLM : V3 →L[ℝ] ℝ := (WithLp.sndL 2 ℝ L3 ℝ).comp rowsCLM

private def integratedRows {P : Type*} [MeasurableSpace P] (μ : Measure P) :
    Lp V3 2 μ →L[ℝ] WithLp 2 (Lp L3 2 μ × Lp ℝ 2 μ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((curlCLM.compLpL 2 μ).prod (divCLM.compLpL 2 μ))

private theorem integratedRows_ae {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (v : Lp V3 2 μ) : ∀ᵐ q ∂μ,
      (WithLp.ofLp (integratedRows μ v)).1 q = (WithLp.ofLp (rows (v q))).1 ∧
      (WithLp.ofLp (integratedRows μ v)).2 q = (WithLp.ofLp (rows (v q))).2 := by
  filter_upwards [curlCLM.coeFn_compLpL v, divCLM.coeFn_compLpL v] with q hCurl hDiv
  constructor
  · change (curlCLM.compLpL 2 μ v) q = (WithLp.ofLp (rows (v q))).1
    rw [hCurl]
    change (WithLp.ofLp (rowsCLM (v q))).1 = _
    rw [rowsCLM_eq]
  · change (divCLM.compLpL 2 μ v) q = (WithLp.ofLp (rows (v q))).2
    rw [hDiv]
    change (WithLp.ofLp (rowsCLM (v q))).2 = _
    rw [rowsCLM_eq]

private theorem norm_toLp_eq_sqrt {P Z : Type*} [MeasurableSpace P] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {μ : Measure P} {f : P → Z} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ q, ‖f q‖ ^ 2 ∂μ) := by
  rw [← toLp_sq_norm_integral hf, Real.sqrt_sq (norm_nonneg _)]

private theorem integratedRows_toLp {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {f : P → V3} (hf : MemLp f 2 μ) :
    let row := fun q => rows (f q)
    ∃ hRow : MemLp row 2 μ,
      (WithLp.ofLp (integratedRows μ (hf.toLp f))).1 =
        (WithLp.fstL 2 ℝ L3 ℝ).compLpL 2 μ (hRow.toLp row) ∧
      (WithLp.ofLp (integratedRows μ (hf.toLp f))).2 =
        (WithLp.sndL 2 ℝ L3 ℝ).compLpL 2 μ (hRow.toLp row) ∧
      ‖integratedRows μ (hf.toLp f)‖ = Real.sqrt (∫ q, ‖row q‖ ^ 2 ∂μ) := by
  intro row
  let fst := WithLp.fstL 2 ℝ L3 ℝ
  let snd := WithLp.sndL 2 ℝ L3 ℝ
  let first := fun q => fst (row q)
  let second := fun q => snd (row q)
  let out := integratedRows μ (hf.toLp f)
  let outCurl := (WithLp.ofLp out).1
  let outDiv := (WithLp.ofLp out).2
  have hRow : MemLp row 2 μ :=
    (rowsCLM.comp_memLp' hf).ae_eq (Eventually.of_forall fun q => rowsCLM_eq (f q))
  have hFirst : MemLp first 2 μ := fst.comp_memLp' hRow
  have hSecond : MemLp second 2 μ := snd.comp_memLp' hRow
  have hOut : ∀ᵐ q ∂μ, outCurl q = first q ∧ outDiv q = second q := by
    filter_upwards [integratedRows_ae (hf.toLp f), hf.coeFn_toLp] with q hq hval
    change outCurl q = (WithLp.ofLp (rows (hf.toLp f q))).1 ∧
      outDiv q = (WithLp.ofLp (rows (hf.toLp f q))).2 at hq
    rw [hval] at hq
    exact hq
  have hCurlEq : outCurl = hFirst.toLp first := by
    apply Lp.ext
    filter_upwards [hOut, hFirst.coeFn_toLp] with q hq hq'
    exact hq.1.trans hq'.symm
  have hDivEq : outDiv = hSecond.toLp second := by
    apply Lp.ext
    filter_upwards [hOut, hSecond.coeFn_toLp] with q hq hq'
    exact hq.2.trans hq'.symm
  have hCurlOld : outCurl = fst.compLpL 2 μ (hRow.toLp row) := by
    apply Lp.ext
    filter_upwards [hOut, fst.coeFn_compLpL (hRow.toLp row), hRow.coeFn_toLp] with q hq hF hq'
    exact hq.1.trans (hF.trans (congrArg fst hq')).symm
  have hDivOld : outDiv = snd.compLpL 2 μ (hRow.toLp row) := by
    apply Lp.ext
    filter_upwards [hOut, snd.coeFn_compLpL (hRow.toLp row), hRow.coeFn_toLp] with q hq hD hq'
    exact hq.2.trans (hD.trans (congrArg snd hq')).symm
  have hSquare : ‖out‖ ^ 2 = ∫ q, ‖row q‖ ^ 2 ∂μ := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖outCurl‖ ^ 2 + ‖outDiv‖ ^ 2 = _
    rw [hCurlEq, hDivEq, toLp_sq_norm_integral hFirst, toLp_sq_norm_integral hSecond,
      ← integral_add ((memLp_two_iff_integrable_sq_norm hFirst.aestronglyMeasurable).mp hFirst)
        ((memLp_two_iff_integrable_sq_norm hSecond.aestronglyMeasurable).mp hSecond)]
    apply integral_congr_ae
    filter_upwards with q
    exact (WithLp.prod_norm_sq_eq_of_L2 (row q)).symm
  refine ⟨hRow, hCurlOld, hDivOld, ?_⟩
  change ‖out‖ = Real.sqrt (∫ q, ‖row q‖ ^ 2 ∂μ)
  rw [← hSquare, Real.sqrt_sq (norm_nonneg _)]

/-- The original measured curl and divergence extend to the same closed scalar graph and
control its physical first jet together with its zeroth row. -/
theorem the_original_end_closed_scalar_graph_has_its_actual_continuous_curl_div :
    ExpectedWholeB2391 := by
  intro K n hn hnu P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core
    graph X inGraph value jet rows projectCurl projectDiv grad
  let jetProjection : X →L[ℝ] H₁ := (WithLp.sndL 2 ℝ H H₁).comp X.subtypeL
  let measuredRows : X →L[ℝ] WithLp 2 W := (integratedRows μ).comp jetProjection
  obtain ⟨Q, hOriginalRows, _, hEnergy, _, hGreen, hKernel⟩ :=
    the_same_original_end_scalar_graph_has_its_actual_compact_green_identity K n hn hnu
  have hSameRows (x : X) : Q x = measuredRows x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [hOriginalRows x, integratedRows_ae (jet x)] with q hOriginal hMeasured
      change (WithLp.ofLp (Q x)).1 q = (WithLp.ofLp (integratedRows μ (jet x))).1 q
      rw [hMeasured.1]
      apply WithLp.ofLp_injective 2
      funext i
      exact hOriginal.1 i
    · apply Lp.ext
      filter_upwards [hOriginalRows x, integratedRows_ae (jet x)] with q hOriginal hMeasured
      exact hOriginal.2.trans hMeasured.2.symm
  have hQCore (a : Core) :
      let row := fun q => rows (readJet a.val q)
      ∃ hRow : MemLp row 2 μ,
        (WithLp.ofLp (Q (inGraph a))).1 = projectCurl (hRow.toLp row) ∧
        (WithLp.ofLp (Q (inGraph a))).2 = projectDiv (hRow.toLp row) ∧
        ‖Q (inGraph a)‖ = Real.sqrt (∫ q, ‖row q‖ ^ 2 ∂μ) := by
    rw [hSameRows (inGraph a)]
    exact integratedRows_toLp a.property.2.2.2
  refine ⟨Q, ?_, hQCore, hEnergy, hGreen, hKernel, ?_⟩
  · intro x
    rw [hSameRows x]
    exact integratedRows_ae (jet x)
  · obtain ⟨C, hC, hFinite⟩ :=
      the_same_original_end_finite_cover_gives_its_actual_scalar_jet_graph_estimate K n hn hnu
    obtain ⟨_, _, _, _, _, _, hClose⟩ :=
      the_original_end_scalar_one_form_graph_has_its_actual_linear_core K n hn hnu
    refine ⟨C, hC, hClose Q C ?_⟩
    intro a
    have hJet :
        ‖jet (inGraph a)‖ = Real.sqrt (∫ q, ‖readJet a.val q‖ ^ 2 ∂μ) :=
      norm_toLp_eq_sqrt a.property.2.2.2
    have hValue :
        ‖value (inGraph a)‖ = Real.sqrt (∫ q, ‖readZero a.val q‖ ^ 2 ∂μ) :=
      norm_toLp_eq_sqrt a.property.2.2.1
    obtain ⟨_, _, _, hQNorm⟩ := hQCore a
    rw [hJet, hQNorm, hValue]
    exact (hFinite a).2

end KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualContinuousCurlDiv
