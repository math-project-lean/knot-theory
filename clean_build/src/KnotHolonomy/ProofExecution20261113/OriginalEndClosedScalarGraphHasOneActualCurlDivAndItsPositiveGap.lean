import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualContinuousCurlDiv
import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactCurlGreen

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasOneActualCurlDivAndItsPositiveGap

set_option linter.unusedVariables false in
def ExpectedWholeB2400 : Prop :=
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
      (IsCompactOperator value → (∀ x : X, Q x = 0 → x = 0) →
        ∃ (D δ : ℝ), 0 < D ∧ 0 < δ ∧
          (∀ x : X, ‖x‖ ≤ D * ‖Q x‖) ∧
          ∀ x : X, δ * ‖value x‖ ^ 2 ≤ ‖Q x‖ ^ 2)

private theorem coercive_of_compact_value
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Q : X →L[ℝ] Y) (value : X →L[ℝ] Z) (hCompact : IsCompactOperator value)
    (hZero : ∀ x : X, Q x = 0 → x = 0) (M : ℝ) (hM : 0 < M)
    (hEstimate : ∀ x : X, ‖x‖ ≤ M * (‖Q x‖ + ‖value x‖)) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : X, ‖x‖ ≤ D * ‖Q x‖ := by
  classical
  by_contra hCoercive
  have hFailure (m : ℕ) : ∃ x : X, ((m : ℝ) + 1) * ‖Q x‖ < ‖x‖ := by
    by_contra! h
    exact hCoercive ⟨(m : ℝ) + 1, by positivity, h⟩
  choose w hw using hFailure
  have hNormPos (m : ℕ) : 0 < ‖w m‖ :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hw m)
  let x (m : ℕ) : X := ‖w m‖⁻¹ • w m
  have hUnit (m : ℕ) : ‖x m‖ = 1 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hNormPos m)),
      inv_mul_cancel₀ (hNormPos m).ne']
  have hSmall (m : ℕ) : ‖Q (x m)‖ ≤ 1 / ((m : ℝ) + 1) := by
    have hIndex : 0 < (m : ℝ) + 1 := by positivity
    dsimp only [x]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hNormPos m))]
    apply (le_div_iff₀ hIndex).2
    calc
      (‖w m‖⁻¹ * ‖Q (w m)‖) * ((m : ℝ) + 1) =
          ‖w m‖⁻¹ * (((m : ℝ) + 1) * ‖Q (w m)‖) := by ring
      _ ≤ ‖w m‖⁻¹ * ‖w m‖ :=
        mul_le_mul_of_nonneg_left (hw m).le (inv_pos.mpr (hNormPos m)).le
      _ = 1 := inv_mul_cancel₀ (hNormPos m).ne'
  have hQTendsto : Tendsto (fun m => Q (x m)) atTop (𝓝 0) :=
    squeeze_zero_norm hSmall tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨S, hS, hImage⟩ := hCompact.image_closedBall_subset_compact 1
  have hIn (m : ℕ) : value (x m) ∈ S := by
    apply hImage
    exact ⟨x m, by simpa only [Metric.mem_closedBall, dist_zero_right, hUnit] using
      (le_refl (1 : ℝ)), rfl⟩
  obtain ⟨y, _, φ, hφ, hValue⟩ := hS.tendsto_subseq hIn
  have hQ : Tendsto (fun m => Q (x (φ m))) atTop (𝓝 0) :=
    hQTendsto.comp hφ.tendsto_atTop
  have hCauchy : CauchySeq (fun m => x (φ m)) := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    let η := ε / (M + M)
    have hη : 0 < η := div_pos hε (add_pos hM hM)
    obtain ⟨NQ, hNQ⟩ := Metric.cauchySeq_iff.1 hQ.cauchySeq η hη
    obtain ⟨NV, hNV⟩ := Metric.cauchySeq_iff.1 hValue.cauchySeq η hη
    refine ⟨max NQ NV, fun i hi j hj => ?_⟩
    have hiQ := (le_max_left NQ NV).trans hi
    have hjQ := (le_max_left NQ NV).trans hj
    have hiV := (le_max_right NQ NV).trans hi
    have hjV := (le_max_right NQ NV).trans hj
    calc
      dist (x (φ i)) (x (φ j)) = ‖x (φ i) - x (φ j)‖ := dist_eq_norm _ _
      _ ≤ M * (‖Q (x (φ i) - x (φ j))‖ + ‖value (x (φ i) - x (φ j))‖) :=
        hEstimate _
      _ = M * (dist (Q (x (φ i))) (Q (x (φ j))) +
          dist (value (x (φ i))) (value (x (φ j)))) := by
        simp only [map_sub, dist_eq_norm]
      _ < M * (η + η) :=
        mul_lt_mul_of_pos_left (add_lt_add (hNQ i hiQ j hjQ) (hNV i hiV j hjV)) hM
      _ = ε := by
        calc
          M * (η + η) = (ε / (M + M)) * (M + M) := by dsimp [η]; ring
          _ = ε := div_mul_cancel₀ ε (add_pos hM hM).ne'
  obtain ⟨z, hLimit⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hQz : Q z = 0 := tendsto_nhds_unique ((Q.continuous.tendsto z).comp hLimit) hQ
  have hUnitLimit : Tendsto (fun m => ‖x (φ m)‖) atTop (𝓝 (1 : ℝ)) := by
    simp only [hUnit]
    exact tendsto_const_nhds
  have hNormZ : ‖z‖ = 1 := tendsto_nhds_unique hLimit.norm hUnitLimit
  rw [hZero z hQz, norm_zero] at hNormZ
  exact zero_ne_one hNormZ

/-- The two actual graph operators agree, and compactness of the value projection
gives a signed energy gap when the common operator has trivial kernel. -/
theorem the_original_end_closed_scalar_graph_has_one_actual_curl_div_and_its_positive_gap :
    ExpectedWholeB2400 := by
  classical
  intro K n hn hnu P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core
    graph X inGraph value jet rows projectCurl projectDiv grad
  obtain ⟨Q, hRows, hCoreRows, hEnergy, hGreen, hCoreZero, hGraphEstimate⟩ :=
    OriginalEndClosedScalarGraphHasItsActualContinuousCurlDiv.the_original_end_closed_scalar_graph_has_its_actual_continuous_curl_div
      K n hn hnu
  obtain ⟨Q₀, _, _, _, _, _, _, hCurl, hUnique⟩ :=
    OriginalEndClosedScalarGraphHasItsActualCompactCurlGreen.the_same_original_end_closed_scalar_graph_has_its_actual_compact_curl_green
      K n hn hnu
  have hSame : Q = Q₀ := hUnique Q (by
    intro x
    filter_upwards [hRows x] with q hq
    exact ⟨fun i => congrArg (fun v : L => v i) hq.1, hq.2⟩)
  rw [← hSame] at hCurl
  refine ⟨Q, hRows, hCoreRows, hEnergy, hGreen, hCoreZero, hGraphEstimate, hCurl, ?_⟩
  intro hCompact hKernel
  obtain ⟨C, hC, hJetBound⟩ := hGraphEstimate
  let : CompleteSpace X := IsClosed.completeSpace_coe
    (hs := (Submodule.span ℝ (range graph)).isClosed_topologicalClosure)
  let valueProjection : X →L[ℝ] H := (WithLp.fstL 2 ℝ H H₁).comp X.subtypeL
  have hProjectionCompact : IsCompactOperator valueProjection := hCompact
  have hGraphSum (x : X) : ‖x‖ ≤ ‖value x‖ + ‖jet x‖ := by
    let v : WithLp 2 (H × H₁) := WithLp.toLp 2 (value x, 0)
    let j : WithLp 2 (H × H₁) := WithLp.toLp 2 (0, jet x)
    have hSplit : x.val = v + j := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change value x = value x + 0
        rw [add_zero]
      · change jet x = 0 + jet x
        rw [zero_add]
    change ‖x.val‖ ≤ ‖value x‖ + ‖jet x‖
    rw [hSplit]
    simpa only [v, j, WithLp.norm_toLp_fst, WithLp.norm_toLp_snd] using norm_add_le v j
  have hBound (x : X) : ‖x‖ ≤ (C + 1) * (‖Q x‖ + ‖valueProjection x‖) := by
    change ‖x‖ ≤ (C + 1) * (‖Q x‖ + ‖value x‖)
    calc
      ‖x‖ ≤ ‖value x‖ + ‖jet x‖ := hGraphSum x
      _ ≤ ‖value x‖ + C * (‖Q x‖ + ‖value x‖) := add_le_add le_rfl (hJetBound x)
      _ ≤ (C + 1) * (‖Q x‖ + ‖value x‖) := by nlinarith [norm_nonneg (Q x)]
  obtain ⟨D, hD, hCoercive⟩ :=
    coercive_of_compact_value Q valueProjection hProjectionCompact hKernel (C + 1) (by positivity) hBound
  refine ⟨D, D⁻¹ ^ 2, hD, pow_pos (inv_pos.mpr hD) _, hCoercive, ?_⟩
  intro x
  have hValueNorm : ‖value x‖ ≤ ‖x‖ := WithLp.norm_fst_le H x.val
  have hLower : D⁻¹ * ‖value x‖ ≤ ‖Q x‖ := by
    calc
      D⁻¹ * ‖value x‖ ≤ D⁻¹ * (D * ‖Q x‖) :=
        mul_le_mul_of_nonneg_left (hValueNorm.trans (hCoercive x)) (inv_pos.mpr hD).le
      _ = ‖Q x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hD).le (norm_nonneg _)) hLower 2

end KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasOneActualCurlDivAndItsPositiveGap
