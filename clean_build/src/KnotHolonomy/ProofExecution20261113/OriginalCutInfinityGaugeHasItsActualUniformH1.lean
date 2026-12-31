import KnotHolonomy.ProofExecution20261113.OriginalInfinityGaugeJetsSupplyTheirActualCompactSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet

noncomputable section

open Filter MeasureTheory Set
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalCutInfinityGaugeHasItsActualUniformH1

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 Ball μ)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalH1JetsHaveTheirActualSubcriticalStrongLimit (WeakL2Row)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd)

def ExpectedWholeB2583 : Prop :=
  ∀ (χ : E4 → ℝ) (g : ℕ → E4 → SU2) (raw : Fin 4 → E4 → V)
    (a : ℕ → Fin 4 → Lp V 2 μ) (M : ℝ),
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ball →
    (∀ n, AEMeasurable (g n) μ) →
    (∀ i, MemLp (fun x => χ x • raw i x) 2 μ) →
    (∀ n i, ‖a n i‖ ≤ M) →
    let value := fun n (x : E4) => χ x • (g n x : Matrix2)
    let jet := fun n i (x : E4) => direction χ i x • (g n x : Matrix2) +
      χ x • ((g n x : Matrix2) * matrixRead (raw i x) -
        matrixRead (a n i x) * (g n x : Matrix2))
    ∃ (u : ℕ → Lp Matrix2 2 μ) (D : ℕ → Fin 4 → Lp Matrix2 2 μ) (C : ℝ),
      0 ≤ C ∧ (∀ n, ‖u n‖ + ∑ i : Fin 4, ‖D n i‖ ≤ C) ∧
      (∀ n, (fun x : E4 => u n x) =ᵐ[μ] value n) ∧
      (∀ n i, (fun x : E4 => D n i x) =ᵐ[μ] jet n i) ∧
      ((∀ n i (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ball →
          (∫ x, φ x • jet n i x ∂μ) = -(∫ x, direction φ i x • value n x ∂μ)) →
        (∀ n i, WeakL2Row (u n) (D n i) i) ∧
        ∃ (s : ℕ → ℕ) (v : Lp Matrix2 2 μ) (gLim : E4 → SU2),
          StrictMono s ∧ Tendsto (fun n => u (s n)) atTop (𝓝 v) ∧
          AEMeasurable gLim μ ∧
          (∀ᵐ x ∂μ, χ x = 1 → v x = (gLim x : Matrix2)) ∧
          ∀ᵐ x ∂μ, χ x = 1 → ∀ F : V,
            Tendsto (fun n => actualAd (g (s n) x) F) atTop (𝓝 (actualAd (gLim x) F)))

open private compact_test_bound from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem toLp_norm_le_of_pointwise {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E4 → E} {w : E4 → F} (hf : MemLp f 2 μ)
    (hw : MemLp w 2 μ) {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c * ‖w x‖) :
    ‖hf.toLp f‖ ≤ c * ‖hw.toLp w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf.coeFn_toLp, hw.coeFn_toLp] with x hfx hwx
  rw [hfx, hwx]
  exact h x

/-- On the plateau, use the same closed special-unitary locus for the L² limit
and read its Borel representative in the original matrix coordinates. -/
private theorem plateau_representative (χ : E4 → ℝ) (g : ℕ → E4 → SU2)
    (v : Lp Matrix2 2 μ) (hPoint : ∀ᵐ x ∂μ, χ x = 1 →
      Tendsto (fun n => (g n x : Matrix2)) atTop (𝓝 (v x))) :
    ∃ gLim : E4 → SU2, Measurable gLim ∧
      (∀ᵐ x ∂μ, χ x = 1 → v x = (gLim x : Matrix2)) ∧
      ∀ᵐ x ∂μ, χ x = 1 → Tendsto (fun n => g n x) atTop (𝓝 (gLim x)) := by
  classical
  let S : Set Matrix2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
  have hClosed : IsClosed S := by
    change IsClosed {U : Matrix2 | U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ}
    simp only [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Set.ofPred_and]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  let gLim (x : E4) : SU2 := if hx : v x ∈ S then ⟨v x, hx⟩ else 1
  have hv : Measurable (fun x : E4 => v x) := by
    change Measurable (fun (x : E4) (i j : Fin 2) => v x i j)
    exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      ((continuous_id.matrix_elem i j).comp_stronglyMeasurable (Lp.stronglyMeasurable v)).measurable
  have hCast : Measurable (fun x : E4 => (gLim x : Matrix2)) := by
    have hRead : (fun x : E4 => (gLim x : Matrix2)) =
        {x : E4 | v x ∈ S}.piecewise (fun x => v x) (fun _ => 1) := by
      funext x
      by_cases hx : v x ∈ S <;> simp [gLim, hx]
    rw [hRead]
    exact hv.piecewise (hv hClosed.measurableSet) measurable_const
  have hEq : ∀ᵐ x ∂μ, χ x = 1 → v x = (gLim x : Matrix2) := by
    filter_upwards [hPoint] with x hx
    intro hOne
    have hmem : v x ∈ S :=
      hClosed.mem_of_tendsto (hx hOne) (Eventually.of_forall fun n => (g n x).property)
    simp [gLim, hmem]
  have hEmbedding : Topology.IsEmbedding (fun U : SU2 => (U : Matrix2)) :=
    Topology.IsEmbedding.subtypeVal
  refine ⟨gLim, hCast.subtype_mk, hEq, ?_⟩
  filter_upwards [hPoint, hEq] with x hx hread
  intro hOne
  exact hEmbedding.tendsto_nhds_iff.mpr ((hread hOne) ▸ hx hOne)

private theorem continuous_actualAd (F : V) : Continuous (fun U : SU2 => actualAd U F) := by
  obtain ⟨hInjective, _, hAdd, _, hAd⟩ :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  let read : V →ₗ[ℝ] Matrix2 :=
    { toFun := matrixRead
      map_add' := hAdd
      map_smul' := fun _ _ => rfl }
  have hEmbedding : Topology.IsEmbedding read :=
    (LinearMap.isClosedEmbedding_of_injective (f := read)
      (LinearMap.ker_eq_bot.mpr hInjective)).isEmbedding
  apply continuous_iff_continuousAt.mpr
  intro U
  apply hEmbedding.tendsto_nhds_iff.mpr
  change Tendsto (fun G : SU2 => matrixRead (actualAd G F)) (𝓝 U) (𝓝 (matrixRead (actualAd U F)))
  simp only [hAd]
  have hG : Continuous (fun G : SU2 => (G : Matrix2)) := continuous_subtype_val
  have hStar : Continuous (star : Matrix2 → Matrix2) := continuous_star
  exact ((hG.tendsto U).mul tendsto_const_nhds).mul
    ((hStar.comp hG).tendsto U)

private theorem actual_cut_l2_bounds
    (χ : E4 → ℝ) (g : ℕ → E4 → SU2) (raw : Fin 4 → E4 → V)
    (a : ℕ → Fin 4 → Lp V 2 μ) (M : ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ)
    (hg : ∀ n, AEMeasurable (g n) μ)
    (hRaw : ∀ i, MemLp (fun x => χ x • raw i x) 2 μ) (ha : ∀ n i, ‖a n i‖ ≤ M) :
    let value := fun n (x : E4) => χ x • (g n x : Matrix2)
    let jet := fun n i (x : E4) => direction χ i x • (g n x : Matrix2) +
      χ x • ((g n x : Matrix2) * matrixRead (raw i x) -
        matrixRead (a n i x) * (g n x : Matrix2))
    ∃ (u : ℕ → Lp Matrix2 2 μ) (D : ℕ → Fin 4 → Lp Matrix2 2 μ) (C : ℝ),
      0 ≤ C ∧ (∀ n, ‖u n‖ + ∑ i : Fin 4, ‖D n i‖ ≤ C) ∧
      (∀ n, (fun x : E4 => u n x) =ᵐ[μ] value n) ∧
      ∀ n i, (fun x : E4 => D n i x) =ᵐ[μ] jet n i := by
  classical
  intro value jet
  let _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_ball_lt_top⟩
  obtain ⟨Kχ, hKχ, hχBound⟩ := compact_test_bound χ hχ.continuous hK
  have hDirCont (i : Fin 4) : Continuous (direction χ i) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  choose Kdir _hKdir hDirBound using fun i : Fin 4 =>
    show ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |direction χ i x| ≤ B from
      compact_test_bound (direction χ i) (hDirCont i) (hK.fderiv_apply ℝ (S4StereographicMetric.basis i))
  obtain ⟨hUnit, K, hKpos, hReadNorm, hMulNorm⟩ :=
    OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_actual_special_unitary_chart_matrices_have_their_uniform_bounds
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hMeasRead {f : E4 → V} (hf : AEStronglyMeasurable f μ) :
      AEStronglyMeasurable (fun x => matrixRead (f x)) μ := by
    simpa only [Function.comp_def, hRead] using read.continuous.comp_aestronglyMeasurable hf
  have hG (n : ℕ) : AEStronglyMeasurable (fun x => (g n x : Matrix2)) μ := by
    have hCast : Continuous (fun U : SU2 => (U : Matrix2)) := continuous_subtype_val
    have hMatrix := hCast.measurable.comp_aemeasurable (hg n)
    change AEMeasurable (fun (x : E4) (i j : Fin 2) => (g n x : Matrix2) i j) μ at hMatrix
    change AEStronglyMeasurable (fun (x : E4) (i j : Fin 2) => (g n x : Matrix2) i j) μ
    exact hMatrix.aestronglyMeasurable
  have hχMeas : AEStronglyMeasurable χ μ := hχ.continuous.aestronglyMeasurable
  let constant : E4 → ℝ := fun _ => 1
  have hConst : MemLp constant 2 μ := memLp_const 1
  let low (n : ℕ) (i : Fin 4) (x : E4) := direction χ i x • (g n x : Matrix2)
  let left (n : ℕ) (i : Fin 4) (x : E4) := (g n x : Matrix2) * matrixRead (χ x • raw i x)
  let right (n : ℕ) (i : Fin 4) (x : E4) := matrixRead (χ x • a n i x) * (g n x : Matrix2)
  have hValueBound (n : ℕ) (x : E4) : ‖value n x‖ ≤ Kχ * ‖constant x‖ := by
    change ‖χ x • (g n x : Matrix2)‖ ≤ Kχ * ‖(1 : ℝ)‖
    rw [norm_smul, Real.norm_eq_abs (χ x), norm_one, mul_one]
    exact (mul_le_mul_of_nonneg_left (hUnit (g n x)).1 (abs_nonneg _)).trans
      (by simpa only [mul_one] using hχBound x)
  have hLowBound (n : ℕ) (i : Fin 4) (x : E4) : ‖low n i x‖ ≤ Kdir i * ‖constant x‖ := by
    change ‖direction χ i x • (g n x : Matrix2)‖ ≤ Kdir i * ‖(1 : ℝ)‖
    rw [norm_smul, Real.norm_eq_abs (direction χ i x), norm_one, mul_one]
    exact (mul_le_mul_of_nonneg_left (hUnit (g n x)).1 (abs_nonneg _)).trans
      (by simpa only [mul_one] using hDirBound i x)
  have hLeftBound (n : ℕ) (i : Fin 4) (x : E4) : ‖left n i x‖ ≤ K ^ 2 * ‖χ x • raw i x‖ := by
    calc
      ‖left n i x‖ ≤ K * ‖(g n x : Matrix2)‖ * ‖matrixRead (χ x • raw i x)‖ :=
        hMulNorm _ _
      _ ≤ K * 1 * (K * ‖χ x • raw i x‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hUnit (g n x)).1 hKpos.le)
          (hReadNorm _) (norm_nonneg _) (mul_nonneg hKpos.le zero_le_one)
      _ = K ^ 2 * ‖χ x • raw i x‖ := by ring
  have hRightBound (n : ℕ) (i : Fin 4) (x : E4) :
      ‖right n i x‖ ≤ (K ^ 2 * Kχ) * ‖a n i x‖ := by
    calc
      ‖right n i x‖ ≤ K * ‖matrixRead (χ x • a n i x)‖ * ‖(g n x : Matrix2)‖ :=
        hMulNorm _ _
      _ ≤ K * (K * ‖χ x • a n i x‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hReadNorm _) hKpos.le)
          (hUnit (g n x)).1 (norm_nonneg _)
          (mul_nonneg hKpos.le (mul_nonneg hKpos.le (norm_nonneg _)))
      _ ≤ K * (K * (Kχ * ‖a n i x‖)) * 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hχBound x) (norm_nonneg _)) hKpos.le)
            hKpos.le) zero_le_one
      _ = (K ^ 2 * Kχ) * ‖a n i x‖ := by ring
  have hu (n : ℕ) : MemLp (value n) 2 μ :=
    hConst.of_le_mul (hχMeas.smul (hG n)) (Eventually.of_forall (hValueBound n))
  have hLow (n : ℕ) (i : Fin 4) : MemLp (low n i) 2 μ :=
    hConst.of_le_mul ((hDirCont i).aestronglyMeasurable.smul (hG n))
      (Eventually.of_forall (hLowBound n i))
  have hLeft (n : ℕ) (i : Fin 4) : MemLp (left n i) 2 μ :=
    (hRaw i).of_le_mul ((hG n).mul (hMeasRead (hRaw i).aestronglyMeasurable))
      (Eventually.of_forall (hLeftBound n i))
  have hRight (n : ℕ) (i : Fin 4) : MemLp (right n i) 2 μ :=
    (Lp.memLp (a n i)).of_le_mul
      ((hMeasRead (hχMeas.smul (Lp.aestronglyMeasurable (a n i)))).mul (hG n))
      (Eventually.of_forall (hRightBound n i))
  have hJet (n : ℕ) (i : Fin 4) :
      jet n i = low n i + (left n i - right n i) := by
    funext x
    change direction χ i x • (g n x : Matrix2) +
      χ x • ((g n x : Matrix2) * matrixRead (raw i x) - matrixRead (a n i x) * (g n x : Matrix2)) =
      low n i x + (left n i x - right n i x)
    dsimp only [low, left, right]
    simp only [smul_sub, Matrix.mul_smul, Matrix.smul_mul, ← hRead, map_smul]
  let u (n : ℕ) := (hu n).toLp (value n)
  let lowLp (n : ℕ) (i : Fin 4) := (hLow n i).toLp (low n i)
  let leftLp (n : ℕ) (i : Fin 4) := (hLeft n i).toLp (left n i)
  let rightLp (n : ℕ) (i : Fin 4) := (hRight n i).toLp (right n i)
  let D (n : ℕ) (i : Fin 4) := lowLp n i + (leftLp n i - rightLp n i)
  have huRead (n : ℕ) : (fun x => u n x) =ᵐ[μ] value n := (hu n).coeFn_toLp
  have hDRead (n : ℕ) (i : Fin 4) : (fun x => D n i x) =ᵐ[μ] jet n i := by
    filter_upwards [(hLow n i).coeFn_toLp, (hLeft n i).coeFn_toLp, (hRight n i).coeFn_toLp,
      Lp.coeFn_add (lowLp n i) (leftLp n i - rightLp n i),
      Lp.coeFn_sub (leftLp n i) (rightLp n i)] with x hLowX hLeftX hRightX hAdd hSub
    change (lowLp n i + (leftLp n i - rightLp n i)) x = jet n i x
    rw [hAdd, hJet n i]
    change lowLp n i x + (leftLp n i - rightLp n i) x = low n i x + (left n i x - right n i x)
    rw [hSub]
    change lowLp n i x + (leftLp n i x - rightLp n i x) = low n i x + (left n i x - right n i x)
    rw [show lowLp n i x = low n i x from hLowX, show leftLp n i x = left n i x from hLeftX,
      show rightLp n i x = right n i x from hRightX]
  have hDb (n : ℕ) (i : Fin 4) :
      ‖D n i‖ ≤ Kdir i * ‖hConst.toLp constant‖ +
        (K ^ 2 * ‖(hRaw i).toLp (fun x => χ x • raw i x)‖ + (K ^ 2 * Kχ) * M) := by
    have h₁ := toLp_norm_le_of_pointwise (hLow n i) hConst (hLowBound n i)
    have h₂ := toLp_norm_le_of_pointwise (hLeft n i) (hRaw i) (hLeftBound n i)
    have h₃ := toLp_norm_le_of_pointwise (hRight n i) (Lp.memLp (a n i)) (hRightBound n i)
    rw [Lp.toLp_coeFn] at h₃
    calc
      ‖D n i‖ ≤ ‖lowLp n i‖ + (‖leftLp n i‖ + ‖rightLp n i‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ _ := add_le_add h₁ (add_le_add h₂
        (h₃.trans (mul_le_mul_of_nonneg_left (ha n i) (mul_nonneg (sq_nonneg K) hKχ))))
  let C := Kχ * ‖hConst.toLp constant‖ +
    ∑ i : Fin 4, (Kdir i * ‖hConst.toLp constant‖ +
      (K ^ 2 * ‖(hRaw i).toLp (fun x => χ x • raw i x)‖ + (K ^ 2 * Kχ) * M))
  have hBound (n : ℕ) : ‖u n‖ + ∑ i : Fin 4, ‖D n i‖ ≤ C :=
    add_le_add (toLp_norm_le_of_pointwise (hu n) hConst (hValueBound n))
      (Finset.sum_le_sum fun i _ => hDb n i)
  have hC : 0 ≤ C := (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans
    (hBound 0)
  exact ⟨u, D, C, hC, hBound, huRead, hDRead⟩

theorem the_same_cut_infinity_gauge_has_its_actual_uniform_h1 : ExpectedWholeB2583 := by
  intro χ g raw a M hχ hK _hχBall hg hRaw ha value jet
  obtain ⟨u, D, C, hC, hBound, huRead, hDRead⟩ :=
    actual_cut_l2_bounds χ g raw a M hχ hK hg hRaw ha
  refine ⟨u, D, C, hC, hBound, huRead, hDRead, ?_⟩
  intro hParts
  have hWeak (n : ℕ) (i : Fin 4) : WeakL2Row (u n) (D n i) i := by
    intro φ hφ hφK hφBall
    change (∫ x, φ x • D n i x ∂μ) = -(∫ x, direction φ i x • u n x ∂μ)
    have hLeftInt : (∫ x, φ x • D n i x ∂μ) = ∫ x, φ x • jet n i x ∂μ :=
      integral_congr_ae ((hDRead n i).mono fun x hx => congrArg (φ x • ·) hx)
    have hRightInt : (∫ x, direction φ i x • u n x ∂μ) =
        ∫ x, direction φ i x • value n x ∂μ :=
      integral_congr_ae ((huRead n).mono fun x hx => congrArg (direction φ i x • ·) hx)
    rw [hLeftInt, hRightInt]
    exact hParts n i φ hφ hφK hφBall
  refine ⟨hWeak, ?_⟩
  obtain ⟨_, _, hCompact⟩ :=
    OriginalH1JetsHaveTheirActualSubcriticalStrongLimit.the_same_h1_jets_have_their_actual_subcritical_strong_limit.{0,0}
      Matrix2
  obtain ⟨s, _, _, v₂, _, _, hs, _, _, hStrong, hPointwise⟩ :=
    hCompact Unit (fun n _ => u n) (fun n _ => D n) C hC
      (fun n _ i => hWeak n i) (fun n _ => hBound n)
  let v := v₂ ()
  have hPlateau : ∀ᵐ x ∂μ, χ x = 1 →
      Tendsto (fun n => (g (s n) x : Matrix2)) atTop (𝓝 (v x)) := by
    filter_upwards [hPointwise, ae_all_iff.mpr fun n => huRead (s n)] with x hx hReadAt
    intro hOne
    apply (hx ()).congr'
    exact Eventually.of_forall fun n => by simpa [value, hOne] using hReadAt n
  obtain ⟨gLim, hLimMeas, hLimRead, hLimPoint⟩ :=
    plateau_representative χ (fun n => g (s n)) v hPlateau
  refine ⟨s, v, gLim, hs, (hStrong ()).1, hLimMeas.aemeasurable, hLimRead, ?_⟩
  filter_upwards [hLimPoint] with x hx
  intro hOne F
  exact ((continuous_actualAd F).tendsto (gLim x)).comp (hx hOne)

end KnotHolonomy.ProofExecution20261113.OriginalCutInfinityGaugeHasItsActualUniformH1
