import KnotHolonomy.ProofExecution20261113.OriginalEndConeMetricHasItsActualNormalizedSpatialCells
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormCurlIsItsActualChartDerivative
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrthonormalFrame
import KnotHolonomy.ProofExecution20261113.OriginalLeviCivitaFormulaUsesItsActualOverlappingChart

noncomputable section

open Set Filter Function Topology Manifold Matrix Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation

def ExpectedWholeB2358 : Prop :=
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0),
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let W := WithLp 2 (E × ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let rows := fun J : V =>
      let curl := (WithLp.toLp 2 (![J (1,2) - J (2,1),J (2,0) - J (0,2),
        J (0,1) - J (1,0)] : Fin 3 → ℝ) : E)
      let div := -(∑ i : Fin 3, J (i,i))
      (WithLp.toLp 2 (curl,div) : W)
    ∀ q : P,
      let c := extChartAt (𝓡 3) q
      let x := c q
      ∃ (L : E ≃L[ℝ] E) (r M : ℝ),
        0 < r ∧ 0 ≤ M ∧
        (∀ i : Fin 3, mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm x (L (b i)) = e q i) ∧
        let z := fun w : E => x + L w
        let t := fun (w : E) (i : Fin 3) => mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (L (b i))
        (∀ w ∈ Metric.closedBall (0 : E) r, z w ∈ c.target) ∧
        ∀ a : (p : P) → TangentSpace (𝓡 3) p →L[ℝ] ℝ,
          let T := fun p : P => ContinuousMultilinearMap.ofSubsingleton ℝ
            (TangentSpace (𝓡 3) p) ℝ (0 : Fin 1) (a p)
          CovariantSobolev.SmoothTensor ℝ T →
          let A := fun (i : Fin 3) (w : E) => a (c.symm (z w)) (t w i)
          let u := fun w : E => (WithLp.toLp 2 (fun i => A i w) : E)
          let Jflat := fun w : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            fderiv ℝ (A ij.2) w (b ij.1)) : V)
          let Jnative := fun w : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            let p := c.symm (z w)
            CovariantSobolev.jetAt ℝ g D T 1 p ![e p ij.1,e p ij.2]) : V)
          (∀ i, ContDiffOn ℝ ∞ (A i) (Metric.closedBall (0 : E) r)) ∧
          ∀ w ∈ Metric.closedBall (0 : E) r,
            ‖rows (Jnative w) - rows (Jflat w)‖ ≤ (1/2 : ℝ) * ‖Jflat w‖ + M * ‖u w‖

open CovariantSobolev
open FirstCovariantTensor (covariantStep_eq_firstTensor firstTensor_full_value
  tensorEvaluation_mdifferentiableAt)
open ChartLeviCivita (christoffel_smooth)
open OriginalEndConeMetricHasItsActualNormalizedSpatialCells
  (the_same_original_end_cone_metric_has_its_actual_normalized_spatial_cells)
open OriginalEndScalarOneFormCurlIsItsActualChartDerivative
  (the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative)
open OriginalLeviCivitaFormulaUsesItsActualOverlappingChart
  (the_original_levi_civita_formula_uses_its_actual_overlapping_chart)
open private coordinate_field_chart_read from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormCurlIsItsActualChartDerivative

private abbrev E3 := Model 3
private abbrev Jet3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev Rows3 := WithLp 2 (E3 × ℝ)
private abbrev EndP (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K
private abbrev OneForm (K : Representative) := (p : EndP K) → TangentSpace (𝓡 3) p →L[ℝ] ℝ
private abbrev axes := EuclideanSpace.basisFun (Fin 3) ℝ

private def spatialRows (J : Jet3) : Rows3 :=
  WithLp.toLp 2
    ((WithLp.toLp 2 (![J (1,2) - J (2,1), J (2,0) - J (0,2), J (0,1) - J (1,0)] :
      Fin 3 → ℝ) : E3), -(∑ i : Fin 3, J (i,i)))

private theorem sum_spatial_axes (v : E3) : (∑ i : Fin 3, v i • axes i) = v := by
  simpa only [EuclideanSpace.basisFun_repr] using (axes.sum_repr v)

private theorem scalar_row_eval_le (f : E3 →L[ℝ] ℝ) (v : E3) (d : ℝ)
    (h : ∀ i : Fin 3, |f (axes i)| ≤ d) :
    |f v| ≤ 3 * ‖v‖ * d := by
  calc
    |f v| = |∑ i : Fin 3, v i * f (axes i)| := by
      conv_lhs => rw [← sum_spatial_axes v]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i : Fin 3, |v i * f (axes i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖v‖ * d := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have hv : |v i| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      exact mul_le_mul hv (h i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Fin.sum_univ_three]; ring

private theorem bilinear_row_eval_le (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (J : Jet3)
    (h : ∀ i j : Fin 3, B (axes i) (axes j) = J (i,j)) (v w : E3) :
    |B v w| ≤ 9 * ‖v‖ * ‖w‖ * ‖J‖ := by
  have hi (i : Fin 3) : |B (axes i) w| ≤ 3 * ‖w‖ * ‖J‖ :=
    scalar_row_eval_le (B (axes i)) w ‖J‖ (fun j => by
      rw [h i j]
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le J (i,j))
  have hv := scalar_row_eval_le (B.flip w) v (3 * ‖w‖ * ‖J‖) hi
  change |B v w| ≤ 3 * ‖v‖ * (3 * ‖w‖ * ‖J‖) at hv
  calc
    |B v w| ≤ 3 * ‖v‖ * (3 * ‖w‖ * ‖J‖) := hv
    _ = _ := by ring

private theorem rows_of_entry_difference_le (J J₀ : Jet3) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ i j : Fin 3, |J (i,j) - J₀ (i,j)| ≤ d) :
    ‖spatialRows J - spatialRows J₀‖ ≤ 5 * d := by
  let curl := (WithLp.ofLp (spatialRows J - spatialRows J₀)).1
  let div := (WithLp.ofLp (spatialRows J - spatialRows J₀)).2
  have hPair (s t : Fin 3 × Fin 3) : |(J s - J t) - (J₀ s - J₀ t)| ≤ 2 * d := by
    rw [show (J s - J t) - (J₀ s - J₀ t) = (J s - J₀ s) - (J t - J₀ t) by ring]
    calc
      _ ≤ |J s - J₀ s| + |J t - J₀ t| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (J s - J₀ s) 0 (J t - J₀ t)
      _ ≤ _ := by linarith only [h s.1 s.2, h t.1 t.2]
  have hCurl (i : Fin 3) : |curl i| ≤ 2 * d := by
    fin_cases i
    · exact hPair (1,2) (2,1)
    · exact hPair (2,0) (0,2)
    · exact hPair (0,1) (1,0)
  have hDiv : |div| ≤ 3 * d := by
    change |-(∑ i : Fin 3, J (i,i)) - (-(∑ i : Fin 3, J₀ (i,i)))| ≤ _
    rw [show -(∑ i : Fin 3, J (i,i)) - (-(∑ i : Fin 3, J₀ (i,i))) =
        -(∑ i : Fin 3, (J (i,i) - J₀ (i,i))) by rw [Finset.sum_sub_distrib]; ring, abs_neg]
    calc
      |∑ i : Fin 3, (J (i,i) - J₀ (i,i))| ≤ ∑ i : Fin 3, |J (i,i) - J₀ (i,i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ d + d + d := by
        rw [Fin.sum_univ_three]
        linarith only [h 0 0, h 1 1, h 2 2]
      _ = _ := by ring
  have hCurlSq (i : Fin 3) : (curl i) ^ 2 ≤ (2 * d) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hCurl i)
  have hDivSq : div ^ 2 ≤ (3 * d) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hDiv
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖curl‖ ^ 2 + ‖div‖ ^ 2 ≤ _
  rw [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  nlinarith only [hCurlSq 0, hCurlSq 1, hCurlSq 2, hDivSq, sq_nonneg d]

private theorem row_perturbation_from_actual_columns
    (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (f : E3 →L[ℝ] ℝ) (v : E3)
    (J J₀ : Jet3) (R : Fin 3 → E3) (G : Fin 3 → Fin 3 → E3) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ i, ‖R i - axes i‖ < (1 / 1024 : ℝ))
    (hG : ∀ i j, ‖G i j‖ ≤ C)
    (hF : ∀ i, f (axes i) = v i)
    (hJ₀ : ∀ i j, B (axes i) (axes j) = J₀ (i,j))
    (hJ : ∀ i j, J (i,j) = B (R i) (R j) - f (G i j)) :
    ‖spatialRows J - spatialRows J₀‖ ≤ (1 / 2 : ℝ) * ‖J₀‖ + (15 * C) * ‖v‖ := by
  let δ : ℝ := 1 / 1024
  have hδ : 0 ≤ δ := by norm_num [δ]
  have hUnit (i : Fin 3) : ‖axes i‖ = 1 := axes.norm_eq_one i
  have hRtwo (i : Fin 3) : ‖R i‖ ≤ 2 := by
    calc
      ‖R i‖ = ‖R i - axes i + axes i‖ := by rw [sub_add_cancel]
      _ ≤ ‖R i - axes i‖ + ‖axes i‖ := norm_add_le _ _
      _ ≤ _ := by rw [hUnit]; linarith only [hR i]
  have hL (i j : Fin 3) :
      |B (R i) (R j) - B (axes i) (axes j)| ≤ 27 * δ * ‖J₀‖ := by
    have e : B (R i) (R j) - B (axes i) (axes j) =
        B (R i - axes i) (R j) + B (axes i) (R j - axes j) := by
      simp only [map_sub, _root_.sub_apply]
      ring
    have h₁ := bilinear_row_eval_le B J₀ hJ₀ (R i - axes i) (R j)
    have h₂ := bilinear_row_eval_le B J₀ hJ₀ (axes i) (R j - axes j)
    have h₁' : |B (R i - axes i) (R j)| ≤ 18 * δ * ‖J₀‖ := by
      calc
        _ ≤ 9 * ‖R i - axes i‖ * ‖R j‖ * ‖J₀‖ := h₁
        _ ≤ 9 * δ * 2 * ‖J₀‖ := by
          have hRi : ‖R i - axes i‖ ≤ δ := (hR i).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hRi (by norm_num)) (hRtwo j)
              (norm_nonneg _) (mul_nonneg (by norm_num) hδ)) (norm_nonneg _)
        _ = _ := by ring
    have h₂' : |B (axes i) (R j - axes j)| ≤ 9 * δ * ‖J₀‖ := by
      calc
        _ ≤ 9 * ‖axes i‖ * ‖R j - axes j‖ * ‖J₀‖ := h₂
        _ ≤ _ := by
          rw [hUnit, mul_one]
          have hRj : ‖R j - axes j‖ ≤ δ := (hR j).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRj (by norm_num))
            (norm_nonneg _)
    rw [e]
    exact (abs_add_le _ _).trans (by linarith only [h₁', h₂'])
  have hLower (i j : Fin 3) : |f (G i j)| ≤ 3 * C * ‖v‖ := by
    calc
      _ ≤ 3 * ‖G i j‖ * ‖v‖ :=
        scalar_row_eval_le f (G i j) ‖v‖ (fun k => by
          rw [hF k]
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v k)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hG i j) (by norm_num)) (norm_nonneg _)
  let d := 27 * δ * ‖J₀‖ + 3 * C * ‖v‖
  have hD : 0 ≤ d := by dsimp only [d]; positivity
  have hEntry (i j : Fin 3) : |J (i,j) - J₀ (i,j)| ≤ d := by
    rw [hJ i j, ← hJ₀ i j]
    rw [show B (R i) (R j) - f (G i j) - B (axes i) (axes j) =
      (B (R i) (R j) - B (axes i) (axes j)) - f (G i j) by ring]
    calc
      _ ≤ |B (R i) (R j) - B (axes i) (axes j)| + |f (G i j)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (B (R i) (R j) - B (axes i) (axes j)) 0 (f (G i j))
      _ ≤ _ := add_le_add (hL i j) (hLower i j)
  calc
    _ ≤ 5 * d := rows_of_entry_difference_le J J₀ d hD hEntry
    _ ≤ _ := by
      dsimp only [d, δ]
      nlinarith only [norm_nonneg J₀]

set_option backward.isDefEq.respectTransparency false

private def chartRead {K : Representative} (a : OneForm K) (q : EndP K) (y : E3) :
    E3 →L[ℝ] ℝ :=
  (a ((extChartAt (𝓡 3) q).symm y)).comp
    (mfderiv 𝓘(ℝ,E3) (𝓡 3) (extChartAt (𝓡 3) q).symm y)

private def Gamma {K : Representative} (g : SmoothMetric (n := 3) (EndP K))
    (q : EndP K) (y u v : E3) : E3 :=
  WithLp.toLp 2 (fun o : Fin 3 => ∑ i : Fin 3, ∑ j : Fin 3,
    christoffel g q y o i j * u i * v j)

private theorem chart_frame_sum {K : Representative} (q : EndP K) (y v : E3) :
    (∑ k : Fin 3, v k • chartFrame q y k) =
      mfderiv 𝓘(ℝ,E3) (𝓡 3) (extChartAt (𝓡 3) q).symm y v := by
  let D := mfderiv 𝓘(ℝ,E3) (𝓡 3) (extChartAt (𝓡 3) q).symm y
  change (∑ k : Fin 3, v k • D (axes k)) = D v
  simpa only [map_sum, map_smul] using
    congrArg (fun v : E3 => D v) (sum_spatial_axes v)

private theorem chart_vector_smooth_in_fixed_chart {K : Representative} (q : EndP K)
    (Y : CovariantSobolev.VectorField (n := 3) (M := EndP K))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 3) (EndP K)))) :
    ContDiffOn ℝ ∞ (chartVector q Y) (extChartAt (𝓡 3) q).target := by
  intro y hy
  let c := extChartAt (𝓡 3) q
  let Z := _root_.VectorField.mpullback 𝓘(ℝ,E3) (𝓡 3) c.symm Y
  have hc : ContMDiffAt 𝓘(ℝ,E3) (𝓡 3) ∞ c.symm y :=
    ((contMDiffOn_extChartAt_symm q) y hy).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hy)
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hy
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  have hYat : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 3) (EndP K))) (c.symm y) :=
    hY.contMDiffAt
  have hZsec : ContMDiffAt 𝓘(ℝ,E3) 𝓘(ℝ,E3).tangent ∞
      (fun y => (⟨y, Z y⟩ : TangentBundle 𝓘(ℝ,E3) E3)) y := by
    have h := (hYat.contMDiffWithinAt (s := Set.univ)).mpullback_vectorField_preimage hc hi (by simp)
    simpa only [Set.preimage_univ, contMDiffWithinAt_univ, Z, c] using h
  have hZ : ContDiffAt ℝ ∞ Z y := contMDiffAt_vectorSpace_iff_contDiffAt.mp hZsec
  apply ContDiffAt.contDiffWithinAt
  apply hZ.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target q).mem_nhds hy] with w hw
  dsimp only [Z, _root_.VectorField.mpullback_apply, chartVector]
  have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hw
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  symm
  apply hinv.inverse_apply_eq.mpr
  symm
  have hBack := congrArg (fun f => f (Y (c.symm w)))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 3) hw)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hBack
  change (mfderiv 𝓘(ℝ,E3) (𝓡 3) c.symm w)
    ((mfderiv (𝓡 3) 𝓘(ℝ,E3) c (c.symm w)) (Y (c.symm w))) = Y (c.symm w)
  dsimp only [c] at hBack ⊢
  convert! hBack using 1

private theorem coordinate_field_smooth_at {K : Representative} (q : EndP K) (v : E3)
    {p : EndP K} (hp : p ∈ (extChartAt (𝓡 3) q).source) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y, nativeChartCoordinateField (𝓡 3) q v y⟩ :
        TangentBundle (𝓡 3) (EndP K))) p := by
  have hv : ContMDiffAt 𝓘(ℝ,E3) 𝓘(ℝ,E3).tangent ∞
      (fun y : E3 => (⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v⟩ :
        TangentBundle 𝓘(ℝ,E3) E3)) ((extChartAt (𝓡 3) q) p) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hv.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hp))
    (isInvertible_mfderiv_extChartAt hp) (by simp)

private theorem actual_lc_of_fixed_chart_directions {K : Representative}
    (g : SmoothMetric (n := 3) (EndP K)) (q : EndP K) (y u v : E3)
    (hy : y ∈ (extChartAt (𝓡 3) q).target) :
    let c := extChartAt (𝓡 3) q
    let X := nativeChartCoordinateField (𝓡 3) q u
    let Y := nativeChartCoordinateField (𝓡 3) q v
    leviCivitaFormula g Y X (c.symm y) =
      mfderiv 𝓘(ℝ,E3) (𝓡 3) c.symm y (Gamma g q y u v) := by
  intro c X Y
  let p := c.symm y
  have hp : p ∈ c.source := c.map_target hy
  have hpy : c p = y := c.right_inv hy
  have hY := coordinate_field_smooth_at q v hp
  have hNear : chartVector q Y =ᶠ[𝓝 y] fun _ => v := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hy] with z hz
    exact coordinate_field_chart_read q v z hz
  have hDY : fderiv ℝ (chartVector q Y) y = 0 := by
    rw [hNear.fderiv_eq, fderiv_const_apply]
  have hXRead : chartVector q X y = u := coordinate_field_chart_read q u y hy
  have hYRead : chartVector q Y y = v := hNear.eq_of_nhds
  have hLC := (the_original_levi_civita_formula_uses_its_actual_overlapping_chart
    3 (EndP K) g Y X q p hY hp).2.2.2
  change leviCivitaFormula g Y X p =
    ∑ i : Fin 3, (fderiv ℝ (chartVector q Y) (c p) (chartVector q X (c p)) +
      Gamma g q (c p) (chartVector q X (c p)) (chartVector q Y (c p))) i • chartFrame q (c p) i at hLC
  have hFrame (i : Fin 3) : (chartFrame q (c p) i : E3) = chartFrame q y i :=
    congrArg (fun w => (chartFrame q w i : E3)) hpy
  have hRead : leviCivitaFormula g Y X p =
      ∑ i : Fin 3, (Gamma g q y u v) i • chartFrame q y i := by
    calc
      _ = _ := hLC
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hFrame i, hpy, hXRead, hYRead, hDY, _root_.zero_apply, zero_add]
  exact hRead.trans (chart_frame_sum q y (Gamma g q y u v))

private def oneTensor {K : Representative} (a : OneForm K) :
    CovariantSobolev.Tensor (n := 3) (V := Bundle.Trivial (EndP K) ℝ) 1 :=
  fun p => ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) p) ℝ (0 : Fin 1) (a p)

set_option maxHeartbeats 3500000 in
private theorem actual_jet_of_fixed_chart_directions {K : Representative}
    (g : SmoothMetric (n := 3) (EndP K)) (a : OneForm K)
    (hT : CovariantSobolev.SmoothTensor ℝ (oneTensor a))
    (q : EndP K) (y u v : E3) (hy : y ∈ (extChartAt (𝓡 3) q).target) :
    let c := extChartAt (𝓡 3) q
    let p := c.symm y
    let D := mfderiv 𝓘(ℝ,E3) (𝓡 3) c.symm y
    CovariantSobolev.jetAt ℝ g (trivialNativeCovariantDerivative (M := EndP K) (𝓡 3) ℝ)
      (oneTensor a) 1 p ![D u, D v] =
      fderiv ℝ (fun y' => chartRead a q y' v) y u - chartRead a q y (Gamma g q y u v) := by
  classical
  intro c p D
  let X := nativeChartCoordinateField (𝓡 3) q u
  let Y := nativeChartCoordinateField (𝓡 3) q v
  let F : Fin 2 → CovariantSobolev.VectorField (n := 3) (M := EndP K) := ![X,Y]
  let D₀ := trivialNativeCovariantDerivative (M := EndP K) (𝓡 3) ℝ
  let σ (p' : EndP K) := a p' (Y p')
  have hp : p ∈ c.source := c.map_target hy
  have hXat := coordinate_field_smooth_at q u hp
  have hYat := coordinate_field_smooth_at q v hp
  have hXValue : X p = D u := nativeChartCoordinateField_inverseChart (𝓡 3) q u hy
  have hYValue : Y p = D v := nativeChartCoordinateField_inverseChart (𝓡 3) q v hy
  have hF (i : Fin 2) : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ,E3)) ∞
      (fun p' => (⟨p', F i p'⟩ : TangentBundle (𝓡 3) (EndP K))) p := by
    fin_cases i
    · exact hXat
    · exact hYat
  have hSlot : (fun i => F i p) = ![D u,D v] := by
    funext i
    fin_cases i
    · exact hXValue
    · exact hYValue
  have hStep := (covariantStep_eq_firstTensor ℝ g D₀ (oneTensor a) hT p F hF).trans
    (congrFun (firstTensor_full_value ℝ g D₀ (oneTensor a) hT p) (fun i => F i p))
  rw [hSlot] at hStep
  have hStepFormula :
      covariantStep ℝ g D₀ 1 (fun X' p' => oneTensor a p' (fun i => X' i p')) F p =
        mvfderiv (𝓡 3) σ p (X p) - a p (leviCivitaFormula g Y X p) := by
    dsimp only [covariantStep]
    rw [Fin.sum_univ_one]
    rfl
  have hSigma : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) σ p := by
    apply (mdifferentiableAt_trivial_section_iff (𝓡 3) ℝ σ p).mp
    exact tensorEvaluation_mdifferentiableAt ℝ (oneTensor a) hT p
      (fun _ : Fin 1 => Y) (fun _ => hYat.mdifferentiableAt (by simp))
  have hInv : MDifferentiableAt 𝓘(ℝ,E3) (𝓡 3) c.symm y :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q y hy).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hy)).mdifferentiableAt (by simp)
  have hNear : (fun y' => σ (c.symm y')) =ᶠ[𝓝 y] fun y' => chartRead a q y' v := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hy] with y' hy'
    exact congrArg (a (c.symm y')) (nativeChartCoordinateField_inverseChart (𝓡 3) q v hy')
  have hDiff : mvfderiv (𝓡 3) σ p (X p) =
      fderiv ℝ (fun y' => chartRead a q y' v) y u := by
    have h := mfderiv_comp_apply y hSigma hInv u
    rw [mfderiv_eq_fderiv] at h
    change fderiv ℝ (fun y' => σ (c.symm y')) y u = (mfderiv (𝓡 3) 𝓘(ℝ,ℝ) σ p) (D u) at h
    rw [hNear.fderiv_eq] at h
    rw [hXValue]
    exact h.symm
  have hLower : a p (leviCivitaFormula g Y X p) = chartRead a q y (Gamma g q y u v) :=
    congrArg (a p) (actual_lc_of_fixed_chart_directions g q y u v hy)
  exact hStep.symm.trans (hStepFormula.trans (congrArg₂ (· - ·) hDiff hLower))

set_option maxHeartbeats 7000000 in
theorem the_same_original_end_cone_local_rows_have_their_actual_flat_perturbation :
    ExpectedWholeB2358 := by
  classical
  intro K n hn P E V W g e D b rows q c x
  obtain ⟨L, hAxes, _, hCell⟩ :=
    the_same_original_end_cone_metric_has_its_actual_normalized_spatial_cells K n hn q
  obtain ⟨r₀, _, hr₀, _, hTarget₀, _, _, _⟩ := hCell 1 zero_lt_one
  let z (w : E) : E := x + L w
  let U : Set E := z ⁻¹' c.target
  have hzSmooth : ContDiff ℝ ∞ z := contDiff_const.add L.toContinuousLinearMap.contDiff
  have hU : IsOpen U := (isOpen_extChartAt_target q).preimage hzSmooth.continuous
  have hU₀ : Metric.closedBall (0 : E) r₀ ⊆ U := fun w hw => hTarget₀ w hw
  have hZeroU : (0 : E) ∈ U := hU₀ (Metric.mem_closedBall_self hr₀.le)
  have hCenter : c.symm x = q := c.left_inv (mem_extChartAt_source q)
  have hx : x ∈ c.target := c.map_source (mem_extChartAt_source q)
  let R (w : E) (i : Fin 3) : E := L.symm (chartVector q (fun p => e p i) (z w))
  have hRCont (i : Fin 3) : ContinuousOn (fun w => R w i) U := by
    have h := chart_vector_smooth_in_fixed_chart q (fun p => e p i)
      (patchedConeFrame_contMDiff K hn 1 i)
    exact L.symm.continuous.comp_continuousOn
      (h.continuousOn.comp hzSmooth.continuous.continuousOn (fun _ hw => hw))
  have hRBack (w : E) (hw : w ∈ U) (i : Fin 3) :
      mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (L (R w i)) = e (c.symm (z w)) i := by
    change mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w)
      (L (L.symm (chartVector q (fun p => e p i) (z w)))) = _
    rw [L.apply_symm_apply]
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 3)
      (x := q) (show z w ∈ c.target from hw)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact DFunLike.congr_fun h (e (c.symm (z w)) i)
  have hz0 : z 0 = x := by simp [z]
  have hR0 (i : Fin 3) : R 0 i = b i := by
    apply L.injective
    apply (ChartMetricCoefficients.inverseChart_invertible q x hx).injective
    have h := hRBack 0 hZeroU i
    rw [hz0, hCenter] at h
    exact h.trans (hAxes i).symm
  have hRClose (i : Fin 3) : ∀ᶠ w in 𝓝 (0 : E), ‖R w i - b i‖ < (1 / 1024 : ℝ) := by
    have hN : ContinuousAt (fun w => ‖R w i - b i‖) (0 : E) :=
      (((hRCont i).continuousAt (hU.mem_nhds hZeroU)).sub continuousAt_const).norm
    have ht : ∀ᶠ v in 𝓝 ‖R 0 i - b i‖, v < (1 / 1024 : ℝ) :=
      Iio_mem_nhds (by rw [hR0, sub_self, norm_zero]; norm_num)
    exact hN.tendsto.eventually ht
  let good : Set E := {w | w ∈ Metric.closedBall (0 : E) r₀ ∧
    ∀ i, ‖R w i - b i‖ < (1 / 1024 : ℝ)}
  have hGood : good ∈ 𝓝 (0 : E) := by
    have hr₀N : Metric.closedBall (0 : E) r₀ ∈ 𝓝 (0 : E) :=
      Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) hr₀) Metric.ball_subset_closedBall
    filter_upwards [hr₀N, Filter.eventually_all.mpr hRClose] with w hw h
    exact ⟨hw, h⟩
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp hGood
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hClosed : Metric.closedBall (0 : E) r ⊆ good :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hBall
  have hClosedU : Metric.closedBall (0 : E) r ⊆ U := fun _ hw => hU₀ (hClosed hw).1
  let G (w : E) (i j : Fin 3) : E := L.symm (Gamma g q (z w) (L (R w i)) (L (R w j)))
  have hRCoord (i k : Fin 3) : ContinuousOn (fun w => L (R w i) k) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
      (L.continuous.comp_continuousOn (hRCont i))
  have hGCont (i j : Fin 3) : ContinuousOn (fun w => G w i j) U := by
    apply L.symm.continuous.comp_continuousOn
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro o
    apply continuousOn_finsetSum
    intro k _
    apply continuousOn_finsetSum
    intro l _
    have hΓ : ContinuousOn (fun w => christoffel g q (z w) o k l) U :=
      (christoffel_smooth g q o k l).continuousOn.comp hzSmooth.continuous.continuousOn
        (fun _ hw => hw)
    exact (hΓ.mul (hRCoord i k)).mul (hRCoord j l)
  have hGFull : ContinuousOn G U := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    exact hGCont i
  obtain ⟨wMax, _, hMax⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr.le⟩ (hGFull.norm.mono hClosedU)
  let C := ‖G wMax‖
  have hC : 0 ≤ C := norm_nonneg _
  have hGLe (w : E) (hw : w ∈ Metric.closedBall (0 : E) r) (i j : Fin 3) :
      ‖G w i j‖ ≤ C := by
    calc
      _ ≤ ‖G w i‖ := norm_le_pi_norm (G w i) j
      _ ≤ ‖G w‖ := norm_le_pi_norm (G w) i
      _ ≤ C := hMax hw
  refine ⟨L, r, 15 * C, hr, by positivity, hAxes, ?_⟩
  intro z' t
  refine ⟨fun _ hw => hClosedU hw, ?_⟩
  intro a T hT A v Jflat Jnative
  let N (w : E) : E →L[ℝ] ℝ := (chartRead a q (z w)).comp L.toContinuousLinearMap
  have hBase : ContDiffOn ℝ ∞ (chartRead a q) c.target :=
    (the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative K n hn a hT q).1
  have hN : ContDiffOn ℝ ∞ N U := by
    let precompose : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
      (ContinuousLinearMap.compL ℝ E E ℝ).flip L.toContinuousLinearMap
    exact precompose.contDiff.comp_contDiffOn
      (hBase.comp hzSmooth.contDiffOn (fun _ hw => hw))
  refine ⟨?_, ?_⟩
  · intro i
    change ContDiffOn ℝ ∞ (fun w => N w (b i)) (Metric.closedBall (0 : E) r)
    exact (hN.clm_apply contDiffOn_const).mono hClosedU
  · intro w hw
    let B := fderiv ℝ N w
    have hNDiff : DifferentiableAt ℝ N w :=
      ((hN w (hClosedU hw)).contDiffAt (hU.mem_nhds (hClosedU hw))).differentiableAt (by simp)
    have hEval (s t : E) : B s t = fderiv ℝ (fun w' => N w' t) w s := by
      let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ t
      have h := (ev.hasFDerivAt.comp w hNDiff.hasFDerivAt).fderiv
      exact (DFunLike.congr_fun h s).symm
    have hZ : HasFDerivAt z L.toContinuousLinearMap w := L.toContinuousLinearMap.hasFDerivAt.const_add x
    have hChain (s t : E) :
        B s t = fderiv ℝ (fun y => chartRead a q y (L t)) (z w) (L s) := by
      have hFixed : ContDiffOn ℝ ∞ (fun y => chartRead a q y (L t)) c.target :=
        hBase.clm_apply contDiffOn_const
      have hFixedD : DifferentiableAt ℝ (fun y => chartRead a q y (L t)) (z w) :=
        ((hFixed (z w) (hClosedU hw)).contDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (hClosedU hw))).differentiableAt (by simp)
      have h := (hFixedD.hasFDerivAt.comp w hZ).fderiv
      exact (hEval s t).trans (DFunLike.congr_fun h s)
    have hNative (i j : Fin 3) : Jnative w (i,j) = B (R w i) (R w j) - N w (G w i j) := by
      have h := actual_jet_of_fixed_chart_directions g a hT q (z w) (L (R w i)) (L (R w j))
        (hClosedU hw)
      change jetAt ℝ g D T 1 (c.symm (z w))
        ![mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (L (R w i)),
          mfderiv 𝓘(ℝ,E) (𝓡 3) c.symm (z w) (L (R w j))] =
          fderiv ℝ (fun y => chartRead a q y (L (R w j))) (z w) (L (R w i)) -
            chartRead a q (z w) (Gamma g q (z w) (L (R w i)) (L (R w j))) at h
      rw [hRBack w (hClosedU hw) i, hRBack w (hClosedU hw) j, ← hChain] at h
      change jetAt ℝ g D T 1 (c.symm (z w))
        ![e (c.symm (z w)) i, e (c.symm (z w)) j] =
        B (R w i) (R w j) -
          chartRead a q (z w) (L (L.symm (Gamma g q (z w) (L (R w i)) (L (R w j)))))
      rw [L.apply_symm_apply]
      exact h
    have hFlat (i j : Fin 3) : B (b i) (b j) = Jflat w (i,j) :=
      hEval (b i) (b j)
    have hVal (i : Fin 3) : N w (b i) = v w i := rfl
    exact row_perturbation_from_actual_columns B (N w) (v w) (Jnative w) (Jflat w) (R w) (G w)
      C hC (hClosed hw).2 (hGLe w hw) hVal hFlat hNative

end KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation
