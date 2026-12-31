import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularMetricHasItsActualNormalizedCell
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows

noncomputable section
open Set Function MeasureTheory Manifold Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisMetricHasItsActualNormalizedCell
universe u

def ExpectedWholeB2306 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let E := Model 4;
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ : D → P := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s);
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
    let Γ₀ := originalCoverChristoffelLinear gc;
    let tan := fun (x v : E) => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v;
    let h := fun (x v w : E) => gc.tensor x (tan x v) (tan x w);
    ∃ σ : E → ℝ,
      ContDiffOn ℝ ∞ σ U ∧ (∀ x ∈ U, σ x = 1 ∨ σ x = -1) ∧
      (∀ z : D, σ z.val =
        if 0 < ASDGeometry.orientationForm G (φ z) (fun i => j z (b i))
          then (1 : ℝ) else -1) ∧
      ∀ (x₀ : E), x₀ ∈ U → ∀ ε : ℝ, 0 < ε →
        ∃ (W : Set E) (A : E → E →L[ℝ] E) (A₀ : E ≃L[ℝ] E) (lo hi L : ℝ),
          let f := fun (i : Fin 4) (x : E) => A x (b i);
          let Γ := fun (i j k : Fin 4) (x : E) =>
            h x (fderiv ℝ (f j) x (f i x) + Γ₀ x (f i x) (f j x)) (f k x);
          IsOpen W ∧ x₀ ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
          ContDiffOn ℝ ∞ A U ∧ A₀.toContinuousLinearMap = A x₀ ∧
          (∀ x ∈ closure W, ∀ i j : Fin 4, h x (f i x) (f j x) = if i = j then 1 else 0) ∧
          (∀ x ∈ closure W, 0 < σ x * LinearMap.det (A x).toLinearMap) ∧
          (∀ x ∈ closure W, ‖A₀.symm.toContinuousLinearMap.comp (A x) -
            ContinuousLinearMap.id ℝ E‖ < ε) ∧
          0 < lo ∧ lo ≤ hi ∧ 0 ≤ L ∧
          (∀ x ∈ closure W, lo ≤ ρ x ∧ ρ x ≤ hi) ∧
          (∀ x ∈ closure W, ∀ i j k : Fin 4, |Γ i j k x| ≤ L) ∧
          ∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
            ContDiffOn ℝ ∞ lift U →
            (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
            (∀ q : P, ASDGeometry.hodgeAt G S.metricData.metric q (β q) = β q) →
            ∀ x ∈ W, ∀ i : Fin 6,
              lift x ![f (ASDGeometry.pairFirst i) x, f (ASDGeometry.pairSecond i) x] =
                lift x ![f (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) x,
                  f (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) x]


open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeFrame
  (anchoredFrameEquiv anchoredFrameEquiv_axis same_physical_hodge_in_any_orthonormal_axes
    same_physical_orientation_nonzero_in_any_axes)
open private axisSignEquiv axisSignEquiv_axis chartDerivative_frameAxis
  from KnotHolonomy.ProofExecution20261113.OriginalScalarRegularMetricHasItsActualNormalizedCell
open scoped Matrix Matrix.Norms.Elementwise

open private continuous_reads_agree_on_open_source from KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality

private abbrev E4 := Model 4

private theorem model_chart_source (a x : E4) : x ∈ (extChartAt (𝓡 4) a).source := by
  rw [extChartAt_model_space_eq_id]
  exact mem_univ x

private theorem model_chart_target (a x : E4) : x ∈ (extChartAt (𝓡 4) a).target := by
  rw [extChartAt_model_space_eq_id]
  exact mem_univ x

private theorem model_chart_frame_read (gc : SmoothMetric (n := 4) E4) (a x : E4)
    (i : Fin 4) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) (LocalMetricFrame.frameField gc a i x) =
      ChartSmoothMetricFrame.frameCoeff gc a x i := by
  let F : E4 →L[ℝ] E4 :=
    mfderiv (𝓡 4) 𝓘(ℝ, E4) (fun y : E4 => extChartAt (𝓡 4) a y) x
  have hF : F = ContinuousLinearMap.id ℝ E4 := by
    have hChart : (fun y : E4 => extChartAt (𝓡 4) a y) = id :=
      funext fun y => ext_chart_model_space_apply (𝕜 := ℝ) (x := a) (y := y)
    change mfderiv (𝓡 4) 𝓘(ℝ, E4) (fun y : E4 => extChartAt (𝓡 4) a y) x = _
    rw [hChart, mfderiv_id]
    rfl
  have hSymm : (extChartAt (𝓡 4) a).symm x = x := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  have hField := LocalMetricFrame.frameField_inverseChart gc a x (model_chart_target a x) i
  rw [hSymm] at hField
  have hDir (k : Fin 4) :
      F (chartFrame a x k) = EuclideanSpace.basisFun (Fin 4) ℝ k := by
    have h := chartDerivative_frameAxis a x (model_chart_target a x) k
    rw [hSymm] at h
    exact h
  have hRaw : F (LocalMetricFrame.frameField gc a i x) =
      ChartSmoothMetricFrame.frameCoeff gc a x i := by
    rw [hField, ChartSmoothMetricFrame.nativeFrame_full_value, map_sum]
    simp only [map_smul, hDir]
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (ChartSmoothMetricFrame.frameCoeff gc a x i)
  rw [hF] at hRaw
  exact hRaw

private theorem det_is_basis_read (A : E4 →L[ℝ] E4) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (fun i => A (EuclideanSpace.basisFun (Fin 4) ℝ i)) = A.det := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  change B.det (A.toLinearMap ∘ B) = A.det
  simp only [Module.Basis.det_comp, Module.Basis.det_self, mul_one]

private theorem scalar_top_form_changes_by_det
    (O : E4 [⋀^Fin 4]→L[ℝ] ℝ) (A : E4 →L[ℝ] E4) :
    O (fun i => A (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
      A.det * O (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let v := fun i => A (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have h := congrArg (fun f : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => f v)
    (O.toAlternatingMap.eq_smul_basis_det B)
  change O v = O B * B.det v at h
  rw [det_is_basis_read, mul_comm] at h
  exact h

set_option linter.style.haveILetI false in
/-- A compact cell in the same full-axis metric, with its actual signed frames and connection. -/
theorem the_original_scalar_axis_metric_has_its_actual_normalized_cell :
    ExpectedWholeB2306.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro E b F hG s C U D φ j ρ gc Γ₀ tan h
  obtain ⟨_, hClosure, _, hρSmooth, hρPos, _, σ, hσSmooth, hσChoices, hσRead, _⟩ :=
    OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality S hG s
  refine ⟨σ, hσSmooth, hσChoices, hσRead, ?_⟩
  intro x₀ hx₀ ε hε
  have hOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  let frameRaw (x : E) : E ≃L[ℝ] E :=
    (anchoredFrameEquiv gc x₀ x (model_chart_source x₀ x)).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
  have hRaw (x : E) (i : Fin 4) :
      frameRaw x (b i) = ChartSmoothMetricFrame.frameCoeff gc x₀ x i := by
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      (anchoredFrameEquiv gc x₀ x (model_chart_source x₀ x) (b i)) = _
    rw [show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply (Fin 4) ℝ i,
      anchoredFrameEquiv_axis]
    exact model_chart_frame_read gc x₀ x i
  let d := (frameRaw x₀).toContinuousLinearMap.det
  have hd : d ≠ 0 := (frameRaw x₀).toLinearEquiv.isUnit_det'.ne_zero
  have hσ₀ : σ x₀ ≠ 0 := by
    rcases hσChoices x₀ hx₀ with h₀ | h₀ <;> rw [h₀] <;> norm_num
  let sign : ℝ := if 0 < σ x₀ * d then 1 else -1
  have hSign : sign * sign = 1 := by
    dsimp [sign]
    split <;> norm_num
  let κ (i : Fin 4) : ℝ := if i = 0 then sign else 1
  have hκ (i : Fin 4) : κ i * κ i = 1 := by
    by_cases hi : i = 0
    · simpa only [κ, ite_eq_left hi] using hSign
    · simp only [κ, ite_eq_right hi, mul_one]
  let signedFrame (x : E) : E ≃L[ℝ] E := (axisSignEquiv κ hκ).trans (frameRaw x)
  let A : E → E →L[ℝ] E := fun x => ∑ i : Fin 4,
    (ContinuousLinearMap.smulRightL ℝ E E (EuclideanSpace.proj i))
      (κ i • ChartSmoothMetricFrame.frameCoeff gc x₀ x i)
  let f (i : Fin 4) (x : E) := A x (b i)
  let Γ (i j k : Fin 4) (x : E) :=
    h x (fderiv ℝ (f j) x (f i x) + Γ₀ x (f i x) (f j x)) (f k x)
  have hCoeffSmooth (i : Fin 4) : ContDiff ℝ ∞ (fun x => ChartSmoothMetricFrame.frameCoeff gc x₀ x i) := by
    apply contDiffOn_univ.mp
    exact (ChartSmoothMetricFrame.frameCoeff_smooth gc x₀ i).mono (fun x _ => model_chart_target x₀ x)
  have hASmooth : ContDiff ℝ ∞ A := by
    apply ContDiff.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ E E (EuclideanSpace.proj i)).contDiff.comp
      ((hCoeffSmooth i).const_smul (κ i))
  have hProj (i k : Fin 4) : (EuclideanSpace.proj k : E →L[ℝ] ℝ) (b i) = if k = i then 1 else 0 := by
    rw [show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply (Fin 4) ℝ i]
    change (EuclideanSpace.single i (1 : ℝ)) k = _
    exact PiLp.single_apply 2 ℝ i (1 : ℝ) k
  have hColumn (x : E) (i : Fin 4) :
      f i x = κ i • ChartSmoothMetricFrame.frameCoeff gc x₀ x i := by
    simp only [f, A, sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [Finset.sum_eq_single i]
    · rw [hProj i i, ite_eq_left (rfl : i = i), one_smul]
    · intro k _ hk
      rw [hProj i k, ite_eq_right hk, zero_smul]
    · simp
  have hSigned (x : E) (i : Fin 4) : signedFrame x (b i) = f i x := by
    change frameRaw x (axisSignEquiv κ hκ (b i)) = _
    rw [show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply (Fin 4) ℝ i,
      axisSignEquiv_axis, map_smul, ← EuclideanSpace.basisFun_apply, hRaw, hColumn]
  have hASigned (x : E) : (signedFrame x).toContinuousLinearMap = A x := by
    have hEq : (signedFrame x).toContinuousLinearMap.toLinearMap = (A x).toLinearMap :=
      b.toBasis.ext (hSigned x)
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hEq v
  let A₀ := signedFrame x₀
  have hA₀ : A₀.toContinuousLinearMap = A x₀ := hASigned x₀
  have hFrameSmooth (i : Fin 4) : ContDiff ℝ ∞ (f i) := by
    rw [show f i = fun x => κ i • ChartSmoothMetricFrame.frameCoeff gc x₀ x i from
      funext fun x => hColumn x i]
    exact (hCoeffSmooth i).const_smul (κ i)
  have hON (x : E) (i j : Fin 4) : h x (f i x) (f j x) = if i = j then 1 else 0 := by
    rw [hColumn, hColumn, ← model_chart_frame_read gc x₀ x, ← model_chart_frame_read gc x₀ x]
    change gc.tensor x
      (tan x (κ i • (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) (LocalMetricFrame.frameField gc x₀ i x)))
      (tan x (κ j • (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) (LocalMetricFrame.frameField gc x₀ j x))) = _
    simp only [tan, map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_apply]
    rw [LocalMetricFrame.frameField_pair gc x₀ x (model_chart_source x₀ x) i j]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, smul_eq_mul, mul_one, hκ]
    · simp only [ite_eq_right hij, smul_eq_mul, mul_zero]
  have hProd : (∏ i : Fin 4, κ i) = sign := by simp [κ]
  have hDet : (A x₀).det = sign * d := by
    let B := b.toBasis
    calc
      (A x₀).det = B.det (fun i => A x₀ (b i)) := (det_is_basis_read _).symm
      _ = B.det (fun i => κ i • frameRaw x₀ (b i)) := by
        congr
        funext i
        exact (hColumn x₀ i).trans (congrArg (κ i • ·) (hRaw x₀ i).symm)
      _ = sign * B.det (fun i => frameRaw x₀ (b i)) := by
        rw [B.det.map_smul_univ, hProd, smul_eq_mul]
      _ = sign * d := congrArg (sign * ·) (det_is_basis_read (frameRaw x₀).toContinuousLinearMap)
  let orient (x : E) := σ x * (A x).det
  have hOrient₀ : 0 < orient x₀ := by
    change 0 < σ x₀ * (A x₀).det
    rw [hDet, ← mul_assoc, mul_comm (σ x₀) sign, mul_assoc]
    by_cases ht : 0 < σ x₀ * d
    · simpa only [sign, ite_eq_left ht, one_mul] using ht
    · have ht' : σ x₀ * d < 0 := lt_of_le_of_ne (le_of_not_gt ht) (mul_ne_zero hσ₀ hd)
      simpa only [sign, ite_eq_right ht, neg_one_mul] using neg_pos.mpr ht'
  have hOrientCont : ContinuousAt orient x₀ :=
    ((hσSmooth.continuousOn x₀ hx₀).continuousAt (hOpen.mem_nhds hx₀)).mul
      (ContinuousLinearMap.continuous_det.continuousAt.comp hASmooth.continuous.continuousAt)
  let N : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E E E) A₀.symm.toContinuousLinearMap
  let defect (x : E) := ‖N (A x) - ContinuousLinearMap.id ℝ E‖
  have hDefectCont : ContinuousAt defect x₀ :=
    ((N.continuous.continuousAt.comp hASmooth.continuous.continuousAt).sub continuousAt_const).norm
  have hDefect₀ : N (A x₀) - ContinuousLinearMap.id ℝ E = 0 := by
    rw [← hA₀]
    apply ContinuousLinearMap.ext
    intro v
    change A₀.symm (A₀ v) - v = 0
    rw [ContinuousLinearEquiv.symm_apply_apply, sub_self]
  let good : Set E := {x | x ∈ U ∧ 0 < orient x ∧ defect x < ε}
  have hGood : good ∈ 𝓝 x₀ := by
    have hPos := hOrientCont.tendsto.eventually (Ioi_mem_nhds hOrient₀)
    have hClose : ∀ᶠ x in 𝓝 x₀, defect x < ε :=
      hDefectCont.tendsto.eventually (Iio_mem_nhds (by simpa only [defect, hDefect₀, norm_zero] using hε))
    filter_upwards [hOpen.mem_nhds hx₀, hPos, hClose] with x hx hp hc
    exact ⟨hx, hp, hc⟩
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hGood
  let W := Metric.ball x₀ (r / 2)
  have hW : IsOpen W := Metric.isOpen_ball
  have hx₀W : x₀ ∈ W := Metric.mem_ball_self (by positivity)
  have hWGood : closure W ⊆ good :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hBall)
  have hWU : closure W ⊆ U := fun x hx => (hWGood hx).1
  have hWC : IsCompact (closure W) := (isCompact_closedBall x₀ (r / 2)).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall
  have hNonempty : (closure W).Nonempty := ⟨x₀, subset_closure hx₀W⟩
  obtain ⟨lo, hlo, hLo⟩ := hWC.exists_isMinOn hNonempty hρSmooth.continuous.continuousOn
  obtain ⟨hi, hhi, hHi⟩ := hWC.exists_isMaxOn hNonempty hρSmooth.continuous.continuousOn
  let coeff (x : E) : Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k => Γ i j k x
  have hΓSmooth (i j k : Fin 4) : ContDiff ℝ ∞ (Γ i j k) := by
    have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ (f j) x (f i x)) :=
      ((hFrameSmooth j).fderiv_right (m := ∞) (by simp)).clm_apply (hFrameSmooth i)
    have hc : ContDiff ℝ ∞ (fun x => Γ₀ x (f i x) (f j x)) :=
      ((original_cover_christoffel_linear_smooth gc).clm_apply (hFrameSmooth i)).clm_apply (hFrameSmooth j)
    change ContDiff ℝ ∞ (fun x => h x
      (fderiv ℝ (f j) x (f i x) + Γ₀ x (f i x) (f j x)) (f k x))
    simp_rw [show ∀ x v w, h x v w = originalCoverMetricLinear gc x v w from
      fun x v w => (original_cover_metric_linear_value gc x v w).symm]
    exact ((original_cover_metric_linear_smooth gc).clm_apply (hd.add hc)).clm_apply (hFrameSmooth k)
  have hCoeff : Continuous coeff :=
    continuous_pi (fun i => continuous_pi (fun j => continuous_pi (fun k => (hΓSmooth i j k).continuous)))
  obtain ⟨bnd, hbnd, hMax⟩ := hWC.exists_isMaxOn hNonempty hCoeff.norm.continuousOn
  refine ⟨W, A, A₀, ρ lo, ρ hi, ‖coeff bnd‖, hW, hx₀W, hWC, hWU, hASmooth.contDiffOn, hA₀,
    (fun x _ => hON x), (fun x hx => (hWGood hx).2.1), (fun x hx => (hWGood hx).2.2),
    hρPos lo, hLo hhi, norm_nonneg _, (fun x hx => ⟨hLo hx, hHi hx⟩), ?_, ?_⟩
  · intro x hx i j k
    calc
      |Γ i j k x| = ‖coeff x i j k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖coeff x i j‖ := norm_le_pi_norm (coeff x i j) k
      _ ≤ ‖coeff x i‖ := norm_le_pi_norm (coeff x i) j
      _ ≤ ‖coeff x‖ := norm_le_pi_norm (coeff x) i
      _ ≤ ‖coeff bnd‖ := hMax hx
  intro β lift hLiftSmooth hLift hSelf
  let v (i : Fin 6) (x : E) : Fin 2 → E :=
    ![f (ASDGeometry.pairFirst i) x, f (ASDGeometry.pairSecond i) x]
  let read (i : Fin 6) (x : E) := lift x (v i x)
  have hRead (i : Fin 6) : ContinuousOn (read i) W := by
    have hv : Continuous (v i) := by
      apply continuous_pi
      intro k
      fin_cases k
      · exact (hFrameSmooth (ASDGeometry.pairFirst i)).continuous
      · exact (hFrameSmooth (ASDGeometry.pairSecond i)).continuous
    have hLiftW := hLiftSmooth.continuousOn.mono
      (show W ⊆ U from subset_closure.trans hWU)
    exact hLiftW.eval hv.continuousOn
  have hOff (i : Fin 6) : EqOn (read i) (read (ASDGeometry.complementaryPair i)) (W ∩ D) := by
    intro x hx
    let z : D := ⟨x, hx.2⟩
    let T := actualOriginalCoverNativeFrameEquiv S hG s z
    let e := (signedFrame x).trans T
    have hT (y : E) : T y = j z y := rfl
    have hE (k : Fin 4) : e (EuclideanSpace.single k 1) = j z (f k x) := by
      change T (signedFrame x (EuclideanSpace.single k 1)) = _
      rw [← EuclideanSpace.basisFun_apply, hSigned, hT]
    have hPair (k l : Fin 4) : S.metricData.metric.tensor (φ z)
        (e (EuclideanSpace.single k 1)) (e (EuclideanSpace.single l 1)) =
          if k = l then 1 else 0 := by
      rw [hE, hE]
      calc
        _ = h x (f k x) (f l x) :=
          actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z (f k x) (f l x)
        _ = _ := hON x k l
    let O : E [⋀^Fin 4]→L[ℝ] ℝ :=
      (ASDGeometry.orientationForm G (φ z)).compContinuousLinearMap T.toContinuousLinearMap
    let baseOrientation := O b
    have hBaseValue : baseOrientation = ASDGeometry.orientationForm G (φ z) (fun i => j z (b i)) := rfl
    have hBase : baseOrientation ≠ 0 := by
      rw [hBaseValue]
      have h := same_physical_orientation_nonzero_in_any_axes G (φ z) T
      have hAxes : (fun k => T (EuclideanSpace.single k 1)) = fun k => j z (b k) := by
        funext k
        have hb : b k = EuclideanSpace.single k 1 := EuclideanSpace.basisFun_apply (Fin 4) ℝ k
        exact (congrArg T hb.symm).trans (hT (b k))
      rw [hAxes] at h
      exact h
    have hScale :
        ASDGeometry.orientationForm G (φ z) (fun k => e (EuclideanSpace.single k 1)) =
          (A x).det * baseOrientation := by
      rw [← hASigned]
      change O (fun k => signedFrame x (EuclideanSpace.single k 1)) =
        (signedFrame x).toContinuousLinearMap.det * O b
      have h := scalar_top_form_changes_by_det O (signedFrame x).toContinuousLinearMap
      have hAxes : (fun k => (signedFrame x).toContinuousLinearMap (EuclideanSpace.basisFun (Fin 4) ℝ k)) =
          fun k => signedFrame x (EuclideanSpace.single k 1) := by
        funext k
        exact congrArg (signedFrame x) (EuclideanSpace.basisFun_apply (Fin 4) ℝ k)
      rw [hAxes] at h
      exact h
    have hSignRead : σ x = if 0 < baseOrientation then (1 : ℝ) else -1 := by
      rw [hBaseValue]
      exact hσRead z
    have hPos : 0 < ASDGeometry.orientationForm G (φ z) (fun k => e (EuclideanSpace.single k 1)) := by
      rw [hScale]
      have hp : 0 < σ x * (A x).det := (hWGood (subset_closure hx.1)).2.1
      rw [hSignRead] at hp
      by_cases hb : 0 < baseOrientation
      · exact mul_pos (by simpa only [ite_eq_left hb, one_mul] using hp) hb
      · have hbn : baseOrientation < 0 := lt_of_le_of_ne (le_of_not_gt hb) hBase
        exact mul_pos_of_neg_of_neg (by simpa only [ite_eq_right hb, neg_one_mul, neg_pos] using hp) hbn
    let vv (k : Fin 6) : Fin 2 → TangentSpace (𝓡 4) (φ z) :=
      ![e (EuclideanSpace.single (ASDGeometry.pairFirst k) 1),
        e (EuclideanSpace.single (ASDGeometry.pairSecond k) 1)]
    have hRows : ASDGeometry.hodgeAt G S.metricData.metric (φ z) (β (φ z)) (vv i) =
        (if 0 < ASDGeometry.orientationForm G (φ z) (fun k => e (EuclideanSpace.single k 1))
          then (1 : ℝ) else -1) • β (φ z) (vv (ASDGeometry.complementaryPair i)) :=
      same_physical_hodge_in_any_orthonormal_axes G S.metricData.metric (φ z) e (β (φ z)) hPair i
    have hLiftRead (k : Fin 6) : read k x = β (φ z) (vv k) := by
      change lift z.val (v k x) = _
      rw [hLift z (v k x)]
      apply congrArg (β (φ z))
      funext a
      fin_cases a
      · exact (hE (ASDGeometry.pairFirst k)).symm
      · exact (hE (ASDGeometry.pairSecond k)).symm
    rw [hSelf (φ z), ite_eq_left hPos, one_smul] at hRows
    exact (hLiftRead i).trans (hRows.trans (hLiftRead (ASDGeometry.complementaryPair i)).symm)
  have hDense : W ⊆ closure (W ∩ D) := by
    intro x hx
    apply hW.inter_closure
    exact ⟨hx, hClosure.symm ▸ subset_closure (hWU (subset_closure hx))⟩
  intro x hx i
  exact continuous_reads_agree_on_open_source hW hDense (hRead i)
    (hRead (ASDGeometry.complementaryPair i)) (hOff i) hx

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisMetricHasItsActualNormalizedCell
