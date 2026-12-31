import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalOrbitNativeStrongLimitsKeepTheirActualOverlapReads
import KnotHolonomy.ProofExecution20261113.OriginalOrbitOverlapWeakJetsReturnToTheirActualBaseGauge

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 26000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrbitBaseOverlapHasItsActualSmoothJetApproximation

universe u
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack orbitStageOverlap)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (strongSixOnWindow)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)

private def ExpectedActualOrbitBaseOverlapHasItsSameOrderedSmoothJetApproximation : Prop :=
  ∀ (ν : ℕ) (I : Type u) (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (c : I → E4) (r : I → ℝ) (i j : OrbitIndex ν I) (K W : Set E4)
    (h : E4 → SU2) (A B : Fin 4 → E4 → V)
    (Db : Fin 4 → E4 → Matrix2) (Qb : Fin 4 → Fin 4 → E4 → Matrix2),
    let U := Metric.ball (0 : E4) (1 / 8)
    let chart := orbitStageChart O c r
    let V' := fun q => chart q '' U
    let Ω := V' i ∩ V' j
    let Hb := fun x => (h x : Matrix2)
    (∀ q, 0 < r q) → IsCompact K → K ⊆ Ω → MeasurableSet W → W ⊆ K →
    ContinuousOn Hb Ω → (∀ k, ContinuousOn (A k) Ω ∧ ContinuousOn (B k) Ω) →
    (∀ k x, x ∈ Ω → Db k x = overlapRelativeRow Hb A B k x) →
    MatrixOverlapJet Ω Hb Db Qb →
    ∃ F : ℕ → E4 → Matrix2,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      TendstoUniformlyOn F Hb atTop K ∧
      (∀ k, TendstoUniformlyOn (fun n => D (F n) k) (Db k) atTop K) ∧
      strongSixOnWindow W F Hb ∧
      (∀ k, strongSixOnWindow W (fun n => D (F n) k) (Db k)) ∧
      (∀ l k, strongSixOnWindow W (fun n => D (D (F n) k) l) (Qb l k)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, x ∈ W → ∀ k, ‖D (F n) k x‖ ≤ C ∧ ‖Db k x‖ ≤ C


open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_pulls_its_ordered_second_matrix_rows)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapWeakDerivative)
open OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet (StrongLocalSix)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
  (weakSixLocalDirection the_actual_local_weak_six_jets_have_their_same_compact_window_approximation)
open OriginalOrbitNativeStrongLimitsKeepTheirActualOverlapReads
  (the_actual_strong_six_reads_keep_the_same_affine_pullback)
open OriginalOrbitOverlapWeakJetsReturnToTheirActualBaseGauge
  (the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)

private theorem relative_row_continuousOn {Ω : Set E4} {Hb : E4 → Matrix2}
    {A B : Fin 4 → E4 → V} (hHb : ContinuousOn Hb Ω)
    (hAB : ∀ k, ContinuousOn (A k) Ω ∧ ContinuousOn (B k) Ω) (k : Fin 4) :
    ContinuousOn (overlapRelativeRow Hb A B k) Ω := by
  have hRead : Continuous (matrixRead : V → Matrix2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    let C := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointFiber.endInclusion
      (EuclideanSpace ℂ (Fin 2))
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp
      (C.continuous.clm_apply
        (continuous_const : Continuous (fun _ : V => EuclideanSpace.basisFun (Fin 2) ℂ j)))
  have hMul {f g : E4 → Matrix2} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) :
      ContinuousOn (fun x => f x * g x) Ω := by
    intro x hx
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun l _ =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hf x hx) i) l).mul
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hg x hx) l) j)
  exact (hMul hHb (hRead.comp_continuousOn (hAB k).2)).sub
    (hMul (hRead.comp_continuousOn (hAB k).1) hHb)

private theorem weakSix_of_overlapWeakDerivative {Ω : Set E4} {f g : E4 → Matrix2}
    {k : Fin 4} (h : overlapWeakDerivative Ω f g k) : weakSixLocalDirection Ω f g k :=
  fun φ hφ hSupp hΩ => (h φ hφ hSupp hΩ).2.2

private theorem direction_comp_affine {f : E4 → Matrix2} (hf : Differentiable ℝ f)
    (z : E4) (s : ℝ) (k : Fin 4) :
    D (f ∘ fun x : E4 => z + s • x) k = fun x => s • D f k (z + s • x) := by
  funext x
  have hAffine : HasFDerivAt (fun y : E4 => z + s • y)
      (s • ContinuousLinearMap.id ℝ E4) x :=
    ((hasFDerivAt_id x).const_smul s).const_add z
  have hComp := (hf (z + s • x)).hasFDerivAt.comp x hAffine
  change fderiv ℝ (f ∘ fun y : E4 => z + s • y) x (S4StereographicMetric.basis k) = _
  calc
    _ = ((fderiv ℝ f (z + s • x)).comp (s • ContinuousLinearMap.id ℝ E4))
        (S4StereographicMetric.basis k) :=
      congrArg (fun T : E4 →L[ℝ] Matrix2 => T (S4StereographicMetric.basis k)) hComp.fderiv
    _ = _ := by
      simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        map_smul]
      rfl

private theorem strongSixOnWindow_mono {K W : Set E4} {f : ℕ → E4 → Matrix2}
    {F : E4 → Matrix2} (hWK : W ⊆ K) (h : strongSixOnWindow K f F) :
    strongSixOnWindow W f F := by
  have hle : (volume : Measure E4).restrict W ≤ volume.restrict K :=
    Measure.restrict_mono hWK le_rfl
  obtain ⟨hn, hF, hlim⟩ := h
  exact ⟨fun n => (hn n).mono_measure hle, hF.mono_measure hle,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hle)⟩

private theorem strongSixOnWindow_back {K W Kₙ : Set E4} {f : ℕ → E4 → Matrix2}
    {F : E4 → Matrix2} {back : E4 → E4} (z : E4) (s scale : ℝ) (hs : 0 < s)
    (hAffine : back = fun x => z + s • x)
    (hK : IsCompact K) (hWK : W ⊆ K) (hMaps : MapsTo back K Kₙ)
    (h : strongSixOnWindow Kₙ f F) :
    strongSixOnWindow W (fun n x => scale • f n (back x))
      (fun x => scale • F (back x)) := by
  rw [hAffine] at hMaps ⊢
  have hLocal : StrongLocalSix Kₙ f F :=
    fun L _ hL => strongSixOnWindow_mono hL h
  have hBack := the_actual_strong_six_reads_keep_the_same_affine_pullback
    Matrix2 z s scale K Kₙ id f F hs hMaps tendsto_id hLocal
  exact strongSixOnWindow_mono hWK (hBack K hK Subset.rfl)

theorem the_same_actual_orbit_base_overlap_has_its_ordered_smooth_jet_approximation :
    ExpectedActualOrbitBaseOverlapHasItsSameOrderedSmoothJetApproximation.{u} := by
  intro ν I O c r i j K W h A B Db Qb U chart V' Ω Hb
    hr hK hKΩ _hW hWK hHb hAB hDb hJet
  let back := orbitStageBack O c r i
  let native := orbitStageOverlap O c r i j
  let Kₙ := back '' K
  let s := r i.2
  let z : E4 := O i.1 (c i.2)
  let w : E4 := -(s⁻¹ • z)
  have hs : 0 < s := hr i.2
  have hInv : 0 < s⁻¹ := inv_pos.mpr hs
  have hBack : back = fun x => w + s⁻¹ • x := by
    funext x
    change s⁻¹ • (x - z) = -(s⁻¹ • z) + s⁻¹ • x
    rw [smul_sub, sub_eq_add_neg, add_comm]
  obtain ⟨hNative, _, hChartNative, hBackNative, hLeft, hRight⟩ :=
    the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows ν I O c r i j hr
  change IsOpen native at hNative
  change chart i '' native = Ω at hChartNative
  change back '' Ω = native at hBackNative
  change ∀ x, back (chart i x) = x at hLeft
  change ∀ x, chart i (back x) = x at hRight
  have hChartMaps : MapsTo (chart i) native Ω := by
    intro x hx
    rw [← hChartNative]
    exact mem_image_of_mem (chart i) hx
  have hCompact : IsCompact Kₙ := hK.image (by rw [hBack]; fun_prop)
  have hKNative : Kₙ ⊆ native := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hBackNative]
    exact mem_image_of_mem back (hKΩ hx)
  have hNativeBall : native ⊆ Ball :=
    fun x hx => Metric.ball_subset_ball (by norm_num : (1 : ℝ) / 8 ≤ 1) hx.1
  let Hₙ := Hb ∘ chart i
  let Dₙ := fun k x => s • Db k (chart i x)
  let Qₙ := fun l k x => s^2 • Qb l k (chart i x)
  have hChartCont : Continuous (chart i) := by
    change Continuous (fun x : E4 => z + s • x)
    fun_prop
  have hHₙ : ContinuousOn Hₙ native :=
    hHb.comp hChartCont.continuousOn hChartMaps
  have hDₙ (k : Fin 4) : ContinuousOn (Dₙ k) native := by
    have hCont : ContinuousOn (Db k) Ω :=
      (relative_row_continuousOn hHb hAB k).congr (fun x hx => hDb k x hx)
    exact (hCont.comp hChartCont.continuousOn hChartMaps).const_smul s
  have hJetNative : MatrixOverlapJet native Hₙ Dₙ Qₙ := by
    have hJetChart : MatrixOverlapJet ((chart i) '' native) Hb Db Qb := by
      rwa [hChartNative]
    exact the_actual_affine_overlap_pulls_its_ordered_second_matrix_rows z s native Hb Db Qb
      hs hNative hJetChart.1 hJetChart.2.1 hJetChart.2.2
  obtain ⟨G, hG, hUniform, hUniformD, hStrong, hStrongD, hStrongQ, M, hM, hBound⟩ :=
    the_actual_local_weak_six_jets_have_their_same_compact_window_approximation
      Matrix2 native Kₙ Kₙ Hₙ Dₙ Qₙ hNative hNativeBall hCompact hKNative
      hCompact.measurableSet Subset.rfl hHₙ hDₙ hJetNative.1
      (fun k => ⟨(hJetNative.2.1 k).1,
        weakSix_of_overlapWeakDerivative (hJetNative.2.1 k).2⟩)
      (fun l k => ⟨(hJetNative.2.2 l k).1,
        weakSix_of_overlapWeakDerivative (hJetNative.2.2 l k).2⟩)
  let F := fun n => G n ∘ back
  let e : E4 ≃ₜ E4 := {
    toFun := back
    invFun := chart i
    left_inv := hRight
    right_inv := hLeft
    continuous_toFun := by rw [hBack]; fun_prop
    continuous_invFun := hChartCont }
  have hSmoothBack : ContDiff ℝ ∞ back := by rw [hBack]; fun_prop
  have hFirst (n : ℕ) (k : Fin 4) :
      D (F n) k = fun x => s⁻¹ • D (G n) k (back x) := by
    change D (G n ∘ back) k = _
    simpa only [hBack] using direction_comp_affine
      ((hG n).1.differentiable (by simp)) w s⁻¹ k
  have hSecond (n : ℕ) (l k : Fin 4) :
      D (D (F n) k) l = fun x => (s⁻¹)^2 • D (D (G n) k) l (back x) := by
    have hDiffD : Differentiable ℝ (D (G n) k) := by
      have hSmoothD : ContDiff ℝ ∞ (D (G n) k) :=
        ((hG n).1.fderiv_right (by simp)).clm_apply contDiff_const
      exact hSmoothD.differentiable (by simp)
    have hRow (x : E4) : HasFDerivAt (D (G n) k ∘ back)
        (fderiv ℝ (D (G n) k ∘ back) x) x :=
      ((hDiffD.comp (hSmoothBack.differentiable (by simp))) x).hasFDerivAt
    have hRowBack : D (D (G n) k ∘ back) l =
        fun x => s⁻¹ • D (D (G n) k) l (back x) := by
      simpa only [hBack] using direction_comp_affine hDiffD w s⁻¹ l
    funext x
    rw [hFirst]
    calc
      _ = (s⁻¹ • fderiv ℝ (D (G n) k ∘ back) x) (S4StereographicMetric.basis l) :=
        congrArg (fun T : E4 →L[ℝ] Matrix2 => T (S4StereographicMetric.basis l))
          ((hRow x).const_smul s⁻¹).fderiv
      _ = _ := by
        rw [_root_.smul_apply]
        change s⁻¹ • D (D (G n) k ∘ back) l x = _
        rw [hRowBack]
        simp only [pow_two, smul_smul]
  have hSameValue : Hₙ ∘ back = Hb := by
    funext x
    change Hb (chart i (back x)) = Hb x
    rw [hRight]
  have hSameFirst (k : Fin 4) : (fun x => s⁻¹ • Dₙ k (back x)) = Db k := by
    funext x
    change s⁻¹ • (s • Db k (chart i (back x))) = Db k x
    rw [hRight, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hSameSecond (l k : Fin 4) : (fun x => (s⁻¹)^2 • Qₙ l k (back x)) = Qb l k := by
    funext x
    change (s⁻¹)^2 • (s^2 • Qb l k (chart i (back x))) = Qb l k x
    rw [hRight, smul_smul, ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, one_smul]
  have hFirstSeq (k : Fin 4) :
      (fun n x => s⁻¹ • D (G n) k (back x)) = fun n => D (F n) k :=
    funext fun n => (hFirst n k).symm
  have hSecondSeq (l k : Fin 4) :
      (fun n x => (s⁻¹)^2 • D (D (G n) k) l (back x)) = fun n => D (D (F n) k) l :=
    funext fun n => (hSecond n l k).symm
  have hMaps : MapsTo back K Kₙ := fun x hx => mem_image_of_mem back hx
  refine ⟨F, (fun n => ⟨(hG n).1.comp hSmoothBack, (hG n).2.comp_homeomorph e⟩),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hSameValue]
    exact (hUniform.comp back).mono hMaps
  · intro k
    have hScale : UniformContinuous (fun T : Matrix2 => s⁻¹ • T) :=
      (lipschitzWith_smul s⁻¹).uniformContinuous
    have hScaled := hScale.comp_tendstoUniformlyOn (((hUniformD k).comp back).mono hMaps)
    change TendstoUniformlyOn (fun n x => s⁻¹ • D (G n) k (back x))
      (fun x => s⁻¹ • Dₙ k (back x)) atTop K at hScaled
    rwa [hFirstSeq k, hSameFirst k] at hScaled
  · have hS := strongSixOnWindow_back w s⁻¹ 1 hInv hBack hK hWK hMaps hStrong
    simp only [one_smul] at hS
    change strongSixOnWindow W F (Hₙ ∘ back) at hS
    rwa [hSameValue] at hS
  · intro k
    have hS := strongSixOnWindow_back w s⁻¹ s⁻¹ hInv hBack hK hWK hMaps (hStrongD k)
    rwa [hFirstSeq k, hSameFirst k] at hS
  · intro l k
    have hS := strongSixOnWindow_back w s⁻¹ ((s⁻¹)^2) hInv hBack hK hWK hMaps (hStrongQ l k)
    rwa [hSecondSeq l k, hSameSecond l k] at hS
  · refine ⟨s⁻¹ * M, mul_nonneg hInv.le hM, ?_⟩
    intro n x hx k
    obtain ⟨hGn, hD⟩ := hBound n (back x) (hMaps (hWK hx)) k
    have hDbx := congrFun (hSameFirst k) x
    rw [hFirst, ← hDbx, norm_smul, norm_smul, Real.norm_of_nonneg hInv.le]
    exact ⟨mul_le_mul_of_nonneg_left hGn hInv.le, mul_le_mul_of_nonneg_left hD hInv.le⟩

end KnotHolonomy.ProofExecution20261113.OriginalOrbitBaseOverlapHasItsActualSmoothJetApproximation

