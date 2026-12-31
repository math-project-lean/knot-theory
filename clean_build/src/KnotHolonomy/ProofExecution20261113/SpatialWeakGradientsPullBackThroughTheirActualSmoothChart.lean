import KnotHolonomy.ProofExecution20261113.SpatialWeakScalarGradientsHaveTheirActualSmoothApproximation
import KnotHolonomy.ProofExecution20261113.SpatialSmoothChartOverlapsBoundTheirActualMeasurePullback
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialWeakGradientsPullBackThroughTheirActualSmoothChart

def ExpectedWholeB2428 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (T : OpenPartialHomeomorph E E),
    ContDiffOn ℝ ∞ T T.source → ContDiffOn ℝ ∞ T.symm T.target →
    ∀ (O W : Set E), IsOpen O → IsCompact (closure O) → O ⊆ T.target →
      IsOpen W → W ⊆ T.source →
      let ν := μ.restrict O
      let sourceVolume := μ.restrict W
      ∀ (f : E → ℝ) (u : Lp E 2 ν) (v : Lp E 2 sourceVolume), ContinuousOn f O →
        (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i : Fin 3,
            Integrable (fun y => f y * D i φ y) ν ∧
            Integrable (fun y => u y i * φ y) ν ∧
            (∫ y, f y * D i φ y ∂ν) = -(∫ y, u y i * φ y ∂ν)) →
        (∀ᵐ x ∂sourceVolume, T x ∈ O → ∀ i : Fin 3,
          v x i = ∑ j : Fin 3, u (T x) j * (fderiv ℝ T x (basis i)) j) →
        ∀ a ∈ W, T a ∈ O →
          ∃ r : ℝ, 0 < r ∧ Metric.closedBall a r ⊆ W ∧
            MapsTo T (Metric.closedBall a r) O ∧
            let B := Metric.ball a r
            ContinuousOn (fun x => f (T x)) B ∧
            ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
              ∀ i : Fin 3,
                Integrable (fun x => f (T x) * D i φ x) sourceVolume ∧
                Integrable (fun x => v x i * φ x) sourceVolume ∧
                (∫ x, f (T x) * D i φ x ∂sourceVolume) = -(∫ x, v x i * φ x ∂sourceVolume)


open Function Filter
open scoped Topology

set_option Elab.async false
set_option maxHeartbeats 4200000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev volume3 : Measure E3 := volume
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev partialRead (i : Fin 3) (g : E3 → ℝ) (x : E3) := fderiv ℝ g x (basis3 i)

private theorem ae_pullback {μ ν : Measure E3} {T : E3 → E3} {c : ℝ≥0∞}
    (hT : AEMeasurable T μ) (hBound : Measure.map T μ ≤ c • ν)
    {P : E3 → Prop} (h : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (T x) :=
  ae_of_ae_map hT ((Measure.absolutelyContinuous_of_le_smul hBound).ae_le h)

private theorem ae_pullback_eq {μ ν : Measure E3} {T : E3 → E3} {c : ℝ≥0∞}
    (hT : AEMeasurable T μ) (hBound : Measure.map T μ ≤ c • ν)
    {f g : E3 → ℝ} (h : f =ᵐ[ν] g) : (f ∘ T) =ᵐ[μ] (g ∘ T) :=
  ae_pullback hT hBound h

private theorem exists_lp_pullback {μ ν : Measure E3} {T : E3 → E3} {c : ℝ≥0∞}
    (hT : AEMeasurable T μ) (hc : c ≠ ⊤) (hBound : Measure.map T μ ≤ c • ν) :
    ∃ A : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ, ∀ q, ⇑(A q) =ᵐ[μ] fun x => q (T x) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let Tm := hT.mk T
  have hTm : T =ᵐ[μ] Tm := hT.ae_eq_mk
  have hPres : MeasurePreserving Tm μ (Measure.map T μ) :=
    ⟨hT.measurable_mk, (Measure.map_congr hTm).symm⟩
  let resize : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 (Measure.map T μ) := Lp.LpToLpOfMeasureLeSMul hc hBound
  let transport : Lp ℝ 2 (Measure.map T μ) →L[ℝ] Lp ℝ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ Tm hPres).toContinuousLinearMap
  refine ⟨transport.comp resize, fun q => ?_⟩
  have hResize : ⇑(resize q) =ᵐ[Measure.map T μ] ⇑q := Lp.coeFn_LpToLpOfMeasureLeSMul hc hBound q
  have hAt := hPres.quasiMeasurePreserving.ae_eq_comp hResize
  change ⇑(Lp.compMeasurePreserving Tm hPres (resize q)) =ᵐ[μ] fun x => q (T x)
  exact (Lp.coeFn_compMeasurePreserving (resize q) hPres).trans
    (hAt.trans (hTm.symm.mono fun x hx => congrArg (⇑q) hx))

private theorem integral_restrict_eq_of_zero_off {S : Set E3} (hS : MeasurableSet S)
    (ν : Measure E3) (g : E3 → ℝ) (hg : ∀ x ∉ S, g x = 0) :
    (∫ x, g x ∂ν.restrict S) = ∫ x, g x ∂ν := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hg x hx]

private theorem local_mul_continuous {S : Set E3} (hS : IsOpen S) {g w : E3 → ℝ}
    (hg : ContinuousOn g S) (hw : Continuous w) (hwS : tsupport w ⊆ S) :
    Continuous (fun x => g x * w x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ S
  · exact ((hg x hx).continuousAt (hS.mem_nhds hx)).mul hw.continuousAt
  · have hOutside : x ∈ (tsupport w)ᶜ := fun h => hx (hwS h)
    have hNear : ∀ᶠ y in 𝓝 x, y ∉ tsupport w := (isClosed_tsupport w).isOpen_compl.mem_nhds hOutside
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    exact hNear.mono fun y hy => by simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero]

private theorem local_mul_integrable {S : Set E3} (hS : IsOpen S) {g w : E3 → ℝ}
    (hg : ContinuousOn g S) (hw : Continuous w) (hwc : HasCompactSupport w)
    (hwS : tsupport w ⊆ S) : Integrable (fun x => g x * w x) volume3 :=
  (local_mul_continuous hS hg hw hwS).integrable_of_hasCompactSupport hwc.mul_left

private theorem partial_test_data {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (i : Fin 3) : Continuous (partialRead i φ) ∧ HasCompactSupport (partialRead i φ) ∧
      tsupport (partialRead i φ) ⊆ tsupport φ :=
  ⟨((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous,
    hφc.fderiv_apply ℝ (basis3 i), tsupport_fderiv_apply_subset ℝ (basis3 i)⟩

private theorem local_smooth_ibp {S : Set E3} (hS : IsOpen S) {g φ : E3 → ℝ}
    (hg : ContDiffOn ℝ ∞ g S) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφS : tsupport φ ⊆ S) (i : Fin 3) :
    (∫ x in S, g x * partialRead i φ x) = -(∫ x in S, partialRead i g x * φ x) := by
  obtain ⟨hDcont, hDc, hDS⟩ := partial_test_data hφ hφc i
  have hDg : ContinuousOn (partialRead i g) S :=
    (hg.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const
  have h1 := local_mul_integrable hS hDg hφ.continuous hφc hφS
  have h2 := local_mul_integrable hS hg.continuousOn hDcont hDc (hDS.trans hφS)
  have h3 := local_mul_integrable hS hg.continuousOn hφ.continuous hφc hφS
  have hgAt (x : E3) (hx : x ∈ tsupport φ) : DifferentiableAt ℝ g x :=
    ((hg x (hφS hx)).contDiffAt (hS.mem_nhds (hφS hx))).differentiableAt (by simp)
  have hEq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := basis3 i) (μ := volume3) h1 h2 h3 hgAt (fun x _ => hφ.differentiable (by simp) x)
  rw [integral_restrict_eq_of_zero_off hS.measurableSet _ _ (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφS (hDS h))), mul_zero]),
    integral_restrict_eq_of_zero_off hS.measurableSet _ _ (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφS h)), mul_zero])]
  exact hEq

private theorem lp_two_norm_as_integral {η : Measure E3} (q : Lp ℝ 2 η) :
    ‖q‖ = (∫ x, ‖q x‖ ^ (2 : ℝ) ∂η) ^ (1 / (2 : ℝ)) := by
  have h0 : 0 ≤ ∫ x, ‖q x‖ ^ (2 : ℝ) ∂η :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, (Lp.memLp q).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hTwo, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), one_div]

private def testPairing {η : Measure E3} {w : E3 → ℝ} (hw : MemLp w 2 η) : Lp ℝ 2 η →L[ℝ] ℝ := by
  have hInt (q : Lp ℝ 2 η) : Integrable (fun x => q x * w x) η := (Lp.memLp q).integrable_mul hw
  let P : Lp ℝ 2 η →ₗ[ℝ] ℝ :=
    { toFun := fun q => ∫ x, q x * w x ∂η
      map_add' := fun q q' => by
        change (∫ x, (q + q') x * w x ∂η) = (∫ x, q x * w x ∂η) + (∫ x, q' x * w x ∂η)
        rw [← integral_add (hInt q) (hInt q')]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add q q'] with x hx
        change (q + q') x * w x = q x * w x + q' x * w x
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c q => by
        change (∫ x, (c • q) x * w x ∂η) = c * ∫ x, q x * w x ∂η
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c q] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  let A := (∫ x, ‖w x‖ ^ (2 : ℝ) ∂η) ^ (1 / (2 : ℝ))
  refine P.mkContinuous A fun q => ?_
  have hq' : MemLp (⇑q) (ENNReal.ofReal (2 : ℝ)) η := by simpa using Lp.memLp q
  have hw' : MemLp w (ENNReal.ofReal (2 : ℝ)) η := by simpa using hw
  have hHolder : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  change ‖∫ x, q x * w x ∂η‖ ≤ A * ‖q‖
  calc
    _ ≤ ∫ x, ‖q x * w x‖ ∂η := norm_integral_le_integral_norm _
    _ = ∫ x, ‖q x‖ * ‖w x‖ ∂η := by simp only [norm_mul]
    _ ≤ (∫ x, ‖q x‖ ^ (2 : ℝ) ∂η) ^ (1 / (2 : ℝ)) * A :=
      integral_mul_norm_le_Lp_mul_Lq hHolder hq' hw'
    _ = A * ‖q‖ := by rw [← lp_two_norm_as_integral q, mul_comm]

private theorem testPairing_eq_of_ae {η : Measure E3} {w g : E3 → ℝ} (hw : MemLp w 2 η)
    (q : Lp ℝ 2 η) (hg : g =ᵐ[η] ⇑q) : testPairing hw q = ∫ x, g x * w x ∂η :=
  integral_congr_ae (hg.symm.mono fun x hx => congrArg (· * w x) hx)

private theorem sum_testPairing_eq {η : Measure E3} {φ g : E3 → ℝ} (b : Fin 3 → E3 → ℝ)
    (hMem : ∀ j, MemLp (fun x => b j x * φ x) 2 η) (q : Fin 3 → Lp ℝ 2 η)
    (hRead : ∀ᵐ x ∂η, g x = ∑ j : Fin 3, q j x * b j x) :
    (∑ j : Fin 3, testPairing (hMem j) (q j)) = ∫ x, g x * φ x ∂η := by
  calc
    _ = ∑ j : Fin 3, ∫ x, q j x * (b j x * φ x) ∂η := rfl
    _ = ∫ x, ∑ j : Fin 3, q j x * (b j x * φ x) ∂η :=
      (integral_finsetSum _ fun j _ => (Lp.memLp (q j)).integrable_mul (hMem j)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hRead] with x hx
      rw [hx, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)

private theorem chain_partial {T : E3 → E3} {F : E3 → ℝ} {x : E3}
    (hT : DifferentiableAt ℝ T x) (hF : DifferentiableAt ℝ F (T x)) (i : Fin 3) :
    partialRead i (F ∘ T) x =
      ∑ j : Fin 3, partialRead j F (T x) * (fderiv ℝ T x (basis3 i)) j := by
  let d := fderiv ℝ T x (basis3 i)
  have hd : (∑ j : Fin 3, d j • basis3 j) = d := by
    simpa only [EuclideanSpace.basisFun_repr] using basis3.sum_repr d
  change fderiv ℝ (F ∘ T) x (basis3 i) = ∑ j : Fin 3, partialRead j F (T x) * d j
  rw [fderiv_comp x hF hT, ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (T x) d = _
  calc
    fderiv ℝ F (T x) d = fderiv ℝ F (T x) (∑ j : Fin 3, d j • basis3 j) :=
      congrArg (fderiv ℝ F (T x)) hd.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, partialRead, mul_comm]

theorem the_spatial_weak_gradients_pull_back_through_their_actual_smooth_chart
    : ExpectedWholeB2428 := by
  classical
  intro T hT hTs O W hO hOCompact hOT hW hWS ν sourceVolume f u v hf hWeak hCov a ha hTa
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp hO (T a) hTa
  let s := δ / 4
  have hs : 0 < s := by
    dsimp [s]
    positivity
  let A := Metric.ball (T a) s
  have hTargetClosed : Metric.closedBall (T a) (2 * s) ⊆ O :=
    (Metric.closedBall_subset_ball (by dsimp [s]; linarith)).trans hδO
  have hAO : A ⊆ O :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      hTargetClosed
  have hTaCont : ContinuousAt T a :=
    (hT.continuousOn a (hWS ha)).continuousAt (T.open_source.mem_nhds (hWS ha))
  have hNear : W ∩ T ⁻¹' A ∈ 𝓝 a :=
    inter_mem (hW.mem_nhds ha) (hTaCont.preimage_mem_nhds (Metric.ball_mem_nhds _ hs))
  obtain ⟨ρ, hρ, hρNear⟩ := Metric.mem_nhds_iff.mp hNear
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hClosedNear : Metric.closedBall a r ⊆ W ∩ T ⁻¹' A :=
    (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρNear
  have hClosedW : Metric.closedBall a r ⊆ W := fun _ hx => (hClosedNear hx).1
  have hClosedA : MapsTo T (Metric.closedBall a r) A := fun _ hx => (hClosedNear hx).2
  refine ⟨r, hr, hClosedW, fun _ hx => hAO (hClosedA hx), ?_⟩
  let B := Metric.ball a r
  let μB := volume3.restrict B
  let μA := volume3.restrict A
  have hBW : B ⊆ W := Metric.ball_subset_closedBall.trans hClosedW
  have hBSrc : B ⊆ T.source := hBW.trans hWS
  have hBA : MapsTo T B A := fun _ hx => hClosedA (Metric.ball_subset_closedBall hx)
  have hTB : ContDiffOn ℝ ∞ T B := hT.mono hBSrc
  have hFC : ContinuousOn (fun x => f (T x)) B :=
    hf.comp hTB.continuousOn (fun _ hx => hAO (hBA hx))
  refine ⟨hFC, ?_⟩
  obtain ⟨fA, uA, F, seq, jet, hfA, huA, hFS, hseq, hjet, hlSeq, hlJet⟩ :=
    KnotHolonomy.ProofExecution20261113.SpatialWeakScalarGradientsHaveTheirActualSmoothApproximation.the_spatial_weak_scalar_gradients_have_their_actual_smooth_approximation O hO hOCompact f u hf hWeak (T a) s hs hTargetClosed
  obtain ⟨_hVopen, hTmeas, D, hD1, hDT, _hinv, hDom⟩ :=
    KnotHolonomy.ProofExecution20261113.SpatialSmoothChartOverlapsBoundTheirActualMeasurePullback.the_spatial_smooth_chart_overlaps_bound_their_actual_measure_pullback T hT hTs a r hr (hClosedW.trans hWS)
  have hImg : T '' B ⊆ A := image_subset_iff.mpr hBA
  have hMeasures : volume3.restrict (T '' B) ≤ μA := Measure.restrict_mono_set volume3 hImg
  have hDom' : Measure.map T μB ≤ ENNReal.ofReal D • μA :=
    hDom.trans (Measure.le_iff'.2 fun C => by
      rw [Measure.smul_apply, Measure.smul_apply]
      exact mul_le_mul_of_nonneg_left (hMeasures C) zero_le)
  obtain ⟨pull, hPull⟩ := exists_lp_pullback hTmeas ENNReal.ofReal_ne_top hDom'
  have hRepF : (fun x => f (T x)) =ᵐ[μB] ⇑(pull fA) :=
    (ae_pullback_eq hTmeas hDom' hfA).trans (hPull fA).symm
  have hRepU (j : Fin 3) : (fun x => u (T x) j) =ᵐ[μB] ⇑(pull (uA j)) :=
    (ae_pullback_eq hTmeas hDom' (huA j)).trans (hPull (uA j)).symm
  have hRepSeq (n : ℕ) : (F n ∘ T) =ᵐ[μB] ⇑(pull (seq n)) :=
    (ae_pullback_eq hTmeas hDom' (hseq n)).trans (hPull (seq n)).symm
  have hRepJet (n : ℕ) (j : Fin 3) :
      (fun x => partialRead j (F n) (T x)) =ᵐ[μB] ⇑(pull (jet n j)) :=
    (ae_pullback_eq hTmeas hDom' (hjet n j)).trans
      (hPull (jet n j)).symm
  have hPullSeq : Tendsto (fun n => pull (seq n)) atTop (𝓝 (pull fA)) :=
    pull.continuous.continuousAt.tendsto.comp hlSeq
  have hPullJet (j : Fin 3) : Tendsto (fun n => pull (jet n j)) atTop (𝓝 (pull (uA j))) :=
    pull.continuous.continuousAt.tendsto.comp (hlJet j)
  intro φ hφ hφc hφB i
  obtain ⟨hDcont, hDc, hDs⟩ := partial_test_data hφ hφc i
  let b (j : Fin 3) (x : E3) := (fderiv ℝ T x (basis3 i)) j
  have hφMem : MemLp φ 2 sourceVolume :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).mono_measure Measure.restrict_le_self
  let proj : E3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have hvInt : Integrable (fun x => v x i * φ x) sourceVolume :=
    (proj.comp_memLp v).integrable_mul hφMem
  have hfInt : Integrable (fun x => f (T x) * partialRead i φ x) sourceVolume :=
    (local_mul_integrable Metric.isOpen_ball hFC hDcont hDc (hDs.trans hφB)).mono_measure
      Measure.restrict_le_self
  refine ⟨hfInt, hvInt, ?_⟩
  have hDφMem : MemLp (partialRead i φ) 2 μB :=
    (hDcont.memLp_of_hasCompactSupport hDc).mono_measure Measure.restrict_le_self
  let : IsFiniteMeasure μB := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall a r).measure_lt_top⟩
  have hCoeffC (j : Fin 3) : ContinuousOn (b j) B := by
    have hFderiv : ContinuousOn (fderiv ℝ (T : E3 → E3)) B :=
      hTB.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
    have hOfBasis : ContinuousOn (fun x => fderiv ℝ (T : E3 → E3) x (basis3 i)) B :=
      hFderiv.clm_apply continuousOn_const
    let coord : E3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
    exact coord.continuous.comp_continuousOn hOfBasis
  have hCoeffBound (j : Fin 3) (x : E3) (hx : x ∈ B) : ‖b j x‖ ≤ D :=
    calc
      _ ≤ ‖fderiv ℝ T x (basis3 i)‖ := PiLp.norm_apply_le (fderiv ℝ T x (basis3 i)) j
      _ ≤ ‖fderiv ℝ T x‖ * ‖basis3 i‖ := (fderiv ℝ T x).le_opNorm (basis3 i)
      _ ≤ D := by simpa only [basis3.norm_eq_one, mul_one] using hDT x (Metric.ball_subset_closedBall hx)
  obtain ⟨M, hM⟩ := hφc.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hφBound (x : E3) : ‖φ x‖ ≤ max M 0 := by
    by_cases h : x ∈ tsupport φ
    · exact (hM x h).trans (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport h, norm_zero]
      exact le_max_right M 0
  have hBMeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hMem (j : Fin 3) : MemLp (fun x => b j x * φ x) 2 μB := by
    apply MemLp.of_bound
      (local_mul_continuous Metric.isOpen_ball (hCoeffC j) hφ.continuous hφB).aestronglyMeasurable
      (D * max M 0)
    filter_upwards [ae_restrict_mem hBMeas (μ := volume3)] with x hx
    rw [norm_mul]
    exact mul_le_mul (hCoeffBound j x hx) (hφBound x) (norm_nonneg _) (by linarith)
  have hFnOn (n : ℕ) : ContDiffOn ℝ ∞ (F n ∘ T) B :=
    (hFS n).contDiffOn.comp hTB (mapsTo_univ _ _)
  have hChain (n : ℕ) (x : E3) (hx : x ∈ B) :
      partialRead i (F n ∘ T) x = ∑ j : Fin 3, partialRead j (F n) (T x) * b j x :=
    chain_partial ((hTB x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx) |>.differentiableAt (by simp))
      ((hFS n).differentiable (by simp) (T x)) i
  have hReadDerivative (n : ℕ) :
      ∀ᵐ x ∂μB, partialRead i (F n ∘ T) x = ∑ j : Fin 3, pull (jet n j) x * b j x := by
    filter_upwards [ae_restrict_mem hBMeas (μ := volume3),
      ae_all_iff.mpr (fun j => hRepJet n j)] with x hx hRead
    rw [hChain n x hx]
    exact Finset.sum_congr rfl (fun j _ => congrArg (· * b j x) (hRead j))
  have hReadOriginal : ∀ᵐ x ∂μB, v x i = ∑ j : Fin 3, pull (uA j) x * b j x := by
    filter_upwards [ae_restrict_mem hBMeas (μ := volume3),
      ae_mono (Measure.restrict_mono_set volume3 hBW) hCov,
      ae_all_iff.mpr hRepU] with x hx hCovx hRead
    rw [hCovx (hAO (hBA hx)) i]
    exact Finset.sum_congr rfl (fun j _ => congrArg (· * b j x) (hRead j))
  let left (n : ℕ) := testPairing hDφMem (pull (seq n))
  let right (n : ℕ) := ∑ j : Fin 3, testPairing (hMem j) (pull (jet n j))
  let leftLimit := testPairing hDφMem (pull fA)
  let rightLimit := ∑ j : Fin 3, testPairing (hMem j) (pull (uA j))
  have hEq (n : ℕ) : left n = -right n := by
    dsimp only [left, right]
    rw [testPairing_eq_of_ae hDφMem _ (hRepSeq n), sum_testPairing_eq b hMem _ (hReadDerivative n)]
    exact local_smooth_ibp Metric.isOpen_ball (hFnOn n) hφ hφc hφB i
  have hLimLeft : Tendsto left atTop (𝓝 leftLimit) :=
    (testPairing hDφMem).continuous.continuousAt.tendsto.comp hPullSeq
  have hLimRight : Tendsto right atTop (𝓝 rightLimit) :=
    tendsto_finsetSum Finset.univ (fun j _ =>
      (testPairing (hMem j)).continuous.continuousAt.tendsto.comp (hPullJet j))
  have hLimEq : leftLimit = -rightLimit :=
    tendsto_nhds_unique hLimLeft (hLimRight.neg.congr fun n => (hEq n).symm)
  have hOriginalOnB : (∫ x, f (T x) * partialRead i φ x ∂μB) = -(∫ x, v x i * φ x ∂μB) :=
    calc
      _ = leftLimit := (testPairing_eq_of_ae hDφMem _ hRepF).symm
      _ = -rightLimit := hLimEq
      _ = _ := congrArg Neg.neg (sum_testPairing_eq b hMem _ hReadOriginal)
  have hSourceRestrict : sourceVolume.restrict B = μB := Measure.restrict_restrict_of_subset hBW
  have hZeroD (x : E3) (hx : x ∉ B) : f (T x) * partialRead i φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφB (hDs h))), mul_zero]
  have hZeroφ (x : E3) (hx : x ∉ B) : v x i * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφB h)), mul_zero]
  rw [← integral_restrict_eq_of_zero_off hBMeas sourceVolume _ hZeroD,
    ← integral_restrict_eq_of_zero_off hBMeas sourceVolume _ hZeroφ, hSourceRestrict]
  exact hOriginalOnB

end KnotHolonomy.ProofExecution20261113.SpatialWeakGradientsPullBackThroughTheirActualSmoothChart
