import KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorTransitionsHaveTheirActualFirstDerivative
import KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereChartsBuildTheirSameNativeSU2Connection

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorTransitionsGlueTheirSamePhysicalConnection

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative overlapRelativeRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values)
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows (actualTransitionDerivative)
open OriginalExhaustedSeparatorTransitionsHaveTheirActualFirstDerivative
  (the_same_exhausted_separator_transitions_have_their_actual_first_derivative)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_charts_identify_their_common_point)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open private affine_pull_ae from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

private theorem d203_affine_continuous (z : E4) (r : ℝ) :
    Continuous (fun x : E4 => z + r • x) := by fun_prop

private theorem d203_tendsto_matrix_mul {f g : ℕ → Matrix2} {F G : Matrix2}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun n => f n * g n) atTop (𝓝 (F * G)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun k _ =>
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) k)).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg k) j)

private theorem d203_continuousOn_matrix_mul {W : Set E4} {f g : E4 → Matrix2}
    (hf : ContinuousOn f W) (hg : ContinuousOn g W) :
    ContinuousOn (fun x => f x * g x) W := by
  intro x hx
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun k _ =>
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hf x hx) i) k)).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hg x hx) k) j)

private theorem d203_color_read_continuousOn {W : Set E4} {a : E4 → V}
    (ha : ContinuousOn a W) : ContinuousOn (fun x => matrixRead (a x)) W := by
  obtain ⟨read, _, hr, _, _, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have he : (fun x => matrixRead (a x)) = read ∘ a := funext fun x => (hr _).symm
  rw [he]
  exact read.continuous.comp_continuousOn ha

private theorem d203_read_smul (r : ℝ) (a : V) :
    matrixRead (r • a) = r • matrixRead a := by
  obtain ⟨read, _, hr, _, _, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  calc
    _ = read (r • a) := (hr _).symm
    _ = r • read a := map_smul read r a
    _ = _ := congrArg (fun z : Matrix2 => r • z) (hr _)

-- Subsequence choices are local to the a.e. proof and never replace the returned physical subsequence.
set_option backward.isDefEq.respectTransparency false in
private theorem d203_relative_limit (U W : Set E4)
    (z : E4) (r : ℝ) (hr : 0 < r) (hW : IsOpen W)
    (hWU : W ⊆ U) (hTU : MapsTo (fun x : E4 => z + r • x) W U)
    (h : ℕ → E4 → Matrix2) (H : E4 → Matrix2)
    (a b : ℕ → E4 → V) (A B : E4 → V) (P : E4 → Matrix2)
    (hHC : ContinuousOn H W) (hPC : ContinuousOn P W)
    (hAC : ContinuousOn A U) (hBC : ContinuousOn B U)
    (hH6 : ∀ K : Set E4, IsCompact K → K ⊆ W →
      Tendsto (fun n => eLpNorm (fun x => h n x - H x) 6 (volume.restrict K)) atTop (𝓝 0))
    (hP6 : ∀ K : Set E4, IsCompact K → K ⊆ W →
      Tendsto (fun n => eLpNorm (fun x =>
        (h n x * matrixRead (r • b n (z + r • x)) - matrixRead (a n x) * h n x) - P x)
        6 (volume.restrict K)) atTop (𝓝 0))
    (hA6 : ∀ K : Set E4, IsCompact K → K ⊆ U →
      Tendsto (fun n => eLpNorm (fun x => a n x - A x) 6 (volume.restrict K)) atTop (𝓝 0))
    (hB6 : ∀ K : Set E4, IsCompact K → K ⊆ U →
      Tendsto (fun n => eLpNorm (fun x => b n x - B x) 6 (volume.restrict K)) atTop (𝓝 0)) :
    ∀ x ∈ W, P x = H x * matrixRead (r • B (z + r • x)) - matrixRead (A x) * H x := by
  intro x hx
  obtain ⟨K, hK, hxK, hKW⟩ :=
    exists_compact_between (K := {x}) isCompact_singleton hW (singleton_subset_iff.mpr hx)
  let T := fun y : E4 => z + r • y
  let ν := (volume : Measure E4).restrict K
  let ν' := (volume : Measure E4).restrict (T '' K)
  let seq (n : ℕ) (y : E4) := h n y * matrixRead (r • b n (T y)) - matrixRead (a n y) * h n y
  have hKT : T '' K ⊆ U := by
    rintro y ⟨y',hy',rfl⟩
    exact hTU (hKW hy')
  have hKc : IsCompact (T '' K) := hK.image (d203_affine_continuous z r)
  have measureLimit {F : Type} [NormedAddCommGroup F] {m : Measure E4}
      {s : ℕ → E4 → F} {S : E4 → F}
      (hl : Tendsto (fun n => eLpNorm (fun y => s n y - S y) 6 m) atTop (𝓝 0)) :
      TendstoInMeasure m s atTop S :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 6) (by norm_num) hl
  have hHm : TendstoInMeasure ν h atTop H := measureLimit (hH6 K hK hKW)
  have hPm : TendstoInMeasure ν seq atTop P := measureLimit (hP6 K hK hKW)
  have hAm : TendstoInMeasure ν a atTop A := measureLimit (hA6 K hK (hKW.trans hWU))
  have hBm : TendstoInMeasure ν' b atTop B := measureLimit (hB6 (T '' K) hKc hKT)
  obtain ⟨s, hs, hH⟩ := hHm.exists_seq_tendsto_ae
  obtain ⟨t, ht, hAv⟩ := (hAm.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨j, hj, hBv⟩ := (hBm.comp (hs.tendsto_atTop.comp ht.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨q, hq, hPv⟩ := (hPm.comp
    (hs.tendsto_atTop.comp (ht.tendsto_atTop.comp hj.tendsto_atTop))).exists_seq_tendsto_ae
  have hBvs : ∀ᵐ y ∂ν, Tendsto (fun n => b (s (t (j n))) (T y)) atTop (𝓝 (B (T y))) :=
    affine_pull_ae z r hr K hBv
  obtain ⟨read, _, hRead, _, _, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hAE : P =ᵐ[ν] (fun y => H y * matrixRead (r • B (T y)) - matrixRead (A y) * H y) := by
    filter_upwards [hH, hAv, hBvs, hPv] with y hyH hyA hyB hyP
    let p (n : ℕ) := s (t (j (q n)))
    have hVal : Tendsto (fun n => h (p n) y) atTop (𝓝 (H y)) :=
      hyH.comp (ht.tendsto_atTop.comp (hj.tendsto_atTop.comp hq.tendsto_atTop))
    have hLeftV : Tendsto (fun n => a (p n) y) atTop (𝓝 (A y)) :=
      hyA.comp (hj.tendsto_atTop.comp hq.tendsto_atTop)
    have hRightV : Tendsto (fun n => b (p n) (T y)) atTop (𝓝 (B (T y))) :=
      hyB.comp hq.tendsto_atTop
    have hl : Tendsto (fun n => matrixRead (a (p n) y)) atTop (𝓝 (matrixRead (A y))) := by
      simp only [← hRead]
      exact read.continuous.continuousAt.tendsto.comp hLeftV
    have hb : Tendsto (fun n => matrixRead (r • b (p n) (T y))) atTop
        (𝓝 (matrixRead (r • B (T y)))) := by
      simp only [← hRead]
      exact read.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.smul hRightV)
    exact tendsto_nhds_unique hyP
      ((d203_tendsto_matrix_mul hVal hb).sub (d203_tendsto_matrix_mul hl hVal))
  have hRC : ContinuousOn (fun y => B (T y)) W :=
    hBC.comp (d203_affine_continuous z r).continuousOn hTU
  have hR : ContinuousOn (fun y => r • B (T y)) W :=
    (show ContinuousOn (fun _ : E4 => r) W from continuousOn_const).smul hRC
  have hRhsC : ContinuousOn (fun y => H y * matrixRead (r • B (T y)) - matrixRead (A y) * H y) W :=
    (d203_continuousOn_matrix_mul hHC (d203_color_read_continuousOn hR)).sub
      (d203_continuousOn_matrix_mul (d203_color_read_continuousOn (hAC.mono hWU)) hHC)
  have hIntW := interior_subset.trans hKW
  have hInt : P =ᵐ[(volume : Measure E4).restrict (interior K)]
      (fun y => H y * matrixRead (r • B (T y)) - matrixRead (A y) * H y) :=
    ae_mono (Measure.restrict_mono interior_subset le_rfl) hAE
  exact the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values
    (interior K) P _ isOpen_interior (hPC.mono hIntW) (hRhsC.mono hIntW) hInt (hxK (by simp))


open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators InnerProductSpace BoundedContinuousFunction
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (colorRead the_same_actual_color_reads_preserve_the_original_adjoint_values)

private def d203_colorLimit {Kchart : Set E4} {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (L : Fin m → (Kchart →ᵇ ℝ)) (x : E4) : V :=
  ∑ z : Fin m, (@dite ℝ (x ∈ Kchart) (Classical.propDecidable _)
    (fun hx => L z ⟨x, hx⟩) (fun _ => 0)) • b z

private theorem d203_color_continuous {Kchart : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (L : Fin m → (Kchart →ᵇ ℝ)) :
    ContinuousOn (d203_colorLimit b L) Kchart := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous (fun x : Kchart => ∑ z : Fin m, L z x • b z) :=
    continuous_finsetSum _ fun z _ => (L z).continuous.smul continuous_const
  refine h.congr fun x => ?_
  simp only [Set.domRestrict_apply, d203_colorLimit, dite_eq_left x.property]

private theorem d203_color_norm_le {Kchart : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (L : Fin m → (Kchart →ᵇ ℝ)) {x : E4} (hx : x ∈ Kchart) :
    ‖d203_colorLimit b L x‖ ≤ ∑ z : Fin m, ‖L z‖ := by
  simp only [d203_colorLimit, dite_eq_left hx]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  simpa only [norm_smul, b.norm_eq_one, mul_one] using (L z).norm_coe_le_norm ⟨x, hx⟩

private theorem d203_color_sub {Kchart : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (r L : Fin m → (Kchart →ᵇ ℝ))
    {x : E4} (hx : x ∈ Kchart) :
    d203_colorLimit b r x - d203_colorLimit b L x =
      d203_colorLimit b (fun z => r z - L z) x := by
  simp only [d203_colorLimit, dite_eq_left hx, BoundedContinuousFunction.sub_apply,
    sub_smul, Finset.sum_sub_distrib]

private theorem d203_color_ae {Kchart K : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (a : E4 → V) (v : Fin m → (Kchart →ᵇ ℝ))
    (hKm : MeasurableSet K) (hKK : K ⊆ Kchart)
    (hRep : ∀ z, ∀ᵐ x ∂((volume : Measure E4).restrict Kchart), ∀ hx : x ∈ Kchart,
      v z ⟨x, hx⟩ = colorRead b z (a x)) :
    a =ᵐ[(volume : Measure E4).restrict K] d203_colorLimit b v := by
  have hEvery : ∀ᵐ x ∂((volume : Measure E4).restrict K), ∀ z : Fin m, ∀ hx : x ∈ Kchart,
      v z ⟨x, hx⟩ = colorRead b z (a x) :=
    Filter.eventually_all.mpr fun z => ae_mono (Measure.restrict_mono hKK le_rfl) (hRep z)
  filter_upwards [ae_restrict_mem hKm, hEvery] with x hx hr
  simp only [d203_colorLimit, dite_eq_left (hKK hx), fun z => hr z (hKK hx)]
  exact ((the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1 _).symm

private theorem d203_color_strong {Kchart K : Set E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (a : ℕ → E4 → V)
    (v : ℕ → Fin m → (Kchart →ᵇ ℝ)) (L : Fin m → (Kchart →ᵇ ℝ))
    (hK : IsCompact K) (hKK : K ⊆ Kchart)
    (hRep : ∀ n z, ∀ᵐ x ∂((volume : Measure E4).restrict Kchart), ∀ hx : x ∈ Kchart,
      v n z ⟨x, hx⟩ = colorRead b z (a n x))
    (hLim : ∀ z, Tendsto (fun n => v n z) atTop (𝓝 (L z))) :
    (∀ n, MemLp (a n) 6 (volume.restrict K)) ∧
      MemLp (d203_colorLimit b L) 6 (volume.restrict K) ∧
      Tendsto (fun n => eLpNorm (fun x => a n x - d203_colorLimit b L x) 6 (volume.restrict K))
        atTop (𝓝 0) := by
  let ν := (volume : Measure E4).restrict K
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := volume)).ne
  have hAE (n : ℕ) : a n =ᵐ[ν] d203_colorLimit b (v n) :=
    d203_color_ae b (a n) (v n) hK.measurableSet hKK (hRep n)
  have hRepSix (r : Fin m → (Kchart →ᵇ ℝ)) : MemLp (d203_colorLimit b r) 6 ν :=
    MemLp.of_bound (((d203_color_continuous b r).mono hKK).aestronglyMeasurable hK.measurableSet)
      (∑ z : Fin m, ‖r z‖) ((ae_restrict_mem hK.measurableSet).mono
        fun _ hx => d203_color_norm_le b r (hKK hx))
  have hStageSix (n : ℕ) : MemLp (a n) 6 ν := (memLp_congr_ae (hAE n)).mpr (hRepSix (v n))
  have hLimitSix : MemLp (d203_colorLimit b L) 6 ν := hRepSix L
  refine ⟨hStageSix, hLimitSix, ?_⟩
  let err (n : ℕ) : ℝ := ∑ z : Fin m, ‖v n z - L z‖
  have hErr : Tendsto err atTop (𝓝 0) := by
    have hSlot (z : Fin m) : Tendsto (fun n => ‖v n z - L z‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((hLim z).sub (tendsto_const_nhds (x := L z))).norm
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum Finset.univ fun z _ => hSlot z)
  let D : ℝ≥0∞ := ν univ ^ (6 : ℝ≥0∞).toReal⁻¹
  have hD : D ≠ ⊤ := by
    dsimp [D]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hUpper : Tendsto (fun n => D * ENNReal.ofReal (err n)) atTop (𝓝 0) := by
    have hOfReal : Tendsto (fun n => ENNReal.ofReal (err n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ((ENNReal.continuous_ofReal.tendsto 0).comp hErr)
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hOfReal (a := D) (Or.inr hD)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => bot_le) ?_
  intro n
  apply eLpNorm_le_of_ae_bound ((hStageSix n).sub hLimitSix).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hK.measurableSet, hAE n] with x hx heq
  change ‖a n x - d203_colorLimit b L x‖ ≤ err n
  rw [show a n x = _ from heq, d203_color_sub b _ _ (hKK hx)]
  exact d203_color_norm_le b _ (hKK hx)

section D203Smooth
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff Matrix Matrix.Norms.Elementwise

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
  (actualTransitionDerivative the_actual_relative_gauge_rows_make_the_same_transition_smooth
    the_actual_smooth_relative_inverse_keeps_its_reversed_first_row)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open private classical_gauge_curvature curvature from
  KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereChartsBuildTheirSameNativeSU2Connection

private abbrev d203sm_row (F : E4 → Matrix2) (i : Fin 4) (x : E4) : Matrix2 :=
  fderiv ℝ F x (S4StereographicMetric.basis i)

private abbrev d203sm_curv (F : Fin 4 → E4 → Matrix2) (i j : Fin 4) (x : E4) : Matrix2 :=
  d203sm_row (F j) i x - d203sm_row (F i) j x + F i x * F j x - F j x * F i x

private theorem d203sm_affine_pullback (U W : Set E4) (T : E4 → E4) (shift : E4) (r : ℝ)
    (P B : Fin 4 → E4 → Matrix2) (hU : IsOpen U) (hTU : MapsTo T W U)
    (hT : T = fun y => shift + r • y) (hB : ∀ i x, B i x = r • P i (T x))
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i) U) :
    (∀ i, ContDiffOn ℝ ∞ (B i) W) ∧
    (∀ i j x, x ∈ W → d203sm_curv B i j x = r^2 • d203sm_curv P i j (T x)) := by
  have hTs : ContDiff ℝ ∞ T := by
    rw [hT]
    exact contDiff_const.add (ContDiff.const_smul r contDiff_id)
  have hTd (x : E4) : HasFDerivAt T (r • ContinuousLinearMap.id ℝ E4) x := by
    rw [hT]
    exact ((hasFDerivAt_id x).const_smul r).const_add shift
  have hBs (i : Fin 4) : ContDiffOn ℝ ∞ (B i) W := by
    have hComp : ContDiffOn ℝ ∞ (fun x => P i (T x)) W := (hP i).comp hTs.contDiffOn hTU
    exact (ContDiffOn.const_smul r hComp).congr (fun x _ => hB i x)
  have hBrow (i j : Fin 4) (x : E4) (hx : x ∈ W) :
      d203sm_row (B j) i x = r^2 • d203sm_row (P j) i (T x) := by
    have hPd : DifferentiableAt ℝ (P j) (T x) :=
      ((hP j).contDiffAt (hU.mem_nhds (hTU hx))).differentiableAt (by simp)
    let L := fderiv ℝ (P j) (T x)
    have hComp : HasFDerivAt (fun y => P j (T y))
        (L.comp (r • ContinuousLinearMap.id ℝ E4)) x :=
      hPd.hasFDerivAt.comp x (hTd x)
    have hBd : HasFDerivAt (B j) (r • L.comp (r • ContinuousLinearMap.id ℝ E4)) x :=
      (hComp.const_smul r).congr_of_eventuallyEq (Eventually.of_forall (hB j))
    have hRead := congrArg (fun F : E4 →L[ℝ] Matrix2 => F (S4StereographicMetric.basis i)) hBd.fderiv
    change d203sm_row (B j) i x = r • L (r • S4StereographicMetric.basis i) at hRead
    calc
      _ = r • L (r • S4StereographicMetric.basis i) := hRead
      _ = _ := by rw [map_smul, smul_smul, ← pow_two] <;> rfl
  refine ⟨hBs, ?_⟩
  intro i j x hx
  simp only [d203sm_curv, hBrow i j x hx, hBrow j i x hx, hB i x, hB j x,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, smul_add, smul_sub]

private theorem d203_smooth_overlap (U W : Set E4) (T : E4 → E4) (shift : E4) (r : ℝ)
    (G : E4 → SU2) (H : E4 → Matrix2) (DL A P B : Fin 4 → E4 → Matrix2)
    (hW : IsOpen W) (hU : IsOpen U) (hWU : W ⊆ U) (hTU : MapsTo T W U)
    (hT : T = fun y => shift + r • y)
    (hHB : ∀ x ∈ W, (G x : Matrix2) = H x)
    (hDeriv : ∀ x ∈ W, HasFDerivAt H (actualTransitionDerivative (fun i => DL i x)) x)
    (hRow : ∀ i x, x ∈ W → DL i x = H x * B i x - A i x * H x)
    (hB : ∀ i x, B i x = r • P i (T x))
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) (hP : ∀ i, ContDiffOn ℝ ∞ (P i) U) :
    ContDiffOn ℝ ∞ H W ∧ (∀ i, ContDiffOn ℝ ∞ (DL i) W) ∧
    (∀ i x, x ∈ W →
      let inv := fun y => (↑((G y)⁻¹) : Matrix2)
      d203sm_row inv i x = inv x * A i x - B i x * inv x) ∧
    ∀ i j x, x ∈ W →
      let inv := (↑((G x)⁻¹) : Matrix2)
      d203sm_curv A i j x = r^2 • (H x * d203sm_curv P i j (T x) * inv) := by
  let Hc (x : E4) : Matrix2 := G x
  let I (x : E4) : Matrix2 := ↑((G x)⁻¹ : SU2)
  obtain ⟨hBs, hPB⟩ := d203sm_affine_pullback U W T shift r P B hU hTU hT hB hP
  have hAs (i : Fin 4) : ContDiffOn ℝ ∞ (A i) W := (hA i).mono hWU
  have hDL (x : E4) (hx : x ∈ W) :
      (fun i => DL i x) = (fun i => Hc x * B i x - A i x * Hc x) := by
    funext i
    rw [show Hc x = H x from hHB x hx]
    exact hRow i x hx
  have hGd (x : E4) (hx : x ∈ W) : HasFDerivAt Hc
      (actualTransitionDerivative (fun i => Hc x * B i x - A i x * Hc x)) x := by
    have hNear : Hc =ᶠ[𝓝 x] H :=
      (hW.eventually_mem hx).mono (fun y hy => hHB y hy)
    rw [← hDL x hx]
    exact (hDeriv x hx).congr_of_eventuallyEq hNear
  have hSmooth := the_actual_relative_gauge_rows_make_the_same_transition_smooth
    W G A B hW (fun i => ⟨hAs i, hBs i⟩) hGd
  have hRows (i : Fin 4) (x : E4) (hx : x ∈ W) :
      d203sm_row Hc i x = Hc x * B i x - A i x * Hc x :=
    hSmooth.2.2 x hx i
  have hInv := the_actual_smooth_relative_inverse_keeps_its_reversed_first_row
    W G A B hW hSmooth.1 hRows
  have hHs : ContDiffOn ℝ ∞ H W :=
    hSmooth.1.congr (fun x hx => (hHB x hx).symm)
  have hDLs (i : Fin 4) : ContDiffOn ℝ ∞ (DL i) W :=
    (hSmooth.2.1 i).congr (fun x hx => congrFun (hDL x hx) i)
  refine ⟨hHs, hDLs, hInv.2, ?_⟩
  intro i j x hx
  have hGauge := classical_gauge_curvature (W := W) (C := G) (P := B) (Q := A)
    hW hSmooth.1 hBs hAs hRows hx i j
  have hCurvEq (F : Fin 4 → E4 → Matrix2) :
      d203sm_curv F i j x = curvature F i j x := by
    let a := derivativeRow (F j) i x
    let b := derivativeRow (F i) j x
    let c := F i x * F j x
    let d := F j x * F i x
    change a - b + c - d = a - b + (c - d)
    exact add_sub_assoc (a - b) c d
  have hGauge' : d203sm_curv A i j x = Hc x * d203sm_curv B i j x * I x := by
    change curvature A i j x = Hc x * curvature B i j x * I x at hGauge
    exact (hCurvEq A).trans (hGauge.trans
      (congrArg (fun z : Matrix2 => Hc x * z * I x) (hCurvEq B).symm))
  calc
    _ = Hc x * d203sm_curv B i j x * I x := hGauge'
    _ = _ := by
      rw [hPB i j x hx, show Hc x = H x from hHB x hx]
      simp only [Matrix.mul_smul, Matrix.smul_mul, I]

end D203Smooth


theorem the_same_exhausted_separator_transitions_glue_their_physical_connection :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (radius : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (Y : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ℕ → ℝ)
    (ι tail τ : ℕ → ℕ)
    (A : ℕ → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) (J : ℕ → Fin 4 → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (e : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (δ E Q C₃ C₆ C_sec M : ℝ),
    let I := ↥(centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    let U := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8)
    let Kchart := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (5 / 32)
    let μK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict Kchart
    let k := ι ∘ tail ∘ τ
    let center := fun n (c : I) => Y (tail (τ n)) + s (tail (τ n)) • c.val
    let scale := fun n (c : I) => s (tail (τ n)) * radius c.val
    let ψ := fun n c (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => center n c + scale n c • x
    let T := fun (c d : I) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (radius d.val)⁻¹ • (c.val + radius c.val • x - d.val)
    let W := fun c d => U ∩ T c d ⁻¹' U
    let F₀ := fun n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => A n i x) (fun j i => J n j i x)
    let eChart := fun n c x => (scale n c)^4 * e (k n) (ψ n c x)
    (∀ c : I, 0 < radius c.val) → (∀ n, 0 < s n) →
    StrictMono tail → StrictMono τ →
    0 ≤ δ → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ →
    ∀ (d : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (aGauge : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
      (g : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
      (a : I → ℕ → Fin 4 → X) (a₄ : I → ℕ → Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ)
      (f : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
      (v : I → ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
      (vLim : I → Fin m → Fin 4 → (Kchart →ᵇ ℝ)),
    let aRead := fun c n i x => ((a c (τ n) i).val.1 x)
    let jRead := fun c n j i x => ((a c (τ n) i).val.2 j x)
    let Fg := fun c n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => aRead c n i x) (fun j i => jRead c n j i x)
    (∀ c n, ‖a₄ c (τ n)‖ ≤ δ ∧
      KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16.SamePhysicalLocalW16 b (a c (τ n)) (a₄ c (τ n)) (d c (τ n)) E 8 Q C₃ C₆ C_sec M) →
    (∀ c n, KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond (g c (τ n)) ∧
      (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (g c (τ n)).1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i,
      (g c (τ n)).2.1 i x =
        (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (scale n c • A (k n) i (ψ n c x)) -
          KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (aRead c n i x) * (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n z i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
      v c n z i ⟨x,hx⟩ = KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets.colorRead b z (aRead c n i x)) →
    (∀ c z i, Tendsto (fun n => v c n z i) atTop (𝓝 (vLim c z i))) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
      Fg c n x i j =
        KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (aGauge c (τ n) x) ((scale n c)^2 • F₀ (k n) (ψ n c x) i j)) →
    (∀ c n, f c (τ n) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] eChart n c) →
    (∀ c n, Integrable (eChart n c) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) →
    let rel := fun n c d x => aGauge c (τ n) x * (aGauge d (τ n) (T c d x))⁻¹
    let h := fun n c d => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapGaugeValue (aGauge c (τ n)) (aGauge d (τ n) ∘ T c d)
    let aR := fun c d n i x => (radius c.val / radius d.val) • aRead d n i (T c d x)
    let jR := fun c d n j i x => (radius c.val / radius d.val)^2 • jRead d n j i (T c d x)
    (StrictMono ι → StrictMono k) ∧
    (∀ n c d x, ψ n d (T c d x) = ψ n c x ∧ scale n c / scale n d = radius c.val / radius d.val) ∧
    (∀ c d, IsOpen (W c d) ∧ T c d '' W c d = W d c) ∧
    (∀ n c x, T c c x = x ∧ h n c c x = 1) ∧
    (∀ n c d l x, T d l (T c d x) = T c l x ∧ h n c d x * h n d l (T c d x) = h n c l x) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)), ∀ i j,
      Fg c n x i j = (radius c.val / radius d.val)^2 • KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (rel n c d x) (Fg d n (T c d x) i j)) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)),
      f c (τ n) x = (radius c.val / radius d.val)^4 * f d (τ n) (T c d x)) ∧
    (∀ n c d B, MeasurableSet B → B ⊆ W c d →
      (∫ x in B, f c (τ n) x) = ∫ x in T c d '' B, f d (τ n) x) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n c d,
      let ν : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict (W c d)
      KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeW26 (W c d) (h n c d) (aRead c n) (aR c d n) (jRead c n) (jR c d n) ∧
      (eLpNorm (h n c d) 6 ν).toReal ≤ C ∧
      (∀ i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow (h n c d) (aRead c n) (aR c d n) i) 6 ν).toReal ≤ C) ∧
      ∀ j i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeSecondRow (h n c d) (aRead c n) (aR c d n)
        (jRead c n) (jR c d n) j i) 6 ν).toReal ≤ C) ∧
    ∀ (σ₀ : ℕ → ℕ), StrictMono σ₀ →
      let Wp := fun cd : I × I => W cd.1 cd.2
      let hp := fun (cd : I × I) n => h n cd.1 cd.2
      let Dp := fun (cd : I × I) n => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow
        (hp cd n) (aRead cd.1 n) (aR cd.1 cd.2 n)
      ∃ (r : ℕ → ℕ) (Kex : (I × I) → ℕ → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
        (L : (cd : I × I) → (n : ℕ) → KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence.OverlapWindowLimit (Kex cd n))
        (H : (I × I) → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        (D : (I × I) → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        (G : (I × I) → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
        let q := σ₀ ∘ r
        StrictMono r ∧ StrictMono q ∧ StrictMono (τ ∘ q) ∧
        (StrictMono ι → StrictMono (k ∘ q)) ∧
        (∀ cd, KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.IsActualOverlapCompactExhaustion (Wp cd) (Kex cd)) ∧
        KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.ExhaustedOverlapRowsOf Wp Kex
          (fun cd => hp cd ∘ q) (fun cd => Dp cd ∘ q) L H D ∧
        (∀ cd (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Wp cd → ∃ j, K ⊆ interior (Kex cd j)) ∧
        (∀ cd (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Wp cd →
          let νK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict K
          Tendsto (fun n => eLpNorm (fun x => hp cd (q n) x - H cd x) 6 νK) atTop (𝓝 0) ∧
          ∀ i, Tendsto (fun n => eLpNorm (fun x => Dp cd (q n) i x - D cd i x) 6 νK) atTop (𝓝 0)) ∧
        (∀ cd x, x ∈ Wp cd → ((G cd x : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) = H cd x) ∧
        (∀ cd, ContinuousOn (G cd) (Wp cd)) ∧
        (∀ c x, x ∈ W c c → G (c,c) x = 1) ∧
        (∀ c d l x, x ∈ W c d → T c d x ∈ W d l → x ∈ W c l →
          G (c,d) x * G (d,l) (T c d x) = G (c,l) x) ∧
        (∀ c d x, x ∈ W c d → G (d,c) (T c d x) = (G (c,d) x)⁻¹) ∧
        (∀ n c d B, MeasurableSet B → B ⊆ W c d →
          (∫ x in B, f c (τ (q n)) x) = ∫ x in T c d '' B, f d (τ (q n)) x) ∧
        (∀ c d i, KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapWeakDerivative (W c d) (H (c,d)) (D (c,d) i) i) ∧
        (∀ c d, ContDiffOn ℝ 1 (H (c,d)) (W c d)) ∧
        (∀ c d x, x ∈ W c d →
          HasFDerivAt (H (c,d)) (KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows.actualTransitionDerivative (fun i => D (c,d) i x)) x) ∧
        (∀ c d i x, x ∈ W c d → fderiv ℝ (H (c,d)) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis i) = D (c,d) i x) ∧
        (∀ c i x, x ∈ W c c → D (c,c) i x = 0) ∧
        (∀ c d l i x, x ∈ W c d → T c d x ∈ W d l → x ∈ W c l →
          D (c,d) i x * H (d,l) (T c d x) +
            (radius c.val / radius d.val) • (H (c,d) x * D (d,l) i (T c d x)) =
              D (c,l) i x) ∧
        let aL := fun c i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
          ∑ z : Fin m, (@dite ℝ (x ∈ Kchart) (Classical.propDecidable _) (fun hx => vLim c z i ⟨x,hx⟩) (fun _ => 0)) • b z
        let M := KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead
        let Lc := fun c i x => M (aL c i x)
        let Rc := fun c d i x => M ((radius c.val / radius d.val) • aL d i (T c d x))
        let eᵢ := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis
        let derivative := fun (F : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i x => fderiv ℝ F x (eᵢ i)
        let curv := fun P i j x => derivative (P j) i x - derivative (P i) j x + P i x * P j x - P j x * P i x
        (∀ c i, ContinuousOn (aL c i) U) ∧
        (∀ c i (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
          IsCompact K → K ⊆ U →
          Tendsto (fun n => eLpNorm (fun x => aRead c (q n) i x - aL c i x) 6 (volume.restrict K)) atTop (𝓝 0)) ∧
        (∀ c d i x, x ∈ W c d →
          D (c,d) i x = H (c,d) x * Rc c d i x - Lc c i x * H (c,d) x) ∧
        ((∀ c i, ContDiffOn ℝ ∞ (Lc c i) U) →
          (∀ c d, ContDiffOn ℝ ∞ (H (c,d)) (W c d)) ∧
          (∀ c d i, ContDiffOn ℝ ∞ (D (c,d) i) (W c d)) ∧
          (∀ c d i x, x ∈ W c d →
            let inv := fun y => (↑((G (c,d) y)⁻¹) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
            derivative inv i x = inv x * Lc c i x - Rc c d i x * inv x) ∧
          ∀ c d i j x, x ∈ W c d →
            let inv := (↑((G (c,d) x)⁻¹) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
            curv (Lc c) i j x = (radius c.val / radius d.val)^2 •
              (H (c,d) x * curv (Lc d) i j (T c d x) * inv)) := by
  classical
  intro centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
    I U Kchart μK k center scale ψ T W F₀ eChart
    hRadius hs hTail hτ hδ hQ hC₃ hC₆
    dm aGauge g a a₄ f v vLim aRead jRead Fg
    hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable rel h aR jR
  obtain ⟨hk, hPhysical, hGeom, hSelf, hCompose, hCurvature, hEnergy, hMass, hBound, hLater⟩ :=
    the_same_exhausted_separator_transitions_have_their_actual_first_derivative
      centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
      hRadius hs hTail hτ hδ hQ hC₃ hC₆ dm aGauge g a a₄ f v vLim
      hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable
  refine ⟨hk, hPhysical, hGeom, hSelf, hCompose, hCurvature, hEnergy, hMass, hBound, ?_⟩
  intro σ₀ hσ₀ Wp hp Dp
  obtain ⟨r, Kex, L, H, D₀, G, hr, hq, hτq, hkq, hKex, hRows, hCompact, hStrong,
    hG, hGCont, hGOne, hGTriple, hGInv, hMassQ, hWeak, hDiff, hDeriv, hRead, hZero, hTriple⟩ :=
    hLater σ₀ hσ₀
  let q := σ₀ ∘ r
  refine ⟨r, Kex, L, H, D₀, G, hr, hq, hτq, hkq, hKex, hRows, hCompact, hStrong,
    hG, hGCont, hGOne, hGTriple, hGInv, hMassQ, hWeak, hDiff, hDeriv, hRead, hZero, hTriple, ?_⟩
  intro aL readM Lc Rc eᵢ derivative curv
  have hUK : U ⊆ Kchart :=
    (show U ⊆ Metric.closedBall (0 : E4) (1 / 8) from Metric.ball_subset_closedBall).trans
      (show Metric.closedBall (0 : E4) (1 / 8) ⊆ Kchart from Metric.closedBall_subset_closedBall (by norm_num))
  have hColorC (c : I) (i : Fin 4) : ContinuousOn (aL c i) U := by
    exact (d203_color_continuous b (fun z => vLim c z i)).mono hUK
  have hColor6 (c : I) (i : Fin 4) (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ U) :
      Tendsto (fun n => eLpNorm (fun x => aRead c (q n) i x - aL c i x) 6
        (volume.restrict K)) atTop (𝓝 0) := by
    have hq' : Tendsto q atTop atTop := hq.tendsto_atTop
    exact (d203_color_strong b (fun n => aRead c (q n) i)
      (fun n z => v c (q n) z i) (fun z => vLim c z i) hK (hKU.trans hUK)
      (fun n z => hReps c (q n) z i) (fun z => (hLimit c z i).comp hq')).2.2
  let ratio (c d : I) : ℝ := radius c.val / radius d.val
  let offset (c d : I) : E4 := (radius d.val)⁻¹ • (c.val - d.val)
  have hPos (c d : I) : 0 < ratio c d := div_pos (hRadius c) (hRadius d)
  have hAff (c d : I) : T c d = (fun x : E4 => offset c d + ratio c d • x) := by
    funext x
    exact ((the_actual_affine_charts_identify_their_common_point c.val d.val
      (radius c.val) (radius d.val) (hRadius c) (hRadius d)).2.2.1 x).2
  have hWU (c d : I) : W c d ⊆ U := Set.inter_subset_left
  have hTU (c d : I) : MapsTo (T c d) (W c d) U := by
    intro x hx
    exact (show x ∈ U ∩ T c d ⁻¹' U from hx).2
  have hLaw (c d : I) (i : Fin 4) (x : E4) (hx : x ∈ W c d) :
      D₀ (c,d) i x = H (c,d) x * Rc c d i x - Lc c i x * H (c,d) x := by
    have hTMap : MapsTo (fun y : E4 => offset c d + ratio c d • y) (W c d) U := by
      rw [← hAff c d]
      exact hTU c d
    have hAffAt (y : E4) : offset c d + ratio c d • y = T c d y := congrFun (hAff c d).symm y
    have hP6 (K : Set E4) (hK : IsCompact K) (hKW : K ⊆ W c d) :
        Tendsto (fun n => eLpNorm (fun y =>
          (hp (c,d) (q n) y * matrixRead (ratio c d • aRead d (q n) i (offset c d + ratio c d • y)) -
            matrixRead (aRead c (q n) i y) * hp (c,d) (q n) y) - D₀ (c,d) i y)
          6 (volume.restrict K)) atTop (𝓝 0) := by
      simp only [hAffAt]
      exact (hStrong (c,d) K hK hKW).2 i
    have he := d203_relative_limit U (W c d) (offset c d) (ratio c d) (hPos c d)
      (hGeom c d).1 (hWU c d) hTMap (fun n => hp (c,d) (q n)) (H (c,d))
      (fun n => aRead c (q n) i) (fun n => aRead d (q n) i) (aL c i) (aL d i) (D₀ (c,d) i)
      (hRows.2.1 (c,d)) (hRows.2.2.1 (c,d) i) (hColorC c i) (hColorC d i)
      (fun K hK hKW => (hStrong (c,d) K hK hKW).1) hP6 (hColor6 c i) (hColor6 d i) x hx
    simp only [hAffAt] at he
    exact he
  refine ⟨hColorC, hColor6, hLaw, ?_⟩
  intro hSmooth
  have hRight (c d : I) (i : Fin 4) (x : E4) :
      Rc c d i x = ratio c d • Lc d i (T c d x) := by
    exact d203_read_smul (ratio c d) (aL d i (T c d x))
  have hS (c d : I) :=
    d203_smooth_overlap U (W c d) (T c d) (offset c d) (ratio c d) (G (c,d)) (H (c,d))
      (D₀ (c,d)) (Lc c) (Lc d) (Rc c d) (hGeom c d).1 Metric.isOpen_ball
      (hWU c d) (hTU c d) (hAff c d) (hG (c,d)) (hDeriv c d) (hLaw c d)
      (hRight c d) (hSmooth c) (hSmooth d)
  exact ⟨fun c d => (hS c d).1, fun c d => (hS c d).2.1,
    fun c d => (hS c d).2.2.1, fun c d => (hS c d).2.2.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorTransitionsGlueTheirSamePhysicalConnection
