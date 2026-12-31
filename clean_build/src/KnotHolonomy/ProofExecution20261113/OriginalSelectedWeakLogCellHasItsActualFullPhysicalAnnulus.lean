import KnotHolonomy.ProofExecution20261113.OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
import KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogRingHasItsActualSmallCellNoNeckEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorWindowHasItsActualWeakMeasureAndAtoms
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover
import KnotHolonomy.ProofExecution20261113.OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow
import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction Classical
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound
  (ActualB2150NativeProjectedEnvelope)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative (ActualSameReturnedWeakDefectLogShells)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport
  (ActualRawPhysicalLogShellDecision)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport
  (actualClippedUnitLogShell)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogClosedSupport actualLargeWeakLogNormalizedClip
   actualLargeWeakLogInverseDilation actualLargeWeakLogScaledSignedDensity)
open OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation (originalLogDefectRing)
open OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts (BufferedOriginalResidualCover)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakLogCellHasItsActualFullPhysicalAnnulus


open private d191_window_shell_geometry
  d191_finite_open_eventual_lower
  from KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms
open private actual_large_weak_positive_dilations_are_two_sided
  from KnotHolonomy.ProofExecution20261113.OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit

private def exactOriginalLogInner : Set E4 :=
  Metric.closedBall 0 (Real.exp 1) \ Metric.ball 0 (Real.exp 1)⁻¹
private def exactOriginalLogBuffer : Set E4 :=
  Metric.closedBall 0 (2 * Real.exp 1) \ Metric.ball 0 ((Real.exp 1)⁻¹ / 2)

private theorem exact_selected_clip_lies_in_original_buffer
    (R s : ℝ) :
    MeasurableSet (actualLargeWeakLogNormalizedClip R s) ∧
    actualLargeWeakLogNormalizedClip R s ⊆ actualLargeWeakLogClosedSupport ∧
    actualLargeWeakLogClosedSupport ⊆ exactOriginalLogInner ∧
    IsCompact exactOriginalLogBuffer ∧ exactOriginalLogInner ⊆ interior exactOriginalLogBuffer := by
  have hOne : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using
      Real.exp_monotone (show (0 : ℝ) ≤ 1 by norm_num)
  have hInv : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOne
  obtain ⟨_, hK, _, hHI, _, _⟩ := d191_window_shell_geometry (Real.exp 1) (Real.exp_pos _)
  refine ⟨?_, ?_, ?_, hK, hHI⟩
  · exact (measurableSet_Ioc.preimage continuous_norm.measurable).inter measurableSet_ball
  · intro x hx
    have hxN : ‖x‖ ∈ Ioc (1 : ℝ) (Real.exp 1) := hx.1
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hxN.2,
      by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxN.1.le⟩
  · intro x hx
    exact ⟨hx.1, fun h => hx.2 (Metric.ball_subset_ball hInv h)⟩

private theorem exact_original_dilation_preimage
    (c : E4) (s : ℝ) (hs : 0 < s) (B : Set E4) :
    actualLargeWeakLogInverseDilation c s ⁻¹' B = (fun y : E4 => c+s • y) '' B := by
  have hLR := (actual_large_weak_positive_dilations_are_two_sided c s hs).1
  have hRL := (actual_large_weak_positive_dilations_are_two_sided c s hs).2
  ext x
  constructor
  · intro h
    exact ⟨actualLargeWeakLogInverseDilation c s x, h, hRL x⟩
  · rintro ⟨y,hy,rfl⟩
    change actualLargeWeakLogInverseDilation c s (c+s • y) ∈ B
    rwa [hLR y]

private theorem exact_original_finite_stage_sphere_null
    (m : Measure E4) (hAbs : m ≪ (volume : Measure E4))
    (c : E4) (s t : ℝ) (hs : 0 < s) :
    Measure.map (actualLargeWeakLogInverseDilation c s) m (Metric.sphere 0 t) = 0 := by
  have hfC : Continuous (fun x : E4 => s⁻¹ • (x-c)) := by fun_prop
  have hf : Measurable (actualLargeWeakLogInverseDilation c s) := hfC.measurable
  rw [Measure.map_apply hf Metric.isClosed_sphere.measurableSet]
  apply hAbs
  have hsub : actualLargeWeakLogInverseDilation c s ⁻¹' Metric.sphere 0 t ⊆
      Metric.sphere c (s*t) := by
    intro x hx
    have hX : ‖s⁻¹ • (x-c)‖ = t := by
      simpa only [Set.mem_preimage, Metric.mem_sphere, dist_zero_right,
        actualLargeWeakLogInverseDilation] using hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)] at hX
    rw [Metric.mem_sphere, dist_eq_norm]
    calc
      ‖x-c‖ = s * (s⁻¹ * ‖x-c‖) := by field_simp
      _ = s*t := by rw [hX]
  exact measure_mono_null hsub (Measure.addHaar_sphere (volume : Measure E4) c (s*t))

private theorem exact_same_native_clip_is_pad_restriction
    (m : Measure E4) (c : E4) (s : ℝ) (hs : 0 < s) (Q Y : Set E4)
    (hQ : MeasurableSet Q)
    (hY : (fun y : E4 => c+s • y) '' Q = Y)
    (hQB : Q ⊆ exactOriginalLogBuffer) :
    Measure.map (actualLargeWeakLogInverseDilation c s) (m.restrict Y) =
      ((Measure.map (actualLargeWeakLogInverseDilation c s) m).restrict exactOriginalLogBuffer).restrict Q := by
  have hfC : Continuous (fun x : E4 => s⁻¹ • (x-c)) := by fun_prop
  have hf : Measurable (actualLargeWeakLogInverseDilation c s) := hfC.measurable
  rw [Measure.restrict_restrict hQ, Set.inter_eq_left.mpr hQB, Measure.restrict_map hf hQ,
    exact_original_dilation_preimage c s hs Q, hY]

/-- The native weak order comes from a convergent nonnegative complementary measure,
not from an invalid exchange of a closed-boundary mass with a limit. -/
private theorem exact_native_clip_weak_limit_is_dominated
    (pad clip : ℕ → FiniteMeasure E4) (Q : ℕ → Set E4) (Lclip Lpad : FiniteMeasure E4)
    (E : ℝ) (hE : 0 ≤ E)
    (hK : IsCompact exactOriginalLogBuffer) (z : E4) (hz : z ∈ exactOriginalLogBuffer)
    (hClip : ∀ n, (clip n : Measure E4) = (pad n : Measure E4).restrict (Q n))
    (hQ : ∀ n, MeasurableSet (Q n))
    (hSupp : ∀ n, (pad n : Measure E4) exactOriginalLogBufferᶜ = 0)
    (hMass : ∀ n, (pad n : Measure E4) Set.univ ≤ ENNReal.ofReal E)
    (hPadLim : Tendsto pad atTop (𝓝 Lpad))
    (hClipLim : Tendsto clip atTop (𝓝 Lclip)) :
    (Lclip : Measure E4) ≤ (Lpad : Measure E4) := by
  let out := fun n =>
    OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.WeakSupport.actualPhysicalRestrict
      (pad n) (Q n)ᶜ
  have hOutLe (n : ℕ) : (out n : Measure E4) ≤ (pad n : Measure E4) := Measure.restrict_le_self
  have hOutSupp (n : ℕ) : (out n : Measure E4) exactOriginalLogBufferᶜ = 0 := by
    exact le_antisymm ((hOutLe n _).trans_eq (hSupp n)) bot_le
  let M : ℝ≥0 := Real.toNNReal E
  have hMassB (n : ℕ) : (out n).mass ∈ Icc (0 : ℝ≥0) M := by
    refine ⟨bot_le, ENNReal.coe_le_coe.mp ?_⟩
    rw [FiniteMeasure.ennreal_mass]
    simpa only [M, ENNReal.ofNNReal_toNNReal] using
      ((hOutLe n Set.univ).trans (hMass n))
  have hMcompact : IsCompact (Icc (0 : ℝ≥0) M) := isCompact_Icc
  obtain ⟨a, _, ι, hι, hA⟩ :=
    hMcompact.isSeqCompact (x := fun n => (out n).mass) hMassB
  obtain ⟨κ, Llost, hκ, hLL, _, _⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.WeakSupport.actual_compact_native_physical_measures_select_their_weak_limit exactOriginalLogBuffer z
      (out ∘ ι) a hK hz (fun n => hOutSupp (ι n)) hA
  let w := ι ∘ κ
  let sum : FiniteMeasure E4 := ⟨(Lclip : Measure E4) + (Llost : Measure E4),inferInstance⟩
  have hBoth : Tendsto (pad ∘ w) atTop (𝓝 sum) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.2
    intro φ
    have hc := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1
      (hClipLim.comp (hι.comp hκ).tendsto_atTop) φ
    have hl := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hLL φ
    change Tendsto _ atTop (𝓝 (∫ x, φ x ∂((Lclip : Measure E4) + (Llost : Measure E4))))
    rw [integral_add_measure (φ.integrable _) (φ.integrable _)]
    refine (hc.add hl).congr (fun n => ?_)
    have hPart : (clip (w n) : Measure E4) + (out (w n) : Measure E4) =
        (pad (w n) : Measure E4) := by
      rw [hClip]
      exact Measure.restrict_add_restrict_compl (hQ (w n))
    change (∫ x, φ x ∂(clip (w n) : Measure E4)) +
        (∫ x, φ x ∂(out (w n) : Measure E4)) = ∫ x, φ x ∂(pad (w n) : Measure E4)
    rw [← integral_add_measure (φ.integrable _) (φ.integrable _), hPart]
  have hAgree : Lpad = sum :=
    tendsto_nhds_unique (hPadLim.comp (hι.comp hκ).tendsto_atTop) hBoth
  rw [hAgree]
  refine Measure.le_iff.2 (fun B _ => ?_)
  change (Lclip : Measure E4) B ≤ ((Lclip : Measure E4) + (Llost : Measure E4)) B
  rw [Measure.add_apply]
  exact le_add_of_nonneg_right bot_le

/-- The least original exponential grid length is unique, irrespective of the
existential witness chosen by either B2866 or B2873. -/
private theorem exact_same_selected_log_grid_is_unique (a R : ℝ)
    {k l : ℕ}
    (hk : 0 < k ∧ Real.exp (a + ((k-1 : ℕ) : ℝ)) < R ∧ R ≤ Real.exp (a + (k : ℝ)))
    (hl : 0 < l ∧ Real.exp (a + ((l-1 : ℕ) : ℝ)) < R ∧ R ≤ Real.exp (a + (l : ℝ))) :
    k = l := by
  by_contra h
  rcases lt_or_gt_of_ne h with hkl | hlk
  · have hNat : k ≤ l-1 := by omega
    have hN : (k : ℝ) ≤ ((l-1 : ℕ) : ℝ) := by exact_mod_cast hNat
    have hh : a + (k : ℝ) ≤ a + ((l-1 : ℕ) : ℝ) := by linarith only [hN]
    exact (not_lt_of_ge (hk.2.2.trans (Real.exp_monotone hh))) hl.2.1
  · have hNat : l ≤ k-1 := by omega
    have hN : (l : ℝ) ≤ ((k-1 : ℕ) : ℝ) := by exact_mod_cast hNat
    have hh : a + (l : ℝ) ≤ a + ((k-1 : ℕ) : ℝ) := by linarith only [hN]
    exact (not_lt_of_ge (hl.2.2.trans (Real.exp_monotone hh))) hk.2.1

private theorem exact_same_original_cutoff_mass_and_all_full_portions
    (U : Set E4) (raw cutoff : E4 → ℝ) (m : FiniteMeasure E4) (E : ℝ)
    (hd : (m : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (cutoff x)))
    (hCut : Integrable cutoff (volume : Measure E4))
    (hCutPos : ∀ x, 0 ≤ cutoff x) (hEq : EqOn cutoff raw U)
    (hCap : ∫ x, cutoff x ≤ E) :
    (m : Measure E4) ≪ (volume : Measure E4) ∧
    (m : Measure E4) Set.univ ≤ ENNReal.ofReal E ∧
    ∀ V : Set E4, MeasurableSet V → V ⊆ U →
      (m : Measure E4) V = ENNReal.ofReal (∫ x in V, raw x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]
    exact withDensity_absolutelyContinuous _ _
  · have hObs : (m : Measure E4) Set.univ =
        ∫⁻ x, ENNReal.ofReal (cutoff x) ∂(volume : Measure E4) := by
      rw [hd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hF : (∫⁻ x, ENNReal.ofReal (cutoff x) ∂(volume : Measure E4)) ≠ ⊤ :=
      hObs ▸ measure_ne_top (m : Measure E4) Set.univ
    have hInt := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hCutPos) hCut.aestronglyMeasurable
    calc
      (m : Measure E4) Set.univ = ENNReal.ofReal (∫ x, cutoff x) := by
        rw [hObs,hInt,ENNReal.ofReal_toReal hF]
      _ ≤ ENNReal.ofReal E := ENNReal.ofReal_le_ofReal hCap
  · intro W hW hWU
    have hObs : (m : Measure E4) W =
        ∫⁻ x in W, ENNReal.ofReal (cutoff x) ∂(volume : Measure E4) := by
      rw [hd, withDensity_apply _ hW]
    have hF : (∫⁻ x in W, ENNReal.ofReal (cutoff x) ∂(volume : Measure E4)) ≠ ⊤ :=
      hObs ▸ measure_ne_top (m : Measure E4) W
    have hR : (∫ x in W, cutoff x) = ∫ x in W, raw x :=
      setIntegral_congr_fun hW (fun x hx => hEq (hWU hx))
    have hI := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hCutPos)
      ((hCut.integrableOn : IntegrableOn cutoff W (volume : Measure E4))).aestronglyMeasurable
    rw [hObs, ← hR, hI, ENNReal.ofReal_toReal hF]

private theorem exact_clipped_positive_cell_is_positive_on_the_open_outer_band
    (μ : Measure E4) (c : E4) (s R ε : ℝ) (hs : 0 < s)
    (hAbs : μ ≪ (volume : Measure E4))
    (Y : Set E4) (hY : (fun y : E4 => c+s • y) '' (actualLargeWeakLogNormalizedClip R s) = Y)
    (hPos : ENNReal.ofReal ε ≤ μ Y) :
    ENNReal.ofReal ε ≤
      Measure.map (actualLargeWeakLogInverseDilation c s) μ
        (Metric.ball 0 (Real.exp 1) \ Metric.ball 0 (Real.exp 1)⁻¹) := by
  let D := actualLargeWeakLogClosedSupport
  let f := actualLargeWeakLogInverseDilation c s
  let G : Set E4 := Metric.ball 0 (Real.exp 1) \ Metric.ball 0 (Real.exp 1)⁻¹
  let S : Set E4 := Metric.sphere 0 (Real.exp 1)
  have hfC : Continuous (fun x : E4 => s⁻¹ • (x-c)) := by fun_prop
  have hf : Measurable f := hfC.measurable
  obtain ⟨hQ, hQD, hDH, _, _⟩ := exact_selected_clip_lies_in_original_buffer R s
  have hM : (Measure.map f μ) (actualLargeWeakLogNormalizedClip R s) = μ Y := by
    rw [Measure.map_apply hf hQ, exact_original_dilation_preimage c s hs _, hY]
  have hSub : D ⊆ G ∪ S := by
    intro x hx
    by_cases h : x ∈ Metric.ball (0 : E4) (Real.exp 1)
    · exact Or.inl ⟨h, (hDH hx).2⟩
    · exact Or.inr (Metric.mem_sphere.mpr
        (le_antisymm (Metric.mem_closedBall.mp hx.1) (le_of_not_gt (fun hl => h (Metric.mem_ball.mpr hl)))))
  have hNull : (Measure.map f μ) S = 0 :=
    exact_original_finite_stage_sphere_null μ hAbs c s (Real.exp 1) hs
  calc
    ENNReal.ofReal ε ≤ (Measure.map f μ) (actualLargeWeakLogNormalizedClip R s) := by rw [hM]; exact hPos
    _ ≤ (Measure.map f μ) (G ∪ S) := measure_mono (hQD.trans hSub)
    _ ≤ (Measure.map f μ) G + (Measure.map f μ) S := measure_union_le _ _
    _ = (Measure.map f μ) G := by rw [hNull, add_zero]

private theorem large_original_log_grid_cannot_be_small
    (m : ℕ → FiniteMeasure E4) (c : ℕ → E4) (r R : ℕ → ℝ)
    (K : ℕ → ℕ) (raw : ℕ → E4 → ℝ)
    (hTop : ∀ n, (⨆ i : Fin (K n), (m n : Measure E4)
      (actualClippedUnitLogShell (c n) (Real.log (r n)) (R n) i.val)) ≠ ⊤)
    (hSmall : _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport.ActualUniformSmallFixedWidthLogShellBranch m c r R
      (fun n => ⨆ i : Fin (K n), (m n : Measure E4)
        (actualClippedUnitLogShell (c n) (Real.log (r n)) (R n) i.val)))
    (hLarge : _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport.ActualRawLargeUnitLogShellBranch raw m c r R K) : False := by
  obtain ⟨sel,k,ε,hSel,hε,hK,_,_,_,hPos,_,_⟩ := hLarge
  let M := fun n => ⨆ i : Fin (K n), (m n : Measure E4)
    (actualClippedUnitLogShell (c n) (Real.log (r n)) (R n) i.val)
  have hεM (n : ℕ) : ε ≤ (M (sel n)).toReal := by
    have hterm : (m (sel n) : Measure E4)
        (actualClippedUnitLogShell (c (sel n)) (Real.log (r (sel n))) (R (sel n)) (k n))
        ≤ M (sel n) :=
      le_iSup (fun i : Fin (K (sel n)) => (m (sel n) : Measure E4)
        (actualClippedUnitLogShell (c (sel n)) (Real.log (r (sel n))) (R (sel n)) i.val))
        ⟨k n,hK n⟩
    simpa only [ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_mono (hTop (sel n)) ((hPos n).le.trans hterm)
  have hε₀ : ε ≤ 0 :=
    ge_of_tendsto (hSmall.1.comp hSel.tendsto_atTop) (Eventually.of_forall hεM)
  exact (not_le_of_gt hε) hε₀

private theorem same_grid_positive_atom_refutes_original_small_branch
    (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (Mforce : ℝ)
    (source : ℕ → ℕ) (m : ℕ → FiniteMeasure E4) (c : ℕ → E4) (r R : ℕ → ℝ)
    (K : ℕ → ℕ) (a : ℝ) (ha : 0 < a)
    (hK : IsCompact K₀) (hU : IsOpen U) (hUO : U ⊆ O) (hOK : O ⊆ K₀)
    (hθ : Continuous θ) (hθK : ∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1)
    (hθU : ∀ x ∈ U, θ x = 1) (hgM : Measurable g)
    (hg : ∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀)
    (hG : ∀ x ∈ K₀, (g x).PosDef)
    (hWeak : ∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n))
    (hA : ∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀))
    (hMf : 0 ≤ Mforce) (hForce : ActualB2150NativeProjectedEnvelope g U A J Mforce)
    (hRad : ∀ n, 0 < r n ∧ r n < R n) (hR : Tendsto R atTop (𝓝 0))
    (hGrid : ActualRawPhysicalLogShellDecision U
      (fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n)))
      (fun n => nativeCutoffEnergyDensity K₀ θ g (A (source n)) (J (source n))) m c r R)
    (hKbound : ∀ n, 0 < K n ∧ Real.exp (Real.log (r n) + ((K n - 1 : ℕ) : ℝ)) < R n ∧
        R n ≤ Real.exp (Real.log (r n) + (K n : ℝ)))
    (hMoved : Tendsto (fun n => ((m n : Measure E4) (originalLogDefectRing (c n) (r n) (R n))).toReal)
      atTop (𝓝 a))
    (hSmall : _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport.ActualUniformSmallFixedWidthLogShellBranch m c r R
       (fun n => ⨆ i : Fin (K n), (m n : Measure E4)
         (actualClippedUnitLogShell (c n) (Real.log (r n)) (R n) i.val))) : False := by
  obtain ⟨K',_,_,_,_,_, hK', hAlt⟩ :=
    OriginalWeakPhysicalLogRingHasItsActualSmallCellNoNeckEnergy.the_same_original_weak_physical_log_ring_has_its_small_cell_no_neck_energy
        K₀ O U θ g A J Mforce source m c r R hK hU hUO hOK hθ hθK hθU hgM hg hG
        hWeak hA hMf hForce hRad hR hGrid
  have heq : K' = K := by
    funext n
    exact exact_same_selected_log_grid_is_unique (Real.log (r n)) (R n)
      ⟨(hK' n).1,(hK' n).2.1,(hK' n).2.2.1⟩ (hKbound n)
  subst K'
  rcases hAlt with hLarge | ⟨_,_,hZero,_⟩
  · exact large_original_log_grid_cannot_be_small m c r R K _
      (fun n => (hK' n).2.2.2) hSmall hLarge
  · exact (ne_of_gt ha) (tendsto_nhds_unique hMoved hZero)

private theorem native_b2880_original_selected_grid_stage_full_cutoff
    (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (source σ : ℕ → ℕ) (m : ℕ → FiniteMeasure E4)
    (c : ℕ → E4) (r R : ℕ → ℝ) (E : ℝ)
    (hK : IsCompact K₀) (hUO : U ⊆ O) (hOK : O ⊆ K₀) (hθ : Continuous θ)
    (hθK : ∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) (hθU : ∀ x ∈ U, θ x = 1)
    (hg : ∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀)
    (hG : ∀ x ∈ K₀, (g x).PosDef)
    (hWeak : ∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n))
    (hA : ∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀))
    (hBudget : ∀ j, (∫ x in K₀, nativeObservedEnergyDensity g (A (source j)) (J (source j)) x) ≤ E)
    (hGrid : ActualRawPhysicalLogShellDecision U
      (fun n => nativeObservedEnergyDensity g (A (source (σ n))) (J (source (σ n))))
      (fun n => nativeCutoffEnergyDensity K₀ θ g (A (source (σ n))) (J (source (σ n))))
      (m ∘ σ) c r R) :
    ∀ n, (m (σ n) : Measure E4) ≪ (volume : Measure E4) ∧
       (m (σ n) : Measure E4) Set.univ ≤ ENNReal.ofReal E ∧
       ∀ B : Set E4, MeasurableSet B → B ⊆ U →
         (m (σ n) : Measure E4) B = ENNReal.ofReal
           (∫ x in B, nativeObservedEnergyDensity g (A (source (σ n))) (J (source (σ n))) x) := by
  obtain ⟨_,density,hDens,_,_,_,_,_⟩ := hGrid
  intro n
  let j := σ n
  let i := source j
  obtain ⟨_,hIC,hCP,_,hEq,hInt⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g
      (A i) (J i) hK (hUO.trans hOK) hθ hθK hθU hg hG (hA i) (hWeak i).2.1
  have hρ : (m (σ n) : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (nativeCutoffEnergyDensity K₀ θ g (A i) (J i) x)) :=
    (hDens n).2.2.trans (withDensity_congr_ae (hDens n).2.1)
  exact exact_same_original_cutoff_mass_and_all_full_portions U _ _ (m (σ n)) E
    hρ hIC hCP hEq (hInt.trans (hBudget j))

def ExpectedOriginalPositiveWeakDefectFullPhysicalAnnulus : Prop :=
  ∀ (x₀ : E4) (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (Mforce E : ℝ)
    (source : ℕ → ℕ) (m : ℕ → FiniteMeasure E4) (μ η : FiniteMeasure E4)
    (center : ℕ → E4) (r ρ : ℕ → ℝ),
    let raw := fun j => nativeObservedEnergyDensity g (A (source j)) (J (source j))
    let cutoff := fun j => nativeCutoffEnergyDensity K₀ θ g (A (source j)) (J (source j))
    IsCompact K₀ → IsOpen U → x₀ ∈ U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    Measurable g → (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ Mforce → ActualB2150NativeProjectedEnvelope g U A J Mforce →
    0 ≤ E → (∀ j, (∫ x in K₀, raw j x) ≤ E) →
    Tendsto center atTop (𝓝 x₀) →
    ActualSameReturnedWeakDefectLogShells x₀ U raw cutoff m μ η center r ρ →
    0 < ((η : Measure E4) {x₀}).toReal →
    ∃ (offset : ℕ) (σ K sel k τ nextStage : ℕ → ℕ) (ε : ℝ)
      (clip pad : ℕ → FiniteMeasure E4) (Lclip Lpad : FiniteMeasure E4),
      let R := fun j => ρ (j+offset)
      let c := center ∘ σ
      let a := fun j => Real.log (r (σ j))
      let s := fun n => Real.exp (a (sel n) + (k n : ℝ))
      let Q := fun n => actualLargeWeakLogNormalizedClip (R (sel n)) (s n)
      let Y := fun n => actualClippedUnitLogShell (c (sel n)) (a (sel n)) (R (sel n)) (k n)
      let f := fun n => actualLargeWeakLogInverseDilation (c (sel n)) (s n)
      let aff := fun n (y : E4) => c (sel n) + s n • y
      let j := σ ∘ sel
      let stage := τ ∘ nextStage
      let D := actualLargeWeakLogClosedSupport
      let H : Set E4 := Metric.closedBall 0 (Real.exp 1) \ Metric.ball 0 (Real.exp 1)⁻¹
      let Kwin : Set E4 := Metric.closedBall 0 (2 * Real.exp 1) \ Metric.ball 0 ((Real.exp 1)⁻¹ / 2)
      let signed := fun n => actualLargeWeakLogScaledSignedDensity
        (A (source (j n))) (J (source (j n))) (c (sel n)) (s n)
      StrictMono σ ∧ StrictMono sel ∧ StrictMono τ ∧ StrictMono nextStage ∧
      StrictAnti R ∧ Tendsto R atTop (𝓝 0) ∧ (∀ n, 0 < r (σ n) ∧ r (σ n) < R n) ∧
      ActualRawPhysicalLogShellDecision U (raw ∘ σ) (cutoff ∘ σ) (m ∘ σ) c (r ∘ σ) R ∧
      (∀ n, 0 < K n ∧ Real.exp (a n + ((K n - 1 : ℕ) : ℝ)) < R n ∧
        R n ≤ Real.exp (a n + (K n : ℝ))) ∧
      Tendsto (fun n => ((m (σ n) : Measure E4) (originalLogDefectRing (c n) (r (σ n)) (R n))).toReal)
        atTop (𝓝 (((η : Measure E4) {x₀}).toReal)) ∧
      0 < ε ∧ (∀ n, k n < K (sel n)) ∧
      (∀ n, r (j n) ≤ s n ∧ s n < R (sel n)) ∧ Tendsto s atTop (𝓝 0) ∧
      ((∃ L₀ : ℕ, ∀ n, s n / r (j n) ≤ Real.exp (L₀ : ℝ)) ∨
        Tendsto (fun n => s n / r (j n)) atTop atTop) ∧
      (∀ n, MeasurableSet (Q n) ∧ aff n '' Q n = Y n ∧
        ENNReal.ofReal ε < (m (j n) : Measure E4) (Y n)) ∧
      D ⊆ H ∧ IsCompact Kwin ∧ H ⊆ interior Kwin ∧
      (∀ n, (clip n : Measure E4) = Measure.map (f n) ((m (j n) : Measure E4).restrict (Y n))) ∧
      (∀ n, (pad n : Measure E4) = (Measure.map (f n) (m (j n) : Measure E4)).restrict Kwin) ∧
      (∀ n, (clip n : Measure E4) = (pad n : Measure E4).restrict (Q n)) ∧
      Tendsto (clip ∘ stage) atTop (𝓝 Lclip) ∧ Tendsto (pad ∘ stage) atTop (𝓝 Lpad) ∧
      (Lclip : Measure E4) Dᶜ = 0 ∧ ENNReal.ofReal ε ≤ (Lclip : Measure E4) D ∧
      (Lclip : Measure E4) ≤ (Lpad : Measure E4) ∧
      (Lpad : Measure E4) Kwinᶜ = 0 ∧ (Lpad : Measure E4) Set.univ ≤ ENNReal.ofReal E ∧
      (∀ φ : BoundedContinuousFunction E4 ℝ,
        Tendsto (fun n => ∫ y in Q (stage n), φ y * signed (stage n) y)
          atTop (𝓝 (∫ y, φ y ∂(Lclip : Measure E4)))) ∧
      (∀ᶠ n in atTop, aff (stage n) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad (stage n) : Measure E4) B =
            ENNReal.ofReal (∫ x in aff (stage n) '' B, raw (j (stage n)) x)) ∧
      (∀ δ eGeom : ℝ, 0 < δ → 0 < eGeom →
        ∃ (T old : Finset E4) (rAtom oldRadius : E4 → ℝ),
          let Cpt := H \ ⋃ x ∈ T, Metric.ball x (rAtom x)
          (∀ x, x ∈ T ↔ x ∈ H ∧ ENNReal.ofReal δ ≤ (Lpad : Measure E4) {x}) ∧
          (∀ x ∈ T, 0 < rAtom x ∧ rAtom x < eGeom ∧
            Metric.closedBall x (rAtom x) ⊆ interior Kwin) ∧
          (∀ x ∈ T, ∀ y ∈ T, x ≠ y →
            Disjoint (Metric.closedBall x (rAtom x)) (Metric.closedBall y (rAtom y))) ∧
          (∀ x ∈ T, (Lpad : Measure E4) (H ∩ Metric.ball x (rAtom x)) ≤
            (Lpad : Measure E4) {x} + ENNReal.ofReal eGeom) ∧
          IsCompact Cpt ∧
          (∀ x ∈ H, x ∉ T → ∃ t > 0,
            Metric.closedBall x t ⊆ interior Kwin ∧
            (Lpad : Measure E4) (Metric.closedBall x t) < ENNReal.ofReal δ ∧
            ∀ᶠ n in atTop, (pad (stage n) : Measure E4) (Metric.closedBall x t) < ENNReal.ofReal δ) ∧
          BufferedOriginalResidualCover Cpt Kwin old oldRadius (Lpad : Measure E4)
            (fun n => (pad (stage n) : Measure E4)) (fun n => (m (j (stage n)) : Measure E4))
            (c ∘ sel ∘ stage) (s ∘ stage) δ eGeom)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem the_same_original_positive_weak_defect_has_its_full_physical_log_annulus :
    ExpectedOriginalPositiveWeakDefectFullPhysicalAnnulus := by
  classical
  intro x₀ K₀ O U θ g A J Mforce E source m μ η center r ρ raw cutoff
    hK hU hx₀ hUO hOK hθ hθK hθU hgM hg hG hWeak hA hMf hForce hE hBudget hCenter hAnn hAtom
  obtain ⟨offset,σ,K,C,hσ,hAnti,hR,_,_,hRad,hKBound,hGrid,hMoved,hAlt⟩ :=
    OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit.the_same_original_large_weak_log_cell_has_its_actual_positive_signed_rescaled_limit
      x₀ K₀ O U θ g A J Mforce source m μ η center r ρ
      hK hU hUO hOK hθ hθK hθU hgM hg hG hWeak hA hMf hForce hAnn
  let R := fun n => ρ (n+offset)
  let c := center ∘ σ
  let a := fun n => Real.log (r (σ n))
  rcases hAlt with hSmall | hLarge
  · exact False.elim (same_grid_positive_atom_refutes_original_small_branch
      K₀ O U θ g A J Mforce (source ∘ σ) (m ∘ σ) c (r ∘ σ) R K
        (((η : Measure E4) {x₀}).toReal) hAtom hK hU hUO hOK hθ hθK hθU hgM hg hG hWeak hA hMf hForce
        hRad hR hGrid hKBound hMoved hSmall)
  obtain ⟨sel,k,ε,Eclip,τ,clip,Lclip,hSel,hε,hIdx,hSR,hSZero,_,hPosCell,_,hRegime,
    _,hτ,hMNorm,_,hEach,_,_,hClipWeak,hClipSupp,_,hClipPos,_,hSignedLim⟩ := hLarge
  let s := fun n => Real.exp (a (sel n) + (k n : ℝ))
  let Q := fun n => actualLargeWeakLogNormalizedClip (R (sel n)) (s n)
  let Y := fun n => actualClippedUnitLogShell (c (sel n)) (a (sel n)) (R (sel n)) (k n)
  let f := fun n => actualLargeWeakLogInverseDilation (c (sel n)) (s n)
  let aff := fun n (y : E4) => c (sel n) + s n • y
  let j := σ ∘ sel
  let D := actualLargeWeakLogClosedSupport
  let H := exactOriginalLogInner
  let Kwin := exactOriginalLogBuffer
  let signed := fun n => actualLargeWeakLogScaledSignedDensity
        (A (source (j n))) (J (source (j n))) (c (sel n)) (s n)
  have hs (n : ℕ) : 0 < s n := Real.exp_pos _
  have hf (n : ℕ) : Measurable (f n) := by
    have hc : Continuous (fun x : E4 => (s n)⁻¹ • (x-c (sel n))) := by fun_prop
    exact hc.measurable
  obtain ⟨_,_,hDH,hKwin,hHKwin⟩ := exact_selected_clip_lies_in_original_buffer (R (sel 0)) (s 0)
  have hQw (n : ℕ) : Q n ⊆ Kwin :=
    ((exact_selected_clip_lies_in_original_buffer (R (sel n)) (s n)).2.1.trans hDH).trans
      (hHKwin.trans interior_subset)
  have hDec := native_b2880_original_selected_grid_stage_full_cutoff K₀ O U θ g A J source σ m c
    (r ∘ σ) R E hK hUO hOK hθ hθK hθU hg hG hWeak hA hBudget hGrid
  have hBfull (n : ℕ) : (Measure.map (f n) (m (j n) : Measure E4)) Set.univ ≤ ENNReal.ofReal E := by
    rw [Measure.map_apply (hf n) MeasurableSet.univ, Set.preimage_univ]
    exact (hDec (sel n)).2.1
  let pad : ℕ → FiniteMeasure E4 := fun n =>
    ⟨(Measure.map (f n) (m (j n) : Measure E4)).restrict Kwin,
      ⟨lt_of_le_of_lt ((Measure.restrict_apply_le _ _).trans (hBfull n)) ENNReal.ofReal_lt_top⟩⟩
  have hClipPad (n : ℕ) : (clip n : Measure E4) = (pad n : Measure E4).restrict (Q n) :=
    (hMNorm n).trans (exact_same_native_clip_is_pad_restriction (m (j n) : Measure E4)
      (c (sel n)) (s n) (hs n) (Q n) (Y n) (hEach n).1 (hEach n).2.1 (hQw n))
  have hStdBand (n : ℕ) : ENNReal.ofReal ε ≤
      (Measure.map (f n) (m (j n) : Measure E4))
        (Metric.ball 0 (Real.exp 1) \ Metric.ball 0 (Real.exp 1)⁻¹) :=
    exact_clipped_positive_cell_is_positive_on_the_open_outer_band (m (j n) : Measure E4)
      (c (sel n)) (s n) (R (sel n)) ε (hs n) (hDec (sel n)).1 (Y n) (hEach n).2.1 (hPosCell n).le
  let μσ := fun n => (m (σ n) : Measure E4)
  let idx := sel ∘ τ
  let pτ := c ∘ idx
  let sτ := s ∘ τ
  have hIdxMono : StrictMono idx := hSel.comp hτ
  obtain ⟨padded,nextStage,Lpad,hNext,_,hPadded,hFullWeak,hFullSupp,hFullMass,hFullPos,hFullRead,hAtoms⟩ :=
    OriginalSelectedSeparatorWindowHasItsActualWeakMeasureAndAtoms.the_same_selected_separator_window_has_its_actual_weak_measure_and_atoms
      μσ idx pτ sτ E ε hIdxMono (fun n => hs (τ n)) hE hε
        (fun n => (hDec (idx n)).2.1) (fun n => hStdBand (τ n))
  let stage := τ ∘ nextStage
  have hPadID (n : ℕ) : padded n = pad (τ n) := by
    apply Subtype.ext
    exact hPadded n
  have hFullW : Tendsto (pad ∘ stage) atTop (𝓝 Lpad) :=
    hFullWeak.congr (fun n => hPadID (nextStage n))
  have hClipW : Tendsto (clip ∘ stage) atTop (𝓝 Lclip) :=
    hClipWeak.comp hNext.tendsto_atTop
  have hPadStageSupp (n : ℕ) : (pad (stage n) : Measure E4) Kwinᶜ = 0 := by
    change ((Measure.map (f (stage n)) (m (j (stage n)) : Measure E4)).restrict Kwin) Kwinᶜ = 0
    have hempty : Kwinᶜ ∩ Kwin = (∅ : Set E4) := by
      ext x
      constructor
      · intro hx
        exact (hx.1 hx.2).elim
      · intro hx
        exact False.elim hx
    rw [Measure.restrict_apply hKwin.isClosed.measurableSet.compl, hempty, measure_empty]
  have hPadStageMass (n : ℕ) : (pad (stage n) : Measure E4) Set.univ ≤ ENNReal.ofReal E :=
    (Measure.restrict_apply_le _ _).trans (hBfull (stage n))
  have hNonempty : H.Nonempty := by
    by_contra h
    have he : H = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hf : ENNReal.ofReal ε ≤ (Lpad : Measure E4) H := hFullPos
    rw [he,measure_empty] at hf
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hε)) hf
  obtain ⟨z,hz⟩ := hNonempty
  have hDom : (Lclip : Measure E4) ≤ (Lpad : Measure E4) :=
    exact_native_clip_weak_limit_is_dominated (pad ∘ stage) (clip ∘ stage) (Q ∘ stage) Lclip Lpad E hE hKwin
      z (hHKwin.trans interior_subset hz) (fun n => hClipPad (stage n)) (fun n => (hEach (stage n)).1)
      hPadStageSupp hPadStageMass hFullW hClipW
  have hStageStrict : StrictMono stage := hτ.comp hNext
  have hcStage : Tendsto (c ∘ sel ∘ stage) atTop (𝓝 x₀) :=
    hCenter.comp (hσ.comp (hSel.comp hStageStrict)).tendsto_atTop
  have hsStage : Tendsto (s ∘ stage) atTop (𝓝 0) := hSZero.comp hStageStrict.tendsto_atTop
  have hImage := OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow.the_actual_affine_images_enter_the_same_physical_neighborhood
    x₀ U 1 (c ∘ sel ∘ stage) (s ∘ stage) hU hx₀ zero_lt_one hcStage hsStage Kwin hKwin
  have hFullPhys : ∀ᶠ n in atTop, aff (stage n) '' Kwin ⊆ U ∧
      ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
        (pad (stage n) : Measure E4) B =
          ENNReal.ofReal (∫ x in aff (stage n) '' B, raw (j (stage n)) x) := by
    filter_upwards [hImage] with n hn
    have hUWindow : aff (stage n) '' Kwin ⊆ U := hn.trans inter_subset_left
    refine ⟨hUWindow,?_⟩
    intro B hB hBK
    obtain ⟨hPre,hM⟩ := hFullRead (nextStage n) B hB hBK
    have hMeas : MeasurableSet (aff (stage n) '' B) := by
      have heq : (f (stage n)) ⁻¹' B = aff (stage n) '' B := hPre
      exact Eq.mp (congrArg MeasurableSet heq) (hf (stage n) hB)
    have hInside : aff (stage n) '' B ⊆ U :=
      (Set.image_mono hBK).trans hUWindow
    have hMB : (pad (stage n) : Measure E4) B = (m (j (stage n)) : Measure E4) (aff (stage n) '' B) := by
      have hp : (padded (nextStage n) : Measure E4) B = (pad (stage n) : Measure E4) B :=
        congrArg (fun u : FiniteMeasure E4 => (u : Measure E4) B) (hPadID (nextStage n))
      exact hp.symm.trans hM
    exact hMB.trans ((hDec (sel (stage n))).2.2 _ hMeas hInside)
  refine ⟨offset,σ,K,sel,k,τ,nextStage,ε,clip,pad,Lclip,Lpad,
    hσ,hSel,hτ,hNext,hAnti,hR,hRad,hGrid,hKBound,hMoved,hε,hIdx,hSR,hSZero,hRegime,
    (fun n => ⟨(hEach n).1,(hEach n).2.1,hPosCell n⟩),hDH,hKwin,hHKwin,hMNorm,
    (fun _ => rfl),hClipPad,hClipW,hFullW,hClipSupp,hClipPos,hDom,hFullSupp,hFullMass,
    (fun φ => (hSignedLim φ).comp hNext.tendsto_atTop),hFullPhys,?_⟩
  intro δ eGeom hδ hεGeom
  obtain ⟨T,hT,hNonatom,_⟩ := hAtoms δ hδ
  obtain ⟨_,rAtom,oldRadius,old,hAtomRad,hDis,_,hCpt,_,_,_,_,hBuf⟩ :=
    OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover.the_same_selected_separator_atoms_have_their_actual_buffered_physical_cover
      μσ idx nextStage pτ sτ padded Lpad T δ eGeom hIdxMono hNext (fun n => hs (τ n)) hδ hεGeom hPadded hT hNonatom
  refine ⟨T,old,rAtom,oldRadius,hT,?_,hDis,(fun x hx => (hAtomRad x hx).2.2.2.2),
    hCpt,?_,?_⟩
  · intro x hx
    exact ⟨(hAtomRad x hx).1,(hAtomRad x hx).2.1,(hAtomRad x hx).2.2.1⟩
  · intro x hx hnot
    obtain ⟨t,ht,hIn,hMass,hEv⟩ := hNonatom x hx hnot
    refine ⟨t,ht,hIn,hMass,?_⟩
    filter_upwards [hEv] with n hn
    have hp : (padded (nextStage n) : Measure E4) (Metric.closedBall x t) =
        (pad (stage n) : Measure E4) (Metric.closedBall x t) :=
      congrArg (fun u : FiniteMeasure E4 => (u : Measure E4) (Metric.closedBall x t)) (hPadID (nextStage n))
    exact hp.symm.trans_lt hn
  · have hEq : (fun n => (padded (nextStage n) : Measure E4)) =
        (fun n => (pad (stage n) : Measure E4)) :=
      funext (fun n => congrArg (fun u : FiniteMeasure E4 => (u : Measure E4)) (hPadID (nextStage n)))
    rw [hEq] at hBuf
    exact hBuf

#print axioms the_same_original_positive_weak_defect_has_its_full_physical_log_annulus

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakLogCellHasItsActualFullPhysicalAnnulus.the_same_original_positive_weak_defect_has_its_full_physical_log_annulus
  let duties : Array (Name × String × Nat) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit,"the_same_original_large_weak_log_cell_has_its_actual_positive_signed_rescaled_limit",31),
    (`KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogRingHasItsActualSmallCellNoNeckEnergy,"the_same_original_weak_physical_log_ring_has_its_small_cell_no_neck_energy",30),
    (`KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau,"the_actual_native_curvature_cutoff_keeps_its_own_energy",15),
    (`KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorWindowHasItsActualWeakMeasureAndAtoms,"the_same_selected_separator_window_has_its_actual_weak_measure_and_atoms",12),
    (`KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover,"the_same_selected_separator_atoms_have_their_actual_buffered_physical_cover",18),
    (`KnotHolonomy.ProofExecution20261113.OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow,"the_actual_affine_images_enter_the_same_physical_neighborhood",12),
    (`KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure,"actual_compact_native_physical_measures_select_their_weak_limit",8),
    (`KnotHolonomy.ProofExecution20261113.OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit,"actual_large_weak_positive_dilations_are_two_sided",3),
    (`KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms,"d191_window_shell_geometry",2)]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let used ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 1000 do
    let stack ← pending.get
    if stack.isEmpty then break
    let n := stack.back!
    pending.set stack.pop
    let some decl := env.find? n | throwError "B2880_WHOLE_NATIVE_MISSING_LOCAL {n}"
    let some pf := decl.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := pf.forEach fun e => do
      if let .const f _ := e then
        if (env.getModuleIdxFor? f).isNone && !(← seen.get).contains f then
          seen.modify (·.push f)
          pending.modify (·.push f)
      if e.isApp then
        if let .const f _ := e.getAppFn then
          if duties.any (fun row => f.toString.endsWith ("." ++ row.2.1)) then
            used.modify (·.push (f,n,e.getAppNumArgs'))
    liftM walk
  unless (← pending.get).isEmpty do throwError "B2880_WHOLE_NATIVE_REACHABILITY_LIMIT"
  for (home,leaf,k) in duties do
    let us := (← used.get).filter (fun z => z.1.toString.endsWith ("." ++ leaf))
    let ar := us.foldl (fun m z => max m z.2.2) 0
    unless !us.isEmpty && ar == k do throwError "B2880_WHOLE_NATIVE_ACTUAL_ARGC {leaf} expected={k} actual={ar}"
    let good := us.filter (fun z => z.2.2 == k)
    unless good.all (fun z => (env.getModuleIdxFor? z.1).map (fun i => env.header.moduleNames[i]!) == some home) do
      throwError "B2880_WHOLE_NATIVE_ACTUAL_ORIGIN {leaf}"
    logInfo m!"B2880_WHOLE_NATIVE_ACTUAL {leaf} argv={ar} home={home} proof={good.toList}"
  let ax ← Lean.collectAxioms root
  unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do
    throwError "B2880_WHOLE_NATIVE_NONSTANDARD_AXIOMS {ax}"
  logInfo m!"B2880_WHOLE_NATIVE_STD3 {root} {ax}"

end KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakLogCellHasItsActualFullPhysicalAnnulus
