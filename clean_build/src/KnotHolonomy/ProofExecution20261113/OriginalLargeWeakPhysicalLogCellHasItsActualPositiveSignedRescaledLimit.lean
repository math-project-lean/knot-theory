import KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation
import KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms
import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport

noncomputable section
open Set Filter MeasureTheory Function
open scoped BigOperators ENNReal NNReal Topology
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)

local notation "nativeObservedEnergyDensity" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.nativeObservedEnergyDensity
local notation "nativeCutoffEnergyDensity" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.nativeCutoffEnergyDensity
local notation "OriginalNativeAffineWeakRows" => _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph.OriginalNativeAffineWeakRows
local notation "ActualB2150NativeProjectedEnvelope" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound.ActualB2150NativeProjectedEnvelope
local notation "ActualRawPhysicalLogShellDecision" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport.ActualRawPhysicalLogShellDecision
local notation "ActualUniformSmallFixedWidthLogShellBranch" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport.ActualUniformSmallFixedWidthLogShellBranch
local notation "actualNormalizedUnitLogCell" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport.actualNormalizedUnitLogCell
local notation "actualClippedUnitLogShell" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport.actualClippedUnitLogShell
local notation "ActualSameReturnedWeakDefectLogShells" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ActualSameReturnedWeakDefectLogShells

open OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation
  (originalLogDefectRing originalLogDefectVolume originalWeakLogSignedCoordinateDensity)

namespace KnotHolonomy.ProofExecution20261113.OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open private d191_restricted_window_subsequence from
  KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms

/-- The existing normalized unit logarithmic cell, only its actual clipped part. -/
def actualLargeWeakLogNormalizedClip (R s : ℝ) : Set E4 :=
  actualNormalizedUnitLogCell ∩ Metric.ball 0 (R/s)

/-- Fixed compact support for all true inverse dilation images of those clips. -/
def actualLargeWeakLogClosedSupport : Set E4 :=
  Metric.closedBall 0 (Real.exp 1) \ Metric.ball 0 1

/-- The original positive inverse dilation, with its actual selected center and radius. -/
def actualLargeWeakLogInverseDilation (c : E4) (s : ℝ) (x : E4) : E4 :=
  s⁻¹ • (x-c)

/-- Real signed coefficient transported with the true oriented four-dimensional Jacobian. -/
def actualLargeWeakLogScaledSignedDensity (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (c : E4) (s : ℝ) (y : E4) : ℝ :=
  s^4 * ((4 * Real.pi^2) * originalWeakLogSignedCoordinateDensity A J (c+s • y))

/-- Measurability of the exact original normalized clipped cell, not of a substitute full unit shell. -/
private theorem actual_normalized_large_weak_clip_is_measurable (R s : ℝ) :
    MeasurableSet (actualLargeWeakLogNormalizedClip R s) := by
  change MeasurableSet ({y : E4 | ‖y‖ ∈ Ioc 1 (Real.exp 1)} ∩ Metric.ball 0 (R/s))
  exact (measurableSet_Ioc.preimage continuous_norm.measurable).inter measurableSet_ball

private theorem actual_large_weak_closed_shell_is_compact_and_closed :
    IsCompact actualLargeWeakLogClosedSupport ∧ IsClosed actualLargeWeakLogClosedSupport := by
  unfold actualLargeWeakLogClosedSupport
  exact ⟨(isCompact_closedBall (0 : E4) _).diff Metric.isOpen_ball,
    Metric.isClosed_closedBall.sdiff Metric.isOpen_ball⟩

private theorem actual_normalized_large_weak_clip_stays_in_the_closed_shell (R s : ℝ) :
    actualLargeWeakLogNormalizedClip R s ⊆ actualLargeWeakLogClosedSupport := by
  intro y hy
  have h : 1 < ‖y‖ ∧ ‖y‖ ≤ Real.exp 1 := hy.1
  exact ⟨Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using h.2),
    fun hb => (not_lt_of_ge h.1.le) (by simpa only [dist_zero_right] using Metric.mem_ball.mp hb)⟩

private theorem actual_large_weak_positive_dilations_are_two_sided (c : E4) (s : ℝ) (hs : 0 < s) :
    (∀ y : E4, actualLargeWeakLogInverseDilation c s (c+s • y) = y) ∧
    (∀ x : E4, c+s • actualLargeWeakLogInverseDilation c s x = x) := by
  constructor
  · intro y
    unfold actualLargeWeakLogInverseDilation
    rw [show c+s • y-c = s • y by abel, smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  · intro x
    unfold actualLargeWeakLogInverseDilation
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    abel

private theorem actual_native_affine_dilates_the_clip_with_its_true_truncation
    (c : E4) (a R : ℝ) (k : ℕ) :
    let s := Real.exp (a + (k : ℝ))
    (fun y : E4 => c+s • y) '' actualLargeWeakLogNormalizedClip R s =
      actualClippedUnitLogShell c a R k := by
  intro s
  have hs : 0 < s := Real.exp_pos _
  have hd (y : E4) : dist (c+s • y) c = s * ‖y‖ := by
    rw [dist_eq_norm,show c+s • y-c = s • y by abel,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  have hu : Real.exp (a+(k : ℝ)+1) = (Real.exp 1)*s := by
    dsimp only [s]
    rw [Real.exp_add,mul_comm]
  have hiff (y : E4) : y ∈ actualLargeWeakLogNormalizedClip R s ↔
      c+s • y ∈ actualClippedUnitLogShell c a R k := by
    change ((1 < ‖y‖ ∧ ‖y‖ ≤ Real.exp 1) ∧ dist y 0 < R/s) ↔
      (s < dist (c+s • y) c ∧ dist (c+s • y) c ≤ Real.exp (a+(k : ℝ)+1) ∧ dist (c+s • y) c < R)
    rw [dist_zero_right,hd,hu]
    constructor
    · rintro ⟨⟨hl,hh⟩,hR⟩
      refine ⟨?_,?_,?_⟩
      · simpa only [mul_one] using mul_lt_mul_of_pos_left hl hs
      · simpa only [mul_comm s (Real.exp 1)] using mul_le_mul_of_nonneg_left hh hs.le
      · simpa only [mul_comm s ‖y‖] using (lt_div_iff₀ hs).mp hR
    · rintro ⟨hl,hh,hR⟩
      have hl' : (1 : ℝ) * s < ‖y‖ * s := calc
        _ = s := one_mul s
        _ < s * ‖y‖ := hl
        _ = _ := mul_comm s ‖y‖
      have hh' : ‖y‖ * s ≤ Real.exp 1 * s := calc
        _ = s * ‖y‖ := mul_comm ‖y‖ s
        _ ≤ _ := hh
      refine ⟨⟨(mul_lt_mul_iff_left₀ hs).mp hl',(mul_le_mul_iff_left₀ hs).mp hh'⟩,?_⟩
      exact (lt_div_iff₀ hs).mpr (by simpa only [mul_comm s ‖y‖] using hR)
  have hTwo := (actual_large_weak_positive_dilations_are_two_sided c s hs).2
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (hiff y).mp hy
  · intro hx
    refine ⟨actualLargeWeakLogInverseDilation c s x, (hiff _).mpr ?_,hTwo x⟩
    rw [hTwo]
    exact hx

private theorem actual_normalized_raw_large_cell_is_supported_on_the_same_fixed_shell
    (m : FiniteMeasure E4) (c : E4) (a R : ℝ) (k : ℕ) :
    let s := Real.exp (a + (k : ℝ))
    let Y := actualClippedUnitLogShell c a R k
    let n := Measure.map (actualLargeWeakLogInverseDilation c s) ((m : Measure E4).restrict Y)
    n Set.univ = (m : Measure E4) Y ∧
      n actualLargeWeakLogClosedSupportᶜ = 0 ∧
      n actualLargeWeakLogClosedSupport = (m : Measure E4) Y := by
  intro s Y n
  have hs : 0 < s := Real.exp_pos _
  let G := actualLargeWeakLogInverseDilation c s
  have hGc : Continuous (fun x : E4 => s⁻¹ • (x-c)) := by fun_prop
  have hg : Measurable G := hGc.measurable
  have hY : Y ⊆ G ⁻¹' actualLargeWeakLogClosedSupport := by
    intro x hx
    have H : (fun y : E4 => c+s • y) '' actualLargeWeakLogNormalizedClip R s = Y :=
      actual_native_affine_dilates_the_clip_with_its_true_truncation c a R k
    rw [← H] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change actualLargeWeakLogInverseDilation c s (c+s • y) ∈ actualLargeWeakLogClosedSupport
    rw [(actual_large_weak_positive_dilations_are_two_sided c s hs).1]
    exact actual_normalized_large_weak_clip_stays_in_the_closed_shell R s hy
  have hK := actual_large_weak_closed_shell_is_compact_and_closed.2.measurableSet
  have hu : n Set.univ = (m : Measure E4) Y := by
    change (Measure.map G ((m : Measure E4).restrict Y)) Set.univ = _
    rw [Measure.map_apply hg MeasurableSet.univ,Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  have hc : n actualLargeWeakLogClosedSupportᶜ = 0 := by
    change (Measure.map G ((m : Measure E4).restrict Y)) actualLargeWeakLogClosedSupportᶜ = _
    rw [Measure.map_apply hg hK.compl,Measure.restrict_apply (hg hK.compl)]
    have h0 : G ⁻¹' actualLargeWeakLogClosedSupportᶜ ∩ Y = ∅ := by
      ext x
      exact ⟨fun hx => False.elim (hx.1 (hY hx.2)),by simp⟩
    rw [h0,measure_empty]
  have hmass : n actualLargeWeakLogClosedSupport = (m : Measure E4) Y := by
    change (Measure.map G ((m : Measure E4).restrict Y)) actualLargeWeakLogClosedSupport = _
    rw [Measure.map_apply hg hK,Measure.restrict_apply (hg hK),Set.inter_eq_right.mpr hY]
  exact ⟨hu,hc,hmass⟩

def ExpectedActualClosedLogClipCompactSubsequence : Prop :=
  ∀ (raw : ℕ → Measure E4) (E ε : ℝ),
    0 ≤ E → 0 < ε →
    (∀ n, raw n Set.univ ≤ ENNReal.ofReal E) →
    (∀ n, ENNReal.ofReal ε ≤ raw n actualLargeWeakLogClosedSupport) →
    (∀ n, raw n actualLargeWeakLogClosedSupportᶜ = 0) →
    ∃ (m : ℕ → FiniteMeasure E4) (τ : ℕ → ℕ) (L : FiniteMeasure E4),
      StrictMono τ ∧ (∀ n, (m n : Measure E4) = raw n) ∧
      Tendsto (m ∘ τ) atTop (𝓝 L) ∧ (L : Measure E4) actualLargeWeakLogClosedSupportᶜ = 0 ∧
      (L : Measure E4) Set.univ ≤ ENNReal.ofReal E ∧
      ENNReal.ofReal ε ≤ (L : Measure E4) actualLargeWeakLogClosedSupport

theorem the_actual_closed_native_log_clip_measures_have_a_nonzero_weak_subsequence :
    ExpectedActualClosedLogClipCompactSubsequence := by
  intro raw E ε hE hε hMass hPositive hSupport
  have hK := actual_large_weak_closed_shell_is_compact_and_closed
  obtain ⟨m,τ,L,hτ,hm,hT,hSupp,hUpper,hLower⟩ :=
    d191_restricted_window_subsequence raw actualLargeWeakLogClosedSupport
      actualLargeWeakLogClosedSupport E ε hK.1 hK.2 Subset.rfl hE hε hMass hPositive
  have hEq (n : ℕ) : (m n : Measure E4) = raw n := by
    have hAE : ∀ᵐ y ∂raw n, y ∈ actualLargeWeakLogClosedSupport := by
      rw [ae_iff]
      exact hSupport n
    exact (hm n).trans (Measure.restrict_eq_self_of_ae_mem hAE)
  exact ⟨m,τ,L,hτ,hEq,hT,hSupp,hUpper,hLower⟩

/-- Original Cartier volume, with no sign change because the selected logarithmic dilation is positive. -/
private theorem actual_signed_integrand_scales_on_the_same_measurable_clip
    (c : E4) (s : ℝ) (hs : 0 < s) (Q Y : Set E4) (hQ : MeasurableSet Q)
    (hY : MeasurableSet Y) (hEq : (fun y : E4 => c+s • y) '' Q = Y)
    (F : E4 → ℝ) (hI : IntegrableOn F Y (volume : Measure E4)) :
    IntegrableOn (fun y : E4 => s^4 * F (c+s • y)) Q (volume : Measure E4) ∧
      (∫ y in Q, s^4 * F (c+s • y)) = ∫ x in Y, F x := by
  have hI₀ : Integrable (Y.indicator F) (volume : Measure E4) :=
    (integrable_indicator_iff hY).2 hI
  have hIR := _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport.actual_native_positive_affine_quartic_density_is_integrable
    c s hs (Y.indicator F) hI₀
  have hIQ : IntegrableOn (fun y : E4 => s^4 * F (c+s • y)) Q (volume : Measure E4) := by
    apply hIR.integrableOn.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hQ] with y hy
    have hy' : c+s • y ∈ Y := hEq ▸ (mem_image_of_mem (fun z : E4 => c+s • z) hy)
    change s^4 * (Y.indicator F) (c+s • y) = s^4 * F (c+s • y)
    rw [Set.indicator_of_mem hy']
  have hh := _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport.actual_closed_native_rank_four_affine_volume_identity
    c s hs Q hQ F
  rw [hEq] at hh
  exact ⟨hIQ,hh.symm⟩

/-- No pointwise positivity of the signed coefficient is required: only the actual YM-minus-signed defect. -/
private theorem actual_clipped_native_affine_bounded_tests_have_their_two_density_difference
    (c : E4) (s : ℝ) (hs : 0 < s) (Q Y : Set E4) (hQ : MeasurableSet Q)
    (hEq : (fun y : E4 => c+s • y) '' Q = Y)
    (m : FiniteMeasure E4) (raw signed : E4 → ℝ)
    (hR : IntegrableOn raw Y (volume : Measure E4)) (hS : IntegrableOn signed Y (volume : Measure E4))
    (hM : (m : Measure E4).restrict Y =
      ((volume : Measure E4).restrict Y).withDensity (fun x => ENNReal.ofReal (raw x)))
    (hRawPos : ∀ x, 0 ≤ raw x)
    (hDiffPos : ∀ᵐ x ∂((volume : Measure E4).restrict Y), 0 ≤ raw x - signed x)
    (φ : BoundedContinuousFunction E4 ℝ) :
    |(∫ y, φ y ∂Measure.map (actualLargeWeakLogInverseDilation c s) ((m : Measure E4).restrict Y)) -
      ∫ y in Q, φ y * (s^4 * signed (c+s • y))| ≤
        ‖φ‖ * ∫ x in Y, (raw x - signed x) := by
  let μ := (volume : Measure E4).restrict Y
  let G := actualLargeWeakLogInverseDilation c s
  have hcG₀ : Continuous (fun x : E4 => s⁻¹ • (x-c)) := by fun_prop
  have hcG : Continuous G := hcG₀
  let w := fun x => φ (G x)
  have hwC : Continuous w := φ.continuous.comp hcG
  have hwB (x : E4) : ‖w x‖ ≤ ‖φ‖ := φ.norm_coe_le_norm (G x)
  have hRI : Integrable raw μ := hR
  have hSI : Integrable signed μ := hS
  have hRφ : Integrable (fun x => raw x * w x) μ :=
    hRI.mul_bdd hwC.aestronglyMeasurable (Eventually.of_forall hwB)
  have hSφ : Integrable (fun x => signed x * w x) μ :=
    hSI.mul_bdd hwC.aestronglyMeasurable (Eventually.of_forall hwB)
  have hDφ : Integrable (fun x => (raw x - signed x) * w x) μ :=
    (hRI.sub hSI).mul_bdd hwC.aestronglyMeasurable (Eventually.of_forall hwB)
  have hDens : AEMeasurable (fun x => ENNReal.ofReal (raw x)) μ :=
    hRI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hTop : ∀ᵐ x ∂μ, ENNReal.ofReal (raw x) < ⊤ := Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hTestR : (∫ y, φ y ∂Measure.map G ((m : Measure E4).restrict Y)) =
      ∫ x, raw x * w x ∂μ := by
    rw [integral_map hcG.measurable.aemeasurable φ.continuous.aestronglyMeasurable,
      hM,integral_withDensity_eq_integral_toReal_smul₀ hDens hTop]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by simp only [ENNReal.toReal_ofReal (hRawPos x),smul_eq_mul,w])
  have hTestS : (∫ y in Q, φ y * (s^4 * signed (c+s • y))) =
      ∫ x, signed x * w x ∂μ := by
    have hA := _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport.actual_closed_native_rank_four_affine_volume_identity
      c s hs Q hQ (fun x => signed x * w x)
    rw [hEq] at hA
    change _ = ∫ x in Y, signed x * w x
    rw [hA]
    apply setIntegral_congr_fun hQ
    intro y hy
    have hh := (actual_large_weak_positive_dilations_are_two_sided c s hs).1 y
    dsimp only [w,G]
    rw [hh]
    ring
  change |(∫ y, φ y ∂Measure.map G ((m : Measure E4).restrict Y)) -
      ∫ y in Q, φ y * (s^4 * signed (c+s • y))| ≤ ‖φ‖ * ∫ x, (raw x - signed x) ∂μ
  rw [hTestR,hTestS,←integral_sub hRφ hSφ]
  have hEqI : (∫ x, (raw x * w x - signed x * w x) ∂μ) =
      ∫ x, (raw x - signed x) * w x ∂μ := by
    exact integral_congr_ae (Eventually.of_forall (fun _ => by ring))
  rw [hEqI,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  refine integral_mono_ae hDφ.norm ((hRI.sub hSI).const_mul ‖φ‖) ?_
  filter_upwards [hDiffPos] with x hx
  rw [norm_mul,Real.norm_eq_abs (raw x-signed x),abs_of_nonneg hx,mul_comm ‖φ‖]
  exact mul_le_mul_of_nonneg_left (hwB x) hx

def ExpectedOriginalLargeWeakPhysicalLogSignedRescaledLimit : Prop :=
  ∀ (x₀ : E4) (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (Mforce : ℝ)
    (source : ℕ → ℕ) (m : ℕ → FiniteMeasure E4) (μ η : FiniteMeasure E4)
    (center : ℕ → E4) (r ρ : ℕ → ℝ),
    let raw := fun j => nativeObservedEnergyDensity g (A (source j)) (J (source j))
    let cutoff := fun j => nativeCutoffEnergyDensity K₀ θ g (A (source j)) (J (source j))
    IsCompact K₀ → IsOpen U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    Measurable g → (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ Mforce → ActualB2150NativeProjectedEnvelope g U A J Mforce →
    ActualSameReturnedWeakDefectLogShells x₀ U raw cutoff m μ η center r ρ →
    ∃ (offset : ℕ) (σ : ℕ → ℕ) (K : ℕ → ℕ) (C : ℝ),
      let R := fun j => ρ (j+offset)
      let c := center ∘ σ
      let a := fun j => Real.log (r (σ j))
      let ring := fun j => originalLogDefectRing (c j) (r (σ j)) (R j)
      let Y := fun j (i : ℕ) => actualClippedUnitLogShell (c j) (a j) (R j) i
      let cellMax := fun j => ⨆ i : Fin (K j), (m (σ j) : Measure E4) (Y j i.val)
      StrictMono σ ∧ StrictAnti R ∧ Tendsto R atTop (𝓝 0) ∧ Tendsto K atTop atTop ∧
      0 < C ∧ (∀ j, 0 < r (σ j) ∧ r (σ j) < R j) ∧
      (∀ j, 0 < K j ∧ Real.exp (a j + ((K j - 1 : ℕ) : ℝ)) < R j ∧
        R j ≤ Real.exp (a j + (K j : ℝ))) ∧
      ActualRawPhysicalLogShellDecision U (raw ∘ σ) (cutoff ∘ σ) (m ∘ σ) c (r ∘ σ) R ∧
      Tendsto (fun j => ((m (σ j) : Measure E4) (ring j)).toReal)
        atTop (𝓝 (((η : Measure E4) {x₀}).toReal)) ∧
      (ActualUniformSmallFixedWidthLogShellBranch (m ∘ σ) c (r ∘ σ) R cellMax ∨
        ∃ (sel k : ℕ → ℕ) (ε E : ℝ) (τ : ℕ → ℕ)
          (mNorm : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4),
          let s := fun n => Real.exp (a (sel n) + (k n : ℝ))
          let Q := fun n => actualLargeWeakLogNormalizedClip (R (sel n)) (s n)
          let Ysel := fun n => Y (sel n) (k n)
          let area := fun n => (m (σ (sel n)) : Measure E4)
          let rawNorm := fun n =>
            Measure.map (actualLargeWeakLogInverseDilation (c (sel n)) (s n))
              ((area n).restrict (Ysel n))
          let signedNorm := fun n => actualLargeWeakLogScaledSignedDensity
            (A (source (σ (sel n)))) (J (source (σ (sel n)))) (c (sel n)) (s n)
          let err := fun n =>
            C * Mforce^2 * ((R (sel n))^4 - (r (σ (sel n)))^4)
          StrictMono sel ∧ 0 < ε ∧ (∀ n, k n < K (sel n)) ∧
          (∀ n, r (σ (sel n)) ≤ s n ∧ s n < R (sel n)) ∧
          Tendsto s atTop (𝓝 0) ∧
          (∀ n, s n / r (σ (sel n)) = Real.exp (k n : ℝ)) ∧
          (∀ n, ENNReal.ofReal ε < (area n) (Ysel n)) ∧
          (∀ n, ENNReal.ofReal ε < ENNReal.ofReal
            (∫ y in actualNormalizedUnitLogCell, (s n)^4 * raw (σ (sel n)) (c (sel n)+s n • y))) ∧
          ((∃ L₀ : ℕ, ∀ n, s n / r (σ (sel n)) ≤ Real.exp (L₀ : ℝ)) ∨
            Tendsto (fun n => s n / r (σ (sel n))) atTop atTop) ∧
          0 ≤ E ∧ StrictMono τ ∧ (∀ n, (mNorm n : Measure E4) = rawNorm n) ∧
          (∀ n, ENNReal.ofReal ε ≤ (rawNorm n) actualLargeWeakLogClosedSupport ∧
            (rawNorm n) actualLargeWeakLogClosedSupportᶜ = 0 ∧
            (rawNorm n) Set.univ ≤ ENNReal.ofReal E) ∧
          (∀ n, MeasurableSet (Q n) ∧
            (fun y => c (sel n)+s n • y) '' Q n = Ysel n ∧
            IntegrableOn (signedNorm n) (Q n) (volume : Measure E4) ∧
            (∫ y in Q n, signedNorm n y) =
              (4 * Real.pi^2) * (∫ x in Ysel n,
                originalWeakLogSignedCoordinateDensity
                  (A (source (σ (sel n)))) (J (source (σ (sel n)))) x ∂
                  (originalLogDefectVolume (c (sel n)) (r (σ (sel n))) (R (sel n))))) ∧
          (∀ n, 0 ≤ ((area n) (Ysel n)).toReal - ∫ y in Q n, signedNorm n y ∧
            ((area n) (Ysel n)).toReal - ∫ y in Q n, signedNorm n y ≤ err n) ∧
          (∀ᶠ n in atTop, ε/2 ≤ ∫ y in Q n, signedNorm n y) ∧
          Tendsto (mNorm ∘ τ) atTop (𝓝 L) ∧
          (L : Measure E4) actualLargeWeakLogClosedSupportᶜ = 0 ∧
          (L : Measure E4) Set.univ ≤ ENNReal.ofReal E ∧
          ENNReal.ofReal ε ≤ (L : Measure E4) actualLargeWeakLogClosedSupport ∧
          (∀ (φ : BoundedContinuousFunction E4 ℝ) (n : ℕ),
            |(∫ y, φ y ∂(rawNorm n)) - ∫ y in Q n, φ y * signedNorm n y| ≤ ‖φ‖ * err n) ∧
          (∀ φ : BoundedContinuousFunction E4 ℝ,
            Tendsto (fun j => ∫ y in Q (τ j), φ y * signedNorm (τ j) y)
              atTop (𝓝 (∫ y, φ y ∂(L : Measure E4)))))

open private actual_shell_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative

private theorem actual_same_positive_log_radius_bounds_fix_the_least_grid
    (a R : ℝ) {k l : ℕ}
    (hk : 0 < k ∧ Real.exp (a + ((k-1 : ℕ) : ℝ)) < R ∧ R ≤ Real.exp (a + (k : ℝ)))
    (hl : 0 < l ∧ Real.exp (a + ((l-1 : ℕ) : ℝ)) < R ∧ R ≤ Real.exp (a + (l : ℝ))) :
    k = l := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hc : (k : ℝ) ≤ ((l-1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ l-1 by omega)
    have hh : a + (k : ℝ) ≤ a + ((l-1 : ℕ) : ℝ) := by linarith only [hc]
    exact (not_lt_of_ge (hk.2.2.trans (Real.exp_monotone hh))) hl.2.1
  · have hc : (l : ℝ) ≤ ((k-1 : ℕ) : ℝ) := by exact_mod_cast (show l ≤ k-1 by omega)
    have hh : a + (l : ℝ) ≤ a + ((k-1 : ℕ) : ℝ) := by linarith only [hc]
    exact (not_lt_of_ge (hl.2.2.trans (Real.exp_monotone hh))) hk.2.1

private theorem actual_log_mass_sequence_has_a_uniform_upper_from_its_own_limit
    (f : ℕ → ℝ) (a : ℝ) (h : Tendsto f atTop (𝓝 a)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ j, f j ≤ E := by
  have hTail : ∀ᶠ j in atTop, f j < a+1 := h.eventually (Iio_mem_nhds (lt_add_one a))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hTail
  let E₀ := max (a+1) 0
  let EF := ∑ i ∈ Finset.range N, |f i|
  have hE₀ : 0 ≤ E₀ := le_max_right _ _
  have hEF : 0 ≤ EF := Finset.sum_nonneg (fun i _ => abs_nonneg (f i))
  refine ⟨E₀+EF,add_nonneg hE₀ hEF,?_⟩
  intro j
  by_cases hj : j < N
  · have hx : |f j| ≤ EF := by
      dsimp only [EF]
      exact Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_range.mpr hj)
    exact (le_abs_self _).trans (hx.trans (le_add_of_nonneg_left hE₀))
  · exact (hN j (le_of_not_gt hj)).le.trans ((le_max_left _ _).trans (le_add_of_nonneg_right hEF))

theorem the_same_original_large_weak_log_cell_has_its_actual_positive_signed_rescaled_limit :
    ExpectedOriginalLargeWeakPhysicalLogSignedRescaledLimit := by
  classical
  intro x₀ K₀ O U θ g A J Mforce source m μ η center r ρ raw cutoff
    hK hU hUO hOK hθ hθK hθU hgMeas hg hPos hWeak hA hMforce hForce hOriginal
  obtain ⟨offset,σ,hσ,hAnti,hR,hGeo,hCtr,hDist,hDrift,hFixed,hMoved,hGrid⟩ := hOriginal
  let R := fun j => ρ (j+offset)
  let c := center ∘ σ
  let rσ := r ∘ σ
  let a := fun j => Real.log (r (σ j))
  let src := source ∘ σ
  let mσ := m ∘ σ
  let ring := fun j => originalLogDefectRing (c j) (rσ j) (R j)
  let ν := fun j => originalLogDefectVolume (c j) (rσ j) (R j)
  let κ := fun j => originalWeakLogSignedCoordinateDensity (A (src j)) (J (src j))
  let δ := fun j =>
    _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation.originalWeakLogSignedMassDefect
      (ν j) (raw (σ j)) (κ j)
  have hRad (j : ℕ) : 0 < rσ j ∧ rσ j < R j := ⟨(hGeo j).1,(hGeo j).2.1⟩
  have hExactGrid : ActualRawPhysicalLogShellDecision U (raw ∘ σ) (cutoff ∘ σ) mσ c rσ R := hGrid
  obtain ⟨K,C,hC,hKlim,hBranch,hKbound,hPack,hVarZero⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation.the_same_original_weak_log_family_has_its_actual_signed_defect_variation
      K₀ O U θ g A J Mforce src mσ c rσ R hK hU hUO hOK hθ hθK hθU hgMeas
      hg hPos hWeak hA hMforce hForce hRad hR hExactGrid
  let Y := fun j i => actualClippedUnitLogShell (c j) (a j) (R j) i
  have hGridCopy := hExactGrid
  obtain ⟨K₀grid,ρgrid,hρgrid,hK₀lim,hK₀bounds,hParts,hTraces,hOldBranch⟩ := hGridCopy
  have hSameK : K = K₀grid := funext fun j =>
    actual_same_positive_log_radius_bounds_fix_the_least_grid (a j) (R j)
      (hKbound j) ⟨(hK₀bounds j).1,(hK₀bounds j).2.1,(hK₀bounds j).2.2.1⟩
  subst K₀grid
  have hCut (j : ℕ) :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation.the_same_weak_selected_cutoff_provides_its_actual_real_ring_measure
      K₀ O U θ g A J src mσ c rσ R K ρgrid hK hUO hOK hθ hθK hθU hg hPos hWeak hA
      (fun j => (hρgrid j).2) (fun j => (hParts j).2.1)
      (fun j i => ((hParts j).2.2.2 i.val).1) j
  have hNU (j : ℕ) : ring j ⊆ U := (hCut j).1
  have hIraw (j : ℕ) : Integrable (raw (σ j)) (ν j) := (hCut j).2.2.1
  have hRawPos (j : ℕ) (x : E4) : 0 ≤ raw (σ j) x := by
    change 0 ≤ Real.sqrt ((g x).det) * (Real.sqrt _)^2
    positivity
  have hEqMu (j : ℕ) : (mσ j : Measure E4).restrict (ring j) =
      (ν j).withDensity (fun x => ENNReal.ofReal (raw (σ j) x)) := (hCut j).2.2.2.1
  have hRingMass (j : ℕ) : ((mσ j : Measure E4) (ring j)).toReal = ∫ x, raw (σ j) x ∂(ν j) := by
    have hSet : ((mσ j : Measure E4).restrict (ring j)) Set.univ = (mσ j : Measure E4) (ring j) := by
      rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    rw [←hSet,hEqMu j,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hRawPos j)) (hIraw j).aestronglyMeasurable).symm
  have hMovedMass : Tendsto (fun j => ((mσ j : Measure E4) (ring j)).toReal)
      atTop (𝓝 (((η : Measure E4) {x₀}).toReal)) := by
    refine hMoved.congr (fun j => ?_)
    exact (hRingMass j).symm
  refine ⟨offset,σ,K,C,hσ,hAnti,hR,hKlim,hC,hRad,hKbound,hExactGrid,hMovedMass,?_⟩
  rcases hBranch with hSmall | hLarge
  · exact Or.inl hSmall
  right
  obtain ⟨sel,k,ε,hSel,hε,hInd,hSR,hSZ,hRat,hLargeCell,hLargeRaw,hRegime⟩ := hLarge
  let s := fun n => Real.exp (a (sel n) + (k n : ℝ))
  let Q := fun n => actualLargeWeakLogNormalizedClip (R (sel n)) (s n)
  let Ys := fun n => Y (sel n) (k n)
  let area := fun n => (mσ (sel n) : Measure E4)
  let rawN := fun n =>
    Measure.map (actualLargeWeakLogInverseDilation (c (sel n)) (s n))
      ((area n).restrict (Ys n))
  let signed := fun n x => (4 * Real.pi^2) * κ (sel n) x
  let signedN := fun n => actualLargeWeakLogScaledSignedDensity
    (A (src (sel n))) (J (src (sel n))) (c (sel n)) (s n)
  let err := fun n => C * Mforce^2 * ((R (sel n))^4 - (rσ (sel n))^4)
  have hs (n : ℕ) : 0 < s n := Real.exp_pos _
  have hYme (n : ℕ) : MeasurableSet (Ys n) :=
    actual_shell_measurable (c (sel n)) (a (sel n)) (R (sel n)) (k n)
  have hQme (n : ℕ) : MeasurableSet (Q n) :=
    actual_normalized_large_weak_clip_is_measurable (R (sel n)) (s n)
  have hYIn (n : ℕ) : Ys n ⊆ ring (sel n) := by
    intro x hx
    have h : x ∈ ⋃ i : Fin (K (sel n)), Y (sel n) i.val :=
      mem_iUnion.mpr ⟨⟨k n,hInd n⟩,hx⟩
    have hCover : (⋃ i : Fin (K (sel n)), Y (sel n) i.val) = ring (sel n) := (hPack (sel n)).2.1
    rw [←hCover]
    exact h
  have hImage (n : ℕ) : (fun y : E4 => c (sel n)+s n • y) '' Q n = Ys n :=
    actual_native_affine_dilates_the_clip_with_its_true_truncation (c (sel n)) (a (sel n)) (R (sel n)) (k n)
  have hMassSupport (n : ℕ) : rawN n univ = area n (Ys n) ∧
      rawN n actualLargeWeakLogClosedSupportᶜ = 0 ∧
      rawN n actualLargeWeakLogClosedSupport = area n (Ys n) :=
    actual_normalized_raw_large_cell_is_supported_on_the_same_fixed_shell (mσ (sel n)) (c (sel n))
      (a (sel n)) (R (sel n)) (k n)
  obtain ⟨E,hE,hBoundedRing⟩ :=
    actual_log_mass_sequence_has_a_uniform_upper_from_its_own_limit
      (fun j => ((mσ j : Measure E4) (ring j)).toReal) (((η : Measure E4) {x₀}).toReal) hMovedMass
  have hMassLimits (n : ℕ) : ENNReal.ofReal ε ≤ rawN n actualLargeWeakLogClosedSupport ∧
      rawN n actualLargeWeakLogClosedSupportᶜ = 0 ∧ rawN n univ ≤ ENNReal.ofReal E := by
    refine ⟨?_,(hMassSupport n).2.1,?_⟩
    · rw [(hMassSupport n).2.2]
      exact (hLargeCell n).le
    · have hf : area n (Ys n) ≠ ⊤ := (measure_lt_top _ _).ne
      have hh : (area n (Ys n)).toReal ≤ E := by
        have hn : area n (ring (sel n)) ≠ ⊤ := (measure_lt_top _ _).ne
        exact (ENNReal.toReal_mono hn (measure_mono (hYIn n))).trans (hBoundedRing (sel n))
      rw [(hMassSupport n).1,← ENNReal.ofReal_toReal hf]
      exact ENNReal.ofReal_le_ofReal hh
  obtain ⟨mNorm,τ,L,hτ,hmNorm,hTow,hLsupport,hLupper,hLlower⟩ :=
    the_actual_closed_native_log_clip_measures_have_a_nonzero_weak_subsequence rawN E ε hE hε
      (fun n => (hMassLimits n).2.2) (fun n => (hMassLimits n).1) (fun n => (hMassLimits n).2.1)
  have hRY (n : ℕ) : IntegrableOn (raw (σ (sel n))) (Ys n) (volume : Measure E4) :=
    (hIraw (sel n)).mono_measure (Measure.restrict_mono (hYIn n) le_rfl)
  have hSY (n : ℕ) : IntegrableOn (signed n) (Ys n) (volume : Measure E4) := by
    have hI : Integrable (κ (sel n)) (ν (sel n)) := (hPack (sel n)).2.2.2.1
    exact (hI.const_mul (4*Real.pi^2)).mono_measure (Measure.restrict_mono (hYIn n) le_rfl)
  have hMY (n : ℕ) : (area n).restrict (Ys n) =
      ((volume : Measure E4).restrict (Ys n)).withDensity (fun x => ENNReal.ofReal (raw (σ (sel n)) x)) := by
    have h := congrArg (fun μ : Measure E4 => μ.restrict (Ys n)) (hEqMu (sel n))
    change ((area n).restrict (ring (sel n))).restrict (Ys n) =
      ((ν (sel n)).withDensity (fun x => ENNReal.ofReal (raw (σ (sel n)) x))).restrict (Ys n) at h
    rw [Measure.restrict_restrict_of_subset (hYIn n),restrict_withDensity (hYme n)] at h
    change _ = (((volume : Measure E4).restrict (ring (sel n))).restrict (Ys n)).withDensity
      (fun x => ENNReal.ofReal (raw (σ (sel n)) x)) at h
    rw [Measure.restrict_restrict_of_subset (hYIn n)] at h
    exact h
  have hMassRY (n : ℕ) : (area n (Ys n)).toReal = ∫ x in Ys n, raw (σ (sel n)) x := by
    have hU0 : ((area n).restrict (Ys n)) univ = area n (Ys n) := by
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rw [←hU0,hMY n,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hRawPos (sel n))) (hRY n).aestronglyMeasurable).symm
  have hScaled (n : ℕ) : IntegrableOn (signedN n) (Q n) (volume : Measure E4) ∧
      (∫ y in Q n, signedN n y) = ∫ x in Ys n, signed n x :=
    actual_signed_integrand_scales_on_the_same_measurable_clip (c (sel n)) (s n) (hs n) (Q n) (Ys n)
      (hQme n) (hYme n) (hImage n) (signed n) (hSY n)
  have hRestY (n : ℕ) : (ν (sel n)).restrict (Ys n) = (volume : Measure E4).restrict (Ys n) :=
    Measure.restrict_restrict_of_subset (hYIn n)
  have hScaledOriginalSign (n : ℕ) :
      (∫ y in Q n, signedN n y) =
        (4*Real.pi^2) * (∫ x in Ys n, κ (sel n) x ∂(ν (sel n))) := by
    calc
      _ = ∫ x in Ys n, signed n x := (hScaled n).2
      _ = (4*Real.pi^2) * (∫ x in Ys n, κ (sel n) x) := by simp only [signed,integral_const_mul]
      _ = _ := congrArg (fun v : ℝ => (4*Real.pi^2)*v) (by
        change (∫ x, κ (sel n) x ∂((volume : Measure E4).restrict (Ys n))) =
          ∫ x, κ (sel n) x ∂((ν (sel n)).restrict (Ys n))
        rw [hRestY])
  have hδY (n : ℕ) : δ (sel n) (Ys n) =
      (area n (Ys n)).toReal - ∫ y in Q n, signedN n y ∧
      0 ≤ δ (sel n) (Ys n) ∧ δ (sel n) (Ys n) = (((δ (sel n)).variation) (Ys n)).toReal := by
    obtain ⟨_,_,_,_,_,_,_,_,hValue,_,_,_,_⟩ := hPack (sel n)
    obtain ⟨hEq,hPos,hV⟩ := hValue (Ys n) (hYme n)
    refine ⟨?_,hPos,hV⟩
    change δ (sel n) (Ys n) = (((area n).restrict (ring (sel n))) (Ys n)).toReal -
      (4*Real.pi^2) * (∫ x in Ys n, κ (sel n) x ∂(ν (sel n))) at hEq
    rw [Measure.restrict_apply (hYme n),Set.inter_eq_left.mpr (hYIn n),←hScaledOriginalSign n] at hEq
    exact hEq
  have hVarData (j : ℕ) : (δ j).variation univ < ⊤ ∧
      ((δ j).variation univ).toReal ≤ C * Mforce^2 * ((R j)^4 - (rσ j)^4) := by
    obtain ⟨_,_,_,_,_,_,_,hF,_,_,hB,_,_⟩ := hPack j
    exact ⟨hF,hB⟩
  have hδLeVar (n : ℕ) : δ (sel n) (Ys n) ≤ ((δ (sel n)).variation univ).toReal := by
    rw [(hδY n).2.2]
    exact ENNReal.toReal_mono (hVarData (sel n)).1.ne (measure_mono (subset_univ _))
  have hErr (n : ℕ) :
      0 ≤ (area n (Ys n)).toReal - ∫ y in Q n, signedN n y ∧
      (area n (Ys n)).toReal - ∫ y in Q n, signedN n y ≤ err n := by
    rw [←(hδY n).1]
    exact ⟨(hδY n).2.1,(hδLeVar n).trans (hVarData (sel n)).2⟩
  have hVarSel : Tendsto (fun n => ((δ (sel n)).variation univ).toReal) atTop (𝓝 0) :=
    hVarZero.comp hSel.tendsto_atTop
  have hEventuallySign : ∀ᶠ n in atTop, ε/2 ≤ ∫ y in Q n, signedN n y := by
    filter_upwards [hVarSel.eventually (Iio_mem_nhds (half_pos hε))] with n hSmall
    have hF : area n (Ys n) ≠ ⊤ := (measure_lt_top _ _).ne
    have hPositive : ε < (area n (Ys n)).toReal := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hF).2 (hLargeCell n)
      rwa [ENNReal.toReal_ofReal hε.le] at h
    have hB := hδLeVar n
    rw [(hδY n).1] at hB
    change ((δ (sel n)).variation univ).toReal < ε/2 at hSmall
    linarith
  have hDiffPos (n : ℕ) : ∀ᵐ x ∂((volume : Measure E4).restrict (Ys n)),
      0 ≤ raw (σ (sel n)) x - signed n x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) (hYme n)] with x hx
    have hp := hPos x (hUO.trans hOK (hNU (sel n) (hYIn n hx)))
    have hSplit :=
      _root_.KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit.the_original_native_log_shell_curvature_has_its_exact_self_dual_energy_split
        g (A (src (sel n))) (J (src (sel n))) x hp
    have hEq : raw (σ (sel n)) x = signed n x +
      2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit.physicalMetricPlusDensity
        g (A (src (sel n))) (J (src (sel n))) x := hSplit.2.2.1
    rw [hEq,add_sub_cancel_left]
    exact mul_nonneg (by norm_num) hSplit.2.1
  have hDiffMass (n : ℕ) :
      (∫ x in Ys n, raw (σ (sel n)) x - signed n x) = δ (sel n) (Ys n) := by
    rw [integral_sub (hRY n) (hSY n),←hMassRY n,←(hScaled n).2,←(hδY n).1]
  have hTestVar (φ : BoundedContinuousFunction E4 ℝ) (n : ℕ) :
      |(∫ y, φ y ∂(rawN n)) - ∫ y in Q n, φ y * signedN n y| ≤
        ‖φ‖ * ((δ (sel n)).variation univ).toReal := by
    have hv : |(∫ y, φ y ∂(rawN n)) - ∫ y in Q n, φ y * signedN n y| ≤
        ‖φ‖ * ∫ x in Ys n, raw (σ (sel n)) x - signed n x :=
      actual_clipped_native_affine_bounded_tests_have_their_two_density_difference
        (c (sel n)) (s n) (hs n) (Q n) (Ys n) (hQme n) (hImage n)
        (mσ (sel n)) (raw (σ (sel n))) (signed n) (hRY n) (hSY n)
        (hMY n) (hRawPos (sel n)) (hDiffPos n) φ
    rw [hDiffMass n] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (hδLeVar n) (norm_nonneg _))
  have hTestErr (φ : BoundedContinuousFunction E4 ℝ) (n : ℕ) :
      |(∫ y, φ y ∂(rawN n)) - ∫ y in Q n, φ y * signedN n y| ≤ ‖φ‖ * err n :=
    (hTestVar φ n).trans (mul_le_mul_of_nonneg_left (hVarData (sel n)).2 (norm_nonneg _))
  have hWeak (φ : BoundedContinuousFunction E4 ℝ) :
      Tendsto (fun j => ∫ y in Q (τ j), φ y * signedN (τ j) y) atTop
        (𝓝 (∫ y, φ y ∂(L : Measure E4))) := by
    let diff := fun j => (∫ y, φ y ∂(rawN (τ j))) - ∫ y in Q (τ j), φ y * signedN (τ j) y
    have hv : Tendsto (fun j => ‖φ‖ * ((δ (sel (τ j))).variation univ).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero] using
        (tendsto_const_nhds (x := ‖φ‖)).mul (hVarSel.comp hτ.tendsto_atTop)
    have ha : Tendsto (fun j => |diff j|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) (fun j => hTestVar φ (τ j)) hv
    have hb : Tendsto (fun j => -|diff j|) atTop (𝓝 0) := by simpa only [neg_zero] using ha.neg
    have hd : Tendsto diff atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hb ha
        (fun j => (abs_le.mp (show |diff j| ≤ |diff j| from le_rfl)).1)
        (fun j => le_abs_self (diff j))
    have hRawWeak : Tendsto (fun j => ∫ y, φ y ∂(rawN (τ j))) atTop
        (𝓝 (∫ y, φ y ∂(L : Measure E4))) := by
      refine (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hTow φ).congr (fun j => ?_)
      change (∫ y, φ y ∂(mNorm (τ j) : Measure E4)) = _
      rw [hmNorm]
    have ht := hRawWeak.sub hd
    rw [sub_zero] at ht
    refine ht.congr (fun j => ?_)
    dsimp only [diff]
    ring
  exact ⟨sel,k,ε,E,τ,mNorm,L,hSel,hε,hInd,hSR,hSZ,hRat,hLargeCell,hLargeRaw,hRegime,
    hE,hτ,hmNorm,hMassLimits,
    (fun n => ⟨hQme n,hImage n,(hScaled n).1,hScaledOriginalSign n⟩),
    hErr,hEventuallySign,hTow,hLsupport,hLupper,hLlower,hTestErr,hWeak⟩

end KnotHolonomy.ProofExecution20261113.OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
