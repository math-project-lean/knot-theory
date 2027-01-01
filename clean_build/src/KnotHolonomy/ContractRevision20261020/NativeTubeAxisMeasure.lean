import KnotHolonomy.ContractRevision20261020.NativeTubeAxisCutoff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The literal original three-dimensional tube has normal codimension two.
Its exact angular/normal volume gives a uniform L2 bound for the SAME
cover-invariant cutoff derivative on every compact coordinate patch. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis

def nativeTubeAxisTube (R r : ℝ) : Set R3 :=
  {x | |x 0| ≤ R ∧ ‖tubeBaseNormalCoordinates x‖ ≤ r}

theorem nativeTubeAxisTube_measurable (R r : ℝ) : MeasurableSet (nativeTubeAxisTube R r) :=
  ((isClosed_le ((ContinuousLinearMap.proj 0 : R3 →L[ℝ] ℝ).continuous.abs)
    continuous_const).inter (isClosed_le tubeBaseNormalCoordinates.continuous.norm
      continuous_const)).measurableSet

theorem nativeTubeAxisTube_volume (R r : ℝ) :
    volume (nativeTubeAxisTube R r) = ENNReal.ofReal (2*R) *
      ((ENNReal.ofReal r)^2 * ENNReal.ofReal Real.pi) := by
  have he : nativeTubeAxisTube R r = EuclideanTubeCoordinates.tailSplit ⁻¹'
      (Icc (-R) R ×ˢ Metric.closedBall (0 : E2) r) := by
    ext x
    simp only [nativeTubeAxisTube,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_prod,
      Metric.mem_closedBall,dist_zero_right,tubeBaseSplit_apply,Set.mem_Icc,abs_le]
  rw [he,EuclideanTubeCoordinates.tailSplit_measurePreserving.measure_preimage
    (measurableSet_Icc.prod measurableSet_closedBall).nullMeasurableSet,
    Measure.volume_eq_prod ℝ E2,Measure.prod_prod,Real.volume_Icc,
    EuclideanSpace.volume_closedBall_fin_two]
  congr 2
  ring

theorem nativeTubeAxisCutoff_compact_lintegral_bound (Q : Set R3) (hQ : IsCompact Q) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (r : ℝ), 0 < r →
      (∫⁻ x in Q, ‖fderiv ℝ (nativeTubeAxisCutoff r) x‖ₑ^2) ≤ M := by
  obtain ⟨C,hC,hder⟩ := nativeTubeAxisCutoff_uniform_fderiv_bound
  obtain ⟨R0,hR0⟩ := hQ.exists_bound_of_continuousOn
    (ContinuousLinearMap.proj 0 : R3 →L[ℝ] ℝ).continuous.continuousOn
  let R := max 1 R0
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbase : ∀ x ∈ Q, |x 0| ≤ R := by
    intro x hx
    exact (hR0 x hx).trans (le_max_right _ _)
  let M : ℝ≥0∞ := ENNReal.ofReal (4*C^2)*ENNReal.ofReal (2*R)*ENNReal.ofReal Real.pi
  refine ⟨M,by dsimp only [M]; finiteness,?_⟩
  intro r hr
  let A := (ENNReal.ofReal (C/r))^2
  let T := nativeTubeAxisTube R (2*r)
  have hT : MeasurableSet T := nativeTubeAxisTube_measurable _ _
  have hpoint : ∀ x ∈ Q,
      ‖fderiv ℝ (nativeTubeAxisCutoff r) x‖ₑ^2 ≤ T.indicator (fun _ => A) x := by
    classical
    intro x hx
    by_cases ht : x ∈ T
    · rw [indicator_of_mem ht]
      have h := ENNReal.ofReal_le_ofReal (hder r hr x)
      rw [ofReal_norm] at h
      exact ENNReal.pow_le_pow_left h
    · have hout : 2*r < ‖tubeBaseNormalCoordinates x‖ := by
        by_contra hn
        exact ht ⟨hbase x hx,le_of_not_gt hn⟩
      rw [nativeTubeAxisCutoff_fderiv_zero r hr x hout,← ofReal_norm,norm_zero]
      simp only [ENNReal.ofReal_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_le]
  have hcancel : (ENNReal.ofReal (C/r))^2 * (ENNReal.ofReal (2*r))^2 =
      ENNReal.ofReal (4*C^2) := by
    rw [← mul_pow,← ENNReal.ofReal_mul (div_nonneg hC.le hr.le)]
    have he : C/r*(2*r) = 2*C := by field_simp [hr.ne']
    rw [he,← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*C)]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ x in Q, T.indicator (fun _ => A) x := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
      exact hpoint x hx
    _ ≤ ∫⁻ x, T.indicator (fun _ => A) x := setLIntegral_le_lintegral Q _
    _ = A * volume T := lintegral_indicator_const hT A
    _ = ((ENNReal.ofReal (C/r))^2 * (ENNReal.ofReal (2*r))^2) *
        ENNReal.ofReal (2*R) * ENNReal.ofReal Real.pi := by
      change A * volume (nativeTubeAxisTube R (2*r)) = _
      rw [nativeTubeAxisTube_volume]
      dsimp only [A]
      ring
    _ = M := by rw [hcancel]

theorem nativeTubeAxisCutoff_compact_eLpNorm_bound (Q : Set R3) (hQ : IsCompact Q) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (r : ℝ), 0 < r →
      eLpNorm (fderiv ℝ (nativeTubeAxisCutoff r)) 2 (volume.restrict Q) ≤ M := by
  obtain ⟨M,hM,hbound⟩ := nativeTubeAxisCutoff_compact_lintegral_bound Q hQ
  refine ⟨1+M,by finiteness,?_⟩
  intro r hr
  have hm := (nativeTubeAxisCutoff_contDiff r).continuous_fderiv (by simp)
  have he : (eLpNorm (fderiv ℝ (nativeTubeAxisCutoff r)) 2 (volume.restrict Q))^2 =
      ∫⁻ x in Q, ‖fderiv ℝ (nativeTubeAxisCutoff r) x‖ₑ^(2 : ℕ) := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      hm.aestronglyMeasurable
  have hM1 : (1 : ℝ≥0∞) ≤ 1+M := le_self_add
  have hM2 : M ≤ (1+M)^2 := by
    calc
      _ ≤ 1+M := le_add_self
      _ = (1+M)^1 := by rw [pow_one]
      _ ≤ _ := pow_le_pow_right' hM1 (by decide)
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).mp
  rw [he]
  exact (hbound r hr).trans hM2

def nativeTubeAxisRadiusTube (r : ℝ) : Set R3 :=
  {x | ‖tubeBaseNormalCoordinates x‖ ≤ 2*r}

theorem nativeTubeAxisRadiusTube_measurable (r : ℝ) : MeasurableSet (nativeTubeAxisRadiusTube r) :=
  (isClosed_le tubeBaseNormalCoordinates.continuous.norm continuous_const).measurableSet

theorem nativeTubeAxisTube_volume_tendsto_zero
    (R : ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => volume (nativeTubeAxisTube R (2*r n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (2*r n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hr :
          Tendsto (fun n => (2 : ℝ)*r n) atTop (𝓝 ((2 : ℝ)*0)))
  have h2 : Tendsto (fun n => (ENNReal.ofReal (2*r n))^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (ENNReal.continuous_pow 2).continuousAt.tendsto.comp h1
  have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
    (b := ENNReal.ofReal Real.pi)
  have h4 := ENNReal.Tendsto.const_mul h3 (a := ENNReal.ofReal (2*R))
    (Or.inr ENNReal.ofReal_ne_top)
  simpa only [nativeTubeAxisTube_volume,zero_mul,mul_zero] using h4

theorem nativeTubeAxisRadiusTube_compact_measure_tendsto_zero
    (Q : Set R3) (hQ : IsCompact Q) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (volume.restrict Q) (nativeTubeAxisRadiusTube (r n))) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hQ.exists_bound_of_continuousOn
    (ContinuousLinearMap.proj 0 : R3 →L[ℝ] ℝ).continuous.continuousOn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (nativeTubeAxisTube_volume_tendsto_zero R r hr) (fun _ => bot_le)
  intro n
  change (volume.restrict Q) (nativeTubeAxisRadiusTube (r n)) ≤
    volume (nativeTubeAxisTube R (2*r n))
  rw [Measure.restrict_apply (nativeTubeAxisRadiusTube_measurable (r n))]
  apply measure_mono
  intro x hx
  exact ⟨hR x hx.2,hx.1⟩

end KnotHolonomy.ContractRevision20261020.NativeFredholm
