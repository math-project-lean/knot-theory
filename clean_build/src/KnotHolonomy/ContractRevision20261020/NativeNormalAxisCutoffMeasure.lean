import KnotHolonomy.ContractRevision20261020.NativeNormalAxisCutoff
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
The original two-dimensional normal axis has uniformly bounded L2 tube
cutoff derivatives on every fixed compact four-dimensional patch. The
calculation uses the literal base/normal coordinate splitting and its
verified product volume, with the original two-dimensional ball volume.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeNormalAxisCutoffMeasure
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeNormalAxisCutoff NativeNormalCoverMeasure

def nativeNormalAxisTube (R r : ℝ) : Set (Model 4) :=
  {z | ‖ASDGeometry.baseCoordinates z‖ ≤ R ∧ ‖ASDGeometry.normalProjection z‖ ≤ r}

theorem nativeNormalAxis_baseCoordinates_continuous :
    Continuous (ASDGeometry.baseCoordinates : Model 4 → Model 2) := by
  simpa only [actualBaseNormalSplit_fst] using actualBaseNormalSplit.continuous.fst

theorem nativeNormalAxisTube_measurable (R r : ℝ) : MeasurableSet (nativeNormalAxisTube R r) :=
  ((isClosed_le nativeNormalAxis_baseCoordinates_continuous.norm continuous_const).inter
    (isClosed_le ASDGeometry.normalProjection.continuous.norm continuous_const)).measurableSet

/-- Exact codimension-two volume scaling in the original normal
coordinates, including the original tangential factor. -/
theorem nativeNormalAxisTube_volume (R r : ℝ) :
    volume (nativeNormalAxisTube R r) =
      ((ENNReal.ofReal R)^2 * ENNReal.ofReal Real.pi) *
        ((ENNReal.ofReal r)^2 * ENNReal.ofReal Real.pi) := by
  have he : nativeNormalAxisTube R r = actualBaseNormalSplit ⁻¹'
      (Metric.closedBall (0 : Model 2) R ×ˢ Metric.closedBall (0 : Model 2) r) := by
    ext z
    simp only [nativeNormalAxisTube,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_prod,
      Metric.mem_closedBall,dist_zero_right,actualBaseNormalSplit_fst,actualBaseNormalSplit_snd]
  rw [he,actualBaseNormalSplit_measurePreserving.measure_preimage
    (measurableSet_closedBall.prod measurableSet_closedBall).nullMeasurableSet,
    Measure.volume_eq_prod (Model 2) (Model 2),Measure.prod_prod,
    EuclideanSpace.volume_closedBall_fin_two,EuclideanSpace.volume_closedBall_fin_two]

theorem nativeNormalAxisCutoff_fderiv_zero (r : ℝ) (hr : 0 < r) (z : Model 4)
    (hz : 2*r < ‖ASDGeometry.normalProjection z‖) :
    fderiv ℝ (nativeNormalAxisCutoff r) z = 0 := by
  have hn : ∀ᶠ y in 𝓝 z, 2*r < ‖ASDGeometry.normalProjection y‖ :=
    ASDGeometry.normalProjection.continuous.norm.continuousAt.eventually (lt_mem_nhds hz)
  have he : nativeNormalAxisCutoff r =ᶠ[𝓝 z] (fun _ : Model 4 => (1 : ℝ)) := by
    filter_upwards [hn] with y hy
    exact nativeNormalAxisCutoff_one r hr y hy.le
  rw [he.fderiv_eq,fderiv_const_apply]

/-- The inverse-radius derivative and the radius-squared tube volume
cancel exactly. No logarithmic cutoff or bounded scalar premise is needed
for the subsequent L2 boundary-term limit. -/
theorem nativeNormalAxisCutoff_compact_lintegral_bound
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (r : ℝ), 0 < r →
      (∫⁻ z in Q, ‖fderiv ℝ (nativeNormalAxisCutoff r) z‖ₑ^2) ≤ M := by
  obtain ⟨C,hC,hder⟩ := nativeNormalAxisCutoff_uniform_fderiv_bound
  obtain ⟨R0,hR0⟩ := hQ.exists_bound_of_continuousOn
    nativeNormalAxis_baseCoordinates_continuous.continuousOn
  let R := max 1 R0
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbase : ∀ z ∈ Q, ‖ASDGeometry.baseCoordinates z‖ ≤ R :=
    fun z hz => (hR0 z hz).trans (le_max_right _ _)
  let M : ℝ≥0∞ := ENNReal.ofReal (4*C ^ 2) * (ENNReal.ofReal R)^2 * (ENNReal.ofReal Real.pi)^2
  refine ⟨M,by dsimp only [M]; finiteness,?_⟩
  intro r hr
  let A := (ENNReal.ofReal (C/r))^2
  let S := nativeNormalAxisTube R (2*r)
  have hS : MeasurableSet S := nativeNormalAxisTube_measurable _ _
  have hpoint : ∀ z ∈ Q,
      ‖fderiv ℝ (nativeNormalAxisCutoff r) z‖ₑ^2 ≤ S.indicator (fun _ => A) z := by
    classical
    intro z hz
    by_cases hn : z ∈ S
    · rw [indicator_of_mem hn]
      have h := ENNReal.ofReal_le_ofReal (hder r hr z)
      rw [ofReal_norm] at h
      exact ENNReal.pow_le_pow_left h
    · have hout : 2*r < ‖ASDGeometry.normalProjection z‖ := by
        have hb := hbase z hz
        by_contra h
        exact hn ⟨hb,le_of_not_gt h⟩
      rw [nativeNormalAxisCutoff_fderiv_zero r hr z hout,← ofReal_norm,norm_zero]
      simp only [ENNReal.ofReal_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_le]
  have hcancel : (ENNReal.ofReal (C/r))^2 * (ENNReal.ofReal (2*r))^2 =
      ENNReal.ofReal (4*C ^ 2) := by
    rw [← mul_pow,← ENNReal.ofReal_mul (div_nonneg hC.le hr.le)]
    have he : C/r*(2*r) = 2*C := by field_simp [hr.ne']
    rw [he,← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*C)]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ z in Q, S.indicator (fun _ => A) z := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
      exact hpoint z hz
    _ ≤ ∫⁻ z, S.indicator (fun _ => A) z := setLIntegral_le_lintegral Q _
    _ = A * volume S := lintegral_indicator_const hS A
    _ = ((ENNReal.ofReal (C/r))^2 * (ENNReal.ofReal (2*r))^2) *
        (ENNReal.ofReal R)^2 * (ENNReal.ofReal Real.pi)^2 := by
      change A * volume (nativeNormalAxisTube R (2*r)) = _
      rw [nativeNormalAxisTube_volume]
      dsimp only [A]
      ring
    _ = M := by rw [hcancel]

/-- A finite common L2 bound for the same actual derivative, ready for
Cauchy-Schwarz with shrinking-annulus L2 mass. -/
theorem nativeNormalAxisCutoff_compact_eLpNorm_bound
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (r : ℝ), 0 < r →
      eLpNorm (fderiv ℝ (nativeNormalAxisCutoff r)) 2 (volume.restrict Q) ≤ M := by
  obtain ⟨M,hM,hbound⟩ := nativeNormalAxisCutoff_compact_lintegral_bound Q hQ
  refine ⟨1+M,by finiteness,?_⟩
  intro r hr
  have hm := (nativeNormalAxisCutoff_contDiff r).continuous_fderiv (by simp)
  have he : (eLpNorm (fderiv ℝ (nativeNormalAxisCutoff r)) 2 (volume.restrict Q))^2 =
      ∫⁻ z in Q, ‖fderiv ℝ (nativeNormalAxisCutoff r) z‖ₑ^(2 : ℕ) := by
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

end KnotHolonomy.ContractRevision20261020.NativeNormalAxisCutoffMeasure
