import KnotHolonomy.ContractRevision20261020.NativeNormalAxisL2Mass
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
The actual boundary term produced by differentiating a normal tube cutoff
vanishes for the SAME locally L2 scalar. A fixed compact test is bounded,
the actual cutoff derivative has a common L2 bound, and only the SAME
scalar's shrinking-tube L2 mass tends to zero.
-/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeNormalAxisBoundary
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeNormalAxisCutoff NativeNormalAxisCutoffMeasure NativeNormalAxisL2Mass

/-- The constant is fixed before the scalar and cutoff radius. The
direction is the actual vector in the original four-dimensional model. -/
theorem nativeNormalAxisCutoff_boundary_bound
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (test : Model 4 → ℝ) (htest : ContinuousOn test Q) (v : Model 4) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : Model 4 → ℝ), MemLp f 2 (volume.restrict Q) →
      ∀ (r : ℝ), 0 < r →
      ‖∫ z in Q, f z * fderiv ℝ (nativeNormalAxisCutoff r) z v * test z‖ₑ ≤
        C * eLpNorm f 2 ((volume.restrict Q).restrict (nativeNormalAxisRadiusTube r)) := by
  classical
  obtain ⟨B0,hB0⟩ := hQ.exists_bound_of_continuousOn htest
  let B := max 1 B0
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htestB : ∀ z ∈ Q, ‖test z‖ ≤ B :=
    fun z hz => (hB0 z hz).trans (le_max_right _ _)
  obtain ⟨M,hM,hMbound⟩ := nativeNormalAxisCutoff_compact_eLpNorm_bound Q hQ
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal ‖v‖ * M
  refine ⟨C,by dsimp only [C]; finiteness,?_⟩
  intro f hf r hr
  let S := nativeNormalAxisRadiusTube r
  let fm := S.indicator f
  let D := fderiv ℝ (nativeNormalAxisCutoff r)
  have hS : MeasurableSet S := nativeNormalAxisRadiusTube_measurable r
  have hD : Continuous D := (nativeNormalAxisCutoff_contDiff r).continuous_fderiv (by simp)
  have hfm : AEStronglyMeasurable fm (volume.restrict Q) :=
    hf.aestronglyMeasurable.indicator hS
  have htestm : AEStronglyMeasurable test (volume.restrict Q) :=
    htest.aestronglyMeasurable hQ.measurableSet
  have hDvm : AEStronglyMeasurable (fun z => D z v) (volume.restrict Q) :=
    (hD.clm_apply continuous_const).aestronglyMeasurable
  have he (z : Model 4) : f z * D z v * test z = fm z * D z v * test z := by
    by_cases hz : z ∈ S
    · simp only [fm,indicator_of_mem hz]
    · have hout : 2*r < ‖ASDGeometry.normalProjection z‖ := lt_of_not_ge hz
      have hzD : D z = 0 := nativeNormalAxisCutoff_fderiv_zero r hr z hout
      simp only [hzD,ContinuousLinearMap.zero_apply,mul_zero,zero_mul]
  have hholder : eLpNorm (fun z => fm z * D z v) 1 (volume.restrict Q) ≤
      ENNReal.ofReal ‖v‖ * eLpNorm fm 2 (volume.restrict Q) *
        eLpNorm D 2 (volume.restrict Q) := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
      (μ := volume.restrict Q) (f := fm) (g := D)
      (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (r := (1 : ℝ≥0∞))
      (fun (a : ℝ) (L : Model 4 →L[ℝ] ℝ) => a * L v) ‖v‖₊
      (by fun_prop)
      (Eventually.of_forall (fun z => by
        simp only [norm_mul,coe_nnnorm]
        calc
          ‖fm z‖ * ‖D z v‖ ≤ ‖fm z‖ * (‖D z‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((D z).le_opNorm v) (norm_nonneg _)
          _ = ‖v‖ * ‖fm z‖ * ‖D z‖ := by ring))
      (by norm_num)
    simpa only [ofReal_norm,enorm_eq_nnnorm] using h
  have hmul : eLpNorm (fun z => fm z * D z v * test z) 1 (volume.restrict Q) ≤
      ENNReal.ofReal B * eLpNorm (fun z => fm z * D z v) 1 (volume.restrict Q) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hfm.mul hDvm).mul htestm)
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    change ‖fm z * D z v * test z‖ ≤ B * ‖fm z * D z v‖
    rw [norm_mul]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (htestB z hz) (norm_nonneg (fm z * D z v))
  have hfmnorm : eLpNorm fm 2 (volume.restrict Q) =
      eLpNorm f 2 ((volume.restrict Q).restrict S) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hS
  calc
    _ = ‖∫ z in Q, fm z * D z v * test z‖ₑ := by
      apply congrArg (fun a : ℝ => ‖a‖ₑ)
      exact integral_congr_ae (Eventually.of_forall he)
    _ ≤ ∫⁻ z in Q, ‖fm z * D z v * test z‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ eLpNorm (fun z => fm z * D z v * test z) 1 (volume.restrict Q) :=
      lintegral_enorm_le_eLpNorm_one
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal ‖v‖ * eLpNorm fm 2 (volume.restrict Q) *
        eLpNorm D 2 (volume.restrict Q)) :=
      hmul.trans (_root_.mul_le_mul_right hholder (ENNReal.ofReal B))
    _ = (ENNReal.ofReal B * ENNReal.ofReal ‖v‖ *
        eLpNorm f 2 ((volume.restrict Q).restrict S)) *
          eLpNorm D 2 (volume.restrict Q) := by rw [hfmnorm]; ring
    _ ≤ (ENNReal.ofReal B * ENNReal.ofReal ‖v‖ *
        eLpNorm f 2 ((volume.restrict Q).restrict S)) * M :=
      _root_.mul_le_mul_right (hMbound r hr) _
    _ = C * eLpNorm f 2 ((volume.restrict Q).restrict (nativeNormalAxisRadiusTube r)) := by
      dsimp only [C,S]
      ring

/-- The SAME scalar's actual normal cutoff boundary term tends to zero;
no convergence of the derivative itself is asserted or needed. -/
theorem nativeNormalAxisCutoff_boundary_tendsto_zero
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (test : Model 4 → ℝ) (htest : ContinuousOn test Q) (v : Model 4)
    (f : Model 4 → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in Q, f z *
      fderiv ℝ (nativeNormalAxisCutoff (r n)) z v * test z) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := nativeNormalAxisCutoff_boundary_bound Q hQ test htest v
  have hm := nativeNormalAxisRadiusTube_eLpNorm_tendsto_zero Q hQ f hf r hlim
  have hupper : Tendsto (fun n => C * eLpNorm f 2
      ((volume.restrict Q).restrict (nativeNormalAxisRadiusTube (r n)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hm (Or.inr hC.ne)
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) (fun n => hbound f hf (r n) (hr n))

/-- Global compact-test version used by the original distributional
partial derivative equation. -/
theorem nativeNormalAxisCutoff_compact_test_boundary_tendsto_zero
    (test : Model 4 → ℝ) (htest : Continuous test) (hsupp : HasCompactSupport test)
    (v : Model 4) (f : Model 4 → ℝ)
    (hf : MemLp f 2 (volume.restrict (tsupport test)))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, f z *
      fderiv ℝ (nativeNormalAxisCutoff (r n)) z v * test z) atTop (𝓝 0) := by
  have he (n : ℕ) : (∫ z in tsupport test, f z *
      fderiv ℝ (nativeNormalAxisCutoff (r n)) z v * test z) =
      ∫ z, f z * fderiv ℝ (nativeNormalAxisCutoff (r n)) z v * test z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  simpa only [he] using nativeNormalAxisCutoff_boundary_tendsto_zero
    (tsupport test) hsupp test htest.continuousOn v f hf r hr hlim

end KnotHolonomy.ContractRevision20261020.NativeNormalAxisBoundary
