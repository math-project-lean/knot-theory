import KnotHolonomy.ContractRevision20261020.PositiveWeightFixedChartBounds
import KnotHolonomy.ContractRevision20261020.NativeChartMeasureTransfer
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! Quantitative local L2 transfer from the actual Riemannian measure.
Every constant is derived on the given compact native chart set. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualCompactChart_measure_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target) :
    ∃ R : ℝ≥0∞, R ≠ ⊤ ∧
      (volume : Measure (Model 4)).restrict C ≤
        R • Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source) := by
  obtain ⟨c, upper, hc, hbounds⟩ :=
    NativeMetricCoordinates.actualChartDensity_compact_bounds g q C hC hsub
  let ρ : Model 4 → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g q z).det)
  let R := ENNReal.ofReal c⁻¹
  have hR : R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsmall : ((volume : Measure (Model 4)).restrict C).withDensity ρ =
      (Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)).restrict C := by
    rw [hμ q, restrict_withDensity (isOpen_extChartAt_target q).measurableSet,
      restrict_withDensity hC.measurableSet, Measure.restrict_restrict_of_subset hsub]
  have hlower : (fun _ : Model 4 => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict C] R • ρ := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    change 1 ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal
      (Real.sqrt (ASDGeometry.chartMetricGram G g q z).det)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    have hreal : (1 : ℝ) ≤ c⁻¹ * Real.sqrt (ASDGeometry.chartMetricGram G g q z).det := by
      calc
        1 = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbounds z hz).1 (inv_nonneg.mpr hc.le)
    exact_mod_cast ENNReal.ofReal_le_ofReal hreal
  have hbase : (volume : Measure (Model 4)).restrict C ≤
      R • ((volume : Measure (Model 4)).restrict C).withDensity ρ := by
    calc
      _ = ((volume : Measure (Model 4)).restrict C).withDensity 1 := withDensity_one.symm
      _ ≤ ((volume : Measure (Model 4)).restrict C).withDensity (R • ρ) :=
        withDensity_mono hlower
      _ = _ := withDensity_smul' R ρ hR
  refine ⟨R, hR, hbase.trans ?_⟩
  rw [hsmall]
  gcongr
  exact Measure.restrict_le_self

/-- The literal inverse chart maps the local coefficient estimate into the
original global L2 norm, with a finite constant fixed before the function. -/
theorem actualCompactChart_eLpNorm_pullback_le
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    {B : Type*} [NormedAddCommGroup B] :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ f : ASDGeometry.Complement G → B,
      AEStronglyMeasurable f μ →
      eLpNorm (fun z => f ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C) ≤
        L * eLpNorm f 2 μ := by
  obtain ⟨R, hR, hmeasure⟩ := actualCompactChart_measure_bound G g μ hμ q C hC hsub
  refine ⟨R ^ (1 / (2 : ℝ≥0∞)).toReal,
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hR, ?_⟩
  intro f hf
  have hfmap : AEStronglyMeasurable f
      (Measure.map (extChartAt (𝓡 4) q).symm
        (Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source))) := by
    rw [actualInverseChart_pushforward G g μ hμ q]
    exact hf.restrict
  have heq := eLpNorm_map_measure (p := (2 : ℝ≥0∞)) hfmap
    (actualInverseChart_aemeasurable G g μ hμ q)
  rw [actualInverseChart_pushforward G g μ hμ q] at heq
  calc
    _ ≤ R ^ (1 / (2 : ℝ≥0∞)).toReal *
        eLpNorm (fun z => f ((extChartAt (𝓡 4) q).symm z)) 2
          (Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)) :=
      eLpNorm_le_of_measure_le_smul hmeasure
    _ = R ^ (1 / (2 : ℝ≥0∞)).toReal *
        eLpNorm f 2 (μ.restrict (extChartAt (𝓡 4) q).source) := by
      rw [heq]
      rfl
    _ ≤ _ := mul_le_mul_right (eLpNorm_mono_measure f Measure.restrict_le_self) _

open ASDSectors ASDAdjoint CovariantSobolev
universe u

/-- Quantitative transfer for the original adjoint tensor coefficients. The
measurability premises are explicit, so a mere pointwise bound is never used
to assert measurability of an arbitrary tensor representative. -/
theorem actualAdjointTensorCoefficient_eLpNorm_compact_bound
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber E) q →
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a : Tensor (n := 4) (V := Fiber E) p)
        (index : Fin p → Fin 4) (out : Fin r),
        AEStronglyMeasurable (CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a) μ →
        AEStronglyMeasurable (CovariantWeakSobolev.tensorCoefficient AdjointModel b a q index out)
          (volume.restrict C) →
        eLpNorm (CovariantWeakSobolev.tensorCoefficient AdjointModel b a q index out) 2
          (volume.restrict C) ≤
          L * eLpNorm (CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a) 2 μ := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q p C hC hsub
  obtain ⟨B, hB, hbound⟩ :=
    NativeMetricCoordinates.actualAdjointTensorCoefficient_compact_bound E J g b q p C hC hsub
  obtain ⟨L, hL, hpull⟩ := actualCompactChart_eLpNorm_pullback_le G g μ hμ q C hC
    (fun z hz => (hsub hz).1) (B := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r))
  refine ⟨ENNReal.ofReal B * L, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL, ?_⟩
  intro a index out ha hcoef
  have hpoint : ∀ᵐ z ∂volume.restrict C,
      ‖CovariantWeakSobolev.tensorCoefficient AdjointModel b a q index out z‖ ≤
        B * ‖CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a
          ((extChartAt (𝓡 4) q).symm z)‖ := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    simpa only [Real.norm_eq_abs] using hbound z hz a index out
  calc
    _ ≤ ENNReal.ofReal B *
        eLpNorm (fun z => CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a
          ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hcoef hpoint 2
    _ ≤ ENNReal.ofReal B * (L *
        eLpNorm (CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a) 2 μ) :=
      mul_le_mul_right (hpull _ ha) _
    _ = _ := (mul_assoc _ _ _).symm

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
