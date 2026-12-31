import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.S4OriginalRotationPreservesRoundMeasure

open Set Function MeasureTheory Filter KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology MeasureTheory ENNReal Matrix BigOperators

open S4StereographicMetric

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B562:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem normalRotate_neg_left (θ : ℝ) (x : E4) :
    RoundS4CyclicGeometry.normalRotate (-θ) (RoundS4CyclicGeometry.normalRotate θ x) = x := by
  ext i
  fin_cases i
  · simp [RoundS4CyclicGeometry.normalRotate]
  · simp [RoundS4CyclicGeometry.normalRotate]
  · simp [RoundS4CyclicGeometry.normalRotate, Real.cos_neg, Real.sin_neg]
    linear_combination x 2 * Real.sin_sq_add_cos_sq θ
  · simp [RoundS4CyclicGeometry.normalRotate, Real.cos_neg, Real.sin_neg]
    linear_combination x 3 * Real.sin_sq_add_cos_sq θ

private def normalRotation (θ : ℝ) : E4 ≃ₗᵢ[ℝ] E4 where
  toFun := RoundS4CyclicGeometry.normalRotate θ
  invFun := RoundS4CyclicGeometry.normalRotate (-θ)
  left_inv := normalRotate_neg_left θ
  right_inv x := by simpa only [neg_neg] using normalRotate_neg_left (-θ) x
  map_add' x y := by
    ext i
    fin_cases i <;> simp [RoundS4CyclicGeometry.normalRotate, PiLp.add_apply] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [RoundS4CyclicGeometry.normalRotate, PiLp.smul_apply, smul_eq_mul] <;> ring
  norm_map' := RoundS4CyclicGeometry.normalRotate_norm θ

run_cmd recordBoundary "LINEAR_ISOMETRY"

private theorem sphereMap_false_eq (x : E4) :
    sphereMap false x = RoundS4CyclicGeometry.chartZero x := by
  apply Subtype.ext
  change sigmaZero x = RoundS4CyclicGeometry.chartZeroAmbient x
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [sigmaZero, denominator, RoundS4CyclicGeometry.chartZeroAmbient]
  · simp only [sigmaZero, PiLp.toLp_apply, Fin.cases_succ]
    fin_cases j <;> simp [denominator, RoundS4CyclicGeometry.chartZeroAmbient]

private theorem sphereMap_true_eq (x : E4) :
    sphereMap true x = RoundS4CyclicGeometry.chartInfinity x := by
  apply Subtype.ext
  change sigmaInfinity x = RoundS4CyclicGeometry.chartInfinityAmbient x
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [sigmaInfinity, denominator, RoundS4CyclicGeometry.chartInfinityAmbient]
  · simp only [sigmaInfinity, PiLp.toLp_apply, Fin.cases_succ]
    fin_cases j <;>
      simp [reflection, denominator, RoundS4CyclicGeometry.chartInfinityAmbient]

private theorem sphereMap_rotation (θ : ℝ) (c : Bool) (x : E4) :
    RoundS4CyclicGeometry.sphereRotate θ (sphereMap c x) =
      sphereMap c (normalRotation θ x) := by
  rw [show normalRotation θ x = RoundS4CyclicGeometry.normalRotate θ x from rfl]
  cases c
  · simpa only [sphereMap_false_eq] using RoundS4CyclicGeometry.chartZero_equivariant θ x
  · simpa only [sphereMap_true_eq] using RoundS4CyclicGeometry.chartInfinity_equivariant θ x

run_cmd recordBoundary "TWO_CHARTS"

private theorem preserves_radial_density (θ : ℝ) :
    MeasurePreserving (normalRotation θ)
      ((volume : Measure E4).withDensity S4RoundVolume.density)
      ((volume : Measure E4).withDensity S4RoundVolume.density) := by
  let L := normalRotation θ
  let d := S4RoundVolume.density
  have hVol : MeasurePreserving L (volume : Measure E4) volume := L.measurePreserving
  have hRad (x : E4) : d (L x) = d x := by
    change ENNReal.ofReal ((2 / (1 + ‖L x‖ ^ 2)) ^ 4) =
      ENNReal.ofReal ((2 / (1 + ‖x‖ ^ 2)) ^ 4)
    rw [L.norm_map]
  refine ⟨hVol.measurable, Measure.ext fun s hs => ?_⟩
  have hsL : MeasurableSet (L ⁻¹' s) := hVol.measurable hs
  change Measure.map L ((volume : Measure E4).withDensity d) s =
    ((volume : Measure E4).withDensity d) s
  calc
    _ = ∫⁻ x in L ⁻¹' s, d x ∂(volume : Measure E4) := by
      rw [Measure.map_apply hVol.measurable hs, withDensity_apply d hsL]
    _ = ∫⁻ x, (s.indicator d) (L x) ∂(volume : Measure E4) := by
      rw [← lintegral_indicator hsL d]
      apply lintegral_congr
      intro x
      by_cases hx : L x ∈ s
      · rw [Set.indicator_of_mem (show x ∈ L ⁻¹' s from hx), Set.indicator_of_mem hx, hRad]
      · rw [Set.indicator_of_notMem (show x ∉ L ⁻¹' s from hx), Set.indicator_of_notMem hx]
    _ = ∫⁻ x, s.indicator d x ∂(volume : Measure E4) :=
      hVol.lintegral_comp (S4RoundVolume.density_measurable.indicator hs)
    _ = _ := by rw [lintegral_indicator hs d, withDensity_apply d hs]

run_cmd recordBoundary "RADIAL_DENSITY"

theorem original_sphere_rotation_preserves_exact_round_volume :
  let E4 := S4StereographicMetric.E4;
  let density := fun x : E4 => ENNReal.ofReal (S4StereographicMetric.conformalFactor x ^ 4);
  let μ₀ : Measure E4 := volume;
  let μ₁ := μ₀.withDensity density;
  letI : MeasurableSpace S4StereographicMetric.S4 := S4RoundVolume.borelMeasurableSpace;
  let μ := S4RoundVolume.roundVolume;
  ∀ θ : ℝ,
    ∃ L : E4 ≃ₗᵢ[ℝ] E4,
      (∀ x : E4, L x = RoundS4CyclicGeometry.normalRotate θ x) ∧
      (∀ (c : Bool) (x : E4),
        RoundS4CyclicGeometry.sphereRotate θ (S4StereographicMetric.sphereMap c x) =
          S4StereographicMetric.sphereMap c (L x)) ∧
      MeasurePreserving L μ₀ μ₀ ∧
      MeasurePreserving L μ₁ μ₁ ∧
      MeasurePreserving (RoundS4CyclicGeometry.sphereRotate θ) μ μ := by
  intro E4 density μ₀ μ₁
  let _ : MeasurableSpace S4StereographicMetric.S4 := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S4StereographicMetric.S4 := ⟨rfl⟩
  dsimp only
  intro θ
  let L := normalRotation θ
  have hVol : MeasurePreserving L μ₀ μ₀ := L.measurePreserving
  have hWeighted : MeasurePreserving L μ₁ μ₁ := preserves_radial_density θ
  have hRot : Measurable (RoundS4CyclicGeometry.sphereRotate θ) :=
    (RoundS4CyclicGeometry.sphereRotate_isometry θ).continuous.measurable
  have hChart (c : Bool) : Measurable (sphereMap c) :=
    (sphereMap_smooth c 0).continuous.measurable
  have hRound (c : Bool) :
      Measure.map (RoundS4CyclicGeometry.sphereRotate θ) S4RoundVolume.roundVolume =
        S4RoundVolume.roundVolume := by
    have hc : S4RoundVolume.roundVolume = Measure.map (sphereMap c) μ₁ :=
      (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).1
    have hComp : RoundS4CyclicGeometry.sphereRotate θ ∘ sphereMap c =
        sphereMap c ∘ (L : E4 → E4) := funext (sphereMap_rotation θ c)
    calc
      _ = Measure.map (RoundS4CyclicGeometry.sphereRotate θ)
            (Measure.map (sphereMap c) μ₁) := congrArg _ hc
      _ = Measure.map (RoundS4CyclicGeometry.sphereRotate θ ∘ sphereMap c) μ₁ :=
        Measure.map_map hRot (hChart c)
      _ = Measure.map (sphereMap c ∘ L) μ₁ := by rw [hComp]
      _ = Measure.map (sphereMap c) (Measure.map L μ₁) :=
        (Measure.map_map (hChart c) hVol.measurable).symm
      _ = _ := by rw [hWeighted.map_eq, ← hc]
  exact ⟨L, fun _ => rfl, sphereMap_rotation θ, hVol, hWeighted, ⟨hRot, hRound false⟩⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalRotationPreservesRoundMeasure
