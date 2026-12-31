import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolume
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

open Manifold Module MeasureTheory Set
open KnotHolonomy.ProofExecution20261113
open scoped Manifold ENNReal KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure

private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B212:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b0f58a0549ac_B212_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B212" then
    IO.FS.withFile "B212_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def nativeTangentLinear (c : Bool) (x : E4) :
    E4 →ₗ[ℝ] TangentSpace (𝓡 4) (S4StereographicMetric.sphereMap c x) :=
  (mfderiv 𝓘(ℝ, E4) (𝓡 4) (S4StereographicMetric.sphereMap c) x).toLinearMap.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearMap

theorem outwardRoundVolume_stereographic_value :
  ∀ (c : Bool) (x : S4StereographicMetric.E4) (v : Fin 4 → S4StereographicMetric.E4),
    S4OutwardRoundVolume.outwardRoundVolume (S4StereographicMetric.sphereMap c x)
        (fun i => S4StereographicMetric.nativeTangent c x (v i)) =
      S4StereographicMetric.conformalFactor x ^ 4 *
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v := by
  intro c x v
  let p := S4StereographicMetric.sphereMap c x
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let F := (S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap.compLinearMap
    (nativeTangentLinear c x)
  have hb (i : Fin 4) : b i = S4StereographicMetric.basis i :=
    EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  have hF : F b = S4StereographicMetric.conformalFactor x ^ 4 := by
    change S4OutwardRoundVolume.outwardRoundVolume p
      (fun i => S4StereographicMetric.nativeTangent c x (b i)) = _
    rw [(S4OutwardRoundVolume.outwardRoundVolume_exact p).1]
    simp_rw [hb]
    exact (S4OutwardNativeOrientation.chart_frame_determinant c x).1
  change F v = S4StereographicMetric.conformalFactor x ^ 4 * b.det v
  have h := DFunLike.congr_fun (F.eq_smul_basis_det b) v
  simpa only [hF, AlternatingMap.smul_apply, smul_eq_mul] using h

run_cmd recordBoundary "STEREOGRAPHIC_FORM_END"

private theorem sphereMap_continuous (c : Bool) :
    Continuous (S4StereographicMetric.sphereMap c) :=
  (S4StereographicMetric.sphereMap_smooth c 0).continuous

private theorem sphereMap_measurable (c : Bool) :
    Measurable (S4StereographicMetric.sphereMap c) :=
  (sphereMap_continuous c).measurable

private theorem roundVolume_chart_lintegral (c : Bool) (g : S4 → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, g p ∂S4RoundVolume.roundVolume) =
      ∫⁻ x, g (S4StereographicMetric.sphereMap c x) * S4RoundVolume.density x
        ∂(volume : Measure E4) := by
  cases c
  · exact S4RoundVolume.roundVolume_lintegral_zero g hg
  · exact S4RoundVolume.roundVolume_lintegral_infinity g hg

private theorem roundVolume_pushforward (c : Bool) :
    S4RoundVolume.roundVolume = Measure.map (S4StereographicMetric.sphereMap c)
      S4RoundVolume.weighted := by
  apply Measure.ext
  intro A hA
  let g : S4 → ℝ≥0∞ := A.indicator 1
  have hg : Measurable g := (measurable_const (a := (1 : ℝ≥0∞))).indicator hA
  have hgc := hg.comp (sphereMap_measurable c)
  calc
    S4RoundVolume.roundVolume A = (∫⁻ p, g p ∂S4RoundVolume.roundVolume) :=
      (lintegral_indicator_one hA).symm
    _ = ∫⁻ x, g (S4StereographicMetric.sphereMap c x) * S4RoundVolume.density x
          ∂(volume : Measure E4) := roundVolume_chart_lintegral c g hg
    _ = ∫⁻ x, g (S4StereographicMetric.sphereMap c x) ∂S4RoundVolume.weighted := by
      calc
        _ = ∫⁻ x, S4RoundVolume.density x * (g ∘ S4StereographicMetric.sphereMap c) x
              ∂(volume : Measure E4) := lintegral_congr fun x => mul_comm _ _
        _ = _ := (lintegral_withDensity_eq_lintegral_mul
          (volume : Measure E4) S4RoundVolume.density_measurable hgc).symm
    _ = ∫⁻ p, g p ∂Measure.map (S4StereographicMetric.sphereMap c) S4RoundVolume.weighted :=
      (lintegral_map hg (sphereMap_measurable c)).symm
    _ = _ := lintegral_indicator_one hA

theorem roundVolume_stereographic_integral :
  ∀ c : Bool,
    S4RoundVolume.roundVolume = Measure.map (S4StereographicMetric.sphereMap c)
      ((volume : Measure S4StereographicMetric.E4).withDensity
        (fun x => ENNReal.ofReal (S4StereographicMetric.conformalFactor x ^ 4))) ∧
    ∀ f : S4StereographicMetric.S4 → ℝ, Measurable f →
      (∫ p, f p ∂S4RoundVolume.roundVolume) =
        ∫ x, S4StereographicMetric.conformalFactor x ^ 4 * f (S4StereographicMetric.sphereMap c x)
          ∂(volume : Measure S4StereographicMetric.E4) := by
  intro c
  refine ⟨roundVolume_pushforward c, ?_⟩
  intro f hf
  rw [roundVolume_pushforward c,
    integral_map (sphereMap_measurable c).aemeasurable hf.aestronglyMeasurable]
  have hfinite : ∀ᵐ x : E4 ∂(volume : Measure E4), S4RoundVolume.density x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul S4RoundVolume.density_measurable hfinite]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change (ENNReal.ofReal (S4StereographicMetric.conformalFactor x ^ 4)).toReal *
    f (S4StereographicMetric.sphereMap c x) = _
  rw [ENNReal.toReal_ofReal (pow_nonneg (S4StereographicMetric.conformalFactor_positive x).le 4)]

run_cmd recordBoundary "PUSHFORWARD_AND_BOCHNER_END"

private theorem chart_density_integrable :
    Integrable (fun x : E4 => S4StereographicMetric.conformalFactor x ^ 4)
      (volume : Measure E4) := by
  have hdim : Module.finrank ℝ E4 = 4 := by
    simpa only [E4] using (@finrank_euclideanSpace_fin ℝ _ 4)
  have htail := integrable_rpow_neg_one_add_norm_sq
    (E := E4) (μ := (volume : Measure E4)) (r := (8 : ℝ)) (by rw [hdim]; norm_num)
  refine (htail.const_mul 16).congr (Filter.Eventually.of_forall fun x => ?_)
  change (16 : ℝ) * (1 + ‖x‖ ^ 2 : ℝ) ^ (-(8 : ℝ) / 2) =
    (2 / (1 + ‖x‖ ^ 2) : ℝ) ^ (4 : ℕ)
  rw [show -(8 : ℝ) / 2 = -((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow]
  norm_num [div_eq_mul_inv]

private theorem roundVolume_finite : IsFiniteMeasure S4RoundVolume.roundVolume := by
  constructor
  rw [roundVolume_pushforward false, Measure.map_apply (sphereMap_measurable false) MeasurableSet.univ,
    Set.preimage_univ, MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : 0 ≤ᵐ[(volume : Measure E4)] (fun x => S4StereographicMetric.conformalFactor x ^ 4) :=
    Filter.Eventually.of_forall fun x => pow_nonneg (S4StereographicMetric.conformalFactor_positive x).le 4
  exact (hasFiniteIntegral_iff_ofReal hnonneg).mp chart_density_integrable.hasFiniteIntegral

run_cmd recordBoundary "FINITE_MASS_END"

private theorem sphereMap_cover (p : S4) : ∃ c : Bool, ∃ x : E4,
    S4StereographicMetric.sphereMap c x = p := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  by_cases h : (p : E5) = -RoundS4CyclicGeometry.north
  · have hne : (p : E5) ≠ RoundS4CyclicGeometry.north := by
      intro heq
      have hNorth := congrArg (fun z : E5 => z 0) (heq.symm.trans h)
      norm_num [RoundS4CyclicGeometry.north] at hNorth
    refine ⟨true, RoundS4CyclicGeometry.chartInfinityOPH p, ?_⟩
    rw [← hCharts.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_leftInverse p hne
  · refine ⟨false, RoundS4CyclicGeometry.chartZeroOPH p, ?_⟩
    rw [← hCharts.1]
    exact RoundS4CyclicGeometry.chartZero_leftInverse p h

private theorem chart_density_ne_zero (x : E4) : S4RoundVolume.density x ≠ 0 := by
  apply ne_of_gt
  change 0 < ENNReal.ofReal (S4StereographicMetric.conformalFactor x ^ 4)
  exact ENNReal.ofReal_pos.mpr (pow_pos (S4StereographicMetric.conformalFactor_positive x) 4)

private theorem roundVolume_open_positive : Measure.IsOpenPosMeasure S4RoundVolume.roundVolume := by
  constructor
  intro U hU hU_nonempty
  obtain ⟨p, hp⟩ := hU_nonempty
  obtain ⟨c, x, hx⟩ := sphereMap_cover p
  have hopen := hU.preimage (sphereMap_continuous c)
  have hne : (S4StereographicMetric.sphereMap c ⁻¹' U).Nonempty := by
    refine ⟨x, ?_⟩
    change S4StereographicMetric.sphereMap c x ∈ U
    rw [hx]
    exact hp
  rw [roundVolume_pushforward c, Measure.map_apply (sphereMap_measurable c) hU.measurableSet]
  intro hzero
  have hnull := (withDensity_apply_eq_zero (μ := (volume : Measure E4))
    S4RoundVolume.density_measurable).mp hzero
  have hsupp : {y : E4 | S4RoundVolume.density y ≠ 0} = Set.univ := by
    ext y
    simp [chart_density_ne_zero y]
  rw [hsupp, Set.univ_inter] at hnull
  exact hopen.measure_ne_zero (volume : Measure E4) hne hnull

theorem roundVolume_finite_open_positive :
  IsFiniteMeasure S4RoundVolume.roundVolume ∧ Measure.IsOpenPosMeasure S4RoundVolume.roundVolume :=
  ⟨roundVolume_finite, roundVolume_open_positive⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
