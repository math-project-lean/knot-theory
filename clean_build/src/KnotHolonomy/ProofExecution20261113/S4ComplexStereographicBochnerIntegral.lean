import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set
open scoped MeasureTheory ENNReal _root_.Topology
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4ComplexStereographicBochnerIntegral

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B325:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b05906872aff_B325_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B325" then
    IO.FS.withFile "B325_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem sphere_map_measurable (c : Bool) : Measurable (sphereMap c) :=
  (sphereMap_smooth c 0).continuous.measurable

private theorem restricted_round_pushforward (c : Bool) (U : Set S4) (hU : MeasurableSet U) :
    S4RoundVolume.roundVolume.restrict U =
      Measure.map (sphereMap c)
        (((volume : Measure E4).restrict (sphereMap c ⁻¹' U)).withDensity
          (fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4))) := by
  rw [(S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).1,
    Measure.restrict_map (sphere_map_measurable c) hU,
    restrict_withDensity ((sphere_map_measurable c) hU)]

run_cmd recordBoundary "ACTUAL_RESTRICTED_ROUND_PUSHFORWARD_END"

theorem original_round_complex_stereographic_bocher_transport :
  let ν := S4RoundVolume.roundVolume;
    let μ : Measure E4 := volume;
    ∀ (c : Bool) (U : Set S4), MeasurableSet U →
      ∀ f : S4 → ℂ, AEStronglyMeasurable f (ν.restrict U) →
      let O := sphereMap c ⁻¹' U;
      let w := fun x : E4 => conformalFactor x ^ 4;
      (IntegrableOn f U ν ↔ IntegrableOn (fun x : E4 => w x • f (sphereMap c x)) O μ) ∧
      (∫ p in U, f p ∂ν) = ∫ x in O, w x • f (sphereMap c x) ∂μ := by
  intro ν μ c U hU f hf O w
  let density := fun x : E4 => ENNReal.ofReal (w x)
  let weighted := (μ.restrict O).withDensity density
  have hDensity : Measurable density := S4RoundVolume.density_measurable
  have hFinite : ∀ᵐ x ∂(μ.restrict O), density x < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hToReal (x : E4) : (density x).toReal = w x :=
    ENNReal.toReal_ofReal (pow_nonneg (conformalFactor_positive x).le 4)
  have hMeasure : ν.restrict U = Measure.map (sphereMap c) weighted :=
    restricted_round_pushforward c U hU
  have hMeasOnMap : AEStronglyMeasurable f (Measure.map (sphereMap c) weighted) := hMeasure ▸ hf
  have hMap := (sphere_map_measurable c).aemeasurable (μ := weighted)
  constructor
  · change Integrable f (ν.restrict U) ↔
      Integrable (fun x : E4 => w x • f (sphereMap c x)) (μ.restrict O)
    rw [hMeasure]
    refine (integrable_map_measure hMeasOnMap hMap).trans ?_
    simpa only [Function.comp_apply, hToReal] using
      (integrable_withDensity_iff_integrable_smul' (μ := μ.restrict O)
        (g := f ∘ sphereMap c) hDensity hFinite)
  · change (∫ p : S4, f p ∂ν.restrict U) =
      ∫ x : E4, w x • f (sphereMap c x) ∂μ.restrict O
    rw [hMeasure, integral_map hMap hMeasOnMap]
    simpa only [hToReal] using
      (integral_withDensity_eq_integral_toReal_smul (μ := μ.restrict O)
        hDensity hFinite (fun x : E4 => f (sphereMap c x)))

run_cmd recordBoundary "EXACT_COMPLEX_BOCHNER_STEREOGRAPHIC_TRANSFER_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ComplexStereographicBochnerIntegral

set_option linter.ambiguousOpen false
