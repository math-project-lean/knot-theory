import KnotHolonomy.ProofExecution20261113.OriginalFiniteSquareIntegrableSlotLimitsControlTheActualReadoutAndItsFullCauchyCriterion
import KnotHolonomy.ProofExecution20261113.OriginalEveryNormalizedTangentFrameControlsTheSameNativeEndTensorAndItsTrueDifferences
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets

set_option maxHeartbeats 1450000000
set_option maxRecDepth 160000
open OriginalEveryNormalizedTangentFrameControlsTheSameNativeEndTensorAndItsTrueDifferences OriginalFiniteSquareIntegrableSlotLimitsControlTheActualReadoutAndItsFullCauchyCriterion

namespace KnotHolonomy.ProofExecution20261113.OriginalOneNativeCompactSlotFamilyGivesAllTheTrueMetricCauchyAndStrongLimits

universe u

theorem the_same_smooth_tensors_pass_the_native_metric_cauchy_test_and_converge_to_every_actual_slot_limit :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let X := Model 4
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    let g₀ := S.metricData.metric
    let R := fun (p : ℕ) (t : T p) => globalReadout E H g₀ standardEndBasis t
    let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    ∀ (p : ℕ) (K : Set X) (g : X → X →L[ℝ] X →L[ℝ] ℝ),
      IsCompact K → (∀ i j, ContinuousOn (fun z => g z (d i) (d j)) K) →
      (∀ z ∈ K, ∀ v, v ≠ 0 → 0 < g z v v) →
      ∀ (projQ : X → P) (W : Set P),
        let ρ := (volume : Measure X).restrict K
        let μ := S.measure.restrict W
        AEMeasurable projQ ρ →
        (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ ≤ c • Measure.map projQ ρ) →
        ∀ read : T p → (Fin p → Fin 4) → X → ASDWeightedGauge.EndModel,
          (∀ᵐ z ∂ρ,
            let q := projQ z
            ∃ (L : X →L[ℝ] TangentSpace (𝓡 4) q)
              (A : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
              (∀ v, g z v v = g₀.tensor q (L v) (L v)) ∧
              ∀ (t : T p) (w : Fin p → Fin 4),
                let x := t q (fun i => L (d (w i)))
                read t w z = ofOp (A.toContinuousLinearEquiv.toContinuousLinearMap.comp
                  ((ASDAdjoint.FrobeniusEnd.toEnd _ x).comp
                    A.symm.toContinuousLinearEquiv.toContinuousLinearMap))) →
          ∀ B : ℕ → T p, (∀ n, CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel (B n)) →
            (∀ w : Fin p → Fin 4, (∀ n, MemLp (read (B n) w) 2 ρ) ∧
              ∃ f : X → ASDWeightedGauge.EndModel, MemLp f 2 ρ ∧
                Tendsto (fun n => eLpNorm (fun z => read (B n) w z - f z) 2 ρ) atTop (𝓝 0)) →
            let b := fun n => R p (B n)
            (∀ n, Measurable (b n)) ∧ (∀ n, MemLp (b n) 2 μ) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
              eLpNorm (fun y => b m y - b n y) 2 μ < ENNReal.ofReal ε) ∧
            ∀ t : T p, Measurable (R p t) →
              (∀ᵐ z ∂ρ, ∀ w, Tendsto (fun n => read (B n) w z) atTop (𝓝 (read t w z))) →
              MemLp (R p t) 2 μ ∧
                Tendsto (fun n => eLpNorm (fun y => b n y - R p t y) 2 μ) atTop (𝓝 0) := by
  classical
  intro Knot disk ν omega S G E H
  let := G.ambientCharts
  let := G.ambientManifold
  let := H.fiberBundle
  let := H.vectorBundle
  let := H.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro X V T g₀ R ofOp d p K g hK hg hp projQ W ρ μ hproj hdom read hread B hB hslot b
  obtain ⟨C, hC, hbound⟩ :=
    one_actual_uniform_tensor_bound_in_the_regular_and_axis_frames_keeps_the_native_difference_in_all_ranks
      S p K g hK hg hp
  have hmemK : ∀ᵐ z ∂ρ, z ∈ K := ae_restrict_mem hK.measurableSet
  have hcontrol : ∀ᵐ z ∂ρ, ∀ t : T p,
      ‖R p t (projQ z)‖ ≤ C * ∑ w, ‖read t w z‖ ∧
      ∀ s : T p, ‖R p t (projQ z) - R p s (projQ z)‖ ≤
        C * ∑ w, ‖read t w z - read s w z‖ := by
    filter_upwards [hmemK, hread] with z hz hr
    obtain ⟨L, A, hmetric, hframe⟩ := hr
    intro t
    simp only [hframe]
    exact hbound z hz (projQ z) L A hmetric t
  have hmeas (n : ℕ) : Measurable (b n) :=
    (EndTensorBorelReadout.globalReadout_stronglyMeasurable E H g₀ standardEndBasis
      (B n) (hB n)).measurable
  obtain ⟨hlp, hcauchy, hstrong⟩ :=
    one_local_measure_domination_lifts_all_finite_slot_estimates_to_the_metric_cauchy_and_strong_tests
      ρ μ projQ b (fun w n => read (B n) w) hproj hdom
      (fun n => (hmeas n).aestronglyMeasurable) (fun w => (hslot w).1)
      (fun w => (hslot w).2) C hC
      (fun n => hcontrol.mono fun _ hz => (hz (B n)).1)
      (fun m n => hcontrol.mono fun _ hz => (hz (B m)).2 (B n))
  refine ⟨hmeas, hlp, hcauchy, ?_⟩
  intro t ht hlim
  refine hstrong (R p t) ht.aestronglyMeasurable ?_
  filter_upwards [hcontrol, hlim] with z hz hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let err := fun (w : Fin p → Fin 4) (n : ℕ) => ‖read (B n) w z - read t w z‖
  have he (w : Fin p → Fin 4) : Tendsto (err w) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hl w)
  have hs : Tendsto (fun n => ∑ w, err w n) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := err) (a := fun _ => (0 : ℝ)) Finset.univ (fun w _ => he w))
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun n => C * ∑ w, err w n) (fun n => (hz (B n)).2 t) ?_
  simpa only [mul_zero] using hs.const_mul C

end KnotHolonomy.ProofExecution20261113.OriginalOneNativeCompactSlotFamilyGivesAllTheTrueMetricCauchyAndStrongLimits
