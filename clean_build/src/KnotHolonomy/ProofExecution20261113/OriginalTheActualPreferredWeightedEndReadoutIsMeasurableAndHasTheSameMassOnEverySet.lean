import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothEndTensorEntersItsActualL2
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

open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option maxHeartbeats 1400000000
set_option maxRecDepth 159000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualPreferredWeightedEndReadoutIsMeasurableAndHasTheSameMassOnEverySet

universe u

theorem the_same_metric_limit_has_its_original_measurable_preferred_coefficients_and_all_native_local_and_global_norms :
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
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    let g := S.metricData.metric
    let μ := S.measure
    let b := ASDWeightedGauge.endCoefficientBasis
    let R := fun (p : ℕ) (A : T p) => globalReadout E H g standardEndBasis A
    let Approx := fun (p : ℕ) (W : Set P) (A : ℕ → T p) (a : T p) =>
        (∀ n, Measurable (R p (A n))) ∧ Measurable (R p a) ∧
        (∀ n, MemLp (R p (A n)) 2 (μ.restrict W)) ∧ MemLp (R p a) 2 (μ.restrict W) ∧
        Tendsto (fun n => eLpNorm (fun y => R p (A n) y - R p a y) 2 (μ.restrict W))
          atTop (𝓝 0)
    Measured S →
    ∀ (p : ℕ) (a : T p),
      let w := CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a
      (∀ q : P, ∃ W : Set P, IsOpen W ∧ q ∈ W ∧
        ∃ A : ℕ → T p, (∀ n, CovariantSobolev.SmoothTensor F (A n)) ∧ Approx p W A a) →
      AEStronglyMeasurable w μ ∧
      (∀ y, ‖w y‖ = ‖R p a y‖) ∧
      ∀ Z : Set P, eLpNorm w 2 (μ.restrict Z) = eLpNorm (R p a) 2 (μ.restrict Z) ∧
        (MemLp w 2 (μ.restrict Z) ↔ MemLp (R p a) 2 (μ.restrict Z)) := by
  classical
  intro Knot disk ν omega S G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  let _ : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
  intro F V T g μ b R Approx hM p a w hlocal
  let old := fun (A : T p) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := V) F g q b (A q)
  have hw (q : P) : w q = old a q := by
    simp only [w, old, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul]
  have hsmooth (A : T p) (hA : CovariantSobolev.SmoothTensor F A) :
      Measurable (old A) := by
    have hJet := OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
      S (fun q => (hM.1 q).2.2.2) hM.2 A hA 0
    rw [weightedJet_zero_eq_original E H g S.nativeEnd.val b A] at hJet
    exact hJet
  choose W ho hq hA using hlocal
  have hR : Measurable (R p a) := by
    cases isEmpty_or_nonempty P with
    | inl h => exact measurable_of_empty _
    | inr h =>
      obtain ⟨A, _, hApprox⟩ := hA h.some
      exact hApprox.2.1
  have hpatch (q : P) : AEStronglyMeasurable (old a) (μ.restrict (W q)) := by
    obtain ⟨A, hsm, hApprox⟩ := hA q
    have hm : TendstoInMeasure (μ.restrict (W q)) (fun n => R p (A n)) atTop (R p a) :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hApprox.2.2.2.2
    obtain ⟨φ, _, hae⟩ := hm.exists_seq_tendsto_ae
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => old (A (φ n)))
      (fun n => (hsmooth _ (hsm (φ n))).aestronglyMeasurable) ?_
    filter_upwards [hae] with y hy
    have h := ((actual_old_after_inverse_continuous E H (p := p) g standardEndBasis y).tendsto
      (R p a y)).comp hy
    simpa only [Function.comp_def, R, global_pointReadout, pointInverse_readout, old, F, b, V] using h
  have hwμ : AEStronglyMeasurable w μ := by
    obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
      (f := W) (fun q => (ho q).mem_nhds (hq q))
    let _ : Countable s := hs.to_subtype
    have hU : (⋃ i : s, W i.val) = univ :=
      (Set.biUnion_eq_iUnion s (fun i _ => W i)).symm.trans hcov
    have hu : AEStronglyMeasurable (old a) (μ.restrict (⋃ i : s, W i.val)) :=
      aestronglyMeasurable_iUnion_iff.mpr fun i => hpatch i.val
    rw [hU, Measure.restrict_univ] at hu
    rw [funext hw]
    exact hu
  have hn (y : P) : ‖w y‖ = ‖R p a y‖ := by
    rw [hw]
    exact (globalReadout_norm_oldCFC E H g standardEndBasis b a y).symm
  refine ⟨hwμ, hn, ?_⟩
  intro Z
  have he : eLpNorm w 2 (μ.restrict Z) = eLpNorm (R p a) 2 (μ.restrict Z) :=
    eLpNorm_congr_norm_ae hwμ.restrict hR.aestronglyMeasurable (Eventually.of_forall hn)
  refine ⟨he, ?_⟩
  rw [memLp_iff, memLp_iff, he]

end KnotHolonomy.ProofExecution20261113.OriginalTheActualPreferredWeightedEndReadoutIsMeasurableAndHasTheSameMassOnEverySet
