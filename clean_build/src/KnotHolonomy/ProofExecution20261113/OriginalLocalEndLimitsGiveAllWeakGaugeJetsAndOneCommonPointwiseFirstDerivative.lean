import KnotHolonomy.ProofExecution20261113.OriginalFirstMetricEndReadoutsRecoverEveryTrueTangentDerivativeOnTheSameRegularPatch
import KnotHolonomy.ProofExecution20261113.OriginalLocalSmoothEndApproximantsAdmitEveryPositiveGaugeJetWithItsActualWeakRelation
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
open OriginalFirstMetricEndReadoutsRecoverEveryTrueTangentDerivativeOnTheSameRegularPatch OriginalLocalSmoothEndApproximantsAdmitEveryPositiveGaugeJetWithItsActualWeakRelation

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalEndLimitsGiveAllWeakGaugeJetsAndOneCommonPointwiseFirstDerivative

universe u

theorem the_same_local_approximations_admit_every_weak_gauge_jet_and_recover_their_first_values_on_all_true_directions :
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
    let A₀ := S.reference.val.val
    let D := S.nativeEnd
    ASDGeometry.MetricVolumeCondition G g μ →
    let b := ASDWeightedGauge.endCoefficientBasis
    let R := fun (p : ℕ) (A : T p) => globalReadout E H g standardEndBasis A
    let Approx := fun (p : ℕ) (W : Set P) (A : ℕ → T p) (a : T p) =>
        (∀ n, Measurable (R p (A n))) ∧ Measurable (R p a) ∧
        (∀ n, MemLp (R p (A n)) 2 (μ.restrict W)) ∧ MemLp (R p a) 2 (μ.restrict W) ∧
        Tendsto (fun n => eLpNorm (fun y => R p (A n) y - R p a y) 2 (μ.restrict W))
          atTop (𝓝 0)
    ∀ (hm : 0 < S.order) (Good : P → (ℕ → ASDWeightedGauge.EndSection E) → Prop)
      (γ : ASDWeightedGauge.ContinuousGauge E) (J : ASDWeightedGauge.WeakJets E S.order),
      let rank := fun j : Fin (S.order+1) => CovariantSobolev.tensorRank 0 j.val
      J 0 = ASDWeightedGauge.gaugeTensor E γ →
      (∀ j : Fin S.order, MemLp (CovariantWeakSobolev.weightedTensor F g b
        (fun _ => 1) (J j.succ)) 2 μ) →
      (∀ y : P, ∃ W : Set P, IsOpen W ∧ y ∈ W ∧
        ∃ (A : ℕ → T 0) (hA : ∀ n, CovariantSobolev.SmoothTensor F (A n)),
          (∀ p ∈ W, Good p (fun n q => A n q Fin.elim0)) ∧
          ∀ j : Fin (S.order+1), Approx (rank j) W
            (fun n => smoothEndJetTensor E H g A₀ D (A n) (hA n) j.val) (J j)) →
      J 0 = ASDWeightedGauge.gaugeTensor E γ ∧
      (∀ j : Fin S.order, CovariantWeakSobolev.WeakCovariantDerivative F g D.val b
        (J j.castSucc) (J j.succ)) ∧
      (∀ j : Fin S.order, MemLp (CovariantWeakSobolev.weightedTensor F g b
        (fun _ => 1) (J j.succ)) 2 μ) ∧
      ∀ᵐ p ∂μ, ∃ s : ℕ → ASDWeightedGauge.EndSection E,
        (∀ n, ASDWeightedGauge.SmoothEndSection E H (s n)) ∧ Good p s ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ (v : TangentSpace (𝓡 4) p) (x : E.Fiber p),
            Tendsto (fun n => ASDAdjoint.FrobeniusEnd.toEnd _ (D.val (s (φ n)) p v) x)
              atTop (𝓝 (ASDAdjoint.FrobeniusEnd.toEnd _
                (J (⟨1,Nat.succ_lt_succ hm⟩ : Fin (S.order+1)) p (fun _ => v)) x)) := by
  intro Knot disk ν omega S G E H P F V T g μ A₀ D hμ b R Approx hm Good γ J rank hzero hLp happ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  let _ : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
  let W : P → Set P := fun y => Classical.choose (happ y)
  have hw (y : P) := Classical.choose_spec (happ y)
  obtain ⟨hz, hweak, hmem⟩ :=
    one_native_family_of_local_metric_approximations_supplies_all_gauge_derivatives_without_global_rank_zero_energy
      S hμ γ J hzero hLp (by
        intro y
        obtain ⟨ho, hy, A, hA, _, hall⟩ := hw y
        exact ⟨W y, ho, hy, A, hA, hall⟩)
  refine ⟨hz, hweak, hmem, ?_⟩
  have hn : ∀ y, W y ∈ 𝓝 y := fun y => (hw y).1.mem_nhds (hw y).2.1
  obtain ⟨C, hc, hcover⟩ := TopologicalSpace.countable_cover_nhds hn
  have heq : μ.restrict (⋃ y ∈ C, W y) = μ := by rw [hcover, Measure.restrict_univ]
  rw [← heq]
  apply (ae_restrict_biUnion_iff W hc _).2
  intro y _
  obtain ⟨ho, _, A, hA, hgood, hall⟩ := hw y
  let j : Fin (S.order + 1) := ⟨1, Nat.succ_lt_succ hm⟩
  obtain ⟨_, _, hseq, htarget, hlim⟩ := hall j
  obtain ⟨hs, φ, hφ, hpoint⟩ :=
    a_local_first_readout_limit_selects_one_subsequence_reading_the_actual_end_derivative_on_every_tangent_and_fiber
      S (W y) A hA (J j) hseq htarget hlim
  have hWo : IsOpen (W y) := ho
  filter_upwards [hpoint, ae_restrict_mem (μ := μ) hWo.measurableSet] with p hp hpy
  exact ⟨fun n q => A n q Fin.elim0, hs, hgood p hpy, φ, hφ, hp⟩

end KnotHolonomy.ProofExecution20261113.OriginalLocalEndLimitsGiveAllWeakGaugeJetsAndOneCommonPointwiseFirstDerivative
