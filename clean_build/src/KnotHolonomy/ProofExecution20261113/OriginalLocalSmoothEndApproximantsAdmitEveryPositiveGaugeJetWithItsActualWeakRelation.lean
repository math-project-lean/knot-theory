import KnotHolonomy.ProofExecution20261113.OriginalOneLocalNativeEndReadoutLimitControlsAllChartComponentsWithoutAUnifiedExhaustion
import KnotHolonomy.ProofExecution20261113.OriginalLocallyApproximatedFullEndPairsHaveTheActualNativeWeakDerivativeAtEveryRank
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits
import KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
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
open PositiveWeakJetLimits
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets OriginalOneLocalNativeEndReadoutLimitControlsAllChartComponentsWithoutAUnifiedExhaustion OriginalLocallyApproximatedFullEndPairsHaveTheActualNativeWeakDerivativeAtEveryRank

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalSmoothEndApproximantsAdmitEveryPositiveGaugeJetWithItsActualWeakRelation

universe u

theorem one_native_family_of_local_metric_approximations_supplies_all_gauge_derivatives_without_global_rank_zero_energy :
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
    ∀ (γ : ASDWeightedGauge.ContinuousGauge E) (J : ASDWeightedGauge.WeakJets E S.order),
      let rank := fun j : Fin (S.order+1) => CovariantSobolev.tensorRank 0 j.val
      J 0 = ASDWeightedGauge.gaugeTensor E γ →
      (∀ j : Fin S.order, MemLp (CovariantWeakSobolev.weightedTensor F g b
        (fun _ => 1) (J j.succ)) 2 μ) →
      (∀ y : P, ∃ W : Set P, IsOpen W ∧ y ∈ W ∧
        ∃ (A : ℕ → T 0) (hA : ∀ n, CovariantSobolev.SmoothTensor F (A n)),
          ∀ j : Fin (S.order+1), Approx (rank j) W
            (fun n => smoothEndJetTensor E H g A₀ D (A n) (hA n) j.val) (J j)) →
      J 0 = ASDWeightedGauge.gaugeTensor E γ ∧
      (∀ j : Fin S.order, CovariantWeakSobolev.WeakCovariantDerivative F g D.val b
        (J j.castSucc) (J j.succ)) ∧
      ∀ j : Fin S.order, MemLp (CovariantWeakSobolev.weightedTensor F g b
        (fun _ => 1) (J j.succ)) 2 μ := by
  intro Knot disk ν omega S G E H P F V T g μ A₀ D hμ b R Approx γ J rank hzero hLp happ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  refine ⟨hzero, ?_, hLp⟩
  intro j
  refine one_smooth_end_pair_on_each_regular_neighbourhood_suffices_for_every_original_covariant_test
    E H g A₀ D b (rank j.castSucc) (J j.castSucc) (J j.succ) ?_
  intro q z hz
  obtain ⟨W, hW, hzW, A, hA, happrox⟩ := happ ((extChartAt (𝓡 4) q).symm z)
  have hopen := (EndTensorChartWeakGreen.chartDomain_isOpen E H q).inter
    ((continuousOn_extChartAt_symm (I := 𝓡 4) q).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 4) q) hW)
  obtain ⟨K, hK, hzK, hsub⟩ := exists_compact_subset (x := z) hopen ⟨hz, hz.1, hzW⟩
  have hU : K ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q :=
    fun _ hy => (hsub hy).1
  have hKW : (extChartAt (𝓡 4) q).symm '' K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hsub hy).2.2
  have hcoeff (i : Fin (S.order + 1)) :=
    the_actual_regular_metric_limit_on_one_patch_supplies_simultaneously_every_native_end_coefficient
      E H g μ hμ (rank i) W
      (fun n => smoothEndJetTensor E H g A₀ D (A n) (hA n) i.val) (J i)
      q K hW.measurableSet hK hU hKW (happrox i)
  refine ⟨K, hK, hzK, hU,
    (fun n => smoothEndJetTensor E H g A₀ D (A n) (hA n) j.val),
    (fun n => smoothEndJetTensor_smooth E H g A₀ D (A n) (hA n) j.val),
    hcoeff j.castSucc, ?_⟩
  have hnext := hcoeff j.succ
  simp only [Fin.val_succ, smoothEndJetTensor_succ] at hnext
  exact hnext

end KnotHolonomy.ProofExecution20261113.OriginalLocalSmoothEndApproximantsAdmitEveryPositiveGaugeJetWithItsActualWeakRelation
