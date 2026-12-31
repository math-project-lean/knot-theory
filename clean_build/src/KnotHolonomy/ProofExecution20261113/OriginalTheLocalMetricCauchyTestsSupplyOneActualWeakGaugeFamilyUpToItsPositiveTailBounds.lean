import KnotHolonomy.ProofExecution20261113.OriginalTheActualPreferredWeightedEndReadoutIsMeasurableAndHasTheSameMassOnEverySet
import KnotHolonomy.ProofExecution20261113.OriginalLocalSmoothGaugeApproximationsAloneRecoverOneGlobalFamilyOfTrueEndJets
import KnotHolonomy.ProofExecution20261113.OriginalLocalEndLimitsGiveAllWeakGaugeJetsAndOneCommonPointwiseFirstDerivative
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
open EndTensorChartWeakGreen OriginalTheActualPreferredWeightedEndReadoutIsMeasurableAndHasTheSameMassOnEverySet OriginalLocalSmoothGaugeApproximationsAloneRecoverOneGlobalFamilyOfTrueEndJets OriginalLocalEndLimitsGiveAllWeakGaugeJetsAndOneCommonPointwiseFirstDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLocalMetricCauchyTestsSupplyOneActualWeakGaugeFamilyUpToItsPositiveTailBounds

universe u v

theorem one_family_of_genuine_smooth_local_cauchy_approximants_supplies_every_original_gauge_jet_and_admission_upon_positive_integrability :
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
    let b := ASDWeightedGauge.endCoefficientBasis
    let R := fun (p : ℕ) (A : T p) => globalReadout E H g standardEndBasis A
    let Approx := fun (p : ℕ) (W : Set P) (A : ℕ → T p) (a : T p) =>
        (∀ n, Measurable (R p (A n))) ∧ Measurable (R p a) ∧
        (∀ n, MemLp (R p (A n)) 2 (μ.restrict W)) ∧ MemLp (R p a) 2 (μ.restrict W) ∧
        Tendsto (fun n => eLpNorm (fun y => R p (A n) y - R p a y) 2 (μ.restrict W))
          atTop (𝓝 0)
    S.GeometryConditions → Measured S →
    let rank := fun j : Fin (S.order+1) => CovariantSobolev.tensorRank 0 j.val
    let Jet := ASDWeightedGauge.WeakJets E S.order
    ∀ (hm : 0 < S.order) {ι : Type v} (W : ι → Set P) (A : ι → ℕ → T 0)
      (hA : ∀ i n, CovariantSobolev.SmoothTensor F (A i n))
      (γ : ASDWeightedGauge.ContinuousGauge E),
      let a₀ := ASDWeightedGauge.gaugeTensor E γ
      let B := fun i (j : Fin (S.order+1)) n =>
        smoothEndJetTensor E H g A₀ D (A i n) (hA i n) j.val
      let Fits := fun i (J : Jet) => J 0 = a₀ ∧
        ∀ j : Fin (S.order+1), Approx (rank j) (W i) (B i j) (J j)
      (∀ i, IsOpen (W i)) → (∀ p, ∃ i, p ∈ W i) →
      (∀ i, Approx 0 (W i) (A i) a₀) →
      (∀ i (j : Fin S.order),
        let f := fun n => R (rank j.succ) (B i j.succ n)
        (∀ n, MemLp (f n) 2 (μ.restrict (W i))) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          eLpNorm (fun p => f m p - f n p) 2 (μ.restrict (W i)) < ENNReal.ofReal ε) →
      ∃ J : Jet, J 0 = a₀ ∧ (∀ i, Fits i J) ∧
        (∀ j : Fin (S.order+1), Measurable (R (rank j) (J j)) ∧
          (∀ K : Set P, IsCompact K → MemLp (R (rank j) (J j)) 2 (μ.restrict K)) ∧
          let w := CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (J j)
          AEStronglyMeasurable w μ ∧
          ∀ Z : Set P, eLpNorm w 2 (μ.restrict Z) = eLpNorm (R (rank j) (J j)) 2 (μ.restrict Z)) ∧
        ((∀ j : Fin S.order, MemLp (R (rank j.succ) (J j.succ)) 2 μ) →
          (∀ j : Fin S.order, CovariantWeakSobolev.WeakCovariantDerivative F g D.val b
            (J j.castSucc) (J j.succ)) ∧
          (∀ j : Fin S.order, MemLp (CovariantWeakSobolev.weightedTensor F g b
            (fun _ => 1) (J j.succ)) 2 μ) ∧
          ∀ᵐ p ∂μ, ∃ i, p ∈ W i ∧
            let s := fun (n : ℕ) (q : P) => A i n q Fin.elim0
            ∃ φ : ℕ → ℕ, StrictMono φ ∧
              ∀ (v : TangentSpace (𝓡 4) p) (x : E.Fiber p),
                Tendsto (fun n => ASDAdjoint.FrobeniusEnd.toEnd _ (D.val (s (φ n)) p v) x)
                  atTop (𝓝 (ASDAdjoint.FrobeniusEnd.toEnd _
                    (J (⟨1,Nat.succ_lt_succ hm⟩ : Fin (S.order+1)) p (fun _ => v)) x))) := by
  classical
  intro Knot disk ν omega S G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro F V T g μ A₀ D b R Approx hGeom hM rank Jet hm ι W A hA γ a₀ B Fits ho hc hz hp
  obtain ⟨J, hzero, hfit, hmetric⟩ :=
    the_true_local_metric_limits_agree_automatically_at_every_native_rank_and_give_one_global_gauge_jet_family
      S hGeom W A hA γ ho hc hz hp
  have hread := fun (j : Fin (S.order+1)) =>
    the_same_metric_limit_has_its_original_measurable_preferred_coefficients_and_all_native_local_and_global_norms
      S hM (rank j) (J j) (by
        intro q
        obtain ⟨i, hi⟩ := hc q
        exact ⟨W i, ho i, hi, B i j,
          fun n => smoothEndJetTensor_smooth E H g A₀ D (A i n) (hA i n) j.val,
          (hfit i).2 j⟩)
  refine ⟨J, hzero, hfit, ?_, ?_⟩
  · intro j
    exact ⟨(hmetric j).1, (hmetric j).2, (hread j).1, fun Z => ((hread j).2.2 Z).1⟩
  intro hpositive
  have hmem (j : Fin S.order) : MemLp (CovariantWeakSobolev.weightedTensor F g b
      (fun _ => 1) (J j.succ)) 2 μ := by
    have hiff := ((hread j.succ).2.2 univ).2
    rw [Measure.restrict_univ] at hiff
    exact hiff.mpr (hpositive j)
  let Good := fun (p : P) (s : ℕ → ASDWeightedGauge.EndSection E) =>
    ∃ i, p ∈ W i ∧ s = (fun n q => A i n q Fin.elim0)
  obtain ⟨_, hweak, hweighted, hae⟩ :=
    the_same_local_approximations_admit_every_weak_gauge_jet_and_recover_their_first_values_on_all_true_directions
      S hGeom.volume hm Good γ J hzero hmem (by
        intro y
        obtain ⟨i, hi⟩ := hc y
        exact ⟨W i, ho i, hi, A i, hA i, fun p h => ⟨i, h, rfl⟩, (hfit i).2⟩)
  refine ⟨hweak, hweighted, ?_⟩
  filter_upwards [hae] with p h
  obtain ⟨s, _, hs, hlim⟩ := h
  obtain ⟨i, hi, he⟩ := hs
  subst s
  exact ⟨i, hi, hlim⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheLocalMetricCauchyTestsSupplyOneActualWeakGaugeFamilyUpToItsPositiveTailBounds
