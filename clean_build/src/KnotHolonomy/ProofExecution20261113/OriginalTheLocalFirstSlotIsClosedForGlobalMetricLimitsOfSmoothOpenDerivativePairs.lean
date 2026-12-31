import KnotHolonomy.ProofExecution20261113.OriginalOpenChartTestsRecoverTheExactFirstNativeConnectionSlotOfThePhysicalCompletion
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeRankWeakDerivativeIsUniqueAlmostEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
import KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalZeroReadIsInvariantUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureTransformsUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private measured_tensor_readout_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open OriginalOpenChartTestsRecoverTheExactFirstNativeConnectionSlotOfThePhysicalCompletion
open private ScalarChartConvergence compact_corrected_coefficient_limit strongChartLimit
  strong_chart_of_metric_reads actual_smooth_step_is_weak smooth_coefficient_locallyL2 from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private originalActualAdjointChartConnectionCoefficient_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
set_option maxHeartbeats 690000000
set_option maxRecDepth 138000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLocalFirstSlotIsClosedForGlobalMetricLimitsOfSmoothOpenDerivativePairs

universe u

private theorem identify_metric_limit
    {P Z : Type*} [MeasurableSpace P] [NormedAddCommGroup Z] [CompleteSpace Z]
    {μ : Measure P} (v : ℕ → Lp Z 2 μ) (f : ℕ → P → Z) (f₀ : P → Z)
    (hC : CauchySeq v) (hread : ∀ n, (fun p => v n p) =ᵐ[μ] f n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ᵐ p ∂μ, Tendsto (fun i => f (φ i) p) atTop (𝓝 (f₀ p))) :
    ∃ v₀ : Lp Z 2 μ, Tendsto v atTop (𝓝 v₀) ∧ (fun p => v₀ p) =ᵐ[μ] f₀ := by
  obtain ⟨v₀, hv⟩ := cauchySeq_tendsto_of_complete hC
  have hvφ : Tendsto (v ∘ φ) atTop (𝓝 v₀) := hv.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hψlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hvφ).exists_seq_tendsto_ae
  have hall : ∀ᵐ p ∂μ, ∀ n, v n p = f n p := ae_all_iff.mpr hread
  refine ⟨v₀, hv, ?_⟩
  filter_upwards [hall, hψlim, hlim] with p hp hsub he
  change Tendsto (fun i => v (φ (ψ i)) p) atTop (𝓝 (v₀ p)) at hsub
  have hrep : Tendsto (fun i => f (φ (ψ i)) p) atTop (𝓝 (v₀ p)) :=
    hsub.congr' (Eventually.of_forall fun i => hp (φ (ψ i)))
  exact tendsto_nhds_unique hrep (he.comp hψ.tendsto_atTop)

private theorem metric_limits_give_chart_limits :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let r := ASDDomains.coefficientDimension
    let T := ASDAdjoint.CovariantTensor E
    let read := fun (m : ℕ) (A : T m) => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) A
    let CloseRead := fun (m : ℕ) (A : ℕ → T m) (A₀ : T m) =>
      ∃ v : ℕ → Lp (JetValue (n := 4) (r := r) m 0) 2 μ,
        CauchySeq v ∧ (∀ n, (fun p => v n p) =ᵐ[μ] read m (A n)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ᵐ p ∂μ, Tendsto (fun i => read m (A (φ i)) p) atTop (𝓝 (read m A₀ p))
    S.GeometryConditions → ∀ (m : ℕ) (B : ℕ → T m) (B₀ : T m),
      (∀ n, SmoothTensor ad (B n)) → CloseRead m B B₀ → strongChartLimit b B B₀ := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g ad b r T read CloseRead hGeom m B B₀ hSmooth hClose
  obtain ⟨v, hC, hread, φ, hφ, hlim⟩ := hClose
  obtain ⟨v₀, hv, hread₀⟩ := identify_metric_limit v
    (fun n => read m (B n)) (read m B₀) hC hread φ hφ hlim
  apply strong_chart_of_metric_reads S hGeom B B₀ v v₀ hv hSmooth
  intro n
  filter_upwards [hread n, hread₀] with q hn h₀
  change v n q = CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (B n) q at hn
  change v₀ q = CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) B₀ q at h₀
  rw [map_sub, hn, h₀, unweighted_tensor_readout b g (B n) q,
    unweighted_tensor_readout b g B₀ q]

section

variable {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] {r : ℕ}
  (b : Module.Basis (Fin r) ℝ F)


private theorem local_coefficient_distributional_limit
    (g : SmoothMetric (n := 4) M) (D : CovariantDerivative (𝓡 4) F V)
    {p : ℕ} (U : ℕ → Tensor (n := 4) (V := V) p)
    (dU : ℕ → Tensor (n := 4) (V := V) (p + 1))
    (T : Tensor (n := 4) (V := V) p) (dT : Tensor (n := 4) (V := V) (p + 1))
    (Ω : Set M)
    (hU : ∀ n, SmoothTensor F (U n)) (hdU : ∀ n, SmoothTensor F (dU n))
    (hWeak : ∀ n, ∃ W : Tensor (n := 4) (V := V) (p + 1),
      CovariantWeakSobolev.WeakCovariantDerivative F g D b (U n) W ∧
      ∀ y ∈ Ω, dU n y = W y)
    (hConn : ∀ (q : M) (i : Fin 4) (l j : Fin r),
      ContinuousOn (CovariantWeakSobolev.connectionCoefficient F D b q i l j)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q))
    (hChristoffel : ∀ (q : M) (j i k : Fin 4),
      ContinuousOn (fun z => christoffel g q z j i k)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q))
    (hT : strongChartLimit b U T) (hdT : strongChartLimit b dU dT) :
    ∀ (q : M) (i : Fin 4) (β : Fin p → Fin 4) (l : Fin r) (test : Model 4 → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q →
      tsupport test ⊆ (extChartAt (𝓡 4) q).symm ⁻¹' Ω →
      (∫ z, CovariantWeakSobolev.weakPartialCoefficient F g D b T dT q i β l z * test z) =
        -(∫ z, CovariantWeakSobolev.tensorCoefficient F b T q β l z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  intro q i β l test hTest hC hSub hΩ
  let C := tsupport test
  let dt := fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  let conn (j : Fin r) := CovariantWeakSobolev.connectionCoefficient F D b q i l j
  let lc (j : Fin p) (k : Fin 4) := fun z => christoffel g q z k i (β j)
  let f (R : Tensor (n := 4) (V := V) p) (γ : Fin p → Fin 4) (c : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient F b R q γ c
  have traces (γ : Fin p → Fin 4) (c : Fin r) :
      ScalarChartConvergence C (fun n => f (U n) γ c) (f T γ c) :=
    ⟨fun n => smooth_coefficient_locallyL2 b (U n) (hU n) q γ c C hC hSub, hT q γ c C hC hSub⟩
  have hw (n : ℕ) :
      (∫ z, CovariantWeakSobolev.weakPartialCoefficient F g D b (U n) (dU n) q i β l z *
        test z) = -(∫ z, f (U n) β l z * dt z) := by
    obtain ⟨W, hW, heq⟩ := hWeak n
    refine Eq.trans ?_ (hW.2.2 q i β l test hTest hC hSub)
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    by_cases hz : test z = 0
    · simp only [hz, mul_zero]
    have hzC : z ∈ C := subset_tsupport test hz
    let y := (extChartAt (𝓡 4) q).symm z
    have hy : y ∈ Ω := hΩ hzC
    have hc (γ : Fin (p + 1) → Fin 4) :
        CovariantWeakSobolev.tensorCoefficient F b (dU n) q γ l z =
        CovariantWeakSobolev.tensorCoefficient F b W q γ l z := by
      exact congrArg (fun R : TangentSpace (𝓡 4) y [×(p + 1)]→L[ℝ] V y =>
        b.repr ((trivializationAt F V q)
          ⟨y, R (fun j => chartFrame q z (γ j))⟩).2 l) (heq y hy)
    simp only [CovariantWeakSobolev.weakPartialCoefficient, hc]
  simp only [CovariantWeakSobolev.weakPartialCoefficient] at hw ⊢
  generalize hβ : (Fin.cases i β : Fin (p+1) → Fin 4) = βnext at hw ⊢
  let coeffNext (R : Tensor (n := 4) (V := V) (p + 1))
      (γ : Fin (p + 1) → Fin 4) (c : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient F b R q γ c
  have nextTraces (γ : Fin (p + 1) → Fin 4) (c : Fin r) :
      ScalarChartConvergence C (fun n => coeffNext (dU n) γ c) (coeffNext dT γ c) := by
    refine ⟨?_, hdT q γ c C hC hSub⟩
    intro n
    exact smooth_coefficient_locallyL2 b (dU n) (hdU n) q γ c C hC hSub
  have hdt : ContinuousOn dt C :=
    ((hTest.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const).continuousOn
  have hds : Function.support dt ⊆ C :=
    (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ _)
  exact compact_corrected_coefficient_limit (C := C) hC
    (fun n j => f (U n) β j) (fun j => f T β j)
    (fun n s k => f (U n) (Function.update β s k) l)
    (fun s k => f T (Function.update β s k) l)
    (fun n => coeffNext (dU n) βnext l) (fun n => f (U n) β l)
    (coeffNext dT βnext l) (f T β l) test dt conn lc
    (traces β) (fun s k => traces (Function.update β s k) l) (traces β l) (nextTraces βnext l)
    hTest.continuous.continuousOn hdt (subset_tsupport test) hds
    (fun j => (hConn q i l j).mono hSub) (fun s k => (hChristoffel q k i (β s)).mono hSub) hw

end

theorem the_same_open_first_tensor_is_forced_by_the_two_smooth_metric_limits_with_only_local_derivative_agreement :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let r := ASDDomains.coefficientDimension
    let T := ASDAdjoint.CovariantTensor E
    let read := fun (m : ℕ) (A : T m) => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) A
    let CloseRead := fun (m : ℕ) (A : ℕ → T m) (A₀ : T m) =>
      ∃ v : ℕ → Lp (JetValue (n := 4) (r := r) m 0) 2 μ,
        CauchySeq v ∧ (∀ n, (fun p => v n p) =ᵐ[μ] read m (A n)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ᵐ p ∂μ, Tendsto (fun i => read m (A (φ i)) p) atTop (𝓝 (read m A₀ p))
    S.GeometryConditions → ∀ hk : 0 < k, ∀ x : S.Configuration,
      ∃ (A : H) (D : T 2), Phys x A ∧
        CovariantWeakSobolev.WeakCovariantDerivative ad g S.nativeAdjoint.val b A D ∧
        (∀ q, read 1 A q = x.val 0 q ∧ read 2 D q = x.val ⟨1,Nat.succ_lt_succ hk⟩ q) ∧
        ∀ (U : Set P) (B : ℕ → H) (V : ℕ → T 2) (B₀ : H) (V₀ : T 2),
          IsOpen U → (∀ n, SmoothTensor ad (V n)) →
          (∀ n, ∃ hB : SmoothTensor ad (B n),
            ∀ q ∈ U, V n q =
              AdjointFirstCovariantTensor.firstTensor E J g S.nativeAdjoint.val (B n) hB q) →
          CloseRead 1 B B₀ → CloseRead 2 V V₀ →
          (∀ᵐ q ∂μ.restrict U, read 1 B₀ q = x.val 0 q) →
          ∀ᵐ q ∂μ.restrict U, B₀ q = A q ∧ V₀ q = D q ∧
            read 2 V₀ q = x.val ⟨1,Nat.succ_lt_succ hk⟩ q := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys g ad b r T read CloseRead hGeom hk x
  obtain ⟨A, D, hPhys, hWeak, hSlots, hDetect⟩ :=
    every_local_adjoint_derivative_passing_the_true_open_tests_is_the_same_first_native_slot
      S hGeom hk x
  refine ⟨A, D, hPhys, hWeak, hSlots, ?_⟩
  intro U B V B₀ V₀ hU hV hBV hCloseB hCloseV hMatch
  have hB (n : ℕ) : SmoothTensor ad (B n) := by
    obtain ⟨hBn, _⟩ := hBV n
    exact hBn
  have hFirst (n : ℕ) : ∃ W : T 2,
      CovariantWeakSobolev.WeakCovariantDerivative ad g S.nativeAdjoint.val b (B n) W ∧
        ∀ q ∈ U, V n q = W q := by
    obtain ⟨hBn, heq⟩ := hBV n
    exact ⟨AdjointFirstCovariantTensor.firstTensor E J g S.nativeAdjoint.val (B n) hBn,
      actual_smooth_step_is_weak S (B n) hBn, heq⟩
  have hBase : strongChartLimit b B B₀ :=
    metric_limits_give_chart_limits S hGeom 1 B B₀ hB hCloseB
  have hNext : strongChartLimit b V V₀ :=
    metric_limits_give_chart_limits S hGeom 2 V V₀ hV hCloseV
  have hPair : ∀ᵐ q ∂μ.restrict U, B₀ q = A q ∧ V₀ q = D q := by
    refine hDetect U B₀ V₀ hU ?_ hMatch
    refine ⟨fun q β l C hC hSub => (hBase q β l C hC hSub).1,
      fun q β l C hC hSub => (hNext q β l C hC hSub).1, ?_⟩
    refine local_coefficient_distributional_limit b g S.nativeAdjoint.val B V B₀ V₀
      U hB hV hFirst ?_ ?_ hBase hNext
    · intro q i l j
      exact (originalActualAdjointChartConnectionCoefficient_smooth S S.reference.val.val
        S.nativeAdjoint q i l j).continuousOn
    · intro q j i l
      exact (ChartLeviCivita.christoffel_smooth g q j i l).continuousOn.mono (fun _ hz => hz.1)
  filter_upwards [hPair] with q hq
  refine ⟨hq.1, hq.2, ?_⟩
  have he : read 2 V₀ q = read 2 D q := by
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) V₀ q =
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) D q
    rw [unweighted_tensor_readout b g V₀ q, unweighted_tensor_readout b g D q, hq.2]
  exact he.trans (hSlots q).2

end KnotHolonomy.ProofExecution20261113.OriginalTheLocalFirstSlotIsClosedForGlobalMetricLimitsOfSmoothOpenDerivativePairs
