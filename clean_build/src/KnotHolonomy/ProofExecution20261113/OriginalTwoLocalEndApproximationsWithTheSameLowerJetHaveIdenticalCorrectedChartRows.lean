import KnotHolonomy.ProofExecution20261113.OriginalCompactLocalScalarApproximationsGiveAllTestsOnTheWholePhysicalGaugeChart
import KnotHolonomy.ProofExecution20261113.OriginalLocallyApproximatedFullEndPairsHaveTheActualNativeWeakDerivativeAtEveryRank
import KnotHolonomy.ProofExecution20261113.OriginalOneLocalNativeEndReadoutLimitControlsAllChartComponentsWithoutAUnifiedExhaustion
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
import KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits
import KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission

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

open EndTensorChartWeakGreen OriginalCompactLocalScalarApproximationsGiveAllTestsOnTheWholePhysicalGaugeChart OriginalOneLocalNativeEndReadoutLimitControlsAllChartComponentsWithoutAUnifiedExhaustion
open private LL correctionLL from KnotHolonomy.ProofExecution20261113.OriginalLocallyApproximatedFullEndPairsHaveTheActualNativeWeakDerivativeAtEveryRank
open private originalCompactChart_aeFromMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalScalarWeakRead_uniqueOnItsChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
set_option maxHeartbeats 1700000000
set_option maxRecDepth 196000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoLocalEndApproximationsWithTheSameLowerJetHaveIdenticalCorrectedChartRows

universe u

theorem the_same_lower_tensor_on_an_open_overlap_fixes_every_actual_corrected_coefficient_of_the_next_metric_limit :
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
    let X := Model 4
    let U := fun q : P => CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q
    S.GeometryConditions →
    ∀ (p : ℕ) (W W' : Set P) (a a' : T p) (da da' : T (p+1)),
      let Pair := fun (O : Set P) (t : T p) (dt : T (p+1)) =>
        ∃ (A : ℕ → T p) (hA : ∀ n, CovariantSobolev.SmoothTensor F (A n)),
          Approx p O A t ∧
          Approx (p+1) O (fun n => endFirstTensor E H g D.val (A n) (hA n)) dt
      IsOpen W → IsOpen W' → Pair W a da → Pair W' a' da' →
      (∀ᵐ y ∂μ.restrict (W ∩ W'), a y = a' y) →
      ∀ (q : P) (i : Fin 4) (β : Fin p → Fin 4) (l : Fin ASDWeightedGauge.endCoefficientDimension),
        let e := extChartAt (𝓡 4) q
        let part := fun (t : T p) (dt : T (p+1)) =>
          CovariantWeakSobolev.weakPartialCoefficient F g D.val b t dt q i β l
        ∀ᵐ z ∂(volume : Measure X), z ∈ U q → e.symm z ∈ W ∩ W' →
          part a da z = part a' da' z := by
  intro Knot disk ν omega S G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro F V T g μ A₀ D b R Approx X U hGeom p W W' a a' da da' Pair hW hW' ha₀ ha₁ hSame q i β l e part
  let r := ASDWeightedGauge.endCoefficientDimension
  let read := fun (p : ℕ) (A : T p) (q : P) (β : Fin p → Fin 4) (j : Fin r) =>
    CovariantWeakSobolev.tensorCoefficient F b A q β j
  let Z := U q ∩ (e.target ∩ e.symm ⁻¹' (W ∩ W'))
  have hZ : IsOpen Z := (EndTensorChartWeakGreen.chartDomain_isOpen E H q).inter
    ((continuousOn_extChartAt_symm (I := 𝓡 4) q).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 4) q) (hW.inter hW'))
  let v := EuclideanSpace.basisFun (Fin 4) ℝ i
  have solve (O : Set P) (a : T p) (da : T (p+1)) (hO : IsOpen O)
      (hsub : W ∩ W' ⊆ O) (hpair : Pair O a da) :
      CovariantWeakSobolev.LocallyL2 Z (part a da) ∧
      ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Z →
        (∫ z, part a da z * φ z) = -(∫ z, read p a q β l z * fderiv ℝ φ z v) := by
    obtain ⟨A, hA, hlow, hhigh⟩ := hpair
    refine (local_l2_limits_with_the_same_partial_integration_by_parts_give_the_whole_original_chart_identity
      Z v (read p a q β l) (part a da) ?_).2
    intro z hz
    obtain ⟨K, hc, hi, hK⟩ := exists_compact_subset (x := z) hZ hz
    have hs : K ⊆ U q := fun _ hy => (hK hy).1
    have hKO : e.symm '' K ⊆ O := by
      rintro _ ⟨y, hy, rfl⟩
      exact hsub (hK hy).2.2
    let dA := fun n => endFirstTensor E H g D.val (A n) (hA n)
    have ha := the_actual_regular_metric_limit_on_one_patch_supplies_simultaneously_every_native_end_coefficient
      E H g μ hGeom.volume p O A a q K hO.measurableSet hc hs hKO hlow
    have hd := the_actual_regular_metric_limit_on_one_patch_supplies_simultaneously_every_native_end_coefficient
      E H g μ hGeom.volume (p+1) O dA da q K hO.measurableSet hc hs hKO hhigh
    refine ⟨K, hc, hi, hK, fun n => read p (A n) q β l,
      fun n => part (A n) (dA n), ha β l, ?_, ?_⟩
    · let C := fun j : Fin r => CovariantWeakSobolev.connectionCoefficient F D.val b q i l j
      let Γ := fun (s : Fin p) (j : Fin 4) (x : X) =>
        CovariantSobolev.christoffel g q x j i (β s)
      have hC (j : Fin r) : ContinuousOn (C j) K :=
        (nativeConnection_chartCoefficient_contDiffOn E H A₀ D q b i l j).continuousOn.mono hs
      have hΓ (s : Fin p) (j : Fin 4) : ContinuousOn (Γ s j) K :=
        (christoffel_contDiffOn_chartDomain E H g q j i (β s)).continuousOn.mono hs
      let γ : Fin (p+1) → Fin 4 := fun k => Fin.cases (motive := fun _ => Fin 4) i β k
      change ∀ (δ : Fin p → Fin 4) (j : Fin r),
        LL K (fun n => read p (A n) q δ j) (read p a q δ j) at ha
      change ∀ (δ : Fin (p+1) → Fin 4) (j : Fin r),
        LL K (fun n => read (p+1) (endFirstTensor E H g D.val (A n) (hA n)) q δ j)
          (read (p+1) da q δ j) at hd
      have htop := hd γ l
      have hbase := ha β
      have hslot (s : Fin p) (j : Fin 4) := ha (Function.update β s j) l
      change LL K (fun n => part (A n) (dA n)) (part a da)
      have corrected := correctionLL (K := K) (p := p) (r := r) hc C Γ hC hΓ
        (fun n => read (p+1) (endFirstTensor E H g D.val (A n) (hA n)) q γ l)
        (read (p+1) da q γ l)
        (fun j n => read p (A n) q β j) (fun j => read p a q β j)
        (fun s j n => read p (A n) q (Function.update β s j) l)
        (fun s j => read p a q (Function.update β s j) l)
        htop hbase hslot
      exact corrected
    · intro n test ht hct hst
      exact smoothEndTensor_native_weakPartial_ibp E H g A₀ D b (A n) (hA n) q i β l test
        ht hct (hst.trans hs)
  have left := solve W a da hW inter_subset_left ha₀
  have right := solve W' a' da' hW' inter_subset_right ha₁
  have hUnique : ∀ᵐ z ∂(volume : Measure X), z ∈ Z → part a da z = part a' da' z := by
    refine originalScalarWeakRead_uniqueOnItsChart Z hZ (part a da) (part a' da') left.1 right.1 ?_
    intro test ht hc hs
    rw [left.2 test ht hc hs, right.2 test ht hc hs]
    apply congrArg Neg.neg
    apply integral_congr_ae
    let C := tsupport test
    let dx : Measure X := volume
    have hC : IsCompact C := hc
    have hCt : C ⊆ e.target := fun _ hz => (hs hz).2.1
    have heq : ∀ᵐ y ∂μ, y ∈ W ∩ W' → a y = a' y :=
      (ae_restrict_iff' (hW.inter hW').measurableSet).mp hSame
    have hCompact : ∀ᵐ z ∂dx.restrict C, e.symm z ∈ W ∩ W' → a (e.symm z) = a' (e.symm z) :=
      originalCompactChart_aeFromMetricVolume G g μ hGeom.volume q C hC hCt
        (fun y => y ∈ W ∩ W' → a y = a' y) heq
    have hOnC : ∀ᵐ z ∂dx, z ∈ C → e.symm z ∈ W ∩ W' → a (e.symm z) = a' (e.symm z) :=
      (ae_restrict_iff' hC.measurableSet).mp hCompact
    let dt := fun z : X => fderiv ℝ test z v
    have hdt : Function.support dt ⊆ C :=
      (subset_tsupport dt).trans (tsupport_fderiv_apply_subset ℝ _)
    filter_upwards [hOnC] with z hz
    change read p a q β l z * dt z = read p a' q β l z * dt z
    by_cases hzC : z ∈ C
    · have hcoeff : read p a q β l z = read p a' q β l z :=
        congrArg (fun Q : TangentSpace (𝓡 4) (e.symm z) [×p]→L[ℝ] V (e.symm z) =>
          b.repr ((trivializationAt F V q)
            ⟨e.symm z, Q (fun j => chartFrame q z (β j))⟩).2 l)
          (hz hzC (hs hzC).2.2)
      rw [hcoeff]
    · have hzero : dt z = 0 := by
        by_contra hn
        exact hzC (hdt hn)
      rw [hzero, mul_zero, mul_zero]
  filter_upwards [hUnique] with z hz hU hw
  exact hz ⟨hU, hU.1, hw⟩

end KnotHolonomy.ProofExecution20261113.OriginalTwoLocalEndApproximationsWithTheSameLowerJetHaveIdenticalCorrectedChartRows
