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
open private originalActualTangentChartBasis originalActualTangentChartBasis_value
  originalCompactChart_aeFromMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalActualAdjointChartConnectionCoefficient_smooth
  originalChartLebesgueAE_returnsToMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
open private originalScalarWeakRead_uniqueOnItsChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
open private global_product_multiplier_integrable from
  KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits
open private same_pairing_on_support support_mul_test from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration
set_option maxHeartbeats 570000000
set_option maxRecDepth 129000

namespace KnotHolonomy.ProofExecution20261113.OriginalOpenChartTestsRecoverTheExactFirstNativeConnectionSlotOfThePhysicalCompletion

universe u

private theorem open_tests_determine_the_native_derivative :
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
    let chart := CovariantWeakSobolev.chartDomain (n := 4) ad (V := ASDAdjoint.Fiber E)
    let WeakOn := fun (U : Set P) (A : T 1) (D : T 2) =>
      (∀ (q : P) (β : Fin 1 → Fin 4) (l : Fin r),
        CovariantWeakSobolev.LocallyL2 (chart q) (CovariantWeakSobolev.tensorCoefficient ad b A q β l)) ∧
      (∀ (q : P) (β : Fin 2 → Fin 4) (l : Fin r),
        CovariantWeakSobolev.LocallyL2 (chart q) (CovariantWeakSobolev.tensorCoefficient ad b D q β l)) ∧
      ∀ (q : P) (i : Fin 4) (β : Fin 1 → Fin 4) (l : Fin r) (test : Model 4 → ℝ),
        ContDiff ℝ ∞ test → HasCompactSupport test →
        tsupport test ⊆ chart q → tsupport test ⊆ (extChartAt (𝓡 4) q).symm ⁻¹' U →
          (∫ z, CovariantWeakSobolev.weakPartialCoefficient ad g S.nativeAdjoint.val b
            A D q i β l z * test z) =
          -(∫ z, CovariantWeakSobolev.tensorCoefficient ad b A q β l z *
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i))
    S.GeometryConditions → ∀ (U : Set P), IsOpen U →
    ∀ (a b' : T 1) (da db : T 2),
      (∀ᵐ q ∂μ.restrict U, a q = b' q) →
      WeakOn U a da → WeakOn U b' db →
      ∀ᵐ q ∂μ.restrict U, da q = db q := by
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
  intro μ g ad basis r Tensor O WeakOn hGeom U hU a b da db hSame hda hdb
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let V := ASDAdjoint.Fiber E
  have hGlobal : ∀ᵐ q ∂μ, q ∈ U → a q = b q :=
    (ae_restrict_iff' hU.measurableSet).mp hSame
  let localDomain (t : P) := O t ∩ (extChartAt (𝓡 4) t).symm ⁻¹' U
  have hLocalOpen (t : P) : IsOpen (localDomain t) := by
    have hChart : IsOpen (O t) :=
      (continuousOn_extChartAt_symm (I := 𝓡 4) t).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓡 4) t) (trivializationAt ad V t).open_baseSet
    have hCont : ContinuousOn (extChartAt (𝓡 4) t).symm (O t) :=
      (continuousOn_extChartAt_symm (I := 𝓡 4) t).mono (fun _ hz => hz.1)
    exact hCont.isOpen_inter_preimage hChart hU
  let cf {rank : ℕ} (u : Tensor rank) (t : P) (γ : Fin rank → Fin 4) (l : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient ad basis u t γ l

  have hLocal (t : P) (β : Fin 2 → Fin 4) (l : Fin r) :
      ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ localDomain t → cf da t β l z = cf db t β l z := by
    let e := extChartAt (𝓡 4) t
    let i := β 0
    let d := Fin.tail β
    have hβ : (Fin.cases i d : Fin 2 → Fin 4) = β := Fin.cons_self_tail β
    refine originalScalarWeakRead_uniqueOnItsChart (localDomain t) (hLocalOpen t)
      (cf da t β l) (cf db t β l) ?_ ?_ ?_
    · intro C hC hsub
      exact hda.2.1 t β l C hC (fun _ hz => (hsub hz).1)
    · intro C hC hsub
      exact hdb.2.1 t β l C hC (fun _ hz => (hsub hz).1)
    intro test ht hc hsub
    have hs : tsupport test ⊆ O t := fun _ hz => (hsub hz).1
    have hsU : tsupport test ⊆ e.symm ⁻¹' U := fun _ hz => (hsub hz).2
    let C := tsupport test
    let dx : Measure (Model 4) := volume
    have hC : IsCompact C := hc
    have hCt : C ⊆ e.target := fun _ hz => (hs hz).1
    have hCompact : ∀ᵐ z ∂dx.restrict C, e.symm z ∈ U → a (e.symm z) = b (e.symm z) :=
      originalCompactChart_aeFromMetricVolume G g μ hGeom.volume t C hC hCt
        (fun q => q ∈ U → a q = b q) hGlobal
    have hOnC : ∀ᵐ z ∂dx, z ∈ C → a (e.symm z) = b (e.symm z) := by
      filter_upwards [(ae_restrict_iff' hC.measurableSet).mp hCompact] with z hz hzC
      exact hz hzC (hsU hzC)
    have hCoeff (γ : Fin 1 → Fin 4) (k : Fin r) :
        ∀ᵐ z ∂dx, z ∈ C → cf a t γ k z = cf b t γ k z := by
      filter_upwards [hOnC] with z hz hzC
      change basis.repr ((trivializationAt ad V t)
        ⟨e.symm z, a (e.symm z) (fun j => chartFrame t z (γ j))⟩).2 k = _
      exact congrArg (fun Q : TangentSpace (𝓡 4) (e.symm z) [×1]→L[ℝ] V (e.symm z) =>
        basis.repr ((trivializationAt ad V t)
          ⟨e.symm z, Q (fun j => chartFrame t z (γ j))⟩).2 k) (hz hzC)
    let dt := fun z : Model 4 => fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
    have hdt : Function.support dt ⊆ C :=
      (subset_tsupport dt).trans (tsupport_fderiv_apply_subset ℝ _)
    have hts : Function.support test ⊆ C := subset_tsupport test
    let conn (k : Fin r) := CovariantWeakSobolev.connectionCoefficient ad Dref.val basis t i l k
    let christ (s : Fin 1) (j : Fin 4) := fun z => CovariantSobolev.christoffel g t z j i (d s)
    have hConn (k : Fin r) : ContinuousOn (conn k) C :=
      (originalActualAdjointChartConnectionCoefficient_smooth S Aref Dref t i l k).continuousOn.mono hs
    have hChrist (s : Fin 1) (j : Fin 4) : ContinuousOn (christ s j) C :=
      (ChartLeviCivita.christoffel_smooth g t j i (d s)).continuousOn.mono hCt
    have hTest : MemLp test 2 (dx.restrict C) :=
      PositiveWeakJetLimits.continuousOn_compact_memLp C hC test ht.continuous.continuousOn
    let cPair (u : Tensor 1) (k : Fin r) : ℝ :=
      ∫ z, (conn k z * cf u t d k z) * test z
    let gPair (u : Tensor 1) (s : Fin 1) (j : Fin 4) : ℝ :=
      ∫ z, (christ s j z * cf u t (Function.update d s j) l z) * test z
    have hPair (u : Tensor 1) (du : Tensor 2) (hu : WeakOn U u du) :
        (∫ z, cf du t β l z * test z) - (∑ k, cPair u k) + (∑ s, ∑ j, gPair u s j) =
          -(∫ z, cf u t d l z * dt z) := by
      have hDu : Integrable (fun z => cf du t β l z * test z) dx :=
        PositiveWeakJetLimits.global_product_integrable_of_compact C _ test
          (hu.2.1 t β l C hC hs) hTest hts
      have hUconn (k : Fin r) : Integrable (fun z => (conn k z * cf u t d k z) * test z) dx :=
        global_product_multiplier_integrable C hC _ _ test (hu.1 t d k C hC hs)
          (hConn k) ht.continuous.continuousOn hts
      have hUchrist (s : Fin 1) (j : Fin 4) :
          Integrable (fun z => (christ s j z * cf u t (Function.update d s j) l z) * test z) dx :=
        global_product_multiplier_integrable C hC _ _ test
          (hu.1 t (Function.update d s j) l C hC hs) (hChrist s j) ht.continuous.continuousOn hts
      have hDecomp := PositiveWeakJetLimits.integral_corrected_finite_decompose dx
        (cf du t β l) test (fun k z => conn k z * cf u t d k z)
        (fun s j z => christ s j z * cf u t (Function.update d s j) l z)
        hDu hUconn hUchrist
      have hWeak := hu.2.2 t i d l test ht hc hs hsU
      change (∫ z, (cf du t (Fin.cases i d) l z -
        (∑ k, conn k z * cf u t d k z) +
        ∑ s, ∑ j, christ s j z * cf u t (Function.update d s j) l z) * test z) =
          -(∫ z, cf u t d l z * dt z) at hWeak
      rw [hβ] at hWeak
      exact hDecomp.symm.trans hWeak
    have hCP : (∑ k, cPair a k) = ∑ k, cPair b k := by
      apply Finset.sum_congr rfl
      intro k _
      simpa only [cPair, mul_left_comm, mul_assoc] using
        same_pairing_on_support (hCoeff d k) (support_mul_test test (conn k) hts)
    have hGP : (∑ s, ∑ j, gPair a s j) = ∑ s, ∑ j, gPair b s j := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro j _
      simpa only [gPair, mul_left_comm, mul_assoc] using
        same_pairing_on_support (hCoeff (Function.update d s j) l)
          (support_mul_test test (christ s j) hts)
    have haPair := hPair a da hda
    rw [hCP, hGP, same_pairing_on_support (hCoeff d l) hdt] at haPair
    exact sub_left_inj.mp (add_right_cancel (haPair.trans (hPair b db hdb).symm))

  let N := CountableChartCover.patches (H := Model 4) (F := ad) (V := V)
  have hPatch (n : ℕ) : ∀ᵐ q ∂μ, q ∈ N n → q ∈ U → da q = db q := by
    cases hn : CountableChartCover.centers (H := Model 4) (F := ad) (V := V) n with
    | none =>
        exact Eventually.of_forall (fun q hq => by simp [N, CountableChartCover.patches, hn] at hq)
    | some t =>
        let e := extChartAt (𝓡 4) t
        let τ := trivializationAt ad V t
        have hAll : ∀ᵐ q ∂μ, ∀ (β : Fin 2 → Fin 4) (l : Fin r), q ∈ e.source →
            e q ∈ localDomain t → cf da t β l (e q) = cf db t β l (e q) :=
          ae_all_iff.mpr fun β => ae_all_iff.mpr fun l =>
            originalChartLebesgueAE_returnsToMetricVolume S hGeom t _ (hLocal t β l)
        filter_upwards [hAll] with q hq hN hqU
        have hBoth : q ∈ (chartAt (Model 4) t).source ∩ τ.baseSet := by
          simpa only [N, CountableChartCover.patches, hn, CountableChartCover.neighborhood] using hN
        have hSource : q ∈ e.source := by simpa only [e, extChartAt_source] using hBoth.1
        let z := e q
        let y := e.symm z
        have hy : y = q := e.left_inv hSource
        have hz : z ∈ e.target := e.map_source hSource
        have hBase : y ∈ τ.baseSet := hy ▸ hBoth.2
        have hyU : y ∈ U := hy ▸ hqU
        have hDomain : z ∈ localDomain t := ⟨⟨hz, hBase⟩, hyU⟩
        have hEq : da y = db y := by
          apply ContinuousMultilinearMap.toMultilinearMap_injective
          apply Module.Basis.ext_multilinear (fun _ : Fin 2 => originalActualTangentChartBasis t z hz)
          intro β
          simp only [originalActualTangentChartBasis_value]
          let L := τ.continuousLinearEquivAt ℝ y hBase
          apply L.injective
          apply basis.repr.injective
          ext l
          have hRead := hq β l hSource hDomain
          change basis.repr (τ ⟨y, da y (fun j => chartFrame t z (β j))⟩).2 l =
            basis.repr (τ ⟨y, db y (fun j => chartFrame t z (β j))⟩).2 l at hRead
          rw [← τ.continuousLinearMapAt_apply_of_mem ℝ hBase,
            ← τ.continuousLinearMapAt_apply_of_mem ℝ hBase] at hRead
          have hL : (L : V y →L[ℝ] ad) = τ.continuousLinearMapAt ℝ y :=
            τ.coe_continuousLinearEquivAt_eq' (R := ℝ) hBase
          change basis.repr (L (da y (fun j => chartFrame t z (β j)))) l =
            basis.repr (L (db y (fun j => chartFrame t z (β j)))) l
          have hAt (v : V y) : L v = τ.continuousLinearMapAt ℝ y v :=
            congrArg (fun A : V y →L[ℝ] ad => A v) hL
          rw [hAt, hAt]
          exact hRead
        rwa [hy] at hEq
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [ae_all_iff.mpr hPatch] with q hq hqU
  obtain ⟨n, hn⟩ := CountableChartCover.patches_cover (H := Model 4) (F := ad) (V := V) q
  exact hq n hn hqU

theorem every_local_adjoint_derivative_passing_the_true_open_tests_is_the_same_first_native_slot :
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
    let chart := CovariantWeakSobolev.chartDomain (n := 4) ad (V := ASDAdjoint.Fiber E)
    let WeakOn := fun (U : Set P) (A : T 1) (D : T 2) =>
      (∀ (q : P) (β : Fin 1 → Fin 4) (l : Fin r),
        CovariantWeakSobolev.LocallyL2 (chart q) (CovariantWeakSobolev.tensorCoefficient ad b A q β l)) ∧
      (∀ (q : P) (β : Fin 2 → Fin 4) (l : Fin r),
        CovariantWeakSobolev.LocallyL2 (chart q) (CovariantWeakSobolev.tensorCoefficient ad b D q β l)) ∧
      ∀ (q : P) (i : Fin 4) (β : Fin 1 → Fin 4) (l : Fin r) (test : Model 4 → ℝ),
        ContDiff ℝ ∞ test → HasCompactSupport test →
        tsupport test ⊆ chart q → tsupport test ⊆ (extChartAt (𝓡 4) q).symm ⁻¹' U →
          (∫ z, CovariantWeakSobolev.weakPartialCoefficient ad g S.nativeAdjoint.val b
            A D q i β l z * test z) =
          -(∫ z, CovariantWeakSobolev.tensorCoefficient ad b A q β l z *
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i))
    S.GeometryConditions → ∀ hk : 0 < k, ∀ x : S.Configuration,
      ∃ (A : H) (D : T 2), Phys x A ∧
        CovariantWeakSobolev.WeakCovariantDerivative ad g S.nativeAdjoint.val b A D ∧
        (∀ q, read 1 A q = x.val 0 q ∧ read 2 D q = x.val ⟨1,Nat.succ_lt_succ hk⟩ q) ∧
        ∀ (U : Set P) (A' : T 1) (D' : T 2), IsOpen U →
          WeakOn U A' D' → (∀ᵐ q ∂μ.restrict U, read 1 A' q = x.val 0 q) →
          ∀ᵐ q ∂μ.restrict U, A' q = A q ∧ D' q = D q := by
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
  intro μ k H Phys g ad b r T read chart WeakOn hGeom hk x
  obtain ⟨W, hRead, _, _⟩ :=
    the_same_original_closed_adjoint_jets_are_actual_weak_jets S hGeom 1 k x
  let j : Fin k := ⟨0, hk⟩
  let A : H := W.val 0
  let D : T 2 := W.val j.succ
  have hPhys : Phys x A := by
    have hBase : read 1 A =ᵐ[μ] (fun q => (x.val.ofLp 0) q) :=
      Eventually.of_forall (fun q => hRead 0 q)
    simpa only [Phys, ASDDomains.PhysicalRealization, ASDDomains.zeroJet, one_smul] using hBase
  have hWeak : CovariantWeakSobolev.WeakCovariantDerivative ad g S.nativeAdjoint.val b A D :=
    W.property.2.1 j
  have hZero (q : P) : read 1 A q = x.val 0 q := hRead 0 q
  have hFirst (q : P) : read 2 D q = x.val ⟨1, Nat.succ_lt_succ hk⟩ q :=
    hRead j.succ q
  refine ⟨A, D, hPhys, hWeak, fun q => ⟨hZero q, hFirst q⟩, ?_⟩
  intro U A' D' hU hWeak' hMatch
  have hBase : ∀ᵐ q ∂μ.restrict U, A' q = A q := by
    filter_upwards [hMatch] with q hq
    have hSame : read 1 A' q = read 1 A q := hq.trans (hZero q).symm
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) A' q =
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) A q at hSame
    rw [unweighted_tensor_readout b g A' q, unweighted_tensor_readout b g A q] at hSame
    exact measured_tensor_readout_injective (V := ASDAdjoint.Fiber E) (p := 1)
      ad g b q hSame
  have hRestricted : WeakOn U A D := by
    refine ⟨hWeak.1, hWeak.2.1, ?_⟩
    intro q i β l test ht hc hs _
    exact hWeak.2.2 q i β l test ht hc hs
  have hDerivative : ∀ᵐ q ∂μ.restrict U, D' q = D q :=
    open_tests_determine_the_native_derivative S hGeom U hU A' A D' D hBase hWeak' hRestricted
  exact hBase.and hDerivative

end KnotHolonomy.ProofExecution20261113.OriginalOpenChartTestsRecoverTheExactFirstNativeConnectionSlotOfThePhysicalCompletion
