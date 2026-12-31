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
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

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
set_option maxHeartbeats 410000000
set_option maxRecDepth 135000

namespace KnotHolonomy.ProofExecution20261113.OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads

universe u

open private actual_smooth_step_is_weak from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private smooth_smul first_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

/-- Restrict the scalar tests to the open set before comparing connection and
Christoffel corrections. The rank may also be zero. -/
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
    let _r := ASDDomains.coefficientDimension
    let T := ASDAdjoint.CovariantTensor E
    let _chart := CovariantWeakSobolev.chartDomain (n := 4) ad (V := ASDAdjoint.Fiber E)
    S.GeometryConditions → ∀ (U : Set P), IsOpen U →
    ∀ (p : ℕ) (a b' : T p) (da db : T (p + 1)),
      (∀ᵐ q ∂μ.restrict U, a q = b' q) →
      CovariantWeakSobolev.WeakCovariantDerivative ad g S.nativeAdjoint.val b a da →
      CovariantWeakSobolev.WeakCovariantDerivative ad g S.nativeAdjoint.val b b' db →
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
  intro μ g ad basis r Tensor O hGeom U hU p a b da db hSame hda hdb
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

  have hLocal (t : P) (β : Fin (p + 1) → Fin 4) (l : Fin r) :
      ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ localDomain t → cf da t β l z = cf db t β l z := by
    let e := extChartAt (𝓡 4) t
    let i := β 0
    let d := Fin.tail β
    have hβ : (Fin.cases i d : Fin (p + 1) → Fin 4) = β := Fin.cons_self_tail β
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
    have hCoeff (γ : Fin p → Fin 4) (k : Fin r) :
        ∀ᵐ z ∂dx, z ∈ C → cf a t γ k z = cf b t γ k z := by
      filter_upwards [hOnC] with z hz hzC
      change basis.repr ((trivializationAt ad V t)
        ⟨e.symm z, a (e.symm z) (fun j => chartFrame t z (γ j))⟩).2 k = _
      exact congrArg (fun Q : TangentSpace (𝓡 4) (e.symm z) [×p]→L[ℝ] V (e.symm z) =>
        basis.repr ((trivializationAt ad V t)
          ⟨e.symm z, Q (fun j => chartFrame t z (γ j))⟩).2 k) (hz hzC)
    let dt := fun z : Model 4 => fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
    have hdt : Function.support dt ⊆ C :=
      (subset_tsupport dt).trans (tsupport_fderiv_apply_subset ℝ _)
    have hts : Function.support test ⊆ C := subset_tsupport test
    let conn (k : Fin r) := CovariantWeakSobolev.connectionCoefficient ad Dref.val basis t i l k
    let christ (s : Fin p) (j : Fin 4) := fun z => CovariantSobolev.christoffel g t z j i (d s)
    have hConn (k : Fin r) : ContinuousOn (conn k) C :=
      (originalActualAdjointChartConnectionCoefficient_smooth S Aref Dref t i l k).continuousOn.mono hs
    have hChrist (s : Fin p) (j : Fin 4) : ContinuousOn (christ s j) C :=
      (ChartLeviCivita.christoffel_smooth g t j i (d s)).continuousOn.mono hCt
    have hTest : MemLp test 2 (dx.restrict C) :=
      PositiveWeakJetLimits.continuousOn_compact_memLp C hC test ht.continuous.continuousOn
    let cPair (u : Tensor p) (k : Fin r) : ℝ :=
      ∫ z, (conn k z * cf u t d k z) * test z
    let gPair (u : Tensor p) (s : Fin p) (j : Fin 4) : ℝ :=
      ∫ z, (christ s j z * cf u t (Function.update d s j) l z) * test z
    have hPair (u : Tensor p) (du : Tensor (p + 1)) (hu :
        CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val basis u du) :
        (∫ z, cf du t β l z * test z) - (∑ k, cPair u k) + (∑ s, ∑ j, gPair u s j) =
          -(∫ z, cf u t d l z * dt z) := by
      have hDu : Integrable (fun z => cf du t β l z * test z) dx :=
        PositiveWeakJetLimits.global_product_integrable_of_compact C _ test
          (hu.2.1 t β l C hC hs) hTest hts
      have hUconn (k : Fin r) : Integrable (fun z => (conn k z * cf u t d k z) * test z) dx :=
        global_product_multiplier_integrable C hC _ _ test (hu.1 t d k C hC hs)
          (hConn k) ht.continuous.continuousOn hts
      have hUchrist (s : Fin p) (j : Fin 4) :
          Integrable (fun z => (christ s j z * cf u t (Function.update d s j) l z) * test z) dx :=
        global_product_multiplier_integrable C hC _ _ test
          (hu.1 t (Function.update d s j) l C hC hs) (hChrist s j) ht.continuous.continuousOn hts
      have hDecomp := PositiveWeakJetLimits.integral_corrected_finite_decompose dx
        (cf du t β l) test (fun k z => conn k z * cf u t d k z)
        (fun s j z => christ s j z * cf u t (Function.update d s j) l z)
        hDu hUconn hUchrist
      have hWeak := hu.2.2 t i d l test ht hc hs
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
        have hAll : ∀ᵐ q ∂μ, ∀ (β : Fin (p + 1) → Fin 4) (l : Fin r), q ∈ e.source →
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
          apply Module.Basis.ext_multilinear (fun _ : Fin (p + 1) => originalActualTangentChartBasis t z hz)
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

theorem the_open_physical_value_in_its_four_true_metric_directions_determines_every_native_jet_on_that_same_set :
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
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    let m := S.order
    let k := m-1
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    let T := ASDAdjoint.CovariantTensor E
    let N := fun p j => ASDDomains.Sobolev E J S.atlas g μ A D p j
    let Phys := fun (a : S.Configuration) (B : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) a B
    let ξCore := ASDDomains.OrbifoldCore E J S.atlas g μ A D 0 m
    let op := fun (q : P) (b : ASDAdjoint.Fiber E q) =>
      (J.unitaryFrame q q (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber E) q)).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) b)
    let v := fun (q : P) i => CovariantSobolev.metricFrame g q i
    S.GeometryConditions → ∀ (U : Set P), IsOpen U →
      (∀ (p n : ℕ) (a b : N p n),
        (∀ᵐ q ∂μ.restrict U, a.val 0 q = b.val 0 q) →
        ∀ j, ∀ᵐ q ∂μ.restrict U, a.val j q = b.val j q) ∧
      (∀ (a b : S.Configuration) (A₁ B₁ : T 1), Phys a A₁ → Phys b B₁ →
        (∀ i, ∀ᵐ q ∂μ.restrict U,
          op q (A₁ q (fun _ => v q i)) = op q (B₁ q (fun _ => v q i))) →
        ∀ j, ∀ᵐ q ∂μ.restrict U, a.val j q = b.val j q) ∧
      ∀ ξ : ξCore, (∀ q ∈ U, ξ.val.val q = 0) →
        ∀ᵐ q ∂μ.restrict U, AdjointFirstCovariantTensor.firstTensor E J g D.val
          ξ.val.val ξ.val.property.1 q = 0 := by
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
  intro μ
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro g m k A D T N Phys ξCore op v hGeom U hU
  let ad := ASDAdjoint.AdjointModel
  let basis := ASDDomains.coefficientBasis
  let read (p : ℕ) (B : T p) :=
    CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) B

  have hSlots (p n : ℕ) (a b : N p n)
      (hBase : ∀ᵐ q ∂μ.restrict U, a.val 0 q = b.val 0 q) :
      ∀ j, ∀ᵐ q ∂μ.restrict U, a.val j q = b.val j q := by
    obtain ⟨X, hX, _, _⟩ :=
      the_same_original_closed_adjoint_jets_are_actual_weak_jets S hGeom p n a
    obtain ⟨Y, hY, _, _⟩ :=
      the_same_original_closed_adjoint_jets_are_actual_weak_jets S hGeom p n b
    have hJets (j : Fin (n + 1)) : ∀ᵐ q ∂μ.restrict U, X.val j q = Y.val j q := by
      induction j using Fin.induction with
      | zero =>
        filter_upwards [hBase] with q hq
        have hSame : read p (X.val 0) q = read p (Y.val 0) q :=
          (hX 0 q).trans (hq.trans (hY 0 q).symm)
        unfold read at hSame
        rw [unweighted_tensor_readout basis g (X.val 0) q,
          unweighted_tensor_readout basis g (Y.val 0) q] at hSame
        exact measured_tensor_readout_injective (V := ASDAdjoint.Fiber E) (p := p)
          ad g basis q hSame
      | succ j ih =>
        exact open_tests_determine_the_native_derivative S hGeom U hU
          (CovariantSobolev.tensorRank p j.val)
          (X.val j.castSucc) (Y.val j.castSucc) (X.val j.succ) (Y.val j.succ)
          ih (X.property.2.1 j) (Y.property.2.1 j)
    intro j
    filter_upwards [hJets j] with q hq
    refine (hX j q).symm.trans (Eq.trans ?_ (hY j q))
    simp only [CovariantWeakSobolev.weightedTensor, hq]

  refine ⟨hSlots, ?_, ?_⟩
  · intro a b A₁ B₁ ha hb hOp
    apply hSlots 1 k a b
    have hTensor : ∀ᵐ q ∂μ.restrict U, A₁ q = B₁ q := by
      filter_upwards [ae_all_iff.mpr hOp] with q hq
      let e := PhysicalTangentMetric.PhysicalTangent.toNative g q
      let frame := (CFCMetricReadout.originalMetricONB g q).toBasis.map e
      have hFrame (j : Fin 4) : frame j = v q j := by
        change e ((CFCMetricReadout.originalMetricONB g q) j) =
          CovariantSobolev.metricFrame g q j
        rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) j,
          e.apply_symm_apply]
      apply ContinuousMultilinearMap.toMultilinearMap_injective
      apply Module.Basis.ext_multilinear (fun _ : Fin 1 => frame)
      intro d
      have hd : (fun i => frame (d i)) = fun _ : Fin 1 => v q (d 0) := by
        funext i
        rw [Subsingleton.elim i 0, hFrame]
      change A₁ q (fun i => frame (d i)) = B₁ q (fun i => frame (d i))
      rw [hd]
      let R := J.unitaryFrame q q (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
        (ASDAdjoint.Fiber E) q)
      have hEnd := R.conjStarAlgEquiv.injective (hq (d 0))
      exact Subtype.ext hEnd
    have ha' : read 1 A₁ =ᵐ[μ] (fun q => a.val 0 q) := by
      simpa only [Phys, ASDDomains.PhysicalRealization, ASDDomains.zeroJet, one_smul,
        read, ad, basis] using ha
    have hb' : read 1 B₁ =ᵐ[μ] (fun q => b.val 0 q) := by
      simpa only [Phys, ASDDomains.PhysicalRealization, ASDDomains.zeroJet, one_smul,
        read, ad, basis] using hb
    filter_upwards [hTensor, ae_restrict_of_ae ha', ae_restrict_of_ae hb'] with q hq hA hB
    refine hA.symm.trans (Eq.trans ?_ hB)
    simp only [read, CovariantWeakSobolev.weightedTensor, hq]
  · intro ξ hξ
    let X : T 0 := ξ.val.val
    have hX : SmoothTensor ad X := ξ.val.property.1
    let Z : T 0 := (0 : ℝ) • X
    have hZ : SmoothTensor ad Z := smooth_smul E J X hX 0
    have hSame : ∀ᵐ q ∂μ.restrict U, X q = Z q := by
      apply (ae_restrict_iff' hU.measurableSet).mpr
      exact Eventually.of_forall fun q hq => by
        exact (show X q = 0 from hξ q hq).trans (zero_smul ℝ (X q)).symm
    have hD := open_tests_determine_the_native_derivative S hGeom U hU 0 X Z
      (AdjointFirstCovariantTensor.firstTensor E J g D.val X hX)
      (AdjointFirstCovariantTensor.firstTensor E J g D.val Z hZ)
      hSame (actual_smooth_step_is_weak S X hX) (actual_smooth_step_is_weak S Z hZ)
    filter_upwards [hD] with q hq
    refine hq.trans ?_
    have hZero := congrFun (first_smul E J g A D X hX 0) q
    exact hZero.trans (zero_smul ℝ
      (AdjointFirstCovariantTensor.firstTensor E J g D.val X hX q))


end KnotHolonomy.ProofExecution20261113.OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads
