import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeRankWeakDerivativeIsUniqueAlmostEverywhere
universe u

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113 CovariantSobolev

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

set_option linter.unusedVariables false
set_option linter.style.haveILetI false in
/-- Almost everywhere equal physical tensors have almost everywhere equal weak
covariant derivatives for the same original native connection. -/
theorem the_same_original_native_tensor_has_a_unique_weak_covariant_derivative_almost_everywhere :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tensor := ASDAdjoint.CovariantTensor E;
  ∀ (p : ℕ) (a b : Tensor p) (da db : Tensor (p + 1)),
    (∀ᵐ q ∂μ, a q = b q) →
    CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis a da →
    CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis b db →
    ∀ᵐ q ∂μ, da q = db q := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientSecondCountable
  intro E J g Aref Dref μ ad hGeom Tensor p a b da db hSame hda hdb
  let Weak (u : Tensor p) (du : Tensor (p + 1)) :=
    CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis u du

  let V := ASDAdjoint.Fiber E
  let basis := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let O := CovariantWeakSobolev.chartDomain (n := 4) ad (V := V)
  let cf {rank : ℕ} (u : Tensor rank) (t : P) (γ : Fin rank → Fin 4) (l : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient ad basis u t γ l

  have hLocal (t : P) (β : Fin (p + 1) → Fin 4) (l : Fin r) :
      ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O t → cf da t β l z = cf db t β l z := by
    let e := extChartAt (𝓡 4) t
    let i := β 0
    let d := Fin.tail β
    have hβ : (Fin.cases i d : Fin (p + 1) → Fin 4) = β := Fin.cons_self_tail β
    have hOpen : IsOpen (O t) := (continuousOn_extChartAt_symm (I := 𝓡 4) t).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 4) t) (trivializationAt ad V t).open_baseSet
    refine originalScalarWeakRead_uniqueOnItsChart (O t) hOpen (cf da t β l) (cf db t β l)
      (hda.2.1 t β l) (hdb.2.1 t β l) ?_
    intro test ht hc hs
    let C := tsupport test
    let dx : Measure (Model 4) := volume
    have hC : IsCompact C := hc
    have hCt : C ⊆ e.target := fun _ hz => (hs hz).1
    have hCompact : ∀ᵐ z ∂dx.restrict C, a (e.symm z) = b (e.symm z) :=
      originalCompactChart_aeFromMetricVolume G g μ hGeom.volume t C hC hCt
        (fun q => a q = b q) hSame
    have hOnC : ∀ᵐ z ∂dx, z ∈ C → a (e.symm z) = b (e.symm z) :=
      (ae_restrict_iff' hC.measurableSet).mp hCompact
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
    have hPair (u : Tensor p) (du : Tensor (p + 1)) (hu : Weak u du) :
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
  have hPatch (n : ℕ) : ∀ᵐ q ∂μ, q ∈ N n → da q = db q := by
    cases hn : CountableChartCover.centers (H := Model 4) (F := ad) (V := V) n with
    | none =>
        exact Eventually.of_forall (fun q hq => by simp [N, CountableChartCover.patches, hn] at hq)
    | some t =>
        let e := extChartAt (𝓡 4) t
        let τ := trivializationAt ad V t
        have hAll : ∀ᵐ q ∂μ, ∀ (β : Fin (p + 1) → Fin 4) (l : Fin r), q ∈ e.source →
            e q ∈ O t → cf da t β l (e q) = cf db t β l (e q) :=
          ae_all_iff.mpr fun β => ae_all_iff.mpr fun l =>
            originalChartLebesgueAE_returnsToMetricVolume S hGeom t _ (hLocal t β l)
        filter_upwards [hAll] with q hq hN
        have hBoth : q ∈ (chartAt (Model 4) t).source ∩ τ.baseSet := by
          simpa only [N, CountableChartCover.patches, hn, CountableChartCover.neighborhood] using hN
        have hSource : q ∈ e.source := by simpa only [e, extChartAt_source] using hBoth.1
        let z := e q
        let y := e.symm z
        have hy : y = q := e.left_inv hSource
        have hz : z ∈ e.target := e.map_source hSource
        have hBase : y ∈ τ.baseSet := hy ▸ hBoth.2
        have hDomain : z ∈ O t := ⟨hz, hBase⟩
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
  filter_upwards [ae_all_iff.mpr hPatch] with q hq
  obtain ⟨n, hn⟩ := CountableChartCover.patches_cover (H := Model 4) (F := ad) (V := V) q
  exact hq n hn

#print axioms the_same_original_native_tensor_has_a_unique_weak_covariant_derivative_almost_everywhere

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeRankWeakDerivativeIsUniqueAlmostEverywhere
