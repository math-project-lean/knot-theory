import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration

universe u

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open CovariantSobolev

open private originalActualTangentChartBasis originalActualTangentChartBasis_value
  originalCompactChart_aeFromMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalActualAdjointChartConnectionCoefficient_smooth
  originalChartLebesgueAE_returnsToMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
open private originalScalarWeakRead_uniqueOnItsChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
open private pointTensorOfReadout pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private global_product_multiplier_integrable from
  KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits

/-- A multiplier supported inside the compact chart compares the same a.e.
scalar read, even when the scalar representatives are arbitrary outside it. -/
private theorem same_pairing_on_support {C : Set (Model 4)} {f h test : Model 4 → ℝ}
    (hEqual : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ C → f z = h z)
    (hSupport : Function.support test ⊆ C) :
    (∫ z, f z * test z) = ∫ z, h z * test z := by
  apply integral_congr_ae
  filter_upwards [hEqual] with z hz
  by_cases hzC : z ∈ C
  · rw [hz hzC]
  · have hzero : test z = 0 := by
      by_contra h
      exact hzC (hSupport h)
    rw [hzero, mul_zero, mul_zero]

private theorem support_mul_test {C : Set (Model 4)} (test k : Model 4 → ℝ)
    (h : Function.support test ⊆ C) :
    Function.support (fun z => k z * test z) ⊆ C := by
  intro z hz
  apply h
  intro hzero
  exact hz (by simp [hzero])

set_option maxHeartbeats 18000000 in
set_option linter.style.haveILetI false in
/-- The same completed physical configuration determines its native first
weak derivative and its actual curvature. -/

theorem the_same_original_weak_curvature_is_determined_by_the_completed_configuration :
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
  let TForm := ASDClosedGraph.TwoForm E;
  let Phys := fun (x : S.Configuration) (a : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1) x a;
  let Weak := fun (a : Tensor 1) (da : Tensor 2) =>
    CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis a da;
  ∀ (x : S.Configuration) (a b : Tensor 1) (da db : Tensor 2) (Fa Fb Ra Rb : TForm),
    Phys x a → Phys x b →
    Weak a da → Weak b db →
    ASDClosedGraph.CurvatureRepresents E Aref Ra → ASDClosedGraph.CurvatureRepresents E Aref Rb →
    ASDClosedGraph.WeakCurvatureIdentity E μ a da Ra Fa →
    ASDClosedGraph.WeakCurvatureIdentity E μ b db Rb Fb →
    ∀ᵐ q ∂μ, a q = b q ∧ da q = db q ∧ Fa q = Fb q := by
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
  intro E J g Aref Dref μ ad hGeom Tensor TForm Phys Weak x a b da db Fa Fb Ra Rb
    ha hb hda hdb hRa hRb hFa hFb

  let V := ASDAdjoint.Fiber E
  let basis := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let O := CovariantWeakSobolev.chartDomain (n := 4) ad (V := V)
  let cf {p : ℕ} (u : Tensor p) (t : P) (γ : Fin p → Fin 4) (l : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient ad basis u t γ l
  have hReadAE :
      CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) a =ᵐ[μ]
        CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) b :=
    Filter.EventuallyEq.trans ha (Filter.EventuallyEq.symm hb)
  have hSame : ∀ᵐ q ∂μ, a q = b q := by
    filter_upwards [hReadAE] with q hq
    have hAB :
        CFCMetricReadout.originalTensorReadout ad g q basis (a q) =
          CFCMetricReadout.originalTensorReadout ad g q basis (b q) :=
      (unweighted_tensor_readout basis g a q).symm.trans
        (hq.trans (unweighted_tensor_readout basis g b q))
    exact (pointTensor_readout E J g q 1 (a q)).symm.trans
      ((congrArg (pointTensorOfReadout E J g q 1) hAB).trans
        (pointTensor_readout E J g q 1 (b q)))

  have hLocal (t : P) (β : Fin 2 → Fin 4) (l : Fin r) :
      ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O t → cf da t β l z = cf db t β l z := by
    let e := extChartAt (𝓡 4) t
    let i := β 0
    let d := Fin.tail β
    have hβ : (Fin.cases i d : Fin 2 → Fin 4) = β := Fin.cons_self_tail β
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
    have hPair (u : Tensor 1) (du : Tensor 2) (hu : Weak u du) :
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
        have hAll : ∀ᵐ q ∂μ, ∀ (β : Fin 2 → Fin 4) (l : Fin r), q ∈ e.source →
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
  have hDSame : ∀ᵐ q ∂μ, da q = db q := by
    filter_upwards [ae_all_iff.mpr hPatch] with q hq
    obtain ⟨n, hn⟩ := CountableChartCover.patches_cover (H := Model 4) (F := ad) (V := V) q
    exact hq n hn

  obtain ⟨R, _, hR, _⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  have hRef : Ra = Rb := (hR Ra hRa).trans (hR Rb hRb).symm
  filter_upwards [hSame, hDSame, hFa, hFb] with q hq hdq hqa hqb
  refine ⟨hq, hdq, ?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  have hLeft := hqa (v 0) (v 1) s
  have hRight := hqb (v 0) (v 1) s
  rw [hq, hdq, hRef] at hLeft
  have h := hLeft.trans hRight.symm
  have hv : ![v 0, v 1] = v := by
    funext j
    fin_cases j <;> rfl
  simpa only [hv, ASDAdjoint.AdjointFiber.toEnd, ASDAdjoint.FrobeniusEnd.toEnd] using h


end KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration
