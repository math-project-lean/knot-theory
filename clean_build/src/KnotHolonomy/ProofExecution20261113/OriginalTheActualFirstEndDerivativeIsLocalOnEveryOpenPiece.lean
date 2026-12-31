import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFirstEndDerivativeIsLocalOnEveryOpenPiece

universe u

open KnotHolonomy.Dots.Development.GaugeGeometry
open private originalScalarWeakRead_uniqueOnItsChart from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
open private originalActualTangentChartBasis originalActualTangentChartBasis_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalChartLebesgueAE_returnsToMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
open private weakNativePairingRhs weakDecomposePairingRhs from
  KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits
theorem the_actual_first_end_derivative_is_local_on_every_open_piece :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let := G.ambientCharts;
  let := G.ambientManifold;
  let := S.adjoint.fiberBundle;
  let := S.adjoint.vectorBundle;
  let := S.adjoint.smoothBundle;
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : MeasurableSpace P := borel P;
  let E := S.bundle;
  let g := S.metricData.metric;
  let μ := S.measure;
  let H := S.endGeometry;
  let := H.fiberBundle;
  let := H.vectorBundle;
  let := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V);
  let Weak := fun (p : ℕ) (a : Tensor p) (b : Tensor (p+1)) =>
     CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val
      ASDWeightedGauge.endCoefficientBasis a b;
  S.GeometryConditions →
  ∀ (W : Set P), IsOpen W →
    ∀ (A B : Tensor 0) (U V₁ : Tensor 1),
      Weak 0 A U → Weak 0 B V₁ → (∀ q ∈ W, A q = B q) →
      ∀ᵐ q ∂μ, q ∈ W → U q = V₁ q := by
  classical
  intro K disk ν omega S G P
    _charts _manifold _adjFiber _adjVector _adjSmooth
    _norm _inner _real _tower _dim _complete _adjNorm _adjInner _adjReal _meas
  let := G.ambientSecondCountable
  let : BorelSpace P := ⟨rfl⟩
  intro E g μ H
    _endFiber _endVector _endSmooth
    F V Tensor Weak hGeom region hOpen
  let Aref := S.reference.val.val
  let D := S.nativeEnd
  let b := ASDWeightedGauge.endCoefficientBasis
  let r := ASDWeightedGauge.endCoefficientDimension
  let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
  let cf {p : ℕ} (a : Tensor p) (q : P) (β : Fin p → Fin 4) (l : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient F b a q β l
  let Q (a : P) := O a ∩ (extChartAt (𝓡 4) a).symm ⁻¹' region
  have hSub (a : P) : Q a ⊆ O a := inter_subset_left
  have hQ (a : P) : IsOpen (Q a) := by
    have hTarget : O a ⊆ (extChartAt (𝓡 4) a).target := fun _ hz => hz.1
    exact ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hTarget).isOpen_inter_preimage
      (EndTensorChartWeakGreen.chartDomain_isOpen E H a) hOpen
  let readEq (a : P) {p : ℕ} (U W : Tensor p) :=
    ∀ (β : Fin p → Fin 4) (l : Fin r), ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ Q a → cf U a β l z = cf W a β l z
  have step {p : ℕ} (a : P) (A B : Tensor p) (U W : Tensor (p+1))
      (hA : Weak p A U) (hB : Weak p B W) (hAB : readEq a A B) :
      readEq a U W := by
    intro β l
    let i := β 0
    let d := Fin.tail β
    have hβ : (Fin.cases i d : Fin (p+1) → Fin 4) = β := Fin.cons_self_tail β
    refine originalScalarWeakRead_uniqueOnItsChart (Q a)
      (hQ a) (cf U a β l) (cf W a β l)
      (fun C hC hCQ => hA.2.1 a β l C hC (hCQ.trans (hSub a)))
      (fun C hC hCQ => hB.2.1 a β l C hC (hCQ.trans (hSub a))) ?_
    intro test ht hc hs
    have hsO : tsupport test ⊆ O a := hs.trans (hSub a)
    have eqPair (δ : Fin p → Fin 4) (c : Fin r) (k : Model 4 → ℝ)
        (hk : Function.support k ⊆ Q a) :
        (∫ z, cf A a δ c z * k z) = ∫ z, cf B a δ c z * k z := by
      apply integral_congr_ae
      filter_upwards [hAB δ c] with z hz
      by_cases hzO : z ∈ Q a
      · rw [hz hzO]
      · have hkz : k z = 0 := by
          by_contra h
          exact hzO (hk h)
        rw [hkz, mul_zero, mul_zero]
    let deriv := fun z : Model 4 =>
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
    have hd : Function.support deriv ⊆ Q a := by
      intro z hz
      apply hs
      apply support_fderiv_subset ℝ
      intro h
      exact hz (by simp [deriv,h])
    let cn (c : Fin r) (z : Model 4) :=
      CovariantWeakSobolev.connectionCoefficient F D.val b a i l c z
    let ch (s : Fin p) (j : Fin 4) (z : Model 4) :=
      CovariantSobolev.christoffel g a z j i (d s)
    have testSupport (k : Model 4 → ℝ) :
        Function.support (fun z => k z * test z) ⊆ Q a := by
      intro z hz
      apply hs
      apply subset_closure
      intro hz0
      exact hz (by simp [hz0])
    have hConn : (∑ c : Fin r, ∫ z, cf A a d c z * (cn c z * test z)) =
        ∑ c : Fin r, ∫ z, cf B a d c z * (cn c z * test z) := by
      apply Finset.sum_congr rfl
      exact fun c _ => eqPair d c _ (testSupport (cn c))
    have hChrist : (∑ s : Fin p, ∑ j : Fin 4,
        ∫ z, cf A a (Function.update d s j) l z * (ch s j z * test z)) =
        ∑ s : Fin p, ∑ j : Fin 4,
          ∫ z, cf B a (Function.update d s j) l z * (ch s j z * test z) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      exact fun j _ => eqPair (Function.update d s j) l _ (testSupport (ch s j))
    have pairA := (PositiveWeakJetLimits.weakPartial_integral_decompose E H g Aref D
      A U hA.1 hA.2.1 a i d l test ht hc hsO).symm.trans (hA.2.2 a i d l test ht hc hsO)
    have pairB := (PositiveWeakJetLimits.weakPartial_integral_decompose E H g Aref D
      B W hB.1 hB.2.1 a i d l test ht hc hsO).symm.trans (hB.2.2 a i d l test ht hc hsO)
    change (∫ z, cf U a (Fin.cases i d) l z * test z) -
        (∑ c : Fin r, ∫ z, cf A a d c z * (cn c z * test z)) +
        (∑ s : Fin p, ∑ j : Fin 4, ∫ z, cf A a (Function.update d s j) l z * (ch s j z * test z)) =
        -(∫ z, cf A a d l z * deriv z) at pairA
    change (∫ z, cf W a (Fin.cases i d) l z * test z) -
        (∑ c : Fin r, ∫ z, cf B a d c z * (cn c z * test z)) +
        (∑ s : Fin p, ∑ j : Fin 4, ∫ z, cf B a (Function.update d s j) l z * (ch s j z * test z)) =
        -(∫ z, cf B a d l z * deriv z) at pairB
    rw [hβ,hConn,hChrist,eqPair d l deriv hd] at pairA
    rw [hβ] at pairB
    exact sub_left_inj.mp (add_right_cancel (pairA.trans pairB.symm))
  have readsDetermine {p : ℕ} (U W : Tensor p) (h : ∀ a : P, readEq a U W) :
      ∀ᵐ q ∂μ, q ∈ region → U q = W q := by
    let N := CountableChartCover.patches (H := Model 4) (F := F) (V := V)
    have hPatch (n : ℕ) : ∀ᵐ q ∂μ, q ∈ N n → q ∈ region → U q = W q := by
      cases hn : CountableChartCover.centers (H := Model 4) (F := F) (V := V) n with
      | none => exact Eventually.of_forall (fun q hq => by simp [N,CountableChartCover.patches,hn] at hq)
      | some a =>
        let e := extChartAt (𝓡 4) a
        let f := trivializationAt F V a
        have hAll : ∀ᵐ q ∂μ, ∀ (β : Fin p → Fin 4) (l : Fin r), q ∈ e.source →
            e q ∈ Q a → cf U a β l (e q) = cf W a β l (e q) :=
          ae_all_iff.mpr fun β => ae_all_iff.mpr fun l =>
            originalChartLebesgueAE_returnsToMetricVolume S hGeom a _ (h a β l)
        filter_upwards [hAll] with q hq hN hRegion
        have hBoth : q ∈ (chartAt (Model 4) a).source ∩ f.baseSet := by
          simpa only [N,CountableChartCover.patches,hn,CountableChartCover.neighborhood] using hN
        have hS : q ∈ e.source := by simpa only [e,extChartAt_source] using hBoth.1
        let z := e q
        let y := e.symm z
        have hy : y = q := e.left_inv hS
        have hz : z ∈ e.target := e.map_source hS
        have hBase : y ∈ f.baseSet := hy ▸ hBoth.2
        have hyRegion : y ∈ region := hy.symm ▸ hRegion
        have hDomain : z ∈ Q a := ⟨⟨hz,hBase⟩,hyRegion⟩
        have hEq : U y = W y := by
          apply ContinuousMultilinearMap.toMultilinearMap_injective
          apply Module.Basis.ext_multilinear (fun _ : Fin p => originalActualTangentChartBasis a z hz)
          intro β
          simp only [originalActualTangentChartBasis_value]
          let L := f.continuousLinearEquivAt ℝ y hBase
          apply L.injective
          apply b.repr.injective
          ext l
          have e₁ := hq β l hS hDomain
          change b.repr (f ⟨y,U y (fun j => chartFrame a z (β j))⟩).2 l =
            b.repr (f ⟨y,W y (fun j => chartFrame a z (β j))⟩).2 l at e₁
          rw [← f.continuousLinearMapAt_apply_of_mem ℝ hBase,
            ← f.continuousLinearMapAt_apply_of_mem ℝ hBase] at e₁
          have hL : (L : V y →L[ℝ] F) = f.continuousLinearMapAt ℝ y :=
            f.coe_continuousLinearEquivAt_eq' (R := ℝ) hBase
          change b.repr (L (U y (fun j => chartFrame a z (β j)))) l =
            b.repr (L (W y (fun j => chartFrame a z (β j)))) l
          have hAt (k : V y) : L k = f.continuousLinearMapAt ℝ y k :=
            congrArg (fun A : V y →L[ℝ] F => A k) hL
          rw [hAt,hAt]
          exact e₁
        rwa [hy] at hEq
    filter_upwards [ae_all_iff.mpr hPatch] with q hq
    obtain ⟨n,hn⟩ := CountableChartCover.patches_cover (H := Model 4) (F := F) (V := V) q
    exact hq n hn
  intro A B U V₁ hA hB hAB
  apply readsDetermine U V₁
  intro a
  apply step a A B U V₁ hA hB
  intro β l
  refine Eventually.of_forall fun z hz => ?_
  have hAt := hAB ((extChartAt (𝓡 4) a).symm z) hz.2
  dsimp only [cf, CovariantWeakSobolev.tensorCoefficient]
  rw [hAt]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let := G.ambientCharts;
  let := G.ambientManifold;
  let := S.adjoint.fiberBundle;
  let := S.adjoint.vectorBundle;
  let := S.adjoint.smoothBundle;
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let : MeasurableSpace P := borel P;
  let E := S.bundle;
  let g := S.metricData.metric;
  let μ := S.measure;
  let H := S.endGeometry;
  let := H.fiberBundle;
  let := H.vectorBundle;
  let := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V);
  let Weak := fun (p : ℕ) (a : Tensor p) (b : Tensor (p+1)) =>
     CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val
      ASDWeightedGauge.endCoefficientBasis a b;
  S.GeometryConditions →
  ∀ (W : Set P), IsOpen W →
    ∀ (A B : Tensor 0) (U V₁ : Tensor 1),
      Weak 0 A U → Weak 0 B V₁ → (∀ q ∈ W, A q = B q) →
      ∀ᵐ q ∂μ, q ∈ W → U q = V₁ q := the_actual_first_end_derivative_is_local_on_every_open_piece.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFirstEndDerivativeIsLocalOnEveryOpenPiece
