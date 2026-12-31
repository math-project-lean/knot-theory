import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualReferenceDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalGaugeIdentifiesItsNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.FullContracts20261013.ASDSetup

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open OriginalASDPhysicalSmallGaugeAndCoulombSlice
open private sectorAxis parallelJets from KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
open private originalFiberSmooth smoothOriginalSection_surjective_at from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private smooth_smul orbifold_smul weightedJet_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private originalSmoothGaugeEnd_isItsSmoothCoreTensor originalSmoothAdjointExponentiates_inItsOriginalOrbifoldChart
  originalFullAxisGauge_withFinitePositiveNorms_entersOriginalCore from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private originalOrbifoldZero_tensorGivesSameSection from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeSmoothApproximation
open private adjointToEndTensor smoothTensor_adjoint_iff_end adjoint_end_weightedJet_norm_eq
  smoothEndJetTensor_sub adjoint_end_nativeDerivative_eq from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
open private smooth_end_step_is_weak from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalGaugeIdentifiesItsNativeCore
open private smooth_first_is_native_derivative continuousGauge_ext_map from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

namespace KnotHolonomy.ProofExecution20261113.OriginalSplitCircleEntersItsActualWeightedGaugeStabilizer
universe u

/-- On the actual two summands of the original fiber the same operator
exponential is respectively the phase and its complex conjugate. -/
private theorem expOnBothLines {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (p Z : V →L[ℂ] V) (hp : p.comp p = p)
    (hZ : ∀ s, Z s = Complex.I • ((2 : ℂ) • p s - s))
    (w : ℂ) (hw : ‖w‖ = 1) :
    ∀ s, NormedSpace.exp ((w.arg : ℂ) • Z) s =
      w • p s + star w • (s - p s) := by
  letI : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  let T := (w.arg : ℂ) • Z
  let theta₀ := (w.arg : ℂ) * Complex.I
  have expr : NormedSpace.exp theta₀ = w := by
    rw [← Complex.exp_eq_exp_ℂ]
    simpa only [hw,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I w
  have expr' : NormedSpace.exp (-theta₀) = star w := by
    have hc : -theta₀ = star theta₀ := by simp [theta₀,Complex.star_def]
    rw [hc,← expr,← Complex.exp_eq_exp_ℂ]
    exact Complex.exp_conj theta₀
  have hpow (f : V →L[ℂ] V) (a : ℂ) (ha : ∀ s, T (f s) = a • f s) (s : V) :
      NormedSpace.exp T (f s) = NormedSpace.exp a • f s := by
    have h : SemiconjBy f (algebraMap ℂ (V →L[ℂ] V) a) T := by
      unfold SemiconjBy
      apply ContinuousLinearMap.ext
      intro v
      change f (a • v) = T (f v)
      rw [map_smul,ha]
    have he := h.exp_right
    rw [← NormedSpace.algebraMap_exp_comm] at he
    have H := DFunLike.congr_fun (show f * algebraMap ℂ (V →L[ℂ] V) (NormedSpace.exp a) = NormedSpace.exp T * f from he) s
    change f (NormedSpace.exp a • s) = NormedSpace.exp T (f s) at H
    rw [map_smul] at H
    exact H.symm
  have hpp (s : V) : p (p s) = p s := DFunLike.congr_fun hp s
  intro s
  have h1 := hpow p theta₀ (by
    intro v
    change (w.arg : ℂ) • Z (p v) = _
    rw [hZ,hpp]
    dsimp only [theta₀]
    all_goals module) s
  have h2 := hpow (ContinuousLinearMap.id ℂ V - p) (-theta₀) (by
    intro v
    change (w.arg : ℂ) • Z (v - p v) = -theta₀ • (v - p v)
    rw [hZ,map_sub,hpp]
    dsimp only [theta₀]
    all_goals module) s
  change NormedSpace.exp T (s - p s) = NormedSpace.exp (-theta₀) • (s - p s) at h2
  rw [expr] at h1
  rw [expr'] at h2
  rw [← h1,← h2,← map_add,show p s + (s - p s) = s by abel]

private theorem phaseFormula {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] (w : ℂ) (v s : V) :
    w • v + star w • (s - v) =
      w.re • s + w.im • (Complex.I • ((2 : ℂ) • v - s)) := by
  have hc : (w.re : ℂ) - (w.im : ℂ) * Complex.I = star w := by
    apply Complex.ext <;> simp [Complex.star_def]
  have hr : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
  calc
    _ = ((w.re : ℂ) + (w.im : ℂ) * Complex.I) • v +
          ((w.re : ℂ) - (w.im : ℂ) * Complex.I) • (s - v) := by rw [hr,hc]
    _ = _ := by
      rw [← IsScalarTower.algebraMap_smul ℂ w.re s,← IsScalarTower.algebraMap_smul ℂ w.im (Complex.I • ((2 : ℂ) • v - s))]
      change _ = (w.re : ℂ) • s + (w.im : ℂ) • (Complex.I • ((2 : ℂ) • v - s))
      all_goals module

/-- A parallel zero-order End field contributes no positive rows, without
asking for square integrability of the field itself. -/
private theorem positiveZeroOfParallel {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let g := S.metricData.metric
    let D := S.nativeEnd
    let F := ASDWeightedGauge.EndModel
    ∀ T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) 0,
      (∀ (q : P) (v : TangentSpace (𝓡 4) q), D.val (fun p => T p 0) q v = 0) →
      ∀ j : Fin S.order, CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis
        (fun _ => 1) T (j.val + 1) = 0 := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let D := S.nativeEnd
  let F := ASDWeightedGauge.EndModel
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro T hD
  let m := S.order
  let I0 := fun p => T p 0
  let Field := CovariantSobolev.VectorField (n := 4) (M := P)
  have hHigher (j : ℕ) :
      ∀ (X : Fin (CovariantSobolev.tensorRank 0 (j+1)) → Field) (q : P),
        CovariantSobolev.iteratedCovariantJet F g D.val T (j+1) X q = 0 := by
    induction j with
    | zero =>
      intro X q
      change D.val (fun x => T x (fun i => X i.succ x)) q (X (0 : Fin 1) q) - (∑ i : Fin 0, _) = 0
      have hz : (fun x => T x (fun i => X i.succ x)) = I0 :=
        funext fun x => congrArg (T x) (Subsingleton.elim _ _)
      rw [hz]
      simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
      exact hD q (X (0 : Fin 1) q)
    | succ j ih =>
      intro X q
      let tail := Fin.tail X
      let Y (i : Fin (CovariantSobolev.tensorRank 0 (j+1))) :=
        Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) (X (0 : Fin (CovariantSobolev.tensorRank 0 (j+1)+1))))
      change D.val (fun p => CovariantSobolev.iteratedCovariantJet F g D.val T (j+1) tail p)
          q (X (0 : Fin (CovariantSobolev.tensorRank 0 (j+1)+1)) q) - (∑ i, CovariantSobolev.iteratedCovariantJet F g D.val T (j+1) (Y i) q) = 0
      have h0 : (fun p => CovariantSobolev.iteratedCovariantJet F g D.val T (j+1) tail p) = 0 :=
        funext fun p => ih tail p
      rw [h0,CovariantDerivative.zero]
      simp [ih]
  have hRead (j : Fin m) : CovariantSobolev.weightedJet F g D.val
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T (j.val+1) = 0 := by
    funext q
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient F ASDWeightedGauge.endCoefficientBasis q
      (CovariantSobolev.jetAt F g D.val T (j.val+1) q
        (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 = 0
    unfold CovariantSobolev.jetAt
    rw [hHigher]
    simp [CovariantSobolev.metricFiberCoefficient]
  exact hRead

/-- Read exactly the same core graph through the weak native slots,
including the literal derivative acting on a vector in the physical fiber. -/
private theorem actualWeakFirst {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeEnd
    let m := S.order
    let μ := S.measure
    ∀ c : ASDWeightedGauge.SmoothCore E H S.atlas g μ A D m,
      ∃ W : ASDWeightedGauge.WeakJets E m,
        ASDWeightedGauge.WeakJetRealization E H g μ A D m
          (ASDWeightedGauge.ContinuousGauge.ofSmooth E c.val)
          (ASDWeightedGauge.positiveJetMap E H S.atlas g μ A D m c) W ∧
        ∀ (hm : 0 < m) (q : P) (v : TangentSpace (𝓡 4) q),
          W ⟨1,by omega⟩ q (fun _ => v) =
            D.val (fun p => (c.val.map p).toContinuousLinearMap) q v := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeEnd
  let m := S.order
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  intro c
  let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E c.val)
  let hT := c.property.2.1
  let smooth (j : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT j
  let W : ASDWeightedGauge.WeakJets E m := fun j => smooth j.val
  refine ⟨W,⟨rfl,?_,?_⟩,?_⟩
  · intro j
    change CovariantWeakSobolev.WeakCovariantDerivative ASDWeightedGauge.EndModel g D.val
      ASDWeightedGauge.endCoefficientBasis (smooth j.val)
      (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT (j.val+1))
    rw [EndHigherCovariantJets.smoothEndJetTensor_succ]
    exact smooth_end_step_is_weak E H g A D (smooth j.val)
      (EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D T hT j.val)
  · intro j
    have hi := (c.property.2.2 j).coeFn_toLp
    refine EventuallyEq.trans (Eventually.of_forall ?_) hi.symm
    intro q
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient ASDWeightedGauge.EndModel
      ASDWeightedGauge.endCoefficientBasis q (smooth (j.val+1) q
        (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
      1 * CovariantSobolev.metricFiberCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis q (CovariantSobolev.jetAt ASDWeightedGauge.EndModel
          g D.val T (j.val+1) q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    dsimp only [smooth]
    rw [congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D T hT (j.val+1) q)
      (fun l => CovariantSobolev.metricFrame g q (i.1 l))]
  · intro hm q v
    exact (smooth_first_is_native_derivative S c.val hT).2 q v

/-- The split circle itself is in the original gauge group with its
stronger smooth-core witness, and stabilizes the given original solution. -/
theorem the_original_split_circle_stabilizes_its_same_actual_gauge_class_with_exact_center :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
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
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q basis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let V := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F V a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ m Aref S.nativeEnd
    let Core := ASDWeightedGauge.SmoothCore E S.endGeometry S.atlas g μ Aref.val.val S.nativeEnd m
    let graph := ASDWeightedGauge.coreGraphMap E S.endGeometry S.atlas g μ Aref.val.val S.nativeEnd m
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∃ δ : ℂ → S.Gauge, ∀ w : ℂ, ‖w‖ = 1 →
      (∃ c : Core, (δ w).val = graph c) ∧
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w • (show E.Fiber q from pr q.val s) + star w • (s - (show E.Fiber q from pr q.val s))) ∧
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s) ∧
      inter (δ w) a.val a.val ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad basis Adj Read Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb hWeight a U n L e pr hN hpar b hrep hA
    inter central Core graph J hAct
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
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
  letI : MeasurableSpace P := borel P
  let H := S.endGeometry
  let D := S.nativeEnd
  let A := Aref.val.val
  let F := ASDWeightedGauge.EndModel
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI := originalFiberSmooth E
  obtain ⟨J',hreadJ,hJ,hOrb,hUnit,hFlat,hParallel⟩ :=
    sectorAxis S hGeom hTan hAdj hAb hWeight a U n L e hN hpar b hrep hA
  have hJJ : J' = J := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro d
    rw [show d = 0 from Subsingleton.elim _ _]
    apply Subtype.ext
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
    apply ContinuousLinearMap.ext
    intro v
    exact (hreadJ q v).trans (hAct q v).symm
  subst J'
  obtain ⟨p,X,hread,hproj,hrank,_,_,_,_,_⟩ :=
    OriginalCompatibleSplitHasItsActualReferenceDerivative.the_same_original_compatible_split_has_its_actual_reference_derivative
      S L.toFramedLine e hN
  have hn : Nonempty P := by
    obtain ⟨y⟩ := KnotHolonomy.Family.KnotComplement.complement_nonempty
      (ASDGeometry.endKnot (K := K) false)
    let z : UnitS3 × Completion.PositiveTime := ⟨y.val,⟨2,by change (0 : ℝ) < 2; norm_num⟩⟩
    refine ⟨⟨Completion.innerOpenEnd disk z,?_⟩⟩
    change Completion.innerOpenEnd disk z ∉ Set.range (Completion.surfaceMap disk)
    intro hz
    change z ∈ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hz
    rw [G.innerOpenEnd_surface_preimage] at hz
    exact y.property hz
  obtain ⟨q₀⟩ := hn
  have himage : ∃ v : E.Fiber q₀, p q₀ v ≠ 0 := by
    by_contra! hv
    have hzero : p q₀ = 0 := ContinuousLinearMap.ext hv
    have htr := (hrank q₀).2
    rw [hzero] at htr
    change LinearMap.trace ℂ (E.Fiber q₀) (0 : E.Fiber q₀ →ₗ[ℂ] E.Fiber q₀) = 1 at htr
    rw [map_zero] at htr
    exact zero_ne_one htr
  obtain ⟨v₀,hv₀⟩ := himage
  let B : Set P := {q | q.val ∈ originalCompletionCompactBody disk 3}
  letI := G.ambientT2
  have hBClosed : IsClosed B :=
    (original_completion_compact_body_isCompact disk 3).isClosed.preimage continuous_subtype_val
  have hFlatJet := parallelJets E S.adjoint g A Dref J hJ hBClosed.isOpen_compl hFlat
  have hLp := originalCartan_supportedPositiveSlots_haveOriginalLp S hGeom hAdj hTan J hJ hOrb
    (fun q => (hUnit q).le) (fun q hq k v => hFlatJet k q hq v)
  let V := E.Fiber
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℂ] V q) := fun _ => NormedAlgebra.restrictScalars ℚ ℂ _
  let T (r : ℝ) : ASDAdjoint.CovariantTensor E 0 := r • J
  have hT (r : ℝ) : CovariantSobolev.SmoothTensor ad (T r) := smooth_smul E S.adjoint J hJ r
  have hTO (r : ℝ) : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (T r) :=
    orbifold_smul E S.atlas 0 J hOrb r
  let ξ (r : ℝ) : ASDAdjoint.Section E := fun q => T r q 0
  have hξ (r : ℝ) : ASDAdjoint.SmoothSection E S.adjoint (ξ r) :=
    OriginalASDDataToCoulombQuotient.original_smooth_scalar_tensor_section E S.adjoint (T r) (hT r)
  choose u hu hSec using fun w : ℂ => originalSmoothAdjointExponentiates S (ξ w.arg) (hξ w.arg)
  have huO (w : ℂ) : ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas (u w) := by
    intro s
    exact originalSmoothAdjointExponentiates_inItsOriginalOrbifoldChart E (S.atlas.charts s)
      (ξ w.arg) (u w)
      (originalOrbifoldZero_tensorGivesSameSection E (S.atlas.charts s) (T w.arg) (hTO w.arg s)) (hu w)
  have hsplit (w : ℂ) (hw : ‖w‖ = 1) (q : P) (s : E.Fiber q) :
      (u w).map q s = w • (p q s) + star w • (s - p q s) := by
    let Z := ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
    have hs (y : E.Fiber q) : Z y = Complex.I • ((2 : ℂ) • p q y - y) := by
      rw [hread]
      exact hAct q y
    have he : ASDAdjoint.AdjointFiber.toEnd _ (ξ w.arg q) = (w.arg : ℂ) • Z := by
      apply ContinuousLinearMap.ext
      intro v
      change (w.arg : ℂ) • Z v = (w.arg : ℂ) • Z v
      rfl
    change ((u w).map q).toContinuousLinearMap s = _
    rw [hu w q,he]
    exact expOnBothLines (p q) Z (hproj q).2 hs w hw s
  have hreal (w : ℂ) (hw : ‖w‖ = 1) (q : P) (s : E.Fiber q) :
      (u w).map q s = w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s := by
    rw [hsplit w hw, phaseFormula, hread, hAct]
  let R := fun w : ℂ => ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (u w))
  have hR (w : ℂ) : CovariantSobolev.SmoothTensor F (R w) :=
    originalSmoothGaugeEnd_isItsSmoothCoreTensor S (u w) (hSec w)
  let Z := fun w : ℂ => adjointToEndTensor E (T w.im)
  have hZ (w : ℂ) : CovariantSobolev.SmoothTensor F (Z w) :=
    (smoothTensor_adjoint_iff_end E S.adjoint H (T w.im)).mp (hT w.im)
  let I₀ (w : ℂ) : ASDWeightedGauge.EndSection E := fun q => (R w - Z w) q 0
  have hI₀ (w : ℂ) : ASDWeightedGauge.SmoothEndSection E H (I₀ w) := by
    obtain ⟨h,_⟩ := smoothEndJetTensor_sub S 0 (R w) (Z w) (hR w) (hZ w)
    have hh := (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H (R w - Z w)).mp h
      Set.univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun q => (⟨q,I₀ w q⟩ : TotalSpace F (ASDWeightedGauge.EndFiber E)))
    apply (contMDiffOn_univ.mp hh).congr
    intro q
    exact congrArg (fun z => (⟨q,(R w - Z w) q z⟩ : TotalSpace F (ASDWeightedGauge.EndFiber E))) (Subsingleton.elim _ _)
  have hIact (w : ℂ) (hw : ‖w‖ = 1) (q : P) (s : E.Fiber q) :
      ASDAdjoint.FrobeniusEnd.toEnd _ (I₀ w q) s = w.re • s := by
    change (u w).map q s - algebraMap ℝ ℂ w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s = _
    rw [IsScalarTower.algebraMap_smul, hreal w hw, add_sub_cancel_right]
  have hIP (w : ℂ) (hw : ‖w‖ = 1) (q : P) (v : Tan q) : D.val (I₀ w) q v = 0 := by
    change ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (D.val (I₀ w) q v) = 0
    apply ContinuousLinearMap.ext
    intro s
    obtain ⟨f,hf,hfs⟩ := smoothOriginalSection_surjective_at E q s
    rw [← hfs,D.property.2 (I₀ w) f (hI₀ w) hf q v]
    have hh : (fun t => ASDAdjoint.FrobeniusEnd.toEnd _ (I₀ w t) (f t)) = w.re • f :=
      funext fun t => hIact w hw t (f t)
    have hd := A.isCovariantDerivativeOnUniv.smul_const w.re ((hf q).mdifferentiableAt (by simp))
    rw [hh,hIact w hw,hd]
    exact sub_self _
  have hPhysical (w : ℂ) (hw : ‖w‖ = 1) (q : P) (v : Tan q) :
      D.val (fun t => ((u w).map t).toContinuousLinearMap) q v =
        (w.im • Dref.val (fun t => J t 0) q v).val := by
    let x : ASDWeightedGauge.EndSection E := fun t => (ξ w.im t).val
    have hx : ASDWeightedGauge.SmoothEndSection E H x := by
      have hh := (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H (Z w)).mp (hZ w)
        Set.univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
        (fun q => (⟨q,x q⟩ : TotalSpace F (ASDWeightedGauge.EndFiber E)))
      apply (contMDiffOn_univ.mp hh).congr
      intro q
      exact congrArg (fun z => (⟨q,Z w q z⟩ : TotalSpace F (ASDWeightedGauge.EndFiber E))) (Subsingleton.elim _ _)
    have he : (fun t => (show ASDWeightedGauge.EndFiber E t from ((u w).map t).toContinuousLinearMap)) =
        I₀ w + x := by
      funext t
      change R w t 0 = (R w t 0 - Z w t 0) + Z w t 0
      exact (sub_add_cancel _ _).symm
    have ha := D.val.isCovariantDerivativeOnUniv.add
      ((hI₀ w q).mdifferentiableAt (by simp)) ((hx q).mdifferentiableAt (by simp))
    have h₀ := OriginalASDDataToCoulombQuotient.original_smooth_scalar_tensor_section E S.adjoint J hJ
    have hs := Dref.val.isCovariantDerivativeOnUniv.smul_const w.im
      ((h₀ q).mdifferentiableAt (by simp))
    rw [he,ha,ContinuousLinearMap.add_apply,hIP w hw, zero_add]
    have ht : Dref.val (ξ w.im) q = w.im • Dref.val (fun t => J t 0) q := hs
    refine (adjoint_end_nativeDerivative_eq E S.adjoint H A Dref D (ξ w.im) (hξ w.im) q v).symm.trans ?_
    rw [ht]
    rfl
  have hc (w : ℂ) (hw : ‖w‖ = 1) : ∃ c : Core, c.val = u w := by
    apply originalFullAxisGauge_withFinitePositiveNorms_entersOriginalCore S hTan hEnd
      (u w) (huO w) (hSec w)
    intro j
    obtain ⟨hsub,hj⟩ := smoothEndJetTensor_sub S 0 (R w) (Z w) (hR w) (hZ w)
    have hzero := positiveZeroOfParallel S (R w - Z w) (hIP w hw) j
    have hdiff := sub_eq_zero.mp ((hj (j.val+1)).2.symm.trans hzero)
    dsimp only at hdiff
    let L := CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) (T w.im) (j.val+1)
    have hLpX : MemLp L 2 μ := by
      dsimp only [L,T]
      rw [weightedJet_smul E S.adjoint g A Dref J hJ w.im]
      exact ((hLp.2 j.val).1).const_smul w.im
    have hnorm : (fun q => ‖CovariantSobolev.weightedJet F g D.val
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (R w) (j.val+1) q‖) =
        (fun q => ‖L q‖) := by
      rw [hdiff]
      exact funext fun q =>
        (adjoint_end_weightedJet_norm_eq E S.adjoint H g A Dref D (T w.im) (hT w.im) (j.val+1) q).symm
    rw [hnorm]
    exact hLpX.norm
  choose c hc using hc
  let δ₀ (w : ℂ) (hw : ‖w‖ = 1) : S.Gauge :=
    ⟨graph (c w hw),subset_closure (mem_range_self (c w hw))⟩
  let δ : ℂ → S.Gauge := fun w => if h : ‖w‖ = 1 then δ₀ w h else δ₀ 1 norm_one
  refine ⟨δ,?_⟩
  intro w hw
  have hδ : (δ w).val = graph (c w hw) := by rw [show δ w = δ₀ w hw by exact dif_pos hw]
  have hmap : (δ w).val.1 = ASDWeightedGauge.ContinuousGauge.ofSmooth E (u w) := by
    rw [hδ]
    change ASDWeightedGauge.ContinuousGauge.ofSmooth E (c w hw).val = _
    rw [hc]
  refine ⟨⟨c w hw,hδ⟩,?_,?_,?_,?_⟩
  · intro q s
    rw [hmap]
    exact (hsplit w hw q s).trans (by rw [hread])
  · intro q s
    rw [hmap]
    exact hreal w hw q s
  · obtain ⟨W,hW,hfirst⟩ := actualWeakFirst S (c w hw)
    refine ⟨b,b,W,hrep,hrep,?_,lt_of_lt_of_le (by decide : 0 < 4) hGeom.order_admissible,?_⟩
    · rw [hδ]
      exact hW
    intro hm
    apply Eventually.of_forall
    intro q v s
    have he := hfirst hm q v
    rw [hc, hPhysical w hw] at he
    rw [he,hmap]
    have hParallel' := hParallel q v s
    have hb : b q (fun _ => v) = b q ![v] :=
      congrArg (b q) (funext fun i => by fin_cases i; rfl)
    rw [hb]
    let Bq := ASDAdjoint.AdjointFiber.toEnd _ (b q ![v])
    let Jq := ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
    change algebraMap ℝ ℂ w.im • ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun t => J t 0) q v) s +
      Bq ((u w).map q s) = (u w).map q (Bq s)
    rw [IsScalarTower.algebraMap_smul,hParallel', hreal w hw, hreal w hw]
    change w.im • (Jq (Bq s) - Bq (Jq s)) + Bq (w.re • s + w.im • Jq s) =
      w.re • Bq s + w.im • Jq (Bq s)
    rw [map_add, Bq.map_smul_of_tower w.re, Bq.map_smul_of_tower w.im, smul_sub]
    abel
  · change (δ w).val.1 = ASDWeightedGauge.ContinuousGauge.identity E ∨
        (δ w).val.1 = ASDWeightedGauge.ContinuousGauge.minusIdentity E ↔ _
    rw [hmap]
    have him : (u w).map q₀ (p q₀ v₀) = w • p q₀ v₀ := by
      have he : p q₀ (p q₀ v₀) = p q₀ v₀ := DFunLike.congr_fun (hproj q₀).2 v₀
      rw [hsplit w hw,he,sub_self,smul_zero,add_zero]
    constructor
    · rintro (hp | hm)
      · left
        have he := congrArg (fun g : ASDWeightedGauge.ContinuousGauge E => g.map q₀ (p q₀ v₀)) hp
        change (u w).map q₀ (p q₀ v₀) = p q₀ v₀ at he
        exact smul_left_injective ℂ hv₀ (him.symm.trans (he.trans (one_smul ℂ _).symm))
      · right
        have he := congrArg (fun g : ASDWeightedGauge.ContinuousGauge E => g.map q₀ (p q₀ v₀)) hm
        change (u w).map q₀ (p q₀ v₀) = -p q₀ v₀ at he
        exact smul_left_injective ℂ hv₀ (him.symm.trans (he.trans (neg_one_smul ℂ _).symm))
    · rintro (hp | hm)
      · left
        apply continuousGauge_ext_map
        funext q
        apply ContinuousLinearEquiv.ext
        funext s
        change (u w).map q s = s
        rw [hsplit w hw,hp,star_one,one_smul,one_smul]
        abel
      · right
        apply continuousGauge_ext_map
        funext q
        apply ContinuousLinearEquiv.ext
        funext s
        change (u w).map q s = -s
        rw [hsplit w hw,hm,star_neg,star_one,neg_one_smul,neg_one_smul]
        abel

#print axioms the_original_split_circle_stabilizes_its_same_actual_gauge_class_with_exact_center
end KnotHolonomy.ProofExecution20261113.OriginalSplitCircleEntersItsActualWeightedGaugeStabilizer
