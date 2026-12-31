import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart
import KnotHolonomy.ProofExecution20261113.OriginalFixedCartanDirectionsHaveTheirActualSmoothCore
import KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
import KnotHolonomy.ProofExecution20261113.OriginalCartanVariationHasItsActualAxisExhaustion
import KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualReferenceDerivative
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open Module
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private smooth_test_through original_reference_has_its_curvature from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private originalFiberSmooth smoothOriginalSection_surjective_at from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private coefficient_readout zero_jet_is_coefficient from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private readout_pointTensor pointTensorOfReadout pointTensor_readout from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private smooth_smul_fun first_weight from KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private correctedSmoothSU2 from KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
open private fiberEndCommuting closedRowOfThreeReads from KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
open private axisSquare from KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedCartanKernelHasItsActualWholeCurl
universe u

/-- Whole antisymmetric physical derivative on the completion. The closed
relation uses both Sobolev jet slots and the full curvature difference,
not just the self-dual projection in the closed equation. -/
theorem the_same_actual_completed_cartan_kernel_has_zero_full_curl :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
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
      (Line : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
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
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m)
      (readAh : Ah → ASDAdjoint.CovariantTensor E 1) (incl : Ah → S.Configuration),
    (∀ x, (encAh x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ (encAh x) (readAh x)) →
    (∀ x, ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m (incl x) (b + readAh x)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (L₀ : Ah →L[ℝ] Y),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ b Ah Y L₀ →
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ x : Ah, L₀ x = 0 → (∀ᵐ q ∂μ, Comm (readAh x) q) →
    ∃ i₁ : Fin (m+1), ∃ hi : i₁.val = 1,
      ∀ᵐ q ∂μ, ∃ (α : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Tan q) (Adj q))
        (β : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (Adj q)),
        CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q basis α =
          (WithLp.ofLp x.val (0 : Fin (m+1))) q ∧
        CFCMetricReadout.originalTensorReadout (p := 2) (V := Adj) ad g q basis β =
          cast (congrArg (fun j : ℕ => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j) hi) ((WithLp.ofLp x.val i₁) q) ∧
        let R := fun X Z : Tan q =>
          mvfderiv (𝓡 4) φ q X • α ![Z] + φ q • β ![X,Z] +
            originalAdjointCommutator (E.Fiber q) (b q ![X]) (φ q • α ![Z])
        ∀ X Z : Tan q, R X Z - R Z X = 0 := by
  classical
  intro K disk ν omega S hν hGeom G P μ E g m φ Dref Aref ad basis Adj Read Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb hWeight a U n Line e pr hN hpar b hrep hA
    inter central jAxis hAct Ah hX encAh readAh incl hEnc hReal hIncl Y L₀ hr Comm x hx hxComm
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
  letI := originalFiberSmooth E
  let J := S.adjoint
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref.val.val Dref 1 m
  let jt := ASDDomains.jetMap E J S.atlas g μ Aref.val.val Dref 1 m
  let phys := fun (t : Core) => (fun q => φ q • t.val.val q : ASDAdjoint.CovariantTensor E 1)
  obtain ⟨δ,ρ,_,_,_,hfixed,happrox⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalFixedCartanDirectionsHaveTheirActualSmoothCore.the_same_actual_split_circle_has_a_dense_fixed_cartan_core
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U n Line e hN hpar b hrep hA
      jAxis hAct Ah hX encAh readAh incl hEnc hReal hIncl
  obtain ⟨t,y,hlimY,hseq⟩ := happrox x ((hfixed x).mpr hxComm)
  have hy (i : ℕ) : (y i).val = jt (t i) := (hseq i).1
  have hc (i : ℕ) (q : P) : Comm (phys (t i)) q := (hseq i).2.2.2.2.2 q
  have hlim : Tendsto (fun i => L₀ (y i)) atTop (𝓝 0) := by
    rw [← hx]
    exact (L₀.continuous.tendsto x).comp hlimY
  -- The original rank and the original split action, no non-scalar hypothesis.
  obtain ⟨_,_,_,_,hrank,_,_,_,_,_⟩ :=
    OriginalCompatibleSplitHasItsActualReferenceDerivative.the_same_original_compatible_split_has_its_actual_reference_derivative
      S Line.toFramedLine e hN
  let Z := fun q : P => ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (jAxis q 0)
  have hZ (q : P) : ∀ s, Z q (Z q s) = -s := by
    refine axisSquare (fun s : E.Fiber q => show E.Fiber q from pr q.val s) ?_
      (ASDAdjoint.AdjointFiber.toEnd _ (jAxis q 0)) (hAct q)
    intro s
    simp only [pr,ContinuousLinearEquiv.symm_apply_apply]
  have hJ (q : P) : Module.finrank ℂ (E.Fiber q) = 2 ∧
      ¬ ∃ d : ℂ, ∀ w : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (jAxis q 0) w = d • w := by
    refine ⟨(hrank q).1,?_⟩
    rintro ⟨d,hd⟩
    let M := (ASDAdjoint.AdjointFiber.toEnd _ (jAxis q 0)).toLinearMap
    have hz : LinearMap.trace ℂ (E.Fiber q) M = 0 := (jAxis q 0).property.2
    have hM : M = d • LinearMap.id := by
      apply LinearMap.ext
      intro w
      exact hd w
    rw [hM,map_smul,LinearMap.trace_id,(hrank q).1] at hz
    have hd0 : d = 0 := by
      simp only [smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_right (by norm_num)
    have hzero (w : E.Fiber q) : Z q w = 0 := (hd w).trans (by rw [hd0,zero_smul])
    have hbot : (LinearMap.id : E.Fiber q →ₗ[ℂ] E.Fiber q) = 0 := by
      apply LinearMap.ext
      intro w
      exact neg_eq_zero.mp ((hZ q w).symm.trans (hzero _))
    have ht := congrArg (LinearMap.trace ℂ (E.Fiber q)) hbot
    rw [LinearMap.trace_id, map_zero,(hrank q).1] at ht
    norm_num at ht
  obtain ⟨C₀,hC₀⟩ := original_reference_has_its_curvature E U
  have hpert (i : ℕ) : ∃ C : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E U.val.val (phys (t i))) C := by
    obtain ⟨A,hA'⟩ := correctedSmoothSU2 E J U (phys (t i)) (hseq i).2.2.1
    obtain ⟨C,hC⟩ := original_reference_has_its_curvature E A
    rw [hA'] at hC
    exact ⟨C,hC⟩
  choose C₁ hC₁ using hpert
  -- Original B3090 independent proof lines 127-147, rederived on this very sequence.
  let f := fun i => readOriginalFullCurvature S (C₁ i - C₀)
  have h (i : ℕ) := @KnotHolonomy.ProofExecution20261113.OriginalCartanVariationHasItsActualAxisExhaustion.the_same_actual_cartan_variation_has_its_complete_axis_curl_estimate
    K disk ν omega S hν hGeom hTan hWeight a U b hrep hA jAxis hJ Ah Y L₀ hr
    (t i) (y i) (hy i) (hc i) C₀ (C₁ i) hC₀ (hC₁ i)
  have hm (i : ℕ) : MemLp (f i) 2 μ := (h i).2.2 hAdj
  let D := fun i => (hm i).toLp (f i)
  have he (i : ℕ) : D i =ᵐ[μ] f i := (hm i).coeFn_toLp
  have hD : Tendsto D atTop (𝓝 0) := by
    have hb (i : ℕ) : ‖D i‖ ^ 2 ≤ 8 * ‖L₀ (y i)‖ ^ 2 := by
      have heq : ‖D i‖ ^ 2 = (∫ q, ‖f i q‖ ^ 2 ∂μ) := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [he i] with q hq
        rw [real_inner_self_eq_norm_sq,hq]
      exact heq.le.trans (h i).2.1
    have ht : Tendsto (fun i => ‖D i‖ ^ 2) atTop (𝓝 0) := by
      have he' : Tendsto (fun i => 8 * ‖L₀ (y i)‖ ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (8:ℝ))).mul (hlim.norm.pow 2))
      exact squeeze_zero (fun i => sq_nonneg _) hb he'
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

  -- Pointwise finite-dimensional three-read graph, on the whole two-form.
  let Tensor := ASDAdjoint.CovariantTensor E
  let V := ASDAdjoint.Fiber E
  let Val (p : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
  have hm : 4 ≤ m := hGeom.order_admissible
  have hφsm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hWeight.1.1
  let firstRef (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) : Tensor (p+1) :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q
  let readLin (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := V) (p := p) ad g q basis
  let coeff {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) T
  have coeff_eq {p : ℕ} (T : Tensor p) (q : P) : coeff T q = readLin p q (T q) :=
    coefficient_readout E J g T q
  have jet_zero {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0 q = coeff T q :=
    zero_jet_is_coefficient E J g Dref.val T q
  let XT := ASDLinearization.SourceSpace μ m
  let j₁ : Fin (m+1) := ⟨1, by omega⟩
  let in₀ : XT →L[ℝ] Lp (Val 1) 2 μ := PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (m+1))
  let in₁ : XT →L[ℝ] Lp (Val 2) 2 μ := PiLp.proj (𝕜 := ℝ) 2 _ j₁
  have j1_read (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 1 q =
        coeff (firstRef p T hT) q := by
    apply PiLp.ext
    intro a
    simp only [coeff,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    let v := fun i : Fin (p+1) => CovariantSobolev.metricFrame g q (a.1 i)
    have he := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val T hT q) v
    change CovariantSobolev.metricFiberCoefficient ad basis q
      (CovariantSobolev.jetAt ad g Dref.val T 1 q v) a.2 =
      CovariantSobolev.metricFiberCoefficient ad basis q (firstRef p T hT q v) a.2
    rw [← he] <;> rfl

  let row (q : P) (X Z : Tan q) : (Val 1 × Val 2) →ₗ[ℝ] V q := by
    let A := originalAdjointCommutatorLinear (E.Fiber q) (b q ![X])
    let B : V q →ₗ[ℝ] V q :=
      { toFun := fun x => A x
        map_add' := fun x y => map_add A x y
        map_smul' := fun r x => map_smul A r x }
    let f : (Val 1 × Val 2) →ₗ[ℝ] V q :=
      { toFun := fun z => pointTensorOfReadout E J g q 1 z.1 ![Z]
        map_add' := fun x y => congrArg
          (fun z : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Tan q) (V q) => z ![Z])
          (map_add (pointTensorOfReadout E J g q 1) x.1 y.1)
        map_smul' := fun c x => congrArg
          (fun z : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Tan q) (V q) => z ![Z])
          (map_smul (pointTensorOfReadout E J g q 1) c x.1) }
    let d : (Val 1 × Val 2) →ₗ[ℝ] V q :=
      { toFun := fun z => pointTensorOfReadout E J g q 2 z.2 ![X,Z]
        map_add' := fun x y => congrArg
          (fun z : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (V q) => z ![X,Z])
          (map_add (pointTensorOfReadout E J g q 2) x.2 y.2)
        map_smul' := fun c x => congrArg
          (fun z : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (V q) => z ![X,Z])
          (map_smul (pointTensorOfReadout E J g q 2) c x.2) }
    exact mvfderiv (𝓡 4) φ q X • f + φ q • d + B.comp (φ q • f)
  have row_smooth (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T)
      (q : P) (X Z : Tan q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _
        (row q X Z (coeff T q,coeff (firstRef 1 T hT) q)) s =
      ASDLinearization.covariantAction E J g Aref Dref b (fun p => φ p • T p) q X Z s := by
    let xy : Fin 2 → Tan q := ![X,Z]
    have ht : (fun l : Fin 1 => xy l.succ) = ![Z] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hwgt := first_weight S φ hφsm T hT q xy
    have hval := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g
      Dref.val (fun p => φ p • T p) (smooth_smul_fun E J φ hφsm T hT) q) xy
    rw [ht] at hwgt
    have hread {p : ℕ} (z : Tensor p) :
        pointTensorOfReadout E J g q p (coeff z q) = z q :=
      (congrArg (pointTensorOfReadout E J g q p) (coeff_eq z q)).trans (pointTensor_readout E J g q p _)
    let ev := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    change ev (mvfderiv (𝓡 4) φ q X • pointTensorOfReadout E J g q 1 (coeff T q) ![Z] +
        φ q • pointTensorOfReadout E J g q 2 (coeff (firstRef 1 T hT) q) xy +
        originalAdjointCommutator (E.Fiber q) (b q ![X])
          (φ q • pointTensorOfReadout E J g q 1 (coeff T q) ![Z])) s =
      ev (CovariantSobolev.jetAt ad g Dref.val (fun p => φ p • T p) 1 q xy) s +
        ev (b q ![X]) (ev (φ q • T q ![Z]) s) - ev (φ q • T q ![Z]) (ev (b q ![X]) s)
    rw [hread T,hread (firstRef 1 T hT),← hval,hwgt,map_add,ContinuousLinearMap.add_apply]
    exact (add_sub_assoc _ _ _).symm
  let Gq (q : P) : Submodule ℝ ((Val 1 × Val 2) × Val 2) := by
    let apply₂ (X Z : Tan q) : Val 2 →ₗ[ℝ] V q :=
      { toFun := fun z => pointTensorOfReadout E J g q 2 z ![X,Z]
        map_add' := fun z w => congrArg
          (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (V q) => f ![X,Z])
          (map_add (pointTensorOfReadout E J g q 2) z w)
        map_smul' := fun r z => congrArg
          (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (V q) => f ![X,Z])
          (map_smul (pointTensorOfReadout E J g q 2) r z) }
    refine { carrier := {z | ∀ X Z : Tan q, apply₂ X Z z.2 =
                 row q X Z z.1 - row q Z X z.1}
             add_mem' := ?_
             zero_mem' := ?_
             smul_mem' := ?_ }
    · intro z w hz hw X Z
      change apply₂ X Z (z.2 + w.2) = row q X Z (z.1 + w.1) - row q Z X (z.1 + w.1)
      rw [map_add,map_add,map_add,hz X Z,hw X Z]
      abel
    · intro X Z
      change apply₂ X Z 0 = row q X Z 0 - row q Z X 0
      rw [map_zero,map_zero,map_zero,sub_zero]
    · intro c z hz X Z
      change apply₂ X Z (c • z.2) = row q X Z (c • z.1) - row q Z X (c • z.1)
      rw [map_smul,map_smul,map_smul,hz X Z,smul_sub]
  -- Only smooth Cartan cores enter the local calculation. Adapted from
  -- B3076:367-390,411-529 (local hstep),545-565; no new smoothness of b.
  have smooth_graph (t : Core) (y : Ah) (hy : y.val = jt t) (hc : ∀ q, Comm (phys t) q)
      (Cᵣ : ASDClosedGraph.TwoForm E)
      (hcorrect : ASDClosedGraph.CurvatureRepresents E
        (ASDAdjoint.addToConnection E U.val.val (phys t)) Cᵣ) :
      ∀ᵐ q ∂μ, ((in₀ y.val q,in₁ y.val q),readOriginalFullCurvature S (Cᵣ - C₀) q) ∈ Gq q := by
    let r : ℝ := 1
    let T := t.val.val
    have ht : CovariantSobolev.SmoothTensor ad T := t.val.property.1
    have hj₀ : ∀ᵐ q ∂μ, in₀ y.val q =
        CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0 q := by
      rw [hy]
      exact (t.val.property.2 (0 : Fin (m+1))).coeFn_toLp
    have hj₁ : ∀ᵐ q ∂μ, in₁ y.val q =
        CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 1 q := by
      rw [hy]
      exact (t.val.property.2 j₁).coeFn_toLp
    let v := phys t
    have hv : CovariantSobolev.SmoothTensor ad v := smooth_smul_fun E J φ hφsm T ht
    let V' := r • v
    have hv' : CovariantSobolev.SmoothTensor ad V' :=
      smooth_smul_fun E J (fun _ => r) contMDiff_const v hv
    have hbr (q : P) (X Z : Tan q) (s : E.Fiber q) :
        ASDAdjoint.AdjointFiber.toEnd _ (v q ![X])
            (ASDAdjoint.AdjointFiber.toEnd _ (v q ![Z]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (v q ![Z])
            (ASDAdjoint.AdjointFiber.toEnd _ (v q ![X]) s) := by
      let toE := fun u : V q => (ASDAdjoint.AdjointFiber.toEnd _ u).toLinearMap
      have he := fiberEndCommuting (hJ q).1 (toE (jAxis q 0)) (toE (v q ![X]))
        (toE (v q ![Z])) (hJ q).2 (LinearMap.ext (hc q X)) (LinearMap.ext (hc q Z))
      exact DFunLike.congr_fun he s
    have hCᵣ : ASDClosedGraph.CurvatureRepresents E
        (ASDAdjoint.addToConnection E U.val.val V') Cᵣ := by
      simpa only [V',r,one_smul] using hcorrect
    obtain ⟨Fref,hR,_,hCartan⟩ :=
      the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
    have hstep (X Z : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
        (hX : ASDConfiguration.SmoothVectorField X) (hZ : ASDConfiguration.SmoothVectorField Z)
        (hs : ASDAdjoint.SmoothOriginalSection E s) (q : P) :
        let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
        R (Cᵣ q ![X q,Z q]) (s q) - R (C₀ q ![X q,Z q]) (s q) =
          r • (ASDLinearization.covariantAction E J g Aref Dref b v q (X q) (Z q) (s q) -
            ASDLinearization.covariantAction E J g Aref Dref b v q (Z q) (X q) (s q)) := by
      intro R
      let VF := ASDConfiguration.VectorField (G := G)
      let W (D : VF) : ASDAdjoint.OriginalSection E :=
        fun p => ASDAdjoint.AdjointFiber.toEnd _ (V' p (fun _ => D p)) (s p)
      let H (A : ASDConfiguration.SmoothSU2Connection E) (D : VF) : ASDAdjoint.OriginalSection E :=
        fun p => A.val.val s p (D p)
      have hW (D : VF) (hD : ASDConfiguration.SmoothVectorField D) :
          ASDAdjoint.SmoothOriginalSection E (W D) := by
        have hf := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J V' hv' univ isOpen_univ
          (fun _ => D) (fun _ => hD.contMDiffOn)
        rw [contMDiffOn_univ] at hf
        have hT : ASDAdjoint.SmoothSection E J (fun p => V' p (fun _ => D p)) := fun p => hf p
        have h := J.inclusion_smooth.comp hT
        intro p
        exact (h p).clm_bundle_apply (hs p)
      have hH (A : ASDConfiguration.SmoothSU2Connection E) (D : VF)
          (hD : ASDConfiguration.SmoothVectorField D) : ASDAdjoint.SmoothOriginalSection E (H A D) := by
        have h := A.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
        intro p
        exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hD p)
      let T' (D : VF) := V' q (fun _ => D q)
      let M (D : VF) := b q (fun _ => D q)
      let inc (A : ASDConfiguration.SmoothSU2Connection E) (D Q : VF) :=
        A.val.val (W D) q (Q q) + R (T' Q) (H A D q) + R (T' Q) (W D q)
      have hOuter (A : ASDConfiguration.SmoothSU2Connection E) (D Q : VF)
          (hD : ASDConfiguration.SmoothVectorField D) :
          ASDAdjoint.addToConnection E A.val.val V'
            (fun p => ASDAdjoint.addToConnection E A.val.val V' s p (D p)) q (Q q) =
          A.val.val (H A D) q (Q q) + inc A D Q := by
        have hIn : (fun p => ASDAdjoint.addToConnection E A.val.val V' s p (D p)) =
            H A D + W D := funext fun p => ASDAdjoint.addToConnection_apply E A.val.val V' s p (D p)
        rw [hIn,ASDAdjoint.addToConnection_apply,
          A.val.val.isCovariantDerivativeOnUniv.add (((hH A D hD) q).mdifferentiableAt (by simp))
            (((hW D hD) q).mdifferentiableAt (by simp)) (mem_univ q)]
        change A.val.val (H A D) q (Q q) + A.val.val (W D) q (Q q) +
          R (T' Q) (H A D q + W D q) = _
        unfold inc
        rw [map_add]
        abel
      have hInc (A : ASDConfiguration.SmoothSU2Connection E) :
          ASDClosedGraph.nativeCurvatureAction E (ASDAdjoint.addToConnection E A.val.val V') X Z s q -
            ASDClosedGraph.nativeCurvatureAction E A.val.val X Z s q =
          inc A Z X - inc A X Z - R (V' q (fun _ => _root_.VectorField.mlieBracket (𝓡 4) X Z q)) (s q) := by
        unfold ASDClosedGraph.nativeCurvatureAction
        rw [hOuter A Z X hZ,hOuter A X Z hX,ASDAdjoint.addToConnection_apply]
        change (A.val.val (H A Z) q (X q) + inc A Z X) -
          (A.val.val (H A X) q (Z q) + inc A X Z) -
          (A.val.val s q (_root_.VectorField.mlieBracket (𝓡 4) X Z q) +
            R (V' q (fun _ => _root_.VectorField.mlieBracket (𝓡 4) X Z q)) (s q)) -
          (A.val.val (H A Z) q (X q) - A.val.val (H A X) q (Z q) -
            A.val.val s q (_root_.VectorField.mlieBracket (𝓡 4) X Z q)) = _
        abel
      have hdiff (D Q : VF) : inc U D Q = inc Aref D Q +
          R (M Q) (R (T' D) (s q)) + R (T' Q) (R (M D) (s q)) := by
        have e : H U D q = H Aref D q + R (M D) (s q) := by
          unfold H
          rw [hA,ASDAdjoint.addToConnection_apply]
          rfl
        unfold inc
        rw [e,map_add,hA,ASDAdjoint.addToConnection_apply]
        change Aref.val.val (W D) q (Q q) + R (M Q) (R (T' D) (s q)) +
          (R (T' Q) (H Aref D q) + R (T' Q) (R (M D) (s q))) +
          R (T' Q) (W D q) = _
        abel
      have hinc := hInc U
      rw [hCᵣ X Z s hX hZ hs,hC₀ X Z s hX hZ hs,hdiff,hdiff] at hinc
      have hinc' := hInc Aref
      rw [hCartan V' hv' X Z s hX hZ hs,hR X Z s hX hZ hs] at hinc'
      let Dv (i j : Tan q) := CovariantSobolev.jetAt ad g Dref.val v 1 q ![i,j]
      have hscale (i j : Tan q) :
          CovariantSobolev.jetAt ad g Dref.val V' 1 q ![i,j] = r • Dv i j := by
        have hD := first_weight S (fun _ => r) contMDiff_const v hv q ![i,j]
        rw [mvfderiv_const,ContinuousLinearMap.zero_apply,zero_smul,zero_add] at hD
        exact (congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val V' hv' q) ![i,j]).symm.trans
          (hD.trans (congrArg (fun z => r • z)
            (congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val v hv q) ![i,j])))
      have he (l : Tan q) : (![l] : Fin 1 → Tan q) = fun _ => l := by
        funext i; fin_cases i; rfl
      let A := v q ![X q]
      let B := v q ![Z q]
      have hTX : T' X = r • A := by change (r • v q) (fun _ => X q) = _; rw [← he]; rfl
      have hTZ : T' Z = r • B := by change (r • v q) (fun _ => Z q) = _; rw [← he]; rfl
      have cross : R A (R B (s q)) = R B (R A (s q)) := hbr q _ _ _
      let JF := R (Fref q ![X q,Z q]) (s q)
      let last := R (V' q (fun _ => _root_.VectorField.mlieBracket (𝓡 4) X Z q)) (s q)
      change JF + R (CovariantSobolev.jetAt ad g Dref.val V' 1 q ![X q,Z q] -
          CovariantSobolev.jetAt ad g Dref.val V' 1 q ![Z q,X q]) (s q) +
          R (V' q ![X q]) (R (V' q ![Z q]) (s q)) -
          R (V' q ![Z q]) (R (V' q ![X q]) (s q)) - JF =
          inc Aref Z X - inc Aref X Z - last at hinc'
      rw [hscale,hscale,he (X q),he (Z q)] at hinc'
      change JF + R (r • Dv (X q) (Z q) - r • Dv (Z q) (X q)) (s q) +
          R (T' X) (R (T' Z) (s q)) - R (T' Z) (R (T' X) (s q)) - JF =
          inc Aref Z X - inc Aref X Z - last at hinc'
      have hc0 : R (Cᵣ q ![X q,Z q]) (s q) - R (C₀ q ![X q,Z q]) (s q) =
          (inc Aref Z X + R (M X) (R (T' Z) (s q)) + R (T' X) (R (M Z) (s q))) -
          (inc Aref X Z + R (M Z) (R (T' X) (s q)) + R (T' Z) (R (M X) (s q))) - last := hinc
      have hmX : b q ![X q] = M X := by rw [he]
      have hmZ : b q ![Z q] = M Z := by rw [he]
      change _ = r • ((R (Dv (X q) (Z q)) (s q) + R (b q ![X q]) (R B (s q)) -
          R B (R (b q ![X q]) (s q))) - (R (Dv (Z q) (X q)) (s q) +
          R (b q ![Z q]) (R A (s q)) - R A (R (b q ![Z q]) (s q))))
      rw [hmX,hmZ,hc0]
      simp only [hTX,hTZ,map_smul,map_sub,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply,cross,smul_add,smul_sub] at hinc' ⊢
      calc
        _ = (inc Aref Z X - inc Aref X Z - last) +
            (r • R (M X) (R B (s q)) - r • R B (R (M X) (s q))) -
            (r • R (M Z) (R A (s q)) - r • R A (R (M Z) (s q))) := by abel
        _ = _ := by rw [← hinc']; abel
    filter_upwards [hj₀,hj₁] with q hq₀ hq₁
    rw [hq₀,hq₁,jet_zero,j1_read 1 T ht]
    intro X Z
    let F := Cᵣ - C₀
    have hread :
        pointTensorOfReadout E J g q 2 (readOriginalFullCurvature S F q) =
          (F q).toContinuousMultilinearMap := by
      let T₂ : Tensor 2 := fun p => (F p).toContinuousMultilinearMap
      exact (congrArg (pointTensorOfReadout E J g q 2)
        (coeff_eq T₂ q)).trans (pointTensor_readout E J g q 2 (T₂ q))
    change pointTensorOfReadout E J g q 2 (readOriginalFullCurvature S F q) ![X,Z] =
      row q X Z (coeff T q,coeff (firstRef 1 T ht) q) -
        row q Z X (coeff T q,coeff (firstRef 1 T ht) q)
    rw [hread]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    obtain ⟨X',hX',hXq⟩ := smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q X
    obtain ⟨Z',hZ',hZq⟩ := smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q Z
    obtain ⟨σ,hσ,hσq⟩ := smoothOriginalSection_surjective_at E q s
    have hh := hstep X' Z' σ hX' hZ' hσ q
    let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    change R (Cᵣ q ![X' q,Z' q]) (σ q) - R (C₀ q ![X' q,Z' q]) (σ q) =
      r • (ASDLinearization.covariantAction E J g Aref Dref b v q (X' q) (Z' q) (σ q) -
        ASDLinearization.covariantAction E J g Aref Dref b v q (Z' q) (X' q) (σ q)) at hh
    rw [hXq,hZq,hσq] at hh
    change R (Cᵣ q ![X,Z] - C₀ q ![X,Z]) s =
      R (row q X Z (coeff T q,coeff (firstRef 1 T ht) q) -
        row q Z X (coeff T q,coeff (firstRef 1 T ht) q)) s
    rw [map_sub,map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply]
    exact hh.trans ((one_smul ℝ _).trans
      (congrArg₂ (· - ·) (row_smooth T ht q X Z s) (row_smooth T ht q Z X s)).symm)
  have hj : Tendsto (fun i => (y i).val) atTop (𝓝 x.val) :=
    (continuous_subtype_val.tendsto x).comp hlimY
  have h0 : Tendsto (fun i => in₀ (y i).val) atTop (𝓝 (in₀ x.val)) :=
    (in₀.continuous.tendsto x.val).comp hj
  have h1 : Tendsto (fun i => in₁ (y i).val) atTop (𝓝 (in₁ x.val)) :=
    (in₁.continuous.tendsto x.val).comp hj
  have hall := closedRowOfThreeReads h0 h1 hD Gq (by
    intro i
    filter_upwards [he i,smooth_graph (t i) (y i) (hy i) (hc i) (C₁ i) (hC₁ i)] with q hq hgraph
    rw [hq]
    exact hgraph)
  refine ⟨j₁,rfl,?_⟩
  filter_upwards [hall,Lp.coeFn_zero ActualReadVector 2 μ] with q hg hz
  let z := (in₀ x.val q,in₁ x.val q)
  refine ⟨pointTensorOfReadout E J g q 1 z.1,pointTensorOfReadout E J g q 2 z.2,
    readout_pointTensor E J g q 1 z.1,readout_pointTensor E J g q 2 z.2,?_⟩
  intro R X Z
  have ht := hg X Z
  change pointTensorOfReadout E J g q 2 ((0 : Lp ActualReadVector 2 μ) q) ![X,Z] =
    row q X Z z - row q Z X z at ht
  rw [hz] at ht
  change pointTensorOfReadout E J g q 2 0 ![X,Z] = _ at ht
  rw [map_zero] at ht
  exact ht.symm

end KnotHolonomy.ProofExecution20261113.OriginalCompletedCartanKernelHasItsActualWholeCurl
