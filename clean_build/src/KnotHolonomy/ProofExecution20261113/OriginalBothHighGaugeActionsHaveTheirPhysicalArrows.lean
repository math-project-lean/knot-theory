import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOnBothEndsUsesItsSameActualHighInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeOrderedExponential
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualBothScalarGaugeBorel158
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)
namespace KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
universe u v

local instance (priority := high) actualBothEndOperatorTopology158
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] :
    IsTopologicalRing ((A × ℝ) →L[ℝ] (A × ℝ)) := inferInstance

open private actualGaugeMap actualWeakJets actualWeakJetRealization originalOperatorExponential_conj from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private affineGenerator affineGenerator_apply affineExponential affineExponential_smooth originalIntertwinesOfPhysicalFirstJet from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private physicalProductExponent physicalProductExponent_zero physicalProductExponent_one physicalProductExponent_two from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeOrderedExponential
open private originalFiniteSlotReads_haveOneCommonBound originalOperatorExp_fderiv_conjugates originalEndExpRealD from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeMeasuredAdmission
open private originalGauge_isAdmittedFromItsSamePhysicalApproximation originalAdmittedGaugeFirst_hasItsLiteralWeakExponentialChain from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeSmoothApproximation
open private originalGaugeIntertwining_extendsItsActualMetricDirections originalWeakGaugeModel_intertwinesFromItsSameRead from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations
open private smooth_scalar_totalSpace pointTensorOfReadout originalTensorReadout_bijective readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private scalarWord directionMap from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
open private smooth_native_first_and_codiff gradientIndex orderRankShift selectCoefficients CoeffIndex maps_core_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
open private smooth_add smooth_smul orbifold_add orbifold_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private first_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private both_weight_oneform from
  KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
open private profile_smoothOn_cover from
  KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest

private theorem actual_all_affine_coulomb_graph_of_dense_core
    {Ah X : Type*} [NormedAddCommGroup Ah] [NormedSpace ℝ Ah] [CompleteSpace Ah]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Type*} {Cfg : Type*} [TopologicalSpace Cfg]
    (core : U → X) (hc : DenseRange core)
    (eq : Cfg → Cfg → Prop) (hClosed : IsClosed {q : Cfg × Cfg | eq q.1 q.2})
    (incl : Ah → Cfg) (hi : Continuous incl)
    (B : (X × ℝ) →L[ℝ] Ah →L[ℝ] Ah) (d : (X × ℝ) →L[ℝ] Ah)
    (H : (X × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)))
    (hH : ∀ z p, H z p = (B z p.1 - p.2 • d z, 0))
    (h : ∀ (u : U) (c : ℝ) (a : Ah), eq (incl a)
      (incl (affineExponential B d (a,(core u,c))))) :
    ∀ (a : Ah) (z : X × ℝ), eq (incl a) (incl ((NormedSpace.exp (H z) (a,1)).1)) := by
  have he : H = affineGenerator B d := by
    apply ContinuousLinearMap.ext
    intro z
    apply ContinuousLinearMap.ext
    intro p
    rw [hH, affineGenerator_apply]
  rw [he]
  rintro a ⟨x,c⟩
  let q := fun y : X => (incl a, incl (affineExponential B d (a,(y,c))))
  have hq : Continuous q :=
    continuous_const.prodMk (hi.comp ((affineExponential_smooth B d).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
  apply closure_minimal _ (hClosed.preimage hq) (hc x)
  rintro y ⟨u,rfl⟩
  exact h u c a

private theorem commonGaugeSlotBoundOfSmoothReads
    {P D R : Type*} [MeasurableSpace P] {μ : Measure P} [Fintype D] [NormedAddCommGroup R]
    (s : ℕ) (read : List D → P → R)
    (hTop : ∀ v : List D, v.length + 4 ≤ s + 1 → MemLp (read v) ∞ μ)
    (h4 : ∀ v : List D, 0 < v.length → v.length ≤ s → MemLp (read v) 4 μ)
    (h2 : ∀ v : List D, 0 < v.length → v.length ≤ s → MemLp (read v) 2 μ) :
    ∃ M ≥ (0 : ℝ), ∀ (v : List D) (e : ℕ), e ≤ 2 → (e = 0 → v.length+4 ≤ s+1) →
      (0 < e → 0 < v.length ∧ v.length+1 ≤ s+1) →
      ∃ x : ℕ → Lp R (physicalProductExponent e) μ, CauchySeq x ∧
        (∀ n, ‖x n‖ ≤ M) ∧ ∀ n, (fun q => x n q) =ᵐ[μ] read v := by
  refine originalFiniteSlotReads_haveOneCommonBound s (fun v _ => read v) ?_
  intro v e he h₀ hp
  have h : MemLp (read v) (physicalProductExponent e) μ := by
    have hc : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · rw [physicalProductExponent_zero]
      exact hTop v (h₀ rfl)
    · rw [physicalProductExponent_one]
      exact h4 v (hp (by decide)).1 (Nat.le_of_succ_le_succ (hp (by decide)).2)
    · rw [physicalProductExponent_two]
      exact h2 v (hp (by decide)).1 (Nat.le_of_succ_le_succ (hp (by decide)).2)
  exact ⟨fun _ => h.toLp (read v),tendsto_const_nhds.cauchySeq,fun _ => h.coeFn_toLp⟩

private theorem actual_realized_affine_exponential_in_each_metric_direction
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := S.bundle;
  let V := E.Fiber;
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let D := S.nativeAdjoint;
  let T := ASDAdjoint.CovariantTensor E;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0;
  ∀ (aRef : T 1) (Ah Xh : Type v) [NormedAddCommGroup Ah] [NormedSpace ℝ Ah] [CompleteSpace Ah]
    [NormedAddCommGroup Xh] [NormedSpace ℝ Xh],
    ∀ (R₀ : Ah →L[ℝ] Lp Z 2 μ) (readAh : Ah → T 1)
      (bracket : Xh →L[ℝ] Ah →L[ℝ] Ah) (dA : Xh →L[ℝ] Ah)
      (ξ : Xh) (X : T 0) (dref : T 1) (UA : ASDWeightedGauge.ContinuousGauge E)
      (first : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) 1),
    (∀ x, (fun q => R₀ x q) =ᵐ[μ] CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1) (readAh x)) →
    (∀ a, ∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
      readAh (bracket ξ a) q (fun _ => w) =
        originalAdjointCommutator (V q) (X q 0) (readAh a q (fun _ => w))) →
    (∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
      let a0 := ASDAdjoint.AdjointFiber.toEnd _ (aRef q (fun _ => w));
      let x := ASDAdjoint.AdjointFiber.toEnd _ (X q 0);
      ASDAdjoint.AdjointFiber.toEnd _ (readAh (dA ξ) q (fun _ => w)) =
        ASDAdjoint.AdjointFiber.toEnd _ (dref q (fun _ => w)) + (a0*x-x*a0)) →
    (∀ q, (UA.map q).toContinuousLinearMap =
      NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))) →
    (∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
      ASDAdjoint.FrobeniusEnd.toEnd _ (first q (fun _ => w)) =
        originalEndExpRealD (ASDAdjoint.AdjointFiber.toEnd _ (X q 0))
          (ASDAdjoint.AdjointFiber.toEnd _ (dref q (fun _ => w)))) →
    ∀ (a : Ah) (i : Fin 4),
      let v (q : P) := CovariantSobolev.metricFrame g q i;
      ∀ᵐ q ∂μ,
        ASDAdjoint.FrobeniusEnd.toEnd (V q) (first q (fun _ => v q)) +
          ASDAdjoint.AdjointFiber.toEnd (V q)
            ((aRef + readAh (affineExponential bracket dA (a,ξ))) q (fun _ => v q)) *
              (UA.map q).toContinuousLinearMap =
        (UA.map q).toContinuousLinearMap *
          ASDAdjoint.AdjointFiber.toEnd (V q) ((aRef + readAh a) q (fun _ => v q)) := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let V := E.Fiber
  letI : ∀ q : P, NormedAddCommGroup (V q) := fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (V q) := fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (V q) := fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (V q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (V q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let T := ASDAdjoint.CovariantTensor E
  intro aRef Ah Xh _ _ _ _ _ R₀ readAh bracket dA ξ X dref UA first hR₀ hBracket hdref hExp hChain a i
  letI : ∀ q : P, NormedAlgebra ℚ (V q →L[ℂ] V q) := fun _ =>
    NormedAlgebra.restrictScalars ℚ ℂ _
  let b := affineExponential bracket dA (a,ξ)
  let R := SU2Model →L[ℂ] SU2Model
  letI : NormedAlgebra ℝ R := NormedAlgebra.restrictScalars ℝ ℂ R
  let F := ASDAdjoint.AdjointModel
  let frame (q : P) := J.unitaryFrame q q (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber E) q)
  let C (q : P) := (frame q).conjStarAlgEquiv
  let v (q : P) := CovariantSobolev.metricFrame g q i
  let op (q : P) := ASDAdjoint.AdjointFiber.toEnd (V q)
  let gg (q : P) := (UA.map q).toContinuousLinearMap
  let Fg (q : P) := ASDAdjoint.FrobeniusEnd.toEnd (V q) (first q (fun _ => v q))
  let xx (q : P) : R := C q (op q (X q 0))
  let k (q : P) : R := C q (op q (dref q (fun _ => v q)))
  let z (q : P) : R := C q (op q (aRef q (fun _ => v q)))
  let o (q : P) : R := C q (gg q)
  let o' (q : P) : R := C q (Fg q)
  let d := fun _ : Fin 1 => i
  let r := ASDDomains.coefficientDimension
  let basis := ASDDomains.coefficientBasis
  let fmt (x : Ah) := CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) (readAh x)
  let slot := originalCFCCoefficientSlot r 1 d
  let inc := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let recover := (originalModelCFCCoefficientEquiv r basis).symm
  let Cop := inc.comp (recover.toContinuousLinearMap.comp slot)
  let read := (Cop.compLpL 2 μ).comp R₀
  have hR (x : Ah) : ∀ᵐ q ∂μ, read x q = C q (op q (readAh x q (fun _ => v q))) := by
    filter_upwards [Cop.coeFn_compLpL (R₀ x),hR₀ x] with q h1 h2
    change ((Cop.compLpL 2 μ) (R₀ x)) q = _
    rw [h1, h2]
    let a := readAh x q (fun i => CovariantSobolev.metricFrame g q (d i))
    let I := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) F q basis
    have hSlot : slot (fmt x q) = I a := by
      apply PiLp.ext
      intro i
      simp only [slot,originalCFCCoefficientSlot,fmt,CovariantWeakSobolev.weightedTensor,one_mul]
      rfl
    have hI := original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r basis q a
    change inc (recover (slot (fmt x q))) = _
    rw [hSlot,hI]
    change inc (recover ((originalModelCFCCoefficientEquiv r basis)
      (CovariantSobolev.fiberCoordinates F (V := ASDAdjoint.Fiber E) q a))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact J.frame_conjugation q q (mem_baseSet_trivializationAt F (ASDAdjoint.Fiber E) q) a
  have hB (a : Ah) : ∀ᵐ q ∂μ, read (bracket ξ a) q = xx q * read a q - read a q * xx q := by
    filter_upwards [hR (bracket ξ a),hR a,hBracket a] with q hb hx hbr
    rw [hb,hx,hbr (v q)]
    change C q (op q (X q 0) * op q (readAh a q (fun _ => v q)) -
      op q (readAh a q (fun _ => v q)) * op q (X q 0)) = _
    simp only [map_sub,map_mul,xx]
  have hD : ∀ᵐ q ∂μ, read (dA ξ) q = k q + (z q*xx q-xx q*z q) := by
    filter_upwards [hR (dA ξ),hdref] with q hq hd
    rw [hq]
    change C q (ASDAdjoint.AdjointFiber.toEnd (V q) (readAh (dA ξ) q (fun _ => v q))) = _
    rw [hd (v q)]
    simp only [map_add,map_sub,map_mul,k,z,xx,op] <;> rfl
  have hG : ∀ᵐ q ∂μ, o q = NormedSpace.exp (xx q) := Eventually.of_forall fun q => by
    change C q (gg q) = _
    rw [show gg q = NormedSpace.exp (op q (X q 0)) from hExp q]
    exact originalOperatorExponential_conj (frame q).toContinuousLinearEquiv _
  have hG' : ∀ᵐ q ∂μ, o' q =
      fderiv ℝ (NormedSpace.exp : R → R) (xx q) (k q) := by
    filter_upwards [hChain] with q hd
    change C q (Fg q) = _
    rw [show Fg q = originalEndExpRealD (op q (X q 0)) (op q (dref q (fun _ => v q))) from hd (v q)]
    exact originalOperatorExp_fderiv_conjugates (frame q).toContinuousLinearEquiv _ _
  have he : ∀ᵐ q ∂μ, o' q + (z q + read (affineExponential bracket dA (a,ξ)) q) * o q =
      o q * (z q + read a q) := by
    refine originalWeakGaugeModel_intertwinesFromItsSameRead (P := P) (A := Ah) (R := R) (μ := μ) (X := Xh)
      bracket dA ξ a read xx k z o o' ?_ ?_ ?_ ?_
    · exact hB
    · exact hD
    · exact hG
    · exact hG'
  filter_upwards [he,hR a,hR b] with q hEq hA hB
  apply (C q).injective
  change C q (Fg q + op q ((aRef+readAh b) q (fun _ => v q)) * gg q) =
    C q (gg q * op q ((aRef+readAh a) q (fun _ => v q)))
  have hAdd (y : Ah) : op q ((aRef+readAh y) q (fun _ => v q)) =
      op q (aRef q (fun _ => v q)) + op q (readAh y q (fun _ => v q)) := by
    letI : NormedSpace ℝ (V q) := NormedSpace.complexToReal
    exact (ASDAdjoint.AdjointFiber.endInclusion (V q)).map_add _ _
  simp only [hAdd,map_add,map_mul]
  change o' q + (z q + read b q) * o q = o q * (z q + read a q) at hEq
  rw [hA,hB] at hEq
  exact hEq

private theorem actual_smooth_exponential_of_reference_gradient :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  P →
  Measured S →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let H := S.endGeometry;
    letI := H.fiberBundle;
    letI := H.vectorBundle;
    letI := H.smoothBundle;
    ∀ (ξ : Tensor 0) (hs : SmoothTensor ad ξ), ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 ξ →
      MemLp (weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) ξ 0) ∞ μ →
      let first : Tensor 1 := fun p => AdjointFirstCovariantTensor.firstTensor E J g Dref.val ξ hs p;
      ∀ y : X 1 S.order, Phys 1 S.order y first →
      ∃ (u : S.Gauge) (jets : actualWeakJets S),
        actualWeakJetRealization S (actualGaugeMap S u) u.val.2 jets ∧
        (∀ q, ((actualGaugeMap S u).map q).toContinuousLinearMap =
          NormedSpace.exp (ASDAdjoint.AdjointFiber.toEnd _ (ξ q 0))) ∧
        ∀ (hm : 0 < S.order), ∀ᵐ q : P ∂μ, ∀ v : Tan q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (jets ⟨1,by omega⟩ q (fun _ => v)) =
            originalEndExpRealD (ASDAdjoint.AdjointFiber.toEnd _ (ξ q 0))
              (ASDAdjoint.AdjointFiber.toEnd _ (first q (fun _ => v))) := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref μ ad Tan TanMap AdjMap hGeom q₀ hM Tensor Jet Native Core coreJet X hX enc Phys H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro ξ hs ho h0 first y hy
  let s := S.order
  have hs4 : 4 ≤ s := hGeom.order_admissible
  let d := ASDDomains.coefficientDimension
  let basis := ASDDomains.coefficientBasis
  let Z (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := d) p j
  let W {p : ℕ} (a : Tensor p) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) a j
  have coreRead (p k : ℕ) (a : Core p k) (j : Fin (k+1)) :
      (fun q => coreJet p k a j q) =ᵐ[μ] W a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp

  let inCore (p k : ℕ) (a : Core p k) : X p k :=
    ⟨coreJet p k a, by
      have hh : coreJet p k a ∈ Native p k := subset_closure (mem_range_self a)
      rwa [← hX p k] at hh⟩
  let proj (p k : ℕ) (j : Fin (k+1)) : X p k →L[ℝ] Lp (Z p j.val) 2 μ :=
    (PiLp.proj 2 (fun i : Fin (k+1) => Lp (Z p i.val) 2 μ) j).domRestrict (X p k)
  have hFirst := (smooth_native_first_and_codiff S hGeom).1 0 ξ hs
  have strip (i : ℕ) (r : ℝ≥0∞) (hi : MemLp (W first i) r μ) :
      MemLp (W ξ (i+1)) r μ := by
    let idx (a : CoeffIndex d 0 (i+1)) : CoeffIndex d 1 i :=
      ((fun z => a.1 (Fin.cast (orderRankShift 0 i).symm z)),a.2)
    have hidx (a : CoeffIndex d 0 (i+1)) : gradientIndex d 0 i (idx a) = a := by
      refine Prod.ext ?_ rfl
      funext z
      exact congrArg a.1 (Fin.ext rfl)
    let rev : CoeffIndex d 0 (i+1) ↪ CoeffIndex d 1 i :=
      ⟨idx,fun a b h => (hidx a).symm.trans ((congrArg (gradientIndex d 0 i) h).trans (hidx b))⟩
    have hr : (fun q => selectCoefficients rev (W first i q)) = W ξ (i+1) := by
      funext q
      apply PiLp.ext
      intro a
      change W first i q (idx a) = W ξ (i+1) q a
      exact (hFirst.2.2 i q (idx a)).trans (congrArg (fun z => W ξ (i+1) q z) (hidx a))
    rw [← hr]
    exact (selectCoefficients rev).comp_memLp' hi
  obtain ⟨f,hf,_⟩ :=
    OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore.the_same_smooth_physical_realization_identifies_the_actual_native_core
      S hGeom 1 s (enc 1 s y) first hFirst.1 (hFirst.2.1 ho) hy
  have hcore (i : ℕ) (hi : i ≤ s) :
      (fun q => proj 1 s ⟨i, by omega⟩ (inCore 1 s f) q) =ᵐ[μ] W first i := by
    have h := coreRead 1 s f ⟨i,by omega⟩
    rw [hf] at h
    exact h
  have hTop (n : ℕ) (hn : n + 4 ≤ s + 1) : MemLp (W ξ n) ∞ μ := by
    cases n with
    | zero => exact h0
    | succ i =>
      obtain ⟨_,_,bound⟩ :=
        OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
          S hGeom q₀ 1 i
      obtain ⟨I,_,hI⟩ := bound s (by omega) (X 1 s) (hX 1 s)
      have hread : (fun q => I (inCore 1 s f) q) =ᵐ[μ] W first i :=
        (hI (inCore 1 s f)).trans (hcore i (by omega))
      exact strip i ∞ ((memLp_congr_ae hread).mp (Lp.memLp _))
  have h4 (i : ℕ) (hi : i+1 ≤ s) : MemLp (W ξ (i+1)) 4 μ := by
    obtain ⟨C,hC,hB⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hGeom 1 i
    let ix : Fin (s+1) := ⟨i,by omega⟩
    have hProj (x : X 1 s) : eLpNorm (proj 1 s ix x) 4 μ ≤ C * ENNReal.ofReal ‖x‖ :=
      hB s hi (enc 1 s x)
    obtain ⟨L,hL,_⟩ := original_L2_clm_with_global_L4_bound_has_same_value_L4_clm
      μ (proj 1 s ix) C hC hProj
    exact strip i 4 ((memLp_congr_ae ((hL (inCore 1 s f)).trans (hcore i (by omega)))).mp (Lp.memLp _))
  have h2 (i : ℕ) (hi : i+1 ≤ s) : MemLp (W ξ (i+1)) 2 μ :=
    strip i 2 ((memLp_congr_ae (hcore i (by omega))).mp (Lp.memLp _))
  let F := ad
  let V := ASDAdjoint.Fiber E
  let b := basis
  let r := d
  let R := SU2Model →L[ℂ] SU2Model
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry (V := V) F q b
  let B := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let recovery := (originalModelCFCCoefficientEquiv r b).symm
  let Q : EuclideanSpace ℝ (Fin r) →L[ℝ] R := B.comp recovery.toContinuousLinearMap
  have hRead (q : P) (a : V q) : Q (CF q a) = ASDAdjoint.conjugateInFrame E q
      (J.unitaryFrame q q (mem_baseSet_trivializationAt F V q)) a := by
    let native := CovariantSobolev.fiberCoordinates F (V := V) q
    have hc := original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q a
    change B (recovery (CF q a)) = _
    rw [hc]
    change B (recovery ((originalModelCFCCoefficientEquiv r b) (native a))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact J.frame_conjugation q q (mem_baseSet_trivializationAt F V q) a
  let read (v : List (Fin 4)) (q : P) : R :=
    ASDAdjoint.conjugateInFrame E q
      (J.unitaryFrame q q (mem_baseSet_trivializationAt F V q))
      (jetAt F g Dref.val ξ v.length q (directionMap (metricFrame g q) (scalarWord v.get)))
  have convertSlot (l : List (Fin 4)) (r₀ : ℝ≥0∞) (h : MemLp (W ξ l.length) r₀ μ) :
      MemLp (read l) r₀ μ := by
    let j := l.length
    let args (q : P) := directionMap (metricFrame g q) (scalarWord l.get)
    let slot := originalCFCCoefficientSlot r (tensorRank 0 j) (scalarWord l.get)
    have he : (fun q => Q (slot (W ξ j q))) = read l := by
      funext q
      have hh : slot (W ξ j q) = CF q (jetAt F g Dref.val ξ j q (args q)) := by
        apply PiLp.ext
        intro i
        simp only [slot,originalCFCCoefficientSlot,W,weightedJet,one_mul]
        rfl
      rw [hh, hRead]
    rw [← he]
    exact Q.comp_memLp' (slot.comp_memLp' h)
  have cw := commonGaugeSlotBoundOfSmoothReads (μ := μ) s read
    (fun v hv => convertSlot v ∞ (hTop v.length hv))
    (fun v hv ht => convertSlot v 4 (by rw [← Nat.sub_add_cancel hv]; exact h4 _ (by omega)))
    (fun v hv ht => convertSlot v 2 (by rw [← Nat.sub_add_cancel hv]; exact h2 _ (by omega)))
  obtain ⟨B₀,hB₀,hcommon⟩ := cw
  obtain ⟨u,v,hu,hv,ht⟩ := originalGauge_isAdmittedFromItsSamePhysicalApproximation S
    (fun a => (hM.1 a).2.2.2) hM.2 hs4 (fun _ => ξ) ξ (fun _ => hs) (fun _ => ho)
    (smooth_scalar_totalSpace E J ξ hs) (fun ε hε => Eventually.of_forall fun _ _ => by simpa using hε)
    B₀ hB₀ hcommon
  let f₀ : Lp (Z 0 1) 2 μ := y.val.ofLp 0
  let reads (q : P) := CFCMetricReadout.originalTensorReadout (V := V) (p := 1) ad g q basis
  have hread : ∀ᵐ q ∂μ, f₀ q = reads q (first q) := by
    change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) first
      =ᵐ[μ] (fun q => (1 : ℝ) • f₀ q) at hy
    filter_upwards [hy] with q hq
    rw [one_smul] at hq
    rw [← hq]
    apply PiLp.ext
    intro i
    simp [reads,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value] <;> rfl
  let d₀ : Tensor 1 := fun q => pointTensorOfReadout E J g q 1 (f₀ q)
  have hd₀ (q : P) : reads q (d₀ q) = f₀ q := readout_pointTensor E J g q 1 _
  have hd₁ : ∀ᵐ q : P ∂μ, d₀ q = first q := by
    filter_upwards [hread] with q hq
    exact (originalTensorReadout_bijective E J g q 1).1 ((hd₀ q).trans hq)
  have hm : 0 < S.order := lt_of_lt_of_le (by decide : 0 < 4) hs4
  obtain ⟨fE,hWg,hchain⟩ := originalAdmittedGaugeFirst_hasItsLiteralWeakExponentialChain S
    hGeom.volume S.order hm u v (fun _ => ξ) ξ (fun _ => hs) d₀ (fun _ => f₀) f₀
    ht hv (fun _ => tendsto_const_nhds) tendsto_const_nhds (fun _ => hread) hd₀
  let jets := EndPositiveJetLimitRecovery.recoveredJetFamily E H g μ
    EndPositiveJetLimitRecovery.standardEndBasis u.val.1 fE
  refine ⟨u,jets,hWg,hu,?_⟩
  intro hm'
  filter_upwards [hchain,hd₁] with q hq heq
  intro w
  rw [← heq]
  exact hq w

private theorem actual_two_end_graph_of_the_same_physical_rows :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S → IsClosed (relation S) →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
      (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
      let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val,by
          change x.val ∈ Native p k
          rw [← hX p k]
          exact x.property⟩;
      let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Ah := X 1 s;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
          (∀ p : P, ‖j p 0‖ = 1) → ∀ aH : Ah, Phys 1 s aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => χ true q • j q;
  ∀ (hcR : SmoothTensor ad cR)
    (dA : (X 0 (s+1) × ℝ) →L[ℝ] Ah)
    (bracket : (X 0 (s+1) × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (X 0 (s+1) × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 s (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : X 0 (s+1) × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (s+1) z.1 (x - z.2 • cR) → Phys 1 s a y →
      ∃ b : Tensor 1, Phys 1 s (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1);
    ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧ read (incl 0) β ∧
      (∀ (a : Ah) (t : Tensor 1), Phys 1 s a t → read (incl a) (β+t)) ∧
      ∀ (a : Ah) (z : X 0 (s+1) × ℝ), S.Equivalent (incl a) (incl ((NormedSpace.exp (H z) (a,1)).1)) := by
  classical
  intro K disk ν omega S G P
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
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad Tan TanMap AdjMap hGeom hM hClosed hRegular
    Tensor Jet Native Core coreJet X hX enc Phys s Ah β DA j hj hOrb hj0 aH haH
    endMap height domain R χ cR hcR dA bracket H hGrad hBracket hH read
  let cyl := UnitS3 × Completion.PositiveTime
  have hTan := fun a => (hM.1 a).2.2.2
  have hAdj := fun a => (hM.1 a).1
  refine Exists.elim (
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hGeom) ?_
  intro U hEndsU
  refine Exists.elim hEndsU ?_
  intro readTime hEndsTime
  refine Exists.elim hEndsTime ?_
  intro p₀ hEnds
  have hUR : U = R := funext hEnds.1
  rw [hUR] at hEnds
  have hd := hEnds.2.1
  have ho := hEnds.2.2.1
  have hreg := hEnds.2.2.2.1
  have ht := hEnds.2.2.2.2.1
  have hr := hEnds.2.2.2.2.2.2.1
  refine Exists.elim (
    KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column S hGeom R readTime ho hd hreg hr) ?_
  intro Λ hCutAll
  have hΛ := hCutAll.2.1
  have hcut := hCutAll.2.2.1
  have hχ (e : Bool) : χ e = fun p => Λ e 2 p.val := by
    funext p
    by_cases h : p ∈ R e
    · obtain ⟨z,hz,ha,rfl⟩ := (hreg e p).1 h
      have ez := (ht e _).symm.trans (hr e z hz ha)
      simp only [χ,if_pos h]
      rw [show height (ASDGeometry.endPoint G e z hz).val = z.2.val from ez]
      exact ((hΛ e 2 (by norm_num)).2.1 z).symm
    · simp only [χ, if_neg h]
      exact (image_eq_zero_of_notMem_tsupport (fun ht' => h ((hcut e 2 (by norm_num)).2.1 ht'))).symm
  have qinh : Nonempty P := by
    obtain ⟨p,hp⟩ := hCutAll.1
    exact ⟨ASDGeometry.endPoint G false (p,⟨2,by change (0 : ℝ) < 2; norm_num⟩) (hp _)⟩
  have hReg :=
    KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular
  let e := true
  let w := Λ e 2
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition (t - 2)
  have hdψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hwr : ∀ z : cyl, w (endMap e z) = ψ z.2.val := (hΛ e 2 (by norm_num)).2.1
  have hsw : tsupport w ⊆ endMap e '' domain := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := (hΛ e 2 (by norm_num)).2.2 hx
    exact ⟨z,lt_of_lt_of_le (by norm_num : (1:ℝ)<2) hz,hx'⟩
  have hLift : ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C
      ContDiffOn ℝ ∞ lift U ∧
        ∀ k : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν k) lift U := by
    intro s C U lift
    let F := ASDGeometry.uniformizingMap G ν C
    let O := U ∩ F ⁻¹' (endMap e '' domain)
    let time := actualCompletedHeight disk ∘ F
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
    have hF : ContinuousOn F U :=
      C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hx => hx)
    obtain ⟨_,_,_,_,_,_,he⟩ := hReg.2.2.2 s
    have ho : IsOpen O := (he e).1
    have ht : ContDiffOn ℝ ∞ time O := (he e).2.1
    constructor
    · apply profile_smoothOn_cover hU hF ho ht hdψ
      · intro x hx
        obtain ⟨p,_,hp⟩ := hx.2
        change w (F x) = ψ (actualCompletedHeight disk (F x))
        rw [← hp,hwr,actualCompletedHeight_openEnd]
      · exact fun _ hx hw' => ⟨hx,hsw hw'⟩
    · intro k x hx
      exact congrArg w ((S.atlas.charts s).deck_base k x hx)
  have hscalar : ASDDomains.OrbifoldScalar E S.atlas (χ true) := by
    intro r
    exact ⟨w ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts r).chart,(hLift r).1,
      (fun z => (congrFun (hχ true) (ASDAdjoint.coverPoint ν (S.atlas.charts r).chart z)).symm),
      (hLift r).2⟩
  have hco : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR :=
    original_orbifold_scalar_mul_tensor E S.atlas _ hscalar 0 _ hOrb
  have hnorm (q : P) : ‖cR q 0‖ ≤ 1 := by
    change ‖χ true q • j q 0‖ ≤ 1
    rw [norm_smul,hj0,mul_one,Real.norm_eq_abs]
    unfold χ
    split
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · simp
  obtain ⟨q₀⟩ := qinh

  have hWeight := hReg.2.2.1
  have hw := hReg.2.1
  have hOrbW : ASDDomains.OrbifoldScalar E S.atlas S.weight := by
    intro r
    obtain ⟨v,hv,hr,hd,_⟩ := hReg.2.2.2 r
    exact ⟨v,hv,hr,hd⟩
  have hs : 4 ≤ s := hGeom.order_admissible
  refine Exists.elim (both_weight_oneform S hGeom s s le_rfl hWeight hTan R ho hreg hRegular) ?_
  intro M₀ hM₀
  let M : Ah →L[ℝ] Ah := (M₀.domRestrict (X 1 s)).codRestrict (X 1 s)
    (maps_core_closure M₀ (coreJet 1 s) (coreJet 1 s) (hX 1 s) (hX 1 s)
      (fun a => ⟨(hM₀.1 a).choose,(hM₀.1 a).choose_spec.1⟩))
  have hm (a : Ah) : (fun q => (M a).val.ofLp 0 q) =ᵐ[μ] fun q => S.weight q • a.val.ofLp 0 q :=
    hM₀.2 _ (hX 1 s) a
  refine Exists.elim (both_weight_oneform S hGeom s (s-1) (Nat.sub_le _ _) hWeight hTan R ho hreg hRegular) ?_
  intro W₀ hW₀
  let W' : Ah →L[ℝ] X 1 (s-1) := (W₀.domRestrict (X 1 s)).codRestrict (X 1 (s-1))
    (maps_core_closure W₀ (coreJet 1 s) (coreJet 1 (s-1)) (hX 1 s) (hX 1 (s-1))
      (fun a => ⟨(hW₀.1 a).choose,(hW₀.1 a).choose_spec.1⟩))
  have hm' (a : Ah) : (fun q => (W' a).val.ofLp 0 q) =ᵐ[μ] fun q => S.weight q • a.val.ofLp 0 q :=
    hW₀.2 _ (hX 1 s) a
  let incl : Ah → S.Configuration := fun a => enc 1 (s-1) (W' (aH+a))
  have hi : Continuous incl := by
    have hcont : Continuous (fun a : Ah => (W' (aH+a)).val) :=
      continuous_subtype_val.comp (W'.continuous.comp (continuous_const.add continuous_id))
    exact hcont.subtype_mk _
  have hii : Function.Injective incl := by
    intro a b he
    have he₀ : (W' (aH+a)).val.ofLp 0 = (W' (aH+b)).val.ofLp 0 :=
      congrArg (fun x : S.Configuration => x.val.ofLp 0) he
    have hv : (aH+a).val.ofLp 0 = (aH+b).val.ofLp 0 := by
      apply Lp.ext
      filter_upwards [hm' (aH+a),hm' (aH+b)] with q hqa hqb
      exact smul_right_injective _ (hWeight q).1.ne' (hqa.symm.trans (by rwa [he₀]))
    have he' : enc 1 s (aH+a) = enc 1 s (aH+b) :=
      AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 1 s hGeom.volume hv
    have hsum : aH+a = aH+b := by
      have hv' := congrArg Subtype.val he'
      exact Subtype.ext hv'
    exact add_left_cancel hsum
  let b := ASDDomains.coefficientBasis
  let V := ASDAdjoint.Fiber E
  let jread {p : ℕ} (t : Tensor p) :=
    CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) t
  let reads (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := V) (p := p) ad g q b
  have cfc_read {p : ℕ} (T : Tensor p) (q : P) :
      jread T q = reads p q (T q) := by
    apply PiLp.ext
    intro a
    simp [jread,reads,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value] <;> rfl
  have j0_read {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 q = jread T q := by
    apply PiLp.ext
    intro a
    simp only [jread,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    change CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (a.1 j)) q)) a.2 =
      CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => CovariantSobolev.metricFrame g q (a.1 j))) a.2
    simp only [FiberBundle.extend_apply_self] <;> rfl
  have hjRead (p k : ℕ) (a : Core p k) (j : Fin (k+1)) :
      (fun q => coreJet p k a j q) =ᵐ[μ] weightedJet ad g Dref.val b (fun _ => 1) a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp

  let inCore (p k : ℕ) (a : Core p k) : X p k :=
    ⟨coreJet p k a, by
      have hh : coreJet p k a ∈ Native p k := subset_closure (mem_range_self a)
      rwa [← hX p k] at hh⟩
  have closedX (p k : ℕ) : IsClosed (X p k : Set (Jet p k)) := by
    rw [hX p k]
    exact isClosed_closure
  have dense (p k : ℕ) : DenseRange (inCore p k) := by
    intro x
    apply closure_subtype.mpr
    have hImage : ((Subtype.val : X p k → Jet p k) '' range (inCore p k)) =
        range (coreJet p k) := by
      ext a
      constructor
      · rintro ⟨_,⟨c,rfl⟩,rfl⟩
        exact ⟨c,rfl⟩
      · rintro ⟨c,rfl⟩
        exact ⟨inCore p k c,mem_range_self c,rfl⟩
    rw [hImage]
    change x.val ∈ Native p k
    rw [← hX p k]
    exact x.property
  have physical_from_core (p k : ℕ) (u : Core p k) (x : X p k)
      (hx : x.val = coreJet p k u) : Phys p k x (fun q => S.weight q • u.val.val q) := by
    change jread (fun q => S.weight q • u.val.val q) =ᵐ[μ]
      (fun q => S.weight q • x.val.ofLp 0 q)
    rw [hx]
    filter_upwards [hjRead p k u 0] with q hq
    change (coreJet p k u).ofLp 0 q = CovariantSobolev.weightedJet ad g Dref.val b
      (fun _ => 1) u.val.val 0 q at hq
    have hq' : (coreJet p k u).ofLp 0 q = jread u.val.val q :=
      hq.trans (j0_read u.val.val q)
    simp only [cfc_read] at hq' ⊢
    rw [hq']
    exact map_smul (reads p q) _ _
  have physical_add (p k : ℕ) (x y : X p k) (U V : Tensor p)
      (hU : Phys p k x U) (hV : Phys p k y V) : Phys p k (x+y) (U+V) := by
    change jread U =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hU
    change jread V =ᵐ[μ] (fun q => S.weight q • y.val.ofLp 0 q) at hV
    change jread (U+V) =ᵐ[μ] (fun q => S.weight q • (x.val.ofLp 0 + y.val.ofLp 0) q)
    filter_upwards [hU,hV,Lp.coeFn_add (x.val.ofLp 0) (y.val.ofLp 0)] with q hUq hVq hxy
    simp only [cfc_read] at hUq hVq ⊢
    change (reads p q) (U q + V q) = _
    rw [map_add,hUq,hVq,hxy]
    change _ = S.weight q • (x.val.ofLp 0 q + y.val.ofLp 0 q)
    exact (smul_add _ _ _).symm
  have hTransferOne (m : ℕ) (T : Ah →L[ℝ] X 1 m)
      (hT : ∀ a : Ah, (fun q => (T a).val.ofLp 0 q) =ᵐ[μ] fun q => S.weight q • a.val.ofLp 0 q)
      (a : Ah) (t : Tensor 1) (hat : Phys 1 s a t) :
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m (fun _ => 1) (enc 1 m (T a)) t := by
    change jread t =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q) at hat
    change jread t =ᵐ[μ] (fun q => (1 : ℝ) • (T a).val.ofLp 0 q)
    filter_upwards [hat,hT a] with q hq hr
    rw [one_smul,hq,hr]
  have hRead (a : Ah) (t : Tensor 1) (hat : Phys 1 s a t) : read (enc 1 (s-1) (W' a)) t :=
    hTransferOne (s-1) W' hm' a t hat
  have hIncl (a : Ah) (T : Tensor 1) (ha : Phys 1 s a T) : read (incl a) (β + T) :=
    hRead _ _ (physical_add 1 s aH a β T haH ha)
  have hβ : read (incl 0) β := by
    unfold incl
    rw [add_zero]
    exact hRead _ _ haH
  refine ⟨incl,hi,hii,hβ,hIncl,?_⟩
  let readAh (a : Ah) : Tensor 1 := realizingTensor E J S.atlas g μ Aref Dref 1 s S.weight (enc 1 s a)
  have hPhys (a : Ah) : Phys 1 s a (readAh a) := by
    change jread (readAh a) =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q)
    exact ae_of_all _ fun q => (cfc_read (readAh a) q).trans (readout_pointTensor E J g q 1 _)
  have hUnique (a : Ah) (t : Tensor 1) (h : Phys 1 s a t) : ∀ᵐ q : P ∂μ, readAh a q = t q := by
    have ha := hPhys a
    change jread (readAh a) =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q) at ha
    change jread t =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q) at h
    filter_upwards [ha.trans h.symm] with q hq
    have heq : jread (readAh a) q = jread t q := hq
    exact (originalTensorReadout_bijective E J g q 1).1
      ((cfc_read (readAh a) q).symm.trans (heq.trans (cfc_read t q)))
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  let R₀ : Ah →L[ℝ] Lp Z 2 μ :=
    ((PiLp.proj 2 (fun i : Fin (s+1) => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 i.val) 2 μ) 0).domRestrict (X 1 s)).comp M
  have hR₀ (a : Ah) : (fun q => R₀ a q) =ᵐ[μ] jread (readAh a) := by
    have hx := hPhys a
    change jread (readAh a) =ᵐ[μ] (fun q => S.weight q • a.val.ofLp 0 q) at hx
    exact (hm a).trans hx.symm
  letI : CompleteSpace Ah := (closedX 1 s).completeSpace_coe
  apply actual_all_affine_coulomb_graph_of_dense_core (inCore 0 (s+1)) (dense 0 (s+1))
    S.Equivalent hClosed incl hi bracket dA H hH
  intro u c a
  let x := inCore 0 (s+1) u
  let ξ := (x,c)
  let v : Tensor 0 := (fun p => S.weight p • u.val.val p) + c • cR
  have hv : SmoothTensor ad v := smooth_add E J _ _
    (original_smooth_scalar_mul_tensor E J _ hw 0 _ u.val.property.1) (smooth_smul E J cR hcR c)
  have hvo : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v := orbifold_add E S.atlas 0 _ _
    (original_orbifold_scalar_mul_tensor E S.atlas _ hOrbW 0 _ u.property) (orbifold_smul E S.atlas 0 cR hco c)
  have hvphys : Phys 0 (s+1) x (v - c • cR) := by
    unfold v
    rw [add_sub_cancel_right]
    exact physical_from_core 0 (s+1) u x rfl

  have hNorm (T : Tensor 0) (q : P) : ‖weightedJet ad g Dref.val b (fun _ => 1) T 0 q‖ = ‖T q 0‖ := by
    rw [j0_read,cfc_read]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let e := CFCMetricReadout.originalMetricONB g q
    have h := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E) ad g q b e (T q)
    refine h.trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨Fin.elim0⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan q => ‖T q v‖ ^ 2) (Subsingleton.elim _ _)
  have hv0 : MemLp (weightedJet ad g Dref.val b (fun _ => 1) v 0) ∞ μ := by
    let Z₀ := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    letI : MeasurableSpace Z₀ := borel _
    letI : BorelSpace Z₀ := ⟨rfl⟩
    have hMeas : Measurable (weightedJet ad g Dref.val b (fun _ => 1) v 0) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 v hv (fun _ => 1) measurable_const 0
    obtain ⟨_,_,bound⟩ :=
      OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
        S hGeom q₀ 0 0
    obtain ⟨I,_,hI⟩ := bound (s+1) (by omega) (X 0 (s+1)) (hX 0 (s+1))
    have hI' : (fun q => I x q) =ᵐ[μ] weightedJet ad g Dref.val b (fun _ => 1) u.val.val 0 :=
      (hI x).trans (hjRead 0 (s+1) u 0)
    apply ((Lp.memLp (I x)).norm.add (memLp_top_const ‖c‖)).mono' hMeas.aestronglyMeasurable
    filter_upwards [hI'] with q hq
    rw [hNorm]
    change ‖S.weight q • u.val.val q 0 + c • cR q 0‖ ≤ ‖I x q‖ + ‖c‖
    rw [hq,hNorm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg (hWeight q).1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (hWeight q).2
    · rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hnorm q)
  let F : Tensor 1 := fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q
  let first : Tensor 1 := fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val v hv q
  have hF : Phys 1 s (dA ξ) F := hGrad u x rfl c hv
  have hconnection (q : P) (w : Tan q) : F q (fun _ => w) = first q (fun _ => w) +
      originalAdjointCommutator (E.Fiber q) (β q (fun _ => w)) (v q 0) := by
    have hh := first_connection S β DA v hv q (fun _ => w)
    change F q (fun _ => w) = first q (fun _ => w) + originalAdjointCommutator (E.Fiber q)
      (β q (fun _ => w)) (v q (fun _ : Fin 0 => w)) at hh
    rw [show (fun _ : Fin 0 => w) = 0 from Subsingleton.elim _ _] at hh
    exact hh
  have brSwap (q : P) (u v : V q) :
      originalAdjointCommutator (E.Fiber q) u v = -originalAdjointCommutator (E.Fiber q) v u := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v) -
      (ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) = -(_ - _)
    rw [neg_sub]
  obtain ⟨t,ht,htv⟩ := hBracket ξ aH v β hvphys haH
  have he : F + t = first := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro z
    have hz : z = ![z 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have hz₁ : (fun _ : Fin 1 => z 0) = ![z 0] :=
      funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have hA := hconnection q (z 0)
    rw [hz₁] at hA
    change F q z + t q z = _
    rw [hz,hA,htv,brSwap q (v q 0) (β q ![z 0])]
    abel
  let y := M (dA ξ + bracket ξ aH)
  have hy : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s (fun _ => 1) (enc 1 s y) first :=
    hTransferOne s M hm (dA ξ + bracket ξ aH) first
      (Eq.mp (congrArg (Phys 1 s (dA ξ + bracket ξ aH)) he)
        (physical_add 1 s (dA ξ) (bracket ξ aH) F t hF ht))
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  obtain ⟨uG,jets,hWeak,hExp,hChain⟩ :=
    actual_smooth_exponential_of_reference_gradient S hGeom q₀ hM X hX v hv hvo hv0 y hy
  have hh : 0 < S.order := lt_of_lt_of_le (by decide : 0 < 4) hs
  let i : Fin (S.order+1) := ⟨1,by omega⟩
  let a' := affineExponential bracket dA (a,ξ)
  refine ⟨uG,?_⟩
  apply originalIntertwinesOfPhysicalFirstJet S uG (incl a) (incl a') (β+readAh a)
    (β+readAh a') jets (hIncl a _ (hPhys a)) (hIncl a' _ (hPhys a')) hWeak hh
  apply originalGaugeIntertwining_extendsItsActualMetricDirections S (β+readAh a)
    (β+readAh a') (jets i) (actualGaugeMap S uG)
  refine actual_realized_affine_exponential_in_each_metric_direction S β Ah (X 0 (s+1) × ℝ)
    R₀ readAh bracket dA ξ v first (actualGaugeMap S uG) (jets i) hR₀ ?_ ?_ hExp (hChain hh) a
  · intro p
    obtain ⟨t',ht',hh'⟩ := hBracket ξ p v (readAh p) hvphys (hPhys p)
    filter_upwards [hUnique _ _ ht'] with q hq
    intro w
    rw [hq,show (fun _ : Fin 1 => w) = ![w] from
      funext fun j => by rw [Subsingleton.elim j 0]; rfl]
    exact hh' q w
  · filter_upwards [hUnique _ _ hF] with q hq
    intro w
    rw [hq,hconnection] <;> rfl

theorem the_same_two_reducible_ends_lift_every_high_exponential_to_its_original_gauge_arrow :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) → (∀ e, 2 * S.delta e ^ 2 * M ^ 2 ≤ 1) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let k := S.order+1;
  let h := S.order-1;
  let CoreAll := fun n => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 n;
  let jetAll := fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 n;
  ∀ (Xall : (p n : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p n))
    (hXall : ∀ p n, (Xall p n : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n),
  let Xs := Xall 0;
  let X := Xs 2;
  let Y := Xs 0;
  let Ah := Xall 1 S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (a : Ah) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    ⟨a.val,by
      change a.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 S.order
      rw [← hXall 1 S.order]
      exact a.property⟩;
  let Phys := fun (a : Ah) (t : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ (enc a) t;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ∀ j : T,
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let cR : Tensor 0 := fun p => χ true p • j p;
  let firstA := fun (p : ℕ) (v : Tensor p) (hv : SmoothTensor ad v) =>
    fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q;
  let U := Xs k;
  let V := Xs h;
  let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (S.order-1) (fun _ => 1);
  S.OriginalDomainGaugeAdmissionOutput ∧ IsClosed (relation S) ∧
  ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧ read (incl 0) β ∧
    (∀ (a : Ah) (t : Tensor 1), Phys a t → read (incl a) (β+t)) ∧
  ∃ (loY : V →L[ℝ] Y) (yJ : Y) (Lk : U →L[ℝ] V) (dplus : V),
    (∀ f : V, zeroY (loY f) = f.val.ofLp 0) ∧ Function.Injective loY ∧
    (∀ᵐ q : P ∂μ, zeroY yJ q = φ q • coef j q) ∧ yJ ≠ 0 ∧
    (∀ (u : CoreAll k) (x : U), x.val = jetAll k u →
      ∀ᵐ q : P ∂μ, (Lk x).val.ofLp 0 q = (φ q)⁻¹ • coef (Δ (fun p => φ p • u.val.val p)) q) ∧
    (∀ᵐ q : P ∂μ, dplus.val.ofLp 0 q = (φ q)⁻¹ • coef (Δ cR) q) ∧
    let Λ : V →L[ℝ] ℝ := (innerSL ℝ yJ).comp loY;
    (∃ fJ : V, fJ.val = jetAll h c₀ ∧ loY fJ = yJ ∧ 0 < Λ fJ) ∧
    ∃ (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
      (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
      (∀ z : U × ℝ, (Ehigh z).val = Lk z.1 + z.2 • dplus) ∧
      (∃ hc : SmoothTensor ad cR, Phys (dA (0,1)) (firstA 0 cR hc)) ∧
      (∀ (u : CoreAll k) (x : U), x.val = jetAll k u →
        ∀ c : ℝ, let v := (fun p => φ p • u.val.val p) + c • cR;
          ∀ hv : SmoothTensor ad v, Phys (dA (x,c)) (firstA 0 v hv)) ∧
      (∀ (a : Ah) (T' : Tensor 1) (hT : SmoothTensor ad T'),
        Phys a T' →
        (fun q : P => (gauge a).val.val.ofLp 0 q) =ᵐ[μ]
          weightedJet ad g Dref.val b (fun _ => 1)
            (fun q => (φ q)⁻¹ • originalScalarMetricTrace E g (firstA 1 T' hT) q) 0) ∧
      gauge.comp dA = Ehigh.toContinuousLinearMap ∧
      ∃ bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah,
      (∀ (z : U × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
        let v : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k :=
          ⟨z.1.val,by
            change z.1.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k
            rw [← hXall 0 k]
            exact z.1.property⟩;
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k φ v (x - z.2 • cR) →
        Phys a y → ∃ b' : Tensor 1, Phys (bracket z a) b' ∧
          ∀ (q : P) (v' : Tan q), b' q ![v'] =
            originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v'])) ∧
      ∃ H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)),
        (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) ∧
        let act := fun p : Ah × (U × ℝ) => (NormedSpace.exp (H p.2) (p.1,1)).1;
        (∀ (a : Ah) (ξ : U × ℝ), S.Equivalent (incl a) (incl (act (a,ξ)))) ∧
        ∃ (Ua : Set Ah) (Vξ : Set (U × ℝ)) (σ : Ah → (U × ℝ)),
          let ret := fun a => act (a,σ a);
          IsOpen Ua ∧ IsOpen Vξ ∧ 0 ∈ Ua ∧ 0 ∈ Vξ ∧ σ 0 = 0 ∧
          MapsTo σ Ua Vξ ∧ ContDiffOn ℝ ∞ σ Ua ∧
          HasFDerivAt σ (Ehigh.symm.toContinuousLinearMap.comp gauge) 0 ∧
          (∀ a ∈ Ua, ∀ ξ ∈ Vξ, gauge (act (a,ξ)) = 0 ↔ ξ = σ a) ∧
          ContDiffOn ℝ ∞ ret Ua ∧ MapsTo ret Ua Ua ∧
          (∀ a ∈ Ua, gauge (ret a) = 0 ∧ (ret a = a ↔ gauge a = 0) ∧ ret (ret a) = ret a) ∧
          HasFDerivAt ret (ContinuousLinearMap.id ℝ Ah -
            dA.comp (Ehigh.symm.toContinuousLinearMap.comp gauge)) 0 := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he hω hu hflat₀ hcollar
  refine Exists.elim (OriginalCoulombOnBothEndsUsesItsSameActualHighInverse.the_same_two_actual_reducible_ends_supply_the_high_coulomb_gauge_and_its_invariant_ret
    S₀ ell z₀ hν he hω hu hflat₀ hcollar) ?_
  intro C hCP
  refine Exists.elim hCP ?_
  intro M hBoth
  refine ⟨C,M,hBoth.1,hBoth.2.1,?_⟩
  intro S hs hgap hsmall G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hMeas μ Z
  letI : BorelSpace P := ⟨rfl⟩
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight k h CoreAll jetAll Xall hXall
    Xs X Y Ah Tensor enc Phys zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ c₀ hc₀ L hL cR firstA U V read
  have hDom := OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient.the_same_original_gauge_graph_separates_every_restricted_quotient S hS hMeas
  have hh := hBoth.2.2 S hs hgap hsmall hS (fun a => (hMeas.1 a).1)
    (fun a => (hMeas.1 a).2.2.2) hWeight Xall hXall β DA aH hAWeighted
    j hj hOrb hj0 hCom c₀ hc₀ L hL
  refine Exists.elim hh ?_
  intro loY h0
  refine Exists.elim h0 ?_
  intro yJ h1
  refine Exists.elim h1 ?_
  intro Lk h2
  refine Exists.elim h2 ?_
  intro dplus h3
  let Λ : V →L[ℝ] ℝ := (innerSL ℝ yJ).comp loY
  have h4 := h3.2.2.2.2.2.2
  refine Exists.elim h4.2 ?_
  intro Ehigh h5
  refine Exists.elim h5 ?_
  intro dA h6
  refine Exists.elim h6 ?_
  intro gauge hp
  have hcomp := hp.2.2.2.2.1
  refine Exists.elim hp.2.2.2.2.2 ?_
  intro bracket hbkt
  refine Exists.elim hbkt.2 ?_
  intro H hH
  let aNative : Ah := ⟨aH.val,by
    change aH.val ∈ (Xall 1 S.order : Set _)
    rw [hXall]
    exact aH.property⟩
  have haNative : Phys aNative β := hAWeighted
  refine Exists.elim (actual_two_end_graph_of_the_same_physical_rows S hS hMeas hDom.2.2.1 hWeight
    Xall hXall β DA j hj hOrb hj0 aNative haNative hp.2.1.choose dA bracket H
    hp.2.2.1 hbkt.1 hH.1) ?_
  intro incl hi
  exact ⟨hDom.1,hDom.2.2.1,incl,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,
    loY,yJ,Lk,dplus,h3.1,h3.2.1,h3.2.2.1,h3.2.2.2.1,h3.2.2.2.2.1,h3.2.2.2.2.2.1,
    h4.1,Ehigh,dA,gauge,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hcomp,bracket,hbkt.1,H,hH.1,
    hi.2.2.2.2,hH.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
attribute [local instance high] KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows.actualBothEndOperatorTopology158
