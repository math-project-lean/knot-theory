import Lean
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalCompactBodyAffineAtomFirstJet
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open AdjointUnitaryConjugation
open CFCMetricReadout
open scoped Matrix Matrix.Norms.Elementwise
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private pointTensorOfReadout readout_pointTensor pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private gauge_zero_tensor_gives_smooth_end_section from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
open private actual_native_body_fiber_adjoint_gauge_reads_the_same_endomorphism from
  KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet
open KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
  (same_adjoint_end_measured_slots same_core_end_action_converges)
open private measured_tensor_readout_injective common_three_l2_pointwise_subsequence measured_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private smooth_native_displacement_has_actual_orbifold_lift
  smooth_gauge_first_tensor_is_literal_native_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

namespace KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- A pointwise unitary row may depend on the underlying point. Measurability of
the limit comes from the reads, not from a choice of local trivializations. -/
private theorem strong_row_transport {P E : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure P}
    (U : ℕ → P → E →ₗᵢ[ℝ] E) (V : P → E →ₗᵢ[ℝ] E)
    (x y : ℕ → Lp E 2 μ) (d : Lp E 2 μ)
    (hU : ∀ q z, Tendsto (fun n => U n q z) atTop (𝓝 (V q z)))
    (hxy : ∀ n, ∀ᵐ q ∂μ, y n q = U n q (x n q))
    (hx : Tendsto x atTop (𝓝 d)) :
    ∃ e : Lp E 2 μ, Tendsto y atTop (𝓝 e) ∧
      (∀ᵐ q ∂μ, e q = V q (d q)) ∧ ‖e‖ = ‖d‖ := by
  classical
  let w := fun q => V q (d q)
  obtain ⟨i,hi,hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have hlim : ∀ᵐ q ∂μ, Tendsto (fun n => y (i n) q) atTop (𝓝 (w q)) := by
    filter_upwards [hseq,ae_all_iff.mpr hxy] with q hq hh
    have hdiff : Tendsto (fun n => U (i n) q (x (i n) q) - U (i n) q (d q))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [← map_sub,LinearIsometry.norm_map]
      exact tendsto_iff_norm_sub_tendsto_zero.mp hq
    have hh' := hdiff.add ((hU q (d q)).comp hi.tendsto_atTop)
    rw [zero_add] at hh'
    exact hh'.congr fun n => by simp only [Function.comp_apply,hh,sub_add_cancel]
  have hwm : AEStronglyMeasurable w μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => Lp.aestronglyMeasurable (y (i n))) hlim
  have hw : MemLp w 2 μ := (Lp.memLp d).mono hwm
    (ae_of_all _ fun q => (V q).norm_map (d q) |>.le)
  let e := hw.toLp w
  have he : ∀ᵐ q ∂μ, e q = V q (d q) := hw.coeFn_toLp
  have eqn : ‖e‖ = ‖d‖ := by
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable e) (Lp.aestronglyMeasurable d)
    filter_upwards [he] with q hq
    rw [hq,LinearIsometry.norm_map]
  refine ⟨e,?_,he,eqn⟩
  let r (n : ℕ) (q : P) := ‖y n q - e q‖ - ‖x n q - d q‖
  have hr (n : ℕ) : MemLp (r n) 2 μ :=
    (((Lp.memLp (y n)).sub (Lp.memLp e)).norm).sub (((Lp.memLp (x n)).sub (Lp.memLp d)).norm)
  have hrq (n : ℕ) : ∀ᵐ q ∂μ, ‖r n q‖ ≤ ‖U n q (d q) - V q (d q)‖ := by
    filter_upwards [hxy n,he] with q hq hqe
    have ht := abs_norm_sub_norm_le (U n q (x n q) - V q (d q)) (U n q (x n q) - U n q (d q))
    rw [show U n q (x n q) - V q (d q) - (U n q (x n q) - U n q (d q)) =
      U n q (d q) - V q (d q) by abel,← map_sub,LinearIsometry.norm_map] at ht
    simpa only [r,hq,hqe,Real.norm_eq_abs] using ht
  have hD : Tendsto (fun n => ∫ q, ‖r n q‖^2 ∂μ) atTop (𝓝 0) := by
    have hI : Integrable (fun q => ‖d q‖^2) μ := (Lp.memLp d).integrable_norm_pow (p := 2) (by decide)
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (F := fun n q => ‖r n q‖^2)
        (f := fun _ => (0 : ℝ)) (fun q => 4 * ‖d q‖^2)
        (fun n => ((hr n).integrable_norm_pow (p := 2) (by decide)).aestronglyMeasurable)
        (hI.const_mul 4)
        (fun n => by
          filter_upwards [hrq n] with q hq
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h := hq.trans (norm_sub_le _ _)
          rw [LinearIsometry.norm_map,LinearIsometry.norm_map] at h
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2])
        (by
          filter_upwards [ae_all_iff.mpr hrq] with q hq
          have ht := squeeze_zero (fun n => norm_nonneg (r n q)) hq
            (tendsto_iff_norm_sub_tendsto_zero.mp (hU q (d q)))
          simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht.pow 2))
  have hX : Tendsto (fun n => ‖x n - d‖^2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx).pow 2
  have hY : Tendsto (fun n => ‖y n - e‖^2) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => 2 * (∫ q, ‖r n q‖^2 ∂μ) + 2 * ‖x n - d‖^2)
        atTop (𝓝 0) := by simpa using (hD.const_mul 2).add (hX.const_mul 2)
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) ht
    rw [← read_integral_sq (y n - e) _ (Lp.coeFn_sub (y n) e),
      ← read_integral_sq (x n - d) _ (Lp.coeFn_sub (x n) d)]
    have hI := ((hr n).integrable_norm_pow (p := 2) (by decide)).const_mul (2 : ℝ)
    have hJ := (((Lp.memLp (x n)).sub (Lp.memLp d)).integrable_norm_pow
      (p := 2) (by decide)).const_mul (2 : ℝ)
    rw [← integral_const_mul,← integral_const_mul,← integral_add hI hJ]
    apply integral_mono (((Lp.memLp (y n)).sub (Lp.memLp e)).integrable_norm_pow
      (p := 2) (by decide)) (hI.add hJ)
    intro q
    simp only [Pi.add_apply,Pi.sub_apply,r,Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg (‖y n q-e q‖ - 2*‖x n q-d q‖)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero]
    using (Real.continuous_sqrt.tendsto 0).comp hY

/-- Pass an infinite norm-convergent series of actual L² rows through
point-dependent isometries, without assuming a measurable moving frame. -/
private theorem sum_row_transport {P E : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure P}
    (V : P → E →ₗᵢ[ℝ] E) (c : ℕ → ℝ) (x y : ℕ → Lp E 2 μ)
    (d e : Lp E 2 μ) (hx : HasSum (fun i => c i • x i) d)
    (hy : HasSum (fun i => c i • y i) e)
    (hxy : ∀ n, ∀ᵐ q ∂μ, y n q = V q (x n q)) :
    ∀ᵐ q ∂μ, e q = V q (d q) := by
  classical
  let a (n : ℕ) : Lp E 2 μ := ∑ i ∈ Finset.range n, c i • x i
  let b (n : ℕ) : Lp E 2 μ := ∑ i ∈ Finset.range n, c i • y i
  have hsm (z : ℕ → Lp E 2 μ) (n : ℕ) :
      ∀ᵐ q ∂μ, (∑ i ∈ Finset.range n, c i • z i : Lp E 2 μ) q =
        ∑ i ∈ Finset.range n, c i • z i q := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.range n) (fun i => c i • z i),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (z i))] with q hq hqs
    rw [hq, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact hqs i
  have h (n : ℕ) : ∀ᵐ q ∂μ, b n q = V q (a n q) := by
    filter_upwards [hsm x n,hsm y n,ae_all_iff.mpr hxy] with q h₁ h₂ hq
    unfold a b
    rw [h₁,h₂,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,hq i]
  have ha : Tendsto a atTop (𝓝 d) := hx.tendsto_sum_nat
  have hb : Tendsto b atTop (𝓝 e) := hy.tendsto_sum_nat
  obtain ⟨i,hi,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  obtain ⟨j,hj,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp (hb.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h₁,h₂,ae_all_iff.mpr h] with q hxq hyq hq
  exact tendsto_nhds_unique hyq
    ((((V q).continuous.tendsto _).comp (hxq.comp hj.tendsto_atTop)).congr
      fun n => (hq (i (j n))).symm)

/-- The actual unitary gauge, now at the continuous graph value. -/
private def weakGaugeFiberUnitary
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDWeightedGauge.ContinuousGauge S.bundle)
    (q : PhysicalPoint S) : S.bundle.Fiber q ≃ₗᵢ[ℂ] S.bundle.Fiber q where
  toLinearEquiv := (g.map q).toLinearEquiv
  norm_map' w := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖g.map q w‖ ^ 2 = ‖w‖ ^ 2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re (g.hermitian q w w)

def physicalFiberAction
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDWeightedGauge.ContinuousGauge S.bundle)
    (frame q : PhysicalPoint S) :
    ASDAdjoint.Fiber S.bundle q ≃ₗᵢ[ℝ] ASDAdjoint.Fiber S.bundle q :=
  let U := restrictedFrame S.bundle frame q
  let V := (weakGaugeFiberUnitary S g q).symm.trans U
  (adjointConjugation S.bundle q U).trans (adjointConjugation S.bundle q V).symm

private theorem physical_fiber_end
    (S : ASDSetup.Raw.{u} disk ν omega) (g : ASDWeightedGauge.ContinuousGauge S.bundle)
    (frame q : PhysicalPoint S) (J : ASDAdjoint.Fiber S.bundle q) :
    ASDAdjoint.AdjointFiber.toEnd _ (physicalFiberAction S g frame q J) =
      (g.map q).toContinuousLinearMap.comp
        ((ASDAdjoint.AdjointFiber.toEnd _ J).comp (g.map q).symm.toContinuousLinearMap) := by
  let U := restrictedFrame S.bundle frame q
  let V := (weakGaugeFiberUnitary S g q).symm.trans U
  have hV := congrFun (adjointConjugation_symm_full_value S.bundle q V)
    ((adjointConjugation S.bundle q U) J)
  have hU := congrFun (adjointConjugation_full_value S.bundle q U) J
  change ASDAdjoint.AdjointFiber.toEnd _ ((adjointConjugation S.bundle q V).symm
    ((adjointConjugation S.bundle q U) J)) = _
  rw [hV,hU]
  apply ContinuousLinearMap.ext
  intro w
  change V.symm (U (ASDAdjoint.AdjointFiber.toEnd _ J (U.symm (V w)))) = _
  simp only [V,LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem same_conjugation (S : ASDSetup.Raw.{u} disk ν omega)
    (g : ASDConfiguration.SmoothGauge S.bundle) (a q : NativeP S)
    (z : ASDAdjoint.Fiber S.bundle q) :
    actualNativeBodyFiberAdjointGauge S g a q z =
      physicalFiberAction S (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle g) q q z := by
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd _ (actualNativeBodyFiberAdjointGauge S g a q z) =
    ASDAdjoint.AdjointFiber.toEnd _ (physicalFiberAction S
      (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle g) q q z)
  rw [actual_native_body_fiber_adjoint_gauge_reads_the_same_endomorphism, physical_fiber_end]
  rfl

private theorem fiber_action_limit (S : ASDSetup.Raw.{u} disk ν omega)
    (u : S.Gauge) (un : ℕ → ArrowCore S)
    (hu : Tendsto (arrowRead S ∘ un) atTop (𝓝 u.val))
    (q : NativeP S) (z : ASDAdjoint.Fiber S.bundle q) :
    Tendsto (fun n => physicalFiberAction S (arrowRead S (un n)).1 q q z)
      atTop (𝓝 (physicalFiberAction S u.val.1 q q z)) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  let V := S.bundle.Fiber q
  let op := ASDAdjoint.FrobeniusEnd.operatorEquiv V
  let U := fun n => weakGaugeFiberUnitary S (arrowRead S (un n)).1 q
  let H := weakGaugeFiberUnitary S u.val.1 q
  have hf := GaugeZeroJetCompactLimit.core_frobenius_evaluation S.bundle S.endGeometry
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order u un hu q
  have hf' : Tendsto (fun n => (U n : V →L[ℂ] V)) atTop (𝓝 (H : V →L[ℂ] V)) :=
    (op.continuous.tendsto _).comp hf
  have hi : Tendsto (fun n => ((U n).symm : V →L[ℂ] V))
      atTop (𝓝 (H.symm : V →L[ℂ] V)) := by
    have h := (ContinuousLinearMap.adjoint.continuous.tendsto _).comp hf'
    simpa only [Function.comp_def,LinearIsometryEquiv.adjoint_eq_symm] using h
  have cp {f g : ℕ → V →L[ℂ] V} {A B : V →L[ℂ] V}
      (a : Tendsto f atTop (𝓝 A)) (b : Tendsto g atTop (𝓝 B)) :
      Tendsto (fun n => (f n).comp (g n)) atTop (𝓝 (A.comp B)) :=
    (isBoundedBilinearMap_comp (𝕜 := ℂ) (E := V) (F := V) (G := V)).continuous.tendsto
      (A,B) |>.comp (a.prodMk_nhds b)
  have hZ : Tendsto (fun _ : ℕ => ASDAdjoint.AdjointFiber.toEnd V z)
      atTop (𝓝 (ASDAdjoint.AdjointFiber.toEnd V z)) := tendsto_const_nhds
  have hconj := cp hf' (cp hZ hi)
  apply Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.mpr
  apply op.toHomeomorph.isEmbedding.isInducing.tendsto_nhds_iff.mpr
  change Tendsto (fun n => ASDAdjoint.AdjointFiber.toEnd _
      (physicalFiberAction S (arrowRead S (un n)).1 q q z))
    atTop (𝓝 (ASDAdjoint.AdjointFiber.toEnd _ (physicalFiberAction S u.val.1 q q z)))
  simp only [physical_fiber_end]
  exact hconj

/-- Read the true ordered rank-two tensor, not its scalar length. -/
def rowAction (S : ASDSetup.Raw.{u} disk ν omega)
    (g : ASDWeightedGauge.ContinuousGauge S.bundle) (q : NativeP S) :
    ActualReadVector →ₗᵢ[ℝ] ActualReadVector := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let ad := ASDAdjoint.AdjointModel
  let E := S.bundle
  let K₀ := pointTensorOfReadout E S.adjoint S.metricData.metric q 2
  let R := originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
    ad S.metricData.metric q ASDDomains.coefficientBasis
  let U := (physicalFiberAction S g q q).toContinuousLinearEquiv.toContinuousLinearMap
  let A := fun x : ActualReadVector => U.compContinuousMultilinearMap (K₀ x)
  refine { toFun := fun x => R (A x)
           map_add' := ?_
           map_smul' := ?_
           norm_map' := ?_ }
  · intro x z
    refine (congrArg R ?_).trans (map_add R (A x) (A z))
    ext1 v
    change U ((K₀ (x + z)) v) = U ((K₀ x) v) + U ((K₀ z) v)
    rw [map_add K₀,ContinuousMultilinearMap.add_apply,map_add U]
  · intro r x
    refine (congrArg R ?_).trans (map_smul R r (A x))
    ext1 v
    change U ((K₀ (r • x)) v) = r • U ((K₀ x) v)
    rw [map_smul K₀,ContinuousMultilinearMap.smul_apply,map_smul U]
  · intro x
    have hKR : R (K₀ x) = x :=
      readout_pointTensor E S.adjoint S.metricData.metric q 2 x
    have hNorm (T : TangentSpace (𝓡 4) q [×2]→L[ℝ] ASDAdjoint.Fiber E q) :
        ‖R T‖^2 = ∑ i : Fin 2 → Fin 4,
          ‖T (fun j => CovariantSobolev.metricFrame S.metricData.metric q (i j))‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      let w := T (fun j => CovariantSobolev.metricFrame S.metricData.metric q (i j))
      let fp := originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis
      have h := congrArg (fun t : ℝ => t ^ 2) (fp.norm_map w)
      rw [EuclideanSpace.real_norm_sq_eq] at h
      exact h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖R (A x)‖^2 = ‖R (K₀ x)‖^2 := by
        rw [hNorm,hNorm]
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun t : ℝ => t^2) ((physicalFiberAction S g q q).norm_map _)
      _ = ‖x‖^2 := congrArg (fun y => ‖y‖^2) hKR

private theorem rowAction_decodes (S : ASDSetup.Raw.{u} disk ν omega)
    (g : ASDWeightedGauge.ContinuousGauge S.bundle) (q : NativeP S) (x : ActualReadVector) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let T := pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 2
    ∀ v, T (rowAction S g q x) v = physicalFiberAction S g q q (T x v) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro T v
  let U := (physicalFiberAction S g q q).toContinuousLinearEquiv.toContinuousLinearMap
  let H := U.compContinuousMultilinearMap (T x)
  exact congrArg (fun B => B v)
    (pointTensor_readout S.bundle S.adjoint S.metricData.metric q 2 H)

private theorem rowAction_limit (S : ASDSetup.Raw.{u} disk ν omega)
    (u : S.Gauge) (un : ℕ → ArrowCore S)
    (hu : Tendsto (arrowRead S ∘ un) atTop (𝓝 u.val))
    (q : NativeP S) (x : ActualReadVector) :
    Tendsto (fun n => rowAction S (arrowRead S (un n)).1 q x) atTop
      (𝓝 (rowAction S u.val.1 q x)) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let T := pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 2
  let U := originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  have hcoord (g : ASDWeightedGauge.ContinuousGauge S.bundle)
      (i : Fin 2 → Fin 4) (j : Fin ASDDomains.coefficientDimension) :
      rowAction S g q x (i,j) =
        U (physicalFiberAction S g q q (T x (fun a =>
          CovariantSobolev.metricFrame S.metricData.metric q (i a)))) j := rfl
  apply (PiLp.continuous_toLp 2 _ |>.tendsto _).comp
  apply tendsto_pi_nhds.mpr
  rintro ⟨i,j⟩
  let z := T x (fun a => CovariantSobolev.metricFrame S.metricData.metric q (i a))
  have ht := (U.continuous.tendsto _).comp (fiber_action_limit S u un hu q z)
  exact ((PiLp.continuous_apply 2 _ j).tendsto _).comp ht

private theorem rowAction_iff (S : ASDSetup.Raw.{u} disk ν omega)
    (g : ASDWeightedGauge.ContinuousGauge S.bundle)
    (A B : ASDClosedGraph.TwoForm S.bundle) (q : NativeP S) :
    letI := S.completion.ambientCharts
    readOriginalFullCurvature S B q = rowAction S g q (readOriginalFullCurvature S A q) ↔
    ∀ v : Fin 2 → TangentSpace (𝓡 4) q, B q v = physicalFiberAction S g q q (A q v) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let T := pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 2
  have hr (F : ASDClosedGraph.TwoForm S.bundle) :
      T (readOriginalFullCurvature S F q) = (F q).toContinuousMultilinearMap := by
    let Z : ASDAdjoint.CovariantTensor S.bundle 2 := fun p => (F p).toContinuousMultilinearMap
    change T (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) Z q) = Z q
    rw [unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric Z q]
    exact pointTensor_readout S.bundle S.adjoint S.metricData.metric q 2 (Z q)
  rw [← T.injective.eq_iff]
  constructor
  · intro h v
    have w := congrArg (fun z => z v) h
    rw [hr, rowAction_decodes, hr] at w
    exact w
  · intro h
    ext1 v
    rw [hr,rowAction_decodes,hr]
    exact h v

/-- The native sections satisfy the actual equation, not just the norm identity. -/
private theorem genuine_intertwines (S : ASDSetup.Raw.{u} disk ν omega)
    (u : ArrowCore S) (a b : ConnCore S) (h : coreArrow S u a b)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (hA : A.val.val = coreConnection S a) (hB : B.val.val = coreConnection S b) :
    ASDConfiguration.Intertwines S.bundle u.val A B := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI := S.endGeometry.fiberBundle
  letI := S.endGeometry.vectorBundle
  letI := S.endGeometry.smoothBundle
  let X := ASDWeightedGauge.gaugeTensor S.bundle
    (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle u.val)
  let U : ASDWeightedGauge.EndSection S.bundle := fun q => (u.val.map q).toContinuousLinearMap
  have hU : ASDWeightedGauge.SmoothEndSection S.bundle S.endGeometry U :=
    gauge_zero_tensor_gives_smooth_end_section S X u.property.2.1
  intro s hs q v
  let A₀ := S.reference.val.val
  let D := S.nativeEnd.val U q v
  have hDiff := sub_eq_iff_eq_add.mp (S.nativeEnd.property.2 U s hU hs q v).symm
  change A₀ (fun p => u.val.map p (s p)) q v =
    ASDAdjoint.FrobeniusEnd.toEnd _ D (s q) + u.val.map q (A₀ s q v) at hDiff
  have hPoint := h q v (s q)
  dsimp only at hPoint
  rw [smooth_gauge_first_tensor_is_literal_native_connection S u.val u.property.2.1 q v] at hPoint
  change ASDAdjoint.FrobeniusEnd.toEnd _ D (s q) +
      ASDAdjoint.AdjointFiber.toEnd _ (b.val.val q (fun _ => v)) (u.val.map q (s q)) =
    u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (a.val.val q (fun _ => v)) (s q)) at hPoint
  rw [hB,hA]
  simp only [coreConnection, ASDClosedGraph.coreConnection, ASDClosedGraph.coreDifference,one_smul,
    ASDAdjoint.addToConnection_apply,map_add]
  rw [hDiff,← hPoint]
  abel

private theorem affine_core_zero (S : ASDSetup.Raw.{u} disk ν omega)
    (a : ConnCore S) (X : Atom S)
    (F : NativeAffineAtomCharts S X a.val.val 0)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle) (hA : A.val.val = coreConnection S a) :
    F.A 0 = A := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  apply Subtype.ext
  apply Subtype.ext
  rw [F.native,hA]
  refine congrArg (ASDAdjoint.addToConnection S.bundle S.reference.val.val) ?_
  funext q
  change a.val.val q + (0 : ℝ) • ((0 : ASDAdjoint.CovariantTensor S.bundle 1) q) =
    (1 : ℝ) • a.val.val q
  have hz := zero_smul ℝ ((0 : ASDAdjoint.CovariantTensor S.bundle 1) q)
  have hadd := congrArg (fun y => a.val.val q + y) hz
  exact (hadd.trans (add_zero (a.val.val q))).trans (one_smul ℝ (a.val.val q)).symm

open private smooth_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

private theorem one_actual_atom (S : ASDSetup.Raw.{u} disk ν omega)
    (u : ArrowCore S) (a b : ConnCore S)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (hA : A.val.val = coreConnection S a) (hB : B.val.val = coreConnection S b)
    (h : ASDConfiguration.Intertwines S.bundle u.val A B)
    (X : Atom S) (T T' : ASDClosedGraph.TwoForm S.bundle)
    (ht : fixedPhysicalAtomRead S X A T) (ht' : fixedPhysicalAtomRead S X B T')
    (q : NativeP S) :
    readOriginalFullCurvature S T' q =
      rowAction S (arrowRead S u).1 q (readOriginalFullCurvature S T q) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  have ha : ActualSmoothPhysicalDirection S a.val.val := a.val.property.1
  have hb : ActualSmoothPhysicalDirection S b.val.val := b.val.property.1
  have hz : ActualSmoothPhysicalDirection S (0 : ASDAdjoint.CovariantTensor S.bundle 1) := by
    have hzero := smooth_smul S.bundle S.adjoint a.val.val ha 0
    rw [zero_smul] at hzero
    exact hzero
  obtain ⟨F⟩ := the_actual_affine_interior_atom_has_one_simultaneous_native_chart
    S X a.val.val 0 ha hz
  obtain ⟨F'⟩ := the_actual_affine_interior_atom_has_one_simultaneous_native_chart
    S X b.val.val 0 hb hz
  have e := affine_core_zero S a X F A hA
  have e' := affine_core_zero S b X F' B hB
  have hp : ASDConfiguration.Intertwines S.bundle u.val (F.A 0) (F'.A 0) := by
    rw [e,e']; exact h
  have h₀ : ActualNativeDirectionConjugates S u.val 0 0 := by
    apply (actual_native_direction_conjugates_iff_the_same_physical_fiber_adjoint_action
      S u.val q 0 0).2
    intro p v
    simp
  have hc := the_same_actual_body_affine_first_jet_is_native_gauge_covariant S X
    a.val.val 0 b.val.val 0 F F' u.val hp h₀
  have hft : fixedPhysicalAtomRead S X (F.A 0) T := e.symm ▸ ht
  have hft' : fixedPhysicalAtomRead S X (F'.A 0) T' := e'.symm ▸ ht'
  have et : T = physicalBodyAffineValue S X a.val.val 0 F 0 :=
    (same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
      S X (F.A 0) T hft (F.C 0)).trans
      (same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
        S X (F.A 0) _ (native_body_affine_value_is_B2853_actual_fixed_read
          S X a.val.val 0 F 0) (F.C 0)).symm
  have et' : T' = physicalBodyAffineValue S X b.val.val 0 F' 0 :=
    (same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
      S X (F'.A 0) T' hft' (F'.C 0)).trans
      (same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
        S X (F'.A 0) _ (native_body_affine_value_is_B2853_actual_fixed_read
          S X b.val.val 0 F' 0) (F'.C 0)).symm
  apply (rowAction_iff S (arrowRead S u).1 T T' q).2
  intro v
  rw [et,et',(hc q v).1 0]
  exact same_conjugation S u.val X.frameChart q _

def ExpectedOriginalSummedSmoothCoreB3025 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
    sharpBodyTable S X value further B Ω →
    ∀ (u : ArrowCore S) (a a' : ConnCore S), coreArrow S u a a' →
    (∀ A A' : ASDConfiguration.SmoothSU2Connection S.bundle,
      A.val.val = coreConnection S a → A'.val.val = coreConnection S a' →
      ASDConfiguration.Intertwines S.bundle u.val A A') ∧
    ∀ b : Coefficients,
      (∀ᵐ q ∂S.measure, Ω a' b q = rowAction S (arrowRead S u).1 q (Ω a b q)) ∧
      ∀ D D' : ASDClosedGraph.TwoForm S.bundle,
        (readOriginalFullCurvature S D =ᵐ[S.measure] fun q => Ω a b q) →
        ((readOriginalFullCurvature S D' =ᵐ[S.measure] fun q => Ω a' b q) ↔
          ∀ᵐ q ∂S.measure, ∀ (v : Fin 2 → TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
            ASDAdjoint.AdjointFiber.toEnd _ (D' q v) (u.val.map q s) =
              u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (D q v) s))

theorem the_same_sharp_body_table_commutes_with_its_actual_native_core_arrows :
    ExpectedOriginalSummedSmoothCoreB3025.{u} := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro X value further B Ω hTable u a a' h
  have g := genuine_intertwines S u a a' h
  refine ⟨g,?_⟩
  intro b
  let c := fixedDivisor value (withActualGeometricValue B further)
  obtain ⟨A,T,H,hA,ht,_,_,hr,hs,_,_⟩ := hTable.2.2 a
  obtain ⟨A',T',H',hA',ht',_,_,hr',hs',_,_⟩ := hTable.2.2 a'
  have hAtom (i : ℕ) :
      ∀ᵐ q ∂S.measure, H' i q = rowAction S (arrowRead S u).1 q (H i q) := by
    filter_upwards [hr i,hr' i] with q hq hq'
    exact hq'.trans ((one_actual_atom S u a a' A A' hA hA' (g A A' hA hA') (X i)
      (T i) (T' i) (ht i) (ht' i) q).trans (congrArg (rowAction S (arrowRead S u).1 q) hq.symm))
  have hΩ := sum_row_transport (rowAction S (arrowRead S u).1) (fun i => b i / c i)
    H H' (Ω a b) (Ω a' b) (hs b) (hs' b) hAtom
  refine ⟨hΩ,?_⟩
  intro D D' hD
  have htensor (q : NativeP S) :
      readOriginalFullCurvature S D' q =
          rowAction S (arrowRead S u).1 q (readOriginalFullCurvature S D q) ↔
      ∀ (v : Fin 2 → TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (D' q v) (u.val.map q s) =
          u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (D q v) s) := by
    rw [rowAction_iff]
    constructor
    · intro he v s
      rw [he,physical_fiber_end]
      change u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (D q v)
          ((u.val.map q).symm (u.val.map q s))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    · intro he v
      apply Subtype.ext
      change ASDAdjoint.AdjointFiber.toEnd _ (D' q v) =
        ASDAdjoint.AdjointFiber.toEnd _ (physicalFiberAction S (arrowRead S u).1 q q (D q v))
      rw [physical_fiber_end]
      apply ContinuousLinearMap.ext
      intro s
      have hs₀ := he v ((u.val.map q).symm s)
      rw [ContinuousLinearEquiv.apply_symm_apply] at hs₀
      exact hs₀
  constructor
  · intro hD'
    filter_upwards [hD,hD',hΩ] with q hq hq' hφ
    exact (htensor q).mp (hq'.trans (hφ.trans
      (congrArg (rowAction S (arrowRead S u).1 q) hq.symm)))
  · intro hD'
    filter_upwards [hD,hD',hΩ] with q hq hq' hφ
    exact ((htensor q).mpr hq').trans
      ((congrArg (rowAction S (arrowRead S u).1 q) hq).trans hφ.symm)

private theorem joint_with_prescribed_source (S : ASDSetup.Raw.{u} disk ν omega)
    (hGeom : S.GeometryConditions) (hM : Measured S)
    (hDom : S.OriginalDomainGaugeAdmissionOutput) (u : S.Gauge) (a c : S.Configuration)
    (hReal : weakArrow S u a c) (an : ℕ → ConnCore S)
    (hAn : Tendsto (connRead S ∘ an) atTop (𝓝 a.val)) :
    ∃ (un : ℕ → ArrowCore S) (bc : ℕ → ConnCore S),
      (∀ n, coreArrow S (un n) (an n) (bc n)) ∧
      Tendsto (arrowRead S ∘ un) atTop (𝓝 u.val) ∧
      Tendsto (connRead S ∘ bc) atTop (𝓝 c.val) := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  let H := S.endGeometry
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let DE := S.nativeEnd
  let m := S.order
  let GCore := ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref DE m
  let CCore := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 (m-1)
  let CGraph := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (m-1)
  let Ad := ASDAdjoint.AdjointModel
  let AB := ASDDomains.coefficientBasis
  let AT := ASDAdjoint.CovariantTensor E 1
  let k := m - 1
  let ARead (T : AT) (i : ℕ) := CovariantSobolev.weightedJet Ad g Dref.val AB (fun _ => 1) T i
  have hTan := fun q : P => (hM.1 q).2.2.2
  have hEnd := hM.2
  obtain ⟨un,hu⟩ := EndGaugeClosureSequences.gaugeJetSet_sequence E H S.atlas g μ Aref DE m u
  obtain ⟨t,ht,htLim,hFormula⟩ := same_core_end_action_converges S hGeom hTan hEnd
    (fun a => (hM.1 a).1) u un hu a an hAn
  choose bn hbSmooth hbOrb hbValue using fun n =>
    smooth_native_displacement_has_actual_orbifold_lift S hGeom (un n).val (un n).property.2.1
      (un n).property.1 (an n).val.val (t n) (an n).property (ht n) (hFormula n)
  have hL : ∀ i, i < m → measured_limit μ 2 (fun n => ARead (bn n) i) := by
    intro i hi
    dsimp only [ARead]
    apply (same_adjoint_end_measured_slots S hTan hEnd (fun a => (hM.1 a).1) 1 bn hbSmooth i).mp
    have hEq : (fun n => CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g DE.val
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
      (fun q => ((ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL).compContinuousMultilinearMap (bn n q)) i) =
      (fun n => CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g DE.val
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (t n) i) := by
      funext n
      rw [← hbValue n]
    rw [hEq]
    exact htLim i hi
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hGeom.order_admissible
  have hBound (i : Fin (k+1)) : i.val < m := by
    have hi := i.isLt
    dsimp only [k] at hi
    omega
  choose L Llim hLim hRead using fun i : Fin (k+1) => hL i.val (hBound i)
  have hBMem (n : ℕ) (i : Fin (k+1)) : MemLp (ARead (bn n) i.val) 2 μ :=
    MemLp.ae_eq (hRead i n) (Lp.memLp (L i n))
  let bc (n : ℕ) : CCore := ⟨⟨bn n,hbSmooth n,hBMem n⟩,hbOrb n⟩
  let bL : ASDDomains.JetSpace μ 1 k := WithLp.toLp 2 Llim
  have hCGraph (i : Fin (k+1)) (n : ℕ) : (CGraph (bc n)).ofLp i = L i n := by
    apply Lp.ext
    exact ((hBMem n i).coeFn_toLp).trans (hRead i n).symm
  have hB : Tendsto (fun n => CGraph (bc n)) atTop (𝓝 bL) := by
    apply (PiLp.continuous_toLp 2 _ |>.tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro i
    exact (hLim i).congr (fun n => (hCGraph i n).symm)
  let B : S.Configuration := ⟨bL, isClosed_closure.mem_of_tendsto hB
    (Eventually.of_forall fun n => subset_closure (mem_range_self (bc n)))⟩
  have hPoint : ∀ n, coreArrow S (un n) (an n) (bc n) := by
    intro n
    change ∀ (q : P) (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
      let w := (un n).val
      let X := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w)
      let Y := EndHigherCovariantJets.endFirstTensor E H g DE.val X (un n).property.2.1
      ASDAdjoint.FrobeniusEnd.toEnd _ (Y q (fun _ => v)) s +
        ASDAdjoint.AdjointFiber.toEnd _ (bn n q (fun _ => v)) (w.map q s) =
          w.map q (ASDAdjoint.AdjointFiber.toEnd _ ((an n).val.val q (fun _ => v)) s)
    intro q v s w X D
    rw [show D q (fun _ => v) = _ from smooth_gauge_first_tensor_is_literal_native_connection
      S (un n).val (un n).property.2.1 q v]
    have h := hFormula n q v (w.map q s)
    dsimp only at h
    have hArg : ((un n).val.map q).symm (w.map q s) = s :=
      (w.map q).symm_apply_apply s
    rw [hArg] at h
    have hValue : ASDAdjoint.AdjointFiber.toEnd _ (bn n q (fun _ => v)) (w.map q s) =
        ASDAdjoint.FrobeniusEnd.toEnd _ (t n q (fun _ => v)) (w.map q s) := by
      rw [hbValue n]
      rfl
    rw [hValue,h]
    abel
  have hJoint : jointLimit S u a B := ⟨un,an,bc,hPoint,hu,hAn,hB⟩
  have hBack := jointLimit_intertwines S hGeom hDom u a B hJoint
  obtain ⟨_,act,_,_,hAct,_,_,_⟩ :=
    OriginalASDActualGaugeActionGivesItsLocalQuotientTopology.the_same_original_weak_gauge_action_is_affine_and_gives_its_local_quotient.{u,0}
      S hGeom hDom.gauge_action
  have hSame : B = c := ((hAct u a B).mp hBack).symm.trans ((hAct u a c).mp hReal)
  exact ⟨un,bc,hPoint,hu, hSame ▸ (show Tendsto (connRead S ∘ bc) atTop (𝓝 B.val) from hB)⟩

def ExpectedRetainedSharpBodyLimitB3025 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
    sharpBodyTable S X value further B Ω →
    S.GeometryConditions → Measured S → S.OriginalDomainGaugeAdmissionOutput →
    ∀ (b : Coefficients) (u : S.Gauge) (x x' : S.Configuration) (a : ℕ → ActualCore S)
      (d : PhysicalBodyRead S),
      weakArrow S u x x' →
      Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) →
      Tendsto (fun n => Ω (a n) b) atTop (𝓝 d) →
      ∃ (un : ℕ → ArrowCore S) (a' : ℕ → ConnCore S) (d' : PhysicalBodyRead S),
        (∀ n, coreArrow S (un n) (a n) (a' n)) ∧
        Tendsto (arrowRead S ∘ un) atTop (𝓝 u.val) ∧
        Tendsto (fun n => actualCoreOf S (a' n)) atTop (𝓝 x') ∧
        Tendsto (fun n => Ω (a' n) b) atTop (𝓝 d') ∧
        (∀ᵐ q ∂S.measure, d' q = rowAction S u.val.1 q (d q)) ∧
        ‖d'‖ = ‖d‖

theorem the_original_weak_arrow_transports_the_same_summed_body_limit_without_replacing_the_core_sequence :
    ExpectedRetainedSharpBodyLimitB3025.{u} := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro X value further B Ω hTable hGeom hM hDom b u x x' a d hu ha hd
  have hread : Tendsto (connRead S ∘ a) atTop (𝓝 x.val) :=
    (continuous_subtype_val.tendsto x).comp ha
  obtain ⟨un,a',hw,hu',ha'⟩ :=
    joint_with_prescribed_source S hGeom hM hDom u x x' hu a hread
  have hc (n : ℕ) := ((the_same_sharp_body_table_commutes_with_its_actual_native_core_arrows S
    X value further B Ω hTable (un n) (a n) (a' n) (hw n)).2 b).1
  obtain ⟨d',hd',hq,he⟩ :=
    strong_row_transport (fun n => rowAction S (arrowRead S (un n)).1)
      (rowAction S u.val.1) (fun n => Ω (a n) b) (fun n => Ω (a' n) b) d
      (rowAction_limit S u un hu') hc hd
  refine ⟨un,a',d',hw,hu',?_,hd',hq,he⟩
  exact Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.mpr ha'

end KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
