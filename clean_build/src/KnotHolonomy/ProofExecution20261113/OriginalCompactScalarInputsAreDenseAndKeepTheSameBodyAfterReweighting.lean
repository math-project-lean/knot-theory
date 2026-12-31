import KnotHolonomy.ProofExecution20261113.OriginalBothWeakSlicesAdmitTheirActualWeightedGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryGapIsFixedBeforeBothActualWeights
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open CovariantSobolev
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactScalarInputsAreDenseAndKeepTheSameBodyAfterReweighting

universe u

private theorem dense_and_twice_weighted :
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
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  let Good := fun (k : ℕ) (x : X 0 k) =>
    ∃ (a : Core 0 k) (R : ℝ), x.val = jet 0 k a ∧
      ∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0;
  (∀ k : ℕ, Dense {x : X 0 k | Good k x}) ∧
  (∀ (k : ℕ) (a : Core 0 k) (x : X 0 k), x.val = jet 0 k a →
    WPhys 0 k x (fun q => φ q • a.val.val q)) ∧
  ∀ (k : ℕ) (a : Core 0 k) (R : ℝ),
    (∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0) →
    ∃ c : Core 0 1,
      (∀ q : P, q.val ∉ originalCompletionCompactBody disk R → c.val.val q = 0) ∧
      (fun q => (φ q)⁻¹ • c.val.val q) = (fun q => φ q • a.val.val q) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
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
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc WPhys
    φ hReg TanMap AdjMap hTan hAdj Good
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  have hφ : S.EndWeightConditions (fun _ => True) :=
    ⟨hReg.1,
      KnotHolonomy.ContractRevision20261020.ASDDomains.positiveOrbifoldScalar_to_original
        S.bundle S.atlas hReg.2⟩
  have hs := hφ.1.1
  have ho := hφ.2
  refine ⟨?_,?_,?_⟩
  · intro k
    obtain ⟨R,t,q₀,_,hd,hopen,hread,htEq,hcont,_,hp₀,_⟩ :=
      OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hGeom
    have hstr :=
      (OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
        S hGeom).1
    have hD :=
      OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
        S hGeom hAdj hTan R t (fun _ => True) hopen hd hread htEq
        (fun e => (hcont e).1) (fun e => ⟨q₀ e,(hp₀ e).1⟩) hstr hReg k (X 0 k)
        (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 0 k)
    intro x
    refine closure_mono ?_ (hD x)
    rintro y ⟨a,r,hx,ha,_⟩
    exact ⟨a,r,hx,ha⟩
  · intro k a x hx
    have hx0 : (fun q => x.val 0 q) =ᵐ[μ]
        weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0 := by
      rw [hx]
      exact (a.val.property.2 0).coeFn_toLp
    filter_upwards [hx0] with q hq
    let C := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
      ad g q ASDDomains.coefficientBasis
    have he : x.val 0 q = C (a.val.val q) := by
      rw [hq,original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref a.val.val]
      apply PiLp.ext
      intro i
      exact one_mul _
    change CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis (fun _ => 1)
        (fun p => φ p • a.val.val p) q = φ q • x.val 0 q
    rw [he]
    refine Eq.trans ?_ (map_smul C (φ q) (a.val.val q))
    apply PiLp.ext
    intro i
    exact one_mul _
  · intro k a R hR
    let v : Tensor 0 := fun q => φ q • a.val.val q
    let b : Tensor 0 := fun q => φ q • v q
    have hb : SmoothTensor ad b :=
      original_smooth_scalar_mul_tensor E J _ hs 0 v
        (original_smooth_scalar_mul_tensor E J _ hs 0 _ a.val.property.1)
    have horb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 b :=
      original_orbifold_scalar_mul_tensor E S.atlas _ ho 0 v
        (original_orbifold_scalar_mul_tensor E S.atlas _ ho 0 _ a.property)
    have hsup (p : P) (hp : p.val ∉ originalCompletionCompactBody disk R) : b p = 0 := by
      dsimp only [b,v]
      rw [hR _ hp]
      apply ContinuousMultilinearMap.ext
      intro w
      change φ p • φ p • (0 : ASDAdjoint.Fiber E p) = 0
      have hzero : φ p • (0 : ASDAdjoint.Fiber E p) = 0 :=
        smul_zero (A := ASDAdjoint.Fiber E p) (φ p)
      exact (congrArg (fun y : ASDAdjoint.Fiber E p => φ p • y) hzero).trans hzero
    obtain ⟨z,hz⟩ :=
      OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
        S hGeom hAdj hTan b (originalCompletionCompactBody disk R)
        (original_completion_compact_body_isCompact disk R) hsup hb horb
    let c : Core 0 1 := ⟨⟨z.val.val,z.val.property.1,
      fun i => z.val.property.2 ⟨i.val,by omega⟩⟩,z.property⟩
    have hc : c.val.val = b := hz
    refine ⟨c,?_,?_⟩
    · rw [hc]
      exact hsup
    funext p
    rw [hc]
    exact inv_smul_smul₀ (hφ.1.2.1 p).1.ne' (v p)

private theorem inverse_on_body :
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
  let _J := S.adjoint;
  let _g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let _Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q, ‖j q 0‖ = 1) →
    ∀ τ : ℝ, ∃ B : ℝ, 0 < B ∧
      ∀ q : P, q.val ∈ originalCompletionCompactBody disk τ → 1 ≤ B * φ q := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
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
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom Tensor
    φ hReg j hj ho hu τ
  have hw :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hReg
  have hp (q : P) : 0 < φ q := (hw.2.2.1 q).1
  let ψ := fun p => (φ p)⁻¹
  have hψ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ := hw.2.1.inv₀ (fun p => (hp p).ne')
  have hInv : ASDDomains.OrbifoldScalar E S.atlas ψ :=
    same_full_positive_lift_supplies_the_same_inverse_weight S (fun s => by
      obtain ⟨f,hf,hfr,hfd,hfp,_⟩ := hw.2.2.2 s
      exact ⟨f,hf,hfr,hfd,hfp⟩)
  let v : Tensor 0 := fun p => ψ p • j p
  have hv : SmoothTensor ad v := original_smooth_scalar_mul_tensor E J _ hψ 0 _ hj
  have hvo : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v :=
    original_orbifold_scalar_mul_tensor E S.atlas _ hInv 0 _ ho
  obtain ⟨B,_,hB⟩ :=
    OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
      S hGeom 0 v hv hvo τ 0
  refine ⟨|B|+1,by positivity,?_⟩
  intro q hq
  let b := ASDDomains.coefficientBasis
  let C := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) ad g q b
  have he : weightedJet ad g Dref.val b (fun _ => 1) v 0 q = C (v q) := by
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref v]
    apply PiLp.ext
    intro i
    exact one_mul _
  have hb : (φ q)⁻¹ ≤ B := by
    have hs : ‖C (v q)‖ = ‖v q 0‖ :=
      original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g q (v q)
    have ht : ‖weightedJet ad g Dref.val b (fun _ => 1) v 0 q‖ ≤ B := (hB q hq).1
    rw [he,hs] at ht
    change ‖(φ q)⁻¹ • j q 0‖ ≤ _ at ht
    rw [norm_smul,hu,mul_one,Real.norm_of_nonneg (inv_nonneg.mpr (hp q).le)] at ht
    exact ht
  apply (div_le_iff₀ (hp q)).mp
  rw [one_div]
  exact hb.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))

theorem compact_scalar_inputs :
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
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  (
    let TanMap := Model 4 →L[ℝ] Model 4;
    let AdjMap := ad →L[ℝ] ad;
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    let Good := fun (k : ℕ) (x : X 0 k) =>
      ∃ (a : Core 0 k) (R : ℝ), x.val = jet 0 k a ∧
        ∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0;
    (∀ k : ℕ, Dense {x : X 0 k | Good k x}) ∧
    (∀ (k : ℕ) (a : Core 0 k) (x : X 0 k), x.val = jet 0 k a →
      WPhys 0 k x (fun q => φ q • a.val.val q)) ∧
    ∀ (k : ℕ) (a : Core 0 k) (R : ℝ),
      (∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0) →
      ∃ c : Core 0 1,
        (∀ q : P, q.val ∉ originalCompletionCompactBody disk R → c.val.val q = 0) ∧
        (fun q => (φ q)⁻¹ • c.val.val q) = (fun q => φ q • a.val.val q)) ∧
  (∀ (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q, ‖j q 0‖ = 1) →
    ∀ τ : ℝ, ∃ B : ℝ, 0 < B ∧
      ∀ q : P, q.val ∈ originalCompletionCompactBody disk τ → 1 ≤ B * φ q) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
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
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc WPhys
    φ hReg
  exact ⟨dense_and_twice_weighted S hGeom hReg, inverse_on_body S hGeom hReg⟩

private theorem checkedExpected :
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
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  (
    let TanMap := Model 4 →L[ℝ] Model 4;
    let AdjMap := ad →L[ℝ] ad;
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    let Good := fun (k : ℕ) (x : X 0 k) =>
      ∃ (a : Core 0 k) (R : ℝ), x.val = jet 0 k a ∧
        ∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0;
    (∀ k : ℕ, Dense {x : X 0 k | Good k x}) ∧
    (∀ (k : ℕ) (a : Core 0 k) (x : X 0 k), x.val = jet 0 k a →
      WPhys 0 k x (fun q => φ q • a.val.val q)) ∧
    ∀ (k : ℕ) (a : Core 0 k) (R : ℝ),
      (∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0) →
      ∃ c : Core 0 1,
        (∀ q : P, q.val ∉ originalCompletionCompactBody disk R → c.val.val q = 0) ∧
        (fun q => (φ q)⁻¹ • c.val.val q) = (fun q => φ q • a.val.val q)) ∧
  (∀ (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q, ‖j q 0‖ = 1) →
    ∀ τ : ℝ, ∃ B : ℝ, 0 < B ∧
      ∀ q : P, q.val ∈ originalCompletionCompactBody disk τ → 1 ≤ B * φ q) := compact_scalar_inputs.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCompactScalarInputsAreDenseAndKeepTheSameBodyAfterReweighting
