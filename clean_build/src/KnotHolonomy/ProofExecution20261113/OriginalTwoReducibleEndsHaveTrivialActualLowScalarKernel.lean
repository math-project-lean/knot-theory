import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarGraphHasItsActualCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothExtendedScalarHasItsActualGlobalGreenEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakParallelGraphHasItsActualLocalNormLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedExtendedScalarLaplacianHasTrivialActualKernel
import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarVanishesFromItsActualLocalConstantNorms
import KnotHolonomy.ProofExecution20261113.OriginalReducibleEndHasInfiniteTailAndUniqueScalarConstant
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
import KnotHolonomy.ProofExecution20261113.OriginalFourBallL1GradientLimitIsTheActualConstantMean
import KnotHolonomy.ProofExecution20261113.OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedComplementPreservesNativeCoreConnectedness
import KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDBothActualEndsHaveInfiniteVolumeTails
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) trueEndsKernelOpenBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)
open private bounded_weight_mul_memLp bounded_bilinear_mul_memLp from KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarGraphHasItsActualCovariantGradient
open private local_chart_L2 lower_density_le_map chart_norm_limit norm_from_finite_coordinates opNorm_le_of_finite_orthonormal_columns scalarCoordinate_chain from KnotHolonomy.ProofExecution20261113.OriginalASDWeakParallelGraphHasItsActualLocalNormLimits
open private pull_ball_ae_const_to_actual_volume from KnotHolonomy.ProofExecution20261113.OriginalASDClosedExtendedScalarLaplacianHasTrivialActualKernel
open private ae_constant_of_locally_ae_constant from KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarVanishesFromItsActualLocalConstantNorms
open private constant_zero_of_infinite_tail from KnotHolonomy.ProofExecution20261113.OriginalReducibleEndHasInfiniteTailAndUniqueScalarConstant
open private actual_scalar_zero_and_first_jet_coordinates from KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
open private weightedJet_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoReducibleEndsHaveTrivialActualLowScalarKernel

universe u
private abbrev JVal (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

private theorem full_green_limit {P F H : Type} [MeasurableSpace P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure P) (f : ℕ → Lp F 2 μ) (d : ℕ → Lp F 2 μ) (g : ℕ → P → H)
    (z : Lp F 2 μ) (hf : Tendsto f atTop (𝓝 z)) (hd : Tendsto d atTop (𝓝 0))
    (hg : ∀ n, MemLp (g n) 2 μ)
    (hGreen : ∀ n, (∫ q, inner ℝ (d n q) (f n q) ∂μ) = ∫ q, ‖g n q‖ ^ 2 ∂μ) :
    Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0) := by
  let R (n : ℕ) := (hg n).toLp (g n)
  have he (n : ℕ) : inner ℝ (d n) (f n) = ‖R n‖ ^ 2 := by
    rw [L2.inner_def, hGreen, ← real_inner_self_eq_norm_sq (R n), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hg n).coeFn_toLp] with q hq
    change _ = inner ℝ ((hg n).toLp (g n) q) ((hg n).toLp (g n) q)
    rw [hq, real_inner_self_eq_norm_sq]
  have hsq : Tendsto (fun n => ‖R n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [he, inner_zero_left] using (hd.inner (𝕜 := ℝ) hf)
  have hn : Tendsto R atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt
  have hv (n : ℕ) : ‖R n‖ₑ = eLpNorm (g n) 2 μ :=
    (Lp.enorm_def _).trans (eLpNorm_congr_ae (hg n).coeFn_toLp)
  simpa only [hv, enorm_zero] using hn.enorm

theorem the_same_scalar_kernel_vanishes_on_the_actual_two_reducible_ends :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
    zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
    ∀ x : X, L x = 0 → x = 0
:= by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref b ad hS Adj Tan TanMap hTan μ Z
  intro T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted Δ
  intro L hL x hx
  letI : BorelSpace P := ⟨rfl⟩
  let aRef := β
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev E J S.atlas g μ Aref Dref degree k
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor E k
  let r := ASDDomains.coefficientDimension
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  let Jt (p k : ℕ) (T : Tensor p) : P → JVal r p k :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T k
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  have hφBound (q : P) : ‖φ q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (hPos q)]
    exact (hW.1.2.1 q).2
  let dφ (q : P) (i : Fin 4) := mvfderiv (𝓡 4) φ q (CovariantSobolev.metricFrame g q i)
  obtain ⟨region,readTime,_,_,hDisj,hopen,hread,_,hTimeM,hTime,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hS
  obtain ⟨B, hB, hbound⟩ : ∃ B : ℝ, 0 < B ∧
      originalScalarMetricUnitCoefficientBound g φ Set.univ B := by
    obtain ⟨B,hB,hBody⟩ := same_original_positive_full_axis_scalar_has_native_body_coefficients S hS
      φ hφ hPos (fun s => by
        obtain ⟨F,hFs,hf,_,hp,_⟩ := hReg.2.2.2 s
        exact ⟨F,hFs,hf,hp⟩) 3
    let δ := S.delta
    have htail (e : Bool) (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)) :
        S.weight (ASDGeometry.endPoint S.completion e z hz) = Real.exp (-δ e*z.2.val) := by
      have hh := hW.1.2.2.2 e z ht hz
      rw [if_pos trivial] at hh
      exact hh
    let M := max |δ false| |δ true|
    have hδ (e : Bool) : |δ e| ≤ M := by
      cases e
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hM : 0 ≤ M := (abs_nonneg (δ false)).trans (hδ false)
    refine ⟨B+M,add_pos_of_pos_of_nonneg hB hM,?_⟩
    intro q hq
    by_cases hqBody : q.val ∈ originalCompletionCompactBody disk 3
    · have hb := hBody q hqBody
      exact ⟨fun v hv => (hb.1 v hv).trans (le_add_of_nonneg_right hM),
        fun X Y hX hY hXX hYY => (hb.2 X Y hX hY hXX hYY).trans (le_add_of_nonneg_right hM)⟩
    · obtain ⟨e,z,htz,he⟩ := original_completion_outside_compact_body_on_original_open_end S.completion 3 (by norm_num) q hqBody
      have hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
        rw [he]
        exact q.property
      have hpoint : ASDGeometry.endPoint S.completion e z hz = q := Subtype.ext he
      have ht1 : 1 < z.2.val := lt_trans (by norm_num) htz
      have hfirst := original_actual_exponential_end_has_unit_native_differential_bound S.completion ν S.metricData hS.metric
        S.weight hW.1.1 e (δ e) (htail e) z ht1 hz
      have hsecond := original_actual_exponential_end_native_hessian_bound_from_body S.completion ν S.metricData hS.metric
        e (region e) (hopen e) (hread e) S.weight hW.1.1 (δ e) (htail e) B hBody z ht1 hz
      rw [hpoint] at hfirst hsecond
      constructor
      · intro v hv
        exact (hfirst v hv).trans ((hδ e).trans (le_add_of_nonneg_left hB.le))
      · intro X Y hX hY hXX hYY
        exact (hsecond X Y hX hY hXX hYY).trans (le_add_of_nonneg_right hM)
  obtain ⟨hdφ, _, _, hdφBound, _, _⟩ :=
    original_actual_normalized_weight_coefficients_measurable_bounded g hTan φ hφ hW.1.2.1 B hB.le hbound
  have hSmoothA : CovariantSobolev.SmoothTensor ad aRef :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J model Aref Dref aRef DA
  let readA (q : P) : JVal r 1 0 :=
    CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b (aRef q)
  have hA0Bound : MemLp readA ∞ μ := by
    obtain ⟨C,hC,hCb⟩ :=
      same_original_raw_actual_zeroJet_has_uniform_Linfty_jet_norm_bound S hS 1 S.order hS.order_admissible
    have hz : MemLp (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH) ∞ μ := by
      rw [memLp_iff]
      exact (hCb aH).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))
    have hw : MemLp φ ∞ μ := memLp_top_of_bound hφ.continuous.aestronglyMeasurable 1
      (Eventually.of_forall hφBound)
    have he : readA =ᵐ[μ] fun q => φ q •
        (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 S.order aH) q := by
      filter_upwards [hAWeighted] with q hq
      have hRead : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) aRef q = readA q := by
        simp [CovariantWeakSobolev.weightedTensor,readA,CFCMetricReadout.originalTensorReadout] <;> rfl
      exact hRead.symm.trans hq
    exact (memLp_congr_ae he).2 (hw.smul hz)
  obtain ⟨Aactual,hAc,_⟩ :=
    OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection.the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections
      S β hSmoothA
  let smoothA : E.SmoothConnection := ⟨A, by
    have hAeq : Aactual.val.val = A := hAc
    rw [← hAeq]
    exact Aactual.val.property⟩
  have hSmoothConnection : Aactual.val = smoothA := Subtype.ext hAc
  let Aphys : ASDConfiguration.SmoothSU2Connection E :=
    ⟨smoothA, hSmoothConnection ▸ Aactual.property⟩
  let V := Model 4
  let HasScalarLift (φ : P → ℝ) : Prop := ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s
    ∃ w : V → ℝ, ContDiffOn ℝ ∞ w (ASDGeometry.uniformizingSource G ν C.chart) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        w z.val = φ (ASDAdjoint.coverPoint ν C.chart z)
  have hProduct (φ : P → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
      (hLift : HasScalarLift φ) (T : Tensor 0) (hs : CovariantSobolev.SmoothTensor ad T)
      (ho : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T) :
      CovariantSobolev.SmoothTensor ad (fun q => φ q • T q) ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (fun q => φ q • T q) := by
    let a := originalRealScalarTensor φ
    -- B1490 uses this exact rank-zero product in its higher-order rule.
    obtain ⟨c,hcs,hco,hVal,_⟩ :=
      OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule.the_actual_real_adjoint_tensor_product_has_native_smoothness_and_exact_first_leibniz_rule
        S hS 0 0 a T (original_real_scalar_tensor_smooth φ hφ) hs
    have he : c = (fun q : P => φ q • T q) := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      let z : Fin 0 → Tan q := 0
      have hv : (Fin.append z z : Fin 0 → Tan q) = v := by
        funext i
        exact Fin.elim0 i
      change c q v = φ q • T q v
      exact (congrArg (fun w : Fin 0 → Tan q => c q w) hv.symm).trans
        ((hVal q z z).trans (congrArg (fun w => φ q • T q w) (Subsingleton.elim z v)))
    have hco' : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 c := by
      apply hco _ ho
      intro s
      obtain ⟨w,hw,hwRead⟩ := hLift s
      let pack := (continuousMultilinearCurryFin0 ℝ V ℝ).symm
      refine ⟨fun x => pack (w x),pack.toContinuousLinearEquiv.contDiff.comp_contDiffOn hw,?_⟩
      intro z v
      exact hwRead z
    exact ⟨he ▸ hcs,he ▸ hco'⟩
  have hWeightLift : HasScalarLift φ := by
    intro s
    obtain ⟨w,hs,hr,_⟩ := hReg.2.2.2 s
    exact ⟨w,hs,hr⟩
  let coreT (a : Core) : T := fun q => φ q • a.val.val q
  have hRegT (a : Core) :
      CovariantSobolev.SmoothTensor ad (coreT a) ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (coreT a) :=
    hProduct φ hφ hWeightLift a.val.val a.val.property.1 a.property
  let encX : X ≃ₜ W 0 2 := Homeomorph.setCongr hX
  let liftCore (a : Core) := encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a)
  let rA := ASDDomains.coefficientDimension
  let GradF := EuclideanSpace ℝ (Fin (4 * rA))
  let jet (v : T) := CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) v 1
  let iso := originalScalarGradientCoefficientIsometry rA
  let grad (v : T) (q : P) : GradF := iso (jet v q)
  let zero (v : T) := CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) v 0
  have hZeroCFC (v : T) (q : P) : zero v q = coef v q := by
    change CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) v 0 q = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g A DA v]
    apply PiLp.ext
    intro idx
    exact one_mul _
  have hZeroNorm (v : T) (q : P) : ‖zero v q‖ = ‖v q 0‖ := by
    rw [hZeroCFC]
    exact original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g q (v q)
  let zeroX := fun (w : X) => w.val.ofLp (0 : Fin 3)
  obtain ⟨mulW, _, hm⟩ := bounded_real_scalar_L2_multiplier μ (F := Z)
    φ hφ.continuous.measurable 1 zero_le_one hφBound
  have hZeroT (a : Core) : (fun q : P => mulW (zeroX (liftCore a)) q) =ᵐ[μ] zero (coreT a) := by
    have hc : (fun q : P => zeroX (liftCore a) q) =ᵐ[μ] Jt 0 0 a.val.val :=
      (a.val.property.2 (0 : Fin 3)).coeFn_toLp
    filter_upwards [hm (zeroX (liftCore a)), hc] with q hq hv
    change mulW (zeroX (liftCore a)) q = _
    change mulW (zeroX (liftCore a)) q = φ q • zeroX (liftCore a) q at hq
    rw [hq,hv,hZeroCFC]
    have he : Jt 0 0 a.val.val q = coef a.val.val q := by
      change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a.val.val 0 q = _
      rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref a.val.val]
      apply PiLp.ext
      intro idx
      exact one_mul _
    rw [he]
    exact (map_smul (CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b) (φ q) (a.val.val q)).symm
  have hDelta (a : Core) :
      (fun q : P => mulW (zeroY (L (liftCore a))) q) =ᵐ[μ] zero (Δ (coreT a)) := by
    filter_upwards [hm (zeroY (L (liftCore a))),hL a (liftCore a) rfl] with q hq hd
    change mulW (zeroY (L (liftCore a))) q = _
    change mulW (zeroY (L (liftCore a))) q = φ q • zeroY (L (liftCore a)) q at hq
    rw [hq,hd,smul_smul,mul_inv_cancel₀ (hNe q),one_smul,hZeroCFC] <;> rfl

  obtain ⟨lowerOp,_,hlowerOp⟩ :=
    actual_bounded_first_jet_lower_L2_operator μ r dφ hdφ B hB.le hdφBound
  have hRef (a : Core) : MemLp (Jt 0 1 (coreT a)) 2 μ := by
    have h0 : MemLp (Jt 0 0 a.val.val) 2 μ := a.val.property.2 (0 : Fin 3)
    have h1 : MemLp (Jt 0 1 a.val.val) 2 μ := a.val.property.2 (1 : Fin 3)
    let z := h0.toLp (Jt 0 0 a.val.val)
    have hmφ := hφ.continuous.measurable.aestronglyMeasurable (μ := μ)
    have hu := (bounded_weight_mul_memLp φ hmφ hφBound _ h1).add (Lp.memLp (lowerOp z))
    refine (memLp_congr_ae ?_).mp hu
    filter_upwards [hlowerOp z,h0.coeFn_toLp] with q hq hr
    change φ q • Jt 0 1 a.val.val q + lowerOp z q = _
    change lowerOp z q = scalarFirstJetProductLower r (dφ q) (z q) at hq
    change z q = Jt 0 0 a.val.val q at hr
    rw [hq,hr]
    exact (actual_scalar_weight_first_jet_coefficient_identity E J g Aref Dref φ hφ
      a.val.val a.val.property.1 q).symm
  have hMemZero (a : Core) : MemLp (zero (coreT a)) 2 μ :=
    (memLp_congr_ae (hZeroT a)).mp (Lp.memLp _)
  have hMemDelta (a : Core) : MemLp (zero (Δ (coreT a))) 2 μ :=
    (memLp_congr_ae (hDelta a)).mp (Lp.memLp _)
  have hGradM0 (a : Core) : MemLp (grad (coreT a)) 2 μ := by
    let C := originalCFCOneFormCommutatorBilinear rA b
    have hco : MemLp (coef (coreT a)) 2 μ :=
      (memLp_congr_ae (Eventually.of_forall (hZeroCFC (coreT a)))).mp (hMemZero a)
    have hc := bounded_bilinear_mul_memLp C readA (coef (coreT a)) hA0Bound hco
    have hj : MemLp (jet (coreT a)) 2 μ := by
      refine (memLp_congr_ae ?_).mp (hc.add (hRef a))
      refine Eventually.of_forall fun q => ?_
      have hh : jet (coreT a) q - Jt 0 1 (coreT a) q = C (readA q) (coef (coreT a) q) :=
        (congrArg₂ (fun X Y => X-Y)
          (original_unweighted_native_smooth_jet_is_original_CFC_readout E J g A DA 0
            (coreT a) (hRegT a).1 1 q)
          (original_unweighted_native_smooth_jet_is_original_CFC_readout E J g Aref Dref 0
            (coreT a) (hRegT a).1 1 q)).trans
        (original_actual_scalar_first_CFC_jet_difference_is_same_fixed_bilinear_value
          E J g Aref Dref β DA (coreT a) (hRegT a).1 q)
      exact (sub_eq_iff_eq_add.mp hh).symm
    exact iso.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hj
  have hs0 : CovariantSobolev.SmoothTensor ad (0 : T) :=
    CovariantSobolev.SmoothTensor_zero ad (0 : ℕ)
  have hz0 (k : ℕ) : CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) (0 : T) k = 0 := by
    have hh := weightedJet_smul E J g A DA (0 : T) hs0 (0 : ℝ) k
    simpa only [zero_smul] using hh
  have hZero0 : zero 0 = 0 := hz0 0
  have hGrad0 : grad 0 = 0 := by
    funext q
    change iso (jet 0 q) = 0
    rw [show jet 0 = 0 from hz0 1]
    exact map_zero _
  have hGreen :=
    OriginalASDSmoothExtendedScalarHasItsActualGlobalGreenEnergy.the_same_smooth_extended_scalar_obeys_the_global_native_green_energy
      S hTan hS Aphys DA region readTime hopen hDisj hread hTime (fun e => (hTimeM e).2)
  have hactual (a : Core) :
      (∫ q, inner ℝ (mulW (zeroY (L (liftCore a))) q) (mulW (zeroX (liftCore a)) q) ∂μ) =
        ∫ q, ‖grad (coreT a) q‖^2 ∂μ := by
    have hpair : (fun q => inner ℝ (mulW (zeroY (L (liftCore a))) q) (mulW (zeroX (liftCore a)) q))
        =ᵐ[μ] (fun q => inner ℝ (zero (Δ (coreT a)) q) (zero (coreT a) q)) := by
      filter_upwards [hDelta a,hZeroT a] with q hq he
      exact congrArg₂ (inner ℝ) hq he
    have hi := (L2.integrable_inner (𝕜 := ℝ)
      (mulW (zeroY (L (liftCore a)))) (mulW (zeroX (liftCore a)))).congr hpair
    have hAux := hGreen (coreT a) 0 0 (hRegT a).1 (hRegT a).2
    let cut := fun q : P =>
      if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
    let C : T := fun q => cut q • (0 : T) q
    let V₀ : T := coreT a + (0 : ℝ) • C
    have hStep0 : C = (0 : T) := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      change cut q • (0 : Adj q) = 0
      rw [smul_zero]
    have hT0 : V₀ = coreT a := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      change coreT a q v + (0 : ℝ) • C q v = coreT a q v
      rw [zero_smul, add_zero]
    have hζ : ∀ q ∈ region false, ‖zero (0 : T) q‖ ≤ 1 := by
      intro q _
      rw [hZero0]
      simp
    have hC : ∀ q : P, ‖(0 : T) q 0‖ ≤ 1 := by
      intro q
      change ‖(0 : Adj q)‖ ≤ 1
      rw [norm_zero]
      exact zero_le_one
    have hc0 : MemLp (zero 0) ∞ μ := by rw [hZero0]; exact MemLp.zero
    have hg0 : MemLp (grad 0) 2 μ := by rw [hGrad0]; exact MemLp.zero
    have hRead :
        CovariantSobolev.SmoothTensor ad C →
        CovariantSobolev.SmoothTensor ad V₀ →
        (∀ q : P, ‖C q 0‖ ≤ 1) →
        MemLp (zero C) ∞ μ → MemLp (grad C) 2 μ →
        MemLp (grad V₀) 2 μ → MemLp (zero (Δ V₀)) 2 μ →
        Integrable (fun q => inner ℝ (zero (Δ V₀) q) (zero V₀ q)) μ →
        (∫ q, inner ℝ (zero (Δ V₀) q) (zero V₀ q) ∂μ) =
          ∫ q, ‖grad V₀ q‖^2 ∂μ := by
      intro hsC hsV hC1 h0C h1C h1V hΔV hip
      exact (hAux hsC hsV hζ hC1 (hMemZero a) (hGradM0 a) h0C h1C h1V hΔV hip).2.2
    rw [hT0, hStep0] at hRead
    exact (integral_congr_ae hpair).trans
      (hRead hs0 (hRegT a).1 hC hc0 hg0 (hGradM0 a) (hMemDelta a) hi)
  let wx : P → Z := fun q : P => φ q • zeroX x q
  have hZBase : MemLp wx 2 μ := (memLp_congr_ae (hm (zeroX x))).mp (Lp.memLp _)
  have hTwo (tN : ℕ → Core) (ht : Tendsto (fun n => liftCore (tN n)) atTop (𝓝 x)) :
      Tendsto (fun n => eLpNorm (zero (coreT (tN n)) - wx) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (grad (coreT (tN n))) 2 μ) atTop (𝓝 0) := by
    have hcX : Continuous zeroX :=
      (PiLp.continuous_apply (p := 2) (β := fun j : Fin 3 =>
        Lp (CovariantSobolev.JetValue (n := 4) (r := rA) 0 j.val) 2 μ) (0 : Fin 3)).comp
        continuous_subtype_val
    have hcY : Continuous zeroY :=
      (PiLp.continuous_apply (p := 2) (β := fun j : Fin 1 =>
        Lp (CovariantSobolev.JetValue (n := 4) (r := rA) 0 j.val) 2 μ) (0 : Fin 1)).comp
        continuous_subtype_val
    let f := fun n => mulW (zeroX (liftCore (tN n)))
    let d := fun n => mulW (zeroY (L (liftCore (tN n))))
    let z := mulW (zeroX x)
    have hf : Tendsto f atTop (𝓝 z) := (mulW.continuous.comp hcX).continuousAt.tendsto.comp ht
    have hd : Tendsto d atTop (𝓝 0) := by
      have hh : Tendsto d atTop (𝓝 (mulW (zeroY (L x)))) :=
        (mulW.continuous.comp (hcY.comp L.continuous)).continuousAt.tendsto.comp ht
      rw [hx,show zeroY 0 = 0 from rfl,map_zero] at hh
      exact hh
    constructor
    · have he (n : ℕ) : ‖f n - z‖ₑ = eLpNorm (zero (coreT (tN n)) - wx) 2 μ := by
        refine (Lp.enorm_def _).trans (eLpNorm_congr_ae ?_)
        exact (Lp.coeFn_sub (f n) z).trans ((hZeroT (tN n)).sub (hm (zeroX x)))
      simpa only [sub_self,enorm_zero,he] using (hf.sub (tendsto_const_nhds (x := z))).enorm
    · exact full_green_limit μ f d (fun n => grad (coreT (tN n))) z hf hd
        (fun n => hGradM0 (tN n)) (fun n => hactual (tN n))
  have hDense : DenseRange liftCore :=
    original_core_dense_in_carrier E J S.atlas g μ Aref Dref 0 2 X encX
  obtain ⟨seq,hseq,hlim⟩ := mem_closure_iff_seq_limit.mp (hDense x)
  choose tN htN using hseq
  have hCoreLimit : Tendsto (fun n => liftCore (tN n)) atTop (𝓝 x) := by
    simpa only [htN] using hlim
  let TN := fun n => coreT (tN n)
  have hT (n : ℕ) : CovariantSobolev.SmoothTensor ad (TN n) := (hRegT (tN n)).1
  have hGradM (n : ℕ) : MemLp (grad (TN n)) 2 μ := hGradM0 (tN n)
  have hZN (n : ℕ) : MemLp (zero (TN n)) 2 μ := hMemZero (tN n)
  have hDiffMem (n : ℕ) : MemLp (zero (TN n) - wx) 2 μ := (hZN n).sub hZBase
  obtain ⟨hDiffL,hGradL⟩ := hTwo tN hCoreLimit
  have hCharts :
    ∀ a : P,
      let e := extChartAt (𝓡 4) a;
      let center := e a;
      ∃ r : ℝ, 0 < r ∧
        let B := Metric.ball center r;
        let C := Metric.closedBall center r;
        let μB := (volume : Measure (Model 4)).restrict B;
        let v := fun z : Model 4 => ‖wx (e.symm z)‖ ^ 2;
        let vN := fun (n : ℕ) (z : Model 4) => ‖TN n (e.symm z) 0‖ ^ 2;
        C ⊆ e.target ∧
        Integrable v μB ∧
        (∀ n, ContDiffOn ℝ ∞ (vN n) C) ∧
        Tendsto (fun n => ∫ z : Model 4, |vN n z - v z| ∂μB) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ z : Model 4, ‖fderivWithin ℝ (vN n) C z‖ ∂μB) atTop (𝓝 0) := by
    intro a e center
    let ρ := AdjointCoordinateDensity.density S.completion g a
    let lower := ρ center / 2
    have hTarget : IsOpen e.target := isOpen_extChartAt_target a
    have hCenter : center ∈ e.target := mem_extChartAt_target a
    have hρ := AdjointCoordinateDensity.density_contDiffOn (G := S.completion) g a
    have hρCenter : 0 < ρ center :=
      AdjointCoordinateDensity.density_pos (G := S.completion) g a center hCenter
    let V := e.target ∩ ρ ⁻¹' Ioi lower
    have hVOpen : IsOpen V := hρ.continuousOn.isOpen_inter_preimage hTarget isOpen_Ioi
    have hVCenter : center ∈ V := ⟨hCenter, half_lt_self hρCenter⟩
    obtain ⟨r₀,hr₀,hrV⟩ := Metric.mem_nhds_iff.mp (hVOpen.mem_nhds hVCenter)
    refine ⟨r₀ / 2,half_pos hr₀,?_⟩
    intro B C μB v vN
    have hBC : B ⊆ C := Metric.ball_subset_closedBall
    have hCV : C ⊆ V := Metric.closedBall_subset_ball (half_lt_self hr₀) |>.trans hrV
    have hC : C ⊆ e.target := fun _ hz => (hCV hz).1
    have hB : B ⊆ e.target := hBC.trans hC
    have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
    refine ⟨hC,?_⟩

    let m : Measure (Model 4) := volume
    let η := Measure.map e (μ.restrict e.source)
    let κ : ℝ≥0∞ := ENNReal.ofReal lower
    have hκ₀ : κ ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hρCenter)).ne'
    have hκ : κ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hη : η = (m.restrict e.target).withDensity (fun z => ENNReal.ofReal (ρ z)) :=
      AdjointCoordinateDensity.metricVolume_map_density (G := S.completion) g a μ hS.volume
    have hmη : μB ≤ κ⁻¹ • η := by
      rw [hη]
      exact lower_density_le_map m hBm hB hκ₀ hκ (fun z hz =>
        ENNReal.ofReal_le_ofReal (hCV (hBC hz)).2.le)
    have hInv : AEMeasurable e.symm η := by
      rw [hη]
      exact ((continuousOn_extChartAt_symm (I := 𝓡 4) a).aemeasurable hTarget.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hMap : Measure.map e.symm η = μ.restrict e.source := by
      have hChart : AEMeasurable e (μ.restrict e.source) :=
        MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := S.completion) a μ
      rw [AEMeasurable.map_map_of_aemeasurable hInv hChart]
      have heq : e.symm ∘ e =ᵐ[μ.restrict e.source] id := by
        filter_upwards [ae_restrict_mem (μ := μ) ((isOpen_extChartAt_source a).measurableSet)] with q hq
        exact e.left_inv hq
      rw [Measure.map_congr heq,Measure.map_id]
    let R := κ⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal
    have hκInv : κ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hκ₀
    have hR : R ≠ ⊤ := by
      apply ENNReal.rpow_ne_top_of_nonneg _ hκInv
      positivity
    have hRH (F : Type) [NormedAddCommGroup F] {f : P → F} (hf : MemLp f 2 μ) :
        MemLp (f ∘ e.symm) 2 μB ∧ eLpNorm (f ∘ e.symm) 2 μB ≤ R * eLpNorm f 2 μ :=
      local_chart_L2 hκInv hmη hInv hMap hf

    let f := wx ∘ e.symm
    let fN := fun n => zero (TN n) ∘ e.symm
    let gN := fun n => grad (TN n) ∘ e.symm
    have hf : MemLp f 2 μB := (hRH Z hZBase).1
    have hfn (n : ℕ) : MemLp (fN n) 2 μB := (hRH Z (hZN n)).1
    have hgn (n : ℕ) : MemLp (gN n) 2 μB := (hRH GradF (hGradM n)).1
    have hfLim : Tendsto (fun n => eLpNorm (fN n - f) 2 μB) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_const_mul hR).continuousAt.tendsto.comp hDiffL
      have hBnd : Tendsto (fun n => R * eLpNorm (zero (TN n) - wx) 2 μ)
          atTop (𝓝 0) := by simpa only [Function.comp_def,mul_zero] using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hBnd (fun _ => bot_le)
        (fun n => (hRH Z (hDiffMem n)).2)
    have hgLim : Tendsto (fun n => eLpNorm (gN n) 2 μB) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_const_mul hR).continuousAt.tendsto.comp hGradL
      have hBnd : Tendsto (fun n => R * eLpNorm (grad (TN n)) 2 μ) atTop (𝓝 0) := by
        simpa only [Function.comp_def,mul_zero] using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hBnd (fun _ => bot_le)
        (fun n => (hRH GradF (hGradM n)).2)

    let sN := fun n (q : P) => (TN n) q 0
    let F := fun n (q : P) => ‖sN n q‖ ^ 2
    have hMetric (n : ℕ) :
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (F n) ∧
        ∀ q : P, ∀ w : Tan q,
          mvfderiv (𝓡 4) (F n) q w =
            2 * inner ℝ (DA.val (sN n) q w) (sN n q) := by
      have hs := original_smooth_scalar_tensor_has_smooth_native_section E J (TN n) (hT n)
      have hh :=
        OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct.same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing
          S Aphys DA (sN n) (sN n) hs hs
      simp only [real_inner_self_eq_norm_sq] at hh
      refine ⟨hh.1,?_⟩
      intro q w
      rw [hh.2]
      rw [real_inner_comm (sN n q)]
      ring
    have hSmooth (n : ℕ) : ContDiffOn ℝ ∞ (vN n) C :=
      (((hMetric n).1.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a)).contDiffOn).mono hC
    have hDiffMeas (n : ℕ) : AEStronglyMeasurable
        (fun z => ‖fderivWithin ℝ (vN n) C z‖) μB := by
      have hU : UniqueDiffOn ℝ C := uniqueDiffOn_convex (convex_closedBall center (r₀ / 2))
        ((Metric.nonempty_ball.mpr (half_pos hr₀)).mono Metric.ball_subset_interior_closedBall)
      exact (((hSmooth n).continuousOn_fderivWithin hU (by simp)).norm.mono hBC).aestronglyMeasurable hBm
    have hGram : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ C, ∀ i : Fin 4,
        (chartMetric g a z) i i ≤ M := by
      classical
      let ϕ := fun z => ∑ i : Fin 4, |(chartMetric g a z) i i|
      have hϕ : ContinuousOn ϕ C := by
        apply continuousOn_finsetSum _ fun i _ => ?_
        exact ((ChartMetricCoefficients.chartMetric_smooth g a i i).continuousOn.mono hC).abs
      obtain ⟨M,hM⟩ := (isCompact_closedBall center (r₀ / 2)).bddAbove_image hϕ
      refine ⟨max 0 M,le_max_left _ _,?_⟩
      intro z hz i
      have hsum : |(chartMetric g a z) i i| ≤ ϕ z :=
        Finset.single_le_sum (f := fun j : Fin 4 => |(chartMetric g a z) j j|)
          (fun j _ => abs_nonneg ((chartMetric g a z) j j)) (Finset.mem_univ i)
      exact ((le_abs_self _).trans hsum).trans
        ((hM (mem_image_of_mem ϕ hz)).trans (le_max_right _ _))
    obtain ⟨M,hM,hGramBound⟩ := hGram
    let K₁ := (4 : ℝ) * (rA : ℝ)
    have hNativeNorm (n : ℕ) (q : P) (w : PhysicalTangent g q) :
        ‖DA.val (sN n) q (toNative g q w)‖ ≤ K₁ * ‖grad (TN n) q‖ * ‖w‖ := by
      let eM := CFCMetricReadout.originalMetricONB g q
      let Dₙ : PhysicalTangent g q →L[ℝ] ASDAdjoint.Fiber E q :=
        (DA.val (sN n) q).comp (toNativeCL g q).toContinuousLinearMap
      have hL (j : Fin 4) : ‖Dₙ (eM j)‖ ≤ (rA : ℝ) * ‖grad (TN n) q‖ := by
        let CFC := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
        have he : toNative g q (eM j) = metricFrame g q j := by
          have h := congrFun (CFCMetricReadout.originalMetricONB_full_value g q) j
          exact (congrArg (toNative g q) h).trans ((toNative g q).apply_symm_apply _)
        have hcoord (k : Fin rA) : ‖CFC (Dₙ (eM j)) k‖ ≤ ‖grad (TN n) q‖ := by
          let i : CovariantSobolev.JetIndex (n := 4) (r := rA) 0 1 := (fun _ => j,k)
          have hRead := (actual_scalar_zero_and_first_jet_coordinates E J g DA.val (TN n) q).2 i
          change ‖CFC (DA.val (sN n) q (toNative g q (eM j))) k‖ ≤ _
          rw [he]
          change jet (TN n) q i = CFC (DA.val (sN n) q (metricFrame g q j)) k at hRead
          rw [← hRead]
          exact (PiLp.norm_apply_le (jet (TN n) q) i).trans_eq
            ((originalScalarGradientCoefficientIsometry rA).norm_map (jet (TN n) q)).symm
        calc
          ‖Dₙ (eM j)‖ = ‖CFC (Dₙ (eM j))‖ := (CFC.norm_map _).symm
          _ ≤ _ := by simpa only [Fintype.card_fin] using norm_from_finite_coordinates _ hcoord
      have hb := opNorm_le_of_finite_orthonormal_columns eM Dₙ (by positivity) hL
      exact (Dₙ.le_opNorm w).trans (mul_le_mul_of_nonneg_right
        (by simpa [K₁, mul_assoc] using hb) (norm_nonneg _))

    let K₂ := 4 * (2 * K₁ * Real.sqrt M)
    have hK₂ : 0 ≤ K₂ := by dsimp [K₂,K₁]; positivity
    have hDerivative (n : ℕ) : ∀ᵐ z ∂μB, 0 ≤ ‖fderivWithin ℝ (vN n) C z‖ ∧
        ‖fderivWithin ℝ (vN n) C z‖ ≤ K₂ * (‖fN n z‖ * ‖gN n z‖) := by
      filter_upwards [ae_restrict_mem (μ := m) hBm] with z hz
      have hzE : z ∈ e.target := hB hz
      let q := e.symm z
      have hCnhds : C ∈ 𝓝 z := mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hBC
      refine ⟨norm_nonneg _,?_⟩
      rw [fderivWithin_of_mem_nhds hCnhds]
      let J := EuclideanSpace.basisFun (Fin 4) ℝ
      have hCol (i : Fin 4) : ‖fderiv ℝ (vN n) z (J i)‖ ≤
          (2 * K₁ * Real.sqrt M) * (‖sN n q‖ * ‖grad (TN n) q‖) := by
        let w : PhysicalTangent g q := (toNative g q).symm (chartFrame a z i)
        have hw : ‖w‖ ≤ Real.sqrt M := by
          have h := norm_sq_eq_g g q w
          have h₀ : ‖w‖ ^ 2 = (chartMetric g a z) i i := by
            change ‖w‖ ^ 2 = g.tensor q (chartFrame a z i) (chartFrame a z i)
            have hwval : w.val = chartFrame a z i := rfl
            simpa only [hwval] using h
          exact (Real.le_sqrt (norm_nonneg _) hM).2 (h₀.le.trans (hGramBound z (hBC hz) i))
        have hi : nativeChartCoordinateField (𝓡 4) a (J i) q = chartFrame a z i := by
          rw [nativeChartCoordinateField_inverseChart (𝓡 4) a (J i) hzE]
          rfl
        have hchain := scalarCoordinate_chain (G := S.completion) a (F n) z hzE
          ((hMetric n).1.mdifferentiableAt (by simp)) (J i)
        rw [hi,(hMetric n).2] at hchain
        change 2 * inner ℝ (DA.val (sN n) q (chartFrame a z i)) (sN n q) =
          fderiv ℝ (vN n) z (J i) at hchain
        rw [← hchain, norm_mul]
        have hd : ‖DA.val (sN n) q (chartFrame a z i)‖ ≤
            K₁ * ‖grad (TN n) q‖ * Real.sqrt M := by
          have hb := hNativeNorm n q w
          have he : toNative g q w = chartFrame a z i := (toNative g q).apply_symm_apply _
          rw [he] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left hw (by dsimp [K₁]; positivity))
        calc
          _ ≤ ‖(2 : ℝ)‖ * (‖DA.val (sN n) q (chartFrame a z i)‖ * ‖sN n q‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
          _ ≤ ‖(2 : ℝ)‖ * ((K₁ * ‖grad (TN n) q‖ * Real.sqrt M) * ‖sN n q‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by norm_num; ring
      have hL := opNorm_le_of_finite_orthonormal_columns J (fderiv ℝ (vN n) z)
        (by dsimp [K₁]; positivity) hCol
      simpa only [Fintype.card_fin, Nat.cast_ofNat, ← mul_assoc, K₂, fN, gN,
        Function.comp_apply, hZeroNorm, q, sN] using hL

    have hLimit := chart_norm_limit hf hfn hgn hfLim hgLim hDiffMeas hK₂ hDerivative
    refine ⟨?_,hSmooth,?_,hLimit.2.2⟩
    · simpa only [f,Function.comp_apply,hZeroNorm,v] using hLimit.1
    · simpa only [f,fN,Function.comp_apply,hZeroNorm,v,vN] using hLimit.2.1
  have hBlowup : PreconnectedSpace (GlobalBlowup disk) :=
    (OriginalCompactNativeBlowupIsConnectedOverItsActualPuncturedShell.same_actual_global_blowup_is_connected_over_the_same_shell disk).2.2.2.2
  have hConn : PreconnectedSpace P :=
    (OriginalASDCompletedComplementPreservesNativeCoreConnectedness.same_native_completion_and_deleted_axis_are_preconnected_from_the_actual_core S hBlowup).2.2.2
  have hLocal : ∀ a : P, ∃ (U : Set P) (c : ℝ), IsOpen U ∧ a ∈ U ∧
      ∀ᵐ q ∂(μ.restrict U), ‖wx q‖ = c := by
    intro a
    let e := extChartAt (𝓡 4) a
    let center := e a
    let f := fun q : P => ‖wx q‖
    let v := fun z : Model 4 => (f (e.symm z)) ^ 2
    let vN := fun n (z : Model 4) => ‖TN n (e.symm z) 0‖ ^ 2
    obtain ⟨radius,hr,hC,hInt,hSmooth,hVal,hGrad⟩ := hCharts a
    let B := Metric.ball center radius
    let m := (volume : Measure (Model 4)).restrict B
    let avg := (∫ z, v z ∂m) / (m Set.univ).toReal
    have hMean : v =ᵐ[m] fun _ => avg :=
      (OriginalFourBallL1GradientLimitIsTheActualConstantMean.same_ball_L1_limit_with_vanishing_gradient_is_its_constant_mean
        center radius hr).2.2 v vN hInt hSmooth hVal hGrad
    have hNorm : ∀ᵐ z ∂m, f (e.symm z) = Real.sqrt avg := by
      filter_upwards [hMean] with z hz
      have hs := congrArg Real.sqrt hz
      change Real.sqrt (‖wx (e.symm z)‖ ^ 2) = Real.sqrt avg at hs
      rw [Real.sqrt_sq (norm_nonneg _)] at hs
      exact hs
    obtain ⟨U,hU,ha,hq⟩ := pull_ball_ae_const_to_actual_volume S.completion g μ hS.volume f a radius
      (Real.sqrt avg) hr (Metric.ball_subset_closedBall.trans hC) hNorm
    exact ⟨U,Real.sqrt avg,hU,ha,hq⟩
  letI : PreconnectedSpace P := hConn
  letI : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
  letI : BorelSpace P := ⟨rfl⟩
  letI : Measure.IsOpenPosMeasure S.measure :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G S.metricData.metric S.measure hS.volume
  obtain ⟨a, hAe⟩ := ae_constant_of_locally_ae_constant S.measure
    (fun q : P => ‖wx q‖) hLocal
  obtain ⟨_, hTail⟩ :=
    OriginalASDBothActualEndsHaveInfiniteVolumeTails.each_same_original_physical_end_tail_has_infinite_volume
      S hS region readTime hopen hread hTime (fun e => (hTimeM e).2)
  let C := {q : P | q ∈ region true ∧ 3 ≤ readTime true q}
  have hC : MeasurableSet C ∧ μ C = ⊤ := hTail true 3
  have hCBound : ∀ᵐ q ∂(μ.restrict C), |a| ≤ ‖zeroX x q‖ := by
    filter_upwards [hAe.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le] with q hq
    calc
      |a| = ‖wx q‖ := by rw [← hq,abs_of_nonneg (norm_nonneg _)]
      _ ≤ ‖zeroX x q‖ := by
        change ‖φ q • zeroX x q‖ ≤ _
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφBound q)
  have ha : a = 0 := constant_zero_of_infinite_tail μ C hC.2 (zeroX x) a hCBound
  have hzb : zeroX x = 0 := by
    apply Lp.ext
    filter_upwards [hAe,Lp.coeFn_zero Z 2 μ] with q hq hz
    have hh : φ q • zeroX x q = 0 := norm_eq_zero.mp (hq.trans ha)
    exact ((smul_eq_zero.mp hh).resolve_left (hNe q)).trans hz.symm
  have hfaith := AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 0 2 hS.volume
  apply encX.injective
  apply hfaith
  exact hzb

end KnotHolonomy.ProofExecution20261113.OriginalTwoReducibleEndsHaveTrivialActualLowScalarKernel
