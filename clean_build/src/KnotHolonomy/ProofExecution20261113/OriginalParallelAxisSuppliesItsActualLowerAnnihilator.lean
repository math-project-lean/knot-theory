import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalCartanTransitionsHaveTheirActualGreenFlux
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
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

local instance (priority := high) actualLowerAxisBorelMain
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)


namespace KnotHolonomy.ProofExecution20261113.OriginalParallelAxisSuppliesItsActualLowerAnnihilator

universe u

theorem the_actual_parallel_axis_annihilates_the_low_range_and_both_cartan_columns :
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
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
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
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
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
  let M := Completion.Ambient disk;
  let H := KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule
    E J S.atlas g μ Aref Dref 0 1;
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1;
  let jet₁ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 1;
  let GradF := EuclideanSpace ℝ (Fin (4 * ASDDomains.coefficientDimension));
  let grad := fun (V : T) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1 p);
  let reads := fun (Dp Dm : H →L[ℝ] Lp GradF 2 μ) =>
    ∀ (a : Core₁) (v : H), v.val = jet₁ a → ∀ᵐ p : P ∂μ,
      Dp v p = (φ p)⁻¹ • grad (fun q => φ q • a.val.val q) p ∧
      Dm v p = φ p • grad (fun q => (φ q)⁻¹ • a.val.val q) p;
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ∃ (h : H) (yJ : Y),
    h.val.ofLp 0 = zeroY yJ ∧
    (∀ᵐ p : P ∂μ, zeroY yJ p = φ p • coef j p) ∧
    (∀ (Dp Dm : H →L[ℝ] Lp GradF 2 μ), reads Dp Dm → Dm h = 0) ∧
    ‖yJ‖ ^ 2 = (∫ p : P, φ p ^ 2 ∂μ) ∧
    0 < (∫ p : P, φ p ^ 2 ∂μ) ∧ yJ ≠ 0 ∧ yJ ∈ L.rangeᗮ ∧
  ∀ col : Bool → ℝ →L[ℝ] Y,
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) →
    ∀ e, inner ℝ yJ (col e 1) = 0 := by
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
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hAdj hTan μ Z
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ
  intro M H Core₁ jet₁ GradF grad reads c₀ hc₀ L hL
  letI : BorelSpace P := ⟨rfl⟩
  have ho : 4 ≤ S.order := hS.order_admissible
  let Core₀ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0
  let jet₀ := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0
  let a₁ : Core₁ := ⟨⟨c₀.val.val,c₀.val.property.1,
    fun i => c₀.val.property.2 ⟨i.val, by omega⟩⟩,c₀.property⟩
  let a₀ : Core₀ := ⟨⟨c₀.val.val,c₀.val.property.1,
    fun i => c₀.val.property.2 ⟨i.val, by omega⟩⟩,c₀.property⟩
  have hH : (H : Set (Jet 1)) = Native 1 :=
    KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace.sobolevSubmodule_carrier
      E J S.atlas g μ Aref Dref 0 1
  have hh : jet₁ a₁ ∈ H := by
    change jet₁ a₁ ∈ (H : Set (Jet 1))
    rw [hH]
    exact subset_closure (mem_range_self a₁)
  have hy : jet₀ a₀ ∈ Y := by
    change jet₀ a₀ ∈ (Y : Set (Jet 0))
    rw [hY]
    exact subset_closure (mem_range_self a₀)
  let h : H := ⟨jet₁ a₁,hh⟩
  let yJ : Y := ⟨jet₀ a₀,hy⟩
  let JT (V : T) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0
  have heq : h.val.ofLp 0 = zeroY yJ := by
    apply Lp.ext
    have ha : (fun p : P => h.val.ofLp 0 p) =ᵐ[μ] JT c₀.val.val :=
      (show MemLp (JT c₀.val.val) 2 μ from a₁.val.property.2 (0 : Fin 2)).coeFn_toLp
    have hb : (fun p : P => zeroY yJ p) =ᵐ[μ] JT c₀.val.val :=
      (show MemLp (JT c₀.val.val) 2 μ from a₀.val.property.2 (0 : Fin 1)).coeFn_toLp
    exact ha.trans hb.symm
  have hzero (p : P) : JT c₀.val.val p = φ p • coef j p := by
    rw [hc₀]
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) (fun q => φ q • j q) 0 p = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref]
    have he : CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b
        (φ p • j p) = φ p • coef j p := map_smul _ _ _
    rw [← he]
    apply PiLp.ext
    intro i
    exact one_mul _
  have hval : ∀ᵐ p : P ∂μ, zeroY yJ p = φ p • coef j p := by
    have hb : (fun p : P => zeroY yJ p) =ᵐ[μ] JT c₀.val.val :=
      (show MemLp (JT c₀.val.val) 2 μ from a₀.val.property.2 (0 : Fin 1)).coeFn_toLp
    filter_upwards [hb] with p hp
    exact hp.trans (hzero p)
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  let jet (V : T) := CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1
  obtain ⟨hunit,hpar,_,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile.the_same_original_axis_supplies_every_dual_cartan_time_profile
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom
  have hj1 (p : P) : jet j p = 0 := by
    change CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) j 1 p = 0
    rw [original_unweighted_native_smooth_jet_is_original_CFC_readout E J g A DA 0 j hj 1 p]
    have he : AdjointHigherCovariantJets.smoothJetTensor E J g A DA j hj 1 p = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      refine (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A DA j hj 1 p) v).trans ?_
      rw [actual_scalar_first_jet_is_native_derivative E J g A DA j p v,hpar]
      rfl
    rw [he,map_zero]
  have hKill (Dp Dm : H →L[ℝ] Lp GradF 2 μ) (hr : reads Dp Dm) : Dm h = 0 := by
    have hinv : (fun q : P => (φ q)⁻¹ • a₁.val.val q) = j := by
      funext p
      change (φ p)⁻¹ • c₀.val.val p = j p
      rw [hc₀]
      exact inv_smul_smul₀ (hPos p).ne' _
    apply Lp.ext
    filter_upwards [hr a₁ h rfl,Lp.coeFn_zero GradF 2 μ] with p hp hz
    change Dm h p = (0 : Lp GradF 2 μ) p
    have hg : grad j p = 0 := by
      change originalScalarGradientCoefficientIsometry _ (jet j p) = 0
      rw [hj1,map_zero]
    rw [hp.2,hinv,hg,smul_zero]
    exact hz.symm
  have innerY (x y : Y) : inner ℝ x y = inner ℝ (zeroY x) (zeroY y) := by
    change inner ℝ x.val y.val = _
    rw [PiLp.inner_apply]
    exact Fin.sum_univ_one _
  have hnorm : ‖yJ‖ ^ 2 = (∫ p : P, φ p ^ 2 ∂μ) := by
    rw [← real_inner_self_eq_norm_sq,innerY,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hval] with p hp
    rw [real_inner_self_eq_norm_sq,hp,norm_smul,hunit,Real.norm_of_nonneg (hPos p).le,mul_one]
  letI : Measure.IsOpenPosMeasure S.measure :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G S.metricData.metric S.measure hS.volume
  obtain ⟨U,readTime,p₀,_,_,hopen,hDesc,_,_,_,hp₀,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS
  have hp : 0 < μ (U false) := (hopen false).measure_pos μ
    ⟨ASDGeometry.endPoint G false (p₀ false) (hp₀ false).1,
      (hDesc false _).mpr ⟨p₀ false,(hp₀ false).1,by rw [(hp₀ false).2]; norm_num,rfl⟩⟩
  have hne : yJ ≠ 0 := by
    intro eq
    have h0 : zeroY yJ = 0 := by rw [eq]; rfl
    obtain ⟨p,_,ha,hb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
      (ae_restrict_of_ae (hval.and (Lp.coeFn_zero Z 2 μ)))
    have he : ‖zeroY yJ p‖ = φ p := by
      rw [ha,norm_smul,hunit,Real.norm_of_nonneg (hPos p).le,mul_one]
    rw [h0,show (0 : Lp Z 2 μ) p = 0 from hb,norm_zero] at he
    exact (hPos p).ne he
  have hmass : 0 < (∫ p : P, φ p ^ 2 ∂μ) := by
    rw [← hnorm]
    exact pow_pos (norm_pos_iff.mpr hne) 2
  obtain ⟨lower,Dp,Dm,_,_,hr,hgreen⟩ :=
    OriginalConjugatedScalarLaplacianHasItsActualMixedGreenPairing.the_same_actual_weighted_scalar_laplacian_pairing_is_its_conjugate_gradient_pairing
      S hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted L hL
  have hkill := hKill Dp Dm hr
  refine ⟨h,yJ,heq,hval,hKill,hnorm,hmass,hne,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [innerY,← heq]
    exact (hgreen x h).trans (by rw [hkill, inner_zero_right])
  · intro col hcol
    obtain ⟨Gc,_,_,hflux⟩ :=
      OriginalCartanTransitionsHaveTheirActualGreenFlux.the_same_actual_cartan_transitions_pair_with_every_negative_gradient_readout
        S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom Dp Dm hr col hcol
    intro e
    rw [real_inner_comm,innerY,← heq,← hflux,hkill,inner_zero_right]

end KnotHolonomy.ProofExecution20261113.OriginalParallelAxisSuppliesItsActualLowerAnnihilator
