import KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes
import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder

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

local instance (priority := high) actualColumnBorel95Main
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)
namespace KnotHolonomy.ProofExecution20261113.OriginalParallelCartanEndsHaveTheirActualLowColumns
universe u
open private parallelTrace from KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes
open private constant_open_scalar_jets from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets
open OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget

def ExpectedActualTwoLowCartanColumns : Prop :=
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
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j : T),
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ∃ col : Bool → ℝ →L[ℝ] Y,
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q)

theorem the_two_parallel_cartan_transitions_supply_their_actual_normalized_columns :
    ExpectedActualTwoLowCartanColumns.{u} := by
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
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA j hj hOrb hj0 hCom Δ
  intro L hL
  letI : BorelSpace P := ⟨rfl⟩
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  have hφInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) := hφ.inv₀ hNe
  obtain ⟨_,hpar,profile,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile.the_same_original_axis_supplies_every_dual_cartan_time_profile
      S hS hAdj hTan hWeight X Y hX hY β DA j hj hOrb hj0 hCom
  obtain ⟨U,readTime,p₀,hU,hd,ho,hreg,ht,hm,hr,hp,cyl,hc,htc,hvol,hbox,Kb,hKb,hband⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hS
  have hUR : U = R := funext hU
  subst U
  obtain ⟨Λ,_,hΛ,hcut,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column S hS R readTime ho hd hreg hr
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
  have enter :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hS hAdj hTan
  have hχsmooth (e : Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ e) := by
    rw [hχ e]
    exact (hcut e 2 (by norm_num)).1
  let band (e : Bool) : Set P := {q | q ∈ R e ∧ height q.val ∈ Set.Icc (2 : ℝ) 3}
  have hBand (e : Bool) : MeasurableSet (band e) := by
    have he : band e = R e ∩ (readTime e ⁻¹' Set.Icc (2 : ℝ) 3) := by
      ext p
      simp only [band,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,ht e,height]
    rw [he]
    exact (ho e).measurableSet.inter ((hm e).2 measurableSet_Icc)
  have hflat (e : Bool) (q : P) (hq : q ∉ band e) : ∃ c : ℝ, χ e =ᶠ[𝓝 q] fun _ => c := by
    rw [hχ e]
    have hc := hcut e 2 (by norm_num)
    by_cases hu : q ∈ R e
    · have htq : readTime e q ∉ Set.Icc (2 : ℝ) 3 := by
        rw [ht e q]
        exact fun h => hq ⟨hu,h⟩
      rcases lt_or_ge (readTime e q) 2 with hl|hl
      · refine ⟨0,?_⟩
        filter_upwards [(ho e).mem_nhds hu, (hm e).1.continuousAt.eventually (gt_mem_nhds hl)] with p hp hp'
        exact hc.2.2.2.1 p hp (le_of_lt hp')
      · have ht' : 2 + 1 < readTime e q := by
          rw [show (2 : ℝ) + 1 = 3 by norm_num]
          exact lt_of_not_ge fun h => htq ⟨hl,h⟩
        refine ⟨1,?_⟩
        filter_upwards [(ho e).mem_nhds hu, (hm e).1.continuousAt.eventually (lt_mem_nhds ht')] with p hp hp'
        exact hc.2.2.2.2.1 p hp (le_of_lt hp')
    · refine ⟨0,?_⟩
      have hn : q ∉ tsupport (fun p : P => Λ e 2 p.val) := fun h => hu (hc.2.1 h)
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with p hp
      exact image_eq_zero_of_notMem_tsupport (f := fun x : P => Λ e 2 x.val) hp
  have hTrace (e : Bool) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f)
      (hv : ∀ q ∈ R e, f q = η (height q.val))
      (q : P) (h : q ∈ R e) :
      Δ (fun p => f p • j p) q = -deriv (deriv η) (readTime e q) • j q := by
    have hed (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ range (Completion.surfaceMap disk)) (ha : 1 < z.2.val) :
        f (ASDGeometry.endPoint G e z hz) = η z.2.val := by
      exact (hv _ ((hreg e _).2 ⟨z,hz,ha,rfl⟩)).trans
        (congrArg η ((ht e _).symm.trans (hr e z hz ha)))
    change scalarNativeDeltaCore E J g A DA _ q = _
    rw [parallelTrace S A DA j hj hpar f hf q]
    suffices hh : originalRealScalarLaplacian g f hf q = -deriv (deriv η) (readTime e q) by rw [hh]
    obtain ⟨z,hz,ha,rfl⟩ := (hreg e q).1 h
    rw [hr e z hz ha]
    exact (KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian.actual_end_time_profile_has_its_native_product_hessian_and_negative_trace
      S hS e (R e) (ho e) (hreg e) f hf η hη hed z hz ha).2
  let V (e : Bool) : T := fun p => χ e p • j p
  have hOff (e : Bool) (q : P) (hq : q ∉ band e) : Δ (V e) q = 0 := by
    obtain ⟨k,hk⟩ := hflat e q hq
    obtain ⟨U,hU,hopen,hu⟩ := mem_nhds_iff.mp (show {p : P | χ e p = k} ∈ 𝓝 q from hk)
    have heq : EqOn (χ e) (fun _ => k) U := fun _ h => hU h
    have h0 := fun x z => (constant_open_scalar_jets g (χ e) (hχsmooth e) U hopen k heq q hu x z).2
    change scalarNativeDeltaCore E J g A DA (fun p => χ e p • j p) q = 0
    rw [parallelTrace S A DA j hj hpar (χ e) (hχsmooth e) q]
    have hc : originalRealScalarLaplacian g (χ e) (hχsmooth e) q = 0 := by
      simp [originalRealScalarLaplacian,h0]
    exact (congrArg (fun z : ℝ => z • j q) hc).trans (zero_smul ℝ (j q))
  let normed (e : Bool) : T := fun p => (φ p)⁻¹ • Δ (V e) p
  let read0 (v : T) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) v 0
  have hRead (e : Bool) (p : P) :
      read0 (normed e) p = (φ p)⁻¹ • coef (Δ (V e)) p := by
    have hZeroCFC (v : T) : read0 v p = coef v p := by
      change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) v 0 p = _
      rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref v]
      apply PiLp.ext
      intro idx
      exact one_mul _
    rw [hZeroCFC]
    let B := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b
    change B ((φ p)⁻¹ • Δ (V e) p) = (φ p)⁻¹ • B (Δ (V e) p)
    exact B.map_smul _ _
  have hColumn (e : Bool) : ∃ y : Y, ∀ᵐ p : P ∂μ,
      zeroY y p = (φ p)⁻¹ • coef (Δ (V e)) p := by
    let η : ℝ → ℝ := fun t => Real.smoothTransition (t - 2) * (1 - Real.smoothTransition (t - 4))
    have hη : ContDiff ℝ ∞ η :=
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
    have hs : tsupport η ⊆ Set.Icc 2 5 := by
      refine closure_minimal ?_ isClosed_Icc
      intro t h
      constructor
      · by_contra! hlt
        exact h (by simp [η,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hlt.le)])
      · by_contra! hgt
        exact h (by simp [η,Real.smoothTransition.one_of_one_le (by linarith only [hgt] : 1 ≤ t - 4)])
    have hc : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
    have he : tsupport η ⊆ Set.Ioi 1 := fun _ h => lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hs h).1
    obtain ⟨f,hf,_,hfx,⟨Kc,hK,hk⟩,hfw,hfo⟩ := profile e η hη hc he
    let W : T := fun p => (φ p)⁻¹ • (f p • j p)
    obtain ⟨c,hc₀⟩ := enter W Kc hK hk hfw hfo
    have hmem : coreJet c ∈ (X : Set (Jet 2)) := by
      rw [hX]
      exact subset_closure (mem_range_self c)
    let x : X := ⟨coreJet c,hmem⟩
    have hw : (fun p => φ p • c.val.val p) = fun p => f p • j p := by
      funext p
      rw [hc₀]
      exact smul_inv_smul₀ (hNe p) (f p • j p)
    have hl := hL c x rfl
    rw [hw] at hl
    have hLp : MemLp (read0 (normed e)) 2 μ := by
      refine (memLp_congr_ae ?_).mp ((Lp.memLp (zeroY (L x))).indicator (hBand e))
      filter_upwards [hl] with q hq
      rw [hRead]
      by_cases hb : q ∈ band e
      · have hq4 : readTime e q < 4 := by
          rw [ht e q]
          exact lt_of_le_of_lt hb.2.2 (by norm_num)
        let χ₀ : ℝ → ℝ := fun t => Real.smoothTransition (t - 2)
        have hχ₀ : ContDiff ℝ ∞ χ₀ :=
          Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
        have hnear : η =ᶠ[𝓝 (readTime e q)] χ₀ := by
          filter_upwards [gt_mem_nhds hq4] with t ht'
          simp only [χ₀,η,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
            (show t < (4 : ℝ) from ht').le),sub_zero,mul_one]
        have hχeq : ∀ p ∈ R e, χ e p = χ₀ (height p.val) := by
          intro p hp
          simp [χ,hp,χ₀]
        have hΔ : Δ (fun p => f p • j p) q = Δ (V e) q := by
          rw [hTrace e η hη f hf hfx q hb.1]
          change _ = Δ (fun p => χ e p • j p) q
          rw [hTrace e χ₀ hχ₀ (χ e) (hχsmooth e) hχeq q hb.1,hnear.deriv.deriv.eq_of_nhds]
        rw [Set.indicator_of_mem hb,hq]
        exact congrArg (fun u => (φ q)⁻¹ •
          CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b u) hΔ
      · rw [Set.indicator_of_notMem hb]
        change (0 : Z) = (φ q)⁻¹ • CFCMetricReadout.originalTensorReadout (V := Adj)
          (p := 0) ad g q b (Δ (V e) q)
        rw [hOff e q hb,map_zero,smul_zero]
    have hv : CovariantSobolev.SmoothTensor ad (V e) :=
      original_smooth_scalar_mul_tensor E J _ (hχsmooth e) 0 j hj
    have hn : CovariantSobolev.SmoothTensor ad (normed e) :=
      original_smooth_scalar_mul_tensor E J _ hφInv 0 _
        (original_scalar_native_delta_core_smooth E J g A DA _ hv)
    obtain ⟨w,_,_,_,hw₀,_,_,_⟩ :=
      the_same_smooth_scalar_with_L2_coefficients_lies_in_the_actual_zero_jet_closure S
        (normed e) hn hLp
    let y : Y := ⟨w.val,show w.val ∈ (Y : Set (Jet 0)) from hY.symm ▸ w.property⟩
    refine ⟨y,?_⟩
    have hy : zeroY y = hLp.toLp (read0 (normed e)) := hw₀
    rw [hy]
    exact hLp.coeFn_toLp.trans (Eventually.of_forall (hRead e))
  choose y hy using hColumn
  let col (e : Bool) : ℝ →L[ℝ] Y := (1 : ℝ →L[ℝ] ℝ).smulRight (y e)
  refine ⟨col,?_⟩
  intro e
  have h1 : col e 1 = y e := by simp [col]
  rw [h1]
  exact hy e

open Lean in
run_cmd do
  let env ← getEnv
  let rows : List (Name × List (Name × Nat)) := [
    (``the_two_parallel_cartan_transitions_supply_their_actual_normalized_columns, [(``KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile.the_same_original_axis_supplies_every_dual_cartan_time_profile, 20),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column, 12),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value, 8),
      (``parallelTrace, 13),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian.actual_end_time_profile_has_its_native_product_hessian_and_negative_trace, 18),
      (``constant_open_scalar_jets, 16),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget.the_same_smooth_scalar_with_L2_coefficients_lies_in_the_actual_zero_jet_closure, 8)])]
  for (decl,edges) in rows do
    let some (.thmInfo info) := env.find? decl | throwError "B3095 missing theorem {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3095 missing applied proof head {decl} {head} {minimum}"
      logInfo m!"B3095_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3095 unexpected axioms {decl} {axs}"
    logInfo m!"B3095_STD3 {decl} {axs}"

#print axioms the_two_parallel_cartan_transitions_supply_their_actual_normalized_columns
end KnotHolonomy.ProofExecution20261113.OriginalParallelCartanEndsHaveTheirActualLowColumns
