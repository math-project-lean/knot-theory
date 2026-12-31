import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarGraphHasItsActualCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedDomainHasItsActualWeightedEnergyPairingRead

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1371:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d1c5f99a2214_B1371_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration

private theorem bounded_scalar_multiplier {M F : Type*} [MeasurableSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure M) (a : M → ℝ) (ha : Measurable a)
    (hBound : ∀ q, 0 ≤ a q ∧ a q ≤ 1) :
    ∃ A : Lp F 2 μ →L[ℝ] Lp F 2 μ,
      ∀ f : Lp F 2 μ, (fun q => A f q) =ᵐ[μ] fun q => a q • f q := by
  have hNorm (q : M) (z : F) : ‖a q • z‖ ≤ ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hBound q).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hBound q).2
  have hMem (f : Lp F 2 μ) : MemLp (fun q => a q • f q) 2 μ :=
    (Lp.memLp f).of_le (ha.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun q => hNorm q (f q))
  let lift (f : Lp F 2 μ) := (hMem f).toLp (fun q => a q • f q)
  have hLift (f : Lp F 2 μ) : (fun q => lift f q) =ᵐ[μ] fun q => a q • f q :=
    (hMem f).coeFn_toLp
  let A : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := lift
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hLift (f+g),hLift f,hLift g,Lp.coeFn_add f g,
          Lp.coeFn_add (lift f) (lift g)] with q hfg hf hg hIn hOut
        change lift (f+g) q = (lift f + lift g) q
        change (lift f + lift g) q = lift f q + lift g q at hOut
        rw [hfg,hOut,show (f+g) q = f q + g q from hIn,smul_add,hf,hg]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hLift (c • f),hLift f,Lp.coeFn_smul c f,Lp.coeFn_smul c (lift f)]
          with q hcf hf hIn hOut
        change lift (c • f) q = (c • lift f) q
        change (c • lift f) q = c • lift f q at hOut
        rw [hcf,hOut,show (c • f) q = c • f q from hIn,hf,smul_comm] }
  have hA (f : Lp F 2 μ) : ‖A f‖ ≤ 1 * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hLift f] with q hq
    change ‖lift f q‖ ≤ 1 * ‖f q‖
    rw [hq,one_mul]
    exact hNorm q (f q)
  exact ⟨A.mkContinuous 1 hA,hLift⟩

private theorem supported_exponential_tail_memLp {M E F : Type*}
    [MeasurableSpace M] [MeasurableSpace E] [NormedAddCommGroup F]
    (μ : Measure M) (s : Set M) (hs : MeasurableSet s) (m : Measure E) [IsFiniteMeasure m]
    (c : E × ↥(Ioi (1 : ℝ)) → M) (hc : Measurable c)
    (hmap : Measure.map c (m.prod ((volume : Measure ℝ).comap Subtype.val)) = μ.restrict s)
    (δ : ℝ) (hδ : 0 < δ) (f : M → F) (hm : AEStronglyMeasurable f μ)
    (hZero : ∀ q ∉ s, f q = 0) (hBound : ∀ p, ‖f (c p)‖ ≤ Real.exp (-δ * p.2.val)) :
    MemLp f 2 μ := by
  let TT := ↥(Ioi (1 : ℝ))
  let sub : TT → ℝ := Subtype.val
  let tm := (volume : Measure ℝ).comap sub
  let e (t : ℝ) := Real.exp (-(2*δ)*t)
  have he : MeasurableEmbedding sub := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hExp : Integrable (e ∘ sub) tm := by
    apply he.integrable_map_iff.mp
    rw [map_comap_subtype_coe measurableSet_Ioi (volume : Measure ℝ)]
    exact integrableOn_exp_mul_Ioi (by linarith) 1
  have hMF : AEStronglyMeasurable f (Measure.map c (m.prod tm)) :=
    hmap.symm ▸ hm.mono_measure Measure.restrict_le_self
  have hC : AEStronglyMeasurable (f ∘ c) (m.prod tm) := hMF.comp_aemeasurable hc.aemeasurable
  have hP : MemLp (f ∘ c) 2 (m.prod tm) := by
    refine (memLp_two_iff_integrable_sq_norm hC).mpr ?_
    apply (hExp.comp_snd m).mono' (hC.norm.pow 2)
    filter_upwards with p
    change ‖‖f (c p)‖ ^ 2‖ ≤ Real.exp (-(2*δ)*p.2.val)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖f (c p)‖ ^ 2 ≤ (Real.exp (-δ*p.2.val)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hBound p) 2
      _ = _ := by rw [pow_two,← Real.exp_add]; congr 1; ring
  have hRes := (memLp_map_measure_iff hMF hc.aemeasurable).mpr hP
  rw [hmap] at hRes
  have hIndicator : s.indicator f = f := by
    funext q
    by_cases hq : q ∈ s
    · exact Set.indicator_of_mem hq f
    · rw [Set.indicator_of_notMem hq,hZero q hq]
  rw [← hIndicator]
  exact (memLp_indicator_iff_restrict hs).mpr hRes

run_cmd recordBoundary "BOUNDED_SCALAR_LP_ACTION_AND_PRODUCT_EXPONENTIAL_TAIL"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_reference_domain_has_its_physical_and_energy_weighted_zeroth_reads :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat →
  S.EndWeightConditions (fun e : Bool => e = false) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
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
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < f z))
    →
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e (z : cyl) => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    ∀ (X : Type v) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (encX : X ≃ₜ W 0 2) (readX : X → Tensor 0),
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      ∀ (ζ : ASDAdjoint.CovariantTensor S.bundle 0),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ i : Fin 4,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q
            ![CovariantSobolev.tangentFrame q i] = 0) →
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
      let μ := S.measure;
      let b := ASDDomains.coefficientBasis;
      let D := WithLp 2 (X × ℝ);
      ∀ (χR : P → ℝ),
        (∀ q ∉ region false, χR q = 0) →
        (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
          χR (ASDGeometry.endPoint S.completion false z hz) = Real.smoothTransition (z.2.val-2)) →
      let cR : Tensor 0 := fun p => χR p • ζ p;
      let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
      let V := Lp F 2 μ;
      let cv := fun (T : Tensor 0) => CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) T;
      let physD := fun x : D => readX (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR;
      (∀ q : P, ‖cR q 0‖ ≤ 1) ∧
      MemLp (cv cR) ∞ μ ∧
      MemLp (fun q => S.weight q • cv cR q) 2 μ ∧
      ∃ (RX : X →L[ℝ] V) (Z : D →L[ℝ] V),
        (∀ x : X, (fun q : P => RX x q) =ᵐ[μ] cv (readX x)) ∧
        (∀ x : D, (fun q : P => Z x q) =ᵐ[μ] (fun q => S.weight q • cv (physD x) q)) := by
  classical
  intro K disk ν omega S hGeom _hFlat hWt P
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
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
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap pAdj fAdj pTan fTan hFrames _hOrb
  intro W Tensor Phys cyl off g ad region r hOpen hDisj hRegion hClock Aref Dref
  intro X xNorm xInner xComplete encX readX hPhys hRead ζ hζ hζPar hUnit μ b D
  intro χR hχOutside hχEnd cR F V cv physD
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hWt.1.1
  have hφRange (q : P) : 0 ≤ S.weight q ∧ S.weight q ≤ 1 :=
    ⟨(hWt.1.2.1 q).1.le,(hWt.1.2.1 q).2⟩
  have hφMeas : Measurable S.weight := hφ.continuous.measurable
  have hCFC (T : Tensor 0) (q : P) :
      cv T q = CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) Adj g q b (T q) := by
    change CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) T q = _
    simp only [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value,one_mul]
    rfl
  have hCVMix (T U : Tensor 0) (a : ℝ) (q : P) :
      cv (T + a • U) q = cv T q + a • cv U q := by
    rw [hCFC,hCFC,hCFC]
    change CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) Adj g q b
      (T q + a • U q) = _
    rw [map_add,map_smul]
  have hCVNorm (T : Tensor 0) (q : P) : ‖cv T q‖ = ‖T q 0‖ := by
    rw [hCFC]
    exact original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm S.bundle S.adjoint g q (T q)
  have hUnitBound (q : P) : ‖cR q 0‖ ≤ 1 := by
    change ‖χR q • ζ q 0‖ ≤ 1
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,hzq⟩ := (hRegion false q).mp hq
      have hχEq : χR q = Real.smoothTransition (z.2.val-2) := hzq ▸ hχEnd z hz ht
      rw [norm_smul,Real.norm_eq_abs,hχEq,abs_of_nonneg (Real.smoothTransition.nonneg _),hUnit q hq,mul_one]
      exact Real.smoothTransition.le_one _
    · rw [hχOutside q hq,zero_smul,norm_zero]
      norm_num
  obtain ⟨χ, _hχSmooth,hχSup,hχRead,hCartan⟩ :=
    OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm.same_original_cartan_time_cutoff_has_its_actual_reference_laplacian_and_bounds
      S hGeom hWt hFrames region r hOpen hDisj hRegion hClock
  have hχEq : χ = χR := by
    funext q
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq
      exact (hχRead z hz ht).trans (hχEnd z hz ht).symm
    · exact (image_eq_zero_of_notMem_tsupport fun hs => hq (hχSup hs)).trans (hχOutside q hq).symm
  have hCartanTop : MemLp (cv cR) ∞ μ := by
    have hz := (hCartan ζ hζ hζPar hUnit).2.1
    rw [hχEq,original_zero_weighted_jet_eq_weighted_tensor S.bundle S.adjoint g Aref Dref] at hz
    exact hz
  run_tac liftM (recordBoundary "SAME_NATIVE_CARTAN_COLUMN_HAS_L_INFINITY_READ")
  let f (q : P) : F := S.weight q • cv cR q
  have hm : AEStronglyMeasurable f μ := hφMeas.aestronglyMeasurable.smul hCartanTop.aestronglyMeasurable
  have hZero (q : P) (hq : q ∉ region false) : f q = 0 := by
    have hcvZero : cv cR q = 0 := by
      apply norm_eq_zero.mp
      rw [hCVNorm]
      change ‖χR q • ζ q 0‖ = 0
      rw [hχOutside q hq,zero_smul,norm_zero]
    change S.weight q • cv cR q = 0
    rw [hcvZero,smul_zero]
  obtain ⟨endIso,_hCoordinates,hTime,hMeasure,_hShell,_hMass⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom region r hOpen hRegion hClock
  let E := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) false)
  let TT := ↥(Ioi (1 : ℝ))
  let m : Measure E := patchedConeMeasure (ASDGeometry.endKnot (K := K) false) (ν:ℝ)
  letI : IsFiniteMeasure m := patchedConeMeasure_isFinite _ (by exact_mod_cast hGeom.metric.1)
  let C (p : E × TT) : P := (endIso false p).val
  have hc : Measurable C := (continuous_subtype_val.comp (endIso false).continuous).measurable
  have hδ : 0 < S.delta false := hWt.1.2.2.1 false rfl
  have hWeightOnCyl (p : E × TT) : S.weight (C p) = Real.exp (-(S.delta false) * p.2.val) := by
    obtain ⟨z,hz,ht,hzq⟩ := (hRegion false (C p)).mp (endIso false p).property
    have hZTime : z.2.val = p.2.val :=
      (hClock false z hz ht).symm.trans ((congrArg (r false) hzq).trans (hTime false p))
    rw [← hzq,hWt.1.2.2.2 false z ht hz,ite_eq_left rfl,hZTime]
  have hBound (p : E × TT) : ‖f (C p)‖ ≤ Real.exp (-(S.delta false) * p.2.val) := by
    change ‖S.weight (C p) • cv cR (C p)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφRange (C p)).1,hCVNorm,hWeightOnCyl]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (hUnitBound (C p))
  have hCartan2 : MemLp f 2 μ := supported_exponential_tail_memLp μ (region false) (hOpen false).measurableSet
    m C hc (hMeasure false) (S.delta false) hδ f hm hZero hBound
  run_tac liftM (recordBoundary "ACTUAL_END_PRODUCT_MEASURE_GIVES_THE_WEIGHTED_CARTAN_L2_COLUMN")
  refine ⟨hUnitBound,hCartanTop,hCartan2,?_⟩
  obtain ⟨M,hM⟩ := bounded_scalar_multiplier (F := F) μ S.weight hφMeas hφRange
  let z₀ : W 0 2 → V := ASDDomains.zeroJet S.bundle S.adjoint S.atlas g μ Aref Dref 0 2
  have hZCont : Continuous z₀ := by
    change Continuous (fun y : W 0 2 => y.val (0 : Fin 3))
    exact (PiLp.continuous_apply (p := 2) (β := fun j : Fin 3 =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ)
      (0 : Fin 3)).comp continuous_subtype_val
  let rx (x : X) := M (z₀ (encX x))
  have hRX (x : X) : (fun q : P => rx x q) =ᵐ[μ] cv (readX x) := by
    have hx : cv (readX x) =ᵐ[μ] fun q => S.weight q • z₀ (encX x) q := hPhys x
    exact (hM (z₀ (encX x))).trans hx.symm
  have hMix (x y : X) (c : ℝ) : rx (x+c•y) = rx x + c • rx y := by
    apply Lp.ext
    filter_upwards [hRX (x+c•y),hRX x,hRX y,Lp.coeFn_add (rx x) (c • rx y),Lp.coeFn_smul c (rx y)]
      with q hxy hx hy ha hs
    change rx (x+c•y) q = (rx x + c • rx y) q
    change (rx x + c • rx y) q = rx x q + (c • rx y) q at ha
    change (c • rx y) q = c • rx y q at hs
    rw [hxy,hRead x y c,hCVMix,ha,hs,hx,hy]
  have hRXZero : rx 0 = 0 := by
    simpa only [neg_one_smul,add_neg_cancel] using hMix 0 0 (-1)
  let RX : X →L[ℝ] V :=
    { toLinearMap :=
        { toFun := rx
          map_add' := fun x y => by simpa only [one_smul] using hMix x y 1
          map_smul' := fun c x => by simpa only [RingHom.id_apply,zero_add,hRXZero] using hMix 0 x c }
      cont := M.continuous.comp (hZCont.comp encX.continuous) }
  let col := hCartan2.toLp f
  let LR : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight col
  let Z : D →L[ℝ] V := (M.comp RX).comp (WithLp.fstL 2 ℝ X ℝ) +
    LR.comp (WithLp.sndL 2 ℝ X ℝ)
  refine ⟨RX,Z,hRX,?_⟩
  intro x
  let a := (WithLp.ofLp x).1
  let t := (WithLp.ofLp x).2
  change (fun q : P => (M (rx a) + t • col) q) =ᵐ[μ]
    (fun q : P => S.weight q • cv (readX a + t • cR) q)
  filter_upwards [Lp.coeFn_add (M (rx a)) (t • col), Lp.coeFn_smul t col,
    hM (rx a),hRX a,hCartan2.coeFn_toLp] with q ha hs hmq hr hcol
  change (M (rx a) + t • col) q = S.weight q • cv (readX a + t • cR) q
  change (M (rx a) + t • col) q = M (rx a) q + (t • col) q at ha
  change (t • col) q = t • col q at hs
  change col q = f q at hcol
  rw [ha,hs,hmq,hr,hcol,hCVMix,smul_add]
  change S.weight q • cv (readX a) q + t • (S.weight q • cv cR q) = _
  rw [smul_comm t (S.weight q)]

run_cmd recordBoundary "SAME_CLOSED_DOMAIN_GIVES_THE_TWO_CONTINUOUS_PHYSICAL_READS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedDomainHasItsActualWeightedEnergyPairingRead
