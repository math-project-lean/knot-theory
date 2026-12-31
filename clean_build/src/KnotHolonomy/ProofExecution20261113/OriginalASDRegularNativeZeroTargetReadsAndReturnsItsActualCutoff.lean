import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetRestoresItsActualCompactDeckAveragedValue
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularNativeZeroTargetReadsAndReturnsItsActualCutoff

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1239:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_318cc2c1c8b2_B1239_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

elab "zero1187% " key:str : term => do
  let root := Lean.Name.num
    `_private.KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetRestoresItsActualCompactDeckAveragedValue 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDNativeScalarTargetRestoresItsActualCompactDeckAveragedValue"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

private def toMeasuredLinear {X A F : Type*} [MeasurableSpace X] [AddCommGroup A]
    [Module ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}
    (f : A →ₗ[ℝ] X → F) (h : ∀ a : A, MemLp (f a) 2 μ) : A →ₗ[ℝ] Lp F 2 μ where
  toFun a := (h a).toLp (f a)
  map_add' a b := by
    simp only [map_add]
    exact MemLp.toLp_add (h a) (h b)
  map_smul' r a := by
    simp only [map_smul, RingHom.id_apply]
    exact MemLp.toLp_const_smul r (h a)

private theorem same_norm_of_ae {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {m : Measure X} (x y : Lp F 2 m) (h : ∀ᵐ a ∂m, ‖x a‖ = ‖y a‖) : ‖x‖ = ‖y‖ := by
  rw [Lp.norm_def,Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable x) (Lp.aestronglyMeasurable y) h]

private theorem extendWithBound {D Y L : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [CompleteSpace L] (read : D →ₗ[ℝ] L) (put : D →ₗ[ℝ] Y)
    (hDense : DenseRange put) (C : ℝ) (hBound : ∀ x, ‖read x‖ ≤ C * ‖put x‖) :
    ∃ R : Y →L[ℝ] L, (∀ x : D, R (put x) = read x) ∧ (∀ y : Y, ‖R y‖ ≤ C * ‖y‖) :=
  ⟨read.extendOfNorm put,LinearMap.extendOfNorm_eq hDense ⟨C,hBound⟩,
    LinearMap.norm_extendOfNorm_apply_le hDense C hBound⟩

run_cmd recordBoundary "DENSE_L2_LINEAR_READ_HELPERS_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_regular_native_zero_target_reads_and_returns_the_literal_cutoff :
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
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  ∀ a : P,
    let V := Model 4;
    let c := extChartAt (𝓡 4) a;
    let tr := trivializationAt ad (ASDAdjoint.Fiber E) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let bF := stdOrthonormalBasis ℝ ad;
    let decode := fun y : W0 =>
      ∑ j : Fin ASDDomains.coefficientDimension, y ((fun i : Fin 0 => Fin.elim0 i),j) • bF j;
    let fromLocal := fun (f : V → W0) (q : P) =>
      @ite (ASDAdjoint.Fiber E q) (q ∈ c.source ∧ q ∈ tr.baseSet)
        (Classical.propDecidable _) (tr.symmL ℝ q (decode (f (c q)))) 0;
    ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      let muHaar := (volume : Measure V).restrict Q;
      let Pq := c.source ∩ c ⁻¹' Q;
      let L := Lp W0 2 muHaar;
      let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0;
      let Jnative := ASDDomains.JetSpace μ 0 0;
      let Ynative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
      let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0;
      ∀ (Y : Submodule ℝ Jnative), (Y : Set Jnative) = Ynative →
        let Outside := fun y : Y =>
          (fun q : P => y.val 0 q) =ᵐ[μ.restrict Pqᶜ] fun _ => 0;
        ∃ D > (0 : ℝ), ∃ R : Y →L[ℝ] L,
          (∀ y : Y, ‖R y‖ ≤ D * ‖y.val‖) ∧
          (∀ (x : Core) (y : Y), y.val = coreJet x →
            (fun z : V => R y z) =ᵐ[muHaar] read0 x.val.val) ∧
          (∀ y y' : Y, Outside y → Outside y' → R y = R y' → y = y') ∧
          ∀ (chi : V → ℝ), ContDiff ℝ ∞ chi → tsupport chi ⊆ Q →
            ∃ Ret : L →L[ℝ] Y,
              (∀ f : L, Outside (Ret f)) ∧
              (∀ f : L, (fun z : V => R (Ret f) z) =ᵐ[muHaar] fun z => chi z • f z) ∧
              ∀ (f : L) (theta : V → W0), ContDiff ℝ ∞ theta →
                (fun z : V => f z) =ᵐ[muHaar] theta →
                ∃ x : Core,
                  (∀ q v, x.val.val q v = fromLocal (fun z => chi z • theta z) q) ∧
                  (Ret f).val = coreJet x
 := by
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad μ Adj Tan AdjMap TanMap adjPreferred tanFixed hGeom hAdj hTan
    a V c tr U I0 W0 bF decode fromLocal Q hQ hQU muHaar Pq L read0 Core Jnative Ynative coreJet Y hY Outside
  have hQt : Q ⊆ c.target := fun z hz => (hQU hz).1
  let ρ := AdjointCoordinateDensity.density G g a
  let muDens := muHaar.withDensity (fun z => ENNReal.ofReal (ρ z))
  obtain ⟨hPq,hMap,lo,hi,hlo,_,_,hLow,hHigh,hMaps⟩ :=
    OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
      S hGeom a Q hQ hQt
  obtain ⟨Dr,hDr,De,hDePos,rawRead,rawExtend,hRawRead,_,hRawRN,hRawEN,_,hRawER,_,_⟩ := hMaps I0
  have hPqm : MeasurableSet Pq := hPq.measurableSet
  have hMapOn : Measure.map c (μ.restrict Pq) = muDens := hMap
  have hLow' : ENNReal.ofReal lo • muHaar ≤ muDens := hLow
  have hHigh' : muDens ≤ ENNReal.ofReal hi • muHaar := hHigh
  have hChart : AEMeasurable c (μ.restrict Pq) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hInvOn : ContinuousOn c.symm Q := (continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hQt
  have hbHaar : AEMeasurable c.symm muHaar :=
    aemeasurable_restrict_of_measurable_subtype hQ.measurableSet hInvOn.domRestrict.measurable
  have hbDens : AEMeasurable c.symm muDens :=
    hbHaar.mono_ac (Measure.absolutelyContinuous_of_le_smul hHigh')
  have hInvMap : Measure.map c.symm muDens = μ.restrict Pq := calc
    _ = Measure.map c.symm (Measure.map c (μ.restrict Pq)) := congrArg (Measure.map c.symm) hMapOn.symm
    _ = Measure.map (c.symm ∘ c) (μ.restrict Pq) := (hMapOn.symm ▸ hbDens).map_map_of_aemeasurable hChart
    _ = μ.restrict Pq := (Measure.map_congr (ae_restrict_of_forall_mem hPqm
      fun _ hq => c.left_inv hq.1)).trans Measure.map_id
  have hl0 : ENNReal.ofReal lo ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hlo)
  have hReverse : muHaar ≤ (ENNReal.ofReal lo)⁻¹ • muDens := calc
    _ = (ENNReal.ofReal lo)⁻¹ • (ENNReal.ofReal lo • muHaar) := by
      rw [smul_smul,ENNReal.inv_mul_cancel hl0 ENNReal.ofReal_ne_top,one_smul]
    _ ≤ _ := smul_le_smul_left _ hLow'
  have hBackAE {p : P → Prop} (hp : ∀ᵐ q ∂μ, p q) : ∀ᵐ z ∂muHaar, p (c.symm z) := by
    have hp' : ∀ᵐ q ∂μ.restrict Pq, p q := ae_mono Measure.restrict_le_self hp
    exact (ae_of_ae_map hbDens (hInvMap.symm ▸ hp')).filter_mono
      (Measure.absolutelyContinuous_of_le_smul hReverse).ae_le
  run_tac liftM (recordBoundary "SAME_B1230_DENSITY_AND_BIDIRECTIONAL_CHART_AE")
  let A := Lp W0 2 μ
  let β : Fin 1 → Type := fun j => ↥(Lp (CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ)
  let p₀ : Jnative →L[ℝ] A := PiLp.proj (𝕜 := ℝ) 2 β (0 : Fin 1)
  have hNorm0 (x : Jnative) : ‖p₀ x‖ = ‖x‖ := (zero1187% "singleton_jet_norm") x
  have hInj0 : Function.Injective p₀ := by
    intro x y hxy
    apply PiLp.ext
    intro j
    rw [Fin.eq_zero j]
    exact hxy
  have hClosure : (Y : Set Jnative) = closure (Set.range coreJet) := hY
  have hYClosed : IsClosed (Y : Set Jnative) := by rw [hClosure]; exact isClosed_closure
  letI : CompleteSpace Y := hYClosed.completeSpace_coe
  let embed (x : Core) : Y := ⟨coreJet x, by
    change coreJet x ∈ (Y : Set Jnative)
    rw [hClosure]
    exact subset_closure (Set.mem_range_self x)⟩
  have hDense : DenseRange embed := by
    intro y
    rw [closure_subtype]
    have hy := y.property
    change y.val ∈ (Y : Set Jnative) at hy
    rw [hClosure] at hy
    refine closure_mono ?_ hy
    rintro x ⟨t,rfl⟩
    exact ⟨embed t,⟨t,rfl⟩,rfl⟩
  let zeroL : Y →L[ℝ] A := p₀.comp Y.subtypeL
  have hZeroInj : Function.Injective zeroL := fun _ _ h => Subtype.ext (hInj0 h)
  have hZeroSurj : Function.Surjective zeroL := by
    obtain ⟨hOn,_⟩ :=
      OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2.the_actual_normalized_scalar_zero_jet_is_bijective_on_the_original_measured_target
        S hGeom hAdj hTan
    intro f
    obtain ⟨y,hy⟩ := hOn.surjective f
    refine ⟨⟨y.val,?_⟩,hy⟩
    change y.val ∈ (Y : Set Jnative)
    rw [hY]
    exact y.property
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_ZERO_COORDINATE_BIJECTIVE")
  let zEquiv : Y ≃ₗ[ℝ] A := LinearEquiv.ofBijective zeroL.toLinearMap ⟨hZeroInj,hZeroSurj⟩
  let b := ASDDomains.coefficientBasis
  let T := ASDAdjoint.CovariantTensor E 0
  let coeff : T →ₗ[ℝ] P → W0 :=
    { toFun := fun t q => CFCMetricReadout.originalTensorReadout (p := 0) ad g q b (t q)
      map_add' t t' := by funext q; exact map_add _ (t q) (t' q)
      map_smul' r t := by funext q; exact map_smul _ r (t q) }
  have hCoeff (t : T) : CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) t 0 = coeff t := by
    funext q
    have hJet : CovariantSobolev.jetAt ad g Dref.val t 0 q = fun v => t q v := by
      funext v
      simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,FiberBundle.extend_apply_self]
      rfl
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) t 0 q =
      CFCMetricReadout.originalTensorReadout (p := 0) ad g q b (t q)
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    apply WithLp.ofLp_injective 2
    funext i
    change 1 * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val t 0 q
        (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q
        (t q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
    rw [hJet,one_mul]
    rfl
  run_tac liftM (recordBoundary "LITERAL_RANK_ZERO_JET_EQUALS_CFC_READOUT")
  have hCoreAE (x : Core) : (fun q => p₀ (coreJet x) q) =ᵐ[μ] coeff x.val.val :=
    ((x.val.property.2 (0 : Fin 1)).coeFn_toLp).trans (Filter.EventuallyEq.of_eq (hCoeff x.val.val))
  have hNormAE (t : T) (f : A) (hf : (fun q => f q) =ᵐ[μ] coeff t) :
      ∀ᵐ z ∂muHaar, ‖rawRead f z‖ = ‖read0 t z‖ := by
    filter_upwards [hRawRead f,hBackAE hf,ae_restrict_mem hQ.measurableSet] with z hr hval hz
    rw [hr,hval]
    exact (AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b t z (hQU hz)).symm
  run_tac liftM (recordBoundary "ACTUAL_CORE_CFC_AND_FIXED_CHART_NORMS_AGREE")
  let D : Submodule ℝ T :=
    { carrier := {t | MemLp (coeff t) 2 μ ∧ MemLp (read0 t) 2 muHaar}
      zero_mem' := by
        change MemLp (coeff 0) 2 μ ∧ MemLp (read0 0) 2 muHaar
        simp only [map_zero]
        exact ⟨MemLp.zero,MemLp.zero⟩
      add_mem' := by
        intro t t' ht ht'
        change MemLp (coeff (t+t')) 2 μ ∧ MemLp (read0 (t+t')) 2 muHaar
        simp only [map_add]
        exact ⟨ht.1.add ht'.1,ht.2.add ht'.2⟩
      smul_mem' := by
        intro r t ht
        change MemLp (coeff (r • t)) 2 μ ∧ MemLp (read0 (r • t)) 2 muHaar
        simp only [map_smul]
        exact ⟨ht.1.const_smul r,ht.2.const_smul r⟩ }
  let coeffL : D →ₗ[ℝ] A :=
    toMeasuredLinear (A := D) (μ := μ) (coeff.comp D.subtype) (fun t => t.property.1)
  let readL : D →ₗ[ℝ] L :=
    toMeasuredLinear (A := D) (μ := muHaar) (read0.comp D.subtype) (fun t => t.property.2)
  have hCoeffL (t : D) : (fun q => coeffL t q) =ᵐ[μ] coeff t.val := t.property.1.coeFn_toLp
  have hReadL (t : D) : (fun z => readL t z) =ᵐ[muHaar] read0 t.val := t.property.2.coeFn_toLp
  have hComparison (t : D) : ‖readL t‖ = ‖rawRead (coeffL t)‖ := by
    apply same_norm_of_ae
    filter_upwards [hReadL t,hNormAE t.val (coeffL t) (hCoeffL t)] with z hRead hNorm
    rw [hRead,hNorm]
  run_tac liftM (recordBoundary "COEFFICIENT_PAIR_NATIVE_AND_LOCAL_L2_LINEAR")
  let put : D →ₗ[ℝ] Y := zEquiv.symm.toLinearMap.comp coeffL
  have hPut (t : D) : zeroL (put t) = coeffL t := zEquiv.apply_symm_apply _
  have hPutNorm (t : D) : ‖coeffL t‖ = ‖put t‖ := by
    rw [← hPut]
    exact hNorm0 (put t).val
  have hCoreD (x : Core) : x.val.val ∈ D := by
    change MemLp (coeff x.val.val) 2 μ ∧ MemLp (read0 x.val.val) 2 muHaar
    refine ⟨?_,?_⟩
    · rw [← hCoeff]
      exact x.val.property.2 (0 : Fin 1)
    · have hCont := AdjointTensorChartReadout.localReadout_smooth E J g a bF x.val.val x.val.property.1
      have hm : AEStronglyMeasurable (read0 x.val.val) muHaar :=
        (hCont.continuousOn.mono hQU).aestronglyMeasurable hQ.measurableSet
      exact (Lp.memLp (rawRead (p₀ (coreJet x)))).congr_norm hm
        (hNormAE x.val.val (p₀ (coreJet x)) (hCoreAE x))
  run_tac liftM (recordBoundary "ORIGINAL_SMOOTH_CORE_HAS_BOTH_MEASURED_VALUES")
  let fromCore (x : Core) : D := ⟨x.val.val,hCoreD x⟩
  have hPutCore (x : Core) : put (fromCore x) = embed x := by
    apply hZeroInj
    rw [hPut]
    exact Lp.ext ((hCoeffL (fromCore x)).trans (hCoreAE x).symm)
  have hDensePut : DenseRange put := by
    refine hDense.mono ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨fromCore x,hPutCore x⟩
  run_tac liftM (recordBoundary "SAME_ACTUAL_TENSOR_IMAGE_DENSE_IN_NATIVE_TARGET")
  have hBound (t : D) : ‖readL t‖ ≤ Dr * ‖put t‖ := by
    rw [hComparison,← hPutNorm]
    exact hRawRN (coeffL t)
  run_tac liftM (recordBoundary "DENSE_READ_NORM_BOUND_BEFORE_EXTENSION")
  let dAdd : AddCommGroup (↥D) := inferInstance
  let dMod : Module ℝ (↥D) := inferInstance
  let yNorm : NormedAddCommGroup (↥Y) := inferInstance
  let ySpace : NormedSpace ℝ (↥Y) := inferInstance
  let lNorm : NormedAddCommGroup (↥L) := inferInstance
  let lSpace : NormedSpace ℝ (↥L) := inferInstance
  let lComplete : CompleteSpace (↥L) := inferInstance
  have hExt := @extendWithBound (↥D) (↥Y) (↥L) dAdd dMod yNorm ySpace lNorm lSpace lComplete
  run_tac liftM (recordBoundary "EXTENSION_EXPLICIT_INSTANCE_TELESCOPE_TYPED")
  have hExtMaps := hExt readL put
  run_tac liftM (recordBoundary "EXTENSION_EXACT_DENSE_SOURCE_MAPS_TYPED")
  obtain ⟨R,hExact,hRbound⟩ := hExtMaps hDensePut Dr hBound
  run_tac liftM (recordBoundary "DENSE_NATIVE_READ_EXTENSION_VALUE_AVAILABLE")
  have hRead (x : Core) (y : Y) (hy : y.val = coreJet x) :
      (fun z => R y z) =ᵐ[muHaar] read0 x.val.val := by
    have hy' : y = embed x := Subtype.ext hy
    rw [hy',← hPutCore x,hExact]
    exact hReadL (fromCore x)
  have hNormRead (y : Y) : ‖R y‖ = ‖rawRead (zeroL y)‖ := by
    refine hDensePut.induction_on (p := fun y => ‖R y‖ = ‖rawRead (zeroL y)‖) y
      (isClosed_eq (continuous_norm.comp R.continuous)
        (continuous_norm.comp (rawRead.continuous.comp zeroL.continuous))) ?_
    intro t
    rw [hExact,hPut]
    exact hComparison t
  run_tac liftM (recordBoundary "EXACT_CORE_READ_EXTENDED_BOUNDED_TO_ORIGINAL_TARGET")
  have hNormNativeSupported (y : Y) (hy : Outside y) : ‖y‖ ≤ De * ‖R y‖ := by
    have hAgree : rawExtend (rawRead (zeroL y)) = zeroL y := by
      apply Lp.ext
      filter_upwards [hRawER (zeroL y),(ae_restrict_iff' hPqm.compl).mp hy] with q hq hOff
      change rawExtend (rawRead (zeroL y)) q = zeroL y q
      rw [hq]
      by_cases h : q ∈ Pq
      · exact indicator_of_mem h _
      · exact (indicator_of_notMem h _).trans (hOff h).symm
    change ‖y.val‖ ≤ De * ‖R y‖
    rw [← hNorm0 y.val,hNormRead]
    change ‖zeroL y‖ ≤ De * ‖rawRead (zeroL y)‖
    simpa only [hAgree] using hRawEN (rawRead (zeroL y))
  have hOnlyZero (y : Y) (hy : Outside y) (hr : R y = 0) : y = 0 := by
    have hb := hNormNativeSupported y hy
    rw [hr,norm_zero,mul_zero] at hb
    exact norm_le_zero_iff.mp hb
  let Mout := Lp W0 2 (μ.restrict Pqᶜ)
  let outside : Y →L[ℝ] Mout :=
    ((zero1187% "restrictLpL") Measure.restrict_le_self).comp zeroL
  have hOutside (y : Y) : outside y = 0 ↔ Outside y :=
    (zero1187% "restrictLpL_zero_iff") Measure.restrict_le_self (zeroL y)
  have hZero (y : Y) (hy : outside y = 0) (hr : R y = 0) : y = 0 :=
    hOnlyZero y ((hOutside y).mp hy) hr
  have hUnique (y y' : Y) (hy : Outside y) (hy' : Outside y') (hr : R y = R y') : y = y' :=
    sub_eq_zero.mp (hZero (y-y')
      (by rw [map_sub,(hOutside y).mpr hy,(hOutside y').mpr hy',sub_zero])
      (by rw [map_sub,hr,sub_self]))
  run_tac liftM (recordBoundary "SAME_REGULAR_SUPPORT_AND_READ_DISTINGUISH_ORIGINAL_TARGET")
  refine ⟨Dr,hDr,R,hRbound,hRead,hUnique,?_⟩
  intro chi hchi hchiQ
  obtain ⟨cut,hCut⟩ := (zero1187% "actual_cutoff_onLp") (F := W0) Q hQ chi hchi.continuous
  have hFromCore (f : L) (theta : V → W0) (hTheta : ContDiff ℝ ∞ theta)
      (hf : (fun z => f z) =ᵐ[muHaar] theta) :
      ∃ x : Core,
        (∀ q v, x.val.val q v = fromLocal (fun z => chi z • theta z) q) ∧
        Outside (embed x) ∧ R (embed x) = cut f := by
    let field : V → W0 := fun z => chi z • theta z
    have hField : ContDiff ℝ ∞ field := hchi.smul hTheta
    have hsField : tsupport field ⊆ Q := (tsupport_smul_subset_left chi theta).trans hchiQ
    obtain ⟨t,hValue,_,hReadT,_,hSupportT,hCore⟩ :=
      OriginalASDRegularLocalFunctionRestoresItsActualCompactCores.the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores
        S hGeom a Q hQ hQU field hField hsField
    obtain ⟨x,_,hx,_⟩ := hCore hAdj hTan
    refine ⟨x,?_,?_,?_⟩
    · intro q v
      change x.val.val q v = fromLocal field q
      rw [hx]
      exact hValue q v
    · change (fun q => p₀ (coreJet x) q) =ᵐ[μ.restrict Pqᶜ] fun _ => 0
      filter_upwards [ae_mono (Measure.restrict_le_self (s := Pqᶜ)) (hCoreAE x),
        ae_restrict_mem hPqm.compl] with q hCoeff hq
      have hZeroT : t q = 0 := by
        apply ContinuousMultilinearMap.ext
        intro v
        rw [zero_apply]
        by_contra h
        have hMem : q ∈ c.symm '' tsupport field :=
          hSupportT (subset_closure ⟨v,h⟩)
        obtain ⟨z,hz,rfl⟩ := hMem
        have hzQ := hsField hz
        have hzC := hQt hzQ
        refine hq ⟨c.map_target hzC,?_⟩
        change c (c.symm z) ∈ Q
        rwa [c.right_inv hzC]
      rw [hCoeff,hx]
      change CFCMetricReadout.originalTensorReadout (p := 0) ad g q b (t q) = 0
      rw [hZeroT,map_zero]
    · apply Lp.ext
      filter_upwards [hRead x (embed x) rfl,hCut f,hf,ae_restrict_mem hQ.measurableSet] with z hr hc hF hz
      change R (embed x) z = cut f z
      rw [hr,hc,hF,hx]
      exact hReadT (hQU hz)
  run_tac liftM (recordBoundary "SAME_B1233_COMPACT_SMOOTH_NATIVE_RESTORE_AND_EXACT_CUTOFF_READ")
  let Dcut : Submodule ℝ L := (zero1187% "smoothValues") (F := W0) muHaar
  letI : IsFiniteMeasureOnCompacts muHaar :=
    MeasureTheory.instIsFiniteMeasureOnCompactsRestrict (μ := (volume : Measure V)) (s := Q)
  have hDcut : DenseRange Dcut.subtype := (zero1187% "smoothValues_dense") (F := W0) muHaar
  have hCoreBound (f : Dcut) : ∃ y : Y, outside y = 0 ∧ R y = cut f.val ∧
      ‖y‖ ≤ (De * ‖cut‖) * ‖f.val‖ := by
    obtain ⟨theta,hTheta,hf⟩ := f.property
    obtain ⟨x,_,ho,hr⟩ := hFromCore f.val theta hTheta hf
    refine ⟨embed x,(hOutside _).mpr ho,hr,?_⟩
    have hDe : 0 ≤ De := le_of_lt (show 0 < De from hDePos)
    have hn := hNormNativeSupported (embed x) ho
    rw [hr] at hn
    exact hn.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (cut.le_opNorm f.val) hDe)
  obtain ⟨Ret,hRetSupp,hRetRead⟩ := (zero1187% "extend_supported_reconstruction")
    Dcut hDcut R outside cut hZero (De * ‖cut‖) hCoreBound
  refine ⟨Ret,fun f => (hOutside _).mp (hRetSupp f),?_,?_⟩
  · intro f
    rw [hRetRead]
    exact hCut f
  · intro f theta hTheta hf
    obtain ⟨x,hfVal,ho,hr⟩ := hFromCore f theta hTheta hf
    have he : Ret f = embed x := hUnique _ _ ((hOutside _).mp (hRetSupp f)) ho
      ((hRetRead f).trans hr.symm)
    exact ⟨x,hfVal,congrArg Subtype.val he⟩

run_cmd recordBoundary "SAME_ACTUAL_NATIVE_TARGET_BOUNDED_RETURN_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularNativeZeroTargetReadsAndReturnsItsActualCutoff
