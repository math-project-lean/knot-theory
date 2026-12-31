import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReadLoadAndTimeJetFeedTheSameEndEntrance
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPhysicalEndHasItsSpectralGreenIdentity
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndEntranceHasItsExactBufferedNormalGraph

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndSpectralColorAndNativeEntranceAreTheSameRead

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1341:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1341_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_bd63dbc723ca_B1341_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem restrict_l2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : Set ℝ) :
    ∃ R : Lp V 2 (volume : Measure ℝ) →L[ℂ] Lp V 2 ((volume : Measure ℝ).restrict s),
      ‖R‖ ≤ 1 ∧ ∀ f, (fun t : ℝ => R f t) =ᵐ[(volume : Measure ℝ).restrict s] fun t => f t := by
  let dt := (volume : Measure ℝ)
  let ds := dt.restrict s
  let r (f : Lp V 2 dt) := ((Lp.memLp f).restrict s).toLp (fun t => f t)
  have hr (f : Lp V 2 dt) : (fun t => r f t) =ᵐ[ds] fun t => f t :=
    ((Lp.memLp f).restrict s).coeFn_toLp
  let rl : Lp V 2 dt →ₗ[ℂ] Lp V 2 ds :=
    { toFun := r
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hr (f + g), hr f, hr g, (Lp.coeFn_add f g).restrict,
          Lp.coeFn_add (r f) (r g)] with t hfg hf hg ha hb
        rw [hfg, hb, Pi.add_apply, ha, Pi.add_apply, hf, hg]
      map_smul' := fun k f => by
        apply Lp.ext
        filter_upwards [hr (k • f), hr f, (Lp.coeFn_smul k f).restrict,
          Lp.coeFn_smul k (r f)] with t hk hf ha hb
        change r (k • f) t = (k • r f) t
        rw [hk, hb, Pi.smul_apply, ha, Pi.smul_apply, hf] }
  have hNorm (f : Lp V 2 dt) : ‖rl f‖ ≤ 1 * ‖f‖ := by
    change ‖r f‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hr f)]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_mono_measure f Measure.restrict_le_self)
  exact ⟨rl.mkContinuous 1 hNorm, LinearMap.mkContinuous_norm_le _ zero_le_one _, hr⟩

private theorem cylinder_measurePreserving
    {X P : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    (m : Measure X) (μ : Measure P) (s : Set P) (hs : IsOpen s)
    (c : X ≃ₜ s) (h : Measure.map (fun p => (c p).val) m = μ.restrict s) :
    MeasurePreserving c m (Measure.comap (Subtype.val : s → P) μ) := by
  let i : s → P := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hs.measurableSet
  have hc : Measurable c := c.continuous.measurable
  refine ⟨hc, hi.map_injective ?_⟩
  change Measure.map i (Measure.map c m) = Measure.map i (Measure.comap i μ)
  rw [Measure.map_map hi.measurable hc, map_comap_subtype_coe hs.measurableSet μ]
  exact h

private theorem ae_time_slices {Y T : Type*} [MeasurableSpace Y] [MeasurableSpace T]
    {μ : Measure Y} {ν : Measure T} [SFinite μ] [SFinite ν] {p : Y × T → Prop}
    (hp : ∀ᵐ z ∂μ.prod ν, p z) : ∀ᵐ t ∂ν, ∀ᵐ y ∂μ, p (y,t) := by
  have h : ∀ᵐ z ∂ν.prod μ, p (Prod.swap z) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
  exact Measure.ae_ae_of_ae_prod h

private theorem ae_eq_from_time_slices {Y T A : Type*} [MeasurableSpace Y] [MeasurableSpace T]
    [MeasurableSpace A] [MeasurableEq A] {μ : Measure Y} {ν : Measure T} [SFinite μ] [SFinite ν]
    {f g : Y × T → A} (hf : AEMeasurable f (μ.prod ν)) (hg : AEMeasurable g (μ.prod ν))
    (h : ∀ᵐ t ∂ν, ∀ᵐ y ∂μ, f (y,t) = g (y,t)) : f =ᵐ[μ.prod ν] g := by
  let F := hf.mk f
  let G := hg.mk g
  have hset : MeasurableSet {z : Y × T | F z = G z} :=
    measurableSet_eq_fun hf.measurable_mk hg.measurable_mk
  have hFG : F =ᵐ[μ.prod ν] G := by
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    apply (Measure.ae_ae_comm hset).mpr
    filter_upwards [h, ae_time_slices hf.ae_eq_mk, ae_time_slices hg.ae_eq_mk] with t ht hFt hGt
    filter_upwards [ht,hFt,hGt] with y hy hFy hGy
    exact hFy.symm.trans (hy.trans hGy)
  exact hf.ae_eq_mk.trans (hFG.trans hg.ae_eq_mk.symm)

private theorem measurable_real_multiplier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Nontrivial V] (χ : ℝ → ℝ) (M : Lp V 2 (volume : Measure ℝ) →L[ℂ] Lp V 2 (volume : Measure ℝ))
    (hM : ∀ f, (fun t : ℝ => M f t) =ᵐ[volume] fun t => (χ t : ℂ) • f t) :
    AEMeasurable χ (volume : Measure ℝ) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  let K (n : ℕ) := Icc (-(n : ℝ)) (n : ℝ)
  have hCover : (⋃ n : ℕ, K n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨n,hn⟩ := exists_nat_ge |t|
    exact mem_iUnion.mpr ⟨n,abs_le.mp hn⟩
  have hLoc (n : ℕ) : AEMeasurable χ ((volume : Measure ℝ).restrict (K n)) := by
    let w : ℝ → V := (K n).indicator (fun _ => x)
    have hK : MeasurableSet (K n) := measurableSet_Icc
    have hFinite : (volume : Measure ℝ) (K n) ≠ (⊤ : ℝ≥0∞) :=
      (isCompact_Icc (a := -(n : ℝ)) (b := (n : ℝ))).measure_lt_top.ne
    have hw : MemLp w 2 (volume : Measure ℝ) := memLp_indicator_const 2 hK x (Or.inr hFinite)
    let f := hw.toLp w
    let r (t : ℝ) := (inner ℂ x (M f t)).re / ‖x‖ ^ 2
    have hR : AEMeasurable r ((volume : Measure ℝ).restrict (K n)) := by
      apply AEMeasurable.mono_measure _ Measure.restrict_le_self
      exact ((Complex.continuous_re.comp (innerSL ℂ x).continuous).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (M f))).aemeasurable.div_const _
    refine hR.congr ?_
    filter_upwards [(hM f).restrict (s := K n), hw.coeFn_toLp.restrict (s := K n), ae_restrict_mem hK]
      with t ht hft htK
    change r t = χ t
    have hf : f t = x := hft.trans (Set.indicator_of_mem htK _)
    have hDen : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
    have hInner : inner ℂ x x = ((‖x‖ ^ (2 : ℕ) : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).trans (Complex.ofReal_pow ‖x‖ 2).symm
    dsimp only [r]
    rw [ht,hf,inner_smul_right,hInner,
      ← Complex.ofReal_mul,Complex.ofReal_re,mul_div_cancel_right₀ _ hDen]
  have h := AEMeasurable.iUnion hLoc
  rwa [hCover,Measure.restrict_univ] at h

run_cmd recordBoundary "EXACT_TAIL_RESTRICTION_AND_MEASURE_HELPERS"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_end_entrance_colors_and_zero_extension_intertwine_actual_time_multiplication :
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
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let EndR := fun e : Bool => Lp Color 2 (baseVol e);
  let dt := (volume : Measure ℝ);
  let dtTail := dt.restrict timeSet;
  S.GeometryConditions → S.BoundaryIsFlat → S.EndWeightConditions (fun e : Bool => e = false) →
  (∀ a : P,
    @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
      (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ q))) →
  (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
    ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) ∧
    (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
      f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
    (∀ (k : ℤ) (z : Model 4),
      z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart →
      f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
    (∀ z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart, 0 < f z)) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, Measurable (readTime e)) →
      let physVol := fun e : Bool => Measure.comap
        (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      let Input := fun e : Bool => WithLp 2 (Lp Color 2 (physVol e) × Lp Color 2 (physVol e));
      let μ := S.measure;
      let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
      let H0 := Lp Z 2 μ;
      ∀ (e : Bool),
      ∀ (cyl : Cyl e ≃ₜ (region e : Set P)),
        (∀ (p : Cyl e), (((cyl p).val : P).val : Completion.Ambient disk) =
          endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) →
        (∀ p : Cyl e, readTime e (cyl p).val = p.2.val) →
        Measure.map (fun p : Cyl e => (cyl p).val) (cylVol e) = μ.restrict (region e) →
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
      let L := Lp V 2 dt;
      let Tail := Lp V 2 dtTail;
      let A := Lp Color 2 (physVol e);
      ∀ (ColorRead : V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
        (Into : Input e ≃ₗᵢ[ℝ] Tail)
        (ZeroExt : Tail →ₗᵢ[ℂ] L),
        (∀ a : Input e, ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : E e) ∂baseVol e,
          let xy := WithLp.ofLp (ColorRead ((Into a) t.val));
          xy.1 y = a.fst (cyl (y,t)) ∧ xy.2 y = a.snd (cyl (y,t))) →
        (∀ a : Tail, (fun t : ℝ => ZeroExt a t) =ᵐ[dt]
          timeSet.indicator (fun t => a t)) →
      ∀ (Full : Fin 2 → L →L[ℝ] Lp Color 2 ((baseVol e).prod dt))
        (Local : Fin 2 → L →L[ℝ] A),
        (∀ f : L, ∀ᵐ t : ℝ ∂dt,
          ((fun y : E e => (ColorRead (f t)).fst y) =ᵐ[baseVol e] fun y => Full 0 f (y,t)) ∧
          ((fun y : E e => (ColorRead (f t)).snd y) =ᵐ[baseVol e] fun y => Full 1 f (y,t))) →
        (∀ (j : Fin 2) (f : L),
          (fun z : Cyl e => Local j f (cyl z)) =ᵐ[cylVol e]
            fun z => Full j f (z.1,z.2.val)) →
      ∀ (Frame : ∀ q : region e, Z ≃ₗᵢ[ℝ] Color) (Read : H0 →L[ℝ] A)
        (Extend : A →ₗᵢ[ℝ] H0),
        (∀ h : H0, (fun q : region e => Read h q) =ᵐ[physVol e] fun q => Frame q (h q.val)) →
        (∀ h : A, (fun q : P => Extend h q) =ᵐ[μ]
          fun q => @dite Z (q ∈ region e) (Classical.propDecidable _)
            (fun hq => (Frame ⟨q,hq⟩).symm (h ⟨q,hq⟩)) (fun _ => 0)) →
      ∃ Restrict : L →L[ℂ] Tail,
        ‖Restrict‖ ≤ 1 ∧
        (∀ f : L, (fun t : ℝ => Restrict f t) =ᵐ[dtTail] fun t => f t) ∧
        Restrict.comp ZeroExt.toContinuousLinearMap = ContinuousLinearMap.id ℂ Tail ∧
        (∀ f : L,
          Into.symm (Restrict f) = WithLp.toLp 2 (Local 0 f,Local 1 f)) ∧
        (∀ h : H0,
          (fun q : P => Extend (Local 0 (ZeroExt (Into (WithLp.toLp 2 (Read h,0))))) q) =ᵐ[μ]
            (region e).indicator (fun q => h q)) ∧
        ∀ (χ : ℝ → ℝ) (M : L →L[ℂ] L),
          (∀ f : L, (fun t : ℝ => M f t) =ᵐ[dt] fun t => (χ t : ℂ) • f t) →
          (∀ (j : Fin 2) (f : L),
            (fun q : region e => Local j (M f) q) =ᵐ[physVol e]
              fun q => χ (readTime e q.val) • Local j f q) ∧
          (∀ (j : Fin 2) (f : L),
            (fun q : P => Extend (Local j (M f)) q) =ᵐ[μ]
              fun q => χ (readTime e q) • Extend (Local j f) q) ∧
          ∀ h : H0,
            (fun q : P => Extend (Local 0 (M (ZeroExt (Into (WithLp.toLp 2 (Read h,0)))))) q) =ᵐ[μ]
              (region e).indicator (fun q => χ (readTime e q) • h q) := by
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
  letI : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color EndR dt dtTail
  intro hGeom hFlat hWeight hTangent hLift region readTime hOpen hRegion hTime hTimeMeas
  intro physVol Input μ Z H0 e cyl hPoint hClock hVol V vNorm vInner vComplete
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  intro L Tail A ColorRead Into ZeroExt hInto hZero Full Local hFull hLocal Frame Read Extend hRead hExtend
  obtain ⟨Restrict,hNorm,hRestrict⟩ := restrict_l2 (V := V) timeSet
  have hSet : MeasurableSet timeSet := isOpen_Ioi.measurableSet
  have hReg : MeasurableSet (region e) := (hOpen e).measurableSet
  have hLeft : Restrict.comp ZeroExt.toContinuousLinearMap = ContinuousLinearMap.id ℂ Tail := by
    ext1 a
    apply Lp.ext
    filter_upwards [hRestrict (ZeroExt a), (hZero a).restrict (s := timeSet), ae_restrict_mem hSet]
      with t ht hz hts
    change Restrict (ZeroExt a) t = a t
    exact ht.trans (hz.trans (Set.indicator_of_mem hts _))
  let : MeasurableSpace Color := borel Color
  let : BorelSpace Color := ⟨rfl⟩
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
  let : IsFiniteMeasure (baseVol e) :=
    patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) e) hν
  let : SigmaFinite timeVol :=
    SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by
      rw [map_comap_subtype_coe hSet]
      infer_instance)
  have hCyl : MeasurePreserving cyl (cylVol e) (physVol e) :=
    cylinder_measurePreserving (cylVol e) μ (region e) (hOpen e) cyl hVol
  have hCylBack : MeasurePreserving cyl.symm (physVol e) (cylVol e) :=
    MeasurePreserving.symm cyl.toMeasurableEquiv hCyl
  have timeAE {p : ℝ → Prop} (hp : ∀ᵐ t ∂dt, p t) : ∀ᵐ t : Time ∂timeVol, p t.val :=
    (ae_restrict_iff_subtype hSet).mp (ae_restrict_of_ae hp)
  have hCylAE (h : A) : AEMeasurable (fun z : Cyl e => h (cyl z)) (cylVol e) :=
    ((Lp.aestronglyMeasurable h).comp_measurePreserving hCyl).aemeasurable
  have fromCyl {p : region e → Prop} (hp : ∀ᵐ z ∂cylVol e, p (cyl z)) :
      ∀ᵐ q ∂physVol e, p q := by
    filter_upwards [hCylBack.quasiMeasurePreserving.ae hp] with q hq
    exact (cyl.apply_symm_apply q) ▸ hq
  have hLocalRows (f : L) : ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : E e) ∂baseVol e,
      Local 0 f (cyl (y,t)) = (ColorRead (f t.val)).fst y ∧
      Local 1 f (cyl (y,t)) = (ColorRead (f t.val)).snd y := by
    filter_upwards [timeAE (hFull f), ae_time_slices (hLocal 0 f), ae_time_slices (hLocal 1 f)]
      with t hF h0 h1
    filter_upwards [hF.1,hF.2,h0,h1] with y hf0 hf1 hl0 hl1
    exact ⟨hl0.trans hf0.symm,hl1.trans hf1.symm⟩
  have hPair (f : L) : Into.symm (Restrict f) = WithLp.toLp 2 (Local 0 f, Local 1 f) := by
    let x := Into.symm (Restrict f)
    have ht : ∀ᵐ t : Time ∂timeVol, Restrict f t.val = f t.val :=
      (ae_restrict_iff_subtype hSet).mp (hRestrict f)
    have hRows : ∀ᵐ t : Time ∂timeVol, ∀ᵐ y : E e ∂baseVol e,
        x.fst (cyl (y,t)) = Local 0 f (cyl (y,t)) ∧
        x.snd (cyl (y,t)) = Local 1 f (cyl (y,t)) := by
      filter_upwards [ht,hInto x,hLocalRows f] with t htf hi hl
      filter_upwards [hi,hl] with y hiy hly
      have hVal : Into x t.val = f t.val :=
        (congrArg (fun a : Tail => a t.val) (Into.apply_symm_apply (Restrict f))).trans htf
      change (ColorRead (Into x t.val)).fst y = x.fst (cyl (y,t)) ∧
        (ColorRead (Into x t.val)).snd y = x.snd (cyl (y,t)) at hiy
      rw [hVal] at hiy
      exact ⟨hiy.1.symm.trans hly.1.symm,hiy.2.symm.trans hly.2.symm⟩
    apply WithLp.ofLp_injective
    apply Prod.ext
    · apply Lp.ext
      exact fromCyl (ae_eq_from_time_slices (hCylAE x.fst) (hCylAE (Local 0 f))
        (hRows.mono fun _ h => h.mono fun _ h' => h'.1))
    · apply Lp.ext
      exact fromCyl (ae_eq_from_time_slices (hCylAE x.snd) (hCylAE (Local 1 f))
        (hRows.mono fun _ h => h.mono fun _ h' => h'.2))
  run_tac liftM (recordBoundary "SAME_TWO_LOCAL_COLORS_ON_ORIGINAL_END")
  have pull {p : P → Prop} (hp : ∀ᵐ q ∂μ, p q) : ∀ᵐ q : region e ∂physVol e, p q.val :=
    (ae_restrict_iff_subtype hReg).mp (ae_restrict_of_ae hp)
  have glue {p : P → Prop} (hp : ∀ᵐ q : region e ∂physVol e, p q.val) (hz : ∀ q ∉ region e, p q) :
      ∀ᵐ q ∂μ, p q := by
    filter_upwards [(ae_restrict_iff' hReg).mp ((ae_restrict_iff_subtype hReg).mpr hp)] with q hq
    by_cases h : q ∈ region e
    · exact hq h
    · exact hz q h
  let decode (a : A) (q : P) : Z :=
    if hq : q ∈ region e then (Frame ⟨q,hq⟩).symm (a ⟨q,hq⟩) else 0
  have hDecode (a : A) : (fun q : P => Extend a q) =ᵐ[μ] decode a := hExtend a
  have hIn (a : A) (q : region e) : decode a q.val = (Frame q).symm (a q) :=
    dite_eq_left q.property
  have hOut (a : A) (q : P) (hq : q ∉ region e) : decode a q = 0 :=
    dite_eq_right hq
  let entrance (h : H0) : L := ZeroExt (Into (WithLp.toLp 2 (Read h, 0)))
  have hEntrance (h : H0) : Local 0 (entrance h) = Read h := by
    let x : Input e := WithLp.toLp 2 (Read h, 0)
    have hR : Restrict (ZeroExt (Into x)) = Into x := DFunLike.congr_fun hLeft (Into x)
    have h := hPair (entrance h)
    change Into.symm (Restrict (ZeroExt (Into x))) = _ at h
    rw [hR, Into.symm_apply_apply] at h
    exact (congrArg (fun z : Input e => z.fst) h).symm
  have hIndicator (h : H0) : (fun q : P => Extend (Local 0 (entrance h)) q) =ᵐ[μ]
      (region e).indicator (fun q => h q) := by
    rw [hEntrance]
    refine (hDecode (Read h)).trans (glue ?_ ?_)
    · filter_upwards [hRead h] with q hq
      change decode (Read h) q.val = (region e).indicator (fun p => h p) q.val
      rw [hIn, hq, LinearIsometryEquiv.symm_apply_apply, Set.indicator_of_mem q.property]
    · intro q hq
      rw [hOut _ q hq,Set.indicator_of_notMem hq]
  refine ⟨Restrict,hNorm,hRestrict,hLeft,hPair,hIndicator,?_⟩
  intro χ M hM
  have hMulLocal (j : Fin 2) (f : L) :
      (fun q : region e => Local j (M f) q) =ᵐ[physVol e]
        fun q => χ (readTime e q.val) • Local j f q := by
    rcases subsingleton_or_nontrivial V with hv | hv
    · letI := hv
      have hzero (a : L) : a = 0 := Lp.ext (.of_forall fun _ => Subsingleton.elim _ _)
      rw [hzero (M f), hzero f, map_zero]
      filter_upwards [Lp.coeFn_zero (E := Color) (p := 2) (μ := physVol e)] with q hq
      change (0 : A) q = χ (readTime e q.val) • (0 : A) q
      change (0 : A) q = 0 at hq
      rw [hq,smul_zero]
    · letI := hv
      have hχ : AEMeasurable χ dt := measurable_real_multiplier χ M hM
      have hTimeSub : MeasurePreserving ((↑) : Time → ℝ) timeVol dtTail :=
        ⟨measurable_subtype_coe,map_comap_subtype_coe hSet dt⟩
      have hTimeCyl : Measure.QuasiMeasurePreserving (fun z : Cyl e => z.2.val) (cylVol e) dt :=
        (hTimeSub.quasiMeasurePreserving.mono_right
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).comp
            Measure.quasiMeasurePreserving_snd
      have hχCyl : AEMeasurable (fun z : Cyl e => χ z.2.val) (cylVol e) :=
        (hχ.aestronglyMeasurable.comp_quasiMeasurePreserving hTimeCyl).aemeasurable
      have hPairMul : ∀ᵐ t : Time ∂timeVol, ∀ᵐ y : E e ∂baseVol e,
          Local 0 (M f) (cyl (y,t)) = χ (readTime e (cyl (y,t)).val) • Local 0 f (cyl (y,t)) ∧
          Local 1 (M f) (cyl (y,t)) = χ (readTime e (cyl (y,t)).val) • Local 1 f (cyl (y,t)) := by
        filter_upwards [timeAE (hM f),hLocalRows f,hLocalRows (M f)] with t ht hf hm
        have hReal : M f t.val = χ t.val • f t.val := ht
        have hColor : ColorRead (M f t.val) = χ t.val • ColorRead (f t.val) := by
          rw [hReal, map_smul]
        have h0 : (fun y : E e => (ColorRead (M f t.val)).fst y) =ᵐ[baseVol e]
            fun y => χ t.val • (ColorRead (f t.val)).fst y := by
          rw [hColor]
          exact Lp.coeFn_smul _ _
        have h1 : (fun y : E e => (ColorRead (M f t.val)).snd y) =ᵐ[baseVol e]
            fun y => χ t.val • (ColorRead (f t.val)).snd y := by
          rw [hColor]
          exact Lp.coeFn_smul _ _
        filter_upwards [hf,hm,h0,h1] with y hfy hmy h0y h1y
        rw [hClock (y,t)]
        exact ⟨hmy.1.trans (h0y.trans (congrArg (χ t.val • ·) hfy.1.symm)),
          hmy.2.trans (h1y.trans (congrArg (χ t.val • ·) hfy.2.symm))⟩
      have hRMeas : AEMeasurable (fun z : Cyl e =>
          χ (readTime e (cyl z).val) • Local j f (cyl z)) (cylVol e) := by
        have hClockMeas : AEMeasurable (fun z : Cyl e => χ (readTime e (cyl z).val)) (cylVol e) :=
          hχCyl.congr (.of_forall fun z => congrArg χ (hClock z).symm)
        exact hClockMeas.smul (hCylAE (Local j f))
      apply fromCyl
      refine ae_eq_from_time_slices (hCylAE (Local j (M f))) hRMeas ?_
      fin_cases j
      · exact hPairMul.mono fun _ h => h.mono fun _ h' => h'.1
      · exact hPairMul.mono fun _ h => h.mono fun _ h' => h'.2
  have hMulExtend (j : Fin 2) (f : L) : (fun q : P => Extend (Local j (M f)) q) =ᵐ[μ]
      fun q => χ (readTime e q) • Extend (Local j f) q := by
    have hDecoded : decode (Local j (M f)) =ᵐ[μ]
        fun q => χ (readTime e q) • decode (Local j f) q := by
      apply glue
      · filter_upwards [hMulLocal j f] with q hq
        change decode (Local j (M f)) q.val = χ (readTime e q.val) • decode (Local j f) q.val
        rw [hIn, hIn, hq, map_smul]
      · intro q hq
        change decode (Local j (M f)) q = χ (readTime e q) • decode (Local j f) q
        rw [hOut _ q hq, hOut _ q hq, smul_zero]
    exact (hDecode (Local j (M f))).trans (hDecoded.trans
      ((hDecode (Local j f)).symm.mono fun q hq => congrArg (χ (readTime e q) • ·) hq))
  refine ⟨hMulLocal,hMulExtend,?_⟩
  intro h
  refine (hMulExtend 0 (entrance h)).trans ?_
  filter_upwards [hIndicator h] with q hq
  change χ (readTime e q) • Extend (Local 0 (entrance h)) q =
    (region e).indicator (fun q => χ (readTime e q) • h q) q
  rw [hq]
  by_cases hm : q ∈ region e
  · rw [Set.indicator_of_mem hm,Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm,Set.indicator_of_notMem hm,smul_zero]

run_cmd recordBoundary "SAME_GLOBAL_NATIVE_END_READ_CUTOFF_AND_ZERO_EXTENSION"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndSpectralColorAndNativeEntranceAreTheSameRead
