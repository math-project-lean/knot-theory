import KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalGraphLocalizesOnItsExactEndSquareStripPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalGraphCommutesWithItsActualTimeTranslation
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips
import KnotHolonomy.ProofExecution20261113.OriginalASDOverlapBoundedLocalReturnsSummablyEnterTheNativeCompletion
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteLocalReturnsGlueOnTheSameNativeCompactEndStrip
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
namespace KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedNativeEndStripsGiveTheirBoundedGlobalReturn

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1337:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1aec65b64776_B1337_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open MeasureTheory.Measure

private theorem colored_full_transfer {E V Color : Type*}
    [MeasurableSpace E] (base : Measure E) [SFinite base]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Color] [NormedSpace ℝ Color]
    [MeasurableSpace Color] [BorelSpace Color] [MeasurableEq Color]
    (C : V ≃ₗᵢ[ℝ] WithLp 2 (Lp Color 2 base × Lp Color 2 base))
    (Full : Fin 2 → Lp V 2 (volume : Measure ℝ) → Lp Color 2 (base.prod volume))
    (hFull : ∀ f, ∀ᵐ t ∂(volume : Measure ℝ),
      ((fun x : E => (C (f t)).fst x) =ᵐ[base] fun x => Full 0 f (x,t)) ∧
      ((fun x : E => (C (f t)).snd x) =ᵐ[base] fun x => Full 1 f (x,t)))
    (j : Fin 2) (u v : Lp V 2 (volume : Measure ℝ)) (a : ℝ → ℝ) (ha : Measurable a)
    (s : ℝ) (h : (fun t : ℝ => u t) =ᵐ[(volume : Measure ℝ)]
      fun t => a t • v (t+s)) :
    (fun z : E × ℝ => Full j u z) =ᵐ[base.prod volume]
      fun z => a z.2 • Full j v (z.1,z.2+s) := by
  let T : E × ℝ → E × ℝ := fun z => (z.1,z.2+s)
  have hm : Measurable T := measurable_fst.prodMk (measurable_snd.add_const s)
  have hA : MeasurableSet {z : E × ℝ | Full j u z = a z.2 • Full j v (T z)} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (Full j u)).measurable
      ((ha.comp measurable_snd).smul ((Lp.stronglyMeasurable (Full j v)).measurable.comp hm))
  apply (Measure.ae_prod_iff_ae_ae hA).mpr
  apply (Measure.ae_ae_comm hA).mpr
  have hs := (measurePreserving_add_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae
    (hFull v)
  filter_upwards [hFull u,hs,h] with t hu hv ht
  change u t = a t • v (t+s) at ht
  fin_cases j
  · have hC : (C (u t)).fst = a t • (C (v (t+s))).fst := by
      rw [ht,map_smul]
      rfl
    filter_upwards [hu.1,hv.1,Lp.coeFn_smul (a t) (C (v (t+s))).fst] with x hx hy hsm
    change Full 0 u (x,t) = a t • Full 0 v (x,t+s)
    rw [← hx,hC,hsm]
    exact congrArg (fun z => a t • z) hy
  · have hC : (C (u t)).snd = a t • (C (v (t+s))).snd := by
      rw [ht,map_smul]
      rfl
    filter_upwards [hu.2,hv.2,Lp.coeFn_smul (a t) (C (v (t+s))).snd] with x hx hy hsm
    change Full 1 u (x,t) = a t • Full 1 v (x,t+s)
    rw [← hx,hC,hsm]
    exact congrArg (fun z => a t • z) hy

private theorem cylinder_inclusion {E : Type*} [MeasurableSpace E]
    (base : Measure E) [SFinite base] :
    QuasiMeasurePreserving (fun z : E × ↥(Ioi (1 : ℝ)) => (z.1,z.2.val))
      (base.prod ((volume : Measure ℝ).comap Subtype.val)) (base.prod volume) := by
  let tm := (volume : Measure ℝ).comap (Subtype.val : ↥(Ioi (1 : ℝ)) → ℝ)
  let : SigmaFinite tm := SigmaFinite.of_map tm measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)
  have h : MeasurePreserving (Subtype.val : ↥(Ioi (1 : ℝ)) → ℝ) tm
      ((volume : Measure ℝ).restrict (Ioi 1)) :=
    measurePreserving_subtype_coe measurableSet_Ioi
  exact ((MeasurePreserving.id base).prod h).quasiMeasurePreserving.mono_right
    (Measure.prod_mono le_rfl Measure.restrict_le_self).absolutelyContinuous

private theorem zero_off_norm_eq {P W : Type*}
    [MeasurableSpace P] [NormedAddCommGroup W]
    (μ : Measure P) (A B : Set P) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (push : P → P) (hPush : MeasurePreserving push (μ.restrict A) (μ.restrict B))
    (f g : Lp W 2 μ)
    (hf : ∀ᵐ q ∂μ, q ∉ A → f q = 0)
    (hg : ∀ᵐ q ∂μ, q ∉ B → g q = 0)
    (hfg : (fun q => ‖f q‖) =ᵐ[μ.restrict A] fun q => ‖g (push q)‖) :
    ‖f‖ = ‖g‖ := by
  classical
  have hn (D : Set P) (hD : MeasurableSet D) (s : Lp W 2 μ)
      (hs : ∀ᵐ q ∂μ, q ∉ D → s q = 0) :
      eLpNorm (fun q => ‖s q‖) 2 (μ.restrict D) = eLpNorm s 2 μ := by
    have hid : D.indicator (fun q => s q) =ᵐ[μ] fun q => s q := by
      filter_upwards [hs] with q hq
      by_cases hm : q ∈ D
      · simp [hm]
      · simp [hm,hq hm]
    rw [eLpNorm_norm (fun q => s q) ((Lp.aestronglyMeasurable s).mono_measure Measure.restrict_le_self)]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hD,eLpNorm_congr_ae hid]
  have hs : eLpNorm (fun q => ‖g (push q)‖) 2 (μ.restrict A) =
      eLpNorm (fun q => ‖g q‖) 2 (μ.restrict B) :=
    eLpNorm_comp_measurePreserving
      ((Lp.aestronglyMeasurable g).norm.mono_measure Measure.restrict_le_self) hPush
  rw [Lp.norm_def,Lp.norm_def,← hn A hA f hf,← hn B hB g hg,eLpNorm_congr_ae hfg,hs]

private theorem square_sum_bounded {a b : ℕ → ℝ} (A C n : ℝ)
    (ha0 : ∀ m, 0 ≤ a m) (h : ∀ m, a m ≤ A * b m)
    (hs : Summable (fun m => b m ^ 2)) (hbound : ∑' m, b m ^ 2 ≤ C ^ 2 * n ^ 2) :
    Summable (fun m => a m ^ 2) ∧ ∑' m, a m ^ 2 ≤ (C*A)^2 * n ^ 2 := by
  have hle (m : ℕ) : a m ^ 2 ≤ A ^ 2 * b m ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (ha0 m) (h m) 2
  have hsb : Summable (fun m => A^2 * b m^2) := hs.mul_left _
  have hsa := hsb.of_nonneg_of_le (fun m => sq_nonneg (a m)) hle
  refine ⟨hsa,?_⟩
  calc
    (∑' m, a m ^ 2) ≤ ∑' m, A ^ 2 * b m ^ 2 := hsa.tsum_le_tsum hle hsb
    _ = A ^ 2 * ∑' m, b m ^ 2 := tsum_mul_left
    _ ≤ A ^ 2 * (C ^ 2 * n ^ 2) := mul_le_mul_of_nonneg_left hbound (sq_nonneg A)
    _ = _ := by ring

run_cmd recordBoundary "SAME_COLOR_FULL_READ_AND_SUPPORTED_NORM_TRANSPORT"

set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
theorem the_original_native_end_returns_glue_with_the_same_translated_strip_energy :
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
  S.GeometryConditions →
  ∀ reducible : Bool → Prop, S.EndWeightConditions reducible →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
       (∀ e, Measurable (readTime e)) →
       ∀ cyl : ∀ e, Cyl e ≃ₜ (region e : Set P),
         (∀ e (p : Cyl e),
           (((cyl e p).val : P).val : Completion.Ambient disk) =
             endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) →
         (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) →
         (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
           S.measure.restrict (region e)) →
       ∀ (e : Bool) (p₀ : UnitS3 × Completion.PositiveTime),
         endMap e p₀ ∉ Set.range (Completion.surfaceMap disk) →
       let μ := (S.measure : Measure P);
       let physVol := Measure.comap (Subtype.val : region e → P) μ;
       let ad := ASDAdjoint.AdjointModel;
       let Adj := ASDAdjoint.Fiber S.bundle;
       let Color := SU2HilbertTrace.HilbertSU2;
       let ConeL := Lp Color 2 (baseVol e);
       let EndColor := Lp Color 2 physVol;
       let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
       let ZL := Lp Z 2 μ;
       let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
       let idColor := AdjointModelIdentification.modelIdentification.val;
       let g := S.metricData.metric;
       let J := S.adjoint;
       let Aref := S.reference.val.val;
       let Dref := S.nativeAdjoint;
       let zeroRead := fun (a : Tensor) (p : P) =>
         CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
           ad g p ASDDomains.coefficientBasis (a p);
       let Jet := ASDDomains.JetSpace μ 0 2;
       let Native := ASDDomains.SobolevJetSet S.bundle J S.atlas g μ Aref Dref 0 2;
       ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
       ∀ (ColorFrame : ∀ q : region e, Z ≃ₗᵢ[ℝ] Color) (Extend : EndColor →ₗᵢ[ℝ] ZL),
         (∀ (q : region e) (a : Tensor),
           ColorFrame q (zeroRead a q.val) =
             idColor (originalActualAdjointEndCoefficient S.bundle e q.val (a q.val 0))) →
         (∀ h : EndColor, (fun q : P => Extend h q) =ᵐ[μ]
           fun q => @dite Z (q ∈ region e) (Classical.propDecidable _)
             (fun hq => (ColorFrame ⟨q,hq⟩).symm (h ⟨q,hq⟩)) (fun _ => 0)) →
∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
    (TB : V →ₗ.[ℂ] V),
    (∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    (∀ j : ℕ, 0 ≤ freq e j) →
    (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    let δ := S.delta false;
     ∀ (T0 Tt Ttt Tww Bop : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
        fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Bop f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
      let κ := normalShift δ e;
      let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;
       let tr := Real.smoothTransition;
       let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * tr (t - 2));
       let step := fun t : ℝ => tr (2 * (t - 3 / 2));
       let bStrip := fun (m : ℕ) (t : ℝ) => step (t - m) - step (t - (m + 1 : ℕ));
       let c := fun (p : Fin 2) (m : ℕ) (t : ℝ) => cut t ^ (p.val + 1) * bStrip m t;
       let slab := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
        letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
        let src := fun (m : ℕ) => {q : P | q ∈ region e ∧ readTime e q ∈ slab m};
        let σ := fun t : ℝ => Real.smoothTransition (8 * (t - 11 / 8)) *
          Real.smoothTransition (8 * (25 / 8 - t));
        ∀ (C : V ≃ₗᵢ[ℝ] WithLp 2 (ConeL × ConeL)),
        ∀ (Full : Fin 2 → L →L[ℝ] Lp Color 2 ((baseVol e).prod dt))
          (Local : Fin 2 → L →L[ℝ] EndColor),
          (∀ f : L, ∀ᵐ t : ℝ ∂dt,
            ((fun y : E e => (C (f t)).fst y) =ᵐ[baseVol e] fun y => Full 0 f (y,t)) ∧
            ((fun y : E e => (C (f t)).snd y) =ᵐ[baseVol e] fun y => Full 1 f (y,t))) →
          (∀ (j : Fin 2) (f : L),
            (fun z : Cyl e => Local j f (cyl e z)) =ᵐ[cylVol e]
              fun z => Full j f (z.1,z.2.val)) →
        ∀ (Rloc : ℕ → Fin 2 → L →L[ℝ] X),
          (∀ (m : ℕ) (j : Fin 2) (f : L),
            (fun z : P => (Rloc m j f).val.ofLp 0 z) =ᵐ[μ]
              fun z => (σ (readTime e z - m)) ^ 2 • Extend (Local j (T0 f)) z) →
          (∀ (m : ℕ) (j : Fin 2) (f : L) (k : Fin 3),
            ∀ᵐ z : P ∂μ, z ∉ src m → (Rloc m j f).val.ofLp k z = 0) →
       ∃ Cenergy > (0 : ℝ),
         ∃ (M0 M1 M2 Gstrip : Fin 2 → ℕ → L →L[ℂ] L),
           (∀ p m f, (fun t : ℝ => M0 p m f t) =ᵐ[dt] fun t => (c p m t : ℂ) • f t) ∧
           (∀ p m f, (fun t : ℝ => M1 p m f t) =ᵐ[dt]
             fun t => ((deriv (c p m) t : ℝ) : ℂ) • f t) ∧
           (∀ p m f, (fun t : ℝ => M2 p m f t) =ᵐ[dt]
             fun t => ((deriv (deriv (c p m)) t : ℝ) : ℂ) • f t) ∧
           (∀ p m, Gstrip p m = M0 p m - (2 : ℂ) • (M1 p m).comp Tt - (M2 p m).comp T0) ∧
           (∀ p m,
             T0.comp (Gstrip p m) = (M0 p m).comp T0 ∧
             Tt.comp (Gstrip p m) = (M0 p m).comp Tt + (M1 p m).comp T0 ∧
             Ttt.comp (Gstrip p m) =
               (M0 p m).comp Ttt + (2 : ℂ) • (M1 p m).comp Tt + (M2 p m).comp T0 ∧
             Tww.comp (Gstrip p m) = (M0 p m).comp Tww ∧
             Bop.comp (Gstrip p m) = (M0 p m).comp Bop - (2 : ℂ) • (M1 p m).comp Tt -
               (M2 p m + ((2 * κ : ℝ) : ℂ) • M1 p m).comp T0 ∧
             Bo.comp (Gstrip p m) = (M0 p m).comp Bo - (2 : ℂ) • (M1 p m).comp Tt -
               (M2 p m - ((2 * κ : ℝ) : ℂ) • M1 p m).comp T0) ∧
           (∀ p m (f : L), ∀ᵐ t ∂dt, t ∉ slab m → Gstrip p m f t = 0) ∧
           (∀ p m (f : L),
             ‖Gstrip p m f‖ ^ 2 ≤ Cenergy ^ 2 *
               ∫ t in slab m, (‖f t‖ ^ 2 + ‖Tt f t‖ ^ 2 + ‖T0 f t‖ ^ 2) ∂dt) ∧
           (∀ p (f : L),
             Summable (fun m : ℕ => ‖Gstrip p m f‖ ^ 2) ∧
             (∑' m : ℕ, ‖Gstrip p m f‖ ^ 2) ≤ Cenergy ^ 2 * ‖f‖ ^ 2) ∧
            ∃ R : Fin 2 → Fin 2 → L →L[ℝ] X,
              (∀ p j, ‖R p j‖ ≤ Real.sqrt 2 * (Cenergy * ‖Rloc 0 j‖)) ∧
              (∀ p j f,
                HasSum (fun m : ℕ => Rloc m j (Gstrip p m f)) (R p j f)) ∧
              (∀ (p j : Fin 2) (f : L) (k : Fin 3), ∀ᵐ z : P ∂μ,
                HasSum (fun m : ℕ => (Rloc m j (Gstrip p m f)).val.ofLp k z)
                  ((R p j f).val.ofLp k z)) ∧
              ∀ (p j : Fin 2) (f : L),
                (fun z : P => (R p j f).val.ofLp 0 z) =ᵐ[μ]
                  fun z => (cut (readTime e z)) ^ (p.val + 1) •
                    Extend (Local j (T0 f)) z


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
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap hGeom reducible hWeight
  intro region readTime hOpen hRegion hTime hTimeMeas cyl hCylPoint hCylTime hCylMeasure e p₀ hp₀
  intro μ physVol ad Adj Color ConeL EndColor Z ZL Tensor idColor g J Aref Dref
  intro zeroRead Jet Native X hX ColorFrame Extend hColorFrame hExtend
  intro V _ _ _ b freq TB hTB hfreq hfinite dt L F q τ ang δ T0 Tt Ttt Tww Bop
  intro hT0 hTt hTtt hTww hBop κ Bo tr cut step bStrip c slab
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  intro src σ C Full Local hFull hLocal Rloc hRzero hRsupport
  obtain ⟨Cenergy,hCe,M0,M1,M2,Gstrip,hM0,hM1,hM2,hGdef,hGraphJet,hStripSupp,hEnergy,hEsum⟩ :=
    OriginalASDNormalGraphLocalizesOnItsExactEndSquareStripPartition.the_same_normal_graph_consumes_each_actual_cutoff_strip_with_summable_energy
      V b freq e TB hTB hfreq hfinite δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  refine ⟨Cenergy,hCe,M0,M1,M2,Gstrip,hM0,hM1,hM2,hGdef,hGraphJet,hStripSupp,hEnergy,hEsum,?_⟩
  obtain ⟨shift,hShiftAe,_,_,_,hComm,_⟩ :=
    OriginalASDNormalGraphCommutesWithItsActualTimeTranslation.the_same_normal_graph_and_all_its_used_jets_commute_with_actual_time_translation
      V b freq e TB hTB hfreq hfinite δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨_,_,_,_,hCutSmooth,hPartition,hOverlap,_⟩ :=
    OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips.the_same_original_end_cutoff_and_square_have_uniform_translated_strip_partition.{u}
  run_tac liftM (recordBoundary "EXACT_ENERGY_AND_ACTUAL_TIME_SHIFT")
  letI : SigmaFinite (baseVol e) :=
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure_sigmaFinite (ASDGeometry.endKnot e) (ν : ℝ)
  let inc : Cyl e → E e × ℝ := fun z => (z.1,z.2.val)
  have hInc : QuasiMeasurePreserving inc (cylVol e) ((baseVol e).prod dt) :=
    cylinder_inclusion (baseVol e)
  let Rg := region e
  have hRg : MeasurableSet Rg := (hOpen e).measurableSet
  let emb : Cyl e → P := fun z => (cyl e z).val
  have hEmb : MeasurableEmbedding emb :=
    (MeasurableEmbedding.subtype_coe hRg).comp (cyl e).toMeasurableEquiv.measurableEmbedding
  have liftAE {p : P → Prop} (hp : ∀ᵐ z ∂cylVol e, p (emb z)) :
      ∀ᵐ z ∂μ.restrict Rg, p z := by
    rw [← hCylMeasure e]
    exact hEmb.ae_map_iff.mpr hp
  let localRead (j : Fin 2) (f : L) (x : P) : Color :=
    if hx : x ∈ Rg then Local j f ⟨x,hx⟩ else 0
  let fullRead (j : Fin 2) (f : L) (x : P) : Color :=
    if hx : x ∈ Rg then Full j f (inc ((cyl e).symm ⟨x,hx⟩)) else 0
  have hLocalAt (j : Fin 2) (f : L) :
      localRead j f =ᵐ[μ.restrict Rg] fullRead j f := by
    apply liftAE
    filter_upwards [hLocal j f] with z hz
    have hmem : emb z ∈ Rg := (cyl e z).property
    change Local j f (cyl e z) = Full j f (z.1,z.2.val) at hz
    simpa only [localRead,fullRead,dite_eq_left hmem,emb,inc,Subtype.eta,
      Homeomorph.symm_apply_apply] using hz
  have hTransportFull (j : Fin 2) (f f' : L) (a : ℝ → ℝ) (ha : Measurable a) (s : ℝ)
      (h : (fun t : ℝ => f t) =ᵐ[dt] fun t => a t • f' (t+s)) :
      ∀ᵐ z ∂cylVol e, Full j f (inc z) = a z.2.val • Full j f' (z.1,z.2.val+s) :=
    hInc.ae (colored_full_transfer (baseVol e) C (fun j f => Full j f) hFull j f f' a ha s h)
  have hsrcOpen (m : ℕ) : IsOpen (src m) := by
    have hcont : Continuous (fun q : Rg => readTime e q.val) := by
      have heq : (fun q : Rg => readTime e q.val) =
          (fun q : Rg => ((cyl e).symm q).2.val) := by
        funext q
        simpa only [Homeomorph.apply_symm_apply] using hCylTime e ((cyl e).symm q)
      rw [heq]
      exact continuous_subtype_val.comp (continuous_snd.comp (cyl e).symm.continuous)
    let A : Set Rg := (fun q : Rg => readTime e q.val) ⁻¹' slab m
    have hopen : IsOpen A := isOpen_Ioo.preimage hcont
    have hEq : (Subtype.val : Rg → P) '' A = src m := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.property,hq⟩
      · rintro ⟨hx,ht⟩
        exact ⟨⟨x,hx⟩,ht,rfl⟩
    rw [← hEq]
    exact (hOpen e).isOpenMap_subtype_val _ hopen
  obtain ⟨cyl',hCylPoint',_,_,hPhysShift⟩ :=
    OriginalASDTimeShiftPreservesLocalCompletedCovariantJetNorms.the_same_actual_time_shift_preserves_local_native_jet_norms_of_matching_completed_values
      S hGeom reducible hWeight region readTime hOpen hRegion hTime
  have hCylEq (e' : Bool) (z : Cyl e') : cyl' e' z = cyl e' z :=
    Subtype.ext (Subtype.ext ((hCylPoint' e' z).trans (hCylPoint e' z).symm))
  have hNorm (m : ℕ) (j : Fin 2) (f : L) : ‖Rloc m j f‖ ≤ ‖Rloc 0 j‖ * ‖f‖ := by
    let a := (m : ℝ)
    have ha : 0 ≤ a := Nat.cast_nonneg m
    obtain ⟨trans,_,_,_,_,_,hForward,hTimeShift,_,_,hSlab,Read,_,hRead,hNormRead⟩ :=
      hPhysShift e a ha p₀ hp₀
    let Tail : Set P := {x | x ∈ Rg ∧ 1+a < readTime e x}
    let push : P → P := Rg.piecewise trans id
    let target : Set P := {x | x ∈ Tail ∧ readTime e x - a ∈ slab 0}
    have htgt : target = src m := by
      ext x
      change ((x ∈ Rg ∧ 1+a < readTime e x) ∧
          (5/4 : ℝ) + (0 : ℕ) < readTime e x-a ∧ readTime e x-a < 13/4+(0 : ℕ)) ↔
        (x ∈ Rg ∧ (5/4 : ℝ)+m < readTime e x ∧ readTime e x < 13/4+m)
      simp only [Nat.cast_zero,add_zero]
      dsimp [a]
      constructor
      · rintro ⟨⟨hx,_⟩,hl,hr⟩
        exact ⟨hx,by linarith,by linarith⟩
      · rintro ⟨hx,hl,hr⟩
        exact ⟨⟨hx,by linarith⟩,by linarith,by linarith⟩
    have hPush : MeasurePreserving push (μ.restrict (src 0)) (μ.restrict (src m)) := by
      rw [← htgt]
      exact (hSlab (slab 0) measurableSet_Ioo).2.2.1
    have hsub0 : src 0 ⊆ Rg := fun _ hx => hx.1
    have hsubm : src m ⊆ Rg := fun _ hx => hx.1
    have hle0 := (Measure.restrict_mono hsub0 (le_refl μ)).absolutelyContinuous.ae_le
    have hlem := (Measure.restrict_mono hsubm (le_refl μ)).absolutelyContinuous.ae_le
    have hread (x : Rg) (w : Z) : Read x.val w = ColorFrame x w := by
      let H := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)
      let fiberRead : Adj x.val →ₗᵢ[ℝ] H :=
        CFCMetricReadout.originalFiberIsometry (V := Adj) ad x.val ASDDomains.coefficientBasis
      have hdim : Module.finrank ℝ (Adj x.val) = Module.finrank ℝ H := by
        calc
          Module.finrank ℝ (Adj x.val) = Module.finrank ℝ ad :=
            (VectorBundle.continuousLinearEquivAt ℝ ad Adj x.val).toLinearEquiv.finrank_eq
          _ = Module.finrank ℝ H := by simp [H,ad]
      have hSurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp fiberRead.injective
      obtain ⟨v,hv⟩ := hSurj (WithLp.toLp 2 (fun i => w (Fin.elim0,i)))
      let T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) x.val) (Adj x.val) :=
        ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) x.val) v
      let U : Tensor := fun y =>
        if hy : y = x.val then hy.symm ▸ T else 0
      have hUx : U x.val = T := by
        simp [U]
      have hU : zeroRead U x.val = w := by
        apply PiLp.ext
        intro i
        change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
          ad g x.val ASDDomains.coefficientBasis (U x.val) i = w i
        rw [hUx,CFCMetricReadout.originalTensorReadout_full_value]
        change CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis x.val v i.2 = w i
        have hvRead := congrFun
          (CFCMetricReadout.originalFiberIsometry_full_value (n := 4) (V := Adj)
            ad x.val ASDDomains.coefficientBasis) v
        have hEq : CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis x.val v i.2 =
            w (Fin.elim0,i.2) :=
          congrArg (fun s : H => s i.2) (hvRead.symm.trans hv)
        have hIndex : ((Fin.elim0 : Fin 0 → Fin 4), i.2) = i :=
          Prod.ext (Subsingleton.elim _ _) rfl
        exact hEq.trans (congrArg (fun a : (Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension => w a) hIndex)
      rw [← hU, hRead x.val x.property U, hColorFrame x U]
    let f₀ : L := shift a f
    let u₀ : L := T0 f₀
    let u₁ : L := T0 f
    have ht : (fun t : ℝ => u₀ t) =ᵐ[dt] fun t => (1 : ℝ) • u₁ (t+a) := by
      change (fun t : ℝ => T0 (shift a f) t) =ᵐ[dt] fun t => (1 : ℝ) • T0 f (t+a)
      rw [(hComm a f).1]
      simpa only [one_smul] using hShiftAe a (T0 f)
    have hfull : ∀ᵐ x ∂μ.restrict Rg,
        fullRead j u₀ x = fullRead j u₁ (trans x) := by
      apply liftAE
      filter_upwards [hTransportFull j u₀ u₁ (fun _ => 1) measurable_const a ht] with z hz
      have hmem : emb z ∈ Rg := (cyl e z).property
      let za : Cyl e := (z.1,⟨z.2.val+a,lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)
      have hF : trans (emb z) = emb za := by
        simpa only [hCylEq] using hForward z
      have hmem' : emb za ∈ Rg := (cyl e za).property
      rw [hF]
      simpa only [fullRead,dite_eq_left hmem,dite_eq_left hmem',emb,inc,Subtype.eta,
        Homeomorph.symm_apply_apply,one_smul,za] using hz
    have h0 := (hLocalAt j u₀).filter_mono hle0
    have h1 := hPush.quasiMeasurePreserving.ae ((hLocalAt j u₁).filter_mono hlem)
    have hOn (x : P) (hx : x ∈ src 0) : push x = trans x := by
      exact Set.piecewise_eq_of_mem _ _ _ hx.1
    have hLocalShift : localRead j u₀ =ᵐ[μ.restrict (src 0)]
        fun x => localRead j u₁ (trans x) := by
      filter_upwards [h0,h1,hfull.filter_mono hle0,ae_restrict_mem (hsrcOpen 0).measurableSet]
        with x h0x h1x hfx hx
      change localRead j u₁ (push x) = fullRead j u₁ (push x) at h1x
      rw [hOn x hx] at h1x
      exact h0x.trans (hfx.trans h1x.symm)
    have hR (n : ℕ) (f' : L) : ∀ᵐ x ∂μ.restrict (src n),
        Read x ((Rloc n j f').val.ofLp 0 x) =
          (σ (readTime e x - n))^2 • localRead j (T0 f') x := by
      have hn := (Measure.restrict_le_self : μ.restrict (src n) ≤ μ).absolutelyContinuous.ae_le
      filter_upwards [(hRzero n j f').filter_mono hn,
        (hExtend (Local j (T0 f'))).filter_mono hn,ae_restrict_mem (hsrcOpen n).measurableSet]
        with x hz he hx
      have hx' : x ∈ Rg := hx.1
      change (Rloc n j f').val.ofLp 0 x =
        (σ (readTime e x - n))^2 • Extend (Local j (T0 f')) x at hz
      change Extend (Local j (T0 f')) x =
        @dite Z (x ∈ Rg) (Classical.propDecidable _) _ _ at he
      rw [dite_eq_left hx'] at he
      rw [hz,map_smul,he,hread ⟨x,hx'⟩,LinearIsometryEquiv.apply_symm_apply]
      simp only [localRead,dite_eq_left hx']
    have hRmatch :
        (fun x : P => Read x ((Rloc 0 j f₀).val.ofLp 0 x)) =ᵐ[μ.restrict (src 0)]
          fun x => Read (trans x) ((Rloc m j f).val.ofLp 0 (trans x)) := by
      filter_upwards [hR 0 f₀,hPush.quasiMeasurePreserving.ae (hR m f),hLocalShift,
        ae_restrict_mem (hsrcOpen 0).measurableSet] with x hr0 hrm hLS hx
      change Read (push x) ((Rloc m j f).val.ofLp 0 (push x)) =
        (σ (readTime e (push x)-m))^2 • localRead j u₁ (push x) at hrm
      rw [hOn x hx,(hTimeShift x hx.1).1] at hrm
      change localRead j u₀ x = localRead j u₁ (trans x) at hLS
      have harg : readTime e x + a - (m : ℝ) = readTime e x - (0 : ℕ) := by dsimp [a]; push_cast; ring
      rw [hr0,hrm,harg,hLS]
    have hk (k : Fin 3) :
        ‖(Rloc 0 j f₀).val.ofLp k‖ = ‖(Rloc m j f).val.ofLp k‖ := by
      apply zero_off_norm_eq μ (src 0) (src m) (hsrcOpen 0).measurableSet
        (hsrcOpen m).measurableSet push hPush _ _ (hRsupport 0 j f₀ k) (hRsupport m j f k)
      filter_upwards [hNormRead X hX (src 0) (hsrcOpen 0) hsub0 (Rloc 0 j f₀)
        (Rloc m j f) hRmatch k,ae_restrict_mem (hsrcOpen 0).measurableSet] with x hkx hx
      simpa only [hOn x hx] using hkx
    have hnorm : ‖Rloc 0 j f₀‖ = ‖Rloc m j f‖ := by
      change ‖(Rloc 0 j f₀).val‖ = ‖(Rloc m j f).val‖
      rw [PiLp.norm_eq_sum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
        PiLp.norm_eq_sum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      congr 1
      exact Finset.sum_congr rfl fun k _ => congrArg (fun n : ℝ => n ^ (2 : ℝ≥0∞).toReal) (hk k)
    rw [← hnorm]
    exact ((Rloc 0 j).le_opNorm f₀).trans_eq (congrArg ((‖Rloc 0 j‖) * ·) ((shift a).norm_map f))
  run_tac liftM (recordBoundary "UNIFORM_ACTUAL_NATIVE_STRIP_NORM")
  let Rstrip (p j : Fin 2) (m : ℕ) : L →L[ℝ] X :=
    (Rloc m j).comp ((Gstrip p m).restrictScalars ℝ)
  have hCount (I : Finset ℕ) (x : P) :
      (@Finset.filter ℕ (fun m => x ∈ src m)
        (fun m => Classical.propDecidable (x ∈ src m)) I).card ≤ 2 := by
    calc
      _ ≤ (I.filter (fun m => readTime e x ∈ slab m)).card := by
        apply Finset.card_le_card
        intro m hm
        rw [Finset.filter_congr_decidable] at hm
        have hmem := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hmem.1,hmem.2.2⟩
      _ ≤ _ := hOverlap I (readTime e x)
  have hReturns (p j : Fin 2) :=
    OriginalASDOverlapBoundedLocalReturnsSummablyEnterTheNativeCompletion.the_actual_countably_many_supported_native_H2_returns_sum_in_all_jet_slots
      S X hX L src (Rstrip p j) 2 (Cenergy * ‖Rloc 0 j‖)
      (fun m => (hsrcOpen m).measurableSet) (mul_nonneg hCe.le (norm_nonneg (Rloc 0 j))) hCount
      (fun m f k => hRsupport m j (Gstrip p m f) k)
      (fun f => square_sum_bounded ‖Rloc 0 j‖ Cenergy ‖f‖ (fun _ => norm_nonneg _)
        (fun m => hNorm m j (Gstrip p m f)) (hEsum p f).1 (hEsum p f).2)
  choose R hRbound hSum hAeSum using hReturns
  refine ⟨R,hRbound,hSum,hAeSum,?_⟩
  run_tac liftM (recordBoundary "NATIVE_COMPLETION_HAS_SUM_IN_ALL_SLOTS")
  intro p j f
  have hZeroTerm (m : ℕ) : (fun x : P => (Rloc m j (Gstrip p m f)).val.ofLp 0 x) =ᵐ[μ]
      fun x => c p m (readTime e x) • Extend (Local j (T0 f)) x := by
    let u₀ : L := T0 (Gstrip p m f)
    let u₁ : L := T0 f
    have heq : u₀ = M0 p m u₁ := DFunLike.congr_fun (hGraphJet p m).1 f
    have hU : (fun t => u₀ t) =ᵐ[dt] fun t => c p m t • u₁ (t+0) := by
      rw [heq]
      filter_upwards [hM0 p m u₁] with t ht
      change M0 p m u₁ t = ((c p m t : ℝ) : ℂ) • u₁ t at ht
      change M0 p m u₁ t = c p m t • u₁ (t+0)
      rw [add_zero]
      exact ht
    have hfull : fullRead j u₀ =ᵐ[μ.restrict Rg]
          fun x => c p m (readTime e x) • fullRead j u₁ x := by
      apply liftAE
      filter_upwards [hTransportFull j u₀ u₁ (c p m) (hCutSmooth p m).1.continuous.measurable 0 hU]
        with z hz
      have hmem : emb z ∈ Rg := (cyl e z).property
      simpa only [fullRead,dite_eq_left hmem,emb,inc,Subtype.eta,Homeomorph.symm_apply_apply,
        hCylTime,add_zero] using hz
    have hlocal' : ∀ᵐ x ∂μ, x ∈ Rg →
        localRead j u₀ x = c p m (readTime e x) • localRead j u₁ x := by
      apply (ae_restrict_iff' hRg).mp
      filter_upwards [hfull,hLocalAt j u₀,hLocalAt j u₁] with x hx h0 h1
      exact h0.trans (hx.trans (congrArg (fun a : Color => c p m (readTime e x) • a) h1.symm))
    have hExtend' : (fun x : P => Extend (Local j u₀) x) =ᵐ[μ]
        fun x => c p m (readTime e x) • Extend (Local j u₁) x := by
      filter_upwards [hlocal',hExtend (Local j u₀),hExtend (Local j u₁)]
        with x hloc h0 h1
      change Extend (Local j u₀) x = @dite Z (x ∈ Rg) (Classical.propDecidable _) _ _ at h0
      change Extend (Local j u₁) x = @dite Z (x ∈ Rg) (Classical.propDecidable _) _ _ at h1
      by_cases hx : x ∈ Rg
      · have hl := hloc hx
        simp only [localRead,dite_eq_left hx] at hl
        simp only [dite_eq_left hx] at h0 h1
        rw [h0,h1,hl,map_smul]
      · simp only [dite_eq_right hx] at h0 h1
        rw [h0,h1,smul_zero]
    filter_upwards [hRzero m j (Gstrip p m f),hExtend'] with x h0 he
    change (Rloc m j (Gstrip p m f)).val.ofLp 0 x =
      (σ (readTime e x-m))^2 • Extend (Local j u₀) x at h0
    change Extend (Local j u₀) x = c p m (readTime e x) • Extend (Local j u₁) x at he
    rw [h0,he]
    by_cases hz : c p m (readTime e x) = 0
    · simp [hz]
    have htx := (hCutSmooth p m).2.1 (subset_tsupport _ hz)
    change (3/2 : ℝ)+m ≤ readTime e x ∧ readTime e x ≤ 3+m at htx
    have hs : σ (readTime e x-m) = 1 := by
      change Real.smoothTransition (8 * ((readTime e x-m)-11/8)) *
        Real.smoothTransition (8 * (25/8-(readTime e x-m))) = 1
      rw [Real.smoothTransition.one_of_one_le (by linarith [htx.1]),
        Real.smoothTransition.one_of_one_le (by linarith [htx.2]),one_mul]
    rw [hs,one_pow,one_smul]
  filter_upwards [hAeSum p j f 0,ae_all_iff.mpr hZeroTerm] with x hsum hterm
  have hs := (hPartition p (readTime e x)).smul_const (Extend (Local j (T0 f)) x)
  change HasSum (fun m : ℕ => (Rloc m j (Gstrip p m f)).val.ofLp 0 x)
    ((R p j f).val.ofLp 0 x) at hsum
  have heq : (fun m : ℕ => (Rloc m j (Gstrip p m f)).val.ofLp 0 x) =
      (fun m => c p m (readTime e x) • Extend (Local j (T0 f)) x) :=
    funext hterm
  rw [heq] at hsum
  exact hsum.unique hs

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedNativeEndStripsGiveTheirBoundedGlobalReturn
