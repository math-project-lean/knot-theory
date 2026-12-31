import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1327:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d76fbf011ea1_B1327_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  S.GeometryConditions →
  0 < ν →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let V := Model 4;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let F := ASDGeometry.uniformizingMap G ν C.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := ASDAdjoint.coverPoint ν C.chart;
    let Adj := ASDAdjoint.Fiber E;
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
    let Z0 := fun (T : Tensor) (p : P) => CFCMetricReadout.originalTensorReadout
      (V := Adj) (p := 0) ad g p ASDDomains.coefficientBasis (T p);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    ∀ (basePoint : P) (Q : Set V), IsCompact Q → Q ⊆ U →
      let e := originalComplementAdaptedChart G C.chart basePoint;
      let Phys := {p : P | p.val ∈ F '' Q};
      Phys ⊆ e.target →
      (∀ z : Off, pc z ∈ Phys ↔ z.val ∈ Q) →
      let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad;
      let mQ := (volume : Measure V).restrict Q;
      let mOff := Measure.comap (Subtype.val : Off → V) mQ;
      let L := Lp Cf 2 mQ;
      let R := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
      ∃ Change : Off → J0 ≃ₗᵢ[ℝ] ad,
        (∀ (z : Off) (T : Tensor), Change z (Z0 T (pc z)) =
          C.fiberIsometry z (T (pc z) 0)) ∧
        ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
          ∀ (Read : X →L[ℝ] R),
            (∀ (a : Core) (x : X), x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
              ∀ theta : V → Cf, ContDiffOn ℝ ∞ theta U →
                (∀ (z : Off) (v : Fin 0 → V),
                  theta z.val v = C.fiberIsometry z
                    (a.val.val (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
                (fun z : V => (Read x).1 z) =ᵐ[mQ] theta) →
            (∀ x : X, (fun z : Off => (Read x).1 z.val 0) =ᵐ[mOff]
              fun z => Change z (x.val.ofLp 0 (pc z))) ∧
            ∀ (x : X) (v : P → J0), MemLp v 2 μ →
              (((fun z : Off => (Read x).1 z.val 0) =ᵐ[mOff] fun z => Change z (v (pc z))) ↔
              ((fun p : P => x.val.ofLp 0 p) =ᵐ[μ.restrict Phys] v))

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

open scoped InnerProductSpace

private abbrev RankZero :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0

private def rankZeroIndex :
    Fin ASDDomains.coefficientDimension ≃
      CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 0 0 where
  toFun i := (Fin.elim0,i)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j,i⟩
    apply Prod.ext
    · funext t
      exact Fin.elim0 t
    · rfl

private def rankZeroCoordinate :
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) ≃ₗᵢ[ℝ] RankZero :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ rankZeroIndex

private theorem ae_eq_iff_after_pushforward {P Z H : Type*} [MeasurableSpace P]
    [MeasurableSpace Z] [MeasurableSpace H] [MeasurableEq H]
    {μ : Measure P} {ν : Measure Z} {p : Z → P} (hp : MeasurePreserving p ν μ)
    {f g : P → H} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (f ∘ p) =ᵐ[ν] (g ∘ p) ↔ f =ᵐ[μ] g := by
  let f' := hf.mk f
  let g' := hg.mk g
  have hSet : MeasurableSet {x | f' x = g' x} :=
    measurableSet_eq_fun hf.measurable_mk hg.measurable_mk
  have hBase : (f' ∘ p) =ᵐ[ν] (g' ∘ p) ↔ f' =ᵐ[μ] g' := by
    change (∀ᵐ z ∂ν, f' (p z) = g' (p z)) ↔ ∀ᵐ x ∂μ, f' x = g' x
    rw [← hp.map_eq]
    exact (ae_map_iff hp.measurable.aemeasurable hSet).symm
  have hf' := hp.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk
  have hg' := hp.quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk
  exact ⟨fun h => (hf.ae_eq_mk.trans (hBase.mp (hf'.symm.trans (h.trans hg')))).trans
      hg.ae_eq_mk.symm,
    fun h => hp.quasiMeasurePreserving.ae_eq_comp h⟩

private theorem ae_eq_from_two_lp_limits {P Q Z A B H : Type*}
    [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace Z]
    [NormedAddCommGroup A] [NormedAddCommGroup B] [TopologicalSpace H] [T2Space H]
    {μ : Measure P} {ν : Measure Q} {ξ : Measure Z}
    {p : Z → P} {q : Z → Q} (hp : Measure.QuasiMeasurePreserving p ξ μ)
    (hq : Measure.QuasiMeasurePreserving q ξ ν)
    (E : A → H) (C : Z → B → H) (hE : Continuous E) (hC : ∀ z, Continuous (C z))
    {a : ℕ → Lp A 2 μ} {b : ℕ → Lp B 2 ν}
    {a₀ : Lp A 2 μ} {b₀ : Lp B 2 ν}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hSame : ∀ n : ℕ, (fun z => E (a n (p z))) =ᵐ[ξ] fun z => C z (b n (q z))) :
    (fun z => E (a₀ (p z))) =ᵐ[ξ] fun z => C z (b₀ (q z)) := by
  obtain ⟨r,hr,hb'⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  obtain ⟨s,hs,ha'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (ha.comp hr.tendsto_atTop)).exists_seq_tendsto_ae
  have hbZ := hq.ae hb'
  have haZ := hp.ae ha'
  have hAll := ae_all_iff.mpr hSame
  filter_upwards [haZ,hbZ,hAll] with z hzA hzB hz
  have hLeft : Tendsto (fun i : ℕ => E (a (r (s i)) (p z))) atTop (𝓝 (E (a₀ (p z)))) :=
    (hE.tendsto _).comp hzA
  have hRight : Tendsto (fun i : ℕ => C z (b (r (s i)) (q z))) atTop (𝓝 (C z (b₀ (q z)))) :=
    ((hC z).tendsto _).comp (hzB.comp hs.tendsto_atTop)
  exact tendsto_nhds_unique hLeft (hRight.congr fun i => (hz (r (s i))).symm)

run_cmd recordBoundary "ACTUAL_RANK_ZERO_REINDEX_AND_AE_LIMIT_TRANSPORT"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_full_cover_h2_read_identifies_the_exact_completed_physical_zero_jet : literalOriginalJudgment.{u} := by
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
  intro E J g Aref Dref ad μ hGeom hν s C V U F Off pc Adj Tensor J0 Z0 Core Jnative Xnative
  intro basePoint Q hQ hQU e Phys hPhysSub hSat Cf mQ mOff L R
  let basis := ASDDomains.coefficientBasis
  let modelIso := originalModelCFCCoefficientEquiv ASDDomains.coefficientDimension basis
  let fIso (p : P) := CFCMetricReadout.originalFiberIsometry (V := Adj) ad p basis
  have hOnto (p : P) : Function.Surjective (fIso p) := by
    intro v
    let fib := CovariantSobolev.fiberCoordinates ad (V := Adj) p
    let a := fib.symm (modelIso.symm v)
    refine ⟨a,?_⟩
    change CFCMetricReadout.originalFiberIsometry ad p basis a = v
    rw [original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J
      ASDDomains.coefficientDimension basis p a]
    change modelIso (fib (fib.symm (modelIso.symm v))) = v
    rw [fib.apply_symm_apply,modelIso.apply_symm_apply]
  let cfc (p : P) : Adj p ≃ₗᵢ[ℝ] J0 :=
    (LinearIsometryEquiv.ofSurjective (fIso p) (hOnto p)).trans rankZeroCoordinate
  let Change (z : Off) : J0 ≃ₗᵢ[ℝ] ad := (cfc (pc z)).symm.trans (C.fiberIsometry z)
  have hCFC (T : Tensor) (p : P) : Z0 T p = cfc p (T p 0) := by
    apply PiLp.ext
    intro i
    change CovariantSobolev.metricFiberCoefficient ad basis p
        (T p (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad basis p (T p 0) i.2
    rw [show (fun j => CovariantSobolev.metricFrame g p (i.1 j)) = 0 from Subsingleton.elim _ _]
  have hChange (z : Off) (T : Tensor) :
      Change z (Z0 T (pc z)) = C.fiberIsometry z (T (pc z) 0) := by
    rw [hCFC]
    change C.fiberIsometry z ((cfc (pc z)).symm (cfc (pc z) (T (pc z) 0))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  run_tac liftM (recordBoundary "SAME_ORIGINAL_FIBER_CFC_INVERSE_AND_COVER_ISOMETRY")
  refine ⟨Change,hChange,?_⟩
  let inc : Off → V := Subtype.val
  let fullOff := Measure.comap inc (volume : Measure V)
  let density : V → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) x)
  let weighted : Measure Off := mOff.withDensity (density ∘ inc)
  have hOffOpen : IsOpen Off := original_off_axis_source_isOpen G ν C.chart
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOffOpen.measurableSet
  have hF : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  letI := G.ambientT2
  have hPhysClosed : IsClosed Phys :=
    (hQ.image_of_continuousOn (hF.mono hQU)).isClosed.preimage continuous_subtype_val
  have hPhys : MeasurableSet Phys := hPhysClosed.measurableSet
  let HasPush (D : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let O := ASDAdjoint.OffAxisSource (G := G) ν D
    let incl : O → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν D)
      (((volume : Measure V).comap incl).withDensity (density ∘ incl))
      (μ.restrict (originalComplementAdaptedChart G D basePoint).target)
  have hChart : C.chart = S.metricData.normalCharts s := hGeom.atlasReduction.1 s
  have hOld : HasPush (S.metricData.normalCharts s) :=
    (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s basePoint).2.1
  have hFull : HasPush C.chart := hChart.symm ▸ hOld
  have hSatSet : pc ⁻¹' Phys = inc ⁻¹' Q := Set.ext hSat
  have hMP : MeasurePreserving pc weighted (μ.restrict Phys) := by
    have hh : MeasurePreserving pc (fullOff.withDensity (density ∘ inc)) (μ.restrict e.target) := hFull
    have hh' := hh.restrict_preimage hPhys
    rw [hSatSet,restrict_withDensity (hQ.measurableSet.preimage hInc.measurable),
      ← hInc.comap_restrict, Measure.restrict_restrict hPhys,
      Set.inter_eq_left.mpr hPhysSub] at hh'
    exact hh'
  have hdens : Measurable (density ∘ inc) :=
    (original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)).measurable.ennreal_ofReal.comp
      hInc.measurable
  have hdensPos :
      ∀ x : V, 0 < originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) x :=
    (OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)).2.1
  have hmOff : mOff ≪ weighted :=
    withDensity_absolutelyContinuous' hdens.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hdensPos (inc z))).ne')
  have hWeighted : weighted ≪ mOff := withDensity_absolutelyContinuous _ _
  have hNativeQMP : Measure.QuasiMeasurePreserving pc mOff μ :=
    (hMP.quasiMeasurePreserving.mono_left hmOff).mono_right
      (Measure.restrict_le_self : μ.restrict Phys ≤ μ).absolutelyContinuous
  have hIncQMP : Measure.QuasiMeasurePreserving inc mOff mQ := by
    refine ⟨hInc.measurable,?_⟩
    change Measure.map (Subtype.val : Off → V) (Measure.comap (Subtype.val : Off → V) mQ) ≪ mQ
    rw [map_comap_subtype_coe hOffOpen.measurableSet]
    exact Measure.restrict_le_self.absolutelyContinuous
  run_tac liftM (recordBoundary "ACTUAL_B1175_SATURATED_RESTRICTED_PUSH_AND_B1281_POSITIVE_DENSITY")
  intro X hX Read hRead
  let embed : Core → Jnative := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2
  let nativeZero (x : X) : Lp J0 2 μ := x.val.ofLp 0
  let coverZero (x : X) : Lp Cf 2 mQ := (Read x).1
  have hCoreZero (a : Core) : (fun p : P => (embed a).ofLp 0 p) =ᵐ[μ] Z0 a.val.val := by
    let zz := CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) a.val.val 0
    have hm : MemLp zz 2 μ := a.val.property.2 (0 : Fin 3)
    have hm' : (fun p : P => (embed a).ofLp 0 p) =ᵐ[μ] zz := hm.coeFn_toLp
    apply hm'.trans
    apply Eventually.of_forall
    intro p
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient ad basis p
        (CovariantSobolev.jetAt ad g Dref.val a.val.val 0 p
          (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad basis p
        (a.val.val p (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj p => CovariantSobolev.metricFiberCoefficient ad basis p x i.2)
    change a.val.val p _ = a.val.val p _
    exact congrArg (a.val.val p) (Subsingleton.elim _ _)
  have hCoreSame (a : Core) (x : X) (hx : x.val = embed a) :
      (fun z : Off => coverZero x (inc z) 0) =ᵐ[mOff]
        fun z => Change z (nativeZero x (pc z)) := by
    obtain ⟨theta,hθ,hValue,_⟩ := a.property s
    have hl := hIncQMP.ae (hRead a x hx theta hθ hValue)
    have hNative : (fun p : P => nativeZero x p) =ᵐ[μ] Z0 a.val.val := by
      change (fun p : P => x.val.ofLp 0 p) =ᵐ[μ] Z0 a.val.val
      rw [hx]
      exact hCoreZero a
    have hn := hNativeQMP.ae hNative
    filter_upwards [hl,hn] with z hL hR
    change coverZero x (inc z) = theta (inc z) at hL
    rw [hL,hR,hChange]
    have hTheta := hValue z (0 : Fin 0 → V)
    refine hTheta.trans (congrArg (fun v => C.fiberIsometry z (a.val.val (pc z) v)) ?_)
    exact Subsingleton.elim _ _
  run_tac liftM (recordBoundary "SAME_ACTUAL_CORE_REPRESENTATIVES_IN_BOTH_READS")
  have hZero : ∀ x : X, (fun z : Off => coverZero x (inc z) 0) =ᵐ[mOff]
      fun z => Change z (nativeZero x (pc z)) := by
    intro x
    have hClosure : x.val ∈ closure (range embed) := by
      change x.val ∈ Xnative
      rw [← hX]
      exact x.property
    obtain ⟨seq,hseq,hl⟩ := mem_closure_iff_seq_limit.mp hClosure
    choose aa haa using hseq
    let xs (n : ℕ) : X := ⟨seq n,by
      change seq n ∈ (X : Set Jnative)
      rw [hX]
      exact subset_closure ⟨aa n,haa n⟩⟩
    have hxs : Tendsto xs atTop (𝓝 x) := tendsto_subtype_rng.mpr hl
    have hL : Continuous coverZero := continuous_fst.comp Read.continuous
    have hN : Continuous nativeZero :=
      (PiLp.continuous_apply 2 (fun j : Fin 3 =>
        Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ)
        0).comp continuous_subtype_val
    have hEval : Continuous (fun f : Cf => f 0) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ad 0).continuous
    exact ae_eq_from_two_lp_limits hIncQMP hNativeQMP (fun f : Cf => f 0) (fun z v => Change z v)
      hEval (fun z => (Change z).continuous)
      ((hL.tendsto x).comp hxs) ((hN.tendsto x).comp hxs)
      (fun n => hCoreSame (aa n) (xs n) (haa n).symm)
  refine ⟨hZero,?_⟩
  intro x v hv
  letI : MeasurableSpace J0 := borel J0
  letI : BorelSpace J0 := ⟨rfl⟩
  have hA : AEMeasurable (nativeZero x : P → J0) (μ.restrict Phys) :=
    (Lp.aestronglyMeasurable (nativeZero x)).aemeasurable.mono_measure Measure.restrict_le_self
  have hB : AEMeasurable v (μ.restrict Phys) :=
    (hv.restrict Phys).aestronglyMeasurable.aemeasurable
  have hIff : ((nativeZero x : P → J0) ∘ pc) =ᵐ[mOff] (v ∘ pc) ↔
      (nativeZero x : P → J0) =ᵐ[μ.restrict Phys] v := by
    have hwt := ae_eq_iff_after_pushforward hMP hA hB
    exact ⟨fun ha => hwt.mp (hWeighted.ae_le ha),fun ha => hmOff.ae_le (hwt.mpr ha)⟩
  run_tac liftM (recordBoundary "SAME_SIMULTANEOUS_CORE_LIMITS_AND_SATURATED_PHYSICAL_AE_IFF")
  constructor
  · intro h
    apply hIff.mp
    filter_upwards [hZero x,h] with z h₀ h₁
    exact (Change z).injective (h₀.symm.trans h₁)
  · intro h
    exact (hZero x).trans ((hIff.mpr h).mono fun z hz => congrArg (Change z) hz)





run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_full_cover_h2_read_identifies_the_exact_completed_physical_zero_jet

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet
