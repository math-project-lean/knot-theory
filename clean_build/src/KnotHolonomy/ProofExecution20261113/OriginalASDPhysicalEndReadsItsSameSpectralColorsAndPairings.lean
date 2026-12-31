import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryColorL2HasItsActualTimeSlices
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalColorAndAngularJetsGiveTheSameSpectralGreenPairing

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

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndReadsItsSameSpectralColorsAndPairings

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1257:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9b2d19151077_B1257_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


private def restrictMeasureL2 {X A : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {ν μ : Measure X} (h : ν ≤ μ) :
    Lp A 2 μ →L[ℝ] Lp A 2 ν := by
  let toSmall (f : Lp A 2 μ) : Lp A 2 ν := ((Lp.memLp f).mono_measure h).toLp f
  have hRead (f : Lp A 2 μ) : (fun x => toSmall f x) =ᵐ[ν] fun x => f x :=
    ((Lp.memLp f).mono_measure h).coeFn_toLp
  let L : Lp A 2 μ →ₗ[ℝ] Lp A 2 ν :=
    { toFun := toSmall
      map_add' := fun f g => Lp.ext (by
        filter_upwards [hRead (f + g), hRead f, hRead g, ae_mono h (Lp.coeFn_add f g),
          Lp.coeFn_add (toSmall f) (toSmall g)] with x hfg hf hg hAdd hSmall
        change toSmall (f + g) x = (toSmall f + toSmall g) x
        change (f + g) x = f x + g x at hAdd
        change (toSmall f + toSmall g) x = toSmall f x + toSmall g x at hSmall
        rw [hfg, hAdd, hSmall, hf, hg])
      map_smul' := fun c f => Lp.ext (by
        filter_upwards [hRead (c • f), hRead f, ae_mono h (Lp.coeFn_smul c f),
          Lp.coeFn_smul c (toSmall f)] with x hcf hf hScale hSmall
        change toSmall (c • f) x = (c • toSmall f) x
        change (c • f) x = c • f x at hScale
        change (c • toSmall f) x = c • toSmall f x at hSmall
        rw [hcf, hScale, hSmall, hf]) }
  exact L.mkContinuous 1 fun f => by
    change ‖toSmall f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    change ‖((Lp.memLp f).mono_measure h).toLp f‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_measure f h)

private theorem restrictMeasureL2_values {X A : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {ν μ : Measure X} (h : ν ≤ μ) (f : Lp A 2 μ) :
    (fun x => restrictMeasureL2 h f x) =ᵐ[ν] fun x => f x :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

private theorem restrictMeasureL2_norm {X A : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {ν μ : Measure X} (h : ν ≤ μ) (f : Lp A 2 μ) :
    ‖restrictMeasureL2 h f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure h).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_measure f h)

private def physicalColorProjection {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : V ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (j : Fin 2) : V →L[ℝ] E :=
  let unpair := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap.comp
    C.toContinuousLinearEquiv.toContinuousLinearMap
  if j = 0 then (ContinuousLinearMap.fst ℝ E E).comp unpair
  else (ContinuousLinearMap.snd ℝ E E).comp unpair

private theorem physicalColorProjection_values {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : V ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (j : Fin 2) (v : V) :
    physicalColorProjection C j v = if j = 0 then (C v).fst else (C v).snd := by
  unfold physicalColorProjection
  split <;> rfl

private theorem physicalColorProjection_norm_le {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : V ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (j : Fin 2) :
    ‖physicalColorProjection C j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, physicalColorProjection_values, ← C.norm_map v]
  split
  · exact WithLp.norm_fst_le E (C v)
  · exact WithLp.norm_snd_le E (C v)

run_cmd recordBoundary "BOUNDED_L2_RESTRICTION_AND_COLOR_PROJECTIONS_CHECKED"

private theorem real_pairing_on_the_same_measured_subset
    {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (μ : Measure X) (ν : Measure Y) (s : Set X)
    {emb : Y → X} (hEmb : MeasurableEmbedding emb) (hMap : Measure.map emb ν = μ.restrict s)
    (f : Lp A 2 μ) (v : X → A) (hv : MemLp v 2 μ) (hZero : ∀ x, x ∉ s → v x = 0)
    (fSub hSub : Lp A 2 ν)
    (hRead : (fun y => fSub y) =ᵐ[ν] fun y => f (emb y))
    (hTest : (fun y => hSub y) =ᵐ[ν] fun y => v (emb y)) :
    Integrable (fun x => inner ℝ (f x) (v x)) μ ∧
      (∫ y, inner ℝ (fSub y) (hSub y) ∂ν) = ∫ x, inner ℝ (f x) (v x) ∂μ := by
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) f (hv.toLp v)).congr ?_, ?_⟩
  · filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
  calc
    (∫ y, inner ℝ (fSub y) (hSub y) ∂ν) =
        ∫ y, inner ℝ (f (emb y)) (v (emb y)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hRead,hTest] with y hf hg
      rw [hf,hg]
    _ = ∫ x, inner ℝ (f x) (v x) ∂(Measure.map emb ν) :=
      (hEmb.integral_map (fun x => inner ℝ (f x) (v x))).symm
    _ = ∫ x, inner ℝ (f x) (v x) ∂μ := by
      rw [hMap]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hZero x hx, inner_zero_right]

run_cmd recordBoundary "EXACT_REAL_PAIRING_THROUGH_THE_MEASURED_SUBSET_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_physical_end_reads_both_spectral_colors_with_the_same_pairing :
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
  let idColor := AdjointModelIdentification.modelIdentification.val;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∃ U : ∀ e, Lp Color 2 (physVol e) ≃ₗᵢ[ℝ] Lp Color 2 (cylVol e),
          (∀ e (v : Lp Color 2 (physVol e)),
            (fun z => U e v z) =ᵐ[cylVol e] fun z => v (cyl e z)) ∧
          (∀ e (v : Lp Color 2 (cylVol e)),
            (fun q => (U e).symm v q) =ᵐ[physVol e] fun q => v ((cyl e).symm q)) ∧
          ((∀ e (T : ASDAdjoint.Section S.bundle), ASDAdjoint.SmoothSection S.bundle S.adjoint T →
            let read := fun q : (region e : Set P) => idColor
              (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle e q.val (T q.val));
            let n := fun q : (region e : Set P) => ‖T q.val‖;
            Continuous read ∧ (∀ q, ‖read q‖ = n q) ∧
            (∀ q, KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix (read q) =
              ASDAdjoint.modelMatrix
                (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle e q.val (T q.val))) ∧
            (MemLp read 2 (physVol e) ↔ MemLp n 2 (physVol e)) ∧
            ∀ h : MemLp read 2 (physVol e),
              (fun z => U e (h.toLp read) z) =ᵐ[cylVol e] fun z => read (cyl e z))) ∧
          let dt := (volume : Measure ℝ);
          let V := lp (fun _ : ℕ => ℂ) 2;
          let HL := Lp V 2 dt;
          ∀ (e : Bool), 0 < (ν : ℝ) →
            let EndR := Lp Color 2 (baseVol e);
            let prodVol := (baseVol e).prod dt;
            let emb := fun p : Cyl e => (p.1,p.2.val);
            Measure.map emb (cylVol e) = (baseVol e).prod (dt.restrict timeSet) ∧
            ∀ (Cread : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)),
              let pr := fun (j : Fin 2) (v : V) => if j = 0 then (Cread v).fst else (Cread v).snd;
              ∃ (Full : Fin 2 → HL →L[ℝ] Lp Color 2 prodVol)
                (Local : Fin 2 → HL →L[ℝ] Lp Color 2 (physVol e)),
                (∀ (j : Fin 2) (f : HL), ∀ᵐ t : ℝ ∂dt,
                  (fun y : E e => (pr j (f t)) y) =ᵐ[baseVol e] fun y => Full j f (y,t)) ∧
                (∀ (j : Fin 2) (f : HL),
                  (fun z : Cyl e => U e (Local j f) z) =ᵐ[cylVol e]
                    fun z => Full j f (emb z)) ∧
                (∀ (j : Fin 2) (f : HL), ‖Local j f‖ ≤ ‖Full j f‖ ∧ ‖Full j f‖ ≤ ‖f‖) ∧
                ∀ (j : Fin 2) (f : HL) (h : Lp Color 2 (physVol e)) (v : E e × ℝ → Color),
                  MemLp v 2 prodVol → (∀ p : E e × ℝ, p.2 ≤ 1 → v p = 0) →
                  (fun z : Cyl e => U e h z) =ᵐ[cylVol e] (fun z => v (emb z)) →
                  Integrable (fun q => inner ℝ (Local j f q) (h q)) (physVol e) ∧
                  Integrable (fun p => inner ℝ (Full j f p) (v p)) prodVol ∧
                  (∫ q, inner ℝ (Local j f q) (h q) ∂(physVol e)) =
                    ∫ p, inner ℝ (Full j f p) (v p) ∂prodVol
:= by

  classical
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap Color idColor
    hS region readTime hOpen hRegion hTime physVol
  let := G.ambientCharts
  let := G.ambientManifold
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  obtain ⟨cyl,hPoint,hReadTime,hVol,U,hForward,hBackward,hNative⟩ :=
    OriginalASDScalarEndL2HasItsLiteralBoundaryColors.actual_end_scalar_color_space_transports_isometrically_with_exact_values
      S hS region readTime hOpen hRegion hTime
  refine ⟨cyl,hPoint,hReadTime,hVol,U,hForward,hBackward,hNative,?_⟩
  run_tac liftM (recordBoundary "SAME_NATIVE_END_CYLINDER_AND_ACTUAL_CORE_READ")
  intro dt V HL e hν EndR prodVol emb
  let Kb := ASDGeometry.endKnot (K := K) e
  letI : IsFiniteMeasure (baseVol e) :=
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure_isFinite Kb hν
  have hTimeSet : MeasurableSet timeSet := measurableSet_Ioi
  have hTimeMap : Measure.map (Subtype.val : Time → ℝ) timeVol = dt.restrict timeSet :=
    map_comap_subtype_coe hTimeSet dt
  letI : SigmaFinite timeVol :=
    SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by rw [hTimeMap]; infer_instance)
  have hMap : Measure.map emb (cylVol e) = (baseVol e).prod (dt.restrict timeSet) := by
    change Measure.map (Prod.map id (Subtype.val : Time → ℝ)) ((baseVol e).prod timeVol) =
      (baseVol e).prod (dt.restrict timeSet)
    rw [← Measure.map_prod_map (baseVol e) timeVol measurable_id measurable_subtype_coe,
      Measure.map_id, hTimeMap]
  let tailSet : Set (E e × ℝ) := Set.univ ×ˢ timeSet
  let tailVol := prodVol.restrict tailSet
  have hTail : (baseVol e).prod (dt.restrict timeSet) = tailVol := by
    change (baseVol e).prod (dt.restrict timeSet) = ((baseVol e).prod dt).restrict (Set.univ ×ˢ timeSet)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hTailMap : Measure.map emb (cylVol e) = tailVol := hMap.trans hTail
  have hEmb : MeasurableEmbedding emb :=
    (MeasurableEmbedding.id : MeasurableEmbedding (@id (E e))).prodMap
      (MeasurableEmbedding.subtype_coe hTimeSet)
  have hPres : MeasurePreserving emb (cylVol e) tailVol := ⟨hEmb.measurable, hTailMap⟩
  refine ⟨hMap,?_⟩
  run_tac liftM (recordBoundary "LITERAL_CYLINDER_TAIL_EMBEDDING_PRESERVES_PRODUCT_MEASURE")
  intro Cread pr
  obtain ⟨Ufull,_Utail,_hSlice,hJoin,_hTailSlice,_hTailJoin⟩ :=
    OriginalASDBoundaryColorL2HasItsActualTimeSlices.actual_boundary_color_product_L2_is_the_same_space_of_time_slices
      Kb (ν : ℝ) hν
  let proj := physicalColorProjection Cread
  let Full (j : Fin 2) : HL →L[ℝ] Lp Color 2 prodVol :=
    Ufull.symm.toLinearIsometry.toContinuousLinearMap.comp ((proj j).compLpL 2 dt)
  have hFull (j : Fin 2) (f : HL) : ∀ᵐ t : ℝ ∂dt,
      (fun y : E e => (pr j (f t)) y) =ᵐ[baseVol e] fun y => Full j f (y,t) := by
    filter_upwards [hJoin ((proj j).compLpL 2 dt f), (proj j).coeFn_compLpL f]
      with t ht hProj
    have hVal : ((proj j).compLpL 2 dt f) t = pr j (f t) :=
      hProj.trans (physicalColorProjection_values Cread j (f t))
    rw [← hVal]
    filter_upwards [ht] with y hy
    exact hy.symm
  have hFullNorm (j : Fin 2) (f : HL) : ‖Full j f‖ ≤ ‖f‖ := by
    change ‖Ufull.symm ((proj j).compLp f)‖ ≤ ‖f‖
    rw [Ufull.symm.norm_map]
    calc
      ‖(proj j).compLp f‖ ≤ ‖proj j‖ * ‖f‖ := (proj j).norm_compLp_le f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (physicalColorProjection_norm_le Cread j) (norm_nonneg f)
      _ = ‖f‖ := one_mul _
  run_tac liftM (recordBoundary "ACTUAL_FULL_SPECTRAL_COLOR_READ_AND_CONTRACTION")

  have hSmall : tailVol ≤ prodVol := Measure.restrict_le_self
  let Restr := restrictMeasureL2 (A := Color) hSmall
  let Pull : Lp Color 2 tailVol →ₗᵢ[ℝ] Lp Color 2 (cylVol e) :=
    Lp.compMeasurePreservingₗᵢ ℝ emb hPres
  let Local (j : Fin 2) : HL →L[ℝ] Lp Color 2 (physVol e) :=
    (U e).symm.toLinearIsometry.toContinuousLinearMap.comp
      (Pull.toContinuousLinearMap.comp (Restr.comp (Full j)))
  have hLocal (j : Fin 2) (f : HL) :
      (fun z : Cyl e => U e (Local j f) z) =ᵐ[cylVol e] fun z => Full j f (emb z) := by
    have hImage : U e (Local j f) = Pull (Restr (Full j f)) := (U e).apply_symm_apply _
    rw [hImage]
    filter_upwards [Lp.coeFn_compMeasurePreserving (Restr (Full j f)) hPres,
      hPres.quasiMeasurePreserving.ae (restrictMeasureL2_values hSmall (Full j f))]
      with z hPull hSmallRead
    exact hPull.trans hSmallRead
  have hLocalNorm (j : Fin 2) (f : HL) : ‖Local j f‖ ≤ ‖Full j f‖ := by
    change ‖(U e).symm (Pull (Restr (Full j f)))‖ ≤ ‖Full j f‖
    rw [(U e).symm.norm_map, Pull.norm_map]
    exact restrictMeasureL2_norm hSmall (Full j f)
  run_tac liftM (recordBoundary "ACTUAL_PHYSICAL_COLOR_READ_AND_CONTRACTION")
  refine ⟨Full,Local,hFull,hLocal,fun j f => ⟨hLocalNorm j f,hFullNorm j f⟩,?_⟩
  intro j f h v hv hvZero hh
  have hZero : ∀ x, x ∉ tailSet → v x = 0 := by
    intro x hx
    apply hvZero x
    exact le_of_not_gt fun hxt => hx ⟨Set.mem_univ _,hxt⟩
  obtain ⟨hIntFull,hPair⟩ :=
    real_pairing_on_the_same_measured_subset prodVol (cylVol e) tailSet hEmb hTailMap
      (Full j f) v hv hZero (U e (Local j f)) (U e h) (hLocal j f) hh
  refine ⟨L2.integrable_inner (𝕜 := ℝ) (Local j f) h,hIntFull,?_⟩
  calc
    (∫ q, inner ℝ (Local j f q) (h q) ∂(physVol e)) =
        inner ℝ (Local j f) h := (L2.inner_def (𝕜 := ℝ) (Local j f) h).symm
    _ = inner ℝ (U e (Local j f)) (U e h) := ((U e).inner_map_map (Local j f) h).symm
    _ = ∫ z, inner ℝ (U e (Local j f) z) (U e h z) ∂(cylVol e) := L2.inner_def _ _
    _ = ∫ p, inner ℝ (Full j f p) (v p) ∂prodVol := hPair

run_cmd recordBoundary "ORIGINAL_PHYSICAL_END_COLOR_PAIRING_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndReadsItsSameSpectralColorsAndPairings
