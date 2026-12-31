import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndColorsReadTheSameWeightedFullCoverFibers

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1278:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a646850c5e05_B1278_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem restricted_weighted_cover {X Y V : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V]
    (i : X → V) (hi : MeasurableEmbedding i)
    (φ : X → Y) (μ : Measure V) (η : Measure Y)
    (ρ : V → ℝ≥0∞) (T R : Set Y) (hR : MeasurableSet R)
    (hφ : MeasurePreserving φ ((μ.comap i).withDensity (ρ ∘ i)) (η.restrict T)) :
    let Xr := φ ⁻¹' R;
    let p : Xr → R := fun x => ⟨φ x.val,x.property⟩;
    MeasurePreserving p ((μ.comap (i ∘ (Subtype.val : Xr → X))).withDensity
      (ρ ∘ i ∘ (Subtype.val : Xr → X)))
      ((η.comap (Subtype.val : R → Y)).restrict ((Subtype.val : R → Y) ⁻¹' T)) := by
  intro Xr p
  let j : Xr → X := Subtype.val
  let k : R → Y := Subtype.val
  let baseVol := μ.comap i
  let w := ρ ∘ i
  let sourceVol := ((μ.comap (i ∘ j)).withDensity (w ∘ j))
  let ηr := (η.comap k).restrict (k ⁻¹' T)
  have hXr : MeasurableSet Xr := hφ.measurable hR
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hXr
  have hk : MeasurableEmbedding k := MeasurableEmbedding.subtype_coe hR
  have hComp : baseVol.comap j = μ.comap (i ∘ j) :=
    Measure.comap_comap hj.measurableSet_image' hi.injective hi.measurableSet_image' μ
  have hMapSrc : Measure.map j sourceVol = (baseVol.withDensity w).restrict Xr := by
    apply Measure.ext
    intro A hA
    have hSet : j '' (j ⁻¹' A) = A ∩ Xr := by
      rw [image_preimage_eq_inter_range]
      exact congrArg (A ∩ ·) Subtype.range_coe
    change Measure.map j ((μ.comap (i ∘ j)).withDensity (w ∘ j)) A =
      ((baseVol.withDensity w).restrict Xr) A
    rw [← hComp, hj.map_apply, withDensity_apply _ (hj.measurable hA),
      Measure.restrict_apply hA, withDensity_apply _ (hA.inter hXr)]
    exact (setLIntegral_subtype hXr (j ⁻¹' A) w).trans (by rw [hSet])
  have hMapTgt : Measure.map k ηr = (η.restrict T).restrict R := by
    change Measure.map k ((η.comap k).restrict (k ⁻¹' T)) = _
    rw [← hk.comap_restrict, map_comap_subtype_coe hR]
  have hp : Measurable p := (hφ.measurable.comp hj.measurable).subtype_mk
  refine ⟨hp,?_⟩
  change Measure.map p sourceVol = ηr
  have hMap : Measure.map k (Measure.map p sourceVol) = Measure.map k ηr := by
    rw [Measure.map_map hk.measurable hp, hMapTgt]
    change Measure.map (φ ∘ j) sourceVol = _
    rw [← Measure.map_map hφ.measurable hj.measurable, hMapSrc]
    exact (hφ.restrict_preimage hR).map_eq
  have h := congrArg (Measure.comap k) hMap
  simpa only [hk.comap_map] using h

private theorem frame_joint_continuous_of_inverse_basis
    {X A C I : Type*} [TopologicalSpace X] [Fintype I]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (L : X → C ≃ₗᵢ[ℝ] A) (b : OrthonormalBasis I ℝ A)
    (hb : ∀ i, Continuous (fun x => (L x).symm (b i))) :
    Continuous (fun q : X × C => L q.1 q.2) := by
  have hRead (q : X × C) : L q.1 q.2 =
      ∑ i, inner ℝ ((L q.1).symm (b i)) q.2 • b i := by
    calc
      _ = ∑ i, inner ℝ (b i) (L q.1 q.2) • b i := (b.sum_repr' _).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := (L q.1).inner_map_map ((L q.1).symm (b i)) q.2
        rw [LinearIsometryEquiv.apply_symm_apply] at h
        rw [h]
  simp_rw [hRead]
  exact continuous_finsetSum _ fun i _ =>
    (((hb i).comp continuous_fst).inner continuous_snd).smul continuous_const

elab "sameFreeFrame% " key:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

private abbrev packZero (f : Model 4 → ASDAdjoint.AdjointModel) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ASDAdjoint.AdjointModel :=
  (sameFreeFrame% "packZero") f

run_cmd recordBoundary "EXACT_SUBTYPE_COVER_MEASURE_AND_FRAME_CONTINUITY_CRITERION"

private theorem measured_frame_pullback
    {X Y A C : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] [CompleteSpace C]
    (p : X → Y) (m : Measure X) (n : Measure Y) (D : Set Y)
    (hP : MeasurePreserving p m (n.restrict D))
    (L : X → C ≃ₗᵢ[ℝ] A) (hL : Continuous (fun q : X × C => L q.1 q.2)) :
    let Pull := fun f : Y → C => fun z : X => L z (f (p z));
    (∀ f : Y → C, MemLp f 2 n → MemLp (Pull f) 2 m ∧ eLpNorm (Pull f) 2 m ≤ eLpNorm f 2 n) ∧
    (∀ f g : Y → C, f =ᵐ[n] g → Pull f =ᵐ[m] Pull g) ∧
    ∀ f g : Y → C, MemLp f 2 n → MemLp g 2 n →
      Integrable (fun z : X => inner ℝ (Pull f z) (Pull g z)) m ∧
      (∫ z : X, inner ℝ (Pull f z) (Pull g z) ∂m) =
        ∫ y : Y, inner ℝ (f y) (g y) ∂(n.restrict D) := by
  intro Pull
  refine ⟨?_,?_,?_⟩
  · intro f hf
    have hfR : MemLp f 2 (n.restrict D) := hf.restrict D
    have hFP : MemLp (f ∘ p) 2 m := hfR.comp_measurePreserving hP
    have hId : AEStronglyMeasurable (fun z : X => z) m := continuous_id.aestronglyMeasurable
    have hPull : AEStronglyMeasurable (Pull f) m :=
      hL.comp_aestronglyMeasurable (hId.prodMk hFP.aestronglyMeasurable)
    have hNorm : (fun z => ‖Pull f z‖) = (fun z => ‖(f ∘ p) z‖) :=
      funext fun z => (L z).norm_map _
    have hEq : eLpNorm (Pull f) 2 m = eLpNorm (f ∘ p) 2 m := by
      rw [← eLpNorm_norm _ hPull, ← eLpNorm_norm _ hFP.aestronglyMeasurable, hNorm]
    exact ⟨hEq.trans_lt hFP,
      hEq.le.trans ((eLpNorm_comp_measurePreserving hfR.aestronglyMeasurable hP).le.trans
        (eLpNorm_mono_measure _ Measure.restrict_le_self))⟩
  · intro f g h
    filter_upwards [hP.quasiMeasurePreserving.ae_eq_comp (h.restrict (s := D))] with z hz
    exact congrArg (L z) hz
  · intro f g hf hg
    have hfR : MemLp f 2 (n.restrict D) := hf.restrict D
    have hgR : MemLp g 2 (n.restrict D) := hg.restrict D
    let I : Y → ℝ := fun y => inner ℝ (f y) (g y)
    have hI : Integrable I (n.restrict D) :=
      (L2.integrable_inner (𝕜 := ℝ) (hfR.toLp f) (hgR.toLp g)).congr
        (by filter_upwards [hfR.coeFn_toLp,hgR.coeFn_toLp] with y hy1 hy2
            exact congrArg₂ (inner ℝ) hy1 hy2)
    have hInner : (fun z => inner ℝ (Pull f z) (Pull g z)) = I ∘ p :=
      funext fun z => (L z).inner_map_map (f (p z)) (g (p z))
    rw [hInner]
    refine ⟨hP.integrable_comp_of_integrable hI,?_⟩
    have hMeas : AEStronglyMeasurable I (Measure.map p m) :=
      hP.map_eq.symm ▸ hI.aestronglyMeasurable
    exact (integral_map hP.aemeasurable hMeas).symm.trans (by rw [hP.map_eq])

run_cmd recordBoundary "EXACT_WEIGHTED_MEMLP_AE_AND_INNER_INTEGRAL"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_actual_end_colors_pull_back_with_the_original_cover_density :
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
  let ad := ASDAdjoint.AdjointModel;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  ∀ hGeom : S.GeometryConditions,
  ∀ (s : Completion.Surface disk) (basePoint : P) (side : Bool),
    let V := Model 4;
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
    let e := originalComplementAdaptedChart G C.chart basePoint;
    let ρ := fun x : V => ENNReal.ofReal (originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) x);
    ∀ (R : Set P), IsOpen R →
      (∀ q ∈ R, ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
      let ZR := {z : Z // pc z ∈ R};
      let p : ZR → R := fun z => ⟨pc z.val,z.property⟩;
      let coord : ZR → V := fun z => z.val.val;
      let μR := Measure.comap (Subtype.val : R → P) (S.measure : Measure P);
      let μZ := ((volume : Measure V).comap coord).withDensity (ρ ∘ coord);
      let Rchart := (Subtype.val : R → P) ⁻¹' e.target;
      MeasurePreserving p μZ (μR.restrict Rchart) ∧
      ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
        (∀ h : Gamma, MapsTo (h.val.1 : V → V) U U) →
        let Actual := fun (h : Gamma) (k : ℤ) =>
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν k x) ∧
          (∀ v : ad, h.val.2 v = C.isotropy k v);
        (∀ h : Gamma, ∃ k : ℤ, Actual h k) →
        (∀ k : ℤ, ∃ h : Gamma, Actual h k) →
        (∀ (z : Z) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
        ∃ L : ZR → Color ≃ₗᵢ[ℝ] ad,
          (∀ (z : ZR) (a : ASDAdjoint.Fiber E (pc z.val)),
            L z (idColor (originalActualAdjointEndCoefficient E side (pc z.val) a)) =
              C.fiberIsometry z.val a) ∧
          Continuous (fun zc : ZR × Color => L zc.1 zc.2) ∧
          let Pull := fun f : R → Color => fun z : ZR => L z (f (p z));
          (∀ f : R → Color, MemLp f 2 μR →
            MemLp (Pull f) 2 μZ ∧ eLpNorm (Pull f) 2 μZ ≤ eLpNorm f 2 μR) ∧
          (∀ f g : R → Color, f =ᵐ[μR] g → Pull f =ᵐ[μZ] Pull g) ∧
          ∀ f g : R → Color, MemLp f 2 μR → MemLp g 2 μR →
            Integrable (fun z : ZR => inner ℝ (Pull f z) (Pull g z)) μZ ∧
            (∫ z : ZR, inner ℝ (Pull f z) (Pull g z) ∂μZ) =
              ∫ q : R, inner ℝ (f q) (g q) ∂(μR.restrict Rchart) := by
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
  intro E ad Color idColor hGeom s basePoint side V C U Z pc e ρ R hR hEnd ZR p coord μR μZ Rchart
  have hOffOpen : IsOpen Z := original_off_axis_source_isOpen G ν C.chart
  have hCoverCont : Continuous pc := by
    let φ := ASDGeometry.uniformizingMap G ν C.chart
    have hPhiOn : ContinuousOn φ U := fun x hx =>
      (actual_original_uniformizing_map_continuousAt G ν C.chart x hx).continuousWithinAt
    have hLift : Continuous (fun z : Z => φ z.val) :=
      hPhiOn.comp_continuous continuous_subtype_val (fun z : Z => z.property.1)
    exact hLift.subtype_mk (fun z : Z => z.property.2)
  have hPC : Continuous (fun z : ZR => pc z.val) := hCoverCont.comp continuous_subtype_val
  have hCoord : Continuous coord := continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨hChart,hFull,_⟩ :=
    OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u, 0}
      S hGeom s basePoint
  rw [← hChart] at hFull
  have hPres : MeasurePreserving p μZ (μR.restrict Rchart) :=
    restricted_weighted_cover (fun z : Z => z.val) (MeasurableEmbedding.subtype_coe hOffOpen.measurableSet)
      pc volume S.measure ρ e.target R hR.measurableSet hFull
  run_tac liftM (recordBoundary "SAME_NATIVE_END_RESTRICTED_WEIGHTED_MEASURE")
  refine ⟨hPres,?_⟩
  intro Gamma _ hMaps Actual hFromDeck hToDeck hFree
  have hFrame (q : P) (hq : q ∈ R) :
      ∃ I : ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] ad,
        ∀ a : ASDAdjoint.Fiber E q, originalActualAdjointEndCoefficient E side q a = I a := by
    obtain ⟨z,hz,_,rfl⟩ := hEnd q hq
    exact original_actual_adjoint_end_coefficient_is_same_unitary_value E side z hz
  have hBase (q : P) (hq : q ∈ R) :
      q.val ∈ (if side then E.outer else E.inner).baseSet := by
    obtain ⟨z,hz,_,rfl⟩ := hEnd q hq
    let ep : UnitS3 × Completion.EndTime := (z.1,Completion.positiveTimeToEndTime z.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  choose I hI using fun z : ZR => hFrame (pc z.val) z.property
  let L (z : ZR) : Color ≃ₗᵢ[ℝ] ad := idColor.symm.trans ((I z).symm.trans (C.fiberIsometry z.val))
  have hExact (z : ZR) (a : ASDAdjoint.Fiber E (pc z.val)) :
      L z (idColor (originalActualAdjointEndCoefficient E side (pc z.val) a)) =
        C.fiberIsometry z.val a := by
    change C.fiberIsometry z.val ((I z).symm
      (idColor.symm (idColor (originalActualAdjointEndCoefficient E side (pc z.val) a)))) =
        C.fiberIsometry z.val a
    rw [idColor.symm_apply_apply,hI z a,(I z).symm_apply_apply]
  run_tac liftM (recordBoundary "SAME_POINTWISE_END_FIBER_ISOMETRY")
  have hInvColumns (v : ad) : Continuous (fun z : ZR => (L z).symm v) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨θ,hθ,hθC,hθU,hFixed,hGerm⟩ :=
      (sameFreeFrame% "free_germ_test") U C.uniformizing_open hMaps
        (fun _ : V => v) contDiff_const z.val.val z.val.property.1 (hFree z.val)
    have hPackedDeck (k : ℤ) (y : V) (vs : Fin 0 → V) :
        packZero θ (ASDAdjoint.deckCoordinates ν k y)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) y (vs o)) =
          C.isotropy k (packZero θ y vs) := by
      obtain ⟨g,hgBase,hgFiber⟩ := hToDeck k
      have he := congrFun (hFixed g) (g.val.1 y)
      change g.val.2 (θ (g.val.1.symm (g.val.1 y))) = θ (g.val.1 y) at he
      rw [g.val.1.symm_apply_apply,hgBase,hgFiber] at he
      exact he.symm
    have hPackS : tsupport (packZero θ) ⊆ tsupport θ :=
      (sameFreeFrame% "pack_support") θ
    have hPackedC : HasCompactSupport (packZero θ) :=
      hθC.of_isClosed_subset (isClosed_tsupport _) hPackS
    let T := actualOriginalCoverTensorDescend S hGeom s 0 (packZero θ)
    obtain ⟨_,_,hTS,_,hTValue⟩ :=
      OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
        S hGeom s (packZero θ) ((sameFreeFrame% "pack_smooth") hθ) hPackedC
          (hPackS.trans hθU) hPackedDeck
    let σ : ASDAdjoint.Section E := fun q => T q 0
    have hσ : ASDAdjoint.SmoothSection E S.adjoint σ :=
      original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint T hTS
    have hThetaRead (y : ZR) : C.fiberIsometry y.val (σ (pc y.val)) = θ (coord y) := by
      have h := hTValue y.val (0 : Fin 0 → V)
      have he : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart y.val ((0 : Fin 0 → V) i)) = 0 :=
        Subsingleton.elim _ _
      rw [he] at h
      exact h
    let cRead : ZR → Color :=
      fun y => idColor (originalActualAdjointEndCoefficient E side (pc y.val) (σ (pc y.val)))
    have hCoef := original_actual_adjoint_end_coefficient_smooth
      E S.adjoint side σ hσ (pc z.val) (hBase (pc z.val) z.property)
    have hPCz : ContinuousAt (fun y : ZR => pc y.val) z := hPC.continuousAt
    have hCReadBase : ContinuousAt
        (fun y : ZR => originalActualAdjointEndCoefficient E side (pc y.val) (σ (pc y.val))) z :=
      ContinuousAt.comp' (f := fun y : ZR => pc y.val) (x := z) hCoef.continuousAt hPCz
    have hCRead : ContinuousAt cRead z :=
      idColor.continuous.continuousAt.comp hCReadBase
    have hGerm' : (fun y : ZR => θ (coord y)) =ᶠ[𝓝 z] fun _ => v :=
      hGerm.comp_tendsto hCoord.continuousAt.tendsto
    apply hCRead.congr_of_eventuallyEq
    filter_upwards [hGerm'] with y hy
    apply (L y).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hColor : L y (cRead y) = C.fiberIsometry y.val (σ (pc y.val)) :=
      hExact y (σ (pc y.val))
    exact (hColor.trans ((hThetaRead y).trans hy)).symm
  have hCont : Continuous (fun zc : ZR × Color => L zc.1 zc.2) :=
    frame_joint_continuous_of_inverse_basis L (stdOrthonormalBasis ℝ ad) (fun i => hInvColumns _)
  run_tac liftM (recordBoundary "ACTUAL_DECK_GERMS_AND_JOINT_FRAME_CONTINUITY")
  exact ⟨L,hExact,hCont,measured_frame_pullback p μZ μR Rchart hPres L hCont⟩

run_cmd recordBoundary "ACTUAL_END_COLOR_PULLBACK_READY"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndColorsReadTheSameWeightedFullCoverFibers
