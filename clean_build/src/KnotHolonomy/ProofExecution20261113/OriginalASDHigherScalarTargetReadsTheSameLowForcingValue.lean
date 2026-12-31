import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedConnectionPerturbationHasItsSameLocalHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTruncationCommutesWithTheSameThreePhysicalCutoffs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
namespace KnotHolonomy.ProofExecution20261113.OriginalASDHigherScalarTargetReadsTheSameLowForcingValue

universe u

open scoped InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1456:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_18c6c2349fff_B1456_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev E4 := Model 4
private abbrev Word := List (Fin 4)
private abbrev direction (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev der {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) : E4 → F := fun x => fderiv ℝ f x (direction i)
private abbrev Test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Set E4) (v : E4 → F) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B
private abbrev Weak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : Set E4) (k : ℕ) (jets : Word → Lp F 2 (volume.restrict B)) :=
  ∀ (w : Word) (i : Fin 4), w.length < k → ∀ v, Test B v →
    (∫ x, inner ℝ (jets (i :: w) x) (v x) ∂volume.restrict B) =
      -(∫ x, inner ℝ (jets w x) (der i v x) ∂volume.restrict B)

private theorem reindex_weak {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [InnerProductSpace ℝ A] [InnerProductSpace ℝ F]
    (e : A ≃ₗᵢ[ℝ] F) {B : Set E4} {k : ℕ} {jets : Word → Lp A 2 (volume.restrict B)}
    (hWeak : Weak B k jets) :
    Weak B k (fun w => e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) := by
  intro w i hw v hv
  let v' : E4 → A := e.symm ∘ v
  have hs : tsupport v' ⊆ tsupport v := by
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by
      change e.symm (v x) = 0
      rw [image_eq_zero_of_notMem_tsupport hn,map_zero])
  have hv' : Test B v' :=
    ⟨e.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp hv.1,
      hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hv.2.2⟩
  have hδ : ∀ x, der i v' x = e.symm (der i v x) := by
    intro x
    change fderiv ℝ (e.symm.toLinearIsometry.toContinuousLinearMap ∘ v) x (direction i) = _
    rw [fderiv_comp x e.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt
      (hv.1.differentiable (by simp) x),e.symm.toLinearIsometry.toContinuousLinearMap.fderiv]
    rfl
  have hLeft :
      (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets (i :: w))) x) (v x)
        ∂volume.restrict B) = ∫ x, inner ℝ (jets (i :: w) x) (v' x) ∂volume.restrict B := by
    apply integral_congr_ae
    filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (jets (i :: w))] with x hx
    exact (congrArg (fun a : F => inner ℝ a (v x)) hx).trans (e.inner_map_eq_flip _ _)
  have hRight :
      (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) x) (der i v x)
        ∂volume.restrict B) = ∫ x, inner ℝ (jets w x) (der i v' x) ∂volume.restrict B := by
    apply integral_congr_ae
    filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (jets w)] with x hx
    exact (congrArg (fun a : F => inner ℝ a (der i v x)) hx).trans
      ((e.inner_map_eq_flip _ _).trans (congrArg (inner ℝ (jets w x)) (hδ x).symm))
  change (∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets (i :: w))) x) (v x)
        ∂volume.restrict B) =
      -(∫ x, inner ℝ ((e.toLinearIsometry.toContinuousLinearMap.compLp (jets w)) x) (der i v x)
        ∂volume.restrict B)
  rw [hLeft,hRight]
  exact hWeak w i hw v' hv'

private theorem reindex_bound {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [NormedSpace ℝ A] [NormedSpace ℝ F] (e : A ≃ₗᵢ[ℝ] F)
    {μ : Measure E4} (u : Lp A 2 μ) :
    ‖e.toLinearIsometry.toContinuousLinearMap.compLp u‖ ≤ ‖u‖ := by
  have he : ‖e.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
    refine e.toLinearIsometry.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x => ?_
    change ‖e x‖ ≤ 1 * ‖x‖
    rw [e.norm_map,one_mul]
  exact (e.toLinearIsometry.toContinuousLinearMap.norm_compLp_le u).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg u))

private theorem off_measure {O B : Set E4} (hO : MeasurableSet O) (hB : MeasurableSet B)
    (hFull : ∀ᵐ x ∂((volume : Measure E4).restrict B), x ∈ O)
    (ρ : E4 → ℝ) (hρ : Continuous ρ) (hPos : ∀ x, 0 < ρ x) :
    let inc : O → E4 := Subtype.val
    let flat := (volume : Measure E4).restrict B
    let flatOff := flat.comap inc
    let physOff := (((volume : Measure E4).comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B)
    MeasurePreserving inc flatOff flat ∧ flatOff ≪ physOff := by
  intro inc flat flatOff physOff
  have hI := MeasurableEmbedding.subtype_coe hO
  refine ⟨⟨hI.measurable,?_⟩,?_⟩
  · change Measure.map inc (Measure.comap inc flat) = flat
    rw [map_comap_subtype_coe hO,Measure.restrict_eq_self_of_ae_mem hFull]
  · have hm : physOff = flatOff.withDensity (fun z : O => ENNReal.ofReal (ρ z.val)) := by
      change (((volume : Measure E4).comap inc).withDensity
        (fun z : O => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B) =
          (((volume : Measure E4).restrict B).comap inc).withDensity
            (fun z : O => ENNReal.ofReal (ρ z.val))
      rw [restrict_withDensity (hB.preimage hI.measurable),hI.comap_restrict]
    rw [hm]
    exact withDensity_absolutelyContinuous'
      (hρ.measurable.comp hI.measurable).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hPos z.val)).ne')

run_cmd recordBoundary "SAME_L2_REINDEXED_TESTS_AND_OFF_AXIS_MEASURE"

private abbrev RankZeroIndex (d : ℕ) := TensorHSReadout.Index 4 d 0
private abbrev RankZeroColor (d : ℕ) := EuclideanSpace ℝ (RankZeroIndex d)
private abbrev Coordinates (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def rankZeroIso (d : ℕ) : RankZeroColor d ≃ₗᵢ[ℝ] Coordinates d := by
  letI : Unique (Fin 0 → Fin 4) := ⟨⟨0⟩,fun g => funext fun i => Fin.elim0 i⟩
  exact LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.uniqueProd (Fin d) (Fin 0 → Fin 4))

private theorem rankZeroIso_coeff (d : ℕ) (f : Fin d → ℝ) :
    rankZeroIso d (WithLp.toLp 2 (fun i : RankZeroIndex d => f i.2)) = WithLp.toLp 2 f := by
  apply PiLp.ext
  intro i
  rfl

private theorem lp_comp_read {A F : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F]
    [NormedSpace ℝ A] [NormedSpace ℝ F] {μ : Measure E4} (e : A ≃ₗᵢ[ℝ] F) (v : Lp A 2 μ) :
    (fun x => (e.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ v) x) =ᵐ[μ] fun x => e (v x) :=
  e.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL v

run_cmd recordBoundary "EXACT_RANK_ZERO_COORDINATE_ISOMETRY"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_high_scalar_target_has_its_original_cover_jets_and_the_low_zero_slot :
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
  0 < ν → S.GeometryConditions → (∀ q : P, 0 < S.weight q) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let V := Model 4;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let d := Module.finrank ℝ ad;
    let F := EuclideanSpace ℝ (Fin d);
    let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let δ := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
    let iter := fun (word : List (Fin 4)) (v : V → F) => word.foldr δ v;
    let vol := (volume : Measure V);
    let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
    let Test := fun (B : Set V) (v : V → F) =>
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
    let Weak := fun (B : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
      ∀ v, Test B v →
        (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict B)) =
          -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂(vol.restrict B));
    ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
      (∀ z : Off, w z.val = S.weight (pc z)) →
    ∀ (q₀ : P) (x₀ : V) (R : ℝ), 0 < R →
      let ec := originalComplementAdaptedChart G C.chart q₀;
      Metric.closedBall x₀ R ⊆ U →
      (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
      let B := Metric.ball x₀ R;
      let flat := vol.restrict B;
      let flatOff := (vol.comap (Subtype.val : Off → V)).restrict (Subtype.val ⁻¹' B);
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let Jet := fun k => ASDDomains.JetSpace μ 0 k;
      let Sob := fun k => ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k;
      let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
      let Phys := fun (k : ℕ) (a : Sob k) (f : Tensor) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k S.weight a f;
      ∀ (m : ℕ) (Y₀ : Submodule ℝ (Jet 0)) (Ym : Submodule ℝ (Jet m)),
        (Y₀ : Set (Jet 0)) = Native 0 → (Ym : Set (Jet m)) = Native m →
        ∀ (T : Ym →L[ℝ] Y₀), (∀ y : Ym, (T y).val.ofLp 0 = y.val.ofLp 0) →
        ∀ (enc : Y₀ ≃ₜ Sob 0) (readY : Y₀ → Tensor),
          (∀ y : Y₀, (enc y).val = y.val) → (∀ y : Y₀, Phys 0 (enc y) (readY y)) →
        ∀ RY : Y₀ →L[ℝ] Lp F 2 flat,
          (∀ y : Y₀, (fun z : Off => RY y z.val) =ᵐ[flatOff]
            fun z => e ((w z.val)⁻¹ • C.fiberIsometry z (readY y (pc z) 0))) →
          ∃ D > (0 : ℝ), ∃ jets : List (Fin 4) → Ym →L[ℝ] Lp F 2 flat,
            (∀ y, Weak B m (fun word => jets word y)) ∧
            (∀ y, jets [] y = RY (T y)) ∧
            (∀ (word : List (Fin 4)), word.length ≤ m → ∀ y, ‖jets word y‖ ≤ D * ‖y‖) ∧
            ∀ y : Ym, (fun z : Off => jets [] y z.val) =ᵐ[flatOff]
              fun z => e ((w z.val)⁻¹ • C.fiberIsometry z (readY (T y) (pc z) 0)) := by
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad μ hν hGeom hWeight s C V U Off pc d F e dir δ _iter
    vol _openBox Test₀ Weak₀ w _hw _hwPos hwRead q₀ x₀ R _hR ec hClosed hTarget
    B flat flatOff Tensor Jet Sob Native Phys m Y₀ Ym _hY₀ hYm T hTrunc
    enc readY hEnc hPhysical RY hRY
  have hOpen : IsOpen B := Metric.isOpen_ball
  have hClose : closure B ⊆ Metric.closedBall x₀ R := Metric.closure_ball_subset_closedBall
  have hCompact : IsCompact (closure B) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure hClose
  obtain ⟨D,hD,raw,hRawBound,_hCore,hRawWeak,hRawZero,_hRawPhys⟩ :=
    OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets.the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hν hGeom s q₀ 0 m B hOpen hCompact (hClose.trans hClosed)
      (fun z hz => hTarget z (hClose hz)) Ym hYm
  let iso := rankZeroIso d
  let coord : RankZeroColor d →L[ℝ] F := iso.toLinearIsometry.toContinuousLinearMap
  let jets (word : Word) : Ym →L[ℝ] Lp F 2 flat := (coord.compLpL 2 flat).comp (raw word)
  have hWeak (y : Ym) : Weak₀ B m (fun word => jets word y) := by
    have hRaw : Weak B m (fun word => raw word y) := by
      intro word i hword v hv
      exact hRawWeak y word i hword v hv.1 hv.2.1 hv.2.2
    exact reindex_weak iso hRaw
  have hBound (word : Word) (hw : word.length ≤ m) (y : Ym) :
      ‖jets word y‖ ≤ D * ‖y‖ :=
    (reindex_bound iso (raw word y)).trans (hRawBound word hw y)
  run_tac liftM (recordBoundary "ACTUAL_B1426_HIGH_NATIVE_WEAK_JETS")

  let inc : Off → V := Subtype.val
  have hOff : IsOpen Off := C.offAxis_open
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hFull : ∀ᵐ z ∂flat, z ∈ Off := by
    filter_upwards [ae_restrict_mem (μ := vol) hOpen.measurableSet,
      ae_restrict_of_ae original_normal_axis_ae_nonzero] with z hz hn
    change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hClosed (Metric.ball_subset_closedBall hz),hn⟩
  let rho := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  let physOff := ((vol.comap inc).withDensity
    (fun z : Off => ENNReal.ofReal (rho z.val))).restrict (inc ⁻¹' B)
  have hDensity :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  obtain ⟨hMapRaw,hACRaw⟩ := off_measure hOff.measurableSet hOpen.measurableSet hFull rho
    hDensity.1.continuous hDensity.2.1
  have hFlatOff : flatOff = flat.comap inc := by
    change (vol.comap inc).restrict (inc ⁻¹' B) = (vol.restrict B).comap inc
    rw [hInc.comap_restrict]
  have hMap : MeasurePreserving inc flatOff flat := hFlatOff ▸ hMapRaw
  have hAC : flatOff ≪ physOff := hFlatOff ▸ hACRaw
  run_tac liftM (recordBoundary "SAME_CONULL_BALL_AND_POSITIVE_NATIVE_DENSITY")

  have hSame (y : Ym) : (fun z : Off => jets [] y z.val) =ᵐ[flatOff]
      fun z => e ((w z.val)⁻¹ • C.fiberIsometry z (readY (T y) (pc z) 0)) := by
    let T0 : Tensor := fun q => (S.weight q)⁻¹ • readY (T y) q
    let cRead (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 0) ad g q ASDDomains.coefficientBasis
    have hPhys := hPhysical (T y)
    change
      (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
          (fun _ => 1) (readY (T y)) q) =ᵐ[μ]
        (fun q => S.weight q • (enc (T y)).val.ofLp 0 q) at hPhys
    have hRead : (fun q => cRead q (T0 q)) =ᵐ[μ] fun q => y.val.ofLp 0 q := by
      filter_upwards [hPhys] with q hq
      let v : RankZeroColor d := y.val.ofLp 0 q
      have hCP : cRead q (readY (T y) q) =
          CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
            (fun _ => 1) (readY (T y)) q := by
        dsimp only [cRead]
        rw [CFCMetricReadout.originalTensorReadout_full_value]
        simp [CovariantWeakSobolev.weightedTensor]
      have hv : (enc (T y)).val.ofLp 0 q = v := by
        rw [hEnc (T y),hTrunc y]
        rfl
      have hc : cRead q (readY (T y) q) = S.weight q • v :=
        hCP.trans (hq.trans (congrArg (S.weight q • ·) hv))
      change cRead q ((S.weight q)⁻¹ • readY (T y) q) = v
      rw [map_smul,hc,smul_smul,inv_mul_cancel₀ (hWeight q).ne',one_smul]
    let pull (z : Off) : RankZeroColor d := WithLp.toLp 2 fun i : RankZeroIndex d =>
      (e (C.fiberIsometry z (T0 (pc z)
        (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j)))))).ofLp i.2
    have hPull : (fun z : Off => raw [] y z.val) =ᵐ[physOff] pull :=
      hRawZero y T0 hRead
    have hLp := hMap.quasiMeasurePreserving.ae (lp_comp_read iso (raw [] y))
    filter_upwards [hLp,hAC.ae_eq hPull] with z hz hPhysicalAt
    change jets [] y z.val = _
    have hz₀ : jets [] y z.val = iso (raw [] y z.val) := hz
    rw [hz₀,hPhysicalAt]
    have hpull : pull z = WithLp.toLp 2 (fun l => (e (C.fiberIsometry z (T0 (pc z) 0))).ofLp l.2) := by
      apply PiLp.ext
      intro i
      change (e (C.fiberIsometry z (T0 (pc z)
        (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j)))))).ofLp i.2 = _
      rw [show (fun j : Fin 0 => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j))) = 0 from
        Subsingleton.elim _ _]
    rw [hpull,rankZeroIso_coeff]
    change e (C.fiberIsometry z ((S.weight (pc z))⁻¹ • readY (T y) (pc z) 0)) = _
    rw [hwRead z,map_smul]
  run_tac liftM (recordBoundary "SAME_TRUNCATED_PHYSICAL_ZERO_REPRESENTATIVE")
  have hEqual (y : Ym) : jets [] y = RY (T y) := by
    apply Lp.ext
    apply (congrArg (fun μ' : Measure V =>
      (fun p => jets [] y p) =ᵐ[μ'] (fun p => RY (T y) p)) hMap.map_eq).mp
    exact hInc.ae_map_iff.mpr ((hSame y).trans (hRY (T y)).symm)
  refine ⟨D,hD,jets,hWeak,hEqual,hBound,hSame⟩

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_high_scalar_target_has_its_original_cover_jets_and_the_low_zero_slot

end KnotHolonomy.ProofExecution20261113.OriginalASDHigherScalarTargetReadsTheSameLowForcingValue
