import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedConnectionPerturbationHasItsSameLocalHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherScalarTargetReadsTheSameLowForcingValue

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDClosedLowSolutionReadMatchesItsSamePhysicalCoverValue

universe u

open _root_.Topology
open scoped InnerProductSpace
private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1461:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_81d1bfe12e17_B1461_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev E4 := Model 4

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

private theorem dense_original_core {A B : Type*} [TopologicalSpace B]
    {S : Set B} (lift : A → S) (embed : A → B) (h : ∀ a, (lift a).val = embed a)
    (hS : S = closure (range embed)) : DenseRange lift := by
  intro x
  rw [closure_subtype]
  have hRange : Subtype.val '' range lift = range embed := by
    ext b
    constructor
    · rintro ⟨p,⟨a,rfl⟩,rfl⟩
      exact ⟨a,(h a).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨lift a,⟨a,rfl⟩,h a⟩
  rw [hRange,← hS]
  exact x.property

run_cmd recordBoundary "ACTUAL_RANK_ZERO_ISOMETRY_DENSE_CORE_AND_MEASURE_HELPERS"

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_native_two_order_solution_has_its_actual_normalized_zero_slot_on_every_ball :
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
    let vol := (volume : Measure V);
    ∀ (w : V → ℝ), (∀ z : Off, w z.val = S.weight (pc z)) →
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
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      ∀ (X : Submodule ℝ (Jet 2)), (X : Set (Jet 2)) = Native 2 →
        ∀ (encX : X ≃ₜ Sob 2) (readX : X → Tensor),
          (∀ x, (encX x).val = x.val) → (∀ x, Phys 2 (encX x) (readX x)) →
          let coreIn := fun (a : Core) =>
            encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a);
          ∀ RX : X →L[ℝ] Lp F 2 flat,
            (∀ (a : Core) (θ : V → ad), ContDiffOn ℝ ∞ θ U →
              (∀ z : Off, θ z.val = C.fiberIsometry z (a.val.val (pc z) 0)) →
              (fun z : V => RX (coreIn a) z) =ᵐ[flat] (e ∘ θ)) →
            MeasurePreserving (Subtype.val : Off → V) flatOff flat ∧
            ∀ x : X,
              let physical := fun z : Off => (w z.val)⁻¹ •
                C.fiberIsometry z (readX x (pc z) 0);
              (fun z : Off => RX x z.val) =ᵐ[flatOff] (fun z => e (physical z)) ∧
              ∀ (mZ : Measure Off) (u : V → ad), flatOff ≪ mZ →
                (fun z : Off => u z.val) =ᵐ[mZ] physical →
                (fun z : V => RX x z) =ᵐ[flat] (e ∘ u)
:= by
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
  intro E J g Aref Dref ad μ hν hGeom hWeight
    s C V U Off pc d F e dir vol w hwRead q₀ x₀ R _hR ec hClosed hTarget
    B flat flatOff Tensor Jet Sob Native Phys Core X hX encX readX hEnc hPhysical coreIn RX hRX
  have hOpen : IsOpen B := Metric.isOpen_ball
  have hClose : closure B ⊆ Metric.closedBall x₀ R := Metric.closure_ball_subset_closedBall
  have hCompact : IsCompact (closure B) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure hClose
  obtain ⟨_,_,raw,_,hRawCore,_,hRawZero,_⟩ :=
    OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets.the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hν hGeom s q₀ 0 2 B hOpen hCompact (hClose.trans hClosed)
      (fun z hz => hTarget z (hClose hz)) X hX
  let iso := rankZeroIso d
  let coord : RankZeroColor d →L[ℝ] F := iso.toLinearIsometry.toContinuousLinearMap
  let completed : X →L[ℝ] Lp F 2 flat := (coord.compLpL 2 flat).comp (raw [])
  let curry : (V [×0]→L[ℝ] ad) ≃ₗᵢ[ℝ] ad := continuousMultilinearCurryFin0 ℝ V ad
  have hCoreVal (a : Core) :
      (coreIn a).val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a := by
    have h := hEnc (coreIn a)
    have he : encX (coreIn a) = ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a :=
      encX.apply_symm_apply _
    rw [he] at h
    exact h.symm
  have hOnCore (a : Core) : RX (coreIn a) = completed (coreIn a) := by
    obtain ⟨lift,hLift,hLiftVal,_⟩ := a.property s
    let θ : V → ad := curry ∘ lift
    have hθ : ContDiffOn ℝ ∞ θ U :=
      curry.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hLift
    have hθVal (z : Off) : θ z.val = C.fiberIsometry z (a.val.val (pc z) 0) := by
      change lift z.val 0 = _
      rw [hLiftVal z 0]
      congr 1
      exact congrArg (a.val.val (pc z)) (Subsingleton.elim _ _)
    let coeff (y : V) : RankZeroColor d := WithLp.toLp 2 fun i : RankZeroIndex d =>
      (e (lift y (fun j => dir (i.1 j)))).ofLp i.2
    have hRaw : (fun y : V => raw [] (coreIn a) y) =ᵐ[flat] coeff :=
      hRawCore a (coreIn a) (hCoreVal a) lift hLift hLiftVal [] (by simp)
    have hCoef (y : V) : iso (coeff y) = e (θ y) := by
      have hArg (i : RankZeroIndex d) : (fun j => dir (i.1 j)) = (0 : Fin 0 → V) :=
        Subsingleton.elim _ _
      change iso (WithLp.toLp 2 fun i : RankZeroIndex d =>
        (e (lift y (fun j => dir (i.1 j)))).ofLp i.2) = e (lift y 0)
      simp only [hArg]
      exact rankZeroIso_coeff d (fun i => (e (lift y 0)).ofLp i)
    have hComplete : (fun y : V => completed (coreIn a) y) =ᵐ[flat] e ∘ θ := by
      filter_upwards [lp_comp_read iso (raw [] (coreIn a)),hRaw] with y hy hRead
      change completed (coreIn a) y = e (θ y)
      have hy' : completed (coreIn a) y = iso (raw [] (coreIn a) y) := hy
      exact hy'.trans ((congrArg iso hRead).trans (hCoef y))
    exact Lp.ext ((hRX a θ hθ hθVal).trans hComplete.symm)
  have hDense : DenseRange coreIn :=
    dense_original_core coreIn (ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2) hCoreVal hX
  have hEqual : (RX : X → Lp F 2 flat) = completed :=
    hDense.equalizer RX.continuous completed.continuous (funext hOnCore)
  run_tac liftM (recordBoundary "ARBITRARY_RX_EQUALS_THE_ACTUAL_COMPLETED_ZERO_READ_ON_THE_SAME_DENSE_CORE")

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
  refine ⟨hMap,?_⟩
  run_tac liftM (recordBoundary "THE_ACTUAL_OFF_AXIS_SUBTYPE_PRESERVES_RESTRICTED_HAAR_MEASURE")

  intro x physical
  let T0 : Tensor := fun q => (S.weight q)⁻¹ • readX x q
  let cRead (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 0) ad g q ASDDomains.coefficientBasis
  have hPhys := hPhysical x
  change
    (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
        (fun _ => 1) (readX x) q) =ᵐ[μ]
      (fun q => S.weight q • (encX x).val.ofLp 0 q) at hPhys
  have hRead : (fun q => cRead q (T0 q)) =ᵐ[μ] fun q => x.val.ofLp 0 q := by
    filter_upwards [hPhys] with q hq
    let v : RankZeroColor d := x.val.ofLp 0 q
    have hCP : cRead q (readX x q) =
        CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
          (fun _ => 1) (readX x) q := by
      dsimp only [cRead]
      rw [CFCMetricReadout.originalTensorReadout_full_value]
      simp [CovariantWeakSobolev.weightedTensor]
    have hv : (encX x).val.ofLp 0 q = v := by rw [hEnc x]
    have hc : cRead q (readX x q) = S.weight q • v :=
      hCP.trans (hq.trans (congrArg (S.weight q • ·) hv))
    change cRead q ((S.weight q)⁻¹ • readX x q) = v
    rw [map_smul,hc,smul_smul,inv_mul_cancel₀ (hWeight q).ne',one_smul]
  let pull (z : Off) : RankZeroColor d := WithLp.toLp 2 fun i : RankZeroIndex d =>
    (e (C.fiberIsometry z (T0 (pc z)
      (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j)))))).ofLp i.2
  have hPull : (fun z : Off => raw [] x z.val) =ᵐ[physOff] pull := hRawZero x T0 hRead
  have hLp := hMap.quasiMeasurePreserving.ae (lp_comp_read iso (raw [] x))
  have hSame : (fun z : Off => RX x z.val) =ᵐ[flatOff] fun z => e (physical z) := by
    filter_upwards [hLp,hAC.ae_eq hPull] with z hz hPhysicalAt
    change RX x z.val = e (physical z)
    have hCompleted : RX x = completed x := congrFun hEqual x
    have hz₀ : completed x z.val = iso (raw [] x z.val) := hz
    rw [hCompleted,hz₀,hPhysicalAt]
    have hpull : pull z = WithLp.toLp 2 (fun l => (e (C.fiberIsometry z (T0 (pc z) 0))).ofLp l.2) := by
      apply PiLp.ext
      intro i
      change (e (C.fiberIsometry z (T0 (pc z)
        (fun j => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j)))))).ofLp i.2 = _
      rw [show (fun j : Fin 0 => ASDAdjoint.coverTangent ν C.chart z (dir (i.1 j))) = 0 from
        Subsingleton.elim _ _]
    rw [hpull,rankZeroIso_coeff]
    change e (C.fiberIsometry z ((S.weight (pc z))⁻¹ • readX x (pc z) 0)) = _
    rw [map_smul]
    change e ((S.weight (pc z))⁻¹ • C.fiberIsometry z (readX x (pc z) 0)) =
      e ((w z.val)⁻¹ • C.fiberIsometry z (readX x (pc z) 0))
    rw [hwRead z]
  refine ⟨hSame,?_⟩
  intro mZ u hμu hu
  apply (congrArg (fun m : Measure V =>
    (fun y : V => RX x y) =ᵐ[m] (e ∘ u)) hMap.map_eq).mp
  exact hInc.ae_map_iff.mpr (hSame.trans ((hμu.ae_eq hu).mono fun _ hz => congrArg e hz.symm))

run_cmd recordBoundary "SAME_NATIVE_H2_SOLUTION_AND_EVERY_PHYSICAL_NORMALIZED_ZERO_READ"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDClosedLowSolutionReadMatchesItsSamePhysicalCoverValue
