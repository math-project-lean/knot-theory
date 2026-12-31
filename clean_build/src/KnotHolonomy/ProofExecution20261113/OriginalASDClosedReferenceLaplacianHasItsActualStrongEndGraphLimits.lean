import KnotHolonomy.ProofExecution20261113.OriginalASDScalarCompletionHasItsActualStrongEndRestriction
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDClosedReferenceLaplacianHasItsActualStrongEndGraphLimits

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1110:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3fb5e006b1a6_B1110_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"



set_option linter.unusedTactic false in
theorem original_weighted_reference_delta_has_simultaneous_actual_end_graph_limits :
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
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
  S.GeometryConditions →
  S.EndWeightConditions (fun e : Bool => e = false) →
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
      let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      let color := fun (e : Bool) (T : Tensor) (q : region e) => idColor
        (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle e q.val (T q.val 0));
      let Sob := fun k : ℕ => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k;
      let Core := fun k : ℕ => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k;
      let ofCore := fun (k : ℕ) (a : Core k) => ASDDomains.ofCore S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k a;
      let zeroJet := fun (k : ℕ) (a : Sob k) => ASDDomains.zeroJet S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k a;
      let Phys := fun (k : ℕ) (a : Sob k) (T : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
          g μ S.reference.val.val S.nativeAdjoint 0 k S.weight a T;
      let normalize := fun (T : Tensor) (p : P) => (S.weight p)⁻¹ • T p;
      let delta := OriginalASDDataToCoulombQuotient.scalarNativeDeltaCore S.bundle S.adjoint
        g S.reference.val.val S.nativeAdjoint;
      let phiDelta := fun (T : Tensor) (p : P) =>
        (S.weight p)⁻¹ • delta (fun q => S.weight q • T q) p;
      ∀ (X Y : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y],
      ∀ (encX : X ≃ₜ Sob 2) (encY : Y ≃ₜ Sob 0)
        (readX : X → Tensor) (readY : Y → Tensor),
        (∀ x, Phys 2 (encX x) (readX x)) →
        (∀ y, Phys 0 (encY y) (readY y)) →
        (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
        (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let represents := fun (N0 : X →L[ℝ] Y) (a : Core 2) (b : Core 0) =>
        b.val.val = phiDelta a.val.val ∧
        N0 (encX.symm (ofCore 2 a)) = encY.symm (ofCore 0 b);
      ∃ N0 : X →L[ℝ] Y,
        (∀ a : Core 2, ∃ b : Core 0, represents N0 a b) ∧
        ∀ x : X, ∃ (a : ℕ → Core 2) (b : ℕ → Core 0),
          (∀ n, represents N0 (a n) (b n)) ∧
          Tendsto (fun n => encX.symm (ofCore 2 (a n))) atTop (𝓝 x) ∧
          Tendsto (fun n => encY.symm (ofCore 0 (b n))) atTop (𝓝 (N0 x)) ∧
          ∀ e : Bool, ∃ (u v : ℕ → Lp Color 2 (physVol e))
            (y z : Lp Color 2 (physVol e)),
            (∀ n, (fun q => u n q) =ᵐ[physVol e] color e (a n).val.val) ∧
            (∀ n, (fun q => v n q) =ᵐ[physVol e] color e (b n).val.val) ∧
            Tendsto (fun n => (u n, v n)) atTop (𝓝 (y,z)) ∧
            (fun q => y q) =ᵐ[physVol e] color e (normalize (readX x)) ∧
            (fun q => z q) =ᵐ[physVol e] color e (normalize (readY (N0 x))) ∧
            ‖y‖ ≤ ‖zeroJet 2 (encX x)‖ ∧ ‖z‖ ≤ ‖zeroJet 0 (encY (N0 x))‖

:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro endMap Color idColor g μ Tensor hGeom hWeight hFrame hLift region readTime
    hOpen hRegion hTime physVol color Sob Core ofCore zeroJet Phys normalize delta phiDelta
    X Y xNorm xSpace yNorm yInner yComplete encX encY readX readY hPhysX hPhysY hLinearX hLinearY
    represents
  open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient in
  obtain ⟨N0,hCoreRaw⟩ :=
    same_original_raw_weight_conjugated_reference_delta_into_original_target
      S hGeom hWeight hFrame hLift region hOpen hRegion X Y encX encY readX readY
      hPhysX hPhysY hLinearX hLinearY
  have hCore (a : Core 2) : ∃ b : Core 0, represents N0 a b := hCoreRaw a
  refine ⟨N0,hCore,?_⟩
  intro x
  run_tac liftM (recordBoundary "ACTUAL_BOUNDED_WEIGHTED_DELTA_AND_LITERAL_CORE_OUTPUT")
  let coreX : Core 2 → X := fun a => encX.symm (ofCore 2 a)
  have hDense : DenseRange coreX :=
    OriginalASDDataToCoulombQuotient.original_core_dense_in_carrier
      S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint 0 2 X encX
  obtain ⟨c,hc,hcLim⟩ := mem_closure_iff_seq_limit.1 (hDense x)
  choose a ha using hc
  have hA : Tendsto (fun n => encX.symm (ofCore 2 (a n))) atTop (𝓝 x) :=
    hcLim.congr fun n => (ha n).symm
  choose b hb using fun n => hCore (a n)
  have hB : Tendsto (fun n => encY.symm (ofCore 0 (b n))) atTop (𝓝 (N0 x)) :=
    ((N0.continuous.tendsto x).comp hA).congr fun n => (hb n).2
  refine ⟨a,b,hb,hA,hB,?_⟩
  run_tac liftM (recordBoundary "ONE_ORIGINAL_DENSE_SEQUENCE_AND_ITS_SAME_OPERATOR_IMAGE")
  let Z := EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension)
  let cfc : Tensor → P → Z := fun T =>
    CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
      (fun _ => 1) T
  have hContZero (k : ℕ) : Continuous (zeroJet k) := by
    change Continuous (fun a : Sob k => a.val (0 : Fin (k+1)))
    exact (PiLp.continuous_apply 2 _ (0 : Fin (k+1))).comp continuous_subtype_val
  have hCoreValue (k : ℕ) (d : Core k) :
      (fun q => zeroJet k (ofCore k d) q) =ᵐ[μ] cfc d.val.val := by
    have hGiven := (d.val.property.2 (0 : Fin (k+1))).coeFn_toLp
    have hJet : (fun q => zeroJet k (ofCore k d) q) =ᵐ[μ]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) d.val.val 0 := hGiven
    exact hJet.trans (Filter.EventuallyEq.of_eq
      (OriginalASDDataToCoulombQuotient.original_zero_weighted_jet_eq_weighted_tensor
        S.bundle S.adjoint g S.reference.val.val S.nativeAdjoint d.val.val))
  have hRealizedValue (k : ℕ) (d : Sob k) (T : Tensor) (hT : Phys k d T) :
      (fun q => zeroJet k d q) =ᵐ[μ] cfc (normalize T) := by
    have hPhys : cfc T =ᵐ[μ] (fun q => S.weight q • zeroJet k d q) := hT
    filter_upwards [hPhys] with q hq
    have hReadout : cfc (normalize T) q = (S.weight q)⁻¹ • cfc T q :=
      OriginalASDDataToCoulombQuotient.original_tensor_variable_scalar_readout
        S.bundle S.adjoint g (fun p => (S.weight p)⁻¹) 0 T q
    change zeroJet k d q = cfc (normalize T) q
    rw [hReadout, show cfc T q = S.weight q • zeroJet k d q from hq,
      inv_smul_smul₀ ((hWeight.1.2.1 q).1.ne')]
  let za : ℕ → Lp Z 2 μ := fun n => zeroJet 2 (ofCore 2 (a n))
  let zb : ℕ → Lp Z 2 μ := fun n => zeroJet 0 (ofCore 0 (b n))
  have hza : Tendsto za atTop (𝓝 (zeroJet 2 (encX x))) := by
    have h := (((hContZero 2).comp encX.continuous).tendsto x).comp hA
    simpa only [Function.comp_def,Homeomorph.apply_symm_apply,za] using h
  have hzb : Tendsto zb atTop (𝓝 (zeroJet 0 (encY (N0 x)))) := by
    have h := (((hContZero 0).comp encY.continuous).tendsto (N0 x)).comp hB
    simpa only [Function.comp_def,Homeomorph.apply_symm_apply,zb] using h
  run_tac liftM (recordBoundary "SAME_STRONG_GLOBAL_ZERO_JETS_AND_NORMALIZED_PHYSICAL_AE_LIMITS")
  intro e
  obtain ⟨uₙ,y,hU,_,hUt,hY,_,hYNorm⟩ :=
    OriginalASDScalarCompletionHasItsActualStrongEndRestriction.strong_limits_of_original_scalar_zero_jets_have_the_same_physical_end_values
      S hGeom region readTime hOpen hRegion hTime e (fun n => (a n).val.val)
      (normalize (readX x)) za (zeroJet 2 (encX x)) (fun n => (a n).val.property.1)
      (fun n => hCoreValue 2 (a n)) hza (hRealizedValue 2 (encX x) (readX x) (hPhysX x))
  obtain ⟨vₙ,z,hV,_,hVt,hZ,_,hZNorm⟩ :=
    OriginalASDScalarCompletionHasItsActualStrongEndRestriction.strong_limits_of_original_scalar_zero_jets_have_the_same_physical_end_values
      S hGeom region readTime hOpen hRegion hTime e (fun n => (b n).val.val)
      (normalize (readY (N0 x))) zb (zeroJet 0 (encY (N0 x))) (fun n => (b n).val.property.1)
      (fun n => hCoreValue 0 (b n)) hzb
      (hRealizedValue 0 (encY (N0 x)) (readY (N0 x)) (hPhysY (N0 x)))
  exact ⟨uₙ,vₙ,y,z,hU,hV,hUt.prodMk_nhds hVt,hY,hZ,hYNorm,hZNorm⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDClosedReferenceLaplacianHasItsActualStrongEndGraphLimits
