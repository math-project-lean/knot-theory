import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReadLoadAndTimeJetFeedTheSameEndEntrance
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearScalarRepresentativesPreserveEveryActualSmoothCoreValue
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceOperatorsHaveTheSamePointwisePhysicalCoreAndClosedDomains

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1353:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f2a5531b19f3_B1353_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113

set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
theorem the_original_native_scalar_reference_uses_one_closed_domain_and_its_same_core_values :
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
  S.GeometryConditions → S.BoundaryIsFlat →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  (∀ a : P,
    @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
      (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ q))) →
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
      let g := S.metricData.metric;
      let μ := S.measure;
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
      let Sob := fun k : ℕ => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k;
      let Core := fun k : ℕ => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k;
      let ofCore := fun (k : ℕ) (a : Core k) => ASDDomains.ofCore S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k a;
      let Phys := fun (k : ℕ) (a : Sob k) (T : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
          g μ S.reference.val.val S.nativeAdjoint 0 k S.weight a T;
      let normalize := fun (T : Tensor) (p : P) => (S.weight p)⁻¹ • T p;
      let delta := OriginalASDDataToCoulombQuotient.scalarNativeDeltaCore S.bundle S.adjoint
        g S.reference.val.val S.nativeAdjoint;
      let phiDelta := fun (T : Tensor) (p : P) =>
        (S.weight p)⁻¹ • delta (fun q => S.weight q • T q) p;
       let Adj := ASDAdjoint.Fiber S.bundle;
       let ad := ASDAdjoint.AdjointModel;
       (∀ a : P, @Measurable P (ad →L[ℝ] ad) (borel P) (borel _)
         (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
           ((trivializationAt ad Adj a).symmL ℝ q))) →
       let NSet := fun k => ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
         g μ S.reference.val.val S.nativeAdjoint 0 k;
       let Jt := fun k => ASDDomains.JetSpace μ 0 k;
       let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
       let H0 := Lp Z 2 μ;
       let EndColor := fun e : Bool => Lp Color 2 (physVol e);
       let V := lp (fun _ : ℕ => ℂ) 2;
       ∀ (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)),
         (∀ e u, let xy := WithLp.ofLp (readScalar e u);
           readScalar e ((Complex.I : ℂ) • u) = WithLp.toLp 2 (-xy.2,xy.1)) →
       ∀ (eb : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ),
       ∃ (X : Submodule ℝ (Jt 2)) (Y : Submodule ℝ (Jt 0)),
         (X : Set (Jt 2)) = NSet 2 ∧ (Y : Set (Jt 0)) = NSet 0 ∧
         IsClosed (X : Set (Jt 2)) ∧ IsClosed (Y : Set (Jt 0)) ∧
       ∃ (encX : X ≃ₜ Sob 2) (encY : Y ≃ₜ Sob 0)
         (N0 : X →L[ℝ] Y) (readX : X → Tensor) (readY : Y → Tensor),
         (∀ x, (encX x).val = x.val) ∧ (∀ y, (encY y).val = y.val) ∧
         (∀ x, Phys 2 (encX x) (readX x)) ∧ (∀ y, Phys 0 (encY y) (readY y)) ∧
         (∀ (x y : X) (c : ℝ), readX (x+c•y) = readX x+c•readX y) ∧
         (∀ (x y : Y) (c : ℝ), readY (x+c•y) = readY x+c•readY y) ∧
         (∀ a : Core 2,
           readX (encX.symm (ofCore 2 a)) = (fun p => S.weight p • a.val.val p) ∧
           CovariantSobolev.SmoothTensor ad (readX (encX.symm (ofCore 2 a)))) ∧
         (∀ a : Core 0, readY (encY.symm (ofCore 0 a)) = (fun p => S.weight p • a.val.val p)) ∧
         (∀ a : Core 2, ∃ b : Core 0,
           b.val.val = phiDelta a.val.val ∧ N0 (encX.symm (ofCore 2 a)) = encY.symm (ofCore 0 b)) ∧
         ∀ a : Core 2, readY (N0 (encX.symm (ofCore 2 a))) =
           delta (fun p => S.weight p • a.val.val p)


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
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color EndR
  intro hGeom hFlat hRegular hBorelT region readTime hOpen hRegion hTime hTimeMeas
  intro physVol Input g μ Tensor Sob Core ofCore Phys normalize delta phiDelta
  intro Adj ad hBorelAdj NSet Jt Z H0 EndColor V readScalar hComplex eb freq
  obtain ⟨hWeight,hWeightSmooth,hWeightPos,hLift⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  have hFullLift (s : Completion.Surface disk) :
      ∃ f : Model 4 → ℝ,
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
          f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
        (∀ (k : ℤ) (z : Model 4), z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart →
          f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
        ∀ z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart, 0 < f z := by
    obtain ⟨f,hs,hv,hi,hp,_⟩ := hLift s
    exact ⟨f,hs,hv,hi,hp⟩
  let X : Submodule ℝ (Jt 2) := AdjointCoreSubspace.sobolevSubmodule
    S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint 0 2
  let Y : Submodule ℝ (Jt 0) := AdjointCoreSubspace.sobolevSubmodule
    S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint 0 0
  have hX : (X : Set (Jt 2)) = NSet 2 := AdjointCoreSubspace.sobolevSubmodule_carrier
    S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint 0 2
  have hY : (Y : Set (Jt 0)) = NSet 0 := AdjointCoreSubspace.sobolevSubmodule_carrier
    S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint 0 0
  have hXClosed : IsClosed (X : Set (Jt 2)) := by
    rw [hX]
    exact isClosed_closure
  have hYClosed : IsClosed (Y : Set (Jt 0)) := by
    rw [hY]
    exact isClosed_closure
  let encX : X ≃ₜ Sob 2 := Homeomorph.setCongr hX
  let encY : Y ≃ₜ Sob 0 := Homeomorph.setCongr hY
  have hEncX (x : X) : (encX x).val = x.val := rfl
  have hEncY (y : Y) : (encY y).val = y.val := rfl
  refine ⟨X,Y,hX,hY,hXClosed,hYClosed,?_⟩
  run_tac liftM (recordBoundary "SAME_CLOSED_DOMAINS_AND_ORIGINAL_WEIGHT")
  obtain ⟨N0,hCoreN,_⟩ :=
    OriginalASDNativeReadLoadAndTimeJetFeedTheSameEndEntrance.the_same_completed_native_scalar_has_its_three_bounded_physical_end_reads
      S hGeom hFlat hWeight hBorelT hFullLift region readTime hOpen hRegion hTime hTimeMeas
      hBorelAdj X Y hX hY encX encY hEncX hEncY V readScalar hComplex eb freq
  have hNative (a : Core 2) : ∃ b : Core 0,
      b.val.val = phiDelta a.val.val ∧
        N0 (encX.symm (ofCore 2 a)) = encY.symm (ofCore 0 b) :=
    hCoreN a
  run_tac liftM (recordBoundary "SAME_ACTUAL_REFERENCE_OPERATOR_AND_CORE_GRAPH")
  obtain ⟨_,pRep,_,hLin,_,hPhys,_,hCoreRep⟩ :=
    OriginalASDLinearScalarRepresentativesPreserveEveryActualSmoothCoreValue.the_same_linear_scalar_representative_is_pointwise_exact_on_original_smooth_values
      S hGeom hRegular
  let z (k : ℕ) (a : Sob k) : H0 := ASDDomains.zeroJet
    S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint 0 k a
  let readX (x : X) : Tensor := pRep (x.val.ofLp 0 : H0)
  let readY (y : Y) : Tensor := pRep (y.val.ofLp 0 : H0)
  have hReadX (x : X) : readX x = pRep (z 2 (encX x)) := by
    change pRep (x.val.ofLp 0 : H0) = pRep ((encX x).val.ofLp 0 : H0)
    rw [hEncX]
  have hReadY (y : Y) : readY y = pRep (z 0 (encY y)) := by
    change pRep (y.val.ofLp 0 : H0) = pRep ((encY y).val.ofLp 0 : H0)
    rw [hEncY]
  have hCoreX (a : Core 2) :
      readX (encX.symm (ofCore 2 a)) = fun p => S.weight p • a.val.val p := by
    rw [hReadX,encX.apply_symm_apply]
    exact hCoreRep 2 a
  have hCoreY (a : Core 0) :
      readY (encY.symm (ofCore 0 a)) = fun p => S.weight p • a.val.val p := by
    rw [hReadY,encY.apply_symm_apply]
    exact hCoreRep 0 a
  have hSmoothMul (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) :
      CovariantSobolev.SmoothTensor ad (fun p : P => S.weight p • T p) := by
    intro p i
    let c := extChartAt (𝓡 4) p
    let e := trivializationAt ad Adj p
    let U : Set (Model 4) := c.target ∩ c.symm ⁻¹' e.baseSet
    have hw : ContDiffOn ℝ ∞ (S.weight ∘ c.symm) U :=
      (hWeightSmooth.comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm (I := 𝓡 4) p).mono (fun _ hx => hx.1))).contDiffOn
    refine (hw.smul (hT p i)).congr ?_
    intro w hw
    let q := c.symm w
    let F := e.continuousLinearEquivAt ℝ q hw.2
    let args : Fin 0 → TangentSpace (𝓡 4) q := fun j => chartFrame p w (i j)
    change F (S.weight q • T q args) = S.weight q • F (T q args)
    exact F.map_smul _ _
  refine ⟨encX,encY,N0,readX,readY,hEncX,hEncY,?_,?_,?_,?_,?_,hCoreY,hNative,?_⟩
  · intro x
    rw [hReadX]
    exact hPhys 2 (encX x)
  · intro y
    rw [hReadY]
    exact hPhys 0 (encY y)
  · intro x y c
    exact hLin (x.val.ofLp 0 : H0) (y.val.ofLp 0 : H0) c
  · intro x y c
    exact hLin (x.val.ofLp 0 : H0) (y.val.ofLp 0 : H0) c
  · intro a
    refine ⟨hCoreX a,?_⟩
    rw [hCoreX]
    exact hSmoothMul a.val.val a.val.property.1
  · intro a
    obtain ⟨b,hb,hN⟩ := hNative a
    rw [hN,hCoreY]
    funext p
    have hp := congrFun hb p
    change b.val.val p = (S.weight p)⁻¹ • delta (fun q => S.weight q • a.val.val q) p at hp
    change S.weight p • b.val.val p = _
    rw [hp,smul_smul,mul_inv_cancel₀ (hWeightPos p).1.ne',one_smul]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceOperatorsHaveTheSamePointwisePhysicalCoreAndClosedDomains
