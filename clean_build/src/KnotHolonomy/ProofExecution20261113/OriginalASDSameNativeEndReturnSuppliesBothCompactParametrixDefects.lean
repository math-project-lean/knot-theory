import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAndEndSlotsAssembleTheSameNativeParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarOperatorIsDeterminedByTheSamePhysicalGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndEntranceHasItsExactBufferedNormalGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReadLoadAndTimeJetFeedTheSameEndEntrance
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDExactEndParametricesActOnTheirSameClosedTailGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeEndReturnSuppliesBothCompactParametrixDefects

universe u v

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1342:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1b724bd2752b_B1342_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  S.GeometryConditions →
  ∀ reducible : Bool → Prop, S.EndWeightConditions reducible →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
    ∀ (N0 : X →L[ℝ] Y),
      (∀ a : Core 2, ∃ b : Core 0,
        b.val.val = (fun p => (S.weight p)⁻¹ • scalarNativeDeltaCore E J g Aref Dref
          (fun q => S.weight q • a.val.val q) p) ∧
        ∀ x : X, x.val = coreJet 2 a → (N0 x).val = coreJet 0 b) →
   let M := Completion.Ambient disk;
   let μp := (μ : Measure P);
   let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
   let H0 := Lp Z 2 μp;
   let Color := SU2HilbertTrace.HilbertSU2;
   let dt := (volume : Measure ℝ);
   let TailSet := Ioi (1 : ℝ);
   ∀ (e : Bool) (region : Set P) (readTime : P → ℝ) (endWeight : Bool → M → ℝ),
     IsOpen region →
     (∀ q : P, q ∈ region ↔ ∃ (p : UnitS3 × Completion.PositiveTime)
       (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)),
       1 < p.2.val ∧ ASDGeometry.endPoint G e p hp = q) →
     let C := fun q : P => endWeight e q.val;
     let χ := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
     (∀ q : P, q ∈ region → C q = χ (readTime q)) →
     (∀ q : P, q ∉ region → C q = 0) →
     let Aend := Lp Color 2 (Measure.comap (Subtype.val : region → P) μp);
     let ColorPair := WithLp 2 (Aend × Aend);
     ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
       letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
       let L := Lp V 2 dt;
       let Tail := Lp V 2 (dt.restrict TailSet);
       ∀ (Read : H0 →L[ℝ] Aend) (Extend : Aend →ₗᵢ[ℝ] H0)
         (Local : Fin 2 → L →L[ℝ] Aend) (U : ColorPair ≃ₗᵢ[ℝ] Tail)
         (ZeroExt : Tail →ₗᵢ[ℂ] L) (Enter : H0 →L[ℝ] L),
         (∀ h : H0, Enter h = ZeroExt (U (WithLp.toLp 2 (Read h,0)))) →
       ∀ (E0 : Y ≃ₗᵢ[ℝ] H0), (∀ y : Y, E0 y = y.val.ofLp 0) →
       let Value := Extend.toContinuousLinearMap.comp (Local 0);
       ∀ (T0 Tt Bop Ip CutGraph TimeCut D1 D2 : L →L[ℝ] L) (κ : ℝ),
         let K := (2 : ℝ) • D1.comp Tt + (D2 + (2 * κ) • D1).comp T0;
         (∀ f : L, (fun t : ℝ => TimeCut f t) =ᵐ[dt] fun t => (χ t : ℂ) • f t) →
         (∀ f : L, (fun t : ℝ => D1 f t) =ᵐ[dt] fun t => ((deriv χ t : ℝ) : ℂ) • f t) →
         (∀ f : L, (fun t : ℝ => D2 f t) =ᵐ[dt]
           fun t => ((deriv (deriv χ) t : ℝ) : ℂ) • f t) →
         Ip.comp Bop = ContinuousLinearMap.id ℝ L →
         Bop.comp Ip = ContinuousLinearMap.id ℝ L →
         T0.comp CutGraph = TimeCut.comp T0 →
         Bop.comp CutGraph = TimeCut.comp Bop - K →
         IsCompactOperator (D1.comp Tt) →
         IsCompactOperator (D1.comp T0) →
         IsCompactOperator (D2.comp T0) →
         (∀ f : L, (fun q : P => Value (TimeCut f) q) =ᵐ[μp] fun q => C q • Value f q) →
         (∀ h : H0, (fun q : P => Value (Enter h) q) =ᵐ[μp] region.indicator (fun q => h q)) →
       ∀ (R : L →L[ℝ] X) (EntranceGraph : X →L[ℝ] L),
         (∀ f : L, (fun q : P => (R f).val.ofLp 0 q) =ᵐ[μp] fun q => C q • Value (T0 f) q) →
         (∀ f : L, E0 (N0 (R f)) = Value (Bop (CutGraph f))) →
         (∀ x : X, TimeCut (T0 (EntranceGraph x)) = TimeCut (Enter (x.val.ofLp 0))) →
         (∀ x : X, TimeCut (Bop (EntranceGraph x)) = TimeCut (Enter (E0 (N0 x)))) →
       ∀ (EndX : X →L[ℝ] X) (EndY : Y →L[ℝ] Y),
         (∀ (a : Core 2) (x : X), x.val = coreJet 2 a →
           ∃ b : Core 2,
             b.val.val = (fun q : P => (C q)^2 • a.val.val q) ∧
             (EndX x).val = coreJet 2 b) →
         (∀ (a : Core 0) (y : Y), y.val = coreJet 0 a →
           ∃ b : Core 0,
             b.val.val = (fun q : P => (C q)^2 • a.val.val q) ∧
             (EndY y).val = coreJet 0 b) →
         let JY := Enter.comp E0.toLinearIsometry.toContinuousLinearMap;
         let Yval := E0.symm.toLinearIsometry.toContinuousLinearMap.comp Value;
         ∃ (Bend : Y →L[ℝ] X) (DX : X →L[ℝ] X) (DY : Y →L[ℝ] Y),
           Bend = R.comp (Ip.comp (TimeCut.comp JY)) ∧
           DX = -(R.comp (Ip.comp (K.comp EntranceGraph))) ∧
           DY = Yval.comp (K.comp (Ip.comp (TimeCut.comp JY))) ∧
           EndX - Bend.comp N0 = DX ∧ EndY - N0.comp Bend = DY ∧
           IsCompactOperator DX ∧ IsCompactOperator DY


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem dense_submodule_inclusion
    {A X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (core : A → X)
    (hY : (Y : Set X) = closure (range core)) :
    DenseRange (fun a => (⟨core a, by change core a ∈ (Y : Set X); rw [hY]; exact subset_closure (mem_range_self a)⟩ : Y)) := by
  let i : A → Y := fun a => ⟨core a, by change core a ∈ (Y : Set X); rw [hY]; exact subset_closure (mem_range_self a)⟩
  intro y
  change y ∈ closure (range i)
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change (y : X) ∈ closure (Subtype.val '' range i)
  rw [← range_comp]
  change (y : X) ∈ closure (range core)
  rw [← hY]
  exact y.property

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_end_inverse_with_its_native_square_has_the_exact_two_compact_defects : literalOriginalJudgment.{u,v} := by
  classical
  intro K disk ν omega S G P V M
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
  intro E J g Aref Dref ad hGeom reducible hWeights Adj Tan AdjMap TanMap adjPreferred tanFixed hAdj hTan
    μ Core Native Jet coreJet X Y hX hY N0 hNativeOp
  intro Mend μp Z H0 Color dt TailSet e region readTime endWeight hOpen hRegion C χ hCutOn hCutOff
    WColor ColorPair W _ _ _ L Tail Read Extend Local U ZeroExt Enter hEnter
  intro E0 hE0 Value T0 Tt Bop Ip CutGraph TimeCut D1 D2 κ Kerror
    hTimeCut hD1 hD2 hIpBop hBopIp hT0Cut hBopCut hCompactDt hCompact0 hCompact2 hValueTime hValueEnter
  intro R EntranceGraph hRValue hRLoad hEntranceValue hEntranceLoad EndX EndY hXSquare hYSquare JY Yval
  let zeroX : X →L[ℝ] H0 := (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin 3)).comp X.subtypeL
  let MulSq : H0 →L[ℝ] H0 := Value.comp (TimeCut.comp (TimeCut.comp Enter))
  have hMulSq (a : H0) :
      (fun q : P => MulSq a q) =ᵐ[μp] fun q => (C q)^2 • a q := by
    filter_upwards [hValueTime (TimeCut (Enter a)),hValueTime (Enter a),hValueEnter a] with q h₂ h₁ h₀
    change MulSq a q = C q • Value (TimeCut (Enter a)) q at h₂
    rw [h₂,h₁,h₀,smul_smul,← pow_two]
    by_cases hq : q ∈ region
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq,hCutOff q hq]
      simp
  run_tac liftM (recordBoundary "SAME_BOUNDED_ZERO_SLOT_SQUARE_MULTIPLIER")
  let coreZero := fun a : ASDAdjoint.CovariantTensor E 0 =>
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a 0
  have hCoreZero (k : ℕ) (a : Core k) :
      (fun q : P => (coreJet k a).ofLp 0 q) =ᵐ[μp] coreZero a.val.val := by
    have hm : MemLp (coreZero a.val.val) 2 μp := a.val.property.2 (0 : Fin (k + 1))
    exact hm.coeFn_toLp
  have hCoreProduct (k : ℕ) (a b : Core k)
      (hb : b.val.val = fun q : P => (C q)^2 • a.val.val q) (q : P) :
      coreZero b.val.val q = (C q)^2 • coreZero a.val.val q := by
    apply PiLp.ext
    intro i
    simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,coreZero,
      CovariantSobolev.weightedJet,WithLp.ofLp_toLp,one_mul,CovariantSobolev.jetAt,
      CovariantSobolev.iteratedCovariantJet]
    rw [congrFun hb q]
    simp only [one_mul,ContinuousMultilinearMap.smul_apply,CovariantSobolev.metricFiberCoefficient,
      map_smul,Finsupp.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have hCoreSquare (k : ℕ) (a b : Core k) (hb : b.val.val = fun q : P => (C q)^2 • a.val.val q) :
      (fun q : P => (coreJet k b).ofLp 0 q) =ᵐ[μp] fun q => (C q)^2 • (coreJet k a).ofLp 0 q := by
    filter_upwards [hCoreZero k b,hCoreZero k a] with q hqB hqA
    rw [hqB,hqA]
    exact hCoreProduct k a b hb q
  let iX : Core 2 → X := fun a => ⟨coreJet 2 a,by
    change coreJet 2 a ∈ (X : Set (Jet 2))
    rw [hX]
    exact subset_closure (mem_range_self a)⟩
  let iY : Core 0 → Y := fun a => ⟨coreJet 0 a,by
    change coreJet 0 a ∈ (Y : Set (Jet 0))
    rw [hY]
    exact subset_closure (mem_range_self a)⟩
  have hdX : DenseRange iX := dense_submodule_inclusion X (coreJet 2) hX
  have hdY : DenseRange iY := dense_submodule_inclusion Y (coreJet 0) hY
  have hXzero (x : X) : zeroX (EndX x) = MulSq (zeroX x) := by
    have he : (fun x => zeroX (EndX x)) = (fun x => MulSq (zeroX x)) := by
      apply Continuous.ext_on hdX (zeroX.continuous.comp EndX.continuous)
        (MulSq.continuous.comp zeroX.continuous)
      rintro _ ⟨a,rfl⟩
      obtain ⟨b,hb,hEnd⟩ := hXSquare a (iX a) rfl
      apply Lp.ext
      change (fun q : P => (EndX (iX a)).val.ofLp 0 q) =ᵐ[μp] fun q => MulSq (zeroX (iX a)) q
      rw [hEnd]
      exact (hCoreSquare 2 a b hb).trans (hMulSq (zeroX (iX a))).symm
    exact congrFun he x
  have hYzero (y : Y) : E0 (EndY y) = MulSq (E0 y) := by
    have he : (fun y => E0 (EndY y)) = (fun y => MulSq (E0 y)) := by
      apply Continuous.ext_on hdY (E0.continuous.comp EndY.continuous)
        (MulSq.continuous.comp E0.continuous)
      rintro _ ⟨a,rfl⟩
      obtain ⟨b,hb,hEnd⟩ := hYSquare a (iY a) rfl
      change E0 (EndY (iY a)) = MulSq (E0 (iY a))
      rw [hE0 (EndY (iY a)),hE0 (iY a),hEnd]
      exact Lp.ext ((hCoreSquare 0 a b hb).trans (hMulSq ((iY a).val.ofLp 0)).symm)
    exact congrFun he y
  have hAllJets := (OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree
    S hGeom 2 X hX).1
  have hInject : Function.Injective zeroX := by
    intro a b hab
    have hZero : (fun p : P => a.val.ofLp 0 p) =ᵐ[μp.restrict univ] fun p => b.val.ofLp 0 p := by
      change (fun p : P => zeroX a p) =ᵐ[μp.restrict univ] fun p => zeroX b p
      rw [hab]
    apply Subtype.ext
    apply PiLp.ext
    intro j
    apply Lp.ext
    simpa only [Measure.restrict_univ] using hAllJets univ isOpen_univ a b hZero j
  run_tac liftM (recordBoundary "DENSE_ORIGINAL_CORE_SQUARES_AND_FULL_NATIVE_ZERO_INJECTIVITY")
  have hInvLeft (z : L) : Ip (Bop z) = z :=
    congrArg (fun f : L →L[ℝ] L => f z) hIpBop
  have hInvRight (z : L) : Bop (Ip z) = z :=
    congrArg (fun f : L →L[ℝ] L => f z) hBopIp
  have hCommValue (z : L) : T0 (CutGraph z) = TimeCut (T0 z) :=
    congrArg (fun f : L →L[ℝ] L => f z) hT0Cut
  have hCommLoad (z : L) : Bop (CutGraph z) = TimeCut (Bop z) - Kerror z :=
    congrArg (fun f : L →L[ℝ] L => f z) hBopCut
  have hMove (z : L) : Ip (TimeCut (Bop z)) = CutGraph z + Ip (Kerror z) := by
    have he : TimeCut (Bop z) = Bop (CutGraph z) + Kerror z := by
      rw [hCommLoad,sub_add_cancel]
    rw [he,map_add,hInvLeft]
  have hRestoredSquare (x : X) : R (CutGraph (EntranceGraph x)) = EndX x := by
    apply hInject
    rw [hXzero]
    apply Lp.ext
    have he := hRValue (CutGraph (EntranceGraph x))
    rw [hCommValue,hEntranceValue x] at he
    exact he.trans (hValueTime (TimeCut (Enter (zeroX x)))).symm
  let Bend : Y →L[ℝ] X := R.comp (Ip.comp (TimeCut.comp JY))
  let DX : X →L[ℝ] X := -(R.comp (Ip.comp (Kerror.comp EntranceGraph)))
  let DY : Y →L[ℝ] Y := Yval.comp (Kerror.comp (Ip.comp (TimeCut.comp JY)))
  have hLeft : EndX - Bend.comp N0 = DX := by
    apply ContinuousLinearMap.ext
    intro x
    change EndX x - R (Ip (TimeCut (Enter (E0 (N0 x))))) = -(R (Ip (Kerror (EntranceGraph x))))
    rw [← hEntranceLoad x,hMove,map_add,hRestoredSquare]
    abel
  have hRight : EndY - N0.comp Bend = DY := by
    apply ContinuousLinearMap.ext
    intro y
    apply E0.injective
    change E0 (EndY y - N0 (R (Ip (TimeCut (Enter (E0 y)))))) =
      E0 (E0.symm (Value (Kerror (Ip (TimeCut (Enter (E0 y)))))))
    rw [map_sub,hYzero,hRLoad,hCommLoad,hInvRight,map_sub,E0.apply_symm_apply]
    change Value (TimeCut (TimeCut (Enter (E0 y)))) -
      (Value (TimeCut (TimeCut (Enter (E0 y)))) - Value (Kerror (Ip (TimeCut (Enter (E0 y)))))) =
      Value (Kerror (Ip (TimeCut (Enter (E0 y)))))
    abel
  run_tac liftM (recordBoundary "EXACT_LEFT_NEGATIVE_AND_RIGHT_POSITIVE_END_DEFECTS")
  have hExpand : Kerror = (2 : ℝ) • D1.comp Tt + (D2.comp T0 + (2 * κ) • D1.comp T0) := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hCompactK : IsCompactOperator Kerror := by
    rw [hExpand]
    exact (hCompactDt.smul (2 : ℝ)).add (hCompact2.add (hCompact0.smul (2 * κ)))
  have hCompactX : IsCompactOperator DX :=
    ((((hCompactK.comp_clm EntranceGraph).clm_comp Ip).clm_comp R).neg)
  have hCompactY : IsCompactOperator DY :=
    (hCompactK.comp_clm (Ip.comp (TimeCut.comp JY))).clm_comp Yval
  exact ⟨Bend,DX,DY,rfl,rfl,rfl,hLeft,hRight,hCompactX,hCompactY⟩


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_end_inverse_with_its_native_square_has_the_exact_two_compact_defects

end KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeEndReturnSuppliesBothCompactParametrixDefects
