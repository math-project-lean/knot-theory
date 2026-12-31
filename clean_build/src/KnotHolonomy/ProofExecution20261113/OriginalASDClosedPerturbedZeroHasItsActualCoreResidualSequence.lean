import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreReadsItsActualSignedResidualInL2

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDClosedPerturbedZeroHasItsActualCoreResidualSequence

universe u v

open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open _root_.Topology
open scoped Matrix
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def ExpectedWholeB2524 : Prop :=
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
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∀ (Pert : CobordismPerturbations.Data K)
        (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (Pert.family side))
        (x : S.Configuration) (y : CobordismPerturbations.EquationSpace S),
      (x, y) ∈ CobordismPerturbations.NonlinearGraph S Pert V → y.val = 0 →
      ∃ pseq : ℕ → S.Configuration × CobordismPerturbations.EquationSpace S,
        (∀ n, pseq n ∈ CobordismPerturbations.CoreGraph S Pert V) ∧
        Tendsto pseq atTop (𝓝 (x, y)) ∧
        Tendsto (fun n => (pseq n).2.val.ofLp 0) atTop (𝓝 0) ∧
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        (∀ (e : Bool) (A : Set ℝ), MeasurableSet A → A ⊆ timeSet →
          let readProduct := fun p : Cyl e => (p.2.val, p.1)
          let j := fun p : Cyl e => (cyl e p).val
          let fiberCut := (fun p : Cyl e => p.2.val) ⁻¹' A
          let physicalCut := {q : P | q ∈ region e ∧ readTime e q ∈ A}
          let source := (cylVol e).restrict fiberCut
          let target := ((volume : Measure ℝ).restrict A).prod (baseVol e)
          MeasurableEmbedding readProduct ∧ MeasurableEmbedding j ∧
          MeasurableSet physicalCut ∧
          Measure.map readProduct source = target ∧
          Measure.map j source = S.measure.restrict physicalCut ∧
          ∀ (N : Type v) [NormedAddCommGroup N] (p : ℝ≥0∞)
              (f : P → N) (g : ℝ × E e → N),
            (∀ x ∈ fiberCut, g (readProduct x) = f (j x)) →
            (MemLp f p (S.measure.restrict physicalCut) ↔ MemLp g p target) ∧
            eLpNorm f p (S.measure.restrict physicalCut) = eLpNorm g p target) ∧
        let obs := fun (F W : ASDClosedGraph.TwoForm S.bundle) =>
          let H := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (F + W)
          (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2)
            ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
              (H q).toContinuousMultilinearMap :
            P → CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0)
        ∃ (ac : ℕ → CobordismPerturbations.ConnectionCore S)
          (bc : ℕ → CobordismPerturbations.EquationCore S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (R : ∀ n, CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S (ac n))),
          (∀ n,
            (pseq n).1.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 (S.order-1) (ac n) ∧
            (pseq n).2.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 2 (S.order-2) (bc n) ∧
            ASDClosedGraph.CurvatureRepresents S.bundle (CobordismPerturbations.coreConnection S (ac n)) (F n) ∧
            CobordismPerturbations.LiftRepresents S Pert V (CobordismPerturbations.coreConnection S (ac n)) (R n) (W n) ∧
            (∀ q, (bc n).val.val q =
              (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (F n + W n) q).toContinuousMultilinearMap) ∧
            ∃ h : MemLp (obs (F n) (W n)) 2 S.measure,
              h.toLp (obs (F n) (W n)) = (pseq n).2.val.ofLp 0 ∧
              ∀ e, eLpNorm (fun z : Cyl e => obs (F n) (W n) (cyl e z).val) 2 (cylVol e) ≤
                ENNReal.ofReal ‖(pseq n).2.val.ofLp 0‖) ∧
          ∀ e, Tendsto (fun n => eLpNorm (fun z : Cyl e => obs (F n) (W n) (cyl e z).val) 2 (cylVol e))
            atTop (𝓝 0)

set_option linter.style.haveILetI false in
theorem the_same_original_closed_perturbed_zero_has_its_actual_core_residual_sequence :
    ExpectedWholeB2524.{u, v} := by
  classical
  unfold ExpectedWholeB2524
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap
    hGeom region readTime hOpen hRegion hReadTime Pert V x y hGraph hZero
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  have hClosure : (x, y) ∈ closure (CobordismPerturbations.CoreGraph S Pert V) := hGraph
  obtain ⟨pseq, hCoreSeq, hSeq⟩ := mem_closure_iff_seq_limit.mp hClosure
  let Array := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
  let proj : ASDDomains.JetSpace S.measure 2 (S.order-2) →L[ℝ] Lp Array 2 S.measure :=
    PiLp.proj 2 _ (0 : Fin ((S.order-2)+1))
  let readEq (w : CobordismPerturbations.EquationSpace S) : Lp Array 2 S.measure :=
    w.val.ofLp 0
  have hRead : Continuous readEq := proj.continuous.comp continuous_subtype_val
  have hReadZero : readEq y = 0 := by
    change proj y.val = 0
    rw [hZero, map_zero]
  have hJets : Tendsto (fun n => (pseq n).2.val.ofLp 0) atTop (𝓝 0) := by
    change Tendsto (fun n => readEq (pseq n).2) atTop (𝓝 0)
    rw [← hReadZero]
    exact ((hRead.comp continuous_snd).tendsto (x, y)).comp hSeq

  have hDonor (n : ℕ) :=
    KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreReadsItsActualSignedResidualInL2.the_same_original_perturbed_core_reads_its_actual_signed_residual_in_L2.{u, v}
      S hGeom region readTime hOpen hRegion hReadTime Pert V (pseq n).1 (pseq n).2 (hCoreSeq n)
  obtain ⟨cyl, hCyl, hTime, hMap, hCut, _⟩ := hDonor 0
  refine ⟨pseq, hCoreSeq, hSeq, hJets, cyl, hCyl, hTime, hMap, hCut, ?_⟩
  intro obs
  have hEach (n : ℕ) :
      ∃ (ac : CobordismPerturbations.ConnectionCore S)
        (bc : CobordismPerturbations.EquationCore S)
        (F W : ASDClosedGraph.TwoForm S.bundle)
        (R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S ac)),
        (pseq n).1.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 (S.order-1) ac ∧
        (pseq n).2.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 (S.order-2) bc ∧
        ASDClosedGraph.CurvatureRepresents S.bundle (CobordismPerturbations.coreConnection S ac) F ∧
        CobordismPerturbations.LiftRepresents S Pert V (CobordismPerturbations.coreConnection S ac) R W ∧
        (∀ q, bc.val.val q =
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (F + W) q).toContinuousMultilinearMap) ∧
        ∃ h : MemLp (obs F W) 2 S.measure,
          h.toLp (obs F W) = (pseq n).2.val.ofLp 0 ∧
          ∀ e, eLpNorm (fun z : Cyl e => obs F W (cyl e z).val) 2 (cylVol e) ≤
            ENNReal.ofReal ‖(pseq n).2.val.ofLp 0‖ := by
    obtain ⟨cylN, hCylN, _, _, _, _, _, hFrameData⟩ := hDonor n
    obtain ⟨_, _, _, _, _, _, _, ac, bc, F, W, R, hx, hy, hCurv, hLift, hCombined, hResidual⟩ :=
      hFrameData
    obtain ⟨hMem, hToLp, hNorm, _⟩ := hResidual
    refine ⟨ac, bc, F, W, R, hx, hy, hCurv, hLift, hCombined, hMem, hToLp, ?_⟩
    intro e
    have hSamePoint (z : Cyl e) : cylN e z = cyl e z :=
      Subtype.ext (Subtype.ext ((hCylN e z).trans (hCyl e z).symm))
    calc
      eLpNorm (fun z : Cyl e => obs F W (cyl e z).val) 2 (cylVol e) =
          eLpNorm (obs F W) 2 (S.measure.restrict (region e)) := by
        have hPull :
            (fun z : Cyl e => obs F W (cylN e z).val) =
              (fun z : Cyl e => obs F W (cyl e z).val) := by
          funext z
          exact congrArg (fun q : region e => obs F W q.val) (hSamePoint z)
        rw [← hPull]
        exact (hNorm e).2.1
      _ ≤ ENNReal.ofReal ‖(pseq n).2.val.ofLp 0‖ := (hNorm e).2.2
  choose ac bc F W R hRows using hEach
  refine ⟨ac, bc, F, W, R, hRows, ?_⟩
  intro e
  have hUpper : Tendsto (fun n => ENNReal.ofReal ‖(pseq n).2.val.ofLp 0‖) atTop (𝓝 0) := by
    simpa only [norm_zero, ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal hJets.norm)
  have hBound (n : ℕ) :
      eLpNorm (fun z : Cyl e => obs (F n) (W n) (cyl e z).val) 2 (cylVol e) ≤
        ENNReal.ofReal ‖(pseq n).2.val.ofLp 0‖ := by
    obtain ⟨_, _, _, _, _, _, _, hSide⟩ := hRows n
    exact hSide e
  exact tendsto_const_nhds.squeeze hUpper (fun _ => bot_le) hBound

end KnotHolonomy.ProofExecution20261113.OriginalASDClosedPerturbedZeroHasItsActualCoreResidualSequence
