import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductHasItsActualContinuousSignedTangentSections
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualResidualReadsItsActualSignedRows
import KnotHolonomy.ProofExecution20261113.LiteralJetReadout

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreReadsItsActualSignedResidualInL2

universe u v

open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open _root_.Topology
open scoped Matrix
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def ExpectedWholeB2522 : Prop :=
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
      (x,y) ∈ CobordismPerturbations.CoreGraph S Pert V →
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
        (∀ (e : Bool) (a b : ℝ), 1 < a → a ≤ b →
          S.measure {q | q ∈ region e ∧ readTime e q ∈ Set.Icc a b} =
            (baseVol e) Set.univ * (volume : Measure ℝ) (Set.Icc a b)) ∧
        (∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (e : Bool) (n : ℕ),
          S.measure {q | q ∈ region e ∧
            readTime e q ∈ Set.Icc (3+(n : ℝ)) (4+(n : ℝ))} ≤ M) ∧

        let parameter : (e : Bool) → Cyl e → UnitS3 × Completion.PositiveTime := fun e z =>
          (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)
        ∃ (offAxis : ∀ (e : Bool) (z : Cyl e),
            endMap e (parameter e z) ∉ Set.range (Completion.surfaceMap disk))
          (frame : ∀ (e : Bool) (q : region e), Fin 4 → TangentSpace (𝓡 4) q.val),
          (∀ e z, ASDGeometry.endPoint G e (parameter e z) (offAxis e z) = (cyl e z).val) ∧
          (∀ (e : Bool) (z : Cyl e) (i : Fin 4),
            let p := parameter e z
            let hp := offAxis e z
            let Kb := ASDGeometry.endKnot (K := K) e
            let b := ASDGeometry.endBoundaryPoint G e p hp
            let spatial := fun j : Fin 3 =>
              mfderiv (𝓡 3) (𝓡 3) (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
                (patchedConeFrame Kb (ν : ℝ) 1 b j)
            let input : Fin 4 → TangentSpace Completion.ambientEndModel p :=
              Fin.cons (0, ASDGeometry.endTimeSign e) (fun j => (spatial j, 0))
            HEq (frame e (cyl e z) i) (ASDGeometry.endVector G e p hp (input i))) ∧
          (∀ e i, Continuous (fun q : region e =>
            (⟨q.val, frame e q i⟩ : TangentBundle (𝓡 4) P))) ∧
          (∀ e (q : region e) i j, S.metricData.metric.tensor q.val (frame e q i) (frame e q j) =
            if i = j then 1 else 0) ∧
          (∀ e (q : region e), 0 < ASDGeometry.orientationForm G q.val (frame e q)) ∧
          ∃ (ac : CobordismPerturbations.ConnectionCore S) (bc : CobordismPerturbations.EquationCore S)
            (F W : ASDClosedGraph.TwoForm S.bundle)
            (R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S ac)),
          x.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 (S.order-1) ac ∧
          y.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 2 (S.order-2) bc ∧
          ASDClosedGraph.CurvatureRepresents S.bundle (CobordismPerturbations.coreConnection S ac) F ∧
          CobordismPerturbations.LiftRepresents S Pert V (CobordismPerturbations.coreConnection S ac) R W ∧
          (∀ q, bc.val.val q =
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (F+W) q).toContinuousMultilinearMap) ∧
          let H := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (F + W)
          let obs : P → CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0 :=
            fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2)
              ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
                (H q).toContinuousMultilinearMap
          ∃ h : MemLp obs 2 S.measure,
            h.toLp obs = y.val.ofLp 0 ∧
            (∀ e, MemLp (fun z : Cyl e => obs (cyl e z).val) 2 (cylVol e) ∧
              eLpNorm (fun z : Cyl e => obs (cyl e z).val) 2 (cylVol e) =
                eLpNorm obs 2 (S.measure.restrict (region e)) ∧
              eLpNorm obs 2 (S.measure.restrict (region e)) ≤ ENNReal.ofReal ‖y.val.ofLp 0‖) ∧
          (∀ (side : Bool) (z : Cyl side),
            let p := parameter side z
            let hp := offAxis side z
            let ht : 1 < p.2.val := z.2.property
            let Kb := ASDGeometry.endKnot (K := K) side
            let b := ASDGeometry.endBoundaryPoint G side p hp
            let q := (cyl side z).val
            let time := frame side (cyl side z) 0
            let spatial := fun j : Fin 3 => frame side (cyl side z) j.succ
            let read := fun (H : ASDClosedGraph.TwoForm S.bundle)
              (v w : TangentSpace (𝓡 4) q) (f : S.bundle.Fiber q) =>
              ASDReference.endCoefficient S.bundle side q (ASDAdjoint.AdjointFiber.toEnd _ (H q ![v,w]) f)
            let action := fun (M : Matrix (Fin 2) (Fin 2) ℂ) (f : S.bundle.Fiber q) =>
              WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * ASDReference.endCoefficient S.bundle side q f j)
            (∀ j f, read F time (spatial j) f +
              (read F (spatial (coneHodgeFirst j)) (spatial (coneHodgeSecond j)) f +
                action (Pert.normalizedGradient ν V side p.2.val (R.connection side p.2 ht) b
                  (patchedConeFrame Kb (ν : ℝ) 1 b j)) f) =
              (2 : ℝ) • read H time (spatial j) f) ∧
            (Pert.CutoffConditions → 3 ≤ p.2.val →
              ∀ j f, read F time (spatial j) f +
                (read F (spatial (coneHodgeFirst j)) (spatial (coneHodgeSecond j)) f +
                  action ((2 * Real.pi ^ 2) •
                    ((V side).gradient (Pert.fixed side) (R.connection side p.2 ht)).val b
                      (patchedConeFrame Kb (ν : ℝ) 1 b j)) f) =
                (2 : ℝ) • read H time (spatial j) f))

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout

set_option linter.style.haveILetI false in
theorem the_same_original_perturbed_core_reads_its_actual_signed_residual_in_L2 :
    ExpectedWholeB2522.{u, v} := by
  unfold ExpectedWholeB2522
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap
    hGeom region readTime hOpen hRegion hReadTime Pert V x y hCore
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  obtain ⟨cyl, hCyl, hTime, hMap, hCut, hSlabs, hUniform, hFrameData⟩ :=
    OriginalASDEndProductHasItsActualContinuousSignedTangentSections.the_same_original_end_product_has_its_actual_continuous_signed_tangent_sections.{u, v}
      S hGeom region readTime hOpen hRegion hReadTime
  refine ⟨cyl, hCyl, hTime, hMap, hCut, hSlabs, hUniform, ?_⟩
  intro parameter
  obtain ⟨offAxis, frame, hPoint, hAxes, hContinuous, hGram, hOriented⟩ := hFrameData
  obtain ⟨ac, bc, F, W, R, hx, hy, hCurvature, hLift, hCombined⟩ := hCore
  let g := S.metricData.metric
  let D := S.nativeAdjoint.val
  let ad := ASDAdjoint.AdjointModel
  let j0 : Fin (S.order - 2 + 1) := 0
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
  let weighted : P → Z :=
    CovariantSobolev.weightedJet ad g D ASDDomains.coefficientBasis (fun _ => 1) bc.val.val 0
  let H := ASDClosedGraph.selfDualPart S.bundle g (F + W)
  let obs : P → Z := fun q =>
    originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2)
      ad g q ASDDomains.coefficientBasis (H q).toContinuousMultilinearMap
  have hRead (q : P) : weighted q = obs q := by
    have hJet :
        CovariantSobolev.jetAt ad g D bc.val.val 0 q =
          fun a => (H q).toContinuousMultilinearMap a := by
      funext a
      simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self]
      exact congrFun (congrArg DFunLike.coe (hCombined q)) a
    have hLiteral :=
      LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
        ad g D ASDDomains.coefficientBasis (fun _ => 1) bc.val.val 0 q
        (H q).toContinuousMultilinearMap hJet
    change weighted q = (1 : ℝ) • obs q at hLiteral
    simpa only [one_smul] using hLiteral
  have hWeighted : MemLp weighted 2 S.measure := bc.val.property.2 j0
  have hReadAE : weighted =ᵐ[S.measure] obs := Filter.Eventually.of_forall hRead
  have hObs : MemLp obs 2 S.measure := hWeighted.ae_eq hReadAE
  have hSlot : hObs.toLp obs = y.val.ofLp j0 := by
    calc
      hObs.toLp obs = hWeighted.toLp weighted := hObs.toLp_congr hWeighted hReadAE.symm
      _ = y.val.ofLp j0 := congrArg
        (fun z : ASDDomains.JetSpace S.measure 2 (S.order - 2) => z.ofLp j0) hy.symm
  have hObsNorm : eLpNorm obs 2 S.measure = ENNReal.ofReal ‖y.val.ofLp j0‖ := by
    rw [← hSlot, Lp.norm_toLp, ENNReal.ofReal_toReal hObs.eLpNorm_ne_top]
  refine ⟨offAxis, frame, hPoint, hAxes, hContinuous, hGram, hOriented,
    ac, bc, F, W, R, hx, hy, hCurvature, hLift, hCombined, hObs, hSlot, ?_, ?_⟩
  · intro side
    let physicalPoint := fun z : Cyl side => (cyl side z).val
    have hEmbedding : MeasurableEmbedding physicalPoint :=
      (hCut side timeSet isOpen_Ioi.measurableSet Subset.rfl).2.1
    have hPreserving :
        MeasurePreserving physicalPoint (cylVol side) (S.measure.restrict (region side)) :=
      ⟨hEmbedding.measurable, hMap side⟩
    have hRestricted := hObs.mono_measure (Measure.restrict_le_self (s := region side))
    refine ⟨hRestricted.comp_measurePreserving hPreserving,
      eLpNorm_comp_measurePreserving hRestricted.aestronglyMeasurable hPreserving, ?_⟩
    exact (eLpNorm_mono_measure obs Measure.restrict_le_self).trans_eq hObsNorm
  intro side z
  let physicalPoint := (cyl side z).val
  let p := parameter side z
  let hp := offAxis side z
  let ht : 1 < p.2.val := z.2.property
  let Kb := ASDGeometry.endKnot (K := K) side
  let b := ASDGeometry.endBoundaryPoint G side p hp
  let cone := patchedConeFrame Kb (ν : ℝ) 1 b
  let input : Fin 4 → TangentSpace Completion.ambientEndModel p :=
    Fin.cons (0, ASDGeometry.endTimeSign side) (fun j =>
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
        (cone j), 0))
  let qEnd := ASDGeometry.endPoint G side p hp
  let axis : Fin 4 → TangentSpace (𝓡 4) qEnd :=
    fun i => ASDGeometry.endVector G side p hp (input i)
  have hPointEq : qEnd = physicalPoint := hPoint side z
  obtain ⟨_, _, hRows, hTail⟩ :=
    OriginalASDPerturbedEndSelfDualResidualReadsItsActualSignedRows.the_original_perturbed_end_self_dual_residual_reads_its_actual_signed_rows.{u}
      S Pert V hGeom (CobordismPerturbations.coreConnection S ac) R F W hLift side p ht hp
  let Rows (q : P) (f : Fin 4 → TangentSpace (𝓡 4) q) : Prop :=
    let read := fun (T : ASDClosedGraph.TwoForm S.bundle)
      (a b : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q) =>
      ASDReference.endCoefficient S.bundle side q (ASDAdjoint.AdjointFiber.toEnd _ (T q ![a,b]) s)
    let action := fun (M : Matrix (Fin 2) (Fin 2) ℂ) (s : S.bundle.Fiber q) =>
      WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * ASDReference.endCoefficient S.bundle side q s j)
    (∀ j s, read F (f 0) (f j.succ) s +
      (read F (f (coneHodgeFirst j).succ) (f (coneHodgeSecond j).succ) s +
        action (Pert.normalizedGradient ν V side p.2.val (R.connection side p.2 ht) b (cone j)) s) =
      (2 : ℝ) • read H (f 0) (f j.succ) s) ∧
    (Pert.CutoffConditions → 3 ≤ p.2.val → ∀ j s, read F (f 0) (f j.succ) s +
      (read F (f (coneHodgeFirst j).succ) (f (coneHodgeSecond j).succ) s +
        action ((2 * Real.pi ^ 2) •
          ((V side).gradient (Pert.fixed side) (R.connection side p.2 ht)).val b (cone j)) s) =
      (2 : ℝ) • read H (f 0) (f j.succ) s)
  have hEndRows : Rows qEnd axis := ⟨hRows, hTail⟩
  have hTransport {q q' : P} (hq : q = q')
      {f : Fin 4 → TangentSpace (𝓡 4) q} {f' : Fin 4 → TangentSpace (𝓡 4) q'}
      (hf : ∀ i, HEq (f' i) (f i)) (hr : Rows q f) : Rows q' f' := by
    subst q'
    have hEq : f' = f := funext (fun i => eq_of_heq (hf i))
    rw [hEq]
    exact hr
  change Rows physicalPoint (frame side (cyl side z))
  exact hTransport hPointEq (hAxes side z) hEndRows

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreReadsItsActualSignedResidualInL2
