import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndProductHasItsActualContinuousSignedTangentSections

universe u v

open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open _root_.Topology
open scoped Matrix

def ExpectedWholeB2514 : Prop :=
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
          (∀ e (q : region e), 0 < ASDGeometry.orientationForm G q.val (frame e q))

private abbrev EndParameter := UnitS3 × Completion.PositiveTime

/-- The inherited real charts on positive time give the literal constant time vector. -/
private theorem continuous_positiveTime_constant_tangent (a : ℝ) :
    Continuous (fun t : Completion.PositiveTime => (⟨t,a⟩ : TangentBundle 𝓘(ℝ,ℝ) Completion.PositiveTime)) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine (FiberBundle.continuousAt_totalSpace ℝ _).2 ⟨continuousAt_id, ?_⟩
  have hCoord (t : Completion.PositiveTime) :
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ,ℝ)) x)
        (⟨t,a⟩ : TangentBundle 𝓘(ℝ,ℝ) Completion.PositiveTime)).2 = a := by
    change (tangentBundleCore 𝓘(ℝ,ℝ) Completion.PositiveTime).coordChange
      (achart ℝ t) (achart ℝ x) t a = a
    have hChart : (extChartAt 𝓘(ℝ,ℝ) x ∘ (extChartAt 𝓘(ℝ,ℝ) t).symm) =ᶠ[
        𝓝 (extChartAt 𝓘(ℝ,ℝ) t t)] (id : ℝ → ℝ) := by
      change ((Subtype.val : Completion.PositiveTime → ℝ) ∘ (chartAt ℝ t).symm) =ᶠ[𝓝 t.val] id
      exact (Completion.positiveTimeOpen.chartAt_subtype_val_symm_eventuallyEq
        (H := ℝ) (x := t)).symm
    change fderivWithin ℝ (extChartAt 𝓘(ℝ,ℝ) x ∘ (extChartAt 𝓘(ℝ,ℝ) t).symm)
      (Set.range 𝓘(ℝ,ℝ)) (extChartAt 𝓘(ℝ,ℝ) t t) a = a
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, hChart.fderiv_eq, fderiv_id]
    rfl
  simpa only [hCoord] using (continuousAt_const : ContinuousAt (fun _ : Completion.PositiveTime => a) x)

set_option linter.style.haveILetI false in
/-- The original end germ transports the same continuous input section into the physical tangent bundle. -/
private theorem continuous_actual_end_tangent
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hGeom : S.GeometryConditions) (side : Bool)
    {X : Type*} [TopologicalSpace X] (parameter : X → EndParameter)
    (hTime : ∀ x, 1 < (parameter x).2.val)
    (offAxis : ∀ x, ASDGeometry.openEndMap (d := d) side (parameter x) ∉ range (Completion.surfaceMap d))
    (v : (x : X) → TangentSpace Completion.ambientEndModel (parameter x))
    (hv : Continuous (fun x => (⟨parameter x, v x⟩ : TangentBundle Completion.ambientEndModel EndParameter))) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Continuous (fun x =>
      (⟨ASDGeometry.endPoint S.completion side (parameter x) (offAxis x),
         ASDGeometry.endVector S.completion side (parameter x) (offAxis x) (v x)⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  let I := Completion.ambientEndModel
  letI := G.ambientCharts
  letI := G.ambientManifold
  by_cases hX : Nonempty X
  · let x₀ := Classical.choice hX
    let fallback : P := ASDGeometry.endPoint G side (parameter x₀) (offAxis x₀)
    let endMap : EndParameter → Completion.Ambient d := ASDGeometry.openEndMap (d := d) side
    let Ω : Set EndParameter := {p | endMap p ∉ range (Completion.surfaceMap d) ∧ 1 < p.2.val}
    let lift (p : EndParameter) : P :=
      if hp : endMap p ∉ range (Completion.surfaceMap d) then ASDGeometry.endPoint G side p hp else fallback
    have hLift (p : EndParameter) (hp : endMap p ∉ range (Completion.surfaceMap d)) :
        lift p = ASDGeometry.endPoint G side p hp := dite_eq_left hp
    have hMap : Continuous endMap := by
      cases side
      · exact G.innerOpenEnd_openEmbedding.continuous
      · exact G.outerOpenEnd_openEmbedding.continuous
    have hOpen : IsOpen Ω :=
      (G.surfaceClosed.isOpen_compl.preimage hMap).inter
        (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd))
    have hGerm (p : EndParameter) (hp : p ∈ Ω) :
        ContMDiffAt I (𝓡 4) ∞ lift p ∧
          ∀ v : TangentSpace I p, mfderiv I (𝓡 4) lift p v = ASDGeometry.endVector G side p hp.1 v := by
      obtain ⟨F, _, _, _, hF, _, _, _, hNear⟩ :=
        OriginalASDOpenEndMetricHasItsActualProductGerm.the_original_asd_open_end_metric_has_its_actual_product_germ.{u}
          S hGeom side p hp.2 hp.1
      have hEq : lift =ᶠ[𝓝 p] F := by
        filter_upwards [hNear] with y hy
        obtain ⟨hSafe, hValue, _, _, _⟩ := hy
        exact (hLift y hSafe).trans hValue.symm
      refine ⟨hF.congr_of_eventuallyEq hEq, ?_⟩
      intro w
      obtain ⟨_, _, _, hDeriv, _⟩ := hNear.self_of_nhds
      rw [hEq.mfderiv_eq]
      exact hDeriv w
    have hSmooth : ContMDiffOn I (𝓡 4) ∞ lift Ω :=
      fun p hp => (hGerm p hp).1.contMDiffWithinAt
    have hInside (x : X) : parameter x ∈ Ω := ⟨offAxis x, hTime x⟩
    have hTang : Continuous (fun x => tangentMapWithin I (𝓡 4) lift Ω
        (⟨parameter x, v x⟩ : TangentBundle I EndParameter)) :=
      continuousOn_univ.mp ((hSmooth.continuousOn_tangentMapWithin (by simp) hOpen.uniqueMDiffOn).comp
        hv.continuousOn (fun x _ => hInside x))
    apply hTang.congr
    intro x
    have hDiff := (hGerm (parameter x) (hInside x)).1.mdifferentiableAt (by simp)
    have hWithin := mfderivWithin_eq_mfderiv (hOpen.uniqueMDiffWithinAt (hInside x)) hDiff
    change (⟨lift (parameter x), mfderivWithin I (𝓡 4) lift Ω (parameter x) (v x)⟩ :
      TangentBundle (𝓡 4) P) = ⟨ASDGeometry.endPoint G side (parameter x) (offAxis x),
        ASDGeometry.endVector G side (parameter x) (offAxis x) (v x)⟩
    rw [hWithin, (hGerm (parameter x) (hInside x)).2 (v x), hLift (parameter x) (offAxis x)]
  · rw [continuous_iff_continuousAt]
    intro x
    exact (hX ⟨x⟩).elim

set_option linter.style.haveILetI false in
/-- The same cylinder measure and the same signed physical frame, continuously read on its region. -/
theorem the_same_original_end_product_has_its_actual_continuous_signed_tangent_sections :
    ExpectedWholeB2514.{u, v} := by
  unfold ExpectedWholeB2514
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap
    hGeom region readTime hOpen hRegion hReadTime
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨cyl, hCyl, hTime, hMap, hCut, hSlabs, hUniform⟩ :=
    OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime.the_same_original_end_product_measure_reads_its_actual_restricted_real_time.{u, v}
      S hGeom region readTime hOpen hRegion hReadTime
  refine ⟨cyl, hCyl, hTime, hMap, hCut, hSlabs, hUniform, ?_⟩
  intro parameter
  let offAxis (e : Bool) (z : Cyl e) : endMap e (parameter e z) ∉ range (Completion.surfaceMap disk) := by
    have hq := (cyl e z).val.property
    rwa [hCyl e z] at hq
  have hPoint (e : Bool) (z : Cyl e) :
      ASDGeometry.endPoint G e (parameter e z) (offAxis e z) = (cyl e z).val :=
    Subtype.ext (hCyl e z).symm
  have hBoundary (e : Bool) (z : Cyl e) :
      ASDGeometry.endBoundaryPoint G e (parameter e z) (offAxis e z) = z.1 := Subtype.ext rfl
  let input (e : Bool) (z : Cyl e) : Fin 4 → TangentSpace Completion.ambientEndModel (parameter e z) :=
    Fin.cons (0, ASDGeometry.endTimeSign e) (fun j =>
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : E e → UnitS3) z.1
        (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 z.1 j), 0))
  let physical (e : Bool) (z : Cyl e) (i : Fin 4) : Model 4 :=
    ASDGeometry.endVector G e (parameter e z) (offAxis e z) (input e z i)
  let frame (e : Bool) (q : region e) : Fin 4 → TangentSpace (𝓡 4) q.val :=
    physical e ((cyl e).symm q)
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hGeom.metric.1
  have hParamTime (e : Bool) : Continuous (fun z : Cyl e => (parameter e z).2) :=
    (continuous_subtype_val.comp continuous_snd).subtype_mk _
  have hInput (e : Bool) (i : Fin 4) : Continuous (fun z : Cyl e =>
      (⟨parameter e z, input e z i⟩ : TangentBundle Completion.ambientEndModel EndParameter)) := by
    cases i using Fin.cases with
    | zero =>
      have hSphere : Continuous (fun z : Cyl e =>
          (⟨z.1.val,0⟩ : TangentBundle (𝓡 3) UnitS3)) :=
        (Bundle.contMDiff_zeroSection (𝕜 := ℝ) (IB := 𝓡 3) (F := Model 3) (n := ∞)
          (E := TangentSpace (𝓡 3) (M := UnitS3))).continuous.comp
          (continuous_subtype_val.comp continuous_fst)
      have hReal := (continuous_positiveTime_constant_tangent (ASDGeometry.endTimeSign e)).comp
        (hParamTime e)
      exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))
        (M := UnitS3) (M' := Completion.PositiveTime) (n := ∞)).continuous.comp (hSphere.prodMk hReal)
    | succ j =>
      let Kb := ASDGeometry.endKnot (K := K) e
      let incl : E e → UnitS3 := Subtype.val
      have hIncl : ContMDiff (𝓡 3) (𝓡 3) ∞ incl :=
        contMDiff_subtype_val (U := complementOpen Kb)
      have hSphere : Continuous (fun z : Cyl e => tangentMap (𝓡 3) (𝓡 3) incl
          (⟨z.1, patchedConeFrame Kb (ν : ℝ) 1 z.1 j⟩ : TangentBundle (𝓡 3) (E e))) :=
        (hIncl.continuous_tangentMap (by simp)).comp
          ((patchedConeFrame_contMDiff Kb hν 1 j).continuous.comp continuous_fst)
      have hReal := (continuous_positiveTime_constant_tangent 0).comp (hParamTime e)
      exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))
        (M := UnitS3) (M' := Completion.PositiveTime) (n := ∞)).continuous.comp (hSphere.prodMk hReal)
  have hPhysicalCont (e : Bool) (i : Fin 4) : Continuous (fun z : Cyl e =>
      (⟨ASDGeometry.endPoint G e (parameter e z) (offAxis e z), physical e z i⟩ :
        TangentBundle (𝓡 4) P)) :=
    continuous_actual_end_tangent S hGeom e (parameter e) (fun z => z.2.property) (offAxis e)
      (fun z => input e z i) (hInput e i)
  have hNative (e : Bool) (z : Cyl e) (i : Fin 4) :
      let p := parameter e z
      let hp := offAxis e z
      let Kb := ASDGeometry.endKnot (K := K) e
      let b := ASDGeometry.endBoundaryPoint G e p hp
      let spatial := fun j : Fin 3 =>
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement Kb → UnitS3) b
          (patchedConeFrame Kb (ν : ℝ) 1 b j)
      let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
        Fin.cons (0, ASDGeometry.endTimeSign e) (fun j => (spatial j, 0))
      physical e z i = ASDGeometry.endVector G e p hp (v i) := by
    dsimp only
    rw [hBoundary e z]
  have hMetricOrientation (e : Bool) (z : Cyl e) :
      let q := (cyl e z).val
      (∀ i j : Fin 4, S.metricData.metric.tensor q (physical e z i) (physical e z j) =
        if i = j then 1 else 0) ∧ 0 < ASDGeometry.orientationForm G q (physical e z) := by
    obtain ⟨L, hColumns, hMetric, hOrientation⟩ :=
      OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame.the_original_perturbed_ends_have_their_actual_signed_physical_frame.{u}
        S hGeom e (parameter e z) z.2.property (offAxis e z)
    have hColumn (i : Fin 4) : L (EuclideanSpace.single i (1 : ℝ)) = physical e z i :=
      (hColumns i).trans (hNative e z i).symm
    dsimp only
    rw [← hPoint e z]
    exact ⟨fun i j => by simpa only [hColumn] using hMetric i j,
      by simpa only [hColumn] using hOrientation⟩
  have hInvBase (e : Bool) (q : region e) : ((cyl e) ((cyl e).symm q)).val = q.val :=
    congrArg Subtype.val ((cyl e).apply_symm_apply q)
  refine ⟨offAxis, frame, hPoint, ?_, ?_, ?_, ?_⟩
  · intro e z i
    apply heq_of_eq
    change physical e ((cyl e).symm (cyl e z)) i = _
    rw [(cyl e).symm_apply_apply]
    exact hNative e z i
  · intro e i
    refine ((hPhysicalCont e i).comp (cyl e).symm.continuous).congr ?_
    intro q
    change (⟨ASDGeometry.endPoint G e (parameter e ((cyl e).symm q))
      (offAxis e ((cyl e).symm q)), physical e ((cyl e).symm q) i⟩ : TangentBundle (𝓡 4) P) =
        ⟨q.val, physical e ((cyl e).symm q) i⟩
    rw [hPoint e ((cyl e).symm q), hInvBase e q]
  · intro e q i j
    have h := (hMetricOrientation e ((cyl e).symm q)).1 i j
    rw [hInvBase e q] at h
    exact h
  · intro e q
    have h := (hMetricOrientation e ((cyl e).symm q)).2
    rw [hInvBase e q] at h
    exact h

end KnotHolonomy.ProofExecution20261113.OriginalASDEndProductHasItsActualContinuousSignedTangentSections
