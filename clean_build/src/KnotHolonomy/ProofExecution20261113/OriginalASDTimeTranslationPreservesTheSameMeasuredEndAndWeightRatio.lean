import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsSatisfyTheActualFlatEndAdjointLaw
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport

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

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTimeTranslationPreservesTheSameMeasuredEndAndWeightRatio

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1318:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1318_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_7316187de7af_B1318_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev EndTime := ↥(Ioi (1 : ℝ))

private abbrev endTimeVolume := (volume : Measure ℝ).comap (Subtype.val : EndTime → ℝ)

private def shiftEndTime (a : ℝ) (ha : 0 ≤ a) (t : EndTime) : EndTime :=
  ⟨t.val + a, lt_of_lt_of_le t.property (le_add_of_nonneg_right ha)⟩

private theorem measurable_shiftEndTime (a : ℝ) (ha : 0 ≤ a) :
    Measurable (shiftEndTime a ha) :=
  (measurable_subtype_coe.add_const a).subtype_mk

private theorem map_shiftEndTime (a : ℝ) (ha : 0 ≤ a) :
    Measure.map (shiftEndTime a ha) endTimeVolume =
      endTimeVolume.restrict {t | 1 + a < t.val} := by
  let coe : EndTime → ℝ := Subtype.val
  let r : Set ℝ := Ioi (1 + a)
  have hcoe : MeasurableEmbedding coe :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  have hbase : Measure.map coe endTimeVolume = (volume : Measure ℝ).restrict (Ioi 1) :=
    map_comap_subtype_coe isOpen_Ioi.measurableSet volume
  have hr : MeasurableSet r := isOpen_Ioi.measurableSet
  have hrsub : r ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi (le_add_of_nonneg_right ha)
  have htail : Measure.map coe (endTimeVolume.restrict (coe ⁻¹' r)) =
      (volume : Measure ℝ).restrict r := by
    rw [← Measure.restrict_map hcoe.measurable hr, hbase, Measure.restrict_restrict hr,
      Set.inter_eq_left.mpr hrsub]
  have hpres := measurePreserving_add_right (volume : Measure ℝ) a
  have hpre : (fun t : ℝ => t + a) ⁻¹' r = Ioi (1 : ℝ) := by
    ext t
    exact add_lt_add_iff_right a
  have hmap := (hpres.restrict_preimage hr).map_eq
  rw [hpre] at hmap
  have hshift := measurable_shiftEndTime a ha
  have hcomm : coe ∘ shiftEndTime a ha = (fun t : ℝ => t + a) ∘ coe := rfl
  have h : Measure.map coe (Measure.map (shiftEndTime a ha) endTimeVolume) =
      Measure.map coe (endTimeVolume.restrict (coe ⁻¹' r)) := by
    rw [Measure.map_map hcoe.measurable hshift, hcomm,
      ← Measure.map_map hpres.measurable hcoe.measurable, hbase, hmap, htail]
  change Measure.map (shiftEndTime a ha) endTimeVolume =
    endTimeVolume.restrict (coe ⁻¹' r)
  simpa only [hcoe.comap_map] using congrArg (fun m : Measure ℝ => m.comap coe) h

private theorem end_cylinder_measure_translation {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopologyEither Y EndTime]
    (μ : Measure X) (σ : Measure Y) [SFinite σ]
    (U : Set X) (hU : IsOpen U) (time : X → ℝ)
    (c : (Y × EndTime) ≃ₜ U)
    (hTime : ∀ z, time (c z).val = z.2.val)
    (hMap : Measure.map (fun z => (c z).val) (σ.prod endTimeVolume) = μ.restrict U)
    (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph X X)
    (hSource : f.source = U)
    (hTarget : f.target = {q | q ∈ U ∧ 1 + a < time q})
    (hShift : ∀ z, f (c z).val = (c (z.1, shiftEndTime a ha z.2)).val)
    (hShiftTime : ∀ q ∈ U, time (f q) = time q + a) :
    let V := {q | q ∈ U ∧ 1 + a < time q}
    let push := by classical exact U.piecewise f id
    let pull := by classical exact V.piecewise f.symm id
    MeasurePreserving push (μ.restrict U) (μ.restrict V) ∧
    MeasurePreserving pull (μ.restrict V) (μ.restrict U) ∧
    ∀ A : Set ℝ, MeasurableSet A →
      let src := {q | q ∈ U ∧ time q ∈ A}
      let dst := {q | q ∈ V ∧ time q - a ∈ A}
      MeasurableSet src ∧ MeasurableSet dst ∧
      MeasurePreserving push (μ.restrict src) (μ.restrict dst) ∧
      MeasurePreserving pull (μ.restrict dst) (μ.restrict src) := by
  classical
  intro V push pull
  have hTarget' : f.target = V := hTarget
  have hV : IsOpen V := hTarget' ▸ f.open_target
  have hPushMeas : Measurable push :=
    (hSource ▸ f.continuousOn).measurable_piecewise continuous_id.continuousOn hU.measurableSet
  have hPullCont : ContinuousOn f.symm f.target := f.symm.continuousOn
  have hPullMeas : Measurable pull :=
    (hTarget' ▸ hPullCont).measurable_piecewise continuous_id.continuousOn hV.measurableSet
  have hPushValue (q : X) (hq : q ∈ U) : push q = f q := Set.piecewise_eq_of_mem U _ _ hq
  have hPullValue (q : X) (hq : q ∈ V) : pull q = f.symm q := Set.piecewise_eq_of_mem V _ _ hq
  have hfMaps (q : X) (hq : q ∈ U) : f q ∈ V :=
    hTarget' ▸ f.map_source (hSource.symm ▸ hq)
  have hLeft (q : X) (hq : q ∈ U) : pull (push q) = q := by
    rw [hPushValue q hq, hPullValue _ (hfMaps q hq), f.left_inv (hSource.symm ▸ hq)]
  let raw : Y × EndTime → X := fun z => (c z).val
  have hRaw : Measurable raw := measurable_subtype_coe.comp c.continuous.measurable
  let shift : Y × EndTime → Y × EndTime := Prod.map id (shiftEndTime a ha)
  let future : Set EndTime := {t | 1 + a < t.val}
  have hShiftMeas : Measurable shift := measurable_id.prodMap (measurable_shiftEndTime a ha)
  let : SigmaFinite endTimeVolume :=
    SigmaFinite.of_map endTimeVolume measurable_subtype_coe.aemeasurable (by
      rw [map_comap_subtype_coe isOpen_Ioi.measurableSet]
      infer_instance)
  have hModelMap : Measure.map shift (σ.prod endTimeVolume) =
      (σ.prod endTimeVolume).restrict (Set.univ ×ˢ future) := by
    change Measure.map (Prod.map id (shiftEndTime a ha)) (σ.prod endTimeVolume) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_shiftEndTime a ha),
      Measure.map_id, map_shiftEndTime, ← Measure.prod_restrict, Measure.restrict_univ]
  have hPre : raw ⁻¹' V = Set.univ ×ˢ future := by
    ext z
    change ((c z).val ∈ U ∧ 1 + a < time (c z).val) ↔ z.1 ∈ Set.univ ∧ 1 + a < z.2.val
    rw [hTime]
    simp only [(c z).property, Set.mem_univ, true_and]
  have hFromFuture : Measure.map raw ((σ.prod endTimeVolume).restrict (Set.univ ×ˢ future)) =
      μ.restrict V := by
    have h := (MeasurePreserving.mk hRaw hMap).restrict_preimage hV.measurableSet
    simpa only [hPre, Measure.restrict_restrict hV.measurableSet,
      Set.inter_eq_left.mpr (show V ⊆ U from fun _ hq => hq.1)] using h.map_eq
  have hShiftRead : push ∘ raw = raw ∘ shift := by
    funext z
    exact (hPushValue _ (c z).property).trans (hShift z)
  have hMP : MeasurePreserving push (μ.restrict U) (μ.restrict V) := ⟨hPushMeas, by
    rw [← hMap, Measure.map_map hPushMeas hRaw, hShiftRead,
      ← Measure.map_map hRaw hShiftMeas, hModelMap, hFromFuture]⟩
  have reverse (src dst : Set X) (hs : MeasurableSet src) (hsub : src ⊆ U)
      (hm : MeasurePreserving push (μ.restrict src) (μ.restrict dst)) :
      MeasurePreserving pull (μ.restrict dst) (μ.restrict src) := by
    have hId : pull ∘ push =ᵐ[μ.restrict src] id := by
      filter_upwards [ae_restrict_mem hs] with q hq
      exact hLeft q (hsub hq)
    exact ⟨hPullMeas, by
      rw [← hm.map_eq, Measure.map_map hPullMeas hPushMeas, Measure.map_congr hId, Measure.map_id]⟩
  refine ⟨hMP, reverse U V hU.measurableSet Subset.rfl hMP, ?_⟩
  have hTimeContinuous : ContinuousOn time U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : U.domRestrict time = (fun z : Y × EndTime => z.2.val) ∘ c.symm := by
      funext q
      exact (congrArg (fun s : U => time s.val) (c.apply_symm_apply q)).symm.trans
        (hTime (c.symm q))
    rw [h]
    exact (continuous_subtype_val.comp continuous_snd).comp c.symm.continuous
  let totalTime : X → ℝ := U.piecewise time (fun _ => 0)
  have hTotal : Measurable totalTime :=
    hTimeContinuous.measurable_piecewise continuousOn_const hU.measurableSet
  have hTotalAt (q : X) (hq : q ∈ U) : totalTime q = time q :=
    Set.piecewise_eq_of_mem U _ _ hq
  intro A hA src dst
  have hSrc : MeasurableSet src := by
    have h : src = U ∩ totalTime ⁻¹' A := by
      ext q
      change (q ∈ U ∧ time q ∈ A) ↔ q ∈ U ∧ totalTime q ∈ A
      exact ⟨fun hq => ⟨hq.1, by rw [hTotalAt q hq.1]; exact hq.2⟩,
        fun hq => ⟨hq.1, by simpa only [hTotalAt q hq.1] using hq.2⟩⟩
    rw [h]
    exact hU.measurableSet.inter (hTotal hA)
  have hDst : MeasurableSet dst := by
    have h : dst = V ∩ (fun q => totalTime q - a) ⁻¹' A := by
      ext q
      change (q ∈ V ∧ time q - a ∈ A) ↔ q ∈ V ∧ totalTime q - a ∈ A
      exact ⟨fun hq => ⟨hq.1, by rw [hTotalAt q hq.1.1]; exact hq.2⟩,
        fun hq => ⟨hq.1, by simpa only [hTotalAt q hq.1.1] using hq.2⟩⟩
    rw [h]
    exact hV.measurableSet.inter ((hTotal.sub_const a) hA)
  have hSlabPre : push ⁻¹' dst ∩ U = src := by
    ext q
    have ht (hq : q ∈ U) : time (push q) - a = time q := by
      rw [hPushValue q hq, hShiftTime q hq, add_sub_cancel_right]
    exact ⟨fun hq => ⟨hq.2, ht hq.2 ▸ hq.1.2⟩, fun hq =>
      ⟨⟨(hPushValue q hq.1).symm ▸ hfMaps q hq.1, (ht hq.1).symm ▸ hq.2⟩, hq.1⟩⟩
  have hSlab : MeasurePreserving push (μ.restrict src) (μ.restrict dst) := by
    have h := hMP.restrict_preimage hDst
    simpa only [Measure.restrict_restrict (hPushMeas hDst), hSlabPre,
      Measure.restrict_restrict hDst, Set.inter_eq_left.mpr (show dst ⊆ V from fun _ hq => hq.1)]
      using h
  exact ⟨hSrc, hDst, hSlab, reverse src dst hSrc (fun _ hq => hq.1) hSlab⟩

run_cmd recordBoundary "ACTUAL_LEBESGUE_TIME_SHIFT_AND_CYLINDER_DISINTEGRATION"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem literal_physical_time_translation_preserves_each_slab_measure_and_exact_weight_ratio :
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
  ∀ reducible : Bool → Prop, S.EndWeightConditions reducible →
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
        ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a)
          (p0 : UnitS3 × Completion.PositiveTime)
          (hp0 : endMap e p0 ∉ Set.range (Completion.surfaceMap disk)),
          let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
          let μ := (S.measure : Measure P);
          let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
          ∃ f : OpenPartialHomeomorph P P,
            f.source = region e ∧ f.target = tail ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
            (∀ q ∈ region e, ∀ (v w : TangentSpace (𝓡 4) q),
              S.metricData.metric.tensor q v w =
                S.metricData.metric.tensor (f q)
                  (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) ∧
            (∀ z : Cyl e, f (cyl e z).val =
              (cyl e (z.1,⟨z.2.val + a,lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)).val) ∧
            (∀ q ∈ region e, readTime e (f q) = readTime e q + a ∧
               0 < S.weight q ∧ S.weight (f q) = Real.exp (κ * a) * S.weight q ∧
                 (S.weight (f q))⁻¹ = Real.exp (-κ * a) * (S.weight q)⁻¹) ∧
            let push : P → P := by classical exact (region e).piecewise f id;
            let pull : P → P := by classical exact tail.piecewise f.symm id;
            MeasurePreserving push (μ.restrict (region e)) (μ.restrict tail) ∧
            MeasurePreserving pull (μ.restrict tail) (μ.restrict (region e)) ∧
            ∀ A : Set ℝ, MeasurableSet A →
              let src := {q : P | q ∈ region e ∧ readTime e q ∈ A};
              let dst := {q : P | q ∈ tail ∧ readTime e q - a ∈ A};
              MeasurableSet src ∧ MeasurableSet dst ∧
              MeasurePreserving push (μ.restrict src) (μ.restrict dst) ∧
              MeasurePreserving pull (μ.restrict dst) (μ.restrict src) := by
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
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap hGeom reducible hWeight
    region readTime hOpen hRegion hTime
  obtain ⟨cyl, hPoint, hCylTime, hMeasure, _, _⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom region readTime hOpen hRegion hTime
  refine ⟨cyl, hPoint, hCylTime, hMeasure, ?_⟩
  intro e a ha p0 hp0 κ μ tail
  obtain ⟨f, hSource, hInto, hf, hfi, hMetric, hForward, _⟩ :=
    original_actual_whole_end_has_smooth_partial_time_isometry
      G ν S.metricData hGeom.metric e (region e) (hOpen e) (hRegion e) p0 hp0 a ha
  let native (z : Cyl e) : UnitS3 × Completion.PositiveTime :=
    (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)
  let shift (z : Cyl e) : Cyl e := (z.1, shiftEndTime a ha z.2)
  have hOff (z : Cyl e) : endMap e (native z) ∉ Set.range (Completion.surfaceMap disk) := by
    have h := (cyl e z).val.property
    rw [hPoint e z] at h
    exact h
  have hEnd (z : Cyl e) : ASDGeometry.endPoint G e (native z) (hOff z) = (cyl e z).val := by
    apply Subtype.ext
    exact (hPoint e z).symm
  have hShift (z : Cyl e) : f (cyl e z).val = (cyl e (shift z)).val := by
    calc
      f (cyl e z).val = f (ASDGeometry.endPoint G e (native z) (hOff z)) :=
        congrArg (fun q => f q) (hEnd z).symm
      _ = ASDGeometry.endPoint G e (originalCylinderTimeShift a ha (native z))
          (original_actual_end_time_shift_preserves_complement G e (native z) (hOff z) a ha) :=
        hForward (native z) z.2.property (hOff z)
      _ = (cyl e (shift z)).val := by
        apply Subtype.ext
        exact (hPoint e (shift z)).symm
  have hTimeShift (q : P) (hq : q ∈ region e) :
      readTime e (f q) = readTime e q + a := by
    let z := (cyl e).symm ⟨q, hq⟩
    have hz : (cyl e z).val = q :=
      congrArg Subtype.val ((cyl e).apply_symm_apply ⟨q, hq⟩)
    rw [← hz, hShift z, hCylTime e (shift z), hCylTime e z]
    rfl
  have hTarget : f.target = tail := by
    ext q
    constructor
    · intro hq
      have hpre : f.symm q ∈ region e := hSource ▸ f.map_target hq
      have hqeq := f.right_inv hq
      have ht : 1 < readTime e (f.symm q) := by
        obtain ⟨z, hz, ht, hzq⟩ := (hRegion e _).mp hpre
        rwa [← hzq, hTime e z hz ht]
      refine ⟨hqeq ▸ hInto hpre, ?_⟩
      rw [← hqeq, hTimeShift _ hpre]
      exact add_lt_add_left ht a
    · intro hq
      let z := (cyl e).symm ⟨q, hq.1⟩
      have hz : (cyl e z).val = q :=
        congrArg Subtype.val ((cyl e).apply_symm_apply ⟨q, hq.1⟩)
      have ht : 1 < z.2.val - a := by
        have h := hq.2
        rw [← hz, hCylTime e z] at h
        exact lt_sub_iff_add_lt.mpr h
      let z0 : Cyl e := (z.1, ⟨z.2.val - a, ht⟩)
      have hback : shift z0 = z := by
        refine Prod.ext ?_ ?_
        · rfl
        · apply Subtype.ext
          change z.2.val - a + a = z.2.val
          exact sub_add_cancel _ _
      have hpre : (cyl e z0).val ∈ f.source := hSource.symm ▸ (cyl e z0).property
      have hm := f.map_source hpre
      rwa [hShift z0, hback, hz] at hm
  run_tac liftM (recordBoundary "EXACT_PHYSICAL_SHIFT_IN_SAME_CYLINDER")
  have hPhysicalWeight (q : P) (hq : q ∈ region e) :
      S.weight q = Real.exp (κ * readTime e q) := by
    obtain ⟨z, hz, ht, hzq⟩ := (hRegion e q).mp hq
    have h := hWeight.1.2.2.2 e z ht hz
    rw [← hzq, hTime e z hz ht]
    by_cases he : reducible e
    · simpa only [κ, ite_eq_left he] using h
    · simpa only [κ, ite_eq_right he, zero_mul, Real.exp_zero] using h
  have hWeightShift (q : P) (hq : q ∈ region e) :
      readTime e (f q) = readTime e q + a ∧
        0 < S.weight q ∧ S.weight (f q) = Real.exp (κ * a) * S.weight q ∧
          (S.weight (f q))⁻¹ = Real.exp (-κ * a) * (S.weight q)⁻¹ := by
    have hRatio : S.weight (f q) = Real.exp (κ * a) * S.weight q := by
      rw [hPhysicalWeight _ (hInto hq), hPhysicalWeight q hq, hTimeShift q hq,
        show κ * (readTime e q + a) = κ * a + κ * readTime e q by ring, Real.exp_add]
    refine ⟨hTimeShift q hq, hWeight.1.2.1 q |>.1, hRatio, ?_⟩
    rw [hRatio, mul_inv, ← Real.exp_neg, neg_mul]
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
  letI : IsFiniteMeasure (baseVol e) :=
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure_isFinite
      (ASDGeometry.endKnot (K := K) e) hν
  refine ⟨f, hSource, hTarget, hf, hfi, hMetric, hShift, hWeightShift, ?_⟩
  exact end_cylinder_measure_translation μ (baseVol e) (region e) (hOpen e) (readTime e)
    (cyl e) (hCylTime e) (hMeasure e) a ha f hSource hTarget hShift hTimeShift

run_cmd recordBoundary "ORIGINAL_SAME_PHYSICAL_TIME_TRANSLATION_AND_WEIGHT_RATIO"

end KnotHolonomy.ProofExecution20261113.OriginalASDTimeTranslationPreservesTheSameMeasuredEndAndWeightRatio
