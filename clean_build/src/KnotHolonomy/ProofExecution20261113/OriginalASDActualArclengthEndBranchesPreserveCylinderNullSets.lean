import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCoverHasItsActualLocalInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsHaveRealEndJetsOnEveryTimePlateau
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsSatisfyTheActualFlatEndAdjointLaw

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.EuclideanDirac KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualArclengthEndBranchesPreserveCylinderNullSets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1311:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1311_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_eda05a018ae2_B1311_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_literal_time_first_cover_transfers_both_joint_cylinder_representatives :
∀ (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (b : Complement K) (c : Circle) (R : ℝ), R ≤ innerRadius K →
  let V := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4;
  let W := Spatial;
  let dt := (volume : Measure ℝ);
  let dx := (volume : Measure W);
  let dv := (volume : Measure V);
  let baseVol := patchedConeMeasure K (n : ℝ);
  let Time := ↥(Ioi (1 : ℝ));
  let timeVol := dt.comap (Subtype.val : Time → ℝ);
  let positive := fun t : ℝ => if ht : 1 < t then (⟨t,ht⟩ : Time) else ⟨2,by norm_num⟩;
  let Ω := tubeArclengthSpatialRegion K c R ∩
    {y : W | (arclengthSpatialCoordinates.symm y).2 ≠ 0};
  let arc := tubeArclengthSpatialChart K c;
  let p := fun y : W => by classical exact if y ∈ Ω then regularCoveredParam K n b (arc.symm y) else b;
  let sp := fun x : V => (WithLp.toLp 2 (fun i : Fin 3 => x.ofLp i.succ) : W);
  let ts := fun x : V => x.ofLp 0;
  let O := {x : V | 1 < ts x ∧ sp x ∈ Ω};
  let xy := fun x : V => (p (sp x),positive (ts x));
  let full := fun x : V => (p (sp x),ts x);
  IsOpen Ω ∧ IsOpen O ∧
  (∀ y ∈ Ω, ∀ hy : arc.symm y ∈ nativeTubeSourceOpen K,
    p y = nativeTubeCoveredParam K n ⟨arc.symm y,hy⟩) ∧
  Measurable p ∧
  Measure.map p (dx.restrict Ω) ≤
    (n : ℝ≥0∞) • baseVol.restrict (complementTubeBall K R) ∧
  ∀ (E : WithLp 2 (ℝ × W) ≃ₗᵢ[ℝ] V),
    let coord := fun z : ℝ × W => E (WithLp.toLp 2 z);
    (∀ (t : ℝ) (x : W), ts (coord (t,x)) = t ∧ sp (coord (t,x)) = x) →
    MeasurePreserving coord (dt.prod dx) dv →
    Measure.QuasiMeasurePreserving xy (dv.restrict O) (baseVol.prod timeVol) ∧
    Measure.QuasiMeasurePreserving full (dv.restrict O) (baseVol.prod dt) ∧
    Measure.map xy (dv.restrict O) = (Measure.map p (dx.restrict Ω)).prod timeVol ∧
    Measure.map full (dv.restrict O) = (Measure.map p (dx.restrict Ω)).prod (dt.restrict (Ioi 1)) ∧
    ∀ (e : OpenPartialHomeomorph V V) (U : Set V),
      IsOpen U → IsCompact (closure U) → closure U ⊆ e.source →
      ContDiffOn ℝ ∞ e e.source → ContDiffOn ℝ ∞ e.symm e.target →
      (∀ x ∈ U, e x ∈ O) →
      let A := U.indicator (fun x : V => e x);
      Measure.QuasiMeasurePreserving A (dv.restrict U) (dv.restrict O) ∧
      Measure.QuasiMeasurePreserving (xy ∘ A) (dv.restrict U) (baseVol.prod timeVol) ∧
      Measure.QuasiMeasurePreserving (full ∘ A) (dv.restrict U) (baseVol.prod dt) := by
  classical
  intro K n hn b c R hR V W dt dx dv baseVol Time timeVol positive Ω arc p sp ts O xy full
  have hΩ : IsOpen Ω :=
    (OriginalASDArclengthEndCoverHasItsActualLocalInverse.the_actual_punctured_arclength_cover_has_the_local_inverse_in_each_original_chart
      K n hn b c R hR).1
  have hts : Continuous ts := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
  have hsp : Continuous sp :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i.succ)
  have hO : IsOpen O := (isOpen_Ioi.preimage hts).inter (hΩ.preimage hsp)
  have hOn (y : W) (hy : y ∈ Ω) : p y = regularCoveredParam K n b (arc.symm y) := by
    change (if y ∈ Ω then regularCoveredParam K n b (arc.symm y) else b) = _
    exact ite_eq_left hy
  letI : MeasurableSpace Source := nativeTubeSourceBorel
  letI : BorelSpace Source := nativeTubeSourceBorelSpace
  have hArcPres := tubeArclengthSpatialChart_measurePreserving K c R
  have hReg : Measurable (regularCoveredParam K n b) := regularCoveredParam_measurable K n b
  have hLift : Measurable (regularCoveredParam K n b ∘ arc.symm) := hReg.comp hArcPres.measurable
  have hp : Measurable p := Measurable.piecewise hΩ.measurableSet hLift measurable_const
  have hSameMap : Measure.map p (dx.restrict Ω) =
      Measure.map (regularCoveredParam K n b ∘ arc.symm) (dx.restrict Ω) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    exact hOn y hy
  have hSpace : Measure.map p (dx.restrict Ω) ≤
      (n : ℝ≥0∞) • baseVol.restrict (complementTubeBall K R) := by
    rw [hSameMap]
    calc
      _ ≤ Measure.map (regularCoveredParam K n b ∘ arc.symm)
          (dx.restrict (tubeArclengthSpatialRegion K c R)) :=
        Measure.map_mono (Measure.restrict_mono_set dx inter_subset_left) hLift
      _ = Measure.map (regularCoveredParam K n b)
          ((regularTubeSourceMeasure K R).restrict {x | x.1 ∈ tubeLongitudeArc c}) := by
        rw [← Measure.map_map hReg hArcPres.measurable,hArcPres.map_eq]
      _ ≤ Measure.map (regularCoveredParam K n b) (regularTubeSourceMeasure K R) :=
        Measure.map_mono Measure.restrict_le_self hReg
      _ = _ := regularCoveredParam_map K hn b hR
  refine ⟨hΩ,hO,?_,hp,hSpace,?_⟩
  · intro y hy hyNative
    exact (hOn y hy).trans (regularCoveredParam_apply K n b ⟨arc.symm y,hyNative⟩)
  run_tac liftM (recordBoundary "SAME_ARCLENGTH_DOMAIN_AND_ACTUAL_SPATIAL_DEGREE_MEASURE")
  let T : Set ℝ := Ioi 1
  let ι : Time → ℝ := Subtype.val
  have hT : MeasurableSet T := isOpen_Ioi.measurableSet
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hT
  have hPosRead (t : ℝ) (ht : t ∈ T) : ι (positive t) = t := by
    have hlt : (1 : ℝ) < t := ht
    dsimp only [ι,positive]
    rw [dite_eq_left hlt]
  have hPos : Measurable positive := by
    apply hι.measurable_comp_iff.mp
    have hPiece : ι ∘ positive = T.piecewise id (fun _ => (2 : ℝ)) := by
      funext t
      by_cases ht : t ∈ T
      · rw [Set.piecewise_eq_of_mem T _ _ ht]
        exact hPosRead t ht
      · rw [Set.piecewise_eq_of_notMem T _ _ ht]
        have hge : ¬ (1 : ℝ) < t := ht
        dsimp only [Function.comp_apply,ι,positive]
        rw [dite_eq_right hge]
    rw [hPiece]
    exact Measurable.piecewise hT measurable_id measurable_const
  have hIncMap : Measure.map ι timeVol = dt.restrict T := map_comap_subtype_coe hT dt
  have hTime : Measure.map positive (dt.restrict T) = timeVol := by
    have hAE : (ι ∘ positive) =ᵐ[dt.restrict T] id := by
      filter_upwards [ae_restrict_mem hT] with t ht
      exact hPosRead t ht
    have hComp : Measure.map ι (Measure.map positive (dt.restrict T)) = Measure.map ι timeVol := by
      rw [Measure.map_map hι.measurable hPos,Measure.map_congr hAE,Measure.map_id,hIncMap]
    have h := congrArg (Measure.comap ι) hComp
    simpa only [hι.comap_map] using h
  have hμ : Measure.map p (dx.restrict Ω) ≪ baseVol :=
    (Measure.absolutelyContinuous_of_le hSpace).trans
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left (n : ℝ≥0∞))
  have hXY : Measurable xy := (hp.comp hsp.measurable).prodMk (hPos.comp hts.measurable)
  have hFull : Measurable full := (hp.comp hsp.measurable).prodMk hts.measurable
  run_tac liftM (recordBoundary "SAME_POSITIVE_TIME_COMAP_AND_TOTALIZED_READ")
  intro E coord hCoord hE
  have hPre : coord ⁻¹' O = T ×ˢ Ω := by
    ext z
    obtain ⟨t,y⟩ := z
    change (1 < ts (coord (t,y)) ∧ sp (coord (t,y)) ∈ Ω) ↔ (t ∈ T ∧ y ∈ Ω)
    rw [(hCoord t y).1,(hCoord t y).2]
    rfl
  have hCutE : MeasurePreserving coord ((dt.restrict T).prod (dx.restrict Ω)) (dv.restrict O) := by
    have h := hE.restrict_preimage hO.measurableSet
    rw [hPre,← Measure.prod_restrict T Ω] at h
    exact h
  let back : V → ℝ × W := fun x => (ts x,sp x)
  have hBackMeas : Measurable back := hts.measurable.prodMk hsp.measurable
  have hInv : back ∘ coord = id := by
    funext z
    obtain ⟨t,y⟩ := z
    exact Prod.ext (hCoord t y).1 (hCoord t y).2
  have hBack : MeasurePreserving back (dv.restrict O) ((dt.restrict T).prod (dx.restrict Ω)) :=
    ⟨hBackMeas,by rw [← hCutE.map_eq,Measure.map_map hBackMeas hCutE.measurable,hInv,Measure.map_id]⟩
  let swapRead : V → W × ℝ := fun x => (sp x,ts x)
  have hSwap : MeasurePreserving swapRead (dv.restrict O) ((dx.restrict Ω).prod (dt.restrict T)) :=
    Measure.measurePreserving_swap.comp hBack
  have hMapXY : Measure.map xy (dv.restrict O) = (Measure.map p (dx.restrict Ω)).prod timeVol := by
    change Measure.map (Prod.map p positive ∘ swapRead) (dv.restrict O) = _
    rw [← Measure.map_map (hp.prodMap hPos) hSwap.measurable,hSwap.map_eq,
      ← Measure.map_prod_map _ _ hp hPos,hTime]
  have hMapFull : Measure.map full (dv.restrict O) =
      (Measure.map p (dx.restrict Ω)).prod (dt.restrict (Ioi 1)) := by
    change Measure.map (Prod.map p id ∘ swapRead) (dv.restrict O) = _
    rw [← Measure.map_map (hp.prodMap measurable_id) hSwap.measurable,hSwap.map_eq,
      ← Measure.map_prod_map _ _ hp measurable_id,Measure.map_id]
  letI : SFinite timeVol := hTime ▸ (inferInstance : SFinite (Measure.map positive (dt.restrict T)))
  have hQXY : Measure.QuasiMeasurePreserving xy (dv.restrict O) (baseVol.prod timeVol) :=
    ⟨hXY,by rw [hMapXY]; exact hμ.prod Measure.AbsolutelyContinuous.rfl⟩
  have hQFull : Measure.QuasiMeasurePreserving full (dv.restrict O) (baseVol.prod dt) :=
    ⟨hFull,by rw [hMapFull]; exact hμ.prod (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)⟩
  refine ⟨hQXY,hQFull,hMapXY,hMapFull,?_⟩
  run_tac liftM (recordBoundary "SAME_JOINT_POSITIVE_AND_FULL_CYLINDER_MEASURE_MAPS")
  intro e U hU hUcompact hSource he heInv hImage A
  let Jac : V → ℝ := fun x => |LinearMap.det (fderiv ℝ (fun z : V => e z) x).toLinearMap|
  let ρ : V → ℝ≥0∞ := fun x => ENNReal.ofReal (Jac x)
  have hData :=
    OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets.the_actual_nonlinear_chart_and_frame_transport_the_same_four_weak_jets
      ℝ ℝ e U hU hUcompact hSource he heInv (fun _ => 0) contDiffOn_const
  obtain ⟨_hImageOpen,hSmooth,hJacPos,hJacMap,_hJets⟩ := hData
  have hUSource : U ⊆ e.source := subset_closure.trans hSource
  have hρ : AEMeasurable ρ (dv.restrict U) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hSmooth.continuousOn.mono hUSource)).aemeasurable hU.measurableSet
  have hρPos : ∀ᵐ x ∂(dv.restrict U), ρ x ≠ 0 := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact (ENNReal.ofReal_pos.mpr (hJacPos x (hUSource hx))).ne'
  have hSourceAC : dv.restrict U ≪ (dv.restrict U).withDensity ρ :=
    withDensity_absolutelyContinuous' hρ hρPos
  have hTargetAC : dv.restrict ((e : V → V) '' U) ≪ dv.restrict O := by
    apply Measure.absolutelyContinuous_of_le
    exact Measure.restrict_mono_set dv (Set.image_subset_iff.mpr hImage)
  have hBranch : Measure.QuasiMeasurePreserving A (dv.restrict U) (dv.restrict O) :=
    hJacMap.quasiMeasurePreserving.mono hSourceAC hTargetAC
  exact ⟨hBranch,hQXY.comp hBranch,hQFull.comp hBranch⟩

run_cmd recordBoundary "SAME_ACTUAL_PHYSICAL_BRANCH_TRANSFERS_BOTH_CYLINDER_NULL_SETS"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualArclengthEndBranchesPreserveCylinderNullSets
