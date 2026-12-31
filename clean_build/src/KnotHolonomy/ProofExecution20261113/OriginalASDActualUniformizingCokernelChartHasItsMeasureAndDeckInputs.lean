import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelHasItsActualFullAxisDistribution
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisBodyPatchesHaveTheirSameActualNormalizedAtoms
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1399:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_27a1c800d6ad_B1399_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


private abbrev E4 := Model 4
private abbrev Color := ASDAdjoint.AdjointModel

private theorem restrict_of_invariant_isometry {U : Set E4}
    (e : E4 ≃ₗᵢ[ℝ] E4) (hpre : (e : E4 → E4) ⁻¹' U = U) :
    MeasurePreserving e ((volume : Measure E4).restrict U) (volume.restrict U) := by
  have hm := e.measurePreserving
  have he : MeasurableEmbedding (e : E4 → E4) := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine ⟨hm.measurable, ?_⟩
  calc
    _ = (Measure.map e volume).restrict U := by rw [he.restrict_map, hpre]
    _ = _ := congrArg (fun m : Measure E4 => m.restrict U) hm.map_eq

private theorem compact_neighborhood_invariant_under_finite_cover
    (Gamma : Subgroup ((E4 ≃ₗᵢ[ℝ] E4) × (Color ≃ₗᵢ[ℝ] Color))) [Fintype Gamma]
    {U : Set E4} (hU : IsOpen U) (hInv : ∀ h : Gamma, MapsTo (h.val.1 : E4 → E4) U U)
    (x : E4) (hx : x ∈ U) :
    ∃ W : Set E4, IsOpen W ∧ x ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
      ∀ h : Gamma, MapsTo (h.val.1 : E4 → E4) W W := by
  let D := ⋂ h : Gamma, (h.val.1 : E4 → E4) ⁻¹' U
  have hD : IsOpen D := isOpen_iInter_of_finite fun h : Gamma => hU.preimage h.val.1.continuous
  have hxD : x ∈ D := mem_iInter.mpr fun h => hInv h hx
  obtain ⟨r,hr,hrD⟩ := Metric.isOpen_iff.mp hD x hxD
  let W := ⋃ h : Gamma, (h.val.1 : E4 → E4) '' Metric.ball x (r/2)
  let Q := ⋃ h : Gamma, (h.val.1 : E4 → E4) '' Metric.closedBall x (r/2)
  have hWOpen : IsOpen W :=
    isOpen_iUnion fun h : Gamma => h.val.1.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hxW : x ∈ W := mem_iUnion.mpr ⟨1, x, Metric.mem_ball_self (half_pos hr), rfl⟩
  have hQ : IsCompact Q := isCompact_iUnion fun h : Gamma =>
    (isCompact_closedBall x (r/2)).image h.val.1.continuous
  have hWQ : W ⊆ Q := iUnion_mono fun _ => image_mono Metric.ball_subset_closedBall
  have hQSub : Q ⊆ U := by
    intro y hy
    obtain ⟨h,z,hz,rfl⟩ := mem_iUnion.mp hy
    have hzD := hrD (Metric.closedBall_subset_ball (half_lt_self hr) hz)
    exact mem_iInter.mp hzD h
  have hClQ := closure_minimal hWQ hQ.isClosed
  refine ⟨W,hWOpen,hxW,hQ.of_isClosed_subset isClosed_closure hClQ,hClQ.trans hQSub,?_⟩
  intro h y hy
  obtain ⟨g,z,hz,rfl⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨h*g,z,hz,rfl⟩

run_cmd recordBoundary "FINITE_DECK_INVARIANT_COMPACT_NEIGHBORHOODS_AND_RESTRICTION"

private theorem actual_local_scalar_lift_respects_deck
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) (T : ASDAdjoint.Section E)
    (k : ℤ) :
    EqOn (fun x : E4 => ASDAdjoint.localLift E C T (ASDAdjoint.deckCoordinates ν k x))
      (fun x => C.isotropy k (ASDAdjoint.localLift E C T x))
      (ASDGeometry.uniformizingSource G ν C.chart) := by
  classical
  intro x hx
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let y := ASDAdjoint.deckCoordinates ν k x
  have hyU : y ∈ ASDGeometry.uniformizingSource G ν C.chart := C.deck_source k x hx
  have hBase := C.deck_base k x hx
  have hOff : y ∈ Z ↔ x ∈ Z := by
    change (y ∈ ASDGeometry.uniformizingSource G ν C.chart ∧
        ASDGeometry.uniformizingMap G ν C.chart y ∉ range (Completion.surfaceMap d)) ↔
      (x ∈ ASDGeometry.uniformizingSource G ν C.chart ∧
        ASDGeometry.uniformizingMap G ν C.chart x ∉ range (Completion.surfaceMap d))
    rw [show ASDGeometry.uniformizingMap G ν C.chart y =
      ASDGeometry.uniformizingMap G ν C.chart x from hBase]
    simp only [hyU,hx,true_and]
  change ASDAdjoint.localLift E C T y = C.isotropy k (ASDAdjoint.localLift E C T x)
  by_cases hxZ : x ∈ Z
  · let z : Z := ⟨x,hxZ⟩
    have hyZ : y ∈ Z := hOff.mpr hxZ
    let w : Z := ⟨y,hyZ⟩
    have hPoint : ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z :=
      Subtype.ext hBase
    have hTransport : T (ASDAdjoint.coverPoint ν C.chart w) =
        hPoint.symm ▸ T (ASDAdjoint.coverPoint ν C.chart z) := by
      generalize ASDAdjoint.coverPoint ν C.chart w = p at hPoint ⊢
      cases hPoint
      rfl
    unfold ASDAdjoint.localLift
    rw [dite_eq_left hyZ,dite_eq_left hxZ]
    exact (congrArg (C.fiberIsometry w) hTransport).trans (C.deck_fibers k z w rfl hPoint _)
  · have hyZ : y ∉ Z := fun hy => hxZ (hOff.mp hy)
    unfold ASDAdjoint.localLift
    rw [dite_eq_right hyZ,dite_eq_right hxZ,map_zero]

run_cmd recordBoundary "ORIGINAL_LOCAL_LIFT_POINTWISE_DECK_FIBER_LAW"

set_option linter.style.haveILetI false in
theorem the_same_actual_cone_cover_preserves_the_native_measure_and_reciprocal_deck_read :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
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
  let ad := ASDAdjoint.AdjointModel;
  let M := Model 4;
  let μ := S.measure;
  let vol := (volume : Measure M);
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  ∀ (hGeom : S.GeometryConditions) (s : Completion.Surface d),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    let mZ := (vol.comap (Subtype.val : Z → M)).withDensity
      (fun z => ENNReal.ofReal (ρ z.val));
    ∀ (Gamma : Subgroup ((M ≃ₗᵢ[ℝ] M) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
      let IsActual := fun (h : Gamma) (j : ℤ) =>
        (∀ x : M, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
        (∀ a : ad, h.val.2 a = C.isotropy j a);
      (∀ h : Gamma, ∃ j : ℤ, IsActual h j) → (∀ j : ℤ, ∃ h : Gamma, IsActual h j) →
      ∀ a : P,
      let ec := originalComplementAdaptedChart G C.chart a;
      Measure.IsOpenPosMeasure mZ ∧ MeasurePreserving pc mZ (μ.restrict ec.target) ∧
      Measure.QuasiMeasurePreserving pc mZ μ ∧
      (∀ k : ℤ,
        MapsTo (ASDAdjoint.deckCoordinates ν k) U U ∧
        MeasurePreserving (ASDAdjoint.deckCoordinates ν k) (vol.restrict U) (vol.restrict U)) ∧
      (∀ x ∈ U, ∃ W : Set M,
        IsOpen W ∧ x ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
        (∀ h : Gamma, MapsTo (h.val.1 : M → M) W W) ∧
        (∀ z : Z, z.val ∈ closure W → pc z ∈ ec.target)) ∧
      ∀ (v₀ u : Tensor) (φLift : M → ℝ),
        (∀ p : P, u p 0 = S.weight p • v₀ p 0) →
        (∀ z : Z, φLift z.val = S.weight (pc z)) →
        (∀ x ∈ U, 0 < φLift x) →
        let raw := ASDAdjoint.localLift E C (fun p => v₀ p 0);
        (∀ k : ℤ, Set.EqOn (fun x : M => raw (ASDAdjoint.deckCoordinates ν k x))
          (fun x => C.isotropy k (raw x)) U) ∧
        ∀ W : Set M, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
          (∀ h : Gamma, MapsTo (h.val.1 : M → M) W W) →
          let phys := (vol.restrict W).withDensity (fun x => ENNReal.ofReal (ρ x));
          let mZW := mZ.restrict ((Subtype.val : Z → M) ⁻¹' W);
          ∀ uG : Lp ad 2 phys,
            (fun z : Z => uG z.val) =ᵐ[mZW] (fun z => C.fiberIsometry z (u (pc z) 0)) →
            raw =ᵐ[phys] (fun x : M => (φLift x)⁻¹ • uG x) := by
  classical
  intro K d ν omega S G P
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
  intro E J ad M μ vol Tensor hGeom s C U Z pc ρ mZ Gamma iGamma IsActual hActual hFromDeck a ec
  have hν : 0 < ν := hGeom.metric.1
  let inc : Z → M := Subtype.val
  let volZ := vol.comap inc
  have hPosVolZ : Measure.IsOpenPosMeasure volZ :=
    Measure.IsOpenPosMeasure.comap vol C.offAxis_open.isOpenEmbedding_subtypeVal
  have hPosZ : Measure.IsOpenPosMeasure mZ := by
    letI : Measure.IsOpenPosMeasure volZ := hPosVolZ
    have hρ : Measurable (fun z : Z => ENNReal.ofReal (ρ z.val)) :=
      ((original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)).measurable.comp
        measurable_subtype_coe).ennreal_ofReal
    have hρpos : ∀ᵐ z : Z ∂volZ, ENNReal.ofReal (ρ z.val) ≠ 0 :=
      ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr
        (original_cone_volume_density_pos hν (S.metricData.surfaceMetrics s) z.val)).ne'
    have hAC : volZ ≪ mZ := withDensity_absolutelyContinuous' hρ.aemeasurable hρpos
    exact hAC.isOpenPosMeasure
  have hMeasure (B : ASDGeometry.AdaptedNormalChart G) (hB : B = S.metricData.normalCharts s) :
      let ZB := ASDAdjoint.OffAxisSource (G := G) ν B
      let eB := originalComplementAdaptedChart G B a
      MeasurePreserving (ASDAdjoint.coverPoint ν B)
        ((vol.comap (Subtype.val : ZB → M)).withDensity (fun z => ENNReal.ofReal (ρ z.val)))
        (μ.restrict eB.target) := by
    subst B
    exact (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,u}
      S hGeom s a).2.1
  have hPres : MeasurePreserving pc mZ (μ.restrict ec.target) :=
    hMeasure C.chart (hGeom.atlasReduction.1 s)
  have hQuasi : Measure.QuasiMeasurePreserving pc mZ μ :=
    hPres.quasiMeasurePreserving.mono_right (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hInv (h : Gamma) : MapsTo (h.val.1 : M → M) U U := by
    obtain ⟨j,hj,_⟩ := hActual h
    intro x hx
    rw [hj x]
    exact C.deck_source j x hx
  have hPre (h : Gamma) : (h.val.1 : M → M) ⁻¹' U = U := by
    ext x
    change (h.val.1 x ∈ U) ↔ x ∈ U
    refine ⟨fun hx => ?_,fun hx => hInv h hx⟩
    have hi := hInv h⁻¹ hx
    change h.val.1.symm (h.val.1 x) ∈ U at hi
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hi
  have hDeck (k : ℤ) : MapsTo (ASDAdjoint.deckCoordinates ν k) U U ∧
      MeasurePreserving (ASDAdjoint.deckCoordinates ν k) (vol.restrict U) (vol.restrict U) := by
    obtain ⟨h,hh,_⟩ := hFromDeck k
    refine ⟨fun x hx => C.deck_source k x hx,?_⟩
    rw [← funext hh]
    exact restrict_of_invariant_isometry h.val.1 (hPre h)
  have hPoint (z : Z) : pc z ∈ ec.target := by
    let N := ASDGeometry.normalUniformizingCoordinates ν
    have hz : N z.val ∈ ec.source := by
      change z.val ∈ ASDGeometry.normalUniformizingCoordinates ν ⁻¹'
        (originalComplementAdaptedChart G C.chart a).source
      rw [original_adapted_chart_normal_cover_preimage]
      exact z.property
    have he : ec (N z.val) = pc z :=
      Subtype.ext (original_complement_adapted_chart_value G C.chart a (N z.val) hz)
    rw [← he]
    exact ec.map_source hz
  run_tac liftM (recordBoundary "SAME_NATIVE_CONE_DENSITY_FULL_SUPPORT_AND_DECK_MEASURE")
  refine ⟨hPosZ,hPres,hQuasi,hDeck,?_,?_⟩
  · intro x hx
    obtain ⟨W,hW,hxW,hComp,hSub,hWInv⟩ :=
      compact_neighborhood_invariant_under_finite_cover Gamma C.uniformizing_open hInv x hx
    exact ⟨W,hW,hxW,hComp,hSub,hWInv,fun z _ => hPoint z⟩
  · intro v₀ uT φLift hWeight hLift hPos raw
    refine ⟨fun k => actual_local_scalar_lift_respects_deck E C (fun p => v₀ p 0) k,?_⟩
    intro W hW hComp hSub hWInv phys mZW uG hRead
    let AX : Set M := {x | ASDGeometry.normalProjection x = 0}
    have hOff : W \ AX ⊆ Z := by
      intro x hx
      change x ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      rw [original_off_axis_source_eq]
      exact ⟨hSub (subset_closure hx.1), hx.2⟩
    have hInclusion : MeasurePreserving inc mZW phys := by
      obtain ⟨_hSmooth,_hPos,_hInvariant,hLocal⟩ :=
        OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
          ν hν (S.metricData.surfaceMetrics s)
      obtain ⟨_hNull,_hNullPhys,_hInvariantMeasure,_hBounds,hIncl⟩ :=
        hLocal Gamma (fun h => by
          obtain ⟨k,hk,_⟩ := hActual h
          exact ⟨k,hk⟩) W hW hComp hWInv
      exact hIncl Z C.offAxis_open.measurableSet hOff
    have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe C.offAxis_open.measurableSet
    have hReadZ : ∀ᵐ z : Z ∂mZW, raw z.val = (φLift z.val)⁻¹ • uG z.val := by
      filter_upwards [hRead, ae_restrict_mem (μ := mZ) (hInc.measurable hW.measurableSet)] with z hz hzW
      have hzU : z.val ∈ U := hSub (subset_closure hzW)
      have hzNonzero : φLift z.val ≠ 0 := (hPos _ hzU).ne'
      have hR : raw z.val = C.fiberIsometry z (v₀ (pc z) 0) := by
        change ASDAdjoint.localLift E C (fun p => v₀ p 0) z.val = _
        unfold ASDAdjoint.localLift
        rw [dite_eq_left z.property]
      have hP : uG z.val = φLift z.val • C.fiberIsometry z (v₀ (pc z) 0) := by
        change uG z.val = C.fiberIsometry z (uT (pc z) 0) at hz
        rw [hz,hWeight,map_smul,hLift]
      change raw z.val = (φLift z.val)⁻¹ • uG z.val
      rw [hR,hP,inv_smul_smul₀ hzNonzero]
    have hReadMap : ∀ᵐ x : M ∂Measure.map inc mZW, raw x = (φLift x)⁻¹ • uG x :=
      hInc.ae_map_iff.mpr hReadZ
    rwa [hInclusion.map_eq] at hReadMap

run_cmd recordBoundary "SAME_PUNCTURED_MEASURE_AND_EXACT_RECIPROCAL_AE_READ"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs
