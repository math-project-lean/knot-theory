import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarChartsGiveActualNestedBodySupports
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1214:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private def axisFixedName : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient 0).append
    `KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.uniformizer_fixes_axis

-- Axis fixing holds at every ν in the original atlas, including the literal Raw type.
local macro "sameUniformizerFixesAxis" : term => pure (Lean.mkIdent axisFixedName)

private theorem axis_coordinates_zero (x : Model 4) (hx : ASDGeometry.normalProjection x = 0) :
    x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · have h := congrArg (fun v : Model 2 => v (0 : Fin 2)) hx
    simpa [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left] using h
  · have h := congrArg (fun v : Model 2 => v (1 : Fin 2)) hx
    simpa [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left] using h

set_option linter.style.haveILetI false in
private theorem smooth_same_uniformizing_read
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) (ν : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ f : Completion.Ambient d → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f →
      (∀ x ∈ tsupport f, x ∉ Set.range (Completion.surfaceMap d)) →
      ContDiffOn ℝ ∞ (f ∘ ASDGeometry.uniformizingMap G ν C) (ASDGeometry.uniformizingSource G ν C) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro f hf hSupp z hz
  by_cases hAxis : ASDGeometry.normalProjection z = 0
  · let Gν := ASDGeometry.normalUniformizingCoordinates ν
    let F := ASDGeometry.uniformizingMap G ν C
    have hFix : Gν z = z := sameUniformizerFixesAxis ν hAxis
    have hMap : Gν z ∈ C.chart.source := hz
    have hzC : z ∈ C.chart.source := hFix ▸ hMap
    have hSurface : F z ∈ Set.range (Completion.surfaceMap d) := by
      change C.chart (Gν z) ∈ Set.range (Completion.surfaceMap d)
      rw [hFix]
      exact (C.surface_iff z hzC).2 (axis_coordinates_zero z hAxis)
    have hOutside : F z ∉ tsupport f := fun h => hSupp _ h hSurface
    have hC : ContinuousAt F z :=
      ((C.chart.continuousOn _ hMap).continuousAt (C.chart.open_source.mem_nhds hMap)).comp
        (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousAt
    have hZero : f =ᶠ[𝓝 (F z)] (fun _ => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp hOutside
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hZero.comp_tendsto hC)).contDiffWithinAt
  · exact ((hf.contMDiffAt).comp z
      (ASDGeometry.uniformizingMap_contMDiffAt G ν C hz hAxis)).contDiffAt.contDiffWithinAt

run_cmd recordBoundary "FULL_AXIS_ZERO_GERM_CHECKED"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem same_regular_chart_yields_nested_physical_bumps_with_every_actual_native_lift :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let toAmbient := (Subtype.val : P → M) ∘ c.symm;
    ∀ (W : Set M) (U : Set V), IsOpen W → p.val ∈ W → IsOpen U → c p ∈ U →
    ∃ (Q : Set V) (χ η : V → ℝ) (Φ Ψ : M → ℝ) (Plate : Set M),
      let Aχ := toAmbient '' tsupport χ;
      let Aη := toAmbient '' tsupport η;
      IsCompact Q ∧ Q ⊆ c.target ∩ U ∧ toAmbient '' Q ⊆ W ∧
      ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
      (∀ z : V, χ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
      tsupport χ ⊆ interior {z : V | η z = 1} ∧ tsupport η ⊆ interior Q ∧ tsupport χ ⊆ interior Q ∧
      IsCompact Aχ ∧ IsCompact Aη ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Ψ ∧
      (∀ x : M, Φ x ∈ Icc (0 : ℝ) 1 ∧ Ψ x ∈ Icc (0 : ℝ) 1) ∧
      tsupport Φ ⊆ Aχ ∧ tsupport Ψ ⊆ Aη ∧
      (∀ q : P, q ∈ c.source → Φ q.val = χ (c q) ∧ Ψ q.val = η (c q)) ∧
      IsOpen Plate ∧ p.val ∈ Plate ∧ Plate ⊆ Aχ ∧ (∀ x ∈ Plate, Φ x = 1) ∧
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let Us := ASDGeometry.uniformizingSource G ν C.chart;
        let F := ASDGeometry.uniformizingMap G ν C.chart;
        let lift := fun u : M → ℝ => u ∘ F;
        ContDiffOn ℝ ∞ (lift Φ) Us ∧ ContDiffOn ℝ ∞ (lift Ψ) Us ∧
        (∀ k : ℤ, Set.EqOn ((lift Φ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Φ) Us ∧
          Set.EqOn ((lift Ψ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Ψ) Us) ∧
        ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          lift Φ z.val = Φ (ASDAdjoint.coverPoint ν C.chart z).val ∧
          lift Ψ z.val = Ψ (ASDAdjoint.coverPoint ν C.chart z).val := by
  classical
  intro K disk ν omega S G M P V
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p c toAmbient W U hW hpW hU hpU
  have hSource : p ∈ c.source := mem_extChartAt_source (I := 𝓡 4) p
  have hTarget : IsOpen c.target := isOpen_extChartAt_target p
  have hy : c p ∈ c.target := c.map_source hSource
  have hToAmbient : ContinuousOn toAmbient c.target :=
    continuous_subtype_val.comp_continuousOn (continuousOn_extChartAt_symm p)
  have hpIm : toAmbient (c p) = p.val := congrArg Subtype.val (c.left_inv hSource)
  have hNeighborhood : ((c.target ∩ U) ∩ toAmbient ⁻¹' W) ∈ 𝓝 (c p) :=
    inter_mem (inter_mem (hTarget.mem_nhds hy) (hU.mem_nhds hpU))
      ((hToAmbient _ hy).continuousAt (hTarget.mem_nhds hy) (hW.mem_nhds (hpIm.symm ▸ hpW)))
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp hNeighborhood
  let Q : Set V := Metric.closedBall (c p) (R/2)
  have hQ : Q ⊆ (c.target ∩ U) ∩ toAmbient ⁻¹' W :=
    (Metric.closedBall_subset_ball (show R/2 < R by linarith)).trans hBall
  have hQW : toAmbient '' Q ⊆ W := image_subset_iff.mpr fun _ hx => (hQ hx).2
  have hχBall : Metric.closedBall (c p) (R/8) ⊆ c.target :=
    fun _ hx => (hQ (Metric.closedBall_subset_closedBall (show R/8 ≤ R/2 by linarith) hx)).1.1
  have hηBall : Metric.closedBall (c p) (R/3) ⊆ c.target :=
    fun _ hx => (hQ (Metric.closedBall_subset_closedBall (show R/3 ≤ R/2 by linarith) hx)).1.1
  let fχ : SmoothBumpFunction (𝓡 4) p :=
    ⟨⟨R/16,R/8,by positivity,by linarith⟩,fun _ hx => hχBall hx.1⟩
  let fη : SmoothBumpFunction (𝓡 4) p :=
    ⟨⟨R/4,R/3,by positivity,by linarith⟩,fun _ hx => hηBall hx.1⟩
  let χ : V → ℝ := fχ.toContDiffBump
  let η : V → ℝ := fη.toContDiffBump
  have hχsupp : tsupport χ = Metric.closedBall (c p) (R/8) := fχ.toContDiffBump.tsupport_eq
  have hηsupp : tsupport η = Metric.closedBall (c p) (R/3) := fη.toContDiffBump.tsupport_eq
  have hχQ : tsupport χ ⊆ interior Q := by
    rw [hχsupp]
    exact (Metric.closedBall_subset_ball (show R/8 < R/2 by linarith)).trans
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  have hηQ : tsupport η ⊆ interior Q := by
    rw [hηsupp]
    exact (Metric.closedBall_subset_ball (show R/3 < R/2 by linarith)).trans
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  have hNested : tsupport χ ⊆ interior {z : V | η z = 1} := by
    rw [hχsupp]
    refine (Metric.closedBall_subset_ball (show R/8 < R/4 by linarith)).trans ?_
    exact interior_maximal (fun z hz => fη.toContDiffBump.one_of_mem_closedBall
      (Metric.ball_subset_closedBall hz)) Metric.isOpen_ball
  let extension (f : SmoothBumpFunction (𝓡 4) p) : M → ℝ :=
    Function.extend (Subtype.val : P → M) (fun q => f q) 0
  have hExt (f : SmoothBumpFunction (𝓡 4) p) :
      IsCompact (toAmbient '' tsupport (f.toContDiffBump : V → ℝ)) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (extension f) ∧
      (∀ x : M, (extension f) x ∈ Icc (0 : ℝ) 1) ∧
      tsupport (extension f) ⊆ toAmbient '' tsupport (f.toContDiffBump : V → ℝ) ∧
      (∀ q : P, q ∈ c.source → (extension f) q.val = f.toContDiffBump (c q)) := by
    have hR : Set.range (𝓡 4 : V → V) = Set.univ := by
      rw [modelWithCornersSelf_coe, Set.range_id]
    have hfTarget : tsupport (f.toContDiffBump : V → ℝ) ⊆ c.target := by
      rw [f.toContDiffBump.tsupport_eq,← inter_univ (Metric.closedBall (c p) f.rOut),← hR]
      exact f.closedBall_subset
    have hfComp : IsCompact (tsupport (f.toContDiffBump : V → ℝ)) :=
      f.toContDiffBump.hasCompactSupport
    have hfP : tsupport (f : P → ℝ) ⊆ c.symm '' tsupport (f.toContDiffBump : V → ℝ) := by
      rw [f.toContDiffBump.tsupport_eq]
      simpa only [hR,inter_univ] using f.tsupport_subset_symm_image_closedBall
    have hfM : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (extension f) :=
      ContMDiff.extend_zero (U := G.complementOpen) f.hasCompactSupport f.contMDiff
    have hfMS : tsupport (extension f) ⊆ (Subtype.val : P → M) '' tsupport (f : P → ℝ) :=
      f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val
    have hRead (q : P) : extension f q.val = f q :=
      Subtype.val_injective.extend_apply _ _ q
    refine ⟨hfComp.image_of_continuousOn (hToAmbient.mono hfTarget),hfM,?_,?_,?_⟩
    · intro x
      by_cases hx : x ∈ Set.range (Subtype.val : P → M)
      · obtain ⟨q,rfl⟩ := hx
        rw [hRead q]
        exact f.mem_Icc
      · have hZero : extension f x = 0 := Function.extend_apply' _ _ _ hx
        rw [hZero]
        exact ⟨le_rfl,zero_le_one⟩
    · intro x hx
      obtain ⟨q,hq,hqx⟩ := hfMS hx
      obtain ⟨z,hz,hzq⟩ := hfP hq
      refine ⟨z,hz,?_⟩
      change (c.symm z).val = x
      exact (congrArg Subtype.val hzq).trans hqx
    · intro q hq
      exact (hRead q).trans (f.eqOn_source (by simpa only [← extChartAt_source (𝓡 4)] using hq))
  let Φ : M → ℝ := extension fχ
  let Ψ : M → ℝ := extension fη
  obtain ⟨hAχ,hΦ,hΦrange,hΦsupp,hΦread⟩ := hExt fχ
  obtain ⟨hAη,hΨ,hΨrange,hΨsupp,hΨread⟩ := hExt fη
  let Plate : Set M := (Subtype.val : P → M) '' (c.source ∩ c ⁻¹' Metric.ball (c p) (R/16))
  have hPlate : IsOpen Plate :=
    G.complementOpen.2.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_extChartAt_preimage' p Metric.isOpen_ball)
  have hpPlate : p.val ∈ Plate := ⟨p,⟨hSource,Metric.mem_ball_self (by positivity)⟩,rfl⟩
  have hPlateA : Plate ⊆ toAmbient '' tsupport χ := by
    rintro _ ⟨q,⟨hq,hqB⟩,rfl⟩
    refine ⟨c q,?_,congrArg Subtype.val (c.left_inv hq)⟩
    rw [hχsupp]
    exact Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show R/16 ≤ R/8 by linarith) hqB)
  have hPlateOne : ∀ x ∈ Plate, Φ x = 1 := by
    rintro _ ⟨q,⟨hq,hqB⟩,rfl⟩
    exact (hΦread q hq).trans (fχ.toContDiffBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hqB))
  run_tac liftM (recordBoundary "SAME_PHYSICAL_AND_COORDINATE_SUPPORTS")
  refine ⟨Q,χ,η,Φ,Ψ,Plate,isCompact_closedBall (c p) (R/2),fun x hx => (hQ hx).1,hQW,
    fχ.toContDiffBump.contDiff,fη.toContDiffBump.contDiff,?_,hNested,hηQ,hχQ,
    hAχ,hAη,hΦ,hΨ,fun x => ⟨hΦrange x,hΨrange x⟩,hΦsupp,hΨsupp,
    fun q hq => ⟨hΦread q hq,hΨread q hq⟩,hPlate,hpPlate,hPlateA,hPlateOne,?_⟩
  · intro z
    exact ⟨⟨fχ.toContDiffBump.nonneg,fχ.toContDiffBump.le_one⟩,
      ⟨fη.toContDiffBump.nonneg,fη.toContDiffBump.le_one⟩⟩
  · intro s C Us F lift
    have hDisj {D : Set V} : ∀ x ∈ toAmbient '' D, x ∉ Set.range (Completion.surfaceMap disk) := by
      rintro _ ⟨z,_,rfl⟩
      exact (c.symm z).property
    refine ⟨smooth_same_uniformizing_read G ν C.chart Φ hΦ
      (fun x hx => hDisj x (hΦsupp hx)),
      smooth_same_uniformizing_read G ν C.chart Ψ hΨ
      (fun x hx => hDisj x (hΨsupp hx)),?_,?_⟩
    · intro k
      exact ⟨fun z hz => congrArg Φ (C.deck_base k z hz),
        fun z hz => congrArg Ψ (C.deck_base k z hz)⟩
    · intro z
      exact ⟨rfl,rfl⟩

run_cmd recordBoundary "SAME_AMBIENT_BUMPS_ON_EVERY_FULL_AXIS_CHART"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads
