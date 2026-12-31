import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullCoverH2ControlsTheActualPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCoreJetsAreBoundedOnTheSameCompactPhysicalSlab

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1243:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f57ed6445e07_B1243_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem bound_from_open_neighborhoods
    {M P I : Type*} [TopologicalSpace M] (base : P → M) (F : P → I → ℝ)
    (Q : Set M) (hQ : IsCompact Q)
    (localBound : ∀ x : M, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∃ C > (0 : ℝ), ∀ p : P, base p ∈ O → ∀ j : I, F p j ≤ C) :
    ∃ C > (0 : ℝ), ∀ p : P, base p ∈ Q → ∀ j : I, F p j ≤ C := by
  classical
  choose O hOpen hCenter C hPos hBound using localBound
  have hCover : Q ⊆ ⋃ x : M, O x := fun x _ => Set.mem_iUnion.mpr ⟨x,hCenter x⟩
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover O hOpen hCover
  have hSum : 0 ≤ ∑ x ∈ t, C x := Finset.sum_nonneg fun _ _ => (hPos _).le
  refine ⟨1 + ∑ x ∈ t, C x, by positivity, ?_⟩
  intro p hp j
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht hp)
  obtain ⟨hxt,hxp⟩ := Set.mem_iUnion.mp hx
  have hSingle : C x ≤ ∑ y ∈ t, C y :=
    Finset.single_le_sum (f := C) (fun y _ => (hPos y).le) hxt
  exact (hBound x p hxp j).trans (hSingle.trans (le_add_of_nonneg_left zero_le_one))

private theorem finite_family_compact_bound {V I : Type*} [TopologicalSpace V] [Fintype I]
    (D : Set V) (hD : IsCompact D) (F : I → V → ℝ)
    (hF : ∀ i, ContinuousOn (F i) D) :
    ∃ C > (0 : ℝ), ∀ i x, x ∈ D → F i x ≤ C := by
  classical
  choose c hc using fun i => hD.bddAbove_image (hF i)
  have hSum : 0 ≤ ∑ i, max 0 (c i) := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨1 + ∑ i, max 0 (c i), by positivity, ?_⟩
  intro i x hx
  exact (hc i ⟨x,hx,rfl⟩).trans
    ((le_max_right 0 (c i)).trans
      ((Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)))

private theorem actual_uniformizing_open_image
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (hν : 0 < ν) (C : ASDGeometry.AdaptedNormalChart G)
    (O : Set (Model 4)) (hO : IsOpen O)
    (hOU : O ⊆ ASDGeometry.uniformizingSource G ν C) :
    IsOpen (ASDGeometry.uniformizingMap G ν C '' O) := by
  let B := ASDGeometry.normalUniformizingCoordinates ν
  obtain ⟨_, _, hOpen, _, _⟩ :=
    OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient ν hν
  have hSource : B '' O ⊆ C.chart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hOU hz
  have h := C.chart.isOpen_image_of_subset_source (hOpen O hO) hSource
  change IsOpen ((fun z : Model 4 => C.chart (B z)) '' O)
  rw [← Set.image_image]
  exact h

private theorem cover_ordinary_sum_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U D : Set (Model 4)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    {θ : Model 4 → F} (hθ : ContDiffOn ℝ ∞ θ U) :
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    ∃ C > (0 : ℝ), ∀ z ∈ D,
      ‖θ z‖ + (∑ i : Fin 4, ‖fderiv ℝ θ z (dir i)‖) +
        ∑ i : Fin 4, ∑ j : Fin 4, ‖fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z (dir i)‖ ≤ C := by
  intro dir
  let d1 := fun i z => fderiv ℝ θ z (dir i)
  let d2 := fun i j z => fderiv ℝ (d1 j) z (dir i)
  have h1 (i : Fin 4) : ContDiffOn ℝ ∞ (d1 i) U :=
    (hθ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have h2 (i j : Fin 4) : ContDiffOn ℝ ∞ (d2 i j) U :=
    ((h1 j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  let f := fun z => ‖θ z‖ + (∑ i : Fin 4, ‖d1 i z‖) +
    ∑ i : Fin 4, ∑ j : Fin 4, ‖d2 i j z‖
  have hF : ContinuousOn f U :=
    (hθ.continuousOn.norm.add
      (continuousOn_finsetSum _ fun i _ => (h1 i).continuousOn.norm)).add
      (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ => (h2 i j).continuousOn.norm)
  obtain ⟨B,hB⟩ := hD.bddAbove_image (hF.mono hDU)
  have hMax : 0 ≤ max 0 B := le_max_left _ _
  refine ⟨1 + max 0 B, by positivity, ?_⟩
  intro z hz
  exact (hB ⟨z,hz,rfl⟩).trans ((le_max_right 0 B).trans (le_add_of_nonneg_left zero_le_one))

run_cmd recordBoundary "OPEN_ACTUAL_AXIS_IMAGES_AND_COMPACT_FINITE_BOUNDS_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_core_jets_are_uniformly_bounded_on_actual_compact_subsets :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let M := Completion.Ambient disk;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  S.GeometryConditions → 0 < ν →
  ∀ (Q : Set M), IsCompact Q → ∀ a : Core,
    ∃ C > (0 : ℝ),
      ∀ (p : P), p.val ∈ Q → ∀ j : Fin 3,
        ‖CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a.val.val j.val p‖ ≤ C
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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref b ad μ M Core hGeom hν Q hQ a
  let T := a.val.val
  have hT : CovariantSobolev.SmoothTensor ad T := a.val.property.1
  let jetNorm (p : P) (j : Fin 3) :=
    ‖CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j.val p‖
  let Sunit : ASDSetup.Raw.{u} disk ν omega := { S with weight := fun _ => 1 }
  have hUnitGeometry : Sunit.GeometryConditions :=
    ⟨hGeom.order_admissible, hGeom.metric, hGeom.volume, hGeom.ambient_smooth,
      hGeom.ambient_su2, hGeom.parallelReduction, hGeom.angular, hGeom.normalReference,
      hGeom.ends, hGeom.atlasReduction, hGeom.coverConnection⟩
  have hUnitSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Sunit.weight := contMDiff_const
  have hUnitPos (p : P) : 0 < Sunit.weight p := zero_lt_one
  run_tac liftM (recordBoundary "ORIGINAL_UNWEIGHTED_CORE_TENSOR_AND_GEOMETRY_OPENED")
  have hAxis (s : Completion.Surface disk) :
      ∃ O : Set M, IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
        ∃ C > (0 : ℝ), ∀ p : P, p.val ∈ O → ∀ j : Fin 3, jetNorm p j ≤ C := by
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let coverMap := ASDGeometry.uniformizingMap G ν C.chart
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
    have hAxisData :=
      @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
        K disk ν omega S s
    have hx₀ : x₀ ∈ U := hAxisData.1
    have hcoverCenter : coverMap x₀ = Completion.surfaceMap disk s := hAxisData.2.2.1
    have hOpenU : IsOpen U := C.uniformizing_open
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hOpenU.mem_nhds hx₀)
    let ball := Metric.ball x₀ (r/2)
    let compact := Metric.closedBall x₀ (r/2)
    have hCompact : IsCompact compact := isCompact_closedBall _ _
    have hCompactU : compact ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
    have hSub : ball ⊆ compact := Metric.ball_subset_closedBall
    have hImage : IsOpen (coverMap '' ball) :=
      actual_uniformizing_open_image G ν hν C.chart ball Metric.isOpen_ball (hSub.trans hCompactU)
    have hCenter : Completion.surfaceMap disk s ∈ coverMap '' ball :=
      ⟨x₀,Metric.mem_ball_self (half_pos hr),hcoverCenter⟩
    obtain ⟨θ,hθ,hRead,_⟩ := a.property s
    obtain ⟨A,hA,hPhysical⟩ :=
      @OriginalASDScalarFullCoverH2ControlsTheActualPhysicalJets.actual_full_axis_scalar_cover_controls_the_same_three_physical_jets_on_compacts.{u}
        K disk ν omega S hGeom s compact hCompact hCompactU
    obtain ⟨B,hB,hOrdinary⟩ := cover_ordinary_sum_bounded hOpenU hCompact hCompactU hθ
    refine ⟨coverMap '' ball,hImage,hCenter,A*B,mul_pos hA hB,?_⟩
    intro p hp j
    obtain ⟨z,hz,hzp⟩ := hp
    have hzU := hCompactU (hSub hz)
    have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
      refine ⟨hzU,?_⟩
      change coverMap z ∉ Set.range (Completion.surfaceMap disk)
      rw [hzp]
      exact p.property
    let liftPoint : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z,hzOff⟩
    have hpLift : ASDAdjoint.coverPoint ν C.chart liftPoint = p := Subtype.ext hzp
    have hb := hPhysical T θ hT hθ hRead j liftPoint (hSub hz)
    have hb' := hb.trans (mul_le_mul_of_nonneg_left (hOrdinary z (hSub hz)) hA.le)
    change jetNorm (ASDAdjoint.coverPoint ν C.chart liftPoint) j ≤ A * B at hb'
    rwa [hpLift] at hb'
  run_tac liftM (recordBoundary "SAME_AXIS_LIFT_AND_THREE_JETS_BOUNDED_ON_ACTUAL_OPEN_IMAGE")
  have hRegular (p₀ : P) :
      ∃ O : Set M, IsOpen O ∧ p₀.val ∈ O ∧
        ∃ C > (0 : ℝ), ∀ p : P, p.val ∈ O → ∀ j : Fin 3, jetNorm p j ≤ C := by
    let c := extChartAt (𝓡 4) p₀
    let U := AdjointTensorChartReadout.chartDomain E J p₀
    let bF := stdOrthonormalBasis ℝ ad
    have hRegularData :=
      @OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets.the_actual_regular_frame_recovers_the_same_first_and_second_coordinate_jets.{u}
        K disk ν omega Sunit hUnitGeometry hUnitSmooth hUnitPos p₀
    obtain ⟨hU,hCenter,_,_,_,_,_,_,_,_,hSmoothReads,_⟩ := hRegularData
    have hOpenU : IsOpen U := hU
    have hChartCenter : c p₀ ∈ U := hCenter
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hOpenU.mem_nhds hChartCenter)
    let ball := Metric.ball (c p₀) (r/2)
    let compact := Metric.closedBall (c p₀) (r/2)
    have hCompact : IsCompact compact := isCompact_closedBall _ _
    have hCompactU : compact ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
    have hSub : ball ⊆ compact := Metric.ball_subset_closedBall
    let W := c.source ∩ c ⁻¹' ball
    have hOpenW : IsOpen W :=
      (continuousOn_extChartAt (I := 𝓡 4) p₀).isOpen_inter_preimage
        (isOpen_extChartAt_source p₀) Metric.isOpen_ball
    have hWCenter : p₀ ∈ W := ⟨mem_extChartAt_source p₀,Metric.mem_ball_self (half_pos hr)⟩
    let Tj (j : Fin 3) := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT j.val
    let F (j : Fin 3) := fun z => ‖AdjointTensorChartReadout.localReadout E J g p₀ bF (Tj j) z‖
    obtain ⟨hs0,hs1,hs2,_⟩ := hSmoothReads T hT
    have hF (j : Fin 3) : ContinuousOn (F j) compact := by
      fin_cases j
      · exact hs0.continuousOn.norm.mono hCompactU
      · exact hs1.continuousOn.norm.mono hCompactU
      · exact hs2.continuousOn.norm.mono hCompactU
    obtain ⟨B,hB,hBound⟩ := finite_family_compact_bound compact hCompact F hF
    have hOpenAmbient : IsOpen ((Subtype.val : P → M) '' W) :=
      G.complementOpen.isOpen.isOpenMap_subtype_val W hOpenW
    refine ⟨(Subtype.val : P → M) '' W,hOpenAmbient,⟨p₀,hWCenter,rfl⟩,B,hB,?_⟩
    intro p hp j
    obtain ⟨q,hq,hqp⟩ := hp
    have hpW : p ∈ W := (Subtype.ext hqp : q = p) ▸ hq
    let z := c p
    have hz : z ∈ compact := hSub hpW.2
    have hzU := hCompactU hz
    have hNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC
      E J g p₀ bF b (Tj j) z hzU
    have hid := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g Dref.val b (fun _ => 1) T j.val (c.symm z) (Tj j (c.symm z))
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT j.val (c.symm z)).symm
    simp only [one_smul] at hid
    rw [← hid] at hNorm
    change F j z = jetNorm (c.symm z) j at hNorm
    rw [show c.symm z = p from c.left_inv hpW.1] at hNorm
    calc
      jetNorm p j = F j z := hNorm.symm
      _ ≤ B := hBound j z hz
  run_tac liftM (recordBoundary "SAME_REGULAR_FRAME_READS_BOUND_THE_OLD_PHYSICAL_NORM")
  have hLocal (x : M) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∃ C > (0 : ℝ), ∀ p : P, p.val ∈ O → ∀ j : Fin 3, jetNorm p j ≤ C := by
    by_cases hx : x ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s,rfl⟩ := hx
      exact hAxis s
    · exact hRegular ⟨x,hx⟩
  exact bound_from_open_neighborhoods (Subtype.val : P → M) jetNorm Q hQ hLocal

run_cmd recordBoundary "SAME_ORIGINAL_THREE_JETS_BOUNDED_ON_COMPACT_AMBIENT_SET"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCoreJetsAreBoundedOnTheSameCompactPhysicalSlab
