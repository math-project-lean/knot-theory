import KnotHolonomy.ProofExecution20261113.OriginalASDIncomingPhysicalCartanHasItsSameFullAxisParallelLift
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLiteralCutoffCartanHasTheSameSmoothFullCoverRead

universe u

open _root_.Topology
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1448:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1f1a464693f3_B1448_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V4 := Model 4

private theorem eqOn_of_coinciding_on_dense_open {F : Type*} [TopologicalSpace F] [T2Space F]
    {U Ω : Set V4} (hOpen : IsOpen U) (hDense : U ⊆ closure Ω)
    {f g : V4 → F} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hEq : EqOn f g (Ω ∩ U)) :
    EqOn f g U := by
  intro x hx
  have hClose : x ∈ closure (Ω ∩ U) := hOpen.closure_inter ⟨hDense hx,hx⟩
  have hNe : (𝓝[Ω ∩ U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hClose
  have h₁ := (hf x hx).mono (show Ω ∩ U ⊆ U from inter_subset_right)
  have h₂ := (hg x hx).mono (show Ω ∩ U ⊆ U from inter_subset_right)
  have hNear : ∀ᶠ y in 𝓝[Ω ∩ U] x, y ∈ Ω ∩ U := self_mem_nhdsWithin
  exact tendsto_nhds_unique_of_eventuallyEq h₁.tendsto h₂.tendsto
    (hNear.mono fun _ hy => hEq hy)

private theorem glue_ball_reads {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (O Ω : Set V4) (hDense : O ⊆ closure Ω) (read : Ω → F)
    (hLocal : ∀ x ∈ O, ∃ r > (0 : ℝ), ∃ f : V4 → F,
      Metric.ball x r ⊆ O ∧ ContDiffOn ℝ ∞ f (Metric.ball x r) ∧
      (∀ z : Ω, z.val ∈ Metric.ball x r → f z.val = read z) ∧
      (∀ y ∈ Metric.ball x r, ‖f y‖ ≤ 1)) :
    ∃ f : V4 → F, ContDiffOn ℝ ∞ f O ∧ (∀ z : Ω, z.val ∈ O → f z.val = read z) ∧
      (∀ x ∈ O, ‖f x‖ ≤ 1) := by
  classical
  have hLoc (x : O) : ∃ r > (0 : ℝ), ∃ f : V4 → F,
      Metric.ball x.val r ⊆ O ∧ ContDiffOn ℝ ∞ f (Metric.ball x.val r) ∧
      (∀ z : Ω, z.val ∈ Metric.ball x.val r → f z.val = read z) ∧
      (∀ y ∈ Metric.ball x.val r, ‖f y‖ ≤ 1) := hLocal x.val x.property
  choose r hr f hsub hSmooth hRead hBound using hLoc
  let glued : V4 → F := fun x => if hx : x ∈ O then f ⟨x,hx⟩ x else 0
  have hCoherent (a : O) (x : V4) (hx : x ∈ Metric.ball a.val (r a)) :
      glued x = f a x := by
    let b : O := ⟨x,hsub a hx⟩
    let W := Metric.ball b.val (r b) ∩ Metric.ball a.val (r a)
    have hW : IsOpen W := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hWF : W ⊆ Metric.ball b.val (r b) := inter_subset_left
    have hWG : W ⊆ Metric.ball a.val (r a) := inter_subset_right
    have hxW : x ∈ W := ⟨Metric.mem_ball_self (hr b),hx⟩
    have hOn : EqOn (f b) (f a) W := by
      apply eqOn_of_coinciding_on_dense_open (Ω := Ω) hW (hWF.trans ((hsub b).trans hDense))
        ((hSmooth b).continuousOn.mono hWF) ((hSmooth a).continuousOn.mono hWG)
      intro y hy
      let z : Ω := ⟨y,hy.1⟩
      exact (hRead b z hy.2.1).trans (hRead a z hy.2.2).symm
    change (if h : x ∈ O then f ⟨x,h⟩ x else 0) = f a x
    rw [dite_eq_left b.property]
    exact hOn hxW
  refine ⟨glued,?_,?_,?_⟩
  · intro x hx
    let a : O := ⟨x,hx⟩
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball a.val (r a) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr a))
    have hEq : glued =ᶠ[𝓝 x] f a := hNear.mono (hCoherent a)
    have hF : ContDiffAt ℝ ∞ (f a) x :=
      (hSmooth a x (Metric.mem_ball_self (hr a))).contDiffAt hNear
    exact (hF.congr_of_eventuallyEq hEq).contDiffWithinAt
  · intro z hz
    let a : O := ⟨z.val,hz⟩
    have hb : z.val ∈ Metric.ball a.val (r a) := Metric.mem_ball_self (hr a)
    exact (hCoherent a z.val hb).trans (hRead a z hb)
  · intro x hx
    let a : O := ⟨x,hx⟩
    have hb : x ∈ Metric.ball a.val (r a) := Metric.mem_ball_self (hr a)
    rw [hCoherent a x hb]
    exact hBound a x hb

private theorem deck_coordinates_continuous (ν : ℕ) (k : ℤ) :
    Continuous (ASDAdjoint.deckCoordinates ν k) :=
  ASDGeometry.tangentialProjection.continuous.add
    (ASDGeometry.normalInclusion.continuous.comp
      ((KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation
        (ASDAdjoint.deckCircle ν k)).continuous.comp ASDGeometry.normalProjection.continuous))

private theorem same_section_transport {X : Type*} {F : X → Type*}
    (s : ∀ x, F x) {x y : X} (h : x = y) : (h.symm ▸ s y) = s x := by
  cases h
  rfl

private theorem cutoff_zero_germ {A F : Type*} [TopologicalSpace A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {cover : V4 → A} {Λ : A → ℝ} {U : Set V4} (hU : IsOpen U)
    (hc : ContinuousOn cover U) (f : V4 → F) {x : V4} (hx : x ∈ U)
    (h : cover x ∉ tsupport Λ) :
    (fun y => Λ (cover y) • f y) =ᶠ[𝓝 x] 0 := by
  have hz : Λ =ᶠ[𝓝 (cover x)] 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have hNear := ((hc x hx).continuousAt (hU.mem_nhds hx)).tendsto.eventually hz
  filter_upwards [hNear] with y hy
  change Λ (cover y) • f y = 0
  rw [show Λ (cover y) = 0 from hy,zero_smul]

run_cmd recordBoundary "OPEN_OVERLAPS_GLUE_THE_SAME_LITERAL_CARTAN_READS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_original_cutoff_cartan_and_its_weighted_normalization_lift_smoothly_on_the_same_cover :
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
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      ∃ Λ : Completion.Ambient disk → ℝ,
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Λ ∧
        (∀ z : cyl, Λ (em false z) = Real.smoothTransition (z.2.val-2)) ∧
        tsupport Λ ⊆ (em false '' {z : cyl | 2 ≤ z.2.val}) ∧ (∀ q : P, Λ q.val = χ q) ∧
        ∀ s : Completion.Surface disk,
          let C := S.atlas.charts s;
          let V := Model 4;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
          let pc := fun z : Ω => ASDAdjoint.coverPoint ν C.chart z;
          let cover := ASDGeometry.uniformizingMap G ν C.chart;
          let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
          let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
          ∃ u : V → F,
            ContDiffOn ℝ ∞ u U ∧
            (∀ z : Ω, u z.val = e (C.fiberIsometry z (cR (pc z) 0))) ∧
            (∀ x ∈ U, ‖u x‖ ≤ 1) ∧
            (∀ x ∈ U, cover x ∉ tsupport Λ → u =ᶠ[𝓝 x] 0) ∧
            (∀ (k : ℤ) (x : V), x ∈ U →
              u (ASDAdjoint.deckCoordinates ν k x) = e (C.isotropy k (e.symm (u x)))) ∧
            ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
              (∀ z : Ω, w z.val = S.weight (pc z)) →
              let θ := fun x : V => (w x)⁻¹ • u x;
              ContDiffOn ℝ ∞ θ U ∧ (∀ z : Ω, θ z.val =
                e (C.fiberIsometry z (((S.weight (pc z))⁻¹) • cR (pc z) 0)))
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
  intro E g Dref ad hGeom cyl em off region readTime hOpen hDis hRegion hTimeRead ζ hζ hζPar χ cR
  obtain ⟨steps,_,hProfiles,hCut,_⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region readTime hOpen hDis hRegion hTimeRead
  let Λ : Completion.Ambient disk → ℝ := steps false 2
  have hTwo : (1 : ℝ) < 2 := by norm_num
  obtain ⟨hΛSmooth,hΛEnd,hΛSupport⟩ := hProfiles false 2 hTwo
  have hCutSupport : tsupport (fun q : P => Λ q.val) ⊆ region false := (hCut false 2 hTwo).2.1
  have hΛRead (q : P) : Λ q.val = χ q := by
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,hzt,hVal⟩ := (hRegion false q).mp hq
      have hqVal : em false z = q.val := congrArg Subtype.val hVal
      have ht : readTime false q = z.2.val := hVal ▸ hTimeRead false z hz hzt
      change Λ q.val = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
      rw [ite_eq_left hq,ht,← hqVal]
      exact hΛEnd z
    · change Λ q.val = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
      rw [ite_eq_right hq]
      exact image_eq_zero_of_notMem_tsupport (f := fun p : P => Λ p.val) (fun hs => hq (hCutSupport hs))
  refine ⟨Λ,hΛSmooth,hΛEnd,hΛSupport,hΛRead,?_⟩
  intro s C V U Ω pc cover F e
  let O : Set V := U ∩ cover ⁻¹' (em false '' {z : cyl | 1 < z.2.val})
  let time : V → ℝ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk ∘ cover
  obtain ⟨_,_,hO,hTime,hExtend⟩ :=
    OriginalASDIncomingPhysicalCartanHasItsSameFullAxisParallelLift.the_actual_incoming_cartan_section_extends_with_its_same_full_axis_equation
      S hGeom (region false) (hOpen false) (hRegion false) s
  have hOpenU : IsOpen U := C.uniformizing_open
  have hCover : ContinuousOn cover U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  have hDenseU : U ⊆ closure Ω := original_off_axis_cover_dense ν C.chart
  have hOU : O ⊆ U := inter_subset_left
  let read (z : Ω) : F := e (C.fiberIsometry z (ζ (pc z) 0))
  have hLocal (x : V) (hx : x ∈ O) : ∃ r > (0 : ℝ), ∃ f : V → F, Metric.ball x r ⊆ O ∧
      ContDiffOn ℝ ∞ f (Metric.ball x r) ∧ (∀ z : Ω, z.val ∈ Metric.ball x r → f z.val = read z) ∧
      ∀ y ∈ Metric.ball x r, ‖f y‖ ≤ 1 := by
    obtain ⟨a,ha,haO⟩ := Metric.isOpen_iff.mp hO x hx
    let r := a / 2
    have hr : 0 < r := half_pos ha
    have hClose : Metric.closedBall x r ⊆ O :=
      (Metric.closedBall_subset_ball (half_lt_self ha)).trans haO
    obtain ⟨L,Kbound,hK,hf⟩ := hExtend x r hr hClose
    obtain ⟨f,_,hFs,hFr,hFn,_⟩ := hf ζ hζ hζPar
    exact ⟨r,hr,f,Metric.ball_subset_closedBall.trans hClose,hFs,hFr,hFn⟩
  obtain ⟨cartan,hCartanSmooth,hCartanRead,hCartanNorm⟩ :=
    glue_ball_reads O Ω (hOU.trans hDenseU) read hLocal
  run_tac liftM (recordBoundary "SAME_CARTAN_READS_GLUE_OVER_THE_OPEN_INCOMING_COVER")
  have hΛOn : EqOn (Λ ∘ cover) (fun x => Real.smoothTransition (time x - 2)) O := by
    intro x hx
    obtain ⟨p,_,hp⟩ := hx.2
    change Λ (cover x) = Real.smoothTransition
      (KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk (cover x) - 2)
    rw [← hp]
    have ht : KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk
        (em false p) = p.2.val :=
      KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight_openEnd disk false p
    rw [ht]
    exact hΛEnd p
  have hNoSupport (x : V) (hx : x ∈ U) (hn : x ∉ O) : cover x ∉ tsupport Λ := by
    intro hs
    obtain ⟨p,hp,hVal⟩ := hΛSupport hs
    exact hn ⟨hx,p,hTwo.trans_le hp,hVal⟩
  have hΛOnSmooth : ContDiffOn ℝ ∞ (Λ ∘ cover) O := by
    have hs : ContDiffOn ℝ ∞ (fun x => Real.smoothTransition (time x - 2)) O :=
      Real.smoothTransition.contDiff.comp_contDiffOn (hTime.sub contDiffOn_const)
    exact hs.congr hΛOn
  have hΛOnBound (x : V) (hx : x ∈ O) : 0 ≤ Λ (cover x) ∧ Λ (cover x) ≤ 1 := by
    have hv : Λ (cover x) = Real.smoothTransition (time x - 2) := hΛOn hx
    rw [hv]
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  let u : V → F := fun x => Λ (cover x) • cartan x
  have hZeroGerm (x : V) (hx : x ∈ U) (hn : cover x ∉ tsupport Λ) :
      u =ᶠ[𝓝 x] 0 := cutoff_zero_germ hOpenU hCover cartan hx hn
  have hSmoothO : ContDiffOn ℝ ∞ u O := hΛOnSmooth.smul hCartanSmooth
  have hSmooth : ContDiffOn ℝ ∞ u U := by
    intro x hx
    by_cases ho : x ∈ O
    · exact ((hSmoothO x ho).contDiffAt (hO.mem_nhds ho)).contDiffWithinAt
    · have h0 : ContDiffAt ℝ ∞ (0 : V → F) x := contDiffAt_const
      exact (h0.congr_of_eventuallyEq (hZeroGerm x hx (hNoSupport x hx ho))).contDiffWithinAt
  have hNorm (x : V) (hx : x ∈ U) : ‖u x‖ ≤ 1 := by
    by_cases ho : x ∈ O
    · change ‖Λ (cover x) • cartan x‖ ≤ 1
      rw [norm_smul,Real.norm_of_nonneg (hΛOnBound x ho).1]
      exact (mul_le_mul (hΛOnBound x ho).2 (hCartanNorm x ho) (norm_nonneg (cartan x)) zero_le_one).trans_eq
        (one_mul (1 : ℝ))
    · rw [(hZeroGerm x hx (hNoSupport x hx ho)).eq_of_nhds]
      exact (norm_zero.trans_le zero_le_one)
  have hRead (z : Ω) : u z.val = e (C.fiberIsometry z (cR (pc z) 0)) := by
    have hval : Λ (cover z.val) = χ (pc z) := hΛRead (pc z)
    have hc : cR (pc z) 0 = χ (pc z) • ζ (pc z) 0 := rfl
    change Λ (cover z.val) • cartan z.val = _
    rw [hval,hc,map_smul,map_smul]
    by_cases hzO : z.val ∈ O
    · exact congrArg (fun a : F => χ (pc z) • a) (hCartanRead z hzO)
    · have h0 := image_eq_zero_of_notMem_tsupport (hNoSupport z.val z.property.1 hzO)
      have hχ : χ (pc z) = 0 := hval.symm.trans h0
      simp only [hχ,zero_smul]
  run_tac liftM (recordBoundary "LITERAL_STEP_HAS_ITS_SMOOTH_AND_ZERO_COVER_GERMS")
  refine ⟨u,hSmooth,hRead,hNorm,hZeroGerm,?_,?_⟩
  · intro k
    let Rk := ASDAdjoint.deckCoordinates ν k
    let Jk : F ≃ₗᵢ[ℝ] F := e.symm.trans ((C.isotropy k).trans e)
    have hMapU : MapsTo Rk U U := fun x hx => C.deck_source k x hx
    have hL : ContinuousOn (u ∘ Rk) U :=
      hSmooth.continuousOn.comp (deck_coordinates_continuous ν k).continuousOn hMapU
    have hR : ContinuousOn (Jk ∘ u) U := Jk.continuous.comp_continuousOn hSmooth.continuousOn
    have hDeck : EqOn (u ∘ Rk) (Jk ∘ u) U := by
      apply eqOn_of_coinciding_on_dense_open (Ω := Ω) hOpenU hDenseU hL hR
      intro x hx
      let z : Ω := ⟨x,hx.1⟩
      have hBase : cover (Rk x) = cover x := C.deck_base k x hx.2
      have hw : Rk x ∈ Ω := by
        refine ⟨hMapU hx.2,?_⟩
        change cover (Rk x) ∉ Set.range (Completion.surfaceMap disk)
        rw [hBase]
        exact z.property.2
      let w : Ω := ⟨Rk x,hw⟩
      have hPc : pc w = pc z := Subtype.ext hBase
      have hFib := C.deck_fibers k z w rfl hPc (cR (pc z) 0)
      rw [same_section_transport (fun q => cR q 0) hPc] at hFib
      change u w.val = Jk (u z.val)
      rw [hRead w,hRead z]
      change e (C.fiberIsometry w (cR (pc w) 0)) =
        e (C.isotropy k (e.symm (e (C.fiberIsometry z (cR (pc z) 0)))))
      rw [LinearIsometryEquiv.symm_apply_apply,hFib]
    exact hDeck
  · intro w hw hwPos hwRead θ
    have hInv : ContDiffOn ℝ ∞ (fun x => (w x)⁻¹) U := hw.inv fun x hx => (hwPos x hx).ne'
    refine ⟨hInv.smul hSmooth,?_⟩
    intro z
    change (w z.val)⁻¹ • u z.val = _
    rw [hwRead z,hRead z,map_smul,map_smul]

run_cmd recordBoundary "GLUED_LITERAL_CUTOFF_DECK_EQUIVARIANCE_AND_WEIGHTED_READ"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLiteralCutoffCartanHasTheSameSmoothFullCoverRead
