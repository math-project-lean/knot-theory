import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDParallelTimeFunctionIsSmoothAcrossTheActualFullAxis

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1217:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2885923690d1_B1217_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V4 := Model 4

private theorem smooth_germ_of_scalar_profile {O : Set V4} (hO : IsOpen O)
    {a t : V4 → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ht : ContDiffOn ℝ ∞ t O)
    (he : EqOn a (f ∘ t) O) {x : V4} (hx : x ∈ O) : ContDiffAt ℝ ∞ a x := by
  have hGerm : a =ᶠ[𝓝 x] f ∘ t := by
    filter_upwards [hO.mem_nhds hx] with y hy using he hy
  exact (hf.contDiffAt.comp x ((ht x hx).contDiffAt (hO.mem_nhds hx))).congr_of_eventuallyEq hGerm

private theorem same_scalar_profile_jets {O : Set V4} (hO : IsOpen O)
    {a t : V4 → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ht : ContDiffOn ℝ ∞ t O)
    (he : EqOn a (f ∘ t) O) (Γ : V4 → V4 →L[ℝ] V4 →L[ℝ] V4)
    {x : V4} (hx : x ∈ O)
    (hT : ∀ u v : V4, (fderiv ℝ (fderiv ℝ t) x) u v =
      fderiv ℝ t x (Γ x u v)) :
    ∀ u v : V4,
      fderiv ℝ a x v = deriv f (t x) * fderiv ℝ t x v ∧
      (fderiv ℝ (fderiv ℝ a) x) u v - fderiv ℝ a x (Γ x u v) =
        deriv (deriv f) (t x) * fderiv ℝ t x u * fderiv ℝ t x v := by
  have hTA (y : V4) (hy : y ∈ O) : ContDiffAt ℝ ∞ t y :=
    (ht y hy).contDiffAt (hO.mem_nhds hy)
  have hFirst (y : V4) (hy : y ∈ O) :
      fderiv ℝ a y = deriv f (t y) • fderiv ℝ t y := by
    have hGerm : a =ᶠ[𝓝 y] f ∘ t := by
      filter_upwards [hO.mem_nhds hy] with z hz using he hz
    rw [hGerm.fderiv_eq (𝕜 := ℝ)]
    exact (((hf.differentiable (by simp) (t y)).hasDerivAt).comp_hasFDerivAt y
      ((hTA y hy).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ t) O := ht.fderiv_of_isOpen hO (by simp)
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hp : HasFDerivAt (deriv f ∘ t)
      (deriv (deriv f) (t x) • fderiv ℝ t x) x :=
    ((hf'.differentiable (by simp) (t x)).hasDerivAt).comp_hasFDerivAt x
      ((hTA x hx).differentiableAt (by simp)).hasFDerivAt
  have hdt := ((hD x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hG : fderiv ℝ a =ᶠ[𝓝 x] fun y => deriv f (t y) • fderiv ℝ t y := by
    filter_upwards [hO.mem_nhds hx] with y hy using hFirst y hy
  intro u v
  have hd := (hp.smul hdt.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => deriv f (t y) • fderiv ℝ t y) x =
    deriv f (t x) • fderiv ℝ (fderiv ℝ t) x +
      (deriv (deriv f) (t x) • fderiv ℝ t x).smulRight (fderiv ℝ t x) at hd
  rw [← hG.fderiv_eq (𝕜 := ℝ)] at hd
  have hdv := congrArg (fun (L : V4 →L[ℝ] V4 →L[ℝ] ℝ) => L u v) hd
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul] at hdv
  have hv (w : V4) : fderiv ℝ a x w = deriv f (t x) * fderiv ℝ t x w := by
    rw [hFirst x hx]
    rfl
  refine ⟨hv v,?_⟩
  rw [hdv, hT u v, hv (Γ x u v)]
  ring

run_cmd recordBoundary "EXACT_FIRST_AND_COVARIANT_SECOND_SCALAR_COMPOSITION_RULE"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem the_same_original_end_and_body_cutoffs_have_actual_full_axis_covariant_jets :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := actualCompletedHeight disk;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let χ := fun t : ℝ => Real.sin (angle t);
  let ζ := fun t : ℝ => Real.cos (angle t);
  S.GeometryConditions →
  ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ζ ∧
  (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
  (∀ t : ℝ, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
  (∀ t : ℝ, t ≤ 2 → χ t = 0 ∧ ζ t = 1) ∧
  (∀ t : ℝ, 3 ≤ t → χ t = 1 ∧ ζ t = 0) ∧
  tsupport χ ⊆ Set.Ioi 1 ∧
  tsupport (deriv χ) ⊆ Set.Icc 2 3 ∧ HasCompactSupport (deriv χ) ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e x, 0 ≤ endWeight e x ∧ endWeight e x ≤ 1) ∧
    (∀ x, 0 ≤ bodyWeight x ∧ bodyWeight x ≤ 1) ∧
    (∀ e (z : UnitS3 × Completion.PositiveTime),
      endWeight e (E e z) = χ z.2.val ∧ endWeight (!e) (E e z) = 0 ∧
      bodyWeight (E e z) = ζ z.2.val) ∧
    (∀ (x : M), x ∉ Set.range (E false) ∪ Set.range (E true) →
      bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ (x : M), bodyWeight x ^ 2 + (endWeight false x)^2 + (endWeight true x)^2 = 1) ∧
    tsupport bodyWeight ⊆ {x : M | height x ≤ 3} ∧
    (∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let V := Model 4;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let time := height ∘ F;
      let bodyLift := bodyWeight ∘ F;
      let endLift := fun e => endWeight e ∘ F;
      ContDiffOn ℝ ∞ bodyLift U ∧ (∀ e, ContDiffOn ℝ ∞ (endLift e) U) ∧
      (∀ k : ℤ, Set.EqOn (bodyLift ∘ ASDAdjoint.deckCoordinates ν k) bodyLift U ∧
        ∀ e, Set.EqOn ((endLift e) ∘ ASDAdjoint.deckCoordinates ν k) (endLift e) U) ∧
      (∀ z ∈ U, F z ∉ tsupport bodyWeight → bodyLift z = 0) ∧
      ∀ e : Bool,
        let O := U ∩ F ⁻¹' (E e '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
        ∃ gc : SmoothMetric (n := 4) V,
          let m := fun (x u v : V) =>
            gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
          let H := fun (a : V → ℝ) (x u v : V) =>
            (fderiv ℝ (fderiv ℝ a) x) u v -
              fderiv ℝ a x (originalCoverChristoffelLinear gc x u v);
          (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : V,
            m z.val u v = S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
              (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v)) ∧
          IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
          Set.EqOn (endLift e) (χ ∘ time) O ∧ Set.EqOn bodyLift (ζ ∘ time) O ∧
          ∀ x ∈ O, ∀ u v : V,
            (fderiv ℝ time x v)^2 ≤ m x v v ∧
            fderiv ℝ (endLift e) x v = deriv χ (time x) * fderiv ℝ time x v ∧
            fderiv ℝ bodyLift x v = deriv ζ (time x) * fderiv ℝ time x v ∧
            H (endLift e) x u v =
              deriv (deriv χ) (time x) * fderiv ℝ time x u * fderiv ℝ time x v ∧
            H bodyLift x u v =
              deriv (deriv ζ) (time x) * fderiv ℝ time x u * fderiv ℝ time x v := by
  classical
  intro K disk ν omega S G M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E height angle χ ζ hS
  obtain ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp⟩ :=
    OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles.same_actual_ambient_square_partition_has_exact_separated_end_time_profiles S
  refine ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp,?_⟩
  intro s C V U F time bodyLift endLift
  let O (e : Bool) : Set V := U ∩ F ⁻¹' (E e '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val})
  let Far (e : Bool) : Set M := actualFarAmbient disk e 2
  have hEndData (e : Bool) :=
    OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
      S hS s e
  choose gc hMetric hOpen hTime hDeck hJets using hEndData
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hF : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  have hFar (e : Bool) : IsClosed (Far e) := actualFarAmbient_isClosed disk e 2 (by norm_num)
  have hInO (e : Bool) (x : V) (hU : x ∈ U) (hx : F x ∈ Far e) : x ∈ O e := by
    obtain ⟨p,hp,hval⟩ := (actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) (F x)).mp hx
    exact ⟨hU,⟨p,lt_of_lt_of_le (by norm_num) hp,hval⟩⟩
  have hZero (e : Bool) (x : V) (hx : F x ∉ Far e) : endLift e x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := endWeight e) (fun h => hx (hEndSupp e h))
  have hEqOn (e : Bool) : EqOn (endLift e) (χ ∘ time) (O e) ∧
      EqOn bodyLift (ζ ∘ time) (O e) := by
    have h (x : V) (hx : x ∈ O e) :
        endLift e x = χ (time x) ∧ bodyLift x = ζ (time x) := by
      obtain ⟨p,_,hp⟩ := hx.2
      have htt : time x = p.2.val := by
        change actualCompletedHeight disk (F x) = _
        rw [← hp]
        exact actualCompletedHeight_openEnd disk e p
      have hE := hAtEnd e p
      change endWeight e (F x) = χ (time x) ∧ bodyWeight (F x) = ζ (time x)
      rw [← hp, htt]
      exact ⟨hE.1,hE.2.2⟩
    exact ⟨fun _ hx => (h _ hx).1,fun _ hx => (h _ hx).2⟩
  run_tac liftM (recordBoundary "EXACT_PHYSICAL_END_AND_BODY_PROFILES_ON_THE_SAME_FULL_COVERS")
  have hEndLift (e : Bool) : ContDiffOn ℝ ∞ (endLift e) U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases hfar : F x ∈ Far e
    · exact smooth_germ_of_scalar_profile (hOpen e) hχ (hTime e) (hEqOn e).1 (hInO e x hx hfar)
    · have hW : IsOpen (U ∩ F ⁻¹' (Far e)ᶜ) :=
        hF.isOpen_inter_preimage hU (hFar e).isOpen_compl
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hW.mem_nhds ⟨hx,hfar⟩] with y hy
      exact hZero e y hy.2
  have hBodyLift : ContDiffOn ℝ ∞ bodyLift U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases hfar : F x ∈ Far false ∪ Far true
    · obtain h | h := hfar
      · exact smooth_germ_of_scalar_profile (hOpen false) hζ (hTime false) (hEqOn false).2 (hInO false x hx h)
      · exact smooth_germ_of_scalar_profile (hOpen true) hζ (hTime true) (hEqOn true).2 (hInO true x hx h)
    · have hW : IsOpen (U ∩ F ⁻¹' (Far false ∪ Far true)ᶜ) :=
        hF.isOpen_inter_preimage hU ((hFar false).union (hFar true)).isOpen_compl
      apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hW.mem_nhds ⟨hx,hfar⟩] with y hy
      change bodyWeight (F y) = 1
      have h0 := hZero false y (fun hz => hy.2 (Or.inl hz))
      have h1 := hZero true y (fun hz => hy.2 (Or.inr hz))
      change endWeight false (F y) = 0 at h0
      change endWeight true (F y) = 0 at h1
      apply (sq_eq_sq₀ (hBodyRange (F y)).1 zero_le_one).mp
      simpa [h0,h1] using hSquares (F y)
  have hLiftDeck (k : ℤ) : EqOn (bodyLift ∘ ASDAdjoint.deckCoordinates ν k) bodyLift U ∧
      ∀ e, EqOn ((endLift e) ∘ ASDAdjoint.deckCoordinates ν k) (endLift e) U := by
    refine ⟨?_,?_⟩
    · intro x hx
      exact congrArg bodyWeight (C.deck_base k x hx)
    · intro e x hx
      exact congrArg (endWeight e) (C.deck_base k x hx)
  run_tac liftM (recordBoundary "TRUE_ZERO_AND_ONE_GERMS_GIVE_FULL_AXIS_SMOOTH_LIFTS")
  refine ⟨hBodyLift,hEndLift,hLiftDeck,fun x _ hx => image_eq_zero_of_notMem_tsupport (f := bodyWeight) hx,?_⟩
  intro e
  refine ⟨gc e,?_⟩
  intro m H
  refine ⟨hMetric e,hOpen e,hTime e,(hEqOn e).1,(hEqOn e).2,?_⟩
  intro x hx u v
  let Γ := originalCoverChristoffelLinear (gc e)
  have hParallel (u v : V) :
      (fderiv ℝ (fderiv ℝ time) x) u v = fderiv ℝ time x (Γ x u v) :=
    (hJets e x hx u v).1
  have he := same_scalar_profile_jets (hOpen e) hχ (hTime e) (hEqOn e).1 Γ hx hParallel u v
  have hb := same_scalar_profile_jets (hOpen e) hζ (hTime e) (hEqOn e).2 Γ hx hParallel u v
  exact ⟨(hJets e x hx u v).2,he.1,hb.1,he.2,hb.2⟩
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
