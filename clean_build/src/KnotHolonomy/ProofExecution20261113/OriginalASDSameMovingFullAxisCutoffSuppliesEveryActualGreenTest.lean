import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientTimeCutoffsHaveCompactSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestHasActualDeletedAxisH1Approximants

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1367:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_95c7322cf85d_B1367_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private theorem profile_smoothOn_cover {A V : Type*} [TopologicalSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → A} {U O : Set V} (hU : IsOpen U) (hF : ContinuousOn F U)
    (hO : IsOpen O) {time : V → ℝ} (hTime : ContDiffOn ℝ ∞ time O)
    {w : A → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hRead : EqOn (w ∘ F) (f ∘ time) O)
    (hSupported : ∀ x ∈ U, F x ∈ tsupport w → x ∈ O) :
    ContDiffOn ℝ ∞ (w ∘ F) U := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hw : F x ∈ tsupport w
  · have hxO := hSupported x hx hw
    have hO' := hO.mem_nhds hxO
    apply (hf.contDiffAt.comp x ((hTime x hxO).contDiffAt hO')).congr_of_eventuallyEq
    filter_upwards [hO'] with y hy using hRead hy
  · have hW : IsOpen (U ∩ F ⁻¹' (tsupport w)ᶜ) :=
      hF.isOpen_inter_preimage hU (isClosed_tsupport w).isOpen_compl
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds ⟨hx,hw⟩] with y hy
    exact image_eq_zero_of_notMem_tsupport (f := w) hy.2

run_cmd recordBoundary "CLOSED_AMBIENT_SUPPORT_GIVES_SMOOTH_COVER_GERMS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data :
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
  let ab := Completion.Ambient disk;
  let cyl := UnitS3 × Completion.PositiveTime;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let φstep := Real.smoothTransition;
  let d := fun (u : P → ℝ) (q : P) => mvfderiv (𝓡 4) u q;
  let off := fun e z => endMap e z ∉ Set.range (Completion.surfaceMap disk);
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
      (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∃ Λ : Bool → ℝ → ab → ℝ,
      (∃ p₀ : UnitS3, ∀ t : Completion.PositiveTime, off false (p₀,t)) ∧
      (∀ e a, 1 < a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (Λ e a) ∧
        (∀ (z : cyl), Λ e a (endMap e z) = φstep (z.2.val-a)) ∧
        tsupport (Λ e a) ⊆ (endMap e '' {z : cyl | a ≤ z.2.val})) ∧
      let cut := fun e a (q : P) => Λ e a q.val;
      let χ := fun (n : ℕ) (q : P) => 1 - cut false (3+(n : ℝ)) q - cut true (3+(n : ℝ)) q;
      (∀ e a, 1 < a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (cut e a) ∧ tsupport (cut e a) ⊆ region e ∧
        (∀ q, 0 ≤ cut e a q ∧ cut e a q ≤ 1) ∧
        (∀ q ∈ region e, r e q ≤ a → cut e a q = 0) ∧
        (∀ q ∈ region e, a+1 ≤ r e q → cut e a q = 1) ∧
        ∀ (z : cyl) (hz : off e z), 1 < z.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel z,
            d (cut e a) (ASDGeometry.endPoint G e z hz) (ASDGeometry.endVector G e z hz v) =
              deriv φstep (z.2.val-a) * v.2) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) ∧
        (∀ q, 0 ≤ χ n q ∧ χ n q ≤ 1) ∧
        (∀ e q, q ∈ region e → r e q ≤ 3+(n : ℝ) → χ n q = 1) ∧
        (∀ e q, q ∈ region e → 4+(n : ℝ) ≤ r e q → χ n q = 0) ∧
        (∀ q, (∀ e, ¬ (q ∈ region e ∧ r e q ∈ Set.Icc (3+(n : ℝ)) (4+(n : ℝ)))) →
          d (χ n) q = 0)) ∧
      (∀ q, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 q] (fun _ => 1)) ∧
      (∃ B > (0 : ℝ), ∀ n q (v : TangentSpace (𝓡 4) q),
        g.tensor q v v = 1 → |d (χ n) q v| ≤ B) ∧
      (let χA := fun (n : ℕ) (x : ab) =>
        1 - Λ false (3+(n : ℝ)) x - Λ true (3+(n : ℝ)) x;
      ∀ n : ℕ,
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χA n) ∧ HasCompactSupport (χA n) ∧
        (∀ s : Completion.Surface disk,
          let C := S.atlas.charts s;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          let F := ASDGeometry.uniformizingMap G ν C.chart;
          let lift := χA n ∘ F;
          ContDiffOn ℝ ∞ lift U ∧
          ∀ j : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν j) lift U) ∧
        (∀ i : Fin 4, Measurable (fun q : P => d (χ n) q (CovariantSobolev.metricFrame g q i))) ∧
        (∀ e (z : cyl), endMap e z ∈ tsupport (χA n) → z.2.val ≤ 4 + (n : ℝ))) ∧
      ∀ ζ : ASDAdjoint.CovariantTensor S.bundle 0,
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ i : Fin 4,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q
            ![CovariantSobolev.tangentFrame q i] = 0) →
        let cR := fun q : P => cut false 2 q • ζ q;
        CovariantSobolev.SmoothTensor ad cR ∧
        (∀ q ∉ region false, ∀ᶠ x in 𝓝 q, cR x = 0) ∧
        (∀ q ∈ region false, 3 ≤ r false q → cR q = ζ q) ∧
        ∀ q : P, ∀ v : TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val cR 1 q ![v] =
            d (cut false 2) q v • ζ q 0
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro ab cyl endMap g ad φstep d off Tan TanMap fixedTan hTan hGeom region r hOpen hDisj hRegion hTime
  obtain ⟨Λ,hAnchor,hΛ,hOld⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region r hOpen hDisj hRegion hTime
  refine ⟨Λ,hAnchor,hΛ,?_⟩
  intro cut χ
  obtain ⟨hCut,hχ,hEventually,hBound,hCartan⟩ := hOld
  refine ⟨hCut,hχ,hEventually,hBound,?_,hCartan⟩
  run_tac liftM (recordBoundary "ORIGINAL_TWO_END_CUTOFFS_AND_CARTAN_WITNESSES_RETAINED")
  intro χA n
  let a : ℝ := 3 + (n : ℝ)
  have ha : 1 < a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨_,hAmbient,hCompact,hSupport,hBand⟩ :=
    OriginalASDSameAmbientTimeCutoffsHaveCompactSupport.the_same_two_original_ambient_time_profiles_give_a_smooth_compact_cutoff
      disk G a ha (fun e => Λ e a) (fun e => hΛ e a ha)
  refine ⟨hAmbient,hCompact,?_,?_,?_⟩
  · intro s C U F lift
    let O (e : Bool) : Set (Model 4) :=
      U ∩ F ⁻¹' (endMap e '' {p : cyl | 1 < p.2.val})
    let time : Model 4 → ℝ := actualCompletedHeight disk ∘ F
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
    have hF : ContinuousOn F U :=
      C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hx => hx)
    have hEndData (e : Bool) : IsOpen (O e) ∧ ContDiffOn ℝ ∞ time (O e) := by
      obtain ⟨_,_,hO,hTime,_⟩ :=
        OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
          S hGeom s e
      exact ⟨hO,hTime⟩
    have hLift (e : Bool) : ContDiffOn ℝ ∞ (Λ e a ∘ F) U := by
      have hf : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (t - a)) :=
        Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
      apply profile_smoothOn_cover hU hF (hEndData e).1 (hEndData e).2 hf
      · intro x hx
        obtain ⟨p,_,hp⟩ := hx.2
        have htt : time x = p.2.val := by
          change actualCompletedHeight disk (F x) = _
          rw [← hp]
          exact actualCompletedHeight_openEnd disk e p
        change Λ e a (F x) = Real.smoothTransition (time x - a)
        rw [← hp, htt]
        exact (hΛ e a ha).2.1 p
      · intro x hx hw
        obtain ⟨p,hp,hEq⟩ := (hΛ e a ha).2.2 hw
        exact ⟨hx,⟨p,ha.trans_le hp,hEq⟩⟩
    constructor
    · change ContDiffOn ℝ ∞ (fun x : Model 4 => 1 - Λ false a (F x) - Λ true a (F x)) U
      exact ((contDiffOn_const.sub (hLift false)).sub (hLift true))
    · intro j x hx
      exact congrArg (χA n) (C.deck_base j x hx)
  · intro i
    have hMeas :=
      original_actual_preferred_scalar_differential_coefficients_measurable g hTan (χ n) (hχ n).1
    exact (measurable_pi_apply i).comp hMeas
  · intro e z hz
    have ht := (hBand e z).mp (hSupport hz)
    dsimp only [a] at ht
    linarith

run_cmd recordBoundary "ACTUAL_MOVING_CUTOFF_AND_ALL_GREEN_DATA_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
