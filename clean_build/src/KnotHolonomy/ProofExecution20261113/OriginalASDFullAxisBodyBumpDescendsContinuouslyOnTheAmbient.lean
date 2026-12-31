import KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisScalarBumpsDescendWithTheirActualAtlasLifts
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisScalarBumpsDescendWithTheirActualAtlasLifts
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1210:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9fe601e14bd2_B1210_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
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
  let ad := ASDAdjoint.AdjointModel;
  ∀ hGeom : S.GeometryConditions,
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let V := Model 4;
    ∃ v : ad, ‖v‖ = 1 ∧ (∀ k : ℤ, C.isotropy k v = v) ∧
      ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      ∀ (χ : V → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
        (∀ (k : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν k z) = χ z) →
        let θ := fun z : V => ContinuousMultilinearMap.uncurry0 ℝ V (χ z • v);
        let T := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualOriginalCoverTensorDescend S hGeom s 0 θ;
        let φ := fun q : P => ‖T q (0 : Fin 0 → TangentSpace (𝓡 4) q)‖ ^ 2;
        let A := ASDGeometry.uniformizingMap G ν C.chart '' tsupport χ;
        IsCompact A ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ ∧ (∀ q : P, 0 ≤ φ q) ∧
        (∀ q : P, q.val ∉ A → φ q = 0) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          φ (ASDAdjoint.coverPoint ν C.chart z) = (χ z.val)^2) ∧
        ∃ Φ : Completion.Ambient disk → ℝ,
          let plateau := ASDGeometry.uniformizingMap G ν C.chart ''
            (U ∩ interior {z : V | χ z = 1});
          Continuous Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ A ∧
          (∀ x : Completion.Ambient disk, 0 ≤ Φ x) ∧
          (∀ q : P, Φ q.val = φ q) ∧
          (∀ z ∈ U, Φ (ASDGeometry.uniformizingMap G ν C.chart z) = (χ z)^2) ∧
          IsOpen plateau ∧ (∀ x ∈ plateau, Φ x = 1) ∧
          ∀ t : Completion.Surface disk,
          let Ct := S.atlas.charts t;
          let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
          ∃ ft : V → ℝ, ContDiffOn ℝ ∞ ft Ut ∧
            (∀ z ∈ Ut, 0 ≤ ft z) ∧
            (∀ (k : ℤ) (z : V), z ∈ Ut →
              ft (ASDAdjoint.deckCoordinates ν k z) = ft z) ∧
            (∀ z : ASDAdjoint.OffAxisSource (G := G) ν Ct.chart,
              ft z.val = φ (ASDAdjoint.coverPoint ν Ct.chart z)) ∧
            (t = s → Set.EqOn ft (fun z => (χ z)^2) Ut) ∧
            Set.EqOn ft (Φ ∘ ASDGeometry.uniformizingMap G ν Ct.chart) Ut

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

private theorem descended_compact_nonnegative {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (p : X → Y) (U : Set X) (W A : Set Y) (g : X → ℝ)
    (hU : IsOpen U) (hW : IsOpen W) (hp : p '' U = W)
    (hOpen : ∀ O : Set X, IsOpen O → O ⊆ U → IsOpen (p '' O))
    (hg : Continuous g) (hgPos : ∀ z, 0 ≤ g z)
    (hgFiber : ∀ x ∈ U, ∀ y ∈ U, p x = p y → g x = g y)
    (hA : IsCompact A) (hAW : A ⊆ W)
    (hgZero : ∀ z ∈ U, p z ∉ A → g z = 0) :
    ∃ Φ : Y → ℝ, Continuous Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ A ∧
      (∀ y, 0 ≤ Φ y) ∧ (∀ y ∉ A, Φ y = 0) ∧ (∀ z ∈ U, Φ (p z) = g z) := by
  classical
  have hex (y : Y) (hy : y ∈ W) : ∃ z ∈ U, p z = y := by
    rw [← hp] at hy
    exact hy
  let Φ (y : Y) : ℝ := if hy : y ∈ W then g (Classical.choose (hex y hy)) else 0
  have hRead (z : X) (hz : z ∈ U) : Φ (p z) = g z := by
    have hmem : p z ∈ W := by
      rw [← hp]
      exact ⟨z, hz, rfl⟩
    unfold Φ
    rw [dite_eq_left hmem]
    obtain ⟨hchoose, hEq⟩ := Classical.choose_spec (hex (p z) hmem)
    exact hgFiber _ hchoose z hz hEq
  have hZero (y : Y) (hyA : y ∉ A) : Φ y = 0 := by
    by_cases hy : y ∈ W
    · obtain ⟨z, hz, rfl⟩ := hex y hy
      exact (hRead z hz).trans (hgZero z hz hyA)
    · exact dite_eq_right hy
  have hPos (y : Y) : 0 ≤ Φ y := by
    by_cases hy : y ∈ W
    · obtain ⟨z, hz, rfl⟩ := hex y hy
      rw [hRead z hz]
      exact hgPos z
    · rw [show Φ y = 0 from dite_eq_right hy]
  have hContW : ContinuousOn Φ W := by
    refine continuousOn_iff'.2 (fun t ht => ?_)
    let V := g ⁻¹' t ∩ U
    have hV : IsOpen V := (ht.preimage hg).inter hU
    refine ⟨p '' V, hOpen V hV Set.inter_subset_right, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyW⟩
      obtain ⟨z, hz, rfl⟩ := hex y hyW
      change Φ (p z) ∈ t at hy
      rw [hRead z hz] at hy
      exact ⟨⟨z, ⟨hy, hz⟩, rfl⟩, hyW⟩
    · rintro ⟨⟨z, ⟨hgz, hz⟩, rfl⟩, hyW⟩
      refine ⟨?_, hyW⟩
      change Φ (p z) ∈ t
      rw [hRead z hz]
      exact hgz
  have hSupport : tsupport Φ ⊆ A := by
    apply closure_minimal _ hA.isClosed
    intro y hy
    by_contra hyA
    exact hy (hZero y hyA)
  refine ⟨Φ, ?_, hA.of_isClosed_subset (isClosed_tsupport _) hSupport,
    hSupport, hPos, hZero, hRead⟩
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ W
  · exact hContW.continuousAt (hW.mem_nhds hy)
  · have hyA : y ∈ Aᶜ := fun ha => hy (hAW ha)
    have hEq : (fun _ : Y => (0 : ℝ)) =ᶠ[𝓝 y] Φ := by
      filter_upwards [hA.isClosed.isOpen_compl.mem_nhds hyA] with a ha
      exact (hZero a ha).symm
    exact continuousAt_const.congr hEq

private theorem actual_uniformizing_continuousOn
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ContinuousOn (ASDGeometry.uniformizingMap G ν C)
      (ASDGeometry.uniformizingSource G ν C) :=
  C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
    (fun _ hz => hz)

private theorem actual_uniformizing_chart_quotient
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (hν : 0 < ν) (C : ASDGeometry.AdaptedNormalChart G) :
    let U := ASDGeometry.uniformizingSource G ν C
    let p := ASDGeometry.uniformizingMap G ν C
    p '' U = C.chart.target ∧
    (∀ O : Set (Model 4), IsOpen O → O ⊆ U → IsOpen (p '' O)) ∧
    (∀ x ∈ U, ∀ y ∈ U, p x = p y → ∃ k : ℤ, x = ASDAdjoint.deckCoordinates ν k y) := by
  dsimp only
  let B := ASDGeometry.normalUniformizingCoordinates ν
  obtain ⟨_, hSur, hOpen, hDeck, _⟩ :=
    the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient ν hν
  constructor
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact C.chart.map_source hz
    · intro hy
      obtain ⟨z, hz⟩ := hSur (C.chart.symm y)
      change B z = C.chart.symm y at hz
      refine ⟨z, ?_, ?_⟩
      · change B z ∈ C.chart.source
        rw [hz]
        exact C.chart.map_target hy
      · change C.chart (B z) = y
        rw [hz, C.chart.right_inv hy]
  constructor
  · intro O hO hOU
    have hBsource : B '' O ⊆ C.chart.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact hOU hz
    have h := C.chart.isOpen_image_of_subset_source (hOpen O hO) hBsource
    change IsOpen ((fun x : Model 4 => C.chart (B x)) '' O)
    rw [← Set.image_image]
    exact h
  · intro x hx y hy he
    have hxy : B x = B y := C.chart.injOn hx hy he
    exact (hDeck y x).1 hxy

run_cmd recordBoundary "ACTUAL_CHART_QUOTIENT_AND_COMPACT_EXTENSION"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem same_full_axis_scalar_bump_has_the_literal_ambient_plateau_and_all_its_native_lifts : literalOriginalJudgment.{u} := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  run_tac liftM (recordBoundary "NATIVE_INSTANCES_BOUND")
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro hGeom s
  let C := S.atlas.charts s
  let V := Model 4
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let W := C.chart.chart.target
  let p := ASDGeometry.uniformizingMap G ν C.chart
  obtain ⟨v, hv, hvDeck, hBump⟩ :=
    same_original_full_axis_invariant_bump_has_its_actual_global_scalar_descendant S hGeom s
  refine ⟨v, hv, hvDeck, ?_⟩
  intro Q hQ hQU χ hχ hχQ hχDeck
  let θ := fun z : V => ContinuousMultilinearMap.uncurry0 ℝ V (χ z • v)
  let T := actualOriginalCoverTensorDescend S hGeom s 0 θ
  let φ := fun q : P => ‖T q (0 : Fin 0 → TangentSpace (𝓡 4) q)‖ ^ 2
  let A := p '' tsupport χ
  let g := fun z : V => (χ z) ^ 2
  obtain ⟨hA, hφSmooth, hφPos, hφZero, hφRead, hLift⟩ :=
    hBump Q hQ hQU χ hχ hχQ hχDeck
  run_tac liftM (recordBoundary "SAME_B1199_CARTAN_BUMP_AND_LIFTS")
  refine ⟨hA, hφSmooth, hφPos, hφZero, hφRead, ?_⟩
  have hU : IsOpen U := C.uniformizing_open
  have hW : IsOpen W := C.chart.chart.open_target
  obtain ⟨hImage, hOpen, hFiber⟩ := actual_uniformizing_chart_quotient G ν C.positive_order C.chart
  change p '' U = W at hImage
  have hAU : tsupport χ ⊆ U := hχQ.trans hQU
  have hAW : A ⊆ W := by
    rw [← hImage]
    exact Set.image_mono hAU
  have hg : Continuous g := hχ.continuous.pow 2
  have hgPos (z : V) : 0 ≤ g z := sq_nonneg _
  have hgZero (z : V) (_hz : z ∈ U) (hzA : p z ∉ A) : g z = 0 := by
    have hzSupp : z ∉ tsupport χ := fun h => hzA ⟨z, h, rfl⟩
    change χ z ^ 2 = 0
    rw [image_eq_zero_of_notMem_tsupport hzSupp]
    exact zero_pow (by decide)
  have hgFiber (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U) (he : p x = p y) : g x = g y := by
    obtain ⟨k, rfl⟩ := hFiber x hx y hy he
    change χ (ASDAdjoint.deckCoordinates ν k y) ^ 2 = χ y ^ 2
    rw [hχDeck]
  obtain ⟨Φ, hΦ, hΦCompact, hΦSupp, hΦPos, hΦZero, hΦRead⟩ :=
    descended_compact_nonnegative p U W A g hU hW hImage hOpen hg hgPos hgFiber hA hAW hgZero
  run_tac liftM (recordBoundary "SAME_SQUARE_EXTENDED_ON_THE_AMBIENT")
  have hEq (q : P) : Φ q.val = φ q := by
    by_cases hq : q.val ∈ W
    · have hmem : q.val ∈ p '' U := hImage.symm ▸ hq
      obtain ⟨z, hzU, hzq⟩ := hmem
      have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
        refine ⟨hzU, ?_⟩
        change p z ∉ Set.range (Completion.surfaceMap disk)
        rw [hzq]
        exact q.property
      let zOff : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z, hzOff⟩
      have hq' : ASDAdjoint.coverPoint ν C.chart zOff = q := Subtype.ext hzq
      exact (congrArg Φ hzq.symm).trans
        ((hΦRead z hzU).trans ((hφRead zOff).symm.trans (congrArg φ hq')))
    · have hqA : q.val ∉ A := fun h => hq (hAW h)
      exact (hΦZero _ hqA).trans (hφZero q hqA).symm
  let plateau := p '' (U ∩ interior {z : V | χ z = 1})
  have hPlateau : IsOpen plateau :=
    hOpen _ (hU.inter isOpen_interior) Set.inter_subset_left
  have hOne (x : Completion.Ambient disk) (hx : x ∈ plateau) : Φ x = 1 := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hz1 : χ z = 1 :=
      interior_subset (s := {w : V | χ w = 1}) hz.2
    rw [hΦRead z hz.1]
    change χ z ^ 2 = 1
    rw [hz1, one_pow]
  refine ⟨Φ, hΦ, hΦCompact, hΦSupp, hΦPos, hEq, hΦRead, hPlateau, hOne, ?_⟩
  intro t
  let Ct := S.atlas.charts t
  let Ut := ASDGeometry.uniformizingSource G ν Ct.chart
  let Zt := ASDAdjoint.OffAxisSource (G := G) ν Ct.chart
  let pt := ASDGeometry.uniformizingMap G ν Ct.chart
  obtain ⟨ft, hft, hftPos, hftDeck, hftRead, hftSelected⟩ := hLift t
  have hSparse : EqOn ft (Φ ∘ pt) Zt := by
    intro z hz
    let zOff : Zt := ⟨z, hz⟩
    exact (hftRead zOff).trans (hEq (ASDAdjoint.coverPoint ν Ct.chart zOff)).symm
  have hDense : Ut ⊆ closure Zt := actual_full_source_subset_closure_off_axis ν Ct.chart
  have hpt : ContinuousOn pt Ut := actual_uniformizing_continuousOn G ν Ct.chart
  have hLiftEq : EqOn ft (Φ ∘ pt) Ut :=
    hSparse.of_subset_closure hft.continuousOn (hΦ.comp_continuousOn hpt) (fun _ hz => hz.1) hDense
  exact ⟨ft, hft, hftPos, hftDeck, hftRead, hftSelected, hLiftEq⟩

run_cmd recordBoundary "SOURCE_EOF"
#print axioms same_full_axis_scalar_bump_has_the_literal_ambient_plateau_and_all_its_native_lifts

end KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
