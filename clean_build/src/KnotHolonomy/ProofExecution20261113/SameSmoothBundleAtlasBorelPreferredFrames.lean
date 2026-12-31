import KnotHolonomy.ProofExecution20261113.CountableBorelPatch
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section
open Set Function MeasureTheory Bundle Manifold Module TopologicalSpace KnotHolonomy.ProofExecution20261113
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

namespace KnotHolonomy.ProofExecution20261113.SameSmoothBundleAtlasBorelPreferredFrames

universe u v w

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B735:{stage}:NOT_PASS {stamp}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1214031e7daa_B735_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem fixed_transition_borel
    {X : Type u} [TopologicalSpace X] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : X → Type w} [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
    [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (e e' : Trivialization F (π F V)) [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    @Measurable X (F →L[ℝ] F) (borel X) (borel (F →L[ℝ] F))
      (fun q => (e'.continuousLinearMapAt ℝ q).comp (e.symmL ℝ q)) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace (F →L[ℝ] F) := borel (F →L[ℝ] F)
  let _ : BorelSpace (F →L[ℝ] F) := ⟨rfl⟩
  let s := e.baseSet ∩ e'.baseSet
  let changeCoordinates (q : X) := (e'.continuousLinearMapAt ℝ q).comp (e.symmL ℝ q)
  have hOverlap : ContinuousOn changeCoordinates s := by
    refine (continuousOn_coordChange ℝ e e').congr ?_
    intro q hq
    apply ContinuousLinearMap.ext
    intro z
    change e'.linearMapAt ℝ q (e.symmL ℝ q z) = e.coordChangeL ℝ e' q z
    rw [e.symmL_apply hq.1, e'.coe_linearMapAt_of_mem hq.2, e.coordChangeL_apply e' hq]
  have hOutside (q : (sᶜ : Set X)) : changeCoordinates q = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change (e'.continuousLinearMapAt ℝ q) (e.symmL ℝ q z) = 0
    by_cases he : (q : X) ∈ e.baseSet
    · have he' : (q : X) ∉ e'.baseSet := fun h => q.property ⟨he, h⟩
      change e'.linearMapAt ℝ q (e.symmL ℝ q z) = 0
      rw [e'.linearMapAt_apply, ite_eq_right he']
    · rw [e.symmL_apply_of_notMem he, map_zero]
  change Measurable changeCoordinates
  refine measurable_of_restrict_of_restrict_compl (e.open_baseSet.inter e'.open_baseSet).measurableSet
    hOverlap.domRestrict.measurable ?_
  have hEq : (sᶜ : Set X).domRestrict changeCoordinates = fun _ : (sᶜ : Set X) => (0 : F →L[ℝ] F) :=
    funext hOutside
  rw [hEq]
  exact measurable_const

run_cmd recordBoundary "ACTUAL_FIXED_COORDINATE_CHANGES_ARE_BOREL"

private theorem original_atlas_membership
    {X : Type u} [TopologicalSpace X] {F : Type v} [TopologicalSpace F]
    {V : X → Type w} [∀ q, TopologicalSpace (V q)] [TopologicalSpace (Bundle.TotalSpace F V)]
    (original selected : FiberBundle F V)
    (hAtlas : selected.trivializationAtlas' = original.trivializationAtlas')
    (e : Trivialization F (π F V)) (he : @MemTrivializationAtlas X F _ _ V _ _ selected e) :
    @MemTrivializationAtlas X F _ _ V _ _ original e := by
  have hm : e ∈ selected.trivializationAtlas' :=
    @MemTrivializationAtlas.out X F _ _ V _ _ selected e he
  rw [hAtlas] at hm
  exact @MemTrivializationAtlas.mk X F _ _ V _ _ original e hm

-- Progress markers record the chosen cover and transported atlas instances.
set_option linter.unusedTactic false in
theorem same_smooth_bundle_atlas_has_actual_borel_preferred_frame_transitions :
∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [Nonempty X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
  (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : X → Type w) [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
  [TopologicalSpace (Bundle.TotalSpace F V)] (original : FiberBundle F V),
  letI : FiberBundle F V := original;
  ∀ (originalVector : VectorBundle ℝ F V),
    letI : VectorBundle ℝ F V := originalVector;
    ContMDiffVectorBundle ∞ F V (𝓡 4) →
    let originalAt := fun q : X => trivializationAt F V q;
    let originalAtlas := trivializationAtlas F V;
    ∃ (selected : FiberBundle F V) (anchor : ℕ → X)
      (cover : ∀ q : X, ∃ i : ℕ, q ∈ (originalAt (anchor i)).baseSet),
      selected.trivializationAtlas' = originalAtlas ∧
      (∀ q : X, selected.trivializationAt' q =
        originalAt (anchor (CountableBorelPatch.firstIndex
          (fun i => (originalAt (anchor i)).baseSet) cover q))) ∧
      letI : FiberBundle F V := selected;
      ∃ selectedVector : VectorBundle ℝ F V,
        letI : VectorBundle ℝ F V := selectedVector;
        ContMDiffVectorBundle ∞ F V (𝓡 4) ∧
        ∀ a : X,
          @Measurable X (F →L[ℝ] F) (borel X) (borel (F →L[ℝ] F))
            (fun q : X => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
              ((trivializationAt F V a).symmL ℝ q)) ∧
          @Measurable X (F →L[ℝ] F) (borel X) (borel (F →L[ℝ] F))
            (fun q : X => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
              ((trivializationAt F V q).symmL ℝ q)) := by
  classical
  intro X _ _ hNonempty _ _ F _ _ V _ _ _ original originalVector hSmooth originalAt originalAtlas
  let _ : FiberBundle F V := original
  let _ : VectorBundle ℝ F V := originalVector
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace (F →L[ℝ] F) := borel (F →L[ℝ] F)
  let _ : BorelSpace (F →L[ℝ] F) := ⟨rfl⟩
  obtain ⟨S, hCountable, hSubcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a : X => (originalAt a).baseSet) (fun a => (originalAt a).open_baseSet)
  have hUnion (q : X) : q ∈ ⋃ a ∈ S, (originalAt a).baseSet := by
    rw [hSubcover]
    exact Set.mem_iUnion.mpr ⟨q, original.mem_baseSet_trivializationAt' q⟩
  have hSNonempty : Nonempty S := by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hUnion (Classical.choice hNonempty))
    exact ⟨⟨a, (Set.mem_iUnion.mp ha).choose⟩⟩
  let _ : Nonempty S := hSNonempty
  let _ : Countable S := hCountable.to_subtype
  obtain ⟨enumerate, hEnumerate⟩ := exists_surjective_nat S
  let anchor (i : ℕ) : X := (enumerate i).1
  let U (i : ℕ) : Set X := (originalAt (anchor i)).baseSet
  have cover (q : X) : ∃ i : ℕ, q ∈ U i := by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hUnion q)
    obtain ⟨haS, hqa⟩ := Set.mem_iUnion.mp ha
    obtain ⟨i, hi⟩ := hEnumerate ⟨a, haS⟩
    refine ⟨i, ?_⟩
    change q ∈ (originalAt (enumerate i).1).baseSet
    rw [hi]
    exact hqa
  have hU (i : ℕ) : MeasurableSet (U i) := (originalAt (anchor i)).open_baseSet.measurableSet
  let pick (q : X) : X := anchor (CountableBorelPatch.firstIndex U cover q)
  let transition (a b q : X) : F →L[ℝ] F :=
    ((trivializationAt F V b).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q)
  have hFixed (a b : X) : Measurable (transition a b) :=
    fixed_transition_borel (trivializationAt F V a) (trivializationAt F V b)
  run_tac do liftM (recordBoundary "ACTUAL_COUNTABLE_FIRST_INDEX_SELECTOR")
  let selected : FiberBundle F V :=
    { totalSpaceMk_isInducing' := original.totalSpaceMk_isInducing'
      trivializationAtlas' := originalAtlas
      trivializationAt' := fun q => originalAt (pick q)
      mem_baseSet_trivializationAt' := fun q =>
        CountableBorelPatch.cell_subset U _
          (CountableBorelPatch.firstIndex_mem U cover q)
      trivialization_mem_atlas' := fun q => original.trivialization_mem_atlas' (pick q) }
  have originalMem := original_atlas_membership original selected rfl
  let selectedVector : @VectorBundle ℝ X F V _ _ _ _ _ _ _ _ selected := by
    refine { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }
    · intro e he
      exact @VectorBundle.trivialization_linear' ℝ X F V _ _ _ _ _ _ _ _
        original originalVector e (originalMem e he)
    · intro e e' he he'
      exact @VectorBundle.continuousOn_coordChange' ℝ X F V _ _ _ _ _ _ _ _
        original originalVector e e' (originalMem e he) (originalMem e' he')
  have selectedSmooth : (letI : FiberBundle F V := selected;
      letI : VectorBundle ℝ F V := selectedVector;
      ContMDiffVectorBundle ∞ F V (𝓡 4)) := by
    refine { contMDiffOn_coordChangeL := ?_ }
    intro e e' he he'
    exact @ContMDiffVectorBundle.contMDiffOn_coordChangeL
      ∞ ℝ X F V _ _ _ _ _ _ (𝓡 4) _ _ _ _ _ _ _ _
      original originalVector hSmooth e e' (originalMem e he) (originalMem e' he')
  run_tac do liftM (recordBoundary "SAME_TOTAL_SPACE_AND_FULL_SMOOTH_ATLAS")
  refine ⟨selected, anchor, cover, rfl, fun _ => rfl, selectedVector, selectedSmooth, ?_⟩
  intro a
  constructor
  · exact CountableBorelPatch.patch_measurable U cover hU
      (fun i => transition (pick a) (anchor i)) (fun i =>
        (hFixed (pick a) (anchor i)).comp measurable_subtype_coe)
  · exact CountableBorelPatch.patch_measurable U cover hU
      (fun i => transition (anchor i) (pick a)) (fun i =>
        (hFixed (anchor i) (pick a)).comp measurable_subtype_coe)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameSmoothBundleAtlasBorelPreferredFrames
