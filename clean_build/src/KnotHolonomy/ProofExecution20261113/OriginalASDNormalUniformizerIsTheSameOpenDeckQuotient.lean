import KnotHolonomy.ProofExecution20261113.OriginalASDProductEndTimeHasParallelDifferentialInTheSameCover
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisScalarBumpsDescendWithTheirActualAtlasLifts

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient

open _root_.Topology
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1209:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_58e2d2fb4647_B1209_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ (ν : ℕ), 0 < ν →
  let V := Model 4;
  let F := ASDGeometry.normalUniformizingCoordinates ν;
  Continuous F ∧ Function.Surjective F ∧ IsOpenMap F ∧
    (∀ x y : V, F y = F x ↔ ∃ k : ℤ, y = ASDAdjoint.deckCoordinates ν k x) ∧
    ∀ x₀ : V, ASDGeometry.normalProjection x₀ = 0 →
      F x₀ = x₀ ∧ ∀ r : ℝ, F '' Metric.ball x₀ r = Metric.ball x₀ r


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem cover_zero (ν : ℕ) : coverMap ν (0 : Model 2) = 0 := by
  simp [coverMap]

private theorem uniformizer_fixes_axis (ν : ℕ) {x : Model 4}
    (hx : ASDGeometry.normalProjection x = 0) :
    ASDGeometry.normalUniformizingCoordinates ν x = x := by
  have h := original_normal_uniformizing_base_and_normal ν x
  apply original_base_and_normal_joint_injective h.1
  rw [h.2, hx, cover_zero]

private theorem uniformizer_open (ν : ℕ) (hν : ν ≠ 0) :
    IsOpenMap (ASDGeometry.normalUniformizingCoordinates ν) := by
  intro s hs
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  by_cases hn : ASDGeometry.normalProjection x = 0
  · obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
    have hb := Set.image_mono (f := ASDGeometry.normalUniformizingCoordinates ν) hrsub
    rw [original_normal_uniformizing_image_ball hν x hn r] at hb
    rw [uniformizer_fixes_axis ν hn]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds x hr) hb
  · obtain ⟨e, he, hvalue, _⟩ := original_normal_uniformizing_smooth_local_inverse hν x hn
    have hopen : IsOpen (e '' (s ∩ e.source)) :=
      e.isOpen_image_of_subset_source (hs.inter e.open_source) Set.inter_subset_right
    have hmem : ASDGeometry.normalUniformizingCoordinates ν x ∈ e '' (s ∩ e.source) :=
      ⟨x, ⟨hx, he⟩, hvalue x⟩
    apply Filter.mem_of_superset (hopen.mem_nhds hmem)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw.1, (hvalue w).symm⟩

run_cmd recordBoundary "EXACT_OPEN_MAP"

private theorem original_integer_phase_pow (ν : ℕ) (hν : ν ≠ 0) (k : ℤ) :
    ASDAdjoint.deckCircle ν k ^ ν = 1 := by
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  unfold ASDAdjoint.deckCircle
  rw [← Circle.exp_natCast_mul]
  have hphase : (ν : ℝ) * (2 * Real.pi * (k : ℝ) / (ν : ℝ)) =
      (k : ℝ) * (2 * Real.pi) := by
    calc
      _ = (2 * Real.pi * (k : ℝ) / (ν : ℝ)) * (ν : ℝ) := mul_comm _ _
      _ = 2 * Real.pi * (k : ℝ) := div_mul_cancel₀ _ hνR
      _ = _ := mul_comm _ _
  rw [hphase, Circle.exp_int_mul_two_pi]

private theorem original_phase_of_root (ν : ℕ) (hν : ν ≠ 0) {c : Circle} (hc : c ^ ν = 1) :
    ∃ k : ℤ, c = ASDAdjoint.deckCircle ν k := by
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  have hExp : Circle.exp ((ν : ℝ) * (c : ℂ).arg) = 1 := by
    rw [Circle.exp_natCast_mul, Circle.exp_arg, hc]
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hExp
  have hArg : (c : ℂ).arg = 2 * Real.pi * (k : ℝ) / (ν : ℝ) := by
    apply (eq_div_iff hνR).2
    calc
      (c : ℂ).arg * (ν : ℝ) = (ν : ℝ) * (c : ℂ).arg := mul_comm _ _
      _ = (k : ℝ) * (2 * Real.pi) := hk
      _ = 2 * Real.pi * (k : ℝ) := mul_comm _ _
  exact ⟨k, (Circle.exp_arg c).symm.trans (congrArg Circle.exp hArg)⟩

private theorem normal_integer_fiber (ν : ℕ) (hν : ν ≠ 0) (x y : Model 2) :
    coverMap ν y = coverMap ν x ↔
      ∃ k : ℤ, y = normalRotation (ASDAdjoint.deckCircle ν k) x := by
  constructor
  · intro he
    by_cases hx : x = 0
    · have hy : y = 0 := by
        apply norm_eq_zero.mp
        rw [← coverMap_norm ν y, he, coverMap_norm, hx, norm_zero]
      refine ⟨0, ?_⟩
      rw [hx, hy, map_zero]
    · obtain ⟨c, hc, hy⟩ := (coverMap_fiber_iff ν hx y).1 he
      obtain ⟨k, hk⟩ := original_phase_of_root ν hν hc
      exact ⟨k, hy.trans (congrArg (fun p => normalRotation p x) hk)⟩
  · rintro ⟨k, rfl⟩
    exact coverMap_deck ν (ASDAdjoint.deckCircle ν k) (original_integer_phase_pow ν hν k) x

private theorem original_deck_components (ν : ℕ) (k : ℤ) (x : Model 4) :
    ASDGeometry.baseCoordinates (ASDAdjoint.deckCoordinates ν k x) =
      ASDGeometry.baseCoordinates x ∧
    ASDGeometry.normalProjection (ASDAdjoint.deckCoordinates ν k x) =
      normalRotation (ASDAdjoint.deckCircle ν k) (ASDGeometry.normalProjection x) := by
  constructor
  · ext i
    fin_cases i <;>
      simp [ASDAdjoint.deckCoordinates, ASDGeometry.baseCoordinates,
        ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
        EuclideanSpace.inner_single_left]
  · ext i
    fin_cases i <;>
      simp [ASDAdjoint.deckCoordinates, ASDGeometry.normalProjection,
        ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
        EuclideanSpace.inner_single_left]

private theorem uniformizer_integer_fiber (ν : ℕ) (hν : ν ≠ 0) (x y : Model 4) :
    ASDGeometry.normalUniformizingCoordinates ν y =
      ASDGeometry.normalUniformizingCoordinates ν x ↔
      ∃ k : ℤ, y = ASDAdjoint.deckCoordinates ν k x := by
  have hx := original_normal_uniformizing_base_and_normal ν x
  have hy := original_normal_uniformizing_base_and_normal ν y
  constructor
  · intro he
    have hb := congrArg ASDGeometry.baseCoordinates he
    rw [hy.1, hx.1] at hb
    have hn := congrArg ASDGeometry.normalProjection he
    rw [hy.2, hx.2] at hn
    obtain ⟨k, hk⟩ := (normal_integer_fiber ν hν _ _).1 hn
    have hd := original_deck_components ν k x
    exact ⟨k, original_base_and_normal_joint_injective (hb.trans hd.1.symm) (hk.trans hd.2.symm)⟩
  · rintro ⟨k, rfl⟩
    have hd := original_deck_components ν k x
    apply original_base_and_normal_joint_injective
    · rw [hy.1, hx.1, hd.1]
    · rw [hy.2, hx.2]
      exact (normal_integer_fiber ν hν _ _).2 ⟨k, hd.2⟩

run_cmd recordBoundary "EXACT_INTEGER_DECK_FIBERS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient : literalOriginalJudgment := by
  intro ν hν
  dsimp only
  refine ⟨ASDGeometry.normalUniformizingCoordinates_continuous ν,
    original_normal_uniformizing_surjective hν.ne', uniformizer_open ν hν.ne',
    uniformizer_integer_fiber ν hν.ne', ?_⟩
  intro x₀ hx₀
  exact ⟨uniformizer_fixes_axis ν hx₀, original_normal_uniformizing_image_ball hν.ne' x₀ hx₀⟩

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
