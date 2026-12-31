import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set Filter Function
open scoped _root_.Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactTimeCoefficientCurriesSmoothly

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B857:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_719e7c949bea_B857_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B857" then
    IO.FS.withFile "B857_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev timeSet := Set.Icc (0 : ℝ) 1
private abbrev Time := ↥timeSet

private theorem timeCompact : CompactSpace Time :=
  isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact timeSet)

attribute [local instance] timeCompact

private abbrev Paths (F : Type u) [NormedAddCommGroup F] := BoundedContinuousFunction Time F

section ParameterSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def evaluatePath {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Paths (X →L[ℝ] F)) (v : X) : Paths F :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t => a t v, a.continuous.clm_apply continuous_const⟩

private theorem evaluatePath_bound {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Paths (X →L[ℝ] F)) (v : X) (M : ℝ)
    (hM : 0 ≤ M) (h : ∀ t : Time, ‖a t‖ ≤ M) :
    ‖evaluatePath a v‖ ≤ M * ‖v‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hM (norm_nonneg v))).2
  intro t
  change ‖a t v‖ ≤ M * ‖v‖
  exact ((a t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h t) (norm_nonneg v))

private def flipOne {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Paths (X →L[ℝ] F)) : X →L[ℝ] Paths F :=
  LinearMap.mkContinuous
    { toFun := evaluatePath a
      map_add' := by
        intro v w
        apply BoundedContinuousFunction.ext
        intro t
        exact map_add (a t) v w
      map_smul' := by
        intro c v
        apply BoundedContinuousFunction.ext
        intro t
        exact map_smul (a t) c v }
    ‖a‖ (fun v => evaluatePath_bound a v ‖a‖ (norm_nonneg a) a.norm_coe_le_norm)

private def flipEvaluation {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Paths (X →L[ℝ] F) →L[ℝ] (X →L[ℝ] Paths F) :=
  LinearMap.mkContinuous
    { toFun := flipOne
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro v
        apply BoundedContinuousFunction.ext
        intro t
        rfl
      map_smul' := by
        intro c a
        apply ContinuousLinearMap.ext
        intro v
        apply BoundedContinuousFunction.ext
        intro t
        rfl }
    1 (fun a => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound (flipOne a) (norm_nonneg a)
        (fun v => evaluatePath_bound a v ‖a‖ (norm_nonneg a) a.norm_coe_le_norm))

private theorem flipEvaluation_apply {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Paths (X →L[ℝ] F)) (v : X) (t : Time) :
    flipEvaluation a v t = a t v := rfl

private theorem flipEvaluation_bound {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Paths (X →L[ℝ] F)) (v : X) (M : ℝ)
    (hM : 0 ≤ M) (h : ∀ t : Time, ‖a t‖ ≤ M) :
    ‖flipEvaluation a v‖ ≤ M * ‖v‖ :=
  evaluatePath_bound a v M hM h

run_cmd recordBoundary "LITERAL_BOUNDED_PATH_EVALUATION_WITH_SUP_NORM_BOUND"

omit [NormedSpace ℝ X] in
private def curryTime {F : Type u} [NormedAddCommGroup F]
    (A : ℝ × X → F) (hA : Continuous A) (x : X) : Paths F :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t => A (t.val,x), hA.comp (continuous_subtype_val.prodMk continuous_const)⟩

omit [NormedSpace ℝ X] in
private theorem curryTime_apply {F : Type u} [NormedAddCommGroup F]
    (A : ℝ × X → F) (hA : Continuous A) (x : X) (t : Time) :
    curryTime A hA x t = A (t.val,x) := rfl

private theorem uniformTube {Y : Type} [MetricSpace Y] [ProperSpace Y]
    {F : Type u} [PseudoMetricSpace F]
    {f : ℝ × Y → F} (hf : Continuous f) (x : Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ s : Time, dist (f (s.val,y)) (f (s.val,x)) < ε := by
  let K : Set (ℝ × Y) := timeSet ×ˢ Metric.closedBall x 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x 1)
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  refine ⟨min 1 δ,lt_min one_pos hδ,?_⟩
  intro y hy s
  have hyK : y ∈ Metric.closedBall x 1 :=
    Metric.ball_subset_closedBall ((Metric.ball_subset_ball (min_le_left _ _)) hy)
  have hdist : dist (s.val,y) (s.val,x) < δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hδ,lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)⟩
  exact hmod _ ⟨s.property,hyK⟩ _ ⟨s.property,Metric.mem_closedBall_self zero_le_one⟩ hdist

variable [ProperSpace X]

run_cmd recordBoundary "UNIFORM_TUBE_WITH_COMPACT_DOMAIN"

omit [NormedSpace ℝ X] in
private theorem curryTime_continuous {F : Type u} [NormedAddCommGroup F]
    (A : ℝ × X → F) (hA : Continuous A) : Continuous (curryTime A hA) := by
  apply continuous_iff_continuousAt.2
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r,hr,hsmall⟩ := uniformTube hA x (half_pos hε)
  refine ⟨r,hr,?_⟩
  intro y hy
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).2
  intro t
  rw [BoundedContinuousFunction.sub_apply,curryTime_apply,curryTime_apply]
  exact le_of_lt (by simpa only [dist_eq_norm] using hsmall y (Metric.mem_ball.mpr hy) t)

run_cmd recordBoundary "UNIFORM_COMPACT_TIME_TUBE_IN_ACTUAL_NORM"

private theorem curryTime_hasFDerivAt {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ × X → F) (D : ℝ × X → X →L[ℝ] F) (hA : Continuous A) (hD : Continuous D)
    (hSlice : ∀ (t : Time) (y : X), HasFDerivAt (fun z => A (t.val,z)) (D (t.val,y)) y)
    (x : X) :
    HasFDerivAt (curryTime A hA) (flipEvaluation (curryTime D hD x)) x := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound (fun ε hε => ?_)
  obtain ⟨r,hr,hSmall⟩ := uniformTube hD x hε
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).2
  intro t
  simp only [BoundedContinuousFunction.sub_apply,flipEvaluation_apply,curryTime_apply]
  let D₀ := D (t.val,x)
  have hDeriv : ∀ z ∈ Metric.ball x r,
      HasFDerivWithinAt (fun z => A (t.val,z) - D₀ z) (D (t.val,z) - D₀) (Metric.ball x r) z :=
    fun z _ => ((hSlice t z).sub D₀.hasFDerivAt).hasFDerivWithinAt
  have hBound : ∀ z ∈ Metric.ball x r, ‖D (t.val,z) - D₀‖ ≤ ε := by
    intro z hz
    exact le_of_lt (by simpa only [dist_eq_norm, D₀] using hSmall z hz t)
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hDeriv hBound
    (convex_ball x r) (Metric.mem_ball_self hr) hy
  calc
    ‖A (t.val,y) - A (t.val,x) - D₀ (y - x)‖ =
        ‖(A (t.val,y) - D₀ y) - (A (t.val,x) - D₀ x)‖ := by
      congr 1
      rw [map_sub]
      abel
    _ ≤ ε * ‖y - x‖ := hmv

omit [ProperSpace X] in
private def partialDerivative {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ × X → F) (p : ℝ × X) : X →L[ℝ] F :=
  (fderiv ℝ A p).comp (ContinuousLinearMap.inr ℝ ℝ X)

omit [ProperSpace X] in
private theorem partialDerivative_apply {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ × X → F) (p : ℝ × X) (v : X) :
    partialDerivative A p v = fderiv ℝ A p (0,v) := rfl

omit [ProperSpace X] in
private theorem partialDerivative_smooth {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ × X → F} {m n : ℕ∞ω} (hA : ContDiff ℝ n A) (h : m + 1 ≤ n) :
    ContDiff ℝ m (partialDerivative A) := by
  let compFixed : ((ℝ × X) →L[ℝ] F) →L[ℝ] X →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ X (ℝ × X) F).flip (ContinuousLinearMap.inr ℝ ℝ X)
  exact compFixed.contDiff.comp ((contDiff_succ_iff_fderiv.mp (hA.of_le h)).2.2)

omit [ProperSpace X] in
private theorem slice_hasFDerivAt {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ × X → F} (hA : Differentiable ℝ A) (t : Time) (x : X) :
    HasFDerivAt (fun y => A (t.val,y)) (partialDerivative A (t.val,x)) x :=
  (hA (t.val,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t.val x)

run_cmd recordBoundary "UNIFORM_FRECHET_DERIVATIVE_AND_LITERAL_PARAMETER_RESTRICTION"

private theorem curryTime_smooth_nat :
    ∀ (k : ℕ) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
      ∀ (A : ℝ × X → F) (hA : ContDiff ℝ (k : ℕ∞ω) A),
        ContDiff ℝ (k : ℕ∞ω) (curryTime A hA.continuous) := by
  intro k
  induction k with
  | zero =>
    intro F _ _ _ A hA
    exact contDiff_zero.mpr (curryTime_continuous A hA.continuous)
  | succ k ih =>
    intro F _ _ _ A hA
    have hD : ContDiff ℝ (k : ℕ∞ω) (partialDerivative A) :=
      partialDerivative_smooth hA (by simp [Nat.cast_succ])
    have hDiff : Differentiable ℝ A := hA.differentiable (by simp)
    have hDeriv (x : X) := curryTime_hasFDerivAt A (partialDerivative A) hA.continuous
      hD.continuous (slice_hasFDerivAt hDiff) x
    have hEval : ContDiff ℝ (k : ℕ∞ω)
        (fun x => flipEvaluation (curryTime (partialDerivative A) hD.continuous x)) :=
      (flipEvaluation (X := X) (F := F)).contDiff.comp
        (ih (X →L[ℝ] F) (partialDerivative A) hD)
    have hFderiv : fderiv ℝ (curryTime A hA.continuous) =
        fun x => flipEvaluation (curryTime (partialDerivative A) hD.continuous x) :=
      funext fun x => (hDeriv x).fderiv
    have hCurr : ContDiff ℝ ((k : ℕ∞ω) + 1) (curryTime A hA.continuous) := by
      apply contDiff_succ_iff_fderiv.mpr
      refine ⟨fun x => (hDeriv x).differentiableAt, by simp, ?_⟩
      rw [hFderiv]
      exact hEval
    simpa only [Nat.cast_succ] using hCurr

private theorem curryTime_smooth {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ℝ × X → F) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (curryTime A hA.continuous) :=
  contDiff_infty.mpr (fun n => curryTime_smooth_nat n F A (contDiff_infty.mp hA n))

end ParameterSpace

run_cmd recordBoundary "PARAMETER_SMOOTHNESS_FOR_ALL_FINITE_ORDERS"

set_option linter.style.haveILetI false in
theorem original_compact_time_coefficient_curries_smoothly :
let E := EuclideanSpace ℝ (Fin 4);
let T := ↥(Set.Icc (0 : ℝ) 1);
letI : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1));
∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∃ flipEval : (BoundedContinuousFunction T (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] (BoundedContinuousFunction T F)),
    (∀ (a : BoundedContinuousFunction T (E →L[ℝ] F)) (v : E) (M : ℝ),
      0 ≤ M → (∀ t : T, ‖a t‖ ≤ M) → ‖flipEval a v‖ ≤ M * ‖v‖) ∧
    (∀ (a : (BoundedContinuousFunction T (E →L[ℝ] F))) (v : E) (t : T), flipEval a v t = a t v) ∧
    ∀ A : ℝ × E → F, ContDiff ℝ ∞ A →
      ∃ (paths : E → (BoundedContinuousFunction T F)) (dpaths : E → (BoundedContinuousFunction T (E →L[ℝ] F))),
        ContDiff ℝ ∞ paths ∧ ContDiff ℝ ∞ dpaths ∧
        (∀ (x : E) (t : T), paths x t = A (t.val,x)) ∧
        (∀ (x v : E) (t : T), dpaths x t v = fderiv ℝ A (t.val,x) (0,v)) ∧
        (∀ x : E, HasFDerivAt paths (flipEval (dpaths x)) x) := by
  intro E T
  letI : CompactSpace T := timeCompact
  intro F _ _ _
  refine ⟨flipEvaluation, flipEvaluation_bound, flipEvaluation_apply, ?_⟩
  intro A hA
  have hD : ContDiff ℝ ∞ (partialDerivative A) := partialDerivative_smooth hA (by simp)
  refine ⟨curryTime A hA.continuous, curryTime (partialDerivative A) hD.continuous,
    curryTime_smooth A hA, curryTime_smooth (partialDerivative A) hD,
    curryTime_apply A hA.continuous, ?_, ?_⟩
  · intro x v t
    exact (congrArg (fun f : E →L[ℝ] F => f v)
      (curryTime_apply (partialDerivative A) hD.continuous x t)).trans (partialDerivative_apply A (t.val,x) v)
  · exact curryTime_hasFDerivAt A (partialDerivative A) hA.continuous hD.continuous
      (slice_hasFDerivAt (hA.differentiable (by simp)))

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalCompactTimeCoefficientCurriesSmoothly
