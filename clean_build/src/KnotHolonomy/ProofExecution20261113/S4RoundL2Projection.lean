import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

noncomputable section

open Manifold Module MeasureTheory Set Filter
open KnotHolonomy.ProofExecution20261113
open scoped Manifold ENNReal Topology BigOperators
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4RoundL2Projection

private abbrev S4 := S4StereographicMetric.S4
private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev RoundL2 (n : ℕ) := Lp (Coordinates n) 2 S4RoundVolume.roundVolume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B228:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4e8c4cf34a75_B228_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B228" then
    IO.FS.withFile "B228_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem fieldApply_memLp (n : ℕ)
    (P : S4 → Coordinates n →L[ℂ] Coordinates n) (hP : Continuous P)
    (hn : ∀ (p : S4) (z : Coordinates n), ‖P p z‖ ≤ ‖z‖) (f : RoundL2 n) :
    MemLp (fun p => P p (f p)) 2 S4RoundVolume.roundVolume := by
  have hMeasurable : StronglyMeasurable P := hP.stronglyMeasurable
  have hEvaluation : Continuous (fun z : (Coordinates n →L[ℂ] Coordinates n) × Coordinates n =>
      z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hProduct : StronglyMeasurable (fun p => (P p, f p)) :=
    hMeasurable.prodMk (Lp.stronglyMeasurable f)
  exact (Lp.memLp f).of_le (hEvaluation.comp_stronglyMeasurable hProduct).aestronglyMeasurable
    (Eventually.of_forall (fun p => hn p (f p)))

private def fieldApply (n : ℕ) (P : S4 → Coordinates n →L[ℂ] Coordinates n)
    (hP : Continuous P) (hn : ∀ (p : S4) (z : Coordinates n), ‖P p z‖ ≤ ‖z‖)
    (f : RoundL2 n) : RoundL2 n :=
  (fieldApply_memLp n P hP hn f).toLp (fun p => P p (f p))

private theorem fieldApply_ae (n : ℕ) (P : S4 → Coordinates n →L[ℂ] Coordinates n)
    (hP : Continuous P) (hn : ∀ (p : S4) (z : Coordinates n), ‖P p z‖ ≤ ‖z‖)
    (f : RoundL2 n) :
    (fun p : S4 => fieldApply n P hP hn f p) =ᵐ[S4RoundVolume.roundVolume]
      (fun p : S4 => P p (f p)) :=
  (fieldApply_memLp n P hP hn f).coeFn_toLp

run_cmd recordBoundary "POINTWISE_ROUND_L2_VALUE_END"

private theorem fieldApply_norm_le (n : ℕ) (P : S4 → Coordinates n →L[ℂ] Coordinates n)
    (hP : Continuous P) (hn : ∀ (p : S4) (z : Coordinates n), ‖P p z‖ ≤ ‖z‖)
    (f : RoundL2 n) : ‖fieldApply n P hP hn f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [fieldApply_ae n P hP hn f] with p hp
  show ‖fieldApply n P hP hn f p‖ ≤ ‖f p‖
  rw [hp]
  exact hn p (f p)

private def fieldLinear (n : ℕ) (P : S4 → Coordinates n →L[ℂ] Coordinates n)
    (hP : Continuous P) (hn : ∀ (p : S4) (z : Coordinates n), ‖P p z‖ ≤ ‖z‖) :
    RoundL2 n →ₗ[ℂ] RoundL2 n where
  toFun := fieldApply n P hP hn
  map_add' f g := by
    let T := fieldApply n P hP hn
    have hT := fieldApply_ae n P hP hn
    apply Lp.ext
    filter_upwards [hT (f + g), hT f, hT g, Lp.coeFn_add f g,
      Lp.coeFn_add (T f) (T g)] with p hAdd hf hg hInput hOutput
    change T (f + g) p = (T f + T g) p
    change (f + g) p = f p + g p at hInput
    change (T f + T g) p = T f p + T g p at hOutput
    rw [hAdd, hInput, hOutput, hf, hg, map_add]
  map_smul' c f := by
    let T := fieldApply n P hP hn
    have hT := fieldApply_ae n P hP hn
    apply Lp.ext
    filter_upwards [hT (c • f), hT f, Lp.coeFn_smul c f, Lp.coeFn_smul c (T f)]
      with p hSmul hf hInput hOutput
    change T (c • f) p = (c • T f) p
    change (c • f) p = c • f p at hInput
    change (c • T f) p = c • T f p at hOutput
    rw [hSmul, hInput, hOutput, hf, map_smul]

def roundL2FieldOperator :
  ∀ (n : ℕ)
    (P : S4StereographicMetric.S4 → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hP : Continuous P)
    (hn : ∀ (p : S4StereographicMetric.S4) (z : EuclideanSpace ℂ (Fin n)), ‖P p z‖ ≤ ‖z‖),
  (Lp (EuclideanSpace ℂ (Fin n)) 2 S4RoundVolume.roundVolume) →L[ℂ] (Lp (EuclideanSpace ℂ (Fin n)) 2 S4RoundVolume.roundVolume) :=
  fun n P hP hn => (fieldLinear n P hP hn).mkContinuous 1
    (fun f => by
      change ‖fieldApply n P hP hn f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact fieldApply_norm_le n P hP hn f)

theorem roundL2FieldOperator_value :
  ∀ (n : ℕ)
    (P : S4StereographicMetric.S4 → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hP : Continuous P)
    (hn : ∀ (p : S4StereographicMetric.S4) (z : EuclideanSpace ℂ (Fin n)), ‖P p z‖ ≤ ‖z‖),
  ∀ (f : Lp (EuclideanSpace ℂ (Fin n)) 2 S4RoundVolume.roundVolume),
    (fun p : S4StereographicMetric.S4 => roundL2FieldOperator n P hP hn f p) =ᵐ[S4RoundVolume.roundVolume]
      (fun p : S4StereographicMetric.S4 => P p (f p)) := by
  intro n P hP hn f
  exact fieldApply_ae n P hP hn f

run_cmd recordBoundary "CONTINUOUS_LINEAR_OPERATOR_END"

theorem roundL2FieldOperator_projection :
  ∀ (n : ℕ)
    (P : S4StereographicMetric.S4 → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hP : Continuous P)
    (hn : ∀ (p : S4StereographicMetric.S4) (z : EuclideanSpace ℂ (Fin n)), ‖P p z‖ ≤ ‖z‖),
  (∀ (p : S4StereographicMetric.S4) (z : EuclideanSpace ℂ (Fin n)), P p (P p z) = P p z) →
  let Q := roundL2FieldOperator n P hP hn;
  ‖Q‖ ≤ 1 ∧
  (∀ f : Lp (EuclideanSpace ℂ (Fin n)) 2 S4RoundVolume.roundVolume, Q (Q f) = Q f) ∧
  IsClosed (Set.range Q) ∧
  (∀ f : Lp (EuclideanSpace ℂ (Fin n)) 2 S4RoundVolume.roundVolume, f ∈ Set.range Q ↔
    (fun p : S4StereographicMetric.S4 => P p (f p)) =ᵐ[S4RoundVolume.roundVolume] f) := by
  intro n P hP hn hIdempotent
  let Q := roundL2FieldOperator n P hP hn
  change ‖Q‖ ≤ 1 ∧ (∀ f : RoundL2 n, Q (Q f) = Q f) ∧ IsClosed (Set.range Q) ∧
    ∀ f : RoundL2 n, f ∈ Set.range Q ↔
      (fun p : S4 => P p (f p)) =ᵐ[S4RoundVolume.roundVolume] f
  have hValue (f : RoundL2 n) :
      (fun p : S4 => Q f p) =ᵐ[S4RoundVolume.roundVolume] (fun p : S4 => P p (f p)) :=
    roundL2FieldOperator_value n P hP hn f
  have hNorm : ‖Q‖ ≤ 1 := by
    apply Q.opNorm_le_bound zero_le_one
    intro f
    change ‖fieldApply n P hP hn f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact fieldApply_norm_le n P hP hn f
  have hIdem (f : RoundL2 n) : Q (Q f) = Q f := by
    apply Lp.ext
    filter_upwards [hValue (Q f), hValue f] with p hQQ hQ
    calc
      Q (Q f) p = P p (Q f p) := hQQ
      _ = P p (P p (f p)) := congrArg (P p) hQ
      _ = P p (f p) := hIdempotent p (f p)
      _ = Q f p := hQ.symm
  have hRange : Set.range Q = {f : RoundL2 n | Q f = f} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact hIdem g
    · intro hf
      exact ⟨f, hf⟩
  have hClosed : IsClosed (Set.range Q) := by
    rw [hRange]
    exact isClosed_eq Q.continuous continuous_id
  refine ⟨hNorm, hIdem, hClosed, ?_⟩
  intro f
  constructor
  · intro hf
    have hFix : Q f = f := by
      rw [hRange] at hf
      exact hf
    simpa only [hFix] using (hValue f).symm
  · intro hf
    exact ⟨f, Lp.ext ((hValue f).trans hf)⟩

run_cmd recordBoundary "ACTUAL_CLOSED_RANGE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
