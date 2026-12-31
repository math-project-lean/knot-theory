import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakL2Subsequence

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B438:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c4d2dc81f6c3_B438_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B438" then
    IO.FS.withFile "B438_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"


section RealHilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

private theorem single_subsequence (M : ℝ) (f : ℕ → H) (hf : ∀ n, ‖f n‖ ≤ M) :
    ∃ (s : ℕ → ℕ) (g : H), StrictMono s ∧ ‖g‖ ≤ M ∧
      ∀ φ : H, Tendsto (fun n => inner ℝ (f (s n)) φ) atTop (𝓝 (inner ℝ g φ)) := by
  let R := InnerProductSpace.toDual ℝ H
  let u : ℕ → WeakDual ℝ H := fun n => StrongDual.toWeakDual (R (f n))
  let K : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) M
  have hK : IsSeqCompact K := WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) M
  have hu (n : ℕ) : u n ∈ K := by
    change WeakDual.toStrongDual (StrongDual.toWeakDual (R (f n))) ∈ Metric.closedBall 0 M
    rw [mem_closedBall_zero_iff, StrongDual.toStrongDual_toWeakDual, R.norm_map]
    exact hf n
  obtain ⟨q, hq, s, hs, hLim⟩ := hK hu
  let g := R.symm (WeakDual.toStrongDual q)
  have hqNorm : ‖WeakDual.toStrongDual q‖ ≤ M := mem_closedBall_zero_iff.mp hq
  have hg : ‖g‖ ≤ M := by
    change ‖R.symm (WeakDual.toStrongDual q)‖ ≤ M
    rw [R.symm.norm_map]
    exact hqNorm
  refine ⟨s, g, hs, hg, ?_⟩
  intro φ
  have hEval := (WeakDual.eval_continuous (𝕜 := ℝ) φ).continuousAt.tendsto.comp hLim
  change Tendsto (fun n => u (s n) φ) atTop (𝓝 (q φ)) at hEval
  have hInput (n : ℕ) : u (s n) φ = inner ℝ (f (s n)) φ := by
    change StrongDual.toWeakDual (R (f (s n))) φ = _
    rw [StrongDual.toWeakDual_apply]
    exact InnerProductSpace.toDual_apply_apply
  have hOutput : q φ = inner ℝ g φ :=
    (WeakDual.toStrongDual_apply q φ).symm.trans
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)).symm
  simpa only [hInput, hOutput] using hEval

run_cmd recordBoundary "RIESZ_WEAK_DUAL_CLOSED_BALL_READY"

private theorem finite_subsequence (M : ℝ) (m : ℕ) :
    ∀ f : ℕ → Fin m → H, (∀ n j, ‖f n j‖ ≤ M) →
      ∃ (s : ℕ → ℕ) (g : Fin m → H), StrictMono s ∧ (∀ j, ‖g j‖ ≤ M) ∧
        ∀ (j : Fin m) (φ : H), Tendsto (fun n => inner ℝ (f (s n) j) φ) atTop
          (𝓝 (inner ℝ (g j) φ)) := by
  induction m with
  | zero =>
    intro f hf
    exact ⟨id, Fin.elim0, strictMono_id, (fun j => Fin.elim0 j), fun j => Fin.elim0 j⟩
  | succ m ih =>
    intro f hf
    obtain ⟨sTail, gTail, hsTail, hTailBound, hTail⟩ :=
      ih (fun n j => f n j.succ) (fun n j => hf n j.succ)
    obtain ⟨sHead, gHead, hsHead, hHeadBound, hHead⟩ :=
      single_subsequence M (fun n => f (sTail n) 0) (fun n => hf (sTail n) 0)
    let s := sTail ∘ sHead
    let g : Fin (m + 1) → H := Fin.cons gHead gTail
    refine ⟨s, g, hsTail.comp hsHead, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [g, Fin.cons_zero] using hHeadBound
      · simpa only [g, Fin.cons_succ] using hTailBound k
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · intro φ
        simpa only [s, g, Function.comp_apply, Fin.cons_zero] using hHead φ
      · intro φ
        simpa only [s, g, Function.comp_def, Fin.cons_succ] using
          (hTail k φ).comp hsHead.tendsto_atTop

end RealHilbert

run_cmd recordBoundary "FINITE_COMMON_SUBSEQUENCE_READY"

theorem original_compact_finite_family_weak_L2_subsequence :
  let μ : Measure E4 := volume;
    ∀ (K : Set E4), IsCompact K →
    let L := Lp ℝ 2 (μ.restrict K);
    ∀ (m : ℕ) (M : ℝ), 0 ≤ M →
    ∀ f : ℕ → Fin m → L,
      (∀ n j, ‖f n j‖ ≤ M) →
      ∃ (s : ℕ → ℕ) (g : Fin m → L),
        StrictMono s ∧ (∀ j, ‖g j‖ ≤ M) ∧
        (∀ (j : Fin m) (φ : L),
          Tendsto (fun n => ∫ x : E4, f (s n) j x * φ x ∂(μ.restrict K)) atTop
            (𝓝 (∫ x : E4, g j x * φ x ∂(μ.restrict K)))) := by
  dsimp only
  intro K hK m M _ f hf
  let ν := (volume : Measure E4).restrict K
  let L := Lp ℝ 2 ν
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (hK.measure_lt_top (μ := (volume : Measure E4))).ne
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology L := by
    change SecondCountableTopology (Lp ℝ 2 ν)
    infer_instance
  letI : TopologicalSpace.SeparableSpace L := inferInstance
  obtain ⟨s, g, hs, hg, hWeak⟩ := finite_subsequence (H := L) M m f hf
  have hIntegral (a b : L) : inner ℝ a b = ∫ x : E4, a x * b x ∂ν := by
    calc
      inner ℝ a b = ∫ x : E4, inner ℝ (a x) (b x) ∂ν := L2.inner_def a b
      _ = _ := integral_congr_ae (Eventually.of_forall fun x => Real.inner_apply (a x) (b x))
  refine ⟨s, g, hs, hg, ?_⟩
  intro j φ
  simpa only [hIntegral] using hWeak j φ

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakL2Subsequence
