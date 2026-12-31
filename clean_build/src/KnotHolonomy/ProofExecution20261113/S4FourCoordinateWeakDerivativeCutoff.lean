import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

open Set Function Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff _root_.Topology MeasureTheory ENNReal Pointwise InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4FourCoordinateWeakDerivativeCutoff

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B268:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1224b057aeb5_B268_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B268" then
    IO.FS.withFile "B268_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev μ : Measure E4 := volume

private abbrev direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F :=
  fderiv ℝ f x (basis i)

private theorem support_subset_of_vanishing {F : Type*} [Zero F]
    {g : E4 → F} {K : Set E4} (hK : IsClosed K) (hzero : ∀ x, x ∉ K → g x = 0) :
    tsupport g ⊆ K :=
  closure_minimal (by
    intro x hx
    by_contra hm
    exact hx (hzero x hm)) hK

private theorem cutoff_memLp {K : Set E4} (hK : MeasurableSet K)
    (g : E4 → ℝ) (hg : MemLp g ∞ μ) (hzero : ∀ x, x ∉ K → g x = 0)
    (f : E4 → Coordinates) (hf : MemLp f 2 (μ.restrict K)) :
    MemLp (fun x : E4 => g x • f x) 2 μ := by
  have hi : MemLp (K.indicator f) 2 μ := (memLp_indicator_iff_restrict hK).2 hf
  have hgi : MemLp (g • K.indicator f) 2 μ := hg.smul hi
  apply MemLp.ae_eq _ hgi
  apply Filter.Eventually.of_forall
  intro x
  change g x • K.indicator f x = g x • f x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
  · simp only [hzero x hx, zero_smul]

private theorem compact_test_memLp (g : E4 → Coordinates)
    (hg : Continuous g) (hgc : HasCompactSupport g) : MemLp g 2 μ :=
  (hg.memLp_top_of_hasCompactSupport hgc μ).mono_exponent_of_measure_support_ne_top
    (fun _ => image_eq_zero_of_notMem_tsupport) hgc.measure_lt_top.ne le_top

private theorem direction_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {g : E4 → F} (h : ContDiff ℝ ∞ g) : Continuous (direction i g) :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem integrable_pair (f g : E4 → Coordinates)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x : E4 => inner ℂ (f x) (g x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  exact congrArg₂ (inner ℂ) hfx hgx

run_cmd recordBoundary "ACTUAL_LOCAL_L2_AND_HERMITIAN_INTEGRABILITY_END"

private theorem inner_real_move (r : ℝ) (x y : Coordinates) :
    inner ℂ (r • x) y = inner ℂ x (r • y) := by
  rw [← algebraMap_smul ℂ r x, ← algebraMap_smul ℂ r y]
  exact (inner_smul_real_left (𝕜 := ℂ) x y r).trans (inner_smul_real_right (𝕜 := ℂ) x y r).symm

private theorem direction_cutoff (i : Fin 4) (χ : E4 → ℝ) (φ : E4 → Coordinates)
    (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ) (x : E4) :
    direction i (fun y : E4 => χ y • φ y) x =
      χ x • direction i φ x + direction i χ x • φ x := by
  have hxχ : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
  have hxφ : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have h := (hxχ.hasFDerivAt.smul hxφ.hasFDerivAt).fderiv
  exact congrArg (fun L : E4 →L[ℝ] Coordinates => L (basis i)) h

run_cmd recordBoundary "POINTWISE_REAL_CUTOFF_LEIBNIZ_END"

theorem four_coordinate_local_weak_derivative_cutoff :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let μ : Measure E4 := volume;
  ∀ (O : Set E4) (f w : E4 → C) (i : Fin 4),
    (∀ K : Set E4, IsCompact K → K ⊆ O →
      MemLp f 2 (μ.restrict K) ∧ MemLp w 2 (μ.restrict K)) →
    (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => inner ℂ (w x) (φ x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) μ ∧
      (∫ x : E4, inner ℂ (w x) (φ x) ∂μ) =
        -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂μ)) →
    ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      let u := fun x : E4 => χ x • f x;
      let v := fun x : E4 => χ x • w x + fderiv ℝ χ x (basis i) • f x;
      MemLp u 2 μ ∧ MemLp v 2 μ ∧
      tsupport u ⊆ tsupport χ ∧ tsupport v ⊆ tsupport χ ∧
      (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x : E4 => inner ℂ (v x) (φ x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (u x) (fderiv ℝ φ x (basis i))) μ ∧
        (∫ x : E4, inner ℂ (v x) (φ x) ∂μ) =
          -(∫ x : E4, inner ℂ (u x) (fderiv ℝ φ x (basis i)) ∂μ)) := by
  dsimp only
  intro O f w i hLocal hWeak χ hχ hCompact hSupport
  let K := tsupport χ
  have hClosed : IsClosed K := isClosed_tsupport χ
  have hχzero (x : E4) (hx : x ∉ K) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hdχzero (x : E4) (hx : x ∉ K) : direction i χ x = 0 := by
    unfold direction
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, ContinuousLinearMap.zero_apply]
  have hf := (hLocal K hCompact hSupport).1
  have hw := (hLocal K hCompact hSupport).2
  have hχTop : MemLp χ ∞ μ := hχ.continuous.memLp_top_of_hasCompactSupport hCompact μ
  have hdχTop : MemLp (direction i χ) ∞ μ :=
    (direction_continuous i hχ).memLp_top_of_hasCompactSupport (hCompact.fderiv_apply (𝕜 := ℝ) (basis i)) μ
  let u (x : E4) : Coordinates := χ x • f x
  let wCut (x : E4) : Coordinates := χ x • w x
  let fCut' (x : E4) : Coordinates := direction i χ x • f x
  let v (x : E4) : Coordinates := wCut x + fCut' x
  have hu : MemLp u 2 μ := cutoff_memLp hClosed.measurableSet χ hχTop hχzero f hf
  have hwCut : MemLp wCut 2 μ := cutoff_memLp hClosed.measurableSet χ hχTop hχzero w hw
  have hfCut' : MemLp fCut' 2 μ :=
    cutoff_memLp hClosed.measurableSet (direction i χ) hdχTop hdχzero f hf
  have hv : MemLp v 2 μ := hwCut.add hfCut'
  have huSupport : tsupport u ⊆ K :=
    support_subset_of_vanishing hClosed (fun x hx => by simp only [u, hχzero x hx, zero_smul])
  have hvSupport : tsupport v ⊆ K :=
    support_subset_of_vanishing hClosed (fun x hx => by
      simp only [v, wCut, fCut', hχzero x hx, hdχzero x hx, zero_smul, add_zero])
  refine ⟨hu, hv, huSupport, hvSupport, ?_⟩
  intro φ hφ hCompactφ
  let ψ (x : E4) : Coordinates := χ x • φ x
  have hψ : ContDiff ℝ ∞ ψ := hχ.smul hφ
  have hψSupport : tsupport ψ ⊆ K :=
    support_subset_of_vanishing hClosed (fun x hx => by simp only [ψ, hχzero x hx, zero_smul])
  have hψCompact : HasCompactSupport ψ :=
    hCompact.of_isClosed_subset (isClosed_tsupport ψ) hψSupport
  have hφL2 : MemLp φ 2 μ := compact_test_memLp φ hφ.continuous hCompactφ
  have hdφL2 : MemLp (direction i φ) 2 μ :=
    compact_test_memLp (direction i φ) (direction_continuous i hφ)
      (hCompactφ.fderiv_apply (𝕜 := ℝ) (basis i))
  let a (x : E4) : ℂ := inner ℂ (wCut x) (φ x)
  let b (x : E4) : ℂ := inner ℂ (u x) (direction i φ x)
  let d (x : E4) : ℂ := inner ℂ (fCut' x) (φ x)
  have ha : Integrable a μ := integrable_pair wCut φ hwCut hφL2
  have hb : Integrable b μ := integrable_pair u (direction i φ) hu hdφL2
  have hd : Integrable d μ := integrable_pair fCut' φ hfCut' hφL2
  have hLeft : (fun x : E4 => inner ℂ (w x) (ψ x)) = a := by
    funext x
    exact (inner_real_move (χ x) (w x) (φ x)).symm
  have hRight : (fun x : E4 => inner ℂ (f x) (direction i ψ x)) =
      fun x : E4 => b x + d x := by
    funext x
    rw [show direction i ψ x = χ x • direction i φ x + direction i χ x • φ x from
      direction_cutoff i χ φ hχ hφ x, inner_add_right]
    exact congrArg₂ (· + ·)
      (inner_real_move (χ x) (f x) (direction i φ x)).symm
      (inner_real_move (direction i χ x) (f x) (φ x)).symm
  have hTest := (hWeak ψ hψ hψCompact (hψSupport.trans hSupport)).2.2
  change (∫ x : E4, inner ℂ (w x) (ψ x) ∂μ) =
    -(∫ x : E4, inner ℂ (f x) (direction i ψ x) ∂μ) at hTest
  rw [hLeft, hRight, integral_add hb hd] at hTest
  refine ⟨integrable_pair v φ hv hφL2, hb, ?_⟩
  calc
    (∫ x : E4, inner ℂ (v x) (φ x) ∂μ) = ∫ x : E4, a x + d x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x =>
        inner_add_left (wCut x) (fCut' x) (φ x))
    _ = (∫ x : E4, a x ∂μ) + ∫ x : E4, d x ∂μ := integral_add ha hd
    _ = -(∫ x : E4, b x ∂μ) := by
      rw [hTest]
      abel

run_cmd recordBoundary "ACTUAL_CUTOFF_GLOBAL_WEAK_EQ_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FourCoordinateWeakDerivativeCutoff

set_option linter.ambiguousOpen false
