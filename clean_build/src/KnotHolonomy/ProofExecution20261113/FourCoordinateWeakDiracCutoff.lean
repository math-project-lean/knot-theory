import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped ContDiff MeasureTheory BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracCutoff

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B315:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_02624d3180de_B315_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B315" then
    IO.FS.withFile "B315_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev μ : Measure E4 := volume

private abbrev direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F :=
  fderiv ℝ f x (basis i)

private abbrev formalAdjoint (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (φ : E4 → Coordinates) (x : E4) : Coordinates :=
  -(∑ i : Fin 4, direction i (fun y : E4 => (A i y).adjoint (φ y)) x) +
    (B x).adjoint (φ x)

private theorem support_subset_of_vanishing {F : Type*} [Zero F]
    {g : E4 → F} {K : Set E4} (hK : IsClosed K) (hZero : ∀ x, x ∉ K → g x = 0) :
    tsupport g ⊆ K :=
  closure_minimal (by
    intro x hx
    by_contra hm
    exact hx (hZero x hm)) hK

private theorem direction_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (i : Fin 4) {x : E4} (hx : x ∉ tsupport f) :
    direction i f x = 0 := by
  unfold direction
  rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]

private theorem direction_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : E4 → F} (h : ContDiff ℝ ∞ f) : Continuous (direction i f) :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem supported_scalar_memLp {K : Set E4} (hK : MeasurableSet K)
    (χ : E4 → ℝ) (hχ : MemLp χ ⊤ μ) (hZero : ∀ x, x ∉ K → χ x = 0)
    (u : E4 → Coordinates) (hu : MemLp u 2 (μ.restrict K)) :
    MemLp (fun x : E4 => χ x • u x) 2 μ := by
  have hIndicator : MemLp (K.indicator u) 2 μ := (memLp_indicator_iff_restrict hK).2 hu
  apply MemLp.ae_eq _ (hχ.smul hIndicator)
  apply Eventually.of_forall
  intro x
  change χ x • K.indicator u x = χ x • u x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
  · simp only [hZero x hx, zero_smul]

private theorem supported_operator_memLp {K : Set E4} (hK : IsCompact K)
    (T : E4 → Operator) (hT : Continuous T) (hZero : ∀ x, x ∉ K → T x = 0)
    (u : E4 → Coordinates) (hu : MemLp u 2 (μ.restrict K)) :
    MemLp (fun x : E4 => T x (u x)) 2 μ := by
  have hIndicator : MemLp (K.indicator u) 2 μ :=
    (memLp_indicator_iff_restrict hK.isClosed.measurableSet).2 hu
  obtain ⟨M, hBound⟩ := hK.exists_bound_of_continuousOn hT.continuousOn
  have hGlobal (x : E4) : ‖T x‖ ≤ max M 0 := by
    by_cases hx : x ∈ K
    · exact (hBound x hx).trans (le_max_left _ _)
    · simpa only [hZero x hx, norm_zero] using (le_max_right M 0)
  have hEval : Continuous (fun p : Operator × Coordinates => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hMeas : AEStronglyMeasurable (fun x : E4 => T x (K.indicator u x)) μ :=
    hEval.comp_aestronglyMeasurable (hT.aestronglyMeasurable.prodMk hIndicator.aestronglyMeasurable)
  have hDominant : MemLp (fun x : E4 => max M 0 * ‖K.indicator u x‖) 2 μ :=
    hIndicator.norm.const_smul (max M 0)
  have hCut : MemLp (fun x : E4 => T x (K.indicator u x)) 2 μ :=
    hDominant.mono' hMeas (Eventually.of_forall fun x =>
      ((T x).le_opNorm (K.indicator u x)).trans
        (mul_le_mul_of_nonneg_right (hGlobal x) (norm_nonneg _)))
  apply MemLp.ae_eq _ hCut
  apply Eventually.of_forall
  intro x
  change T x (K.indicator u x) = T x (u x)
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
  · simp only [hZero x hx, zero_apply]

private theorem compact_test_memLp (φ : E4 → Coordinates)
    (hφ : Continuous φ) (hCompact : HasCompactSupport φ) : MemLp φ 2 μ :=
  (hφ.memLp_top_of_hasCompactSupport hCompact μ).mono_exponent_of_measure_support_ne_top
    (fun _ => image_eq_zero_of_notMem_tsupport) hCompact.measure_lt_top.ne le_top

private theorem integrable_pair (f g : E4 → Coordinates)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x : E4 => inner ℂ (f x) (g x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  exact congrArg₂ (inner ℂ) hfx hgx

run_cmd recordBoundary "SUPPORTED_ACTUAL_L2_AND_PAIRINGS_END"

private theorem adjoint_apply_smooth {T : E4 → Operator} {φ : E4 → Coordinates}
    (hT : ContDiff ℝ ∞ T) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x : E4 => (T x).adjoint (φ x)) := by
  let adjointReal : Operator →L[ℝ] (Coordinates →L[ℝ] Coordinates) :=
    (ContinuousLinearMap.restrictScalarsL ℂ Coordinates Coordinates ℝ ℝ).comp
      (starL' ℝ : Operator ≃L[ℝ] Operator).toContinuousLinearMap
  exact (adjointReal.contDiff.comp hT).clm_apply hφ

private theorem formal_adjoint_memLp (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B)
    (φ : E4 → Coordinates) (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ) :
    MemLp (formalAdjoint A B φ) 2 μ := by
  have hTerm (i : Fin 4) : ContDiff ℝ ∞ (fun y : E4 => (A i y).adjoint (φ y)) :=
    adjoint_apply_smooth (hA i) hφ
  have hContinuous : Continuous (formalAdjoint A B φ) :=
    (continuous_finsetSum Finset.univ (fun i _ => direction_continuous i (hTerm i))).neg.add
      (adjoint_apply_smooth hB hφ).continuous
  have hClosed := isClosed_tsupport φ
  have hSupp (i : Fin 4) : tsupport (fun y : E4 => (A i y).adjoint (φ y)) ⊆ tsupport φ :=
    support_subset_of_vanishing hClosed (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, map_zero])
  have hAdjSupp : tsupport (formalAdjoint A B φ) ⊆ tsupport φ :=
    support_subset_of_vanishing hClosed (fun x hx => by
      have hD (i : Fin 4) : direction i (fun y : E4 => (A i y).adjoint (φ y)) x = 0 :=
        direction_zero i (fun hi => hx (hSupp i hi))
      simp only [formalAdjoint, hD, Finset.sum_const_zero, neg_zero,
        image_eq_zero_of_notMem_tsupport hx, map_zero, add_zero])
  exact compact_test_memLp _ hContinuous
    (hCompact.of_isClosed_subset (isClosed_tsupport _) hAdjSupp)

private theorem direction_cutoff (i : Fin 4) (χ : E4 → ℝ) (φ : E4 → Coordinates)
    (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ) (x : E4) :
    direction i (fun y : E4 => χ y • φ y) x =
      χ x • direction i φ x + direction i χ x • φ x := by
  have hxχ : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
  have hxφ : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have h := (hxχ.hasFDerivAt.smul hxφ.hasFDerivAt).fderiv
  exact congrArg (fun L : E4 →L[ℝ] Coordinates => L (basis i)) h

private theorem formal_adjoint_cutoff (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (χ : E4 → ℝ) (φ : E4 → Coordinates)
    (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ) (x : E4) :
    formalAdjoint A B (fun y : E4 => χ y • φ y) x =
      χ x • formalAdjoint A B φ x -
        ∑ i : Fin 4, direction i χ x • (A i x).adjoint (φ x) := by
  have hD (i : Fin 4) :
      direction i (fun y : E4 => (A i y).adjoint (χ y • φ y)) x =
        χ x • direction i (fun y : E4 => (A i y).adjoint (φ y)) x +
          direction i χ x • (A i x).adjoint (φ x) := by
    rw [show (fun y : E4 => (A i y).adjoint (χ y • φ y)) =
      (fun y : E4 => χ y • (A i y).adjoint (φ y)) from
        funext (fun y => (A i y).adjoint.map_smul_of_tower (χ y) (φ y))]
    exact direction_cutoff i χ _ hχ (adjoint_apply_smooth (hA i) hφ) x
  simp only [formalAdjoint, hD, (B x).adjoint.map_smul_of_tower, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, smul_neg]
  abel

private theorem inner_real_move (r : ℝ) (x y : Coordinates) :
    inner ℂ (r • x) y = inner ℂ x (r • y) := by
  rw [← algebraMap_smul ℂ r x, ← algebraMap_smul ℂ r y]
  exact (inner_smul_real_left (𝕜 := ℂ) x y r).trans (inner_smul_real_right (𝕜 := ℂ) x y r).symm

private theorem cutoff_pairing (A : Fin 4 → Operator) (dχ : Fin 4 → ℝ)
    (φ u : Coordinates) :
    inner ℂ (∑ i : Fin 4, dχ i • (A i).adjoint φ) u =
      inner ℂ φ (∑ i : Fin 4, dχ i • A i u) := by
  rw [sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_real_move, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.map_smul_of_tower]

run_cmd recordBoundary "TRUE_FORMAL_ADJOINT_CUTOFF_LEIBNIZ_END"

theorem original_weak_first_order_cutoff :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    ∀ (U : Set E4) (A : Fin 4 → E4 → C →L[ℂ] C) (B : E4 → C →L[ℂ] C),
      (∀ i : Fin 4, ContDiff ℝ ∞ (A i)) → ContDiff ℝ ∞ B →
    ∀ u f : E4 → C,
      (∀ K : Set E4, IsCompact K → K ⊆ U →
        MemLp u 2 ((volume : Measure E4).restrict K) ∧ MemLp f 2 ((volume : Measure E4).restrict K)) →
    let testAdj := fun (φ : E4 → C) (x : E4) =>
      -(∑ i : Fin 4, fderiv ℝ (fun y : E4 => (A i y).adjoint (φ y)) x (basis i)) +
        (B x).adjoint (φ x);
    (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x : E4 => inner ℂ (φ x) (f x)) volume ∧
      Integrable (fun x : E4 => inner ℂ (testAdj φ x) (u x)) volume ∧
      (∫ x : E4, inner ℂ (φ x) (f x)) = ∫ x : E4, inner ℂ (testAdj φ x) (u x)) →
    ∀ χ : E4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      let v := fun x : E4 => χ x • u x;
      let g := fun x : E4 => χ x • f x +
        ∑ i : Fin 4, (fderiv ℝ χ x (basis i)) • A i x (u x);
      MemLp v 2 volume ∧ MemLp g 2 volume ∧
      ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x : E4 => inner ℂ (φ x) (g x)) volume ∧
        Integrable (fun x : E4 => inner ℂ (testAdj φ x) (v x)) volume ∧
        (∫ x : E4, inner ℂ (φ x) (g x)) = ∫ x : E4, inner ℂ (testAdj φ x) (v x) := by
  intro C U A B hA hB u f hLocal testAdj hWeak χ hχ hCompact hSupport v g
  let K := tsupport χ
  have hClosed : IsClosed K := isClosed_tsupport χ
  have hχZero (x : E4) (hx : x ∉ K) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  obtain ⟨hu, hf⟩ := hLocal K hCompact hSupport
  have hχTop : MemLp χ ⊤ μ := hχ.continuous.memLp_top_of_hasCompactSupport hCompact μ
  let fCut (x : E4) : Coordinates := χ x • f x
  let errorTerm (x : E4) : Coordinates := ∑ i : Fin 4, direction i χ x • A i x (u x)
  have hv : MemLp v 2 μ := supported_scalar_memLp hClosed.measurableSet χ hχTop hχZero u hu
  have hfCut : MemLp fCut 2 μ := supported_scalar_memLp hClosed.measurableSet χ hχTop hχZero f hf
  have hError : MemLp errorTerm 2 μ := by
    apply memLp_finsetSum Finset.univ
    intro i _
    let T (x : E4) : Operator := direction i χ x • A i x
    have hContinuous : Continuous T := (direction_continuous i hχ).smul (hA i).continuous
    have hZero (x : E4) (hx : x ∉ K) : T x = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      change direction i χ x • A i x z = 0
      rw [direction_zero i hx, zero_smul]
    exact supported_operator_memLp hCompact T hContinuous hZero u hu
  have hg : MemLp g 2 μ := hfCut.add hError
  refine ⟨hv, hg, ?_⟩
  intro φ hφ hCompactφ
  let ψ (x : E4) : Coordinates := χ x • φ x
  have hψ : ContDiff ℝ ∞ ψ := hχ.smul hφ
  have hψSupport : tsupport ψ ⊆ K :=
    support_subset_of_vanishing hClosed (fun x hx => by simp only [ψ, hχZero x hx, zero_smul])
  have hψCompact : HasCompactSupport ψ :=
    hCompact.of_isClosed_subset (isClosed_tsupport ψ) hψSupport
  have hφL2 : MemLp φ 2 μ := compact_test_memLp φ hφ.continuous hCompactφ
  have hAdjL2 : MemLp (testAdj φ) 2 μ := formal_adjoint_memLp A B hA hB φ hφ hCompactφ
  let a (x : E4) : ℂ := inner ℂ (φ x) (fCut x)
  let b (x : E4) : ℂ := inner ℂ (testAdj φ x) (v x)
  let d (x : E4) : ℂ := inner ℂ (φ x) (errorTerm x)
  have ha : Integrable a μ := integrable_pair φ fCut hφL2 hfCut
  have hb : Integrable b μ := integrable_pair (testAdj φ) v hAdjL2 hv
  have hd : Integrable d μ := integrable_pair φ errorTerm hφL2 hError
  have hLeft : (fun x : E4 => inner ℂ (ψ x) (f x)) = a :=
    funext (fun x => inner_real_move (χ x) (φ x) (f x))
  have hRight : (fun x : E4 => inner ℂ (testAdj ψ x) (u x)) =
      fun x : E4 => b x - d x := by
    funext x
    have hProd : testAdj ψ x = χ x • testAdj φ x -
        ∑ i : Fin 4, direction i χ x • (A i x).adjoint (φ x) :=
      formal_adjoint_cutoff A B hA χ φ hχ hφ x
    rw [hProd, inner_sub_left, inner_real_move, cutoff_pairing]
  have hTest := (hWeak ψ hψ hψCompact (hψSupport.trans hSupport)).2.2
  change (∫ x : E4, inner ℂ (ψ x) (f x) ∂μ) =
    ∫ x : E4, inner ℂ (testAdj ψ x) (u x) ∂μ at hTest
  rw [hLeft, hRight, integral_sub hb hd] at hTest
  refine ⟨integrable_pair φ g hφL2 hg, hb, ?_⟩
  calc
    (∫ x : E4, inner ℂ (φ x) (g x) ∂μ) = ∫ x : E4, a x + d x ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => inner_add_right (φ x) (fCut x) (errorTerm x))
    _ = (∫ x : E4, a x ∂μ) + ∫ x : E4, d x ∂μ := integral_add ha hd
    _ = ∫ x : E4, b x ∂μ := by
      rw [hTest]
      abel

run_cmd recordBoundary "ACTUAL_GLOBAL_WEAK_DIRAC_CUTOFF_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracCutoff
