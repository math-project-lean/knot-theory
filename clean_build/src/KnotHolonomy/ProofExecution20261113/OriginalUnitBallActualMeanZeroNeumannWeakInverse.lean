import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.PiL2
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallScalarMeanSatisfiesSobolevPoincare
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualOutwardFluxAndTraceBound

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10500000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualMeanZeroNeumannWeakInverse

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B952:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b59bc8d1ea72_B952_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B952" then
    IO.FS.withFile "B952_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem real_l2_inner {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f g : Lp ℝ 2 μ) : inner ℝ f g = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply', conj_trivial]

private theorem real_l2_constant_right {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f g : Lp ℝ 2 μ) (t : ℝ) (hg : (g : X → ℝ) =ᵐ[μ] (fun _ => t)) :
    inner ℝ f g = t * ∫ x, f x ∂μ := by
  rw [real_l2_inner, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  change f x * g x = t * f x
  rw [show g x = t from hx, mul_comm]

private def integralL2 {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ ((memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp (fun _ : X => 1))

private theorem integralL2_apply {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) : integralL2 μ f = ∫ x, f x ∂μ := by
  let hOne : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  change inner ℝ (hOne.toLp _) f = _
  rw [real_inner_comm]
  simpa only [one_mul] using real_l2_constant_right f (hOne.toLp _) 1 hOne.coeFn_toLp

private def precomposeReal {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (R : X →L[ℝ] Y) :
    (Y →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ X Y ℝ).flip R

private def pullInner {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) : X →L[ℝ] Y →L[ℝ] ℝ :=
  (precomposeReal B).comp ((innerSL ℝ : Z →L[ℝ] Z →L[ℝ] ℝ).comp A)

private theorem pullInner_apply {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (u : X) (v : Y) :
    pullInner A B u v = inner ℝ (A u) (B v) := rfl

private def laxMilgramInverse {D X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (a : X →L[ℝ] X →L[ℝ] ℝ) (ha : IsCoercive a) (rhs : D →L[ℝ] X →L[ℝ] ℝ) :
    D →L[ℝ] X :=
  (ha.continuousLinearEquivOfBilin.symm.toContinuousLinearMap).comp
    (((InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp rhs)

private theorem laxMilgramInverse_apply {D X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (a : X →L[ℝ] X →L[ℝ] ℝ) (ha : IsCoercive a) (rhs : D →L[ℝ] X →L[ℝ] ℝ)
    (d : D) (v : X) : a (laxMilgramInverse a ha rhs d) v = rhs d v := by
  rw [← ha.continuousLinearEquivOfBilin_apply]
  let e := ha.continuousLinearEquivOfBilin
  change inner ℝ (e (e.symm ((InnerProductSpace.toDual ℝ X).symm (rhs d)))) v = rhs d v
  rw [e.apply_symm_apply]
  exact InnerProductSpace.toDual_symm_apply

private theorem solveMeanZero {D X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (avg : X →L[ℝ] ℝ) (a : X →L[ℝ] X →L[ℝ] ℝ) (rhs : D →L[ℝ] X →L[ℝ] ℝ)
    (hGrad : ∀ x, avg x = 0 → ‖x‖ ^ 2 ≤ 65 * a x x) :
    ∃ R : D →L[ℝ] LinearMap.ker avg.toLinearMap,
      ∀ (d : D) (v : LinearMap.ker avg.toLinearMap), a (R d).val v.val = rhs d v.val := by
  let insert : avg.ker →L[ℝ] X := avg.ker.subtypeL
  let a₀ : avg.ker →L[ℝ] avg.ker →L[ℝ] ℝ := (precomposeReal insert).comp (a.comp insert)
  let r₀ : D →L[ℝ] avg.ker →L[ℝ] ℝ := (precomposeReal insert).comp rhs
  have hCoercive : IsCoercive a₀ := by
    refine ⟨1 / 65, by norm_num, fun w => ?_⟩
    change (1 / 65 : ℝ) * ‖w.val‖ * ‖w.val‖ ≤ a w.val w.val
    have h := hGrad w.val w.property
    linarith only [h, show ‖w.val‖ ^ 2 = ‖w.val‖ * ‖w.val‖ from pow_two _]
  exact ⟨laxMilgramInverse a₀ hCoercive r₀, laxMilgramInverse_apply a₀ hCoercive r₀⟩

run_cmd recordBoundary "ACTUAL_L2_PAIRINGS_AND_LAX_MILGRAM"

set_option linter.unusedTactic false in
theorem the_original_compatible_ball_data_have_their_mean_zero_weak_neumann_inverse :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  ∀ H : Submodule ℝ A, IsClosed (H : Set A) →
    ∀ (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
      (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) →
      (∀ (t : ℝ),
        avg (constant t) = t ∧
        (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
        ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
        (∀ i : Fin 4, (constant t).val i.succ = 0)) →
      (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) →
      (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) →
      let test := fun (d : G) (u v : H) =>
        (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
          (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
            (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
      ∃ P : Submodule ℝ G,
        (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                          (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
        IsClosed (P : Set G) ∧
        ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
          ∀ d : P,
            let u : H := (inverse d).val;
            avg u = 0 ∧
            ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
            (∀ v : H, test d.val u v) ∧
            (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u) := by
  intro E4 B S μ σ F M A G V H hH avg constant trace _hAvg hConstant hTrace hGradient test
  have hμ : μ Set.univ < ⊤ :=
    OriginalUnitBallScalarMeanSatisfiesSobolevPoincare.the_actual_unit_ball_mean_controls_the_same_scalar_by_its_gradient.2.1
  have hσ : σ Set.univ < ⊤ :=
    OriginalUnitBallHasItsActualOutwardFluxAndTraceBound.the_actual_unit_ball_flux_and_L2_trace_use_the_same_sphere_measure.2.1
  let _ : IsFiniteMeasure μ := ⟨hμ⟩
  let _ : IsFiniteMeasure σ := ⟨hσ⟩
  let _ : CompleteSpace H := hH.completeSpace_coe
  let _ : NormedSpace ℝ H := Submodule.normedSpace H
  let _ : InnerProductSpace ℝ H := Submodule.innerProductSpace H
  let bulk : G →L[ℝ] F := WithLp.fstL 2 ℝ F M
  let boundary : G →L[ℝ] M := WithLp.sndL 2 ℝ F M
  let coord (i : Fin 5) : H →L[ℝ] F :=
    (PiLp.proj 2 (fun _ : Fin 5 => F) i).comp H.subtypeL
  let defect : G →L[ℝ] ℝ :=
    (integralL2 μ).comp bulk - (integralL2 σ).comp boundary
  let P := LinearMap.ker defect.toLinearMap
  have hP : (P : Set G) = {d | (∫ x : E4, (bulk d : F) x ∂μ) =
      (∫ θ : S, (boundary d : M) θ ∂σ)} := by
    ext d
    change defect d = 0 ↔ _
    simp only [defect, sub_apply, ContinuousLinearMap.comp_apply,
      integralL2_apply, Set.mem_ofPred_eq, sub_eq_zero]
  refine ⟨P, hP, defect.isClosed_ker, ?_⟩
  let a : H →L[ℝ] H →L[ℝ] ℝ :=
    ∑ i : Fin 4, pullInner (coord i.succ) (coord i.succ)
  let rhs : G →L[ℝ] H →L[ℝ] ℝ := pullInner boundary trace - pullInner bulk (coord 0)
  have hA (u v : H) : a u v = ∑ i : Fin 4, inner ℝ (u.val i.succ) (v.val i.succ) := by
    simp only [a, sum_apply, pullInner_apply]
    rfl
  have hRhs (d : G) (v : H) : rhs d v =
      inner ℝ (boundary d) (trace v) - inner ℝ (bulk d) (coord 0 v) := by
    simp only [rhs, sub_apply, pullInner_apply]
  have hInnerF (f g : F) : inner ℝ f g = ∫ x : E4, f x * g x ∂μ :=
    real_l2_inner (μ := μ) f g
  have hInnerM (f g : M) : inner ℝ f g = ∫ θ : S, f θ * g θ ∂σ :=
    real_l2_inner (μ := σ) f g
  have hTest (d : G) (u v : H) : test d u v ↔ a u v = rhs d v := by
    simp only [test, hA, hRhs, hInnerF, hInnerM]
    rfl
  have hSelf (v : H) : a v v = ∑ i : Fin 4, ‖v.val i.succ‖ ^ 2 := by
    rw [hA]
    exact Finset.sum_congr rfl (fun i _ => real_inner_self_eq_norm_sq (v.val i.succ : Lp ℝ 2 μ))
  have hAGrad (v : H) (hv : avg v = 0) : ‖v‖ ^ 2 ≤ 65 * a v v := by
    rw [hSelf]
    exact hGradient v hv
  obtain ⟨inverse, hSolve₀⟩ := solveMeanZero avg a (rhs.comp P.subtypeL) hAGrad
  refine ⟨inverse, fun d => ?_⟩
  let w := inverse d
  let u : H := w.val
  have hUmean : avg u = 0 := w.property
  have hCompat : (∫ x : E4, (bulk d.val : F) x ∂μ) =
      ∫ θ : S, (boundary d.val : M) θ ∂σ := by
    have hd := d.property
    change d.val ∈ (P : Set G) at hd
    rw [hP] at hd
    exact hd
  have hConstA (t : ℝ) : a u (constant t) = 0 := by
    rw [hA]
    exact Finset.sum_eq_zero (fun i _ => by
      rw [(hConstant t).2.2.2 i]
      exact inner_zero_right (u.val i.succ : Lp ℝ 2 μ))
  have hConstRhs (t : ℝ) : rhs d.val (constant t) = 0 := by
    rw [hRhs, real_l2_constant_right (boundary d.val) (trace (constant t)) t (hConstant t).2.2.1,
      real_l2_constant_right (bulk d.val) (coord 0 (constant t)) t (hConstant t).2.1,
      hCompat, sub_self]
  have hSolve (v : H) : a u v = rhs d.val v := by
    let c := constant (avg v)
    have hz : avg (v - c) = 0 := by simp only [map_sub, c, (hConstant _).1, sub_self]
    have h₀ := hSolve₀ d ⟨v - c, hz⟩
    change a u (v - c) = rhs d.val (v - c) at h₀
    simpa only [map_sub, c, hConstA, hConstRhs, sub_zero] using h₀
  run_tac liftM (recordBoundary "ACTUAL_MEAN_ZERO_INVERSE_AND_ALL_ORIGINAL_TESTS")
  have hTraceNorm (v : H) : ‖trace v‖ ≤ Real.sqrt 32 * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
    exact hTrace v
  have hBulk : ‖bulk d.val‖ ≤ ‖d‖ := WithLp.norm_fst_le F d.val
  have hBoundary : ‖boundary d.val‖ ≤ ‖d‖ := WithLp.norm_snd_le F d.val
  have hValue (v : H) : ‖coord 0 v‖ ≤ ‖v‖ := PiLp.norm_apply_le v.val 0
  have hRhsNorm (v : H) : rhs d.val v ≤ ((1 + Real.sqrt 32) * ‖d‖) * ‖v‖ := by
    rw [hRhs, sub_eq_add_neg]
    calc
      _ ≤ ‖boundary d.val‖ * ‖trace v‖ + ‖bulk d.val‖ * ‖coord 0 v‖ := by
        exact add_le_add (real_inner_le_norm _ _) ((neg_le_abs _).trans (abs_real_inner_le_norm _ _))
      _ ≤ ‖d‖ * (Real.sqrt 32 * ‖v‖) + ‖d‖ * ‖v‖ :=
        add_le_add (mul_le_mul hBoundary (hTraceNorm v) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hBulk (hValue v) (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hNorm : ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ := by
    by_cases hu : u = 0
    · rw [hu, norm_zero]
      positivity
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hu)).mp
    have hGrad := hGradient u hUmean
    rw [← hSelf, hSolve u] at hGrad
    calc
      ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (pow_two _).symm
      _ ≤ 65 * rhs d.val u := hGrad
      _ ≤ 65 * (((1 + Real.sqrt 32) * ‖d‖) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (hRhsNorm u) (by norm_num)
      _ = _ := by ring
  refine ⟨hUmean, hNorm, fun v => (hTest d.val u v).mpr (hSolve v), ?_⟩
  intro u' hu' hTu'
  let z := u' - u
  have hz : avg z = 0 := by simp only [z, map_sub, hu', hUmean, sub_self]
  have hAz : a z z = 0 := by
    change a (u' - u) z = 0
    calc
      a (u' - u) z = (a u' - a u) z :=
        congrArg (fun L : H →L[ℝ] ℝ => L z) (map_sub a u' u)
      _ = a u' z - a u z := rfl
      _ = 0 := by rw [(hTest d.val u' z).mp (hTu' z), hSolve z, sub_self]
  have hGrad := hGradient z hz
  rw [← hSelf, hAz, mul_zero] at hGrad
  have hzZero : z = 0 := by
    apply norm_eq_zero.mp
    have h := norm_nonneg z
    nlinarith
  exact sub_eq_zero.mp hzZero

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualMeanZeroNeumannWeakInverse
