import KnotHolonomy.ProofExecution20261113.S4OriginalFirstLineIsParallelOnItsPhysicalDisks

noncomputable section
open Set Filter
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.SmoothUnitSectionsOfSameFiniteProjectorOnClosedBall

private abbrev Base (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Fiber (n : ℕ) := EuclideanSpace ℂ (Fin n)

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B793:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7a41825aea6a_B793_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def unitVector {n : ℕ} (v : Fiber n) : Fiber n := ‖v‖⁻¹ • v

private theorem unitVector_of_norm_one {n : ℕ} {v : Fiber n} (hv : ‖v‖ = 1) :
    unitVector v = v := by
  simp [unitVector, hv]

private theorem norm_unitVector {n : ℕ} {v : Fiber n} (hv : v ≠ 0) :
    ‖unitVector v‖ = 1 := by
  rw [unitVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private theorem unitVector_contDiffOn {d n : ℕ} {s : Set (Base d)} {f : Base d → Fiber n}
    (hf : ContDiffOn ℝ ∞ f s) (hnz : ∀ x ∈ s, f x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => unitVector (f x)) s :=
  ((hf.norm ℂ hnz).inv (fun x hx => norm_ne_zero_iff.mpr (hnz x hx))).smul hf

private theorem complexOperator_apply_contDiffOn {d n : ℕ} {s : Set (Base d)}
    {A : Base d → Fiber n →L[ℂ] Fiber n} {f : Base d → Fiber n}
    (hA : ContDiffOn ℝ ∞ A s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x => A x (f x)) s := by
  let restrict := ContinuousLinearMap.restrictScalarsL ℂ (Fiber n) (Fiber n) ℝ ℝ
  have hAR : ContDiffOn ℝ ∞ (restrict ∘ A) s := restrict.contDiff.comp_contDiffOn hA
  exact hAR.clm_apply hf

private theorem projected_nonzero {n : ℕ} (P Q : Fiber n →L[ℂ] Fiber n)
    {v : Fiber n} (hv : ‖v‖ = 1) (hFixed : P v = v) (hNear : dist Q P < 1 / 2) :
    Q v ≠ 0 := by
  have hDist : ‖Q v - v‖ < 1 / 2 := calc
    _ = ‖(Q - P) v‖ := by rw [sub_apply, hFixed]
    _ ≤ ‖Q - P‖ * ‖v‖ := (Q - P).le_opNorm v
    _ < 1 / 2 := by simpa only [dist_eq_norm, hv, mul_one] using hNear
  intro hZero
  rw [hZero, zero_sub, norm_neg, hv] at hDist
  norm_num at hDist

private def scaledPoint {d : ℕ} (N k : ℕ) (x : Base d) : Base d :=
  ((k : ℝ) / N) • x

private def projectionWalk {d n : ℕ} (P : Base d → Fiber n →L[ℂ] Fiber n)
    (N : ℕ) (e₀ : Fiber n) : ℕ → Base d → Fiber n
  | 0 => fun _ => e₀
  | k + 1 => fun x => unitVector (P (scaledPoint N (k + 1) x) (projectionWalk P N e₀ k x))

run_cmd recordBoundary "SMOOTH_REAL_NORMALIZATION_AND_NONZERO_STEP"

theorem the_same_smooth_projector_has_its_unit_section_near_the_closed_ball :
∀ (d n : ℕ),
  let X := EuclideanSpace ℝ (Fin d);
  let F := EuclideanSpace ℂ (Fin n);
  ∀ (r R : ℝ), 0 < r → r < R →
    let O := Metric.ball (0 : X) R;
    let U := Metric.ball (0 : X) ((r + R) / 2);
    ∀ (P : X → F →L[ℂ] F),
      ContDiffOn ℝ ∞ P O →
      (∀ x ∈ O, (P x).comp (P x) = P x) →
    ∀ (e₀ : F), ‖e₀‖ = 1 → P 0 e₀ = e₀ →
    ∃ e : X → F,
      ContDiffOn ℝ ∞ e U ∧ e 0 = e₀ ∧
      ∀ x ∈ U, ‖e x‖ = 1 ∧ P x (e x) = e x := by
  intro d n X F r R hr hrR O U P hP hProj e₀ he₀ hFix₀
  let ρ := (r + R) / 2
  let K := Metric.closedBall (0 : X) ρ
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hKO : K ⊆ O := Metric.closedBall_subset_ball hρR
  have hContinuous : UniformContinuousOn P K :=
    (isCompact_closedBall (0 : X) ρ).uniformContinuousOn_of_continuous (hP.continuousOn.mono hKO)
  obtain ⟨δ, hδ, hNear⟩ := (Metric.uniformContinuousOn_iff.mp hContinuous) (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (ρ / δ)
  have hNpos : 0 < (N : ℝ) := lt_trans (div_pos hρ hδ) hN
  have hStep : ρ / (N : ℝ) < δ := by
    apply (div_lt_iff₀ hNpos).mpr
    simpa only [mul_comm δ (N : ℝ)] using (div_lt_iff₀ hδ).mp hN
  have hNorm {x : X} (hx : x ∈ U) : ‖x‖ < ρ := by
    simpa only [U, ρ, Metric.mem_ball, dist_zero_right] using hx
  have hScaledIn {k : ℕ} (hk : k ≤ N) {x : X} (hx : x ∈ U) :
      scaledPoint N k x ∈ K := by
    have hk0 : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hNpos.le
    have hk1 : (k : ℝ) / N ≤ 1 := (div_le_iff₀ hNpos).mpr (by simpa using (Nat.cast_le.mpr hk : (k : ℝ) ≤ N))
    change dist (scaledPoint N k x) (0 : X) ≤ ρ
    rw [dist_zero_right, scaledPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0]
    exact (mul_le_mul_of_nonneg_right hk1 (norm_nonneg x)).trans (by simpa using (hNorm hx).le)
  have hAdjacent (k : ℕ) {x : X} (hx : x ∈ U) :
      dist (scaledPoint N (k + 1) x) (scaledPoint N k x) < δ := by
    have hCoeff : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
    have hInv : 0 ≤ (1 : ℝ) / N := div_nonneg zero_le_one hNpos.le
    rw [dist_eq_norm, scaledPoint, scaledPoint, ← sub_smul, hCoeff,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hInv]
    calc
      _ ≤ (1 / (N : ℝ)) * ρ := mul_le_mul_of_nonneg_left (hNorm hx).le hInv
      _ = ρ / (N : ℝ) := by simp [div_eq_mul_inv, mul_comm]
      _ < δ := hStep
  have hOperatorNear {k : ℕ} (hk : k + 1 ≤ N) {x : X} (hx : x ∈ U) :
      dist (P (scaledPoint N (k + 1) x)) (P (scaledPoint N k x)) < 1 / 2 :=
    hNear _ (hScaledIn hk hx) _ (hScaledIn ((Nat.le_succ k).trans hk) hx) (hAdjacent k hx)
  run_tac do liftM (recordBoundary "UNIFORM_STEPS_OF_SAME_PROJECTOR_ON_CLOSED_BALL")
  have hWalk (k : ℕ) (hk : k ≤ N) :
      ContDiffOn ℝ ∞ (projectionWalk P N e₀ k) U ∧ projectionWalk P N e₀ k 0 = e₀ ∧
      ∀ x ∈ U, ‖projectionWalk P N e₀ k x‖ = 1 ∧
        P (scaledPoint N k x) (projectionWalk P N e₀ k x) = projectionWalk P N e₀ k x := by
    induction k with
    | zero =>
      refine ⟨contDiffOn_const, rfl, fun x _ => ⟨he₀, ?_⟩⟩
      simpa [scaledPoint, projectionWalk] using hFix₀
    | succ k ih =>
      obtain ⟨hSmooth, hCentre, hPrev⟩ := ih ((Nat.le_succ k).trans hk)
      let f : X → F := fun x => P (scaledPoint N (k + 1) x) (projectionWalk P N e₀ k x)
      have hf : ContDiffOn ℝ ∞ f U := by
        have hScale : ContDiff ℝ ∞ (scaledPoint N (k + 1) : X → X) := by
          change ContDiff ℝ ∞ (fun x : X => (((k + 1 : ℕ) : ℝ) / N) • x)
          exact (contDiff_id : ContDiff ℝ ∞ (id : X → X)).const_smul _
        have hPNext : ContDiffOn ℝ ∞ (fun x => P (scaledPoint N (k + 1) x)) U :=
          hP.comp hScale.contDiffOn (fun x hx => hKO (hScaledIn hk hx))
        exact complexOperator_apply_contDiffOn hPNext hSmooth
      have hNonzero (x : X) (hx : x ∈ U) : f x ≠ 0 :=
        projected_nonzero _ _ (hPrev x hx).1 (hPrev x hx).2 (hOperatorNear hk hx)
      refine ⟨unitVector_contDiffOn hf hNonzero, ?_, ?_⟩
      · change unitVector (P (scaledPoint N (k + 1) (0 : X)) (projectionWalk P N e₀ k 0)) = e₀
        rw [show scaledPoint N (k + 1) (0 : X) = 0 by simp [scaledPoint],
          hCentre, hFix₀, unitVector_of_norm_one he₀]
      · intro x hx
        change ‖unitVector (f x)‖ = 1 ∧
          P (scaledPoint N (k + 1) x) (unitVector (f x)) = unitVector (f x)
        refine ⟨norm_unitVector (hNonzero x hx), ?_⟩
        have hIdem := hProj (scaledPoint N (k + 1) x) (hKO (hScaledIn hk hx))
        have hFixed : P (scaledPoint N (k + 1) x) (f x) = f x :=
          congrArg (fun L : F →L[ℂ] F => L (projectionWalk P N e₀ k x)) hIdem
        simp only [unitVector, ContinuousLinearMap.map_smul_of_tower, hFixed]
  run_tac do liftM (recordBoundary "FINITE_SMOOTH_UNIT_RECURSION_PRESERVES_ORIGINAL_CENTRE")
  obtain ⟨hFinalSmooth, hFinalCentre, hFinal⟩ := hWalk N le_rfl
  refine ⟨projectionWalk P N e₀ N, hFinalSmooth, hFinalCentre, ?_⟩
  intro x hx
  have hEnd : scaledPoint N N x = x := by
    simp [scaledPoint, div_self (ne_of_gt hNpos)]
  simpa only [hEnd] using hFinal x hx

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SmoothUnitSectionsOfSameFiniteProjectorOnClosedBall
