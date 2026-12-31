import KnotHolonomy.ProofExecution20261113.OriginalSmoothNeumannInverseIsBoundedByItsActualNormalLift
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsAssembledPhysicalBesovNormalLift

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothNeumannInverseHasActualBesovAPrioriEstimate

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1064:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bf577d7910e8_B1064_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1064" then
    IO.FS.withFile "B1064_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


private theorem bound_from_actual_lift {C K F S L : ℝ}
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hS : 0 ≤ S) (hL : L ≤ K * S) :
    C * (F + L) ≤ (C * max 1 K) * (F + S) := by
  have hf : F ≤ max 1 K * F := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) K) hF)
  have hs : L ≤ max 1 K * S := hL.trans (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) K) hS)
  calc
    _ ≤ C * (max 1 K * F + max 1 K * S) := mul_le_mul_of_nonneg_left (add_le_add hf hs) hC
    _ = _ := by rw [← mul_add, mul_assoc]

run_cmd recordBoundary "ORDINARY_REAL_BOUND_FROM_THE_SAME_LIFT_NORM"


set_option linter.unusedTactic false in
theorem the_same_smooth_mean_zero_inverse_has_the_actual_sphere_Besov_estimate :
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
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        ∀ p : ℝ, 2 < p →
          let ep := ENNReal.ofReal p;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            ∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p)) := by
  intro E4 B S μ σ F M A G V b d Smooth Weak C dc lapC normalC normal lap
  obtain ⟨hVol, H, avg, constant, trace, hWeak, hSmooth, hClosed, hFaithful, hAvg, hConst,
    hTrace, hCoercive, hTraceRead, P, hCompatible, hPClosed, inverse, hWeakSolve,
    hSmoothSolve, hEstimate⟩ :=
      OriginalSmoothNeumannInverseIsBoundedByItsActualNormalLift.the_same_mean_zero_neumann_inverse_has_an_estimate_for_every_actual_smooth_normal_lift
  refine ⟨hVol, H, avg, constant, trace, hWeak, hSmooth, hClosed, hFaithful, hAvg, hConst,
    hTrace, hCoercive, hTraceRead, P, hCompatible, hPClosed, inverse, hWeakSolve, hSmoothSolve, ?_⟩
  intro p hp ep dS surf N W₂
  obtain ⟨Aₚ, hAₚ, hApply⟩ := hEstimate p hp
  obtain ⟨K, hK, hMakeLift⟩ :=
    OriginalUnitBallHasItsAssembledPhysicalBesovNormalLift.the_same_unit_ball_has_a_global_normal_lift_controlled_by_its_actual_sphere_Besov_data p hp
  refine ⟨Aₚ * max 1 K, mul_pos hAₚ (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro d₀ fSmooth hSmooth hf hh hSurf hFrep hHrep u
  obtain ⟨uSmooth, approximants, huS, huRep, huJets, hPoisson, hFlux, huTrace, huMean, hApprox,
    hConv, hConvJets, hConvLap, hLp, hLpJets, hLpHessian, hAnyLift⟩ :=
      hApply d₀ fSmooth hSmooth hf hh hFrep hHrep
  obtain ⟨L, hLSmooth, _, _, hLTrace, hLNorm⟩ := hMakeLift hSmooth hh hSurf
  have hLNormal (x : S) : normal L x = hSmooth (x : E4) := (hLTrace x).2.1
  have hLBound : W₂ L ≤ K * (surf hSmooth).toReal ^ (1 / p) := hLNorm
  have hBound : W₂ uSmooth ≤ Aₚ * (N fSmooth + W₂ L) :=
    hAnyLift L hLSmooth hLNormal
  refine ⟨uSmooth, approximants, huS, huRep, huJets, hPoisson, hFlux, huTrace, huMean, hApprox,
    hConv, hConvJets, hConvLap, hLp, hLpJets, hLpHessian, ?_⟩
  have hF : 0 ≤ N fSmooth := ENNReal.toReal_nonneg
  have hS : 0 ≤ (surf hSmooth).toReal ^ (1 / p) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  exact hBound.trans (bound_from_actual_lift hAₚ.le hF hS hLBound)



run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothNeumannInverseHasActualBesovAPrioriEstimate
