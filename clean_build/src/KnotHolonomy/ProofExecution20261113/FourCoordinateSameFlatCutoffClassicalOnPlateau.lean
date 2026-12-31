import KnotHolonomy.ProofExecution20261113.FourCoordinateSameFlatNonlinearContinuousGradient
import KnotHolonomy.ProofExecution20261113.FourCoordinateActualContinuousWeakGradientClassicalC1
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSameFlatCutoffClassicalOnPlateau

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B497:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ca5b5458e4fc_B497_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B497" then
    IO.FS.withFile "B497_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

theorem original_same_flat_weak_limit_is_classical_on_actual_cutoff_plateau :
  let μ : Measure E4 := volume;
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
  let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
  let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
  let WD := fun (ν : Measure E4) (O : Set E4) (j : Fin 4) (u v : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => v x * φ x) ν ∧
      Integrable (fun x : E4 => u x * D φ j x) ν ∧
      (∫ x : E4, v x * φ x ∂ν) = -(∫ x : E4, u x * D φ j x ∂ν);
  ∃ C : ℝ, 0 < C ∧
  ∀ (K O : Set E4), IsCompact K → IsOpen O → O ⊆ K →
  let ν := μ.restrict K;
  ∀ χ ρ : E4 → ℝ,
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ O →
    (∀ x ∈ tsupport χ, ρ x = 1 ∧ ∀ j : Fin 4, D ρ j x = 0) →
  ∀ (m : ℕ) (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → ℝ)
    (u : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ),
    (∀ c i, MemLp (u c i) 6 ν ∧ MemLp (u c i) ⊤ ν) →
    (∀ c j i, MemLp (J c j i) 6 ν ∧ WD ν O j (u c i) (J c j i)) →
    (∀ᵐ x ∂(μ.restrict O), ∀ c a,
      (∑ j : Fin 4, ∑ i : Fin 4, A j a i * J c j i x) =
        -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
          q c a d j e i * u d j x * u e i x)) →
  ∀ P : Set E4, IsOpen P → P ⊆ O →
    (∀ x ∈ P, χ x = 1 ∧ ∀ j : Fin 4, D χ j x = 0) →
    let w := fun c i (x : E4) => χ x * u c i x;
    let G := fun c j i (x : E4) => χ x * J c j i x + D χ j x * u c i x;
    (∀ c i, MemLp (w c i) 6 μ ∧ Function.support (w c i) ⊆ K) ∧
    (∀ c j i, MemLp (G c j i) 6 μ ∧ Function.support (G c j i) ⊆ K ∧
      WD μ Set.univ j (w c i) (G c j i)) ∧
    ∃ (T : Fin m → Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
      (W : Fin m → Fin 4 → E4 → ℝ) (V : Fin m → Fin 4 → Fin 4 → E4 → ℝ),
      (∀ c k j i, MemLp (T c k j i) 6 μ ∧ Function.support (T c k j i) ⊆ K ∧
        WD μ Set.univ j (G c k i) (T c k j i) ∧
        WD μ Set.univ k (G c j i) (T c k j i)) ∧
      (∀ c i, Continuous (W c i) ∧ W c i =ᵐ[μ] w c i ∧ Function.support (W c i) ⊆ K ∧
        (∀ x : E4, ‖W c i x‖ ≤ C * ((eLpNorm (w c i) 6 μ).toReal +
          ∑ j : Fin 4, (eLpNorm (G c j i) 6 μ).toReal)) ∧
        (∀ x y : E4, ‖W c i x - W c i y‖ ≤
          C * (∑ j : Fin 4, (eLpNorm (G c j i) 6 μ).toReal) * (dist x y) ^ (1 / 3 : ℝ))) ∧
      (∀ c k i, Continuous (V c k i) ∧ V c k i =ᵐ[μ] G c k i ∧
        Function.support (V c k i) ⊆ K ∧
        (∀ x : E4, ‖V c k i x‖ ≤ C * ((eLpNorm (G c k i) 6 μ).toReal +
          ∑ j : Fin 4, (eLpNorm (T c k j i) 6 μ).toReal)) ∧
        (∀ x y : E4, ‖V c k i x - V c k i y‖ ≤
          C * (∑ j : Fin 4, (eLpNorm (T c k j i) 6 μ).toReal) * (dist x y) ^ (1 / 3 : ℝ))) ∧
      (∀ c j i, WD μ Set.univ j (W c i) (V c j i)) ∧
      (∀ c i, ContDiff ℝ 1 (W c i)) ∧
      (∀ c j i (x : E4), D (W c i) j x = V c j i x) ∧
      (∀ c i, W c i =ᵐ[μ.restrict P] u c i) ∧
      (∀ c j i, D (W c i) j =ᵐ[μ.restrict P] J c j i) ∧
      ∀ (x : E4), x ∈ P → ∀ (c : Fin m) (a : Fin 4),
        (∑ j : Fin 4, ∑ i : Fin 4, A j a i * D (W c i) j x) =
          -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
            q c a d j e i * W d j x * W e i x) := by
  intro μ S A D WD
  obtain ⟨C, hC, hCutoff⟩ :=
    FourCoordinateSameFlatNonlinearContinuousGradient.original_same_flat_cutoff_has_holder_field_and_weak_gradient
  refine ⟨C, hC, ?_⟩
  intro K O hK hO hOK ν χ ρ hχSmooth hχCompact hχSupport hρSmooth hρCompact hρSupport hρ
    m q u J hu hJ heq P hP hPO hPlateau w G
  obtain ⟨hw, hG, T, W, V, hT, hW, hV, hWV⟩ :=
    hCutoff K O hK hO hOK χ ρ hχSmooth hχCompact hχSupport hρSmooth hρCompact hρSupport hρ
      m q u J hu hJ heq
  have hClassical (c : Fin m) (i : Fin 4) :
      ContDiff ℝ 1 (W c i) ∧ ∀ (j : Fin 4) (x : E4), D (W c i) j x = V c j i x := by
    let a : ℝ := C * (∑ j : Fin 4, (eLpNorm (G c j i) 6 μ).toReal)
    let b (k : Fin 4) : ℝ := C * (∑ j : Fin 4, (eLpNorm (T c k j i) 6 μ).toReal)
    have ha : 0 ≤ a := mul_nonneg hC.le (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have hb (k : Fin 4) : 0 ≤ b k :=
      mul_nonneg hC.le (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have hwLp : MemLp (W c i) 6 μ := (memLp_congr_ae (hW c i).2.1).2 (hw c i).1
    have hvLp (k : Fin 4) : MemLp (V c k i) 6 μ := (memLp_congr_ae (hV c k i).2.1).2 (hG c k i).1
    obtain ⟨hSmooth, _, hDeriv⟩ :=
      FourCoordinateActualContinuousWeakGradientClassicalC1.original_actual_continuous_weak_gradient_is_classical_c1
        K (W c i) (fun j => V c j i) hK hwLp (hW c i).2.2.1
        (fun j => ⟨hvLp j, (hV c j i).2.2.1,
          fun φ hφ hφc => hWV c j i φ hφ hφc (Set.subset_univ _)⟩)
        (hW c i).1 (fun j => (hV c j i).1) a b ha hb
        (hW c i).2.2.2.2 (fun j => (hV c j i).2.2.2.2)
    exact ⟨hSmooth, fun j x => hDeriv x j⟩
  have hDeriv (c : Fin m) (j i : Fin 4) (x : E4) : D (W c i) j x = V c j i x :=
    (hClassical c i).2 j x
  have hWp (c : Fin m) (i : Fin 4) : W c i =ᵐ[μ.restrict P] u c i := by
    have hw_eq : Set.EqOn (w c i) (u c i) P := by
      intro x hx
      simp [w, (hPlateau x hx).1]
    exact (hW c i).2.1.restrict.trans (hw_eq.aeEq_restrict hP.measurableSet)
  have hVp (c : Fin m) (j i : Fin 4) : V c j i =ᵐ[μ.restrict P] J c j i := by
    have hG_eq : Set.EqOn (G c j i) (J c j i) P := by
      intro x hx
      simp [G, (hPlateau x hx).1, (hPlateau x hx).2 j]
    exact (hV c j i).2.1.restrict.trans (hG_eq.aeEq_restrict hP.measurableSet)
  have hDp (c : Fin m) (j i : Fin 4) : D (W c i) j =ᵐ[μ.restrict P] J c j i := by
    filter_upwards [hVp c j i] with x hx
    exact (hDeriv c j i x).trans hx
  let leftSide (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
    ∑ j : Fin 4, ∑ i : Fin 4, A j a i * V c j i x
  let rightSide (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
    -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
        q c a d j e i * W d j x * W e i x)
  have hLeft (c : Fin m) (a : Fin 4) : Continuous (leftSide c a) :=
    continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun i _ => continuous_const.mul (hV c j i).1
  have hRight (c : Fin m) (a : Fin 4) : Continuous (rightSide c a) :=
    (continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun e _ =>
          continuous_finsetSum _ fun i _ =>
            (continuous_const.mul (hW d j).1).mul (hW e i).1).neg
  have hWAll : ∀ᵐ x ∂(μ.restrict P), ∀ c i, W c i x = u c i x :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun i => hWp c i
  have hVAll : ∀ᵐ x ∂(μ.restrict P), ∀ c j i, V c j i x = J c j i x :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun j => ae_all_iff.2 fun i => hVp c j i
  have hEquation (c : Fin m) (a : Fin 4) :
      Set.EqOn (leftSide c a) (rightSide c a) P := by
    have hOriginalOnP := ae_restrict_of_ae_restrict_of_subset hPO heq
    have hSides : leftSide c a =ᵐ[μ.restrict P] rightSide c a := by
      filter_upwards [hWAll, hVAll, hOriginalOnP] with x hWx hVx hx
      simpa only [leftSide, rightSide, hWx, hVx] using hx c a
    exact Measure.eqOn_open_of_ae_eq hSides hP (hLeft c a).continuousOn (hRight c a).continuousOn
  refine ⟨hw, hG, T, W, V, hT, hW, hV, hWV, fun c i => (hClassical c i).1,
    hDeriv, hWp, hDp, ?_⟩
  intro x hx c a
  simpa only [leftSide, rightSide, hDeriv] using hEquation c a hx

run_cmd recordBoundary "SAME_C1_REPRESENTATIVE_AND_LITERAL_SIGNED_PLATEAU_EQUATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSameFlatCutoffClassicalOnPlateau
