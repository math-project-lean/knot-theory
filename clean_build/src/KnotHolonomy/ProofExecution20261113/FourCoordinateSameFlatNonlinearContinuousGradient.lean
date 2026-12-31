import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakL6MorreyRepresentative
import KnotHolonomy.ProofExecution20261113.FourCoordinateFlatNonlinearCutoffSecondWeakDerivatives

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSameFlatNonlinearContinuousGradient

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B491:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_55feaf306c84_B491_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B491" then
    IO.FS.withFile "B491_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem transport_tested_identity {μ : Measure E4} {w g W V φ ψ : E4 → ℝ}
    (hW : W =ᵐ[μ] w) (hV : V =ᵐ[μ] g)
    (h : Integrable (fun x => g x * φ x) μ ∧
      Integrable (fun x => w x * ψ x) μ ∧
      (∫ x, g x * φ x ∂μ) = -(∫ x, w x * ψ x ∂μ)) :
    Integrable (fun x => V x * φ x) μ ∧ Integrable (fun x => W x * ψ x) μ ∧
      (∫ x, V x * φ x ∂μ) = -(∫ x, W x * ψ x ∂μ) := by
  have hLeft : (fun x => V x * φ x) =ᵐ[μ] fun x => g x * φ x := by
    filter_upwards [hV] with x hx
    exact congrArg (fun y : ℝ => y * φ x) hx
  have hRight : (fun x => W x * ψ x) =ᵐ[μ] fun x => w x * ψ x := by
    filter_upwards [hW] with x hx
    exact congrArg (fun y : ℝ => y * ψ x) hx
  refine ⟨h.1.congr hLeft.symm, h.2.1.congr hRight.symm, ?_⟩
  rw [integral_congr_ae hLeft, integral_congr_ae hRight]
  exact h.2.2

run_cmd recordBoundary "EXACT_AE_REPRESENTATIVES_TRANSPORT_BOTH_WEAK_TEST_INTEGRALS"

theorem original_same_flat_cutoff_has_holder_field_and_weak_gradient :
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
      (∀ c j i, WD μ Set.univ j (W c i) (V c j i)) := by
  classical
  intro μ S A D WD
  obtain ⟨C, hC, hMorrey⟩ :=
    FourCoordinateWeakL6MorreyRepresentative.original_compact_weak_w16_holder_one_third_representative
  refine ⟨C, hC, ?_⟩
  intro K O hK hO hOK ν χ ρ hχ hχC hχO hρ hρC hρO hPlateau m q u J hU hJ hEq w G
  obtain ⟨hw, hG, T, hT⟩ :=
    FourCoordinateFlatNonlinearCutoffSecondWeakDerivatives.original_same_flat_nonlinear_weak_limit_cutoff_has_second_derivatives
      K O hK hO hOK χ ρ hχ hχC hχO hρ hρC hρO hPlateau m q u J hU hJ hEq
  have hWExists (c : Fin m) (i : Fin 4) :=
    hMorrey K (w c i) (fun j => G c j i) hK (hw c i).1 (hw c i).2
      (fun j => ⟨(hG c j i).1, (hG c j i).2.1,
        fun φ hφ hφC => (hG c j i).2.2 φ hφ hφC (subset_univ _)⟩)
  have hVExists (c : Fin m) (k i : Fin 4) :=
    hMorrey K (G c k i) (fun j => T c k j i) hK (hG c k i).1 (hG c k i).2.1
      (fun j => ⟨(hT c k j i).1, (hT c k j i).2.1,
        fun φ hφ hφC => (hT c k j i).2.2.1 φ hφ hφC (subset_univ _)⟩)
  choose W hW using hWExists
  choose V hV using hVExists
  refine ⟨hw, hG, T, W, V, hT, hW, hV, ?_⟩
  intro c j i φ hφ hφC hφU
  exact transport_tested_identity (hW c i).2.1 (hV c j i).2.1 ((hG c j i).2.2 φ hφ hφC hφU)

run_cmd recordBoundary "ONE_ACTUAL_MORREY_CONSTANT_FOR_ORIGINAL_FIELD_AND_GRADIENT_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSameFlatNonlinearContinuousGradient
