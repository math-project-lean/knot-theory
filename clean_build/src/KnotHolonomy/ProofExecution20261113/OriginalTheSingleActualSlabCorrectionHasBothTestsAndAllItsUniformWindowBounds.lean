import KnotHolonomy.ProofExecution20261113.OriginalOneLongSlabProjectionPreservesItsFirstTestsAndAllActualAdjointRows
import KnotHolonomy.ProofExecution20261113.OriginalOneSlabProjectionControlsAllMovingWindowsAndTheLastSeam

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter MeasureTheory Set
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ENNReal ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalOneLongSlabProjectionPreservesItsFirstTestsAndAllActualAdjointRows
open OriginalOneSlabProjectionControlsAllMovingWindowsAndTheLastSeam

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSingleActualSlabCorrectionHasBothTestsAndAllItsUniformWindowBounds

universe u

theorem the_single_actual_slab_correction_has_both_tests_and_all_its_uniform_window_bounds :
∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ tests : Set (W →L[ℝ] ℝ),
    let Good := fun η h : ℝ → ℝ => (∀ t, HasDerivAt η (h t) t) ∧ Continuous h
    let shift := fun (η h : ℝ → ℝ) (q q' : W) =>
      ∀ᵐ p ∂ν, q'.fst p = η p.1 • q.fst p ∧
        ∀ i : Fin 4, q'.snd p i = η p.1 • q.snd p i +
          if i = 0 then h p.1 • q.fst p else 0
    let trial := fun q : W =>
      Test q ∧ ∀ η h, Good η h → ∀ q' : W, shift η h q q' → ∀ ℓ ∈ tests, ℓ q' = 0
    ∃ raw : Submodule ℝ W,
      (∀ q, q ∈ raw ↔ trial q) ∧
      (∀ q ∈ raw, Test q) ∧
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ f, ∀ q ∈ raw, ⟪f - D (S f), q.snd⟫_ℝ = 0) ∧
      (∀ (g : H) (f : Y),
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ ℓ ∈ tests, ℓ (WithLp.toLp 2 (g, f)) = 0 →
          ℓ (WithLp.toLp 2 (w, r)) = 0) ∧
        (∀ q : W, trial q →
          (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0)) ∧
      (∀ (g : H) (R H₀ : Y), (∀ᵐ p ∂ν, R p 0 = 0) →
        let f := R + H₀
        let r := f - D (S f)
        let w := g - J (S f)
        let wt := fun t : ℝ => 1 + t - a
        let E := (∫ p, wt p.1 * ‖R p‖ ^ 2 ∂ν) + (wt b) ^ 2 * ‖H₀‖ ^ 2
        (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E ∧
        (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E ∧
        (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
          125 * E) ∧
        wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
          216 * Real.exp 6 * E) ∧
      ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
        let τ := volume.restrict U
        let Z := Lp ℍᵣ 2 τ
        c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν →
        IsOpen U →
        ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (A z).toContinuousLinearEquiv.toContinuousLinearMap) U →
        (∀ k i, ContinuousOn (M k i) U) →
        (∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) ∧
          (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) * ‖f‖ ∧
            ((∀ᵐ p ∂ν, ‖g p‖ = 1) → ∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
            ∀ (C B' : Fin 4 → E₄ → ℍᵣ),
              (∀ i, ContinuousOn (C i) U) → (∀ i, ContinuousOn (B' i) U) →
              ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
              let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
                B' i z * φ z - φ z * C i z
              let row := fun (z : H) (d : Y) =>
                (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA tests Good shift trial
  obtain ⟨raw, htrial, hTest, hstable, hproj⟩ :=
    one_long_slab_projection_preserves_its_first_tests_and_all_actual_adjoint_rows
      X μ a b B A hab hBA tests
  refine ⟨raw, htrial, hTest, ?_⟩
  intro V J D
  obtain ⟨S, hleft, horth, hrows, hpull⟩ := hproj
  refine ⟨S, hleft, horth, hrows, ?_, hpull⟩
  apply one_slab_projection_controls_all_moving_windows_and_the_last_seam
    X μ a b B A hab hBA raw hTest S horth
  intro η h hη hh q hq
  obtain ⟨q', hmem, hshift⟩ := hstable η h ⟨hη, hh⟩ q hq
  refine ⟨q', hmem, ?_⟩
  exact hshift.mono fun _ hp => hp.2

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ tests : Set (W →L[ℝ] ℝ),
    let Good := fun η h : ℝ → ℝ => (∀ t, HasDerivAt η (h t) t) ∧ Continuous h
    let shift := fun (η h : ℝ → ℝ) (q q' : W) =>
      ∀ᵐ p ∂ν, q'.fst p = η p.1 • q.fst p ∧
        ∀ i : Fin 4, q'.snd p i = η p.1 • q.snd p i +
          if i = 0 then h p.1 • q.fst p else 0
    let trial := fun q : W =>
      Test q ∧ ∀ η h, Good η h → ∀ q' : W, shift η h q q' → ∀ ℓ ∈ tests, ℓ q' = 0
    ∃ raw : Submodule ℝ W,
      (∀ q, q ∈ raw ↔ trial q) ∧
      (∀ q ∈ raw, Test q) ∧
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ f, ∀ q ∈ raw, ⟪f - D (S f), q.snd⟫_ℝ = 0) ∧
      (∀ (g : H) (f : Y),
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ ℓ ∈ tests, ℓ (WithLp.toLp 2 (g, f)) = 0 →
          ℓ (WithLp.toLp 2 (w, r)) = 0) ∧
        (∀ q : W, trial q →
          (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0)) ∧
      (∀ (g : H) (R H₀ : Y), (∀ᵐ p ∂ν, R p 0 = 0) →
        let f := R + H₀
        let r := f - D (S f)
        let w := g - J (S f)
        let wt := fun t : ℝ => 1 + t - a
        let E := (∫ p, wt p.1 * ‖R p‖ ^ 2 ∂ν) + (wt b) ^ 2 * ‖H₀‖ ^ 2
        (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E ∧
        (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E ∧
        (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
          125 * E) ∧
        wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
          216 * Real.exp 6 * E) ∧
      ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
        let τ := volume.restrict U
        let Z := Lp ℍᵣ 2 τ
        c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν →
        IsOpen U →
        ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (A z).toContinuousLinearEquiv.toContinuousLinearMap) U →
        (∀ k i, ContinuousOn (M k i) U) →
        (∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) ∧
          (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) * ‖f‖ ∧
            ((∀ᵐ p ∂ν, ‖g p‖ = 1) → ∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
            ∀ (C B' : Fin 4 → E₄ → ℍᵣ),
              (∀ i, ContinuousOn (C i) U) → (∀ i, ContinuousOn (B' i) U) →
              ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
              let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
                B' i z * φ z - φ z * C i z
              let row := fun (z : H) (d : Y) =>
                (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := the_single_actual_slab_correction_has_both_tests_and_all_its_uniform_window_bounds.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSingleActualSlabCorrectionHasBothTestsAndAllItsUniformWindowBounds
