import KnotHolonomy.ProofExecution20261113.OriginalTheActualFrameAndJacobianControlAllFivePulledSlabRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledFirstRowsSeeOnlyTheWindowMass
import KnotHolonomy.ProofExecution20261113.OriginalInteriorAndTerminalReadsUseTheSameLocalCorrection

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
open OriginalTheActualFrameAndJacobianControlAllFivePulledSlabRows
open OriginalTheSamePulledFirstRowsSeeOnlyTheWindowMass
open OriginalInteriorAndTerminalReadsUseTheSameLocalCorrection

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPulledChartUsesTheOneSelectedResidualWithoutAnyProjectionComparison

universe u

private theorem unit_pullback
    {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω}
    {τ : Measure E₄} {π : E₄ → Ω} {c : ℝ≥0∞}
    (hπ : Measurable π) (hle : τ.map π ≤ c • ν)
    (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ)
    (g : Lp ℍᵣ 2 ν) (v : Lp ℍᵣ 2 τ)
    (hv : ⇑v =ᵐ[τ] fun z => A z (g (π z)))
    (hg : ∀ᵐ p ∂ν, ‖g p‖ = 1) :
    ∀ᵐ z ∂τ, ‖v z‖ = 1 := by
  have hscaled : ∀ᵐ p ∂c • ν, ‖g p‖ = 1 :=
    Measure.ae_smul_measure hg c
  have hmapped : ∀ᵐ p ∂τ.map π, ‖g p‖ = 1 :=
    hscaled.filter_mono (ae_mono hle)
  have hcomp : ∀ᵐ z ∂τ, ‖g (π z)‖ = 1 :=
    ae_of_ae_map hπ.aemeasurable hmapped
  filter_upwards [hv, hcomp] with z hz hg'
  rw [hz]
  exact ((A z).norm_map (g (π z))).trans hg'

theorem every_pulled_chart_uses_the_one_selected_residual_without_any_projection_comparison :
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
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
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
          ∀ (w g : H) (r : Y) (C : W → Prop),
          (∀ᵐ p ∂ν, ‖g p‖ = 1) →
          (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
            (∀ q, C q → L q.fst = K q.snd) → L w = K r) →
          ∀ E : ℝ,
          (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            125 * E) →
          (1 + b - a) * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            216 * Real.exp 6 * E →
          (∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
          (∀ s : ℝ, (∀ᵐ z ∂τ, |(π z).1 - s| ≤ 2) →
            ‖P w - P g‖ ^ 2 ≤ c.toReal * (125 * E) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖r p‖ ^ 2 ∂ν)) ∧
          ((∀ᵐ z ∂τ, b - 6 ≤ (π z).1) →
            (1 + b - a) * ‖P w - P g‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖r p‖ ^ 2 ∂ν)) ∧
          (∀ D : Set (ℝ × X), MeasurableSet D → (∀ᵐ z ∂τ, π z ∈ D) →
            ‖P w - P g‖ ^ 2 ≤ c.toReal * (∫ p in D, ‖w p - g p‖ ^ 2 ∂ν) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in D, ‖r p‖ ^ 2 ∂ν)) ∧
          ∀ (C' B' : Fin 4 → E₄ → ℍᵣ),
            (∀ i, ContinuousOn (C' i) U) → (∀ i, ContinuousOn (B' i) U) →
            ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
            ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
            let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
              B' i z * φ z - φ z * C' i z
            let row := fun (z : H) (d : Y) =>
              (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
            (∀ q : W, C q → row q.fst q.snd = 0) → row w r = 0 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw
    U π c τ Z hc hπ hle hU frame M K hK hframe hM hsq
  obtain ⟨_, _, _, _, hpull⟩ :=
    the_actual_frame_and_jacobian_control_all_five_pulled_slab_rows
      X μ a b B A hab hBA raw hraw
  obtain ⟨P, T, hP, hT, hnP, hnT, _⟩ :=
    hpull U π c hc hπ hle hU frame M K hK hframe hM hsq
  refine ⟨P, T, hP, hT, hnP, hnT, ?_⟩
  intro w g r C hg hdual E hw htail
  obtain ⟨hmid, hend⟩ :=
    interior_and_terminal_reads_use_the_same_local_correction
      X μ a b hab U π c hc hπ hle hU frame M K hK
      P T hP hT hnP hnT w g r C hdual E hw htail
  exact ⟨unit_pullback hπ hle frame g (P g) (hP g) hg, hmid, hend,
    the_same_pulled_first_rows_see_only_the_window_mass
      X μ a b U π c hc hπ hle hU frame M K hK P T hP hT hnP hnT w g r C hdual⟩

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
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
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
          ∀ (w g : H) (r : Y) (C : W → Prop),
          (∀ᵐ p ∂ν, ‖g p‖ = 1) →
          (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
            (∀ q, C q → L q.fst = K q.snd) → L w = K r) →
          ∀ E : ℝ,
          (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            125 * E) →
          (1 + b - a) * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            216 * Real.exp 6 * E →
          (∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
          (∀ s : ℝ, (∀ᵐ z ∂τ, |(π z).1 - s| ≤ 2) →
            ‖P w - P g‖ ^ 2 ≤ c.toReal * (125 * E) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖r p‖ ^ 2 ∂ν)) ∧
          ((∀ᵐ z ∂τ, b - 6 ≤ (π z).1) →
            (1 + b - a) * ‖P w - P g‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖r p‖ ^ 2 ∂ν)) ∧
          (∀ D : Set (ℝ × X), MeasurableSet D → (∀ᵐ z ∂τ, π z ∈ D) →
            ‖P w - P g‖ ^ 2 ≤ c.toReal * (∫ p in D, ‖w p - g p‖ ^ 2 ∂ν) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
              Real.sqrt (∫ p in D, ‖r p‖ ^ 2 ∂ν)) ∧
          ∀ (C' B' : Fin 4 → E₄ → ℍᵣ),
            (∀ i, ContinuousOn (C' i) U) → (∀ i, ContinuousOn (B' i) U) →
            ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
            ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
            let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
              B' i z * φ z - φ z * C' i z
            let row := fun (z : H) (d : Y) =>
              (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
            (∀ q : W, C q → row q.fst q.snd = 0) → row w r = 0 := every_pulled_chart_uses_the_one_selected_residual_without_any_projection_comparison.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryPulledChartUsesTheOneSelectedResidualWithoutAnyProjectionComparison
