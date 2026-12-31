import KnotHolonomy.ProofExecution20261113.OriginalTheRegularProbeBoundsAndBothTestsReturnOnTheWholeBall
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTerminalWindowsHaveSmallQuadraticallyScaledPhysicalRows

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
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalTheRegularProbeBoundsAndBothTestsReturnOnTheWholeBall
open OriginalTheSameTerminalWindowsHaveSmallQuadraticallyScaledPhysicalRows

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalProbeKeepsBothTestsAndAllTerminalMassBounds

universe u

theorem one_physical_probe_keeps_both_tests_and_all_terminal_mass_bounds :
  ∀ (X : Type u) [MeasurableSpace X] [TopologicalSpace X] (μ : Measure X) [SigmaFinite μ]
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
      ∀ (P₀ : Type u) [MeasurableSpace P₀]
        (W' : Set P₀) (q : E₄ → P₀) (ξ₀ : P₀ → ℝ × X)
        (Γ : Type) [Fintype Γ] [Group Γ]
        (b₀ : E₄) (L₀ : E₄ ≃L[ℝ] E₄)
        (D U Z₀ : Set E₄) (O : Γ → E₄ ≃ₜ E₄) (t : ℝ),
        let V := U \ Z₀
        volume.restrict V = volume.restrict U →
        let α := actualAffineCoordinateEquiv b₀ L₀
        0 < t →
        α '' V ⊆ D →
        MapsTo (q ∘ α) V W' →
        InjOn ξ₀ W' →
        (∀ δ γ y, O δ (O γ y) = O (δ * γ) y) →
        (∀ δ, MapsTo (O δ) D D) →
        (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) →
        let π := ξ₀ ∘ q ∘ α
        let κ := fun δ x => α.symm (O δ (α x))
        ∀ (μ₀ : Measure P₀) (W₀ : Set P₀) (Ω : Set E₄) (d : E₄ → ℝ),
        let D₁ := fun z => ∑ δ, d ((O δ).symm (α z))
        let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
        MeasurableSet W' →
        W' ⊆ W₀ →
        Measurable q →
        Measurable ξ₀ →
        (μ₀.restrict W').map ξ₀ = ν.restrict (ξ₀ '' W') →
        AEMeasurable d (volume.restrict Ω) →
        (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d y) →
        η.map q = μ₀.restrict W₀ →
        α '' V ⊆ Ω →
        IsOpen V →
        (∀ δ, MeasurePreserving (O δ) volume volume) →
        (∀ δ, (O δ) '' Ω = Ω) →
        0 < D₁ 0 →
        (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
        (∀ δ, ContinuousOn (fun z => d ((O δ).symm (α z))) V) →
        ∀ c : ℝ≥0∞,
        let τ := volume.restrict V
        let Z := Lp ℍᵣ 2 τ
        c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν →
        ∀ (frame : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) V →
        (∀ k i, ContinuousOn (M k i) V) →
        (∀ z ∈ V, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
          ∀ (σ : X → EuclideanSpace ℝ (Fin 3)) (D₀ : Fin 4 → X → F₃)
            (B' A' : Fin 4 → ℝ × X → ℍᵣ),
          let ξ := fun p : ℝ × X => (p.1, σ p.2)
          (∀ᵐ p ∂ν, ∀ k, (B' k p).re = 0 ∧ (A' k p).re = 0) →
          let χ := ξ ∘ π
          let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          (∀ z ∈ V, (π z).1 ∈ Icc a b ∧ ContDiffAt ℝ 1 χ z ∧
            ∀ i, fderiv ℝ χ z (e i) = ∑ k, M k i z • D₀ k (π z).2) →
          let C := fun q : W =>
            ∃ U₀ : F₃ → ℍᵣ,
              (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U₀ (t, σ y)) ∧
              ∀ᵐ p ∂ν, q.fst p = U₀ (ξ p) ∧ ∀ i, q.snd p i =
                fderiv ℝ U₀ (ξ p) (D₀ i p.2) + B' i p * U₀ (ξ p) - U₀ (ξ p) * A' i p
          ∀ (w g : H) (r : Y),
          (∀ᵐ p ∂ν, ‖g p‖ = 1) →
          (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
            (∀ q, C q → L q.fst = K q.snd) → L w = K r) →
          ∀ E : ℝ,
          (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            125 * E) →
          (1 + b - a) * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            216 * Real.exp 6 * E →
          ∀ (Ac Bc C₀ : Fin 4 → E₄ → ℍᵣ),
            (∀ x : ℍᵣ, ContDiffOn ℝ 1 (fun z => frame z x) V) →
            (∀ z ∈ V, ∀ x y, frame z (x * y) = frame z x * frame z y) →
            (∀ z ∈ V, ∀ x i, fderiv ℝ (fun w => frame w x) z (e i) =
              frame z x * C₀ i z - C₀ i z * frame z x) →
            (∀ i, ContinuousOn (Ac i) V) → (∀ i, ContinuousOn (Bc i) V) →
            (∀ᵐ z ∂τ, ∀ i,
              C₀ i z + (∑ k, M k i z • frame z (B' k (π z))) = Bc i z ∧
              C₀ i z + (∑ k, M k i z • frame z (A' k (π z))) = Ac i z) →
            ∀ (G : E₄ → Matrix (Fin 4) (Fin 4) ℝ),
            let M₀ := fun z => Matrix.of (fun k i => M k i z)
            let H₀ := fun z => (G z)⁻¹
            (∀ z ∈ V, (M₀ z)ᵀ * M₀ z = t ^ 2 • G z) →
            (∀ z ∈ V, (G z).PosDef) →
            ContinuousOn G V →
            (∀ δ, ContDiff ℝ 1 (κ δ)) →
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
            (∀ x ∈ V, ∃ D' : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D' : E₄ →L[ℝ] F₃) x) →
            ContinuousOn π V →
            MapsTo π V (Ioo a b ×ˢ Set.univ) →
            (let Z₀ := fun (U : F₃ → ℍᵣ) (p : ℝ × X) (i : Fin 4) =>
               fderiv ℝ U (ξ p) (D₀ i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
             ∀ (chartMap : E₄ → ℝ × X) (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E₄ → E₄)
               (V K : Set E₄) (v : E₄ → ℍᵣ),
             let χ := ξ ∘ chartMap
             IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
             ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
             (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
             (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
             (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
               ∃ D : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D : E₄ →L[ℝ] F₃) x) →
             ∀ L : E₄ → F₃ →L[ℝ] ℍᵣ, (∀ x ∉ K, L x = 0) →
             (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
             ContinuousOn chartMap K → MapsTo chartMap K (Ioo a b ×ˢ Set.univ) →
             ∃ U : F₃ → ℍᵣ, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
               (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
               (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) ∧
               let g := fun p => ∑ i : Fin 4, ⟪r p i, Z₀ U p i⟫_ℝ
               Integrable g ν ∧ (∫ p, g p ∂ν) = 0 ∧ (∀ p ∉ chartMap '' K, g p = 0)) →
            0 ≤ E →
            (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E →
            ∃ W' b' : Z, ∃ R : Fin 4 → Z,
            (⇑W' =ᵐ[τ] fun u => frame u (w (π u))) ∧
            (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
            (∀ i, MemLp (⇑(R i)) 2 (volume.restrict U)) ∧
            MemLp (⇑W') 2 τ ∧
            (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) =
              (∑ i, ‖R i‖) ∧
            (∀ s : ℝ, (∀ᵐ z ∂τ, |(π z).1 - s| ≤ 2) →
              ‖W' - b'‖ ^ 2 ≤ c.toReal * (125 * E) ∧
              (∑ i, ‖R i‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖r p‖ ^ 2 ∂ν)) ∧
            ((∀ᵐ z ∂τ, b - 6 ≤ (π z).1) →
              (1 + b - a) * ‖W' - b'‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E) ∧
              (∑ i, ‖R i‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖r p‖ ^ 2 ∂ν)) ∧
            (∀ D : Set (ℝ × X), MeasurableSet D → (∀ᵐ z ∂τ, π z ∈ D) →
              ‖W' - b'‖ ^ 2 ≤ c.toReal * (∫ p in D, ‖w p - g p‖ ^ 2 ∂ν) ∧
              (∑ i, ‖R i‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (∫ p in D, ‖r p‖ ^ 2 ∂ν)) ∧
            (∀ (n N j : ℕ),
            let L := n + 1
            a ≤ (n : ℝ) → n + L + 12 + L ^ 6 ≤ N → (N : ℝ) - 1 < b →
            N - L - 3 ≤ j → j < N - 3 → (∀ᵐ z ∂τ, |(π z).1 - (j : ℝ)| ≤ 2) →
            let Δ := ∫ p in {p : ℝ × X | |p.1 - (j : ℝ)| ≤ 2}, ‖r p‖ ^ 2 ∂ν
            (Icc ((j : ℝ) - 2) ((j : ℝ) + 2) ⊆ Icc a b) ∧
            (∀ t : ℝ, |t - (j : ℝ)| ≤ 2 → (L : ℝ) ^ 6 ≤ 1 + t - a) ∧
            (L : ℝ) ^ 6 * Δ ≤ 25 * E ∧
            ‖W' - b'‖ ^ 2 ≤ c.toReal * (125 * E) ∧
            (L : ℝ) * (∑ i, ‖((L : ℝ) ^ 2) • R i‖) ≤
              16 * K * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E)) ∧
            ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
            let u := fun i z => fderiv ℝ φ z (e i) + Bc i z * φ z - φ z * Ac i z
            let g₀ := fun i j z => D₁ z / D₁ 0 * H₀ z j i
            (∀ i, MemLp (u i) 2 τ) ∧
            (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W' x, u i x⟫_ℝ ∂τ) = 0) ∧
            Integrable (fun z => ∑ i, ∑ j, g₀ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
            (∫ z, ∑ i, ∑ j, g₀ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0 := by
  intro X _ _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw
    P₀ _ W' q ξ₀ Γ _ _ b₀ L₀ D U Z₀ O t V heq α ht hD hq hinj hact hO horbit
    π κ μ₀ W₀ Ω d D₁ η hW' hsub hmq hmξ hmap hmd hpos hη hΩ hV
    hpres hstab hD₁ hregD hcD c τ Z hc hπ hle frame M K hK hframe hM hsq
    σ D₀ B' A' ξ him χ e hχ C w g r hg hdual E hw htail
    Ac Bc C₀ hreg hmul hcol hAc hBc hcoeff G M₀ H₀ hgram hp hG
    hκ hcomp horbχ hder hcont hinto hgen hE hbudget
  obtain ⟨P, T, hP, hT, hnP, hnT, hpairs⟩ :=
    the_regular_probe_bounds_and_both_tests_return_on_the_whole_ball
      X μ a b B A hab hBA raw hraw
      P₀ W' q ξ₀ Γ b₀ L₀ D U Z₀ O t heq ht hD hq hinj hact hO horbit
      μ₀ W₀ Ω d hW' hsub hmq hmξ hmap hmd hpos hη hΩ hV hpres hstab hD₁ hregD hcD
      c hc hπ hle frame M K hK hframe hM hsq
  obtain ⟨hR, hW, hsum, hunit, hwin, hend, hset, hprobe⟩ :=
    hpairs σ D₀ B' A' him hχ w g r hg hdual E hw htail
  refine ⟨P w, P g, fun i => T i r, hP w, hunit, hR, hW, hsum, hwin, hend, hset, ?_, ?_⟩
  · exact the_same_terminal_windows_have_small_quadratically_scaled_physical_rows
      X μ a b hab V π c hc hπ hle hV frame M K hK P T hP hT hnP hnT
      w g r C hdual E hw htail hE hbudget
  · exact hprobe Ac Bc C₀ hreg hmul hcol hAc hBc hcoeff G hgram hp hG
      hκ hcomp horbχ hder hcont hinto hgen

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] [TopologicalSpace X] (μ : Measure X) [SigmaFinite μ]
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
      ∀ (P₀ : Type u) [MeasurableSpace P₀]
        (W' : Set P₀) (q : E₄ → P₀) (ξ₀ : P₀ → ℝ × X)
        (Γ : Type) [Fintype Γ] [Group Γ]
        (b₀ : E₄) (L₀ : E₄ ≃L[ℝ] E₄)
        (D U Z₀ : Set E₄) (O : Γ → E₄ ≃ₜ E₄) (t : ℝ),
        let V := U \ Z₀
        volume.restrict V = volume.restrict U →
        let α := actualAffineCoordinateEquiv b₀ L₀
        0 < t →
        α '' V ⊆ D →
        MapsTo (q ∘ α) V W' →
        InjOn ξ₀ W' →
        (∀ δ γ y, O δ (O γ y) = O (δ * γ) y) →
        (∀ δ, MapsTo (O δ) D D) →
        (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) →
        let π := ξ₀ ∘ q ∘ α
        let κ := fun δ x => α.symm (O δ (α x))
        ∀ (μ₀ : Measure P₀) (W₀ : Set P₀) (Ω : Set E₄) (d : E₄ → ℝ),
        let D₁ := fun z => ∑ δ, d ((O δ).symm (α z))
        let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
        MeasurableSet W' →
        W' ⊆ W₀ →
        Measurable q →
        Measurable ξ₀ →
        (μ₀.restrict W').map ξ₀ = ν.restrict (ξ₀ '' W') →
        AEMeasurable d (volume.restrict Ω) →
        (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d y) →
        η.map q = μ₀.restrict W₀ →
        α '' V ⊆ Ω →
        IsOpen V →
        (∀ δ, MeasurePreserving (O δ) volume volume) →
        (∀ δ, (O δ) '' Ω = Ω) →
        0 < D₁ 0 →
        (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
        (∀ δ, ContinuousOn (fun z => d ((O δ).symm (α z))) V) →
        ∀ c : ℝ≥0∞,
        let τ := volume.restrict V
        let Z := Lp ℍᵣ 2 τ
        c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν →
        ∀ (frame : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) V →
        (∀ k i, ContinuousOn (M k i) V) →
        (∀ z ∈ V, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
          ∀ (σ : X → EuclideanSpace ℝ (Fin 3)) (D₀ : Fin 4 → X → F₃)
            (B' A' : Fin 4 → ℝ × X → ℍᵣ),
          let ξ := fun p : ℝ × X => (p.1, σ p.2)
          (∀ᵐ p ∂ν, ∀ k, (B' k p).re = 0 ∧ (A' k p).re = 0) →
          let χ := ξ ∘ π
          let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          (∀ z ∈ V, (π z).1 ∈ Icc a b ∧ ContDiffAt ℝ 1 χ z ∧
            ∀ i, fderiv ℝ χ z (e i) = ∑ k, M k i z • D₀ k (π z).2) →
          let C := fun q : W =>
            ∃ U₀ : F₃ → ℍᵣ,
              (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U₀ (t, σ y)) ∧
              ∀ᵐ p ∂ν, q.fst p = U₀ (ξ p) ∧ ∀ i, q.snd p i =
                fderiv ℝ U₀ (ξ p) (D₀ i p.2) + B' i p * U₀ (ξ p) - U₀ (ξ p) * A' i p
          ∀ (w g : H) (r : Y),
          (∀ᵐ p ∂ν, ‖g p‖ = 1) →
          (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
            (∀ q, C q → L q.fst = K q.snd) → L w = K r) →
          ∀ E : ℝ,
          (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            125 * E) →
          (1 + b - a) * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
            216 * Real.exp 6 * E →
          ∀ (Ac Bc C₀ : Fin 4 → E₄ → ℍᵣ),
            (∀ x : ℍᵣ, ContDiffOn ℝ 1 (fun z => frame z x) V) →
            (∀ z ∈ V, ∀ x y, frame z (x * y) = frame z x * frame z y) →
            (∀ z ∈ V, ∀ x i, fderiv ℝ (fun w => frame w x) z (e i) =
              frame z x * C₀ i z - C₀ i z * frame z x) →
            (∀ i, ContinuousOn (Ac i) V) → (∀ i, ContinuousOn (Bc i) V) →
            (∀ᵐ z ∂τ, ∀ i,
              C₀ i z + (∑ k, M k i z • frame z (B' k (π z))) = Bc i z ∧
              C₀ i z + (∑ k, M k i z • frame z (A' k (π z))) = Ac i z) →
            ∀ (G : E₄ → Matrix (Fin 4) (Fin 4) ℝ),
            let M₀ := fun z => Matrix.of (fun k i => M k i z)
            let H₀ := fun z => (G z)⁻¹
            (∀ z ∈ V, (M₀ z)ᵀ * M₀ z = t ^ 2 • G z) →
            (∀ z ∈ V, (G z).PosDef) →
            ContinuousOn G V →
            (∀ δ, ContDiff ℝ 1 (κ δ)) →
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
            (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
            (∀ x ∈ V, ∃ D' : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D' : E₄ →L[ℝ] F₃) x) →
            ContinuousOn π V →
            MapsTo π V (Ioo a b ×ˢ Set.univ) →
            (let Z₀ := fun (U : F₃ → ℍᵣ) (p : ℝ × X) (i : Fin 4) =>
               fderiv ℝ U (ξ p) (D₀ i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
             ∀ (chartMap : E₄ → ℝ × X) (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E₄ → E₄)
               (V K : Set E₄) (v : E₄ → ℍᵣ),
             let χ := ξ ∘ chartMap
             IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
             ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
             (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
             (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
             (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
               ∃ D : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D : E₄ →L[ℝ] F₃) x) →
             ∀ L : E₄ → F₃ →L[ℝ] ℍᵣ, (∀ x ∉ K, L x = 0) →
             (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
             ContinuousOn chartMap K → MapsTo chartMap K (Ioo a b ×ˢ Set.univ) →
             ∃ U : F₃ → ℍᵣ, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
               (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
               (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) ∧
               let g := fun p => ∑ i : Fin 4, ⟪r p i, Z₀ U p i⟫_ℝ
               Integrable g ν ∧ (∫ p, g p ∂ν) = 0 ∧ (∀ p ∉ chartMap '' K, g p = 0)) →
            0 ≤ E →
            (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E →
            ∃ W' b' : Z, ∃ R : Fin 4 → Z,
            (⇑W' =ᵐ[τ] fun u => frame u (w (π u))) ∧
            (∀ᵐ z ∂τ, ‖b' z‖ = 1) ∧
            (∀ i, MemLp (⇑(R i)) 2 (volume.restrict U)) ∧
            MemLp (⇑W') 2 τ ∧
            (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) =
              (∑ i, ‖R i‖) ∧
            (∀ s : ℝ, (∀ᵐ z ∂τ, |(π z).1 - s| ≤ 2) →
              ‖W' - b'‖ ^ 2 ≤ c.toReal * (125 * E) ∧
              (∑ i, ‖R i‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖r p‖ ^ 2 ∂ν)) ∧
            ((∀ᵐ z ∂τ, b - 6 ≤ (π z).1) →
              (1 + b - a) * ‖W' - b'‖ ^ 2 ≤ c.toReal * (216 * Real.exp 6 * E) ∧
              (∑ i, ‖R i‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖r p‖ ^ 2 ∂ν)) ∧
            (∀ D : Set (ℝ × X), MeasurableSet D → (∀ᵐ z ∂τ, π z ∈ D) →
              ‖W' - b'‖ ^ 2 ≤ c.toReal * (∫ p in D, ‖w p - g p‖ ^ 2 ∂ν) ∧
              (∑ i, ‖R i‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) *
                Real.sqrt (∫ p in D, ‖r p‖ ^ 2 ∂ν)) ∧
            (∀ (n N j : ℕ),
            let L := n + 1
            a ≤ (n : ℝ) → n + L + 12 + L ^ 6 ≤ N → (N : ℝ) - 1 < b →
            N - L - 3 ≤ j → j < N - 3 → (∀ᵐ z ∂τ, |(π z).1 - (j : ℝ)| ≤ 2) →
            let Δ := ∫ p in {p : ℝ × X | |p.1 - (j : ℝ)| ≤ 2}, ‖r p‖ ^ 2 ∂ν
            (Icc ((j : ℝ) - 2) ((j : ℝ) + 2) ⊆ Icc a b) ∧
            (∀ t : ℝ, |t - (j : ℝ)| ≤ 2 → (L : ℝ) ^ 6 ≤ 1 + t - a) ∧
            (L : ℝ) ^ 6 * Δ ≤ 25 * E ∧
            ‖W' - b'‖ ^ 2 ≤ c.toReal * (125 * E) ∧
            (L : ℝ) * (∑ i, ‖((L : ℝ) ^ 2) • R i‖) ≤
              16 * K * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E)) ∧
            ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
            let u := fun i z => fderiv ℝ φ z (e i) + Bc i z * φ z - φ z * Ac i z
            let g₀ := fun i j z => D₁ z / D₁ 0 * H₀ z j i
            (∀ i, MemLp (u i) 2 τ) ∧
            (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪W' x, u i x⟫_ℝ ∂τ) = 0) ∧
            Integrable (fun z => ∑ i, ∑ j, g₀ i j z * ⟪R i z, u j z⟫_ℝ) τ ∧
            (∫ z, ∑ i, ∑ j, g₀ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0 := one_physical_probe_keeps_both_tests_and_all_terminal_mass_bounds.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalProbeKeepsBothTestsAndAllTerminalMassBounds
