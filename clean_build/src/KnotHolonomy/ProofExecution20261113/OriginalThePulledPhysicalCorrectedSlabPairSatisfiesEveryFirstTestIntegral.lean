import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalPullbackTransfersTheWholeCorrectedSlabRow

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
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ENNReal
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalOnePhysicalPullbackTransfersTheWholeCorrectedSlabRow

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalThePulledPhysicalCorrectedSlabPairSatisfiesEveryFirstTestIntegral

universe u

private theorem pair_integral
    {τ : Measure E₄} (v : E₄ → ℍᵣ) (hv : MemLp v 2 τ)
    (z : Lp ℍᵣ 2 τ) :
    ⟪z, hv.toLp v⟫_ℝ = ∫ x, ⟪z x, v x⟫_ℝ ∂τ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  exact congrArg (fun t => ⟪z x, t⟫_ℝ) hx

theorem the_pulled_physical_corrected_slab_pair_satisfies_every_first_test_integral :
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
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (R f), q.snd⟫_ℝ = 0) → R = S) ∧
      (∀ (g : H) (f : Y),
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖w - g‖ ≤ (b - a) * ‖f‖) ∧
      ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
        let τ := volume.restrict U
        let Z := Lp ℍᵣ 2 τ
        c ≠ ⊤ → Measurable π → τ.map π ≤ c • ν →
        ∀ (A₀ : E₄ → ℍᵣ →L[ℝ] ℍᵣ) (A₁ : Fin 4 → E₄ → F →L[ℝ] ℍᵣ)
          (h₀ : MemLp A₀ ⊤ τ) (h₁ : ∀ i, MemLp (A₁ i) ⊤ τ),
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A₀ u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => A₁ i u (d (π u))) ∧
          (∀ z, ‖P z‖ ≤ ‖h₀.toLp A₀‖ * c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ ‖(h₁ i).toLp (A₁ i)‖ * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ ‖P‖ * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ (∑ i, ‖T i‖) * ‖f‖ ∧
            ∀ (i : Fin 4) (φ u : E₄ → ℍᵣ),
              MemLp φ 2 τ → MemLp u 2 τ →
              let row := fun (z : H) (d : Y) =>
                (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D
  obtain ⟨S, hleft, hunique, hcost, hpull⟩ :=
    one_physical_pullback_transfers_the_whole_corrected_slab_row
      X μ a b B A hab hBA raw hraw
  refine ⟨S, hleft, hunique, hcost, ?_⟩
  intro U π c τ Z hc hmeas hle A₀ A₁ h₀ h₁
  obtain ⟨P, T, hP, hT, hPnorm, hTnorm, hpair⟩ :=
    hpull U π c hc hmeas hle A₀ A₁ h₀ h₁
  refine ⟨P, T, hP, hT, hPnorm, hTnorm, ?_⟩
  intro g f w r
  obtain ⟨hw, hr, hrow⟩ := hpair g f
  refine ⟨hw, hr, ?_⟩
  intro i φ u hφ hu row hgraph hstart
  have heq (z : H) (d : Y) :
      ⟪T i d, hφ.toLp φ⟫_ℝ + ⟪P z, hu.toLp u⟫_ℝ = row z d :=
    congrArg₂ (· + ·) (pair_integral φ hφ (T i d)) (pair_integral u hu (P z))
  refine (heq w r).symm.trans ?_
  exact hrow i (hφ.toLp φ) (hu.toLp u)
    (fun q hq => (heq q.fst q.snd).trans (hgraph q hq))
    ((heq g f).trans hstart)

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
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (R f), q.snd⟫_ℝ = 0) → R = S) ∧
      (∀ (g : H) (f : Y),
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖w - g‖ ≤ (b - a) * ‖f‖) ∧
      ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
        let τ := volume.restrict U
        let Z := Lp ℍᵣ 2 τ
        c ≠ ⊤ → Measurable π → τ.map π ≤ c • ν →
        ∀ (A₀ : E₄ → ℍᵣ →L[ℝ] ℍᵣ) (A₁ : Fin 4 → E₄ → F →L[ℝ] ℍᵣ)
          (h₀ : MemLp A₀ ⊤ τ) (h₁ : ∀ i, MemLp (A₁ i) ⊤ τ),
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A₀ u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => A₁ i u (d (π u))) ∧
          (∀ z, ‖P z‖ ≤ ‖h₀.toLp A₀‖ * c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ ‖(h₁ i).toLp (A₁ i)‖ * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ ‖P‖ * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ (∑ i, ‖T i‖) * ‖f‖ ∧
            ∀ (i : Fin 4) (φ u : E₄ → ℍᵣ),
              MemLp φ 2 τ → MemLp u 2 τ →
              let row := fun (z : H) (d : Y) =>
                (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := the_pulled_physical_corrected_slab_pair_satisfies_every_first_test_integral.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePulledPhysicalCorrectedSlabPairSatisfiesEveryFirstTestIntegral
