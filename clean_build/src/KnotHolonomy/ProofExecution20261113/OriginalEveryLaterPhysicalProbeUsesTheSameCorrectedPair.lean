import KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalCOnePairsChooseOneSlabAnnihilator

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
open OriginalAllPhysicalCOnePairsChooseOneSlabAnnihilator

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLaterPhysicalProbeUsesTheSameCorrectedPair

universe u

theorem every_later_physical_probe_uses_the_same_corrected_pair :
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
    ∀ (σ : X → EuclideanSpace ℝ (Fin 3))
      (E : Fin 4 → X → ℝ × EuclideanSpace ℝ (Fin 3))
      (B' A' : Fin 4 → ℝ × X → Quaternion ℝ),
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) →
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let C := fun q : W =>
      ∃ U : (ℝ × EuclideanSpace ℝ (Fin 3)) → Quaternion ℝ,
        (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        ∀ᵐ p ∂ν, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i =
          fderiv ℝ U (ξ p) (E i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
    ∃ raw : Submodule ℝ W,
      (∀ q ∈ raw, Test q) ∧
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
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
      (∀ (g : H) (f : Y), C (WithLp.toLp 2 (g, f)) →
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ q : W, Test q → C q →
          (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) ∧
        ∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
          (∀ q, C q → L q.fst = K q.snd) → L w = K r) := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA σ E B' A' hE ξ C
  obtain ⟨raw, hTest, _hmem, hproj⟩ :=
    all_physical_c_one_pairs_choose_one_slab_annihilator
      X μ a b B A hab hBA σ E B' A' hE
  refine ⟨raw, hTest, ?_⟩
  intro V J D
  obtain ⟨S, hleft, hrows, hmoments⟩ := hproj
  refine ⟨S, hleft, hmoments, ?_⟩
  intro g f hgf w r
  obtain ⟨hpersist, hadjoint⟩ := hrows g f hgf
  refine ⟨hadjoint, ?_⟩
  intro L K hprobe
  let ℓ : W →L[ℝ] ℝ :=
    L.comp (WithLp.fstL 2 ℝ H Y) - K.comp (WithLp.sndL 2 ℝ H Y)
  have hann : ∀ q, C q → ℓ q = 0 := by
    intro q hq
    exact sub_eq_zero.mpr (hprobe q hq)
  have hzero : L w - K r = 0 := hpersist ℓ hann
  exact sub_eq_zero.mp hzero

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
    ∀ (σ : X → EuclideanSpace ℝ (Fin 3))
      (E : Fin 4 → X → ℝ × EuclideanSpace ℝ (Fin 3))
      (B' A' : Fin 4 → ℝ × X → Quaternion ℝ),
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) →
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let C := fun q : W =>
      ∃ U : (ℝ × EuclideanSpace ℝ (Fin 3)) → Quaternion ℝ,
        (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        ∀ᵐ p ∂ν, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i =
          fderiv ℝ U (ξ p) (E i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
    ∃ raw : Submodule ℝ W,
      (∀ q ∈ raw, Test q) ∧
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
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
      (∀ (g : H) (f : Y), C (WithLp.toLp 2 (g, f)) →
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ q : W, Test q → C q →
          (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) ∧
        ∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
          (∀ q, C q → L q.fst = K q.snd) → L w = K r) := every_later_physical_probe_uses_the_same_corrected_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryLaterPhysicalProbeUsesTheSameCorrectedPair
