import KnotHolonomy.ProofExecution20261113.OriginalEveryLaterPhysicalProbeUsesTheSameCorrectedPair
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSlabHasTheSmallProjectedInput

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
open OriginalEveryLaterPhysicalProbeUsesTheSameCorrectedPair
open OriginalTheSamePhysicalSlabHasTheSmallProjectedInput

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalProjectionAcceptsTheActualSampleDefect

universe u

-- The local square estimate itself certifies the sign, even if no
-- integrability proof for the weighted representative is carried along.
private theorem nonneg_of_local_square
    {Ω : Type u} [MeasurableSpace Ω] {ρ : Measure Ω}
    (u : Ω → Quaternion ℝ) {e : ℝ}
    (h : (∫ x, ‖u x‖ ^ 2 ∂ρ) ≤ 125 * e) : 0 ≤ e := by
  have hsq : 0 ≤ ∫ x, ‖u x‖ ^ 2 ∂ρ :=
    integral_nonneg fun _ => sq_nonneg _
  exact nonneg_of_mul_nonneg_right (hsq.trans h) (by norm_num : (0 : ℝ) < 125)

-- Pass all four bounds through a single increase in the input energy.
private theorem increase_energy
    {e e₀ input residual terminal : ℝ} {window : ℝ → ℝ}
    (he : e ≤ e₀)
    (hin : input ≤ 2 * e)
    (hr : residual ≤ 25 * e)
    (hw : ∀ t, window t ≤ 125 * e)
    (ht : terminal ≤ 216 * Real.exp 6 * e) :
    input ≤ 2 * e₀ ∧ residual ≤ 25 * e₀ ∧
      (∀ t, window t ≤ 125 * e₀) ∧ terminal ≤ 216 * Real.exp 6 * e₀ := by
  refine ⟨hin.trans ?_, hr.trans ?_, fun t => (hw t).trans ?_, ht.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left he (by norm_num)
  · exact mul_le_mul_of_nonneg_left he (by norm_num)
  · exact mul_le_mul_of_nonneg_left he (by norm_num)
  · exact mul_le_mul_of_nonneg_left he
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)

theorem the_one_physical_projection_accepts_the_actual_sample_defect :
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
      ∀ (g : H) (f H₀ : Y), C (WithLp.toLp 2 (g, f)) →
      ∀ R curv : ℝ × X → F, AEStronglyMeasurable R ν →
      MemLp (fun x => R (b, x)) 2 μ → MemLp curv 2 ν →
      (∀ᵐ x ∂μ, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (U : Set (EuclideanSpace ℝ (Fin 4))),
        IsOpen U ∧
        (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A₁ j) z) ∧
        (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B₁ j) z) ∧
        (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
        let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        let d := fun (i : Fin 4) (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
          (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ φ y (e i)
        let r := fun j y => d j w y + B₁ j y * w y - w y * A₁ j y
        (∀ y ∈ U, ‖w y‖ = 1) ∧
        (∀ y ∈ U, B₁ 0 y = 0) ∧
        (∀ y ∈ U, ∀ j, d 0 (B₁ j) y = 0) ∧
        (∀ y ∈ U, r 0 y = 0) ∧
        let cost := fun (Z : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
          (y : EuclideanSpace ℝ (Fin 4)) i j =>
          d i (Z j) y - d j (Z i) y + Z i y * Z j y - Z j y * Z i y
        let ℓ := fun t : ℝ => t • e 0
        ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
          R (t, x) j = r j (ℓ t) ∧ curv (t, x) j = cost A₁ (ℓ t) 0 j) →
      let wt := fun t : ℝ => 1 + t - a
      ∀ (s N c : ℝ) (cost : ℝ → ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c →
      IntegrableOn cost (Ioc a (N + 1)) →
      (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
      (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ (2 * c) ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
      (∀ᵐ t ∂volume.restrict (Icc a b), (∫ y, ‖curv (t, y)‖ ^ 2 ∂μ) ≤ 2 * cost t) →
      let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
      0 ≤ a →
      (⇑(f - H₀) =ᵐ[ν] R) →
      let w := g - J (S f)
      let r := f - D (S f)
      let E₀ := (2 + 4 * (2 * c) ^ 2) * m + (N + 2) ^ 2 * ‖H₀‖ ^ 2
      0 ≤ E₀ ∧
      (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E₀ ∧
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E₀ ∧
      (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        125 * E₀) ∧
      wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        216 * Real.exp 6 * E₀ ∧
      (∀ q : W, Test q → C q →
        (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) ∧
      ∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
        (∀ q, C q → L q.fst = K q.snd) → L w = K r := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA σ E B' A' hE ξ C
  obtain ⟨raw, hTest, hproj⟩ :=
    every_later_physical_probe_uses_the_same_corrected_pair
      X μ a b B A hab hBA σ E B' A' hE
  refine ⟨raw, hTest, ?_⟩
  intro V J D
  obtain ⟨S, hleft, hmoment, hrows⟩ := hproj
  refine ⟨S, hleft, ?_⟩
  intro g f H₀ hgf R curv hmeas hslice hcurv hframes wt s N c cost has hb hsN hc
    hcost hn hT hbound m ha hrep w r E₀
  obtain ⟨R₀, hR₀, hzero, henergy⟩ :=
    the_same_physical_slab_has_the_small_projected_input
      X μ a b hab R curv hmeas hslice hcurv hframes
      s N c cost has hb hsN hc hcost hn hT hbound ha H₀

  -- Identify the inputs in L² before applying either continuous map.
  have hid : R₀ = f - H₀ := Lp.ext (hR₀.trans hrep.symm)
  have hsum : R₀ + H₀ = f := by rw [hid, sub_add_cancel]
  let e := (∫ p, wt p.1 * ‖R₀ p‖ ^ 2 ∂ν) + (wt b) ^ 2 * ‖H₀‖ ^ 2
  have he : e ≤ E₀ := henergy
  have hbounds := hmoment g R₀ H₀ hzero
  rw [hsum] at hbounds
  obtain ⟨hin, hr, hw, ht⟩ := hbounds
  have he0 : 0 ≤ e :=
    nonneg_of_local_square (ρ := ν.restrict {p : ℝ × X | |p.1 - a| ≤ 2})
      (fun p => w p - g p) (hw a)
  obtain ⟨hin', hr', hw', ht'⟩ := increase_energy
    (window := fun t => ∫ p in {p : ℝ × X | |p.1 - t| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν)
    he hin hr hw ht
  exact ⟨he0.trans he, hin', hr', hw', ht', hrows g f hgf⟩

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
      ∀ (g : H) (f H₀ : Y), C (WithLp.toLp 2 (g, f)) →
      ∀ R curv : ℝ × X → F, AEStronglyMeasurable R ν →
      MemLp (fun x => R (b, x)) 2 μ → MemLp curv 2 ν →
      (∀ᵐ x ∂μ, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
        (U : Set (EuclideanSpace ℝ (Fin 4))),
        IsOpen U ∧
        (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A₁ j) z) ∧
        (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B₁ j) z) ∧
        (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
        let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        let d := fun (i : Fin 4) (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
          (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ φ y (e i)
        let r := fun j y => d j w y + B₁ j y * w y - w y * A₁ j y
        (∀ y ∈ U, ‖w y‖ = 1) ∧
        (∀ y ∈ U, B₁ 0 y = 0) ∧
        (∀ y ∈ U, ∀ j, d 0 (B₁ j) y = 0) ∧
        (∀ y ∈ U, r 0 y = 0) ∧
        let cost := fun (Z : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
          (y : EuclideanSpace ℝ (Fin 4)) i j =>
          d i (Z j) y - d j (Z i) y + Z i y * Z j y - Z j y * Z i y
        let ℓ := fun t : ℝ => t • e 0
        ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
          R (t, x) j = r j (ℓ t) ∧ curv (t, x) j = cost A₁ (ℓ t) 0 j) →
      let wt := fun t : ℝ => 1 + t - a
      ∀ (s N c : ℝ) (cost : ℝ → ℝ), a ≤ s → b ∈ Ioc s (s + 1) → s ≤ N → 0 ≤ c →
      IntegrableOn cost (Ioc a (N + 1)) →
      (∀ᵐ t ∂volume.restrict (Ioc a (N + 1)), 0 ≤ cost t) →
      (∫ y, ‖R (b, y)‖ ^ 2 ∂μ) ≤ (2 * c) ^ 2 * (∫ t in Ioc s (s + 1), cost t) →
      (∀ᵐ t ∂volume.restrict (Icc a b), (∫ y, ‖curv (t, y)‖ ^ 2 ∂μ) ≤ 2 * cost t) →
      let m := ∫ t in Ioc a (N + 1), (wt t) ^ 3 * cost t
      0 ≤ a →
      (⇑(f - H₀) =ᵐ[ν] R) →
      let w := g - J (S f)
      let r := f - D (S f)
      let E₀ := (2 + 4 * (2 * c) ^ 2) * m + (N + 2) ^ 2 * ‖H₀‖ ^ 2
      0 ≤ E₀ ∧
      (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E₀ ∧
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E₀ ∧
      (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        125 * E₀) ∧
      wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        216 * Real.exp 6 * E₀ ∧
      (∀ q : W, Test q → C q →
        (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) ∧
      ∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
        (∀ q, C q → L q.fst = K q.snd) → L w = K r := the_one_physical_projection_accepts_the_actual_sample_defect.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalProjectionAcceptsTheActualSampleDefect
