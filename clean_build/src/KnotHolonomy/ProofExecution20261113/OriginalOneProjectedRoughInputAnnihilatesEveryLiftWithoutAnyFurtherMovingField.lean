import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedErrorAndOneMomentControlTheSameTwoWeakEquations
import KnotHolonomy.ProofExecution20261113.OriginalAllProjectedPhysicalRowsAnnihilateTheOneLiftedChartTest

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
open Function
open OriginalTheSelectedErrorAndOneMomentControlTheSameTwoWeakEquations
open OriginalAllProjectedPhysicalRowsAnnihilateTheOneLiftedChartTest

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => ℝ × EuclideanSpace ℝ (Fin 3)
local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneProjectedRoughInputAnnihilatesEveryLiftWithoutAnyFurtherMovingField

universe u

private theorem reference_error {X : Type u} [MeasurableSpace X]
    (ν : Measure (ℝ × X)) (B' A' : Fin 4 → ℝ × X → Q)
    (hX : MemLp (fun p => WithLp.toLp 2 (fun i => A' i p - B' i p) :
      ℝ × X → PiLp 2 (fun _ : Fin 4 => Q)) 2 ν) :
    ∀ᵐ p ∂ν, ‖(1 : Q)‖ = 1 ∧
      ∀ i, (-(hX.toLp _)) p i = (1 : Q) * (B' i p - A' i p) := by
  filter_upwards [Lp.coeFn_neg (hX.toLp _), hX.coeFn_toLp] with p hn hp
  refine ⟨norm_one, ?_⟩
  intro i
  rw [hn, Pi.neg_apply, hp, one_mul]
  exact neg_sub _ _

private theorem transfer_time_test {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (a b : ℝ) (B A : ℝ × X → Matrix2)
    (ψ : Matrix2 → Q) (B' A' : Fin 4 → ℝ × X → Q)
    (hread : ∀ p, ψ (B p) = B' 0 p ∧ ψ (A p) = A' 0 p)
    (j d : ℝ × X → Q)
    (ht : ∀ᵐ y ∂μ, ∃ u : ℝ → Q, ContDiff ℝ 1 u ∧ u a = 0 ∧ u b = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), u t = j (t, y) ∧
        d (t, y) = deriv u t + B' 0 (t, y) * u t - u t * A' 0 (t, y)) :
    ∀ᵐ y ∂μ, ∃ u : ℝ → Q, ContDiff ℝ 1 u ∧ u a = 0 ∧ u b = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), u t = j (t, y) ∧
        d (t, y) = deriv u t + ψ (B (t, y)) * u t - u t * ψ (A (t, y)) := by
  filter_upwards [ht] with y hy
  obtain ⟨u, hu, ha, hb, ht'⟩ := hy
  refine ⟨u, hu, ha, hb, ?_⟩
  filter_upwards [ht'] with t ht₀
  rw [(hread (t, y)).1, (hread (t, y)).2]
  exact ht₀

theorem one_projected_rough_input_annihilates_every_lift_without_any_further_moving_field :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [SigmaFinite μ]
      [IsLocallyFiniteMeasure μ] (a b : ℝ) (B A : ℝ × X → Matrix2),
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
      (E : Fin 4 → X → ℝ × EuclideanSpace ℝ (Fin 3)),
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) →
    ∀ (B' A' : Fin 4 → ℝ × X → Quaternion ℝ),
    Continuous σ → Injective σ → (∀ i, Continuous (E i)) →
    (∀ y, E 0 y = (1, 0)) →
    (∀ i, ContinuousOn (B' i) (Ioo a b ×ˢ Set.univ)) →
    (∀ p, ψ (B p) = B' 0 p ∧ ψ (A p) = A' 0 p) →
    MemLp (fun p => WithLp.toLp 2 (fun i => A' i p - B' i p) : ℝ × X → F) 2 ν →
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
      ∀ (η δ K : ℝ), 0 ≤ η → 0 ≤ δ → 0 ≤ K →
      (N + 2) ^ 4 * δ ≤ η → m ≤ η → ‖H₀‖ ≤ K * δ → δ ≤ 1 →
      0 ≤ E₀ ∧ E₀ ≤ (2 + 4 * (2 * c) ^ 2 + K ^ 2) * η ∧
      (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E₀ ∧
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E₀ ∧
      (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        125 * E₀) ∧
      wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        216 * Real.exp 6 * E₀ ∧
      (∀ q : W, Test q → C q →
        (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) ∧
      (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
        (∀ q, C q → L q.fst = K q.snd) → L w = K r) ∧
      let Z := fun (U : F₃ → Q) (p : ℝ × X) (i : Fin 4) =>
        fderiv ℝ U (ξ p) (E i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
      ∀ (π : E₄ → ℝ × X) (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E₄ → E₄)
        (V K : Set E₄) (v : E₄ → Q),
      let χ := ξ ∘ π
      IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
      ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
      (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
      (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
      (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
        ∃ D : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D : E₄ →L[ℝ] F₃) x) →
      ∀ L : E₄ → F₃ →L[ℝ] Q, (∀ x ∉ K, L x = 0) →
      (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
      ContinuousOn π K → MapsTo π K (Ioo a b ×ˢ Set.univ) →
      ∃ U : F₃ → Q, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
        (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
        (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) ∧
        let g := fun p => ∑ i : Fin 4, ⟪r p i, Z U p i⟫_ℝ
        Integrable g ν ∧ (∫ p, g p ∂ν) = 0 ∧ (∀ p ∉ π '' K, g p = 0) := by
  intro X _ _ _ _ _ μ _ _ a b B A ν H F Y W ψ Test hab hBA σ E hE B' A'
    hσ hinj hEc hE₀ hB hread hX ξ C
  obtain ⟨raw, hTest, hproj⟩ :=
    the_selected_error_and_one_moment_control_the_same_two_weak_equations
      X μ a b B A hab hBA σ E B' A' hE
  refine ⟨raw, hTest, ?_⟩
  intro V J D
  obtain ⟨S, hleft, hsample⟩ := hproj
  refine ⟨S, hleft, ?_⟩
  intro g f H₀ hgf R curv hmeas hslice hcurv hframes wt s N c cost has hb hsN hc
    hcost hn hT hbound m ha hrep w r E₀ η δ K hη hd hK hsel hm hsmall hd1
  obtain ⟨he, he', hf, hr, hw, htail, hrows, hprobe⟩ :=
    hsample g f H₀ hgf R curv hmeas hslice hcurv hframes
      s N c cost has hb hsN hc hcost hn hT hbound ha hrep
      η δ K hη hd hK hsel hm hsmall hd1
  refine ⟨he, he', hf, hr, hw, htail, hrows, hprobe, ?_⟩
  intro Z π Γ _ _ κ V₁ K₁ v χ hV hK₁ hKV hvK hv hκ hact horb hχ L hL hdv hπ hwin
  refine all_projected_physical_rows_annihilate_the_one_lifted_chart_test
    X μ a b σ E B' A' B' hσ hinj hEc hE₀ (fun i => ⟨hB i, hB i⟩)
    π Γ κ V₁ K₁ v hV hK₁ hKV hvK hv hκ hact horb hχ L hL hdv hπ hwin
    (fun _ => 1) (-(hX.toLp _)) aestronglyMeasurable_const
    (reference_error ν B' A' hX) r ?_
  intro q ht hC
  exact hrows q (transfer_time_test μ a b B A ψ B' A' hread q.fst
    (fun p => q.snd p 0) ht) hC

private theorem checkedExpected :
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [SigmaFinite μ]
      [IsLocallyFiniteMeasure μ] (a b : ℝ) (B A : ℝ × X → Matrix2),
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
      (E : Fin 4 → X → ℝ × EuclideanSpace ℝ (Fin 3)),
    (∀ i y, (E i y).1 = if i = 0 then 1 else 0) →
    ∀ (B' A' : Fin 4 → ℝ × X → Quaternion ℝ),
    Continuous σ → Injective σ → (∀ i, Continuous (E i)) →
    (∀ y, E 0 y = (1, 0)) →
    (∀ i, ContinuousOn (B' i) (Ioo a b ×ˢ Set.univ)) →
    (∀ p, ψ (B p) = B' 0 p ∧ ψ (A p) = A' 0 p) →
    MemLp (fun p => WithLp.toLp 2 (fun i => A' i p - B' i p) : ℝ × X → F) 2 ν →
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
      ∀ (η δ K : ℝ), 0 ≤ η → 0 ≤ δ → 0 ≤ K →
      (N + 2) ^ 4 * δ ≤ η → m ≤ η → ‖H₀‖ ≤ K * δ → δ ≤ 1 →
      0 ≤ E₀ ∧ E₀ ≤ (2 + 4 * (2 * c) ^ 2 + K ^ 2) * η ∧
      (∫ p, wt p.1 * ‖f p‖ ^ 2 ∂ν) ≤ 2 * E₀ ∧
      (∫ p, wt p.1 * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E₀ ∧
      (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        125 * E₀) ∧
      wt b * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
        216 * Real.exp 6 * E₀ ∧
      (∀ q : W, Test q → C q →
        (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) ∧
      (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
        (∀ q, C q → L q.fst = K q.snd) → L w = K r) ∧
      let Z := fun (U : F₃ → Q) (p : ℝ × X) (i : Fin 4) =>
        fderiv ℝ U (ξ p) (E i p.2) + B' i p * U (ξ p) - U (ξ p) * A' i p
      ∀ (π : E₄ → ℝ × X) (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E₄ → E₄)
        (V K : Set E₄) (v : E₄ → Q),
      let χ := ξ ∘ π
      IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
      ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
      (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
      (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
      (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
        ∃ D : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D : E₄ →L[ℝ] F₃) x) →
      ∀ L : E₄ → F₃ →L[ℝ] Q, (∀ x ∉ K, L x = 0) →
      (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
      ContinuousOn π K → MapsTo π K (Ioo a b ×ˢ Set.univ) →
      ∃ U : F₃ → Q, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
        (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
        (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) ∧
        let g := fun p => ∑ i : Fin 4, ⟪r p i, Z U p i⟫_ℝ
        Integrable g ν ∧ (∫ p, g p ∂ν) = 0 ∧ (∀ p ∉ π '' K, g p = 0) := one_projected_rough_input_annihilates_every_lift_without_any_further_moving_field.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneProjectedRoughInputAnnihilatesEveryLiftWithoutAnyFurtherMovingField
