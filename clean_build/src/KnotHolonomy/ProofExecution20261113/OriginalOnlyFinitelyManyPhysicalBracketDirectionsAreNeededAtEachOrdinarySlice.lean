import KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedRangeSuppliesOrdinarySliceTargetsAtEveryMovingZero

noncomputable section
open Filter
open scoped Topology ContDiff BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedRangeSuppliesOrdinarySliceTargetsAtEveryMovingZero
open private finitePhysicalDirections from KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedRangeSuppliesOrdinarySliceTargetsAtEveryMovingZero

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyFinitelyManyPhysicalBracketDirectionsAreNeededAtEachOrdinarySlice

universe u

theorem only_finitely_many_physical_bracket_directions_are_needed_at_each_ordinary_slice :
∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let E := fun x => χ x • L (i x)
  ∃ (n : ℕ) (a b : Fin n → X) (c : Fin n → WithLp 2 (X × ℝ) →L[ℝ] ℝ),
    (∀ i, P (a i) = 0) ∧
    (∀ v, L v = ∑ i, c i v • B (a i) (b i)) ∧
    ∀ (G : X → Y) (Ω : Set X), IsOpen Ω →
      (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
        ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V : X → Y →ₗ[ℝ] Y),
          (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) ∧
          (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) ∧
          ContDiffAt ℝ ∞ f x ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (a j)) x) ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (b j)) x)) →
      ∀ (T : X →L[ℝ] Y) (b : ℝ) (s : X → ℝ), ContDiffOn ℝ ∞ s Ω →
      let F := fun z => T z + b • B z z + s z • G z
      let _H := Submodule.span ℝ {y : Y | ∃ p q : X, y = B p q}
      ∀ (Z : Type u) [AddCommGroup Z] [Module ℝ Z]
        (π₀ : Y →ₗ[ℝ] Z) (ℓ : Y →ₗ[ℝ] ℝ) (Tcorr : X →L[ℝ] Y),
        (∀ x, Tcorr x = T x + L (i x)) →
        Tcorr.range = ℓ.ker →
        (∀ z : Z, ∃ y : Y, ℓ y = 0 ∧ π₀ y = z) →
        let K := Submodule.span ℝ {z : Z | ∃ p q : X, z = π₀ (B p q)}
        ∀ x ∈ Ω,
          let D := π₀.comp (fderiv ℝ F x).toLinearMap
          (∀ v, D v - π₀ (T v) ∈ K) ∧
          ∀ (S : Submodule ℝ X), (∀ v : X, ∃ w : S, D (v - w.val) = 0) →
            (D.comp S.subtype).range ⊔ K = ⊤ ∧
            (FiniteDimensional ℝ (Z ⧸ (D.comp S.subtype).range) →
              ∃ (m : ℕ) (p q : Fin m → X), ∀ z : Z,
                ∃ (v : S) (d : Fin m → ℝ),
                  z = D v.val + ∑ j, d j • π₀ (B (p j) (q j))) := by
  intro X Y _ _ _ _ B P J L pairs hp hL hB hsym χ hχ i E
  obtain ⟨n, a, b, c, ha, hc, transport⟩ :=
    OriginalTheCorrectedRangeSuppliesOrdinarySliceTargetsAtEveryMovingZero.the_corrected_range_supplies_ordinary_slice_targets_at_every_moving_zero
      X Y B P J L pairs hp hL hB hsym χ hχ
  refine ⟨n, a, b, c, ha, hc, ?_⟩
  intro G Ω hΩ hlocal T β s hs F H Z _ _ π₀ ℓ Tcorr hcorr hrange hlift K x hx D
  obtain ⟨hproj, hfull⟩ :=
    transport G Ω hΩ hlocal T β s hs Z π₀ ℓ Tcorr hcorr hrange hlift x hx
  refine ⟨hproj, ?_⟩
  intro S hslice
  have htop : (D.comp S.subtype).range ⊔ K = ⊤ := hfull S hslice
  refine ⟨htop, ?_⟩
  intro hfin
  exact finitePhysicalDirections (D.comp S.subtype) (fun p q => π₀ (B p q)) htop hfin

private theorem checkedExpected :
  ∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let E := fun x => χ x • L (i x)
  ∃ (n : ℕ) (a b : Fin n → X) (c : Fin n → WithLp 2 (X × ℝ) →L[ℝ] ℝ),
    (∀ i, P (a i) = 0) ∧
    (∀ v, L v = ∑ i, c i v • B (a i) (b i)) ∧
    ∀ (G : X → Y) (Ω : Set X), IsOpen Ω →
      (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
        ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V : X → Y →ₗ[ℝ] Y),
          (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) ∧
          (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) ∧
          ContDiffAt ℝ ∞ f x ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (a j)) x) ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (b j)) x)) →
      ∀ (T : X →L[ℝ] Y) (b : ℝ) (s : X → ℝ), ContDiffOn ℝ ∞ s Ω →
      let F := fun z => T z + b • B z z + s z • G z
      let _H := Submodule.span ℝ {y : Y | ∃ p q : X, y = B p q}
      ∀ (Z : Type u) [AddCommGroup Z] [Module ℝ Z]
        (π₀ : Y →ₗ[ℝ] Z) (ℓ : Y →ₗ[ℝ] ℝ) (Tcorr : X →L[ℝ] Y),
        (∀ x, Tcorr x = T x + L (i x)) →
        Tcorr.range = ℓ.ker →
        (∀ z : Z, ∃ y : Y, ℓ y = 0 ∧ π₀ y = z) →
        let K := Submodule.span ℝ {z : Z | ∃ p q : X, z = π₀ (B p q)}
        ∀ x ∈ Ω,
          let D := π₀.comp (fderiv ℝ F x).toLinearMap
          (∀ v, D v - π₀ (T v) ∈ K) ∧
          ∀ (S : Submodule ℝ X), (∀ v : X, ∃ w : S, D (v - w.val) = 0) →
            (D.comp S.subtype).range ⊔ K = ⊤ ∧
            (FiniteDimensional ℝ (Z ⧸ (D.comp S.subtype).range) →
              ∃ (m : ℕ) (p q : Fin m → X), ∀ z : Z,
                ∃ (v : S) (d : Fin m → ℝ),
                  z = D v.val + ∑ j, d j • π₀ (B (p j) (q j))) := only_finitely_many_physical_bracket_directions_are_needed_at_each_ordinary_slice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyFinitelyManyPhysicalBracketDirectionsAreNeededAtEachOrdinarySlice
