import KnotHolonomy.ProofExecution20261113.OriginalTheRepairedOrdinaryIndexAndFiniteBracketTestsHoldInTheSameChart
import KnotHolonomy.ProofExecution20261113.OriginalTheOrdinarySliceNeedsOnlyTheMovingOrbitColumn

noncomputable section
open Filter
open scoped Topology ContDiff BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalOneInjectiveMovingOrbitSuppliesItsOrdinaryIndexAndFiniteTests

universe u

theorem one_injective_moving_orbit_supplies_its_ordinary_index_and_finite_tests :
∀ (X Y : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let E := fun x => χ x • L (i x)
  ∀ (G : X → Y) (Ω : Set X), IsOpen Ω →
    (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) ∧
        ContDiffAt ℝ ∞ f x ∧
        (∀ z : X, ContDiffAt ℝ ∞ (fun t => U t z) x)) →
    ∀ (T : X →L[ℝ] Y) (b : ℝ) (s : X → ℝ), ContDiffOn ℝ ∞ s Ω →
    let F := fun z => T z + b • B z z + s z • G z
    ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (q : Y →L[ℝ] V) (j : V →L[ℝ] Y) (Λ : V →L[ℝ] ℝ) (Tcorr : X →L[ℝ] Y),
      (∀ v, q (j v) = v) →
      (∀ p z, q (B p z) = 0) →
      T.IsFredholm → T.index = 1 →
      (∀ v, Tcorr v = T v + L (i v)) →
      Tcorr.range = (Λ.comp q).ker →
      ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω,
        let A := fderiv ℝ F x
        q (F x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
          (f : V), 0 < Λ f →
          ∀ (E₀ : W ≃L[ℝ] Λ.ker) (d : W →L[ℝ] X)
            (B₀ : W →L[ℝ] X →L[ℝ] X) (j₀ : X →L[ℝ] X),
            (∀ ξ, (q.comp T) (-d ξ) = (E₀ ξ).val) →
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -d p.1) ∧
              (∀ p, U p = B₀ p.1 x - d p.1 + p.2 • j₀ x) ∧
              (IsCompactOperator (fun ξ => B₀ ξ x) → Function.Injective U →
                ∃ J₀ : X →L[ℝ] V, FiniteDimensional ℝ J₀.range ∧
                let R := q.comp T + J₀
                ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (U p)) ∧
                  (∀ v : X, ∃! p : W × ℝ, v - U p ∈ R.ker) ∧
                  ∃ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) ∧
                    (∀ y : q.ker, π₀ y.val = y) ∧
                    let D := (π₀.comp A).comp R.ker.subtypeL
                    D.IsFredholm ∧ D.index = 1 ∧
                    ((∀ p, π₀ (A (U p)) = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := by
  intro X Y _ _ _ _ _ _ B P J L pairs hp hL hB hsym χ hχ i E
    G Ω hΩ hlocal T b s hs F V _ _ _ q j Λ Tcorr hj hq hFred hidx hcorr hrange
  obtain ⟨hsmooth, hpoint⟩ :=
    OriginalTheRepairedOrdinaryIndexAndFiniteBracketTestsHoldInTheSameChart.the_repaired_ordinary_index_and_finite_bracket_tests_hold_in_the_same_chart
      X Y B P J L pairs hp hL hB hsym χ hχ G Ω hΩ hlocal T b s hs
      V q j Λ Tcorr hj hq hFred hidx hcorr hrange
  refine ⟨hsmooth, ?_⟩
  intro x hx A
  obtain ⟨hvalue, hrow, hcompact, htests⟩ := hpoint x hx
  refine ⟨hvalue, hrow, hcompact, ?_⟩
  intro W _ _ _ f hf E₀ d B₀ j₀ hd
  obtain ⟨T₀, U, hbase, hmove, hrepair⟩ :=
    OriginalTheOrdinarySliceNeedsOnlyTheMovingOrbitColumn.the_ordinary_slice_needs_only_the_moving_orbit_column
      W X V Λ f hf E₀ (q.comp T) d B₀ j₀ hd x
  refine ⟨T₀, U, hbase, hmove, ?_⟩
  intro hsmall hinj
  obtain ⟨J₀, _, hfin, _, _, e, he, _, hsplit, _⟩ := hrepair hsmall hinj
  exact ⟨J₀, hfin, e, he, hsplit, htests J₀ hfin (W × ℝ) U e he⟩

private theorem checkedExpected :
  ∀ (X Y : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let E := fun x => χ x • L (i x)
  ∀ (G : X → Y) (Ω : Set X), IsOpen Ω →
    (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) ∧
        ContDiffAt ℝ ∞ f x ∧
        (∀ z : X, ContDiffAt ℝ ∞ (fun t => U t z) x)) →
    ∀ (T : X →L[ℝ] Y) (b : ℝ) (s : X → ℝ), ContDiffOn ℝ ∞ s Ω →
    let F := fun z => T z + b • B z z + s z • G z
    ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (q : Y →L[ℝ] V) (j : V →L[ℝ] Y) (Λ : V →L[ℝ] ℝ) (Tcorr : X →L[ℝ] Y),
      (∀ v, q (j v) = v) →
      (∀ p z, q (B p z) = 0) →
      T.IsFredholm → T.index = 1 →
      (∀ v, Tcorr v = T v + L (i v)) →
      Tcorr.range = (Λ.comp q).ker →
      ContDiffOn ℝ ∞ F Ω ∧ ∀ x ∈ Ω,
        let A := fderiv ℝ F x
        q (F x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
          (f : V), 0 < Λ f →
          ∀ (E₀ : W ≃L[ℝ] Λ.ker) (d : W →L[ℝ] X)
            (B₀ : W →L[ℝ] X →L[ℝ] X) (j₀ : X →L[ℝ] X),
            (∀ ξ, (q.comp T) (-d ξ) = (E₀ ξ).val) →
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -d p.1) ∧
              (∀ p, U p = B₀ p.1 x - d p.1 + p.2 • j₀ x) ∧
              (IsCompactOperator (fun ξ => B₀ ξ x) → Function.Injective U →
                ∃ J₀ : X →L[ℝ] V, FiniteDimensional ℝ J₀.range ∧
                let R := q.comp T + J₀
                ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (U p)) ∧
                  (∀ v : X, ∃! p : W × ℝ, v - U p ∈ R.ker) ∧
                  ∃ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) ∧
                    (∀ y : q.ker, π₀ y.val = y) ∧
                    let D := (π₀.comp A).comp R.ker.subtypeL
                    D.IsFredholm ∧ D.index = 1 ∧
                    ((∀ p, π₀ (A (U p)) = 0) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i)))) := one_injective_moving_orbit_supplies_its_ordinary_index_and_finite_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneInjectiveMovingOrbitSuppliesItsOrdinaryIndexAndFiniteTests
