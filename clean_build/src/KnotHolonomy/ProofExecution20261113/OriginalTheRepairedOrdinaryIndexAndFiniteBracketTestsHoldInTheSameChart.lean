import KnotHolonomy.ProofExecution20261113.OriginalTheLocalIndexCorrectionUsesOnlyAlgebraicBracketDirections
import KnotHolonomy.ProofExecution20261113.OriginalOnlyFinitelyManyPhysicalBracketDirectionsAreNeededAtEachOrdinarySlice
import KnotHolonomy.ProofExecution20261113.OriginalTheRepairedSliceAdmitsEveryPhysicalVerticalProjection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheRepairedOrdinaryIndexAndFiniteBracketTestsHoldInTheSameChart

universe u

private theorem restrictToColumns
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : X →L[ℝ] X →L[ℝ] Y} {G E : X → Y} {Ω : Set X}
    (hlocal : ∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) ∧
        ContDiffAt ℝ ∞ f x ∧
        (∀ z : X, ContDiffAt ℝ ∞ (fun t => U t z) x))
    {n : ℕ} (a b : Fin n → X) :
    ∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) ∧
        ContDiffAt ℝ ∞ f x ∧
        (∀ j, ContDiffAt ℝ ∞ (fun t => U t (a j)) x) ∧
        (∀ j, ContDiffAt ℝ ∞ (fun t => U t (b j)) x) := by
  intro x hx
  rcases hlocal x hx with hz | ⟨f, U, V, hv, hg, hf, hu⟩
  · exact Or.inl hz
  · exact Or.inr ⟨f, U, V, hv, hg, hf, fun j => hu (a j), fun j => hu (b j)⟩

private theorem sameRowOfBracketDifference
    {X Y V : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : X →L[ℝ] X →L[ℝ] Y) (q : Y →L[ℝ] V)
    (hB : ∀ p z, q (B p z) = 0) :
    ∀ y z : Y, y - z ∈ Submodule.span ℝ {w : Y | ∃ p r : X, w = B p r} →
      q y = q z := by
  have hle : Submodule.span ℝ {w : Y | ∃ p r : X, w = B p r} ≤ q.ker := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨p, r, rfl⟩ := hw
    exact hB p r
  intro y z hyz
  have h : q (y - z) = 0 := hle hyz
  rw [map_sub] at h
  exact sub_eq_zero.mp h

theorem the_repaired_ordinary_index_and_finite_bracket_tests_hold_in_the_same_chart :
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
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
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
        ∀ J₀ : X →L[ℝ] V, FiniteDimensional ℝ J₀.range →
        let R := q.comp T + J₀
        ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
          (U : W →L[ℝ] X) (e : W ≃L[ℝ] V), (∀ p, e p = R (U p)) →
          ∃ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) ∧
            (∀ y : q.ker, π₀ y.val = y) ∧
            let D := (π₀.comp A).comp R.ker.subtypeL
            D.IsFredholm ∧ D.index = 1 ∧
            ((∀ p, π₀ (A (U p)) = 0) →
              ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                ∃ (v : R.ker) (c : Fin m → ℝ),
                  y = D v + ∑ i, c i • π₀ (B (p i) (z i))) := by
  intro X Y _ _ _ _ _ _ B P J L pairs hp hL hB hsym χ hχ i E
    G Ω hΩ hlocal T b s hs F V _ _ q j Λ Tcorr hj hq hFred hidx hcorr hrange
  obtain ⟨_, a₁, b₁, _, _, _, smooth⟩ :=
    OriginalTheLocalIndexCorrectionUsesOnlyAlgebraicBracketDirections.the_local_index_correction_uses_only_algebraic_bracket_directions
      X Y B P J L pairs hp hL hB hsym χ hχ
  obtain ⟨hsmooth, hpoint⟩ :=
    smooth G Ω hΩ (restrictToColumns hlocal a₁ b₁) T b s hs
  obtain ⟨_, a₂, b₂, _, _, _, directions⟩ :=
    OriginalOnlyFinitelyManyPhysicalBracketDirectionsAreNeededAtEachOrdinarySlice.only_finitely_many_physical_bracket_directions_are_needed_at_each_ordinary_slice
      X Y B P J L pairs hp hL hB hsym χ hχ
  refine ⟨hsmooth, ?_⟩
  intro x hx A
  obtain ⟨hvalue, hcompact, hderiv⟩ := hpoint x hx
  have hrow : ∀ v, q (A v) = q (T v) :=
    fun v => sameRowOfBracketDifference B q hq (A v) (T v) (hderiv v)
  refine ⟨sameRowOfBracketDifference B q hq (F x) (T x) hvalue, hrow, hcompact, ?_⟩
  intro J₀ hfin R W _ _ U e he
  obtain ⟨π₀, hπ₀, hfix, _, _, _, _, _, hD, _, hone, hdim, hvertical⟩ :=
    OriginalTheRepairedSliceAdmitsEveryPhysicalVerticalProjection.the_repaired_slice_admits_every_physical_vertical_projection
      X Y V T A q j J₀ hFred hidx hj hrow hcompact hfin W U e he
  refine ⟨π₀, hπ₀, hfix, hD, hone, ?_⟩
  intro horbit
  have hlift : ∀ y : q.ker, ∃ z : Y, (Λ.comp q).toLinearMap z = 0 ∧
      π₀.toLinearMap z = y := by
    intro y
    refine ⟨y.val, ?_, hfix y⟩
    have hy : q y.val = 0 := y.property
    change Λ (q y.val) = 0
    rw [hy, map_zero]
  have hslice : ∀ v : X, ∃ w : R.ker, π₀ (A (v - w.val)) = 0 := by
    intro v
    obtain ⟨w, _, hw⟩ := hvertical horbit v
    exact ⟨w, hw⟩
  obtain ⟨_, htest⟩ :=
    directions G Ω hΩ (restrictToColumns hlocal a₂ b₂) T b s hs
      (↥q.ker) π₀.toLinearMap (Λ.comp q).toLinearMap Tcorr hcorr hrange hlift x hx
  exact (htest R.ker hslice).2 hdim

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
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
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
        ∀ J₀ : X →L[ℝ] V, FiniteDimensional ℝ J₀.range →
        let R := q.comp T + J₀
        ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
          (U : W →L[ℝ] X) (e : W ≃L[ℝ] V), (∀ p, e p = R (U p)) →
          ∃ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) ∧
            (∀ y : q.ker, π₀ y.val = y) ∧
            let D := (π₀.comp A).comp R.ker.subtypeL
            D.IsFredholm ∧ D.index = 1 ∧
            ((∀ p, π₀ (A (U p)) = 0) →
              ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                ∃ (v : R.ker) (c : Fin m → ℝ),
                  y = D v + ∑ i, c i • π₀ (B (p i) (z i))) := the_repaired_ordinary_index_and_finite_bracket_tests_hold_in_the_same_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheRepairedOrdinaryIndexAndFiniteBracketTestsHoldInTheSameChart
