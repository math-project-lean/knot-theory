import KnotHolonomy.ProofExecution20261113.OriginalTwoConstantRotationsGiveAllTheRequiredHighArgumentIdentities

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open WithLp
open KnotHolonomy.ProofExecution20261113.OriginalTwoConstantRotationsGiveAllTheRequiredHighArgumentIdentities

namespace KnotHolonomy.ProofExecution20261113.OriginalOneQuarterTurnGivesAllTheActualHighRotationIdentities

universe u

private theorem square_on_projection
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R P : X →L[ℝ] X)
    (hP : ∀ x, P x = (1 / 2 : ℝ) • (x - R (R x)))
    (h4 : ∀ x, R (R (R (R x))) = x) :
    (∀ x, R (R (P x)) = -P x) ∧
    (∀ x, R (R (x - P x)) = x - P x) := by
  have hneg (x : X) : R (R (P x)) = -P x := by
    rw [hP x, map_smul, map_sub, map_smul, map_sub, h4 x]
    (module)
  refine ⟨hneg, ?_⟩
  intro x
  rw [map_sub, map_sub, hneg x, hP x]
  (module)

private theorem quarter_projection_algebra
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R P J : X →L[ℝ] X)
    (hP : ∀ x, P x = (1 / 2 : ℝ) • (x - R (R x)))
    (hJ : ∀ x, J x = R (P x))
    (h4 : ∀ x, R (R (R (R x))) = x)
    (hfixed : ∀ x, R (R x) = x → R x = x) :
    (∀ x, P (P x) = P x) ∧
    (∀ x, P (J x) = J x) ∧
    (∀ x, J (P x) = J x) ∧
    (∀ x, J (J x) = -P x) ∧
    (∀ x, R x = x - P x + J x) := by
  obtain ⟨hneg, hpos⟩ := square_on_projection R P hP h4
  have hPP (x : X) : P (P x) = P x := by
    rw [hP (P x), hneg x]
    (module)
  have hcomm (x : X) : P (R x) = R (P x) := by
    rw [hP (R x), hP x, map_smul, map_sub]
  have hPJ (x : X) : P (J x) = J x := by
    rw [hJ x, hcomm, hPP]
  refine ⟨hPP, hPJ, ?_, ?_, ?_⟩
  · intro x
    rw [hJ (P x), hPP, hJ x]
  · intro x
    rw [hJ (J x), hPJ, hJ x, hneg]
  · intro x
    have he := hfixed (x - P x) (hpos x)
    rw [map_sub] at he
    exact (sub_eq_iff_eq_add.mp he).trans (by rw [hJ x])

private theorem quarter_intertwines
    {X Y Z : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    (R P J : X →L[ℝ] X) (U Q K : Z →ₗ[ℝ] Z) (ι : Y →ₗ[ℝ] Z)
    (hP : ∀ x, P x = (1 / 2 : ℝ) • (x - R (R x)))
    (hJ : ∀ x, J x = R (P x))
    (hQ : ∀ z, Q z = (1 / 2 : ℝ) • (z - U (U z)))
    (hK : ∀ z, K z = U (Q z))
    (F : X →L[ℝ] Y)
    (hF : ∀ x, ι (F (R x)) = U (ι (F x))) :
    (∀ x, ι (F (P x)) = Q (ι (F x))) ∧
    (∀ x, ι (F (J x)) = K (ι (F x))) := by
  have hproj (x : X) : ι (F (P x)) = Q (ι (F x)) := by
    calc
      ι (F (P x)) = (1 / 2 : ℝ) • (ι (F x) - ι (F (R (R x)))) := by
        rw [hP x, map_smul, map_sub, map_smul, map_sub]
      _ = Q (ι (F x)) := by
        rw [hF (R x), hF x, hQ]
  refine ⟨hproj, ?_⟩
  intro x
  rw [hJ x, hF, hproj, hK]

private theorem fixed_column_readings
    {Z : Type u} [AddCommGroup Z] [Module ℝ Z]
    (U Q K : Z →ₗ[ℝ] Z)
    (hQ : ∀ z, Q z = (1 / 2 : ℝ) • (z - U (U z)))
    (hK : ∀ z, K z = U (Q z))
    (z : Z) (hz : U z = z) :
    Q z = 0 ∧ K z = 0 := by
  have hzero : Q z = 0 := by
    rw [hQ, hz, hz, sub_self, smul_zero]
  exact ⟨hzero, by rw [hK, hzero, map_zero]⟩

private theorem quarter_supplies_both_rotations
    {X Y Z : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    (R P J : X →L[ℝ] X) (U Q K : Z →ₗ[ℝ] Z) (ι : Y →ₗ[ℝ] Z)
    (hP : ∀ x, P x = (1 / 2 : ℝ) • (x - R (R x)))
    (hR : ∀ x, R x = x - P x + J x)
    (hQ : ∀ z, Q z = (1 / 2 : ℝ) • (z - U (U z)))
    (B : X →L[ℝ] X →L[ℝ] Y)
    (hB : ∀ p z, P p = 0 → ι (B p (R z)) = U (ι (B p z)))
    (hread : ∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
      K (ι (B p z)) = ι (B p (J z))) :
    ∀ p z, P p = 0 →
      ι (B p (z - (2 : ℝ) • P z)) = ι (B p z) - (2 : ℝ) • Q (ι (B p z)) ∧
      ι (B p (z - P z + J z)) = ι (B p z) - Q (ι (B p z)) + K (ι (B p z)) := by
  intro p z hp
  constructor
  · have hx : z - (2 : ℝ) • P z = R (R z) := by
      rw [hP z]
      (module)
    have hy (y : Z) : y - (2 : ℝ) • Q y = U (U y) := by
      rw [hQ y]
      (module)
    rw [hx, hB p (R z) hp, hB p z hp, hy]
  · obtain ⟨hproj, hcomplex⟩ := hread p z hp
    have he : U (ι (B p z)) = ι (B p z) - Q (ι (B p z)) + K (ι (B p z)) := by
      rw [← hB p z hp, hR z, map_add, map_sub, map_add, map_sub, hproj, hcomplex]
    rw [← hR z, hB p z hp, he]

theorem one_quarter_turn_gives_all_the_actual_high_rotation_identities :
    ∀ (X Y Z : Type u)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (R : X →L[ℝ] X) (U : Z →ₗ[ℝ] Z) (ι : Y →ₗ[ℝ] Z),
      let P : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      let J := R.comp P
      let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • (LinearMap.id - U.comp U)
      let K := U.comp Q
      Function.Injective ι →
      (∀ x, R (R (R (R x))) = x) →
      (∀ x, R (R x) = x → R x = x) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x, ι (T (R x)) = U (ι (T x))) →
      U (ι f) = ι f →
      (∀ p z, P p = 0 → ι (B p (R z)) = U (ι (B p z))) →
      (∀ x, P (P x) = P x) ∧
      (∀ x, P (J x) = J x) ∧
      (∀ x, J (P x) = J x) ∧
      (∀ x, J (J x) = -P x) ∧
      (∀ x, ι (T (P x)) = Q (ι (T x))) ∧
      (∀ x, ι (T (J x)) = K (ι (T x))) ∧
      Q (ι f) = 0 ∧ K (ι f) = 0 ∧
      (∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
        K (ι (B p z)) = ι (B p (J z))) ∧
      (T.IsFredholm → T.index = 1 →
      ∀ ell : Y →ₗ[ℝ] ℝ,
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P x = 0 → T x = 0 → x = 0) →
      ∀ (M₀ : Type) [TopologicalSpace M₀] [ChartedSpace (Model 4) M₀]
        [SigmaCompactSpace M₀] [MeasurableSpace M₀] (μ : Measure M₀),
      let H₀ := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      let Good := fun m : M₀ → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (A : Y →L[ℝ] H₀) (π : H₀ →L[ℝ] W) (S : Set Y),
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P p = 0 ∧ v = (-B p (J z), B p (P z))}
      Dense S → (∀ y : Y, π (A y) = 0 → y - (ell y / ell f) • f ∈ T.range) →
      (∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : M₀ → ℝ, Good ξ → ∃ (g : H₀) (p z : Fin 4 → X),
          (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((A y) q)) ∧
          (∀ i, P (p i) = 0) ∧ π (g - A (∑ i, -B (p i) (J (z i)))) = 0) →
      let V := WithLp 2 (X × ℝ)
      ∃ D : V →L[ℝ] Y, ∃ P' J' : V →L[ℝ] V,
        (∀ v : V, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V, P' v = toLp 2 (P (ofLp v).1, 0)) ∧
        (∀ v : V, J' v = toLp 2 (J (ofLp v).1, 0)) ∧
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P' v = 0 → L v = 0) ∧
        (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        (∀ (v : V) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
          c • ι (L v) + s • K (ι (L v))) ∧
        (∀ v : V, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
        ((∀ p z, P p = 0 → ell (B p (P z)) = 0) →
          (∀ v, ell (L v) = 0) ∧
          ∀ v : V, ell ((D + L) v) = 0 → (ofLp v).2 = 0)) := by
  intro X Y Z _ _ _ _ _ _ _ _ R U ι P J Q K hι h4 hfixed T f B hTrot hfrot hBrot
  have hP (x : X) : P x = (1 / 2 : ℝ) • (x - R (R x)) := rfl
  have hJ (x : X) : J x = R (P x) := rfl
  have hQ (z : Z) : Q z = (1 / 2 : ℝ) • (z - U (U z)) := rfl
  have hK (z : Z) : K z = U (Q z) := rfl
  obtain ⟨hPP, hPJ, hJP, hJJ, hR⟩ :=
    quarter_projection_algebra R P J hP hJ h4 hfixed
  obtain ⟨hTQ, hTK⟩ :=
    quarter_intertwines R P J U Q K ι hP hJ hQ hK T hTrot
  obtain ⟨hfQ, hfK⟩ := fixed_column_readings U Q K hQ hK (ι f) hfrot
  have hread : ∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
      K (ι (B p z)) = ι (B p (J z)) := by
    intro p z hp
    obtain ⟨hproj, hcomplex⟩ :=
      quarter_intertwines R P J U Q K ι hP hJ hQ hK (B p) (fun x => hBrot p x hp)
    exact ⟨(hproj z).symm, (hcomplex z).symm⟩
  refine ⟨hPP, hPJ, hJP, hJJ, hTQ, hTK, hfQ, hfK, hread, ?_⟩
  intro hT hi ell hellT hf hfix M₀ _ _ _ _ μ H₀ Good W _ _ _ A π S
  have hrot := quarter_supplies_both_rotations R P J U Q K ι hP hR hQ B hBrot hread
  exact two_constant_rotations_give_all_the_required_high_argument_identities
    X Y Z P J ι Q K hι hPP hPJ hJP hJJ T hT hi f ell hellT hf hfix hTQ hTK hfQ hfK
    M₀ μ W A π B S hrot

private theorem checkedExpected :
  ∀ (X Y Z : Type u)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (R : X →L[ℝ] X) (U : Z →ₗ[ℝ] Z) (ι : Y →ₗ[ℝ] Z),
      let P : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      let J := R.comp P
      let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • (LinearMap.id - U.comp U)
      let K := U.comp Q
      Function.Injective ι →
      (∀ x, R (R (R (R x))) = x) →
      (∀ x, R (R x) = x → R x = x) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x, ι (T (R x)) = U (ι (T x))) →
      U (ι f) = ι f →
      (∀ p z, P p = 0 → ι (B p (R z)) = U (ι (B p z))) →
      (∀ x, P (P x) = P x) ∧
      (∀ x, P (J x) = J x) ∧
      (∀ x, J (P x) = J x) ∧
      (∀ x, J (J x) = -P x) ∧
      (∀ x, ι (T (P x)) = Q (ι (T x))) ∧
      (∀ x, ι (T (J x)) = K (ι (T x))) ∧
      Q (ι f) = 0 ∧ K (ι f) = 0 ∧
      (∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
        K (ι (B p z)) = ι (B p (J z))) ∧
      (T.IsFredholm → T.index = 1 →
      ∀ ell : Y →ₗ[ℝ] ℝ,
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P x = 0 → T x = 0 → x = 0) →
      ∀ (M₀ : Type) [TopologicalSpace M₀] [ChartedSpace (Model 4) M₀]
        [SigmaCompactSpace M₀] [MeasurableSpace M₀] (μ : Measure M₀),
      let H₀ := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      let Good := fun m : M₀ → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (A : Y →L[ℝ] H₀) (π : H₀ →L[ℝ] W) (S : Set Y),
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P p = 0 ∧ v = (-B p (J z), B p (P z))}
      Dense S → (∀ y : Y, π (A y) = 0 → y - (ell y / ell f) • f ∈ T.range) →
      (∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : M₀ → ℝ, Good ξ → ∃ (g : H₀) (p z : Fin 4 → X),
          (∀ᵐ q ∂μ, g q = (η q ^ 2 * ξ q) • ((A y) q)) ∧
          (∀ i, P (p i) = 0) ∧ π (g - A (∑ i, -B (p i) (J (z i)))) = 0) →
      let V := WithLp 2 (X × ℝ)
      ∃ D : V →L[ℝ] Y, ∃ P' J' : V →L[ℝ] V,
        (∀ v : V, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V, P' v = toLp 2 (P (ofLp v).1, 0)) ∧
        (∀ v : V, J' v = toLp 2 (J (ofLp v).1, 0)) ∧
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P' v = 0 → L v = 0) ∧
        (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        (∀ (v : V) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
          c • ι (L v) + s • K (ι (L v))) ∧
        (∀ v : V, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
        ((∀ p z, P p = 0 → ell (B p (P z)) = 0) →
          (∀ v, ell (L v) = 0) ∧
          ∀ v : V, ell ((D + L) v) = 0 → (ofLp v).2 = 0)) := one_quarter_turn_gives_all_the_actual_high_rotation_identities.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneQuarterTurnGivesAllTheActualHighRotationIdentities
