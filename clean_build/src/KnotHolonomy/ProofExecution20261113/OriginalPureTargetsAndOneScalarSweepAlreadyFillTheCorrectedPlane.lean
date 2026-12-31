import KnotHolonomy.ProofExecution20261113.OriginalOneCompactInductionSelectsAllTheNeededNormalPairs
import KnotHolonomy.ProofExecution20261113.OriginalOneActualFixedColumnRaisesTheFullIndexAndFillsTheMissingRange
import KnotHolonomy.ProofExecution20261113.OriginalTheSameFiniteCorrectionHasASurjectiveNormalTwoPlane
import KnotHolonomy.ProofExecution20261113.OriginalTheFourActualHighRotationsDirectlySupplyTheCompactCorrection
import KnotHolonomy.ProofExecution20261113.OriginalTheSameLocalPairsGiveASurjectionWithOneFixedColumn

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
open KnotHolonomy.ProofExecution20261113.OriginalOneCompactInductionSelectsAllTheNeededNormalPairs
open KnotHolonomy.ProofExecution20261113.OriginalOneActualFixedColumnRaisesTheFullIndexAndFillsTheMissingRange
open KnotHolonomy.ProofExecution20261113.OriginalTheSameFiniteCorrectionHasASurjectiveNormalTwoPlane
open private bracket_pair_identities four_columns_in_span from KnotHolonomy.ProofExecution20261113.OriginalTheFourActualHighRotationsDirectlySupplyTheCompactCorrection
open private vanishes_on_pair_span from KnotHolonomy.ProofExecution20261113.OriginalTheSameLocalPairsGiveASurjectionWithOneFixedColumn

namespace KnotHolonomy.ProofExecution20261113.OriginalPureTargetsAndOneScalarSweepAlreadyFillTheCorrectedPlane

universe u

private theorem fill_by_scalar_sweep
    {X Y R : Type u} {W : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [AddCommGroup R] [Module ℝ R]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : X →L[ℝ] Y) (f : Y) (ell : Y →ₗ[ℝ] ℝ) (hf : 0 < ell f)
    (q : Y →ₗ[ℝ] R)
    (hsweep : ∀ y, ell y = 0 → ∃ x : X, q (T x) = q y)
    (C : Y →L[ℝ] W)
    (hlift : ∀ y, q y = 0 → C y = 0 → y ∈ T.range)
    (F : Submodule ℝ Y) (hF : F ≤ LinearMap.ker q)
    (hcover : C.ker.subtypeL.range ⊔ F = ⊤)
    (D : WithLp 2 (X × ℝ) →L[ℝ] Y)
    (hD : ∀ v, D v = T (ofLp v).1 + (ofLp v).2 • f) :
    D.range ⊔ F = ⊤ := by
  apply top_unique
  intro y _
  let t := ell y / ell f
  have he : ell (y - t • f) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (ell y) hf.ne').symm
  obtain ⟨x, hx⟩ := hsweep _ he
  let w := y - t • f - T x
  have hw : q w = 0 := by
    change q (y - t • f - T x) = 0
    rw [map_sub, hx, sub_self]
  have hm : w ∈ C.ker.subtypeL.range ⊔ F := by
    rw [hcover]
    exact Submodule.mem_top
  obtain ⟨a, ha, z, hz, haz⟩ := Submodule.mem_sup.mp hm
  have hCa : C a = 0 := by
    obtain ⟨v, rfl⟩ := ha
    exact v.property
  have hqa : q a = 0 := by
    have hqz : q z = 0 := hF hz
    rw [← haz, map_add, hqz, add_zero] at hw
    exact hw
  obtain ⟨b, hb⟩ := hlift a hqa hCa
  refine Submodule.mem_sup.mpr ⟨D (toLp 2 (b + x, t)), ⟨toLp 2 (b + x, t), rfl⟩, z, hz, ?_⟩
  rw [hD]
  change T (b + x) + t • f + z = y
  change T b = a at hb
  rw [map_add, hb]
  calc
    a + T x + t • f + z = a + z + T x + t • f := by abel
    _ = y := by
      rw [haz]
      exact (congrArg (fun v => v + t • f) (sub_add_cancel (y - t • f) (T x))).trans
        (sub_add_cancel y (t • f))

theorem pure_targets_and_one_scalar_sweep_already_fill_the_corrected_plane :
    ∀ (X Y Z : Type u)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (P J : X →L[ℝ] X) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ x, P (P x) = P x) →
      (∀ x, P (J x) = J x) →
      (∀ x, J (P x) = J x) →
      (∀ x, J (J x) = -P x) →
      ∀ T : X →L[ℝ] Y, T.IsFredholm → T.index = 1 →
      ∀ (f : Y) (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P x = 0 → T x = 0 → x = 0) →
      (∀ x, ι (T (P x)) = Q (ι (T x))) →
      (∀ x, ι (T (J x)) = K (ι (T x))) →
      Q (ι f) = 0 → K (ι f) = 0 →
      ∀ (M₀ : Type) [TopologicalSpace M₀] [ChartedSpace (Model 4) M₀]
        [SigmaCompactSpace M₀] [MeasurableSpace M₀] (μ : Measure M₀),
      let H₀ := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      let Good := fun m : M₀ → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (A : Y →L[ℝ] H₀) (π : H₀ →L[ℝ] W) (B : X →L[ℝ] X →L[ℝ] Y) (S : Set Y),
      (∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
        K (ι (B p z)) = ι (B p (J z))) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P p = 0 ∧ v = (-B p (J z), B p (P z))}
      Dense S →
      ∀ (R : Type u) [AddCommGroup R] [Module ℝ R] (q : Y →ₗ[ℝ] R),
      (∀ y, q y = 0 → ell y = 0) →
      (∀ y, ell y = 0 → ∃ x : X, q (T x) = q y) →
      (∀ p z, P p = 0 → q (B p z) = 0) →
      (∀ y, q y = 0 → π (A y) = 0 → y ∈ T.range) →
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
        (∀ v, ell (L v) = 0) ∧
        ∀ v : V, ell ((D + L) v) = 0 → (ofLp v).2 = 0 := by
  intro X Y Z _ _ _ _ _ _ _ _ P J ι Q K hι hPP hPJ hJP hJJ T hT hi
    f ell hellT hf hfix hQ hK hfQ hfK M₀ _ _ _ _ μ H₀ Good W _ _ _ A π B S hread
    pairs₀ hS R _ _ q hqell hsweep hB hlift hloc V
  have hnormal : ∀ v ∈ pairs₀, Q (ι v.1) = ι v.1 ∧ Q (ι v.2) = ι v.2 ∧
      K (ι v.1) = ι v.2 ∧ K (ι v.2) = -ι v.1 := by
    rintro v ⟨p, z, hp, rfl⟩
    exact bracket_pair_identities P J ι Q K hPP hPJ hJP hJJ B hread p z hp
  let N := Submodule.span ℝ ((fun v : Y × Y => π (A v.1)) '' pairs₀)
  have hspan : ∀ y ∈ S, ∀ x : M₀, ∃ η : M₀ → ℝ, Good η ∧
      (∀ᶠ w in 𝓝 x, η w = 1) ∧
      ∀ ξ : M₀ → ℝ, Good ξ → ∃ g : H₀,
        (∀ᵐ w ∂μ, g w = (η w ^ 2 * ξ w) • ((A y) w)) ∧ π g ∈ N := by
    intro y hy x
    obtain ⟨η, hη, hone, hmask⟩ := hloc y hy x
    refine ⟨η, hη, hone, ?_⟩
    intro ξ hξ
    obtain ⟨g, p, z, hg, hp, hsum⟩ := hmask ξ hξ
    exact ⟨g, hg, four_columns_in_span P J A π B g p z hp hsum⟩
  obtain ⟨D, P', J', hD, hP, hJ, hFred, hidx, hpp, hpj, hjp, hjj,
      hfixed, hcovP, hcovJ, _hr, _hfill⟩ :=
    one_actual_fixed_column_raises_the_full_index_and_fills_the_missing_range
      X Y Z P J ι Q K hι hPP hPJ hJP hJJ T hT hi f ell hellT hf hfix hQ hK hfQ hfK
  let C := π.comp A
  have hsub : ∀ y : Y, π (A y) = 0 → y ∈ C.ker.subtypeL.range := by
    intro y hy
    exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨pairs, hpairs, hcover⟩ :=
    one_compact_induction_selects_all_the_needed_normal_pairs
      M₀ μ ↥(C.ker) Y W C.ker.subtypeL A π pairs₀ S hS hsub hspan
  have hpair : ∀ p ∈ pairs₀, q p.1 = 0 ∧ q p.2 = 0 := by
    rintro v ⟨p, z, hp, rfl⟩
    change q (-B p (J z)) = 0 ∧ q (B p (P z)) = 0
    refine ⟨?_, hB p (P z) hp⟩
    rw [map_neg, hB p (J z) hp, neg_zero]
  let F := Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1}
  have hFq : F ≤ LinearMap.ker q := by
    apply Submodule.span_le.mpr
    rintro y ⟨v, hv, rfl⟩
    exact (hpair v (hpairs v hv)).1
  have hfull := fill_by_scalar_sweep T f ell hf q hsweep C hlift F hFq hcover D hD
  obtain ⟨L, hL, hc, hF, hiL, hzero, hLP, hLJ, hker, hsurj, hrank, hrot⟩ :=
    the_same_finite_correction_has_a_surjective_normal_two_plane
      V Y Z P' J' ι Q K hι hpp hpj hjp hjj D hFred hidx hfixed hcovP hcovJ
      pairs (fun v hv => hnormal v (hpairs v hv)) hfull
  have hall : ∀ p ∈ pairs₀, ell p.1 = 0 ∧ ell p.2 = 0 := by
    intro p hp
    exact ⟨hqell _ (hpair p hp).1, hqell _ (hpair p hp).2⟩
  refine ⟨D, P', J', hD, hP, hJ, pairs, hpairs, hfull, L, hL, hc, hF, hiL,
    hzero, hLP, hLJ, hker, hsurj, hrank, hrot, ?_, ?_⟩
  · intro v
    let w : V := toLp 2 ((ofLp v).1, 0)
    have he : P' v = P' w := (hP v).trans (hP w).symm
    have hw : P' (v - w) = 0 := by
      rw [map_sub, he, sub_self]
    have hz := hzero _ hw
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  · have hvan : ∀ v : V, ell (L v) = 0 :=
      fun v => vanishes_on_pair_span ell pairs₀ pairs hpairs hall (hL v)
    refine ⟨hvan, ?_⟩
    intro v hv
    change ell (D v + L v) = 0 at hv
    rw [map_add, hvan, add_zero, hD, map_add, hellT, zero_add, map_smul,
      smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_right hf.ne'

private theorem checkedExpected :
  ∀ (X Y Z : Type u)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (P J : X →L[ℝ] X) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ x, P (P x) = P x) →
      (∀ x, P (J x) = J x) →
      (∀ x, J (P x) = J x) →
      (∀ x, J (J x) = -P x) →
      ∀ T : X →L[ℝ] Y, T.IsFredholm → T.index = 1 →
      ∀ (f : Y) (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P x = 0 → T x = 0 → x = 0) →
      (∀ x, ι (T (P x)) = Q (ι (T x))) →
      (∀ x, ι (T (J x)) = K (ι (T x))) →
      Q (ι f) = 0 → K (ι f) = 0 →
      ∀ (M₀ : Type) [TopologicalSpace M₀] [ChartedSpace (Model 4) M₀]
        [SigmaCompactSpace M₀] [MeasurableSpace M₀] (μ : Measure M₀),
      let H₀ := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      let Good := fun m : M₀ → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (A : Y →L[ℝ] H₀) (π : H₀ →L[ℝ] W) (B : X →L[ℝ] X →L[ℝ] Y) (S : Set Y),
      (∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
        K (ι (B p z)) = ι (B p (J z))) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P p = 0 ∧ v = (-B p (J z), B p (P z))}
      Dense S →
      ∀ (R : Type u) [AddCommGroup R] [Module ℝ R] (q : Y →ₗ[ℝ] R),
      (∀ y, q y = 0 → ell y = 0) →
      (∀ y, ell y = 0 → ∃ x : X, q (T x) = q y) →
      (∀ p z, P p = 0 → q (B p z) = 0) →
      (∀ y, q y = 0 → π (A y) = 0 → y ∈ T.range) →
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
        (∀ v, ell (L v) = 0) ∧
        ∀ v : V, ell ((D + L) v) = 0 → (ofLp v).2 = 0 := pure_targets_and_one_scalar_sweep_already_fill_the_corrected_plane.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPureTargetsAndOneScalarSweepAlreadyFillTheCorrectedPlane
