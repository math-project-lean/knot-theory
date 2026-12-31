import KnotHolonomy.ProofExecution20261113.OriginalTheSurjectiveCorrectedSliceRotatesItsWholeQuadraticDisk

noncomputable section
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryChosenPerturbationHasTheSameBoundaryOrbitParameter

universe u

theorem every_chosen_perturbation_has_the_same_boundary_orbit_parameter :
∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
  let V := WithLp 2 (A × ℝ);
  let i := fun a : A => WithLp.toLp 2 (a, (0 : ℝ));
  ∀ (T₀ : A →L[ℝ] B) (D L : V →L[ℝ] B) (P' J' : V →L[ℝ] V)
    (R : A →L[ℝ] A) (Λ : B →L[ℝ] ℝ) (c : B),
    let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ A - R.comp R);
    let J := R.comp P;
    0 < Λ c → (∀ x, Λ (T₀ x) = 0) →
    (∀ v, D v = T₀ (WithLp.ofLp v).1 + (WithLp.ofLp v).2 • c) →
    (∀ v, Λ (L v) = 0) →
    (∀ v, P' v = i (P (WithLp.ofLp v).1)) →
    (∀ v, J' v = i (J (WithLp.ofLp v).1)) →
    (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) →
    Function.Surjective (D + L) → Module.finrank ℝ (D + L).ker = 2 →
    ∀ (Z : Type u) [AddCommGroup Z] [Module ℝ Z] (ι : B →ₗ[ℝ] Z)
      (U : Z →ₗ[ℝ] Z) (B₂ : A →L[ℝ] A →L[ℝ] B),
    let Q := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    Function.Injective ι →
    (∀ x, R (R (R (R x))) = x) →
    (∀ x, R (R x) = x → R x = x) →
    (∀ x z, Λ (B₂ x z) = 0) →
    (∀ x z, B₂ x z = B₂ z x) →
    (∀ x, ι (T₀ (R x)) = U (ι (T₀ x))) →
    (∀ x z, ι (B₂ (R x) (R z)) = U (ι (B₂ x z))) →
    (∀ v, P' v = 0 → L v = 0) →
    (∀ v, ι (L (P' v)) = Q (ι (L v))) →
    (∀ v, ι (L (J' v)) = K (ι (L v))) →
    ∃ T : A →L[ℝ] B, (∀ a, T a = (D + L) (i a)) ∧
    (∀ a, T a = T₀ a + L (i a)) ∧
    T.range = Λ.ker ∧ Module.finrank ℝ T.ker = 2 ∧
    (∀ a, T a = 0 → P a = a ∧ T (J a) = 0) ∧
    (∃ e : T.ker ≃ₗ[ℝ] (D + L).ker, ∀ a, (e a).val = i a.val) ∧
    ∀ (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    ∀ b : ℝ,
    let F := fun x => T x + b • B₂ x x;
    F 0 = 0 ∧ (∀ x, Λ (F x) = 0) ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F T 0 ∧
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, F x = 0 → F (ρ w x) = 0) ∧
    ∃ e : T.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        ∃ (V : Set A) (ε : NNReal) (ξ : ℂ → A), IsOpen V ∧ 0 ∈ V ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) ∧
          ∀ z ∈ D, z ≠ 0 → ξ z ≠ 0 ∧
            ∀ w : ℂ, ‖w‖ = 1 → (ρ w (ξ z) = ξ z ↔ w = 1 ∨ w = -1) := by
  intro A B _ _ _ _ _ _ V i T₀ D L P' J' R Λ c P J hpos h₀ hD hL hP hJ hstable hsur hdim
    Z _ _ ι U B₂ Q K hi hfour hfix hker hsym ht₀ hb hkill hq hk
  obtain ⟨T, hT, hsum, hrange, hdimT, hstableT, he, hdisk⟩ :=
    OriginalTheSurjectiveCorrectedSliceRotatesItsWholeQuadraticDisk.the_surjective_corrected_slice_rotates_its_whole_quadratic_disk
      A B T₀ D L P' J' R Λ c hpos h₀ hD hL hP hJ hstable hsur hdim
      Z ι U B₂ hi hfour hfix hker hsym ht₀ hb hkill hq hk
  refine ⟨T, hT, hsum, hrange, hdimT, hstableT, he, ?_⟩
  intro ρ hcont hmul hform b F
  obtain ⟨hzero, hscalar, hdiff, hderiv, horbit, hlocal⟩ := hdisk ρ hcont hmul hform b
  obtain ⟨e, heρ, κ, hκe, hκρ, W, ε, ξ, hopen, hmem, _, hε, hchart⟩ :=
    hlocal Set.univ isOpen_univ (Set.mem_univ _)
  obtain ⟨hξ, hξ₀, hforward, hbackward, hrotate⟩ := hchart
  refine ⟨hzero, hscalar, hdiff, hderiv, horbit, e, heρ, κ, hκe, hκρ,
    W, ε, ξ, hopen, hmem, hε, hξ, hξ₀, hforward, hbackward, hrotate, ?_⟩
  intro z hz hne
  have hread : κ (ξ z) = z := (hforward z hz).2.2
  refine ⟨?_, ?_⟩
  · intro h
    rw [h, map_zero] at hread
    exact hne hread.symm
  · intro w hw
    constructor
    · intro hfixpoint
      have heq := hκρ w hw (ξ z)
      rw [hfixpoint, hread] at heq
      apply sq_eq_one_iff.mp
      exact mul_right_cancel₀ hne (heq.symm.trans (one_mul z).symm)
    · intro hsign
      rw [hrotate w hw z hz, sq_eq_one_iff.mpr hsign, one_mul]

private theorem checkedExpected :
  ∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
  let V := WithLp 2 (A × ℝ);
  let i := fun a : A => WithLp.toLp 2 (a, (0 : ℝ));
  ∀ (T₀ : A →L[ℝ] B) (D L : V →L[ℝ] B) (P' J' : V →L[ℝ] V)
    (R : A →L[ℝ] A) (Λ : B →L[ℝ] ℝ) (c : B),
    let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ A - R.comp R);
    let J := R.comp P;
    0 < Λ c → (∀ x, Λ (T₀ x) = 0) →
    (∀ v, D v = T₀ (WithLp.ofLp v).1 + (WithLp.ofLp v).2 • c) →
    (∀ v, Λ (L v) = 0) →
    (∀ v, P' v = i (P (WithLp.ofLp v).1)) →
    (∀ v, J' v = i (J (WithLp.ofLp v).1)) →
    (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) →
    Function.Surjective (D + L) → Module.finrank ℝ (D + L).ker = 2 →
    ∀ (Z : Type u) [AddCommGroup Z] [Module ℝ Z] (ι : B →ₗ[ℝ] Z)
      (U : Z →ₗ[ℝ] Z) (B₂ : A →L[ℝ] A →L[ℝ] B),
    let Q := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    Function.Injective ι →
    (∀ x, R (R (R (R x))) = x) →
    (∀ x, R (R x) = x → R x = x) →
    (∀ x z, Λ (B₂ x z) = 0) →
    (∀ x z, B₂ x z = B₂ z x) →
    (∀ x, ι (T₀ (R x)) = U (ι (T₀ x))) →
    (∀ x z, ι (B₂ (R x) (R z)) = U (ι (B₂ x z))) →
    (∀ v, P' v = 0 → L v = 0) →
    (∀ v, ι (L (P' v)) = Q (ι (L v))) →
    (∀ v, ι (L (J' v)) = K (ι (L v))) →
    ∃ T : A →L[ℝ] B, (∀ a, T a = (D + L) (i a)) ∧
    (∀ a, T a = T₀ a + L (i a)) ∧
    T.range = Λ.ker ∧ Module.finrank ℝ T.ker = 2 ∧
    (∀ a, T a = 0 → P a = a ∧ T (J a) = 0) ∧
    (∃ e : T.ker ≃ₗ[ℝ] (D + L).ker, ∀ a, (e a).val = i a.val) ∧
    ∀ (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    ∀ b : ℝ,
    let F := fun x => T x + b • B₂ x x;
    F 0 = 0 ∧ (∀ x, Λ (F x) = 0) ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F T 0 ∧
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, F x = 0 → F (ρ w x) = 0) ∧
    ∃ e : T.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        ∃ (V : Set A) (ε : NNReal) (ξ : ℂ → A), IsOpen V ∧ 0 ∈ V ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) ∧
          ∀ z ∈ D, z ≠ 0 → ξ z ≠ 0 ∧
            ∀ w : ℂ, ‖w‖ = 1 → (ρ w (ξ z) = ξ z ↔ w = 1 ∨ w = -1) := every_chosen_perturbation_has_the_same_boundary_orbit_parameter.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryChosenPerturbationHasTheSameBoundaryOrbitParameter
