import KnotHolonomy.ProofExecution20261113.OriginalOneInvariantQuadraticRadiusControlsEveryCutoffRotation

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalOneInvariantQuadraticRadiusControlsEveryCutoffRotation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCutoffNeedsOnlyTheOriginalAndCorrectedQuarterTurn

universe u

theorem the_cutoff_needs_only_the_original_and_corrected_quarter_turn :
∀ (X Y Z : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (Tcorr : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ x, R (R (R (R x))) = x) →
  (∀ x, R (R x) = x → R x = x) →
  Tcorr.range = Λ.ker →
  (∀ x z, Λ (B x z) = 0) →
  (∀ x z, B x z = B z x) →
  (∀ x, ι (Tcorr (R x)) = U (ι (Tcorr x))) →
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
  let K := U.comp Q;
  let rot := fun (c s : ℝ) (z : Z) => z - Q z + c • Q z + s • K z;
  let act := fun (c s : ℝ) (x : X) => x - P x + c • P x + s • J x;
  let d := fun x : X => ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 + ‖J x‖ ^ 2;
  ∀ (T : X →L[ℝ] Y), (∀ x, ι (T (R x)) = U (ι (T x))) →
  ∀ r : ℝ, 0 < r →
  ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
    (∀ x, r ≤ ‖x‖ → χ x = 0) ∧
    (∀ x c s, c ^ 2 + s ^ 2 = 1 →
      d (act c s x) = d x ∧ χ (act c s x) = χ x) ∧
    ∀ b : ℝ,
      let g := fun x => T x + b • B x x + χ x • (Tcorr x - T x);
      (∀ x, χ x = 0 → g x = T x + b • B x x) ∧
      (∀ x, χ x = 1 → g x = Tcorr x + b • B x x) ∧
      (∀ x, Tcorr x = T x → g x = T x + b • B x x) ∧
      ∀ x c s, c ^ 2 + s ^ 2 = 1 →
        ι (g (act c s x)) = rot c s (ι (g x)) ∧ (g x = 0 → g (act c s x) = 0) := by
  intro X Y Z _ _ _ _ _ _ R Tcorr B Λ ι U hi hfour hfix hrange hker hsym ht hb
    P J Q K rot act d T hT r hr
  let L : X →L[ℝ] Y := Tcorr - T
  have hsub (x : X) : L x = Tcorr x - T x := rfl
  have hL (x : X) : ι (L (R x)) = U (ι (L x)) := by
    rw [hsub, hsub, map_sub ι, map_sub ι, ht, hT, map_sub U]
  obtain ⟨χ, hdiff, hmem, hone, hzero, hinv, hrot⟩ :=
    one_invariant_quadratic_radius_controls_every_cutoff_rotation
      X Y Z R Tcorr B Λ ι U hi hfour hfix hrange hker hsym ht hb L hL r hr
  refine ⟨χ, hdiff, hmem, hone, hzero, hinv, ?_⟩
  intro b g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [g]
    rw [hx, zero_smul, add_zero]
  · intro x hx
    dsimp only [g]
    rw [hx, one_smul]
    abel
  · intro x hx
    dsimp only [g]
    rw [hx, sub_self, smul_zero, add_zero]
  · have hg : g = fun x => Tcorr x + b • B x x - (1 - χ x) • L x := by
      funext x
      dsimp only [g]
      rw [hsub, sub_smul, one_smul]
      abel
    rw [hg]
    exact hrot b

private theorem checkedExpected :
  ∀ (X Y Z : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (Tcorr : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ x, R (R (R (R x))) = x) →
  (∀ x, R (R x) = x → R x = x) →
  Tcorr.range = Λ.ker →
  (∀ x z, Λ (B x z) = 0) →
  (∀ x z, B x z = B z x) →
  (∀ x, ι (Tcorr (R x)) = U (ι (Tcorr x))) →
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
  let K := U.comp Q;
  let rot := fun (c s : ℝ) (z : Z) => z - Q z + c • Q z + s • K z;
  let act := fun (c s : ℝ) (x : X) => x - P x + c • P x + s • J x;
  let d := fun x : X => ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 + ‖J x‖ ^ 2;
  ∀ (T : X →L[ℝ] Y), (∀ x, ι (T (R x)) = U (ι (T x))) →
  ∀ r : ℝ, 0 < r →
  ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
    (∀ x, r ≤ ‖x‖ → χ x = 0) ∧
    (∀ x c s, c ^ 2 + s ^ 2 = 1 →
      d (act c s x) = d x ∧ χ (act c s x) = χ x) ∧
    ∀ b : ℝ,
      let g := fun x => T x + b • B x x + χ x • (Tcorr x - T x);
      (∀ x, χ x = 0 → g x = T x + b • B x x) ∧
      (∀ x, χ x = 1 → g x = Tcorr x + b • B x x) ∧
      (∀ x, Tcorr x = T x → g x = T x + b • B x x) ∧
      ∀ x c s, c ^ 2 + s ^ 2 = 1 →
        ι (g (act c s x)) = rot c s (ι (g x)) ∧ (g x = 0 → g (act c s x) = 0) := the_cutoff_needs_only_the_original_and_corrected_quarter_turn.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCutoffNeedsOnlyTheOriginalAndCorrectedQuarterTurn
