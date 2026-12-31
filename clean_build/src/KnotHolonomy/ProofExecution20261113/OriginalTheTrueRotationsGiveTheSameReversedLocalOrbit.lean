import KnotHolonomy.ProofExecution20261113.OriginalAffineExponentialGaugesAndReverseOrderedRotationsUndoOneAnother

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Filter
open scoped Topology ContDiff

open KnotHolonomy.ProofExecution20261113.OriginalAffineExponentialGaugesAndReverseOrderedRotationsUndoOneAnother

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueRotationsGiveTheSameReversedLocalOrbit

universe u

private theorem rotation_product
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P J : X →L[ℝ] X)
    (hPP : P.comp P = P) (hJJ : J.comp J = -P)
    (hPJ : P.comp J = J) (hJP : J.comp P = J) :
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    ∀ r s z, R (r + s) z = R r (R s z) := by
  intro R r s z
  have h₁ : P (P z) = P z := congrArg (fun T : X →L[ℝ] X => T z) hPP
  have h₂ : J (J z) = -(P z) := congrArg (fun T : X →L[ℝ] X => T z) hJJ
  have h₃ : P (J z) = J z := congrArg (fun T : X →L[ℝ] X => T z) hPJ
  have h₄ : J (P z) = J z := congrArg (fun T : X →L[ℝ] X => T z) hJP
  have hform : ∀ t y, R t y =
      y + (Real.cos (2 * t) - 1) • P y + Real.sin (2 * t) • J y :=
    fun _ _ => rfl
  rw [hform, hform, hform, mul_add, Real.cos_add, Real.sin_add]
  simp only [map_add, map_smul, h₁, h₂, h₃, h₄]
  (module)

theorem the_true_rotations_give_the_same_reversed_local_orbit :
    ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let _j := (2 : ℝ) • J;
    P.comp P = P → J.comp J = -P → P.comp J = J → J.comp P = J →
    let J₁ := fun (p : W × ℝ) (z : X) => R p.2 (a p.1 z);
    (∀ z, G 0 z = z) ∧ (∀ z, J₁ 0 z = z) ∧
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => G q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => J₁ q.1 q.2) ∧
    (∀ ξ z, a (-ξ) (a ξ z) = z) ∧
    (∀ p z, G (-p) (J₁ p z) = z) ∧
    (∀ p z, J₁ (-p) (G p z) = z) ∧
    (∀ p, ∃ F : X ≃ₜ X, (∀ z, F z = G p z) ∧ (∀ z, F.symm z = J₁ (-p) z)) ∧
    (∀ r s z, R (r + s) z = R r (R s z)) ∧
    ∃ R₁ : ℝ → X ≃ₜ X,
      (∀ r z, R₁ r z = R r z) ∧
      (∀ r z, (R₁ r).symm z = R (-r) z) ∧
      (∀ r s z, R₁ (r + s) z = R₁ r (R₁ s z)) := by
  intro W X _ _ _ _ _ d B P J H hH R a G _j hPP hJJ hPJ hJP J₁
  have hadd : ∀ r s z, R (r + s) z = R r (R s z) :=
    rotation_product P J hPP hJJ hPJ hJP
  obtain ⟨hG₀, hJ₀, hG, hJ, haI, hGJ, hJG, hF⟩ :=
    affine_exponential_gauges_and_reverse_ordered_rotations_undo_one_another
      W X d B P J H hH hadd
  have hR₀ : R 0 = ContinuousLinearMap.id ℝ X := by simp [R]
  have hleft : ∀ r z, R (-r) (R r z) = z := by
    intro r z
    rw [← hadd, neg_add_cancel, hR₀, ContinuousLinearMap.id_apply]
  have hright : ∀ r z, R r (R (-r) z) = z := by
    intro r z
    rw [← hadd, add_neg_cancel, hR₀, ContinuousLinearMap.id_apply]
  let R₁ : ℝ → X ≃ₜ X := fun r =>
    { toFun := R r
      invFun := R (-r)
      left_inv := hleft r
      right_inv := hright r
      continuous_toFun := (R r).continuous
      continuous_invFun := (R (-r)).continuous }
  exact ⟨hG₀, hJ₀, hG, hJ, haI, hGJ, hJG, hF, hadd,
    R₁, fun _ _ => rfl, fun _ _ => rfl, hadd⟩

private theorem checkedExpected :
  ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let _j := (2 : ℝ) • J;
    P.comp P = P → J.comp J = -P → P.comp J = J → J.comp P = J →
    let J₁ := fun (p : W × ℝ) (z : X) => R p.2 (a p.1 z);
    (∀ z, G 0 z = z) ∧ (∀ z, J₁ 0 z = z) ∧
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => G q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => J₁ q.1 q.2) ∧
    (∀ ξ z, a (-ξ) (a ξ z) = z) ∧
    (∀ p z, G (-p) (J₁ p z) = z) ∧
    (∀ p z, J₁ (-p) (G p z) = z) ∧
    (∀ p, ∃ F : X ≃ₜ X, (∀ z, F z = G p z) ∧ (∀ z, F.symm z = J₁ (-p) z)) ∧
    (∀ r s z, R (r + s) z = R r (R s z)) ∧
    ∃ R₁ : ℝ → X ≃ₜ X,
      (∀ r z, R₁ r z = R r z) ∧
      (∀ r z, (R₁ r).symm z = R (-r) z) ∧
      (∀ r s z, R₁ (r + s) z = R₁ r (R₁ s z)) := the_true_rotations_give_the_same_reversed_local_orbit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTrueRotationsGiveTheSameReversedLocalOrbit
