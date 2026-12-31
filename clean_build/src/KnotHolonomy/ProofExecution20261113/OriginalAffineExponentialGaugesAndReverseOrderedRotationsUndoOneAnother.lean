import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative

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

open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineExponentialGaugesAndReverseOrderedRotationsUndoOneAnother

universe u

private theorem exp_annihilator
    {E : Type u} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (D A : E) (h : D * A = 0) :
    D * NormedSpace.exp A = D := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  have hD : SemiconjBy D A 0 := h.trans (zero_mul D).symm
  have he : D * NormedSpace.exp A = NormedSpace.exp (0 : E) * D := hD.exp_right
  rw [NormedSpace.exp_zero, one_mul] at he
  exact he

private theorem exp_inverse_product
    {E : Type u} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (A : E) : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  rw [← NormedSpace.exp_add_of_commute (Commute.refl A).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

private theorem exponential_second_coordinate
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (A : (X × ℝ) →L[ℝ] (X × ℝ)) (hA : ∀ y, (A y).2 = 0)
    (p : X × ℝ) :
    (NormedSpace.exp A p).2 = p.2 := by
  let D := (ContinuousLinearMap.inr ℝ X ℝ).comp (ContinuousLinearMap.snd ℝ X ℝ)
  have hD : D * A = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    exact Prod.ext rfl (hA y)
  have he := exp_annihilator D A hD
  exact congrArg (fun T : (X × ℝ) →L[ℝ] (X × ℝ) => (T p).2) he

private theorem affine_exponential_inverse
    {W X : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ))
    (hH : ∀ ξ y, (H ξ y).2 = 0) :
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    ∀ ξ z, a (-ξ) (a ξ z) = z := by
  intro a ξ z
  have hlift : (a ξ z, (1 : ℝ)) = NormedSpace.exp (H ξ) (z, 1) := by
    apply Prod.ext
    · rfl
    · exact (exponential_second_coordinate (H ξ) (hH ξ) (z, 1)).symm
  have hinv : NormedSpace.exp (H (-ξ)) * NormedSpace.exp (H ξ) = 1 := by
    rw [map_neg]
    exact exp_inverse_product (H ξ)
  change (NormedSpace.exp (H (-ξ)) (a ξ z, 1)).1 = z
  rw [hlift]
  exact congrArg (fun A : (X × ℝ) →L[ℝ] (X × ℝ) => (A (z, 1)).1) hinv

private theorem reverse_order_smooth
    {W X : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ → X →L[ℝ] X) (a : W → X → X)
    (hR : ContDiff ℝ ∞ R) (hR₀ : R 0 = ContinuousLinearMap.id ℝ X)
    (hG : ContDiff ℝ ∞ (fun q : (W × ℝ) × X => a q.1.1 (R q.1.2 q.2))) :
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => R q.1.2 (a q.1.1 q.2)) := by
  let e := fun q : (W × ℝ) × X => ((q.1.1, (0 : ℝ)), q.2)
  have hw : ContDiff ℝ ∞ (fun q : (W × ℝ) × X => q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun q : (W × ℝ) × X => q.1.2) :=
    contDiff_snd.comp contDiff_fst
  have he : ContDiff ℝ ∞ e :=
    (hw.prodMk (show ContDiff ℝ ∞ (fun _ : (W × ℝ) × X => (0 : ℝ)) from
      contDiff_const)).prodMk contDiff_snd
  have ha : ContDiff ℝ ∞ (fun q : (W × ℝ) × X => a q.1.1 q.2) := by
    simpa only [Function.comp_def, e, hR₀, ContinuousLinearMap.id_apply] using
      hG.comp he
  exact (hR.comp ht).clm_apply ha

private theorem orbit_homeomorphisms
    {V X : Type u} [NormedAddCommGroup V] [NormedAddCommGroup X]
    (G J₁ : V → X → X)
    (hG : Continuous (fun q : V × X => G q.1 q.2))
    (hJ : Continuous (fun q : V × X => J₁ q.1 q.2))
    (hGJ : ∀ p z, G (-p) (J₁ p z) = z)
    (hJG : ∀ p z, J₁ (-p) (G p z) = z) :
    ∀ p, ∃ F : X ≃ₜ X, (∀ z, F z = G p z) ∧ (∀ z, F.symm z = J₁ (-p) z) := by
  intro p
  have hGc : Continuous (G p) :=
    hG.comp (show Continuous (fun z : X => (p, z)) from
      continuous_const.prodMk continuous_id)
  have hJc : Continuous (J₁ (-p)) :=
    hJ.comp (show Continuous (fun z : X => (-p, z)) from
      continuous_const.prodMk continuous_id)
  let F : X ≃ₜ X :=
    { toFun := G p
      invFun := J₁ (-p)
      left_inv := hJG p
      right_inv := by
        intro z
        simpa only [neg_neg] using hGJ (-p) z
      continuous_toFun := hGc
      continuous_invFun := hJc }
  exact ⟨F, fun _ => rfl, fun _ => rfl⟩

theorem affine_exponential_gauges_and_reverse_ordered_rotations_undo_one_another :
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
    (∀ r s z, R (r + s) z = R r (R s z)) →
    let J₁ := fun (p : W × ℝ) (z : X) => R p.2 (a p.1 z);
    (∀ z, G 0 z = z) ∧ (∀ z, J₁ 0 z = z) ∧
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => G q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => J₁ q.1 q.2) ∧
    (∀ ξ z, a (-ξ) (a ξ z) = z) ∧
    (∀ p z, G (-p) (J₁ p z) = z) ∧
    (∀ p z, J₁ (-p) (G p z) = z) ∧
    (∀ p, ∃ F : X ≃ₜ X, (∀ z, F z = G p z) ∧ (∀ z, F.symm z = J₁ (-p) z)) := by
  intro W X _ _ _ _ _ d B P J H hH R a G _j hadd J₁
  have horbit :=
    the_physical_affine_exponential_and_double_angle_have_one_orbit_derivative
      W X d B P J H hH
  have hG₀ : ∀ z, G 0 z = z := horbit.1
  have hG : ContDiff ℝ ∞ (fun q : (W × ℝ) × X => G q.1 q.2) := horbit.2.1
  have hR₀ : R 0 = ContinuousLinearMap.id ℝ X := by simp [R]
  have hR : ContDiff ℝ ∞ R := by
    have hangle : ContDiff ℝ ∞ (fun r : ℝ => 2 * r) := contDiff_const.mul contDiff_id
    exact (contDiff_const.add ((hangle.cos.sub contDiff_const).smul contDiff_const)).add
      (hangle.sin.smul contDiff_const)
  have hRI : ∀ r z, R (-r) (R r z) = z := by
    intro r z
    rw [← hadd, neg_add_cancel, hR₀, ContinuousLinearMap.id_apply]
  have hzH : ∀ ξ y, (H ξ y).2 = 0 :=
    fun ξ y => congrArg Prod.snd (hH ξ y)
  have haI : ∀ ξ z, a (-ξ) (a ξ z) = z :=
    affine_exponential_inverse H hzH
  have hJ₀ : ∀ z, J₁ 0 z = z := by
    intro z
    change R 0 (a 0 z) = z
    have hz : a 0 (R 0 z) = z := hG₀ z
    rw [hR₀] at hz ⊢
    exact hz
  have hJ : ContDiff ℝ ∞ (fun q : (W × ℝ) × X => J₁ q.1 q.2) :=
    reverse_order_smooth R a hR hR₀ hG
  have hGJ : ∀ p z, G (-p) (J₁ p z) = z := by
    intro p z
    change a (-p.1) (R (-p.2) (R p.2 (a p.1 z))) = z
    rw [hRI, haI]
  have hJG : ∀ p z, J₁ (-p) (G p z) = z := by
    intro p z
    change R (-p.2) (a (-p.1) (a p.1 (R p.2 z))) = z
    rw [haI, hRI]
  refine ⟨hG₀, hJ₀, hG, hJ, haI, hGJ, hJG, ?_⟩
  exact orbit_homeomorphisms G J₁ hG.continuous hJ.continuous hGJ hJG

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
    (∀ r s z, R (r + s) z = R r (R s z)) →
    let J₁ := fun (p : W × ℝ) (z : X) => R p.2 (a p.1 z);
    (∀ z, G 0 z = z) ∧ (∀ z, J₁ 0 z = z) ∧
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => G q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => J₁ q.1 q.2) ∧
    (∀ ξ z, a (-ξ) (a ξ z) = z) ∧
    (∀ p z, G (-p) (J₁ p z) = z) ∧
    (∀ p z, J₁ (-p) (G p z) = z) ∧
    (∀ p, ∃ F : X ≃ₜ X, (∀ z, F z = G p z) ∧ (∀ z, F.symm z = J₁ (-p) z)) := affine_exponential_gauges_and_reverse_ordered_rotations_undo_one_another.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAffineExponentialGaugesAndReverseOrderedRotationsUndoOneAnother
