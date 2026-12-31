import Pro002V004.OriginalActualBodyHigherAssembly

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedFlatConjugation
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Elementwise Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

open private positive_flat_is_original from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedFlatConjugation
open private fiber_flip_inner negative_symbol_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFiberFlipFixesTheActualAdjointSignAndEveryLowerRow

/- The flat formula for the negative orientation uses the ordinary
principal coefficient on its right. Identify it with the positive signed
principal before changing signs. -/
private theorem reverse_flat_sign (s : ℝ) (hs : s = 1 ∨ s = -1) (j : Fin 4) :
    spatialFiberFlip.comp ((signedPrincipal 1 s j).adjoint.comp spatialFiberFlip) =
      signedPrincipal 1 (-s) j := by
  apply ContinuousLinearMap.ext
  intro w
  change spatialFiberFlip ((signedPrincipal 1 s j).adjoint (spatialFiberFlip w)) =
    signedPrincipal 1 (-s) j w
  rcases hs with h | h
  · subst s
    rw [positive_flat_is_original,
      same_negative_orientation_flat_symbol_is_the_original_adjoint_symbol]
  · subst s
    rw [neg_neg, positive_flat_is_original, negative_symbol_adjoint,
      same_spatial_fiber_flip_is_an_involution,
      same_spatial_fiber_flip_is_an_involution]

/- Pairing against the flipped unknown cancels the outer flip. The
remaining flip belongs on the test vector, before the adjoint acts. -/
private theorem pair_flipped_adjoint (T : End) (w v : C) :
    ⟪spatialFiberFlip.comp (T.adjoint.comp spatialFiberFlip) w,
      spatialFiberFlip v⟫_ℝ =
    ⟪spatialFiberFlip w, T v⟫_ℝ := by
  change ⟪spatialFiberFlip (T.adjoint (spatialFiberFlip w)), spatialFiberFlip v⟫_ℝ =
    ⟪spatialFiberFlip w, T v⟫_ℝ
  rw [fiber_flip_inner, same_spatial_fiber_flip_is_an_involution,
    ContinuousLinearMap.adjoint_inner_left]

private theorem smooth_conjugated_adjoint (W : Set V)
    (T : V → End) (hT : ContDiffOn ℝ ∞ T W) :
    ContDiffOn ℝ ∞ (fun x =>
      spatialFiberFlip.comp ((T x).adjoint.comp spatialFiberFlip)) W := by
  let L : End →L[ℝ] End := ContinuousLinearMap.adjoint.toContinuousLinearMap
  have hstar : ContDiffOn ℝ ∞ (fun x => (T x).adjoint) W :=
    L.contDiff.comp_contDiffOn hT
  have hR : ContDiffOn ℝ ∞ (fun _ : V => spatialFiberFlip) W :=
    contDiffOn_const
  exact hR.clm_comp (hstar.clm_comp hR)

private theorem smooth_divergence (W : Set V) (hW : IsOpen W)
    (P : V → Fin 4 → End) (b : Fin 4 → V)
    (hP : ∀ j, ContDiffOn ℝ ∞ (fun y => P y j) W) :
    ContDiffOn ℝ ∞
      (fun x => ∑ j, fderiv ℝ (fun y => P y j) x (b j)) W := by
  apply ContDiffOn.sum
  intro j _
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (fun y => P y j)) W :=
    (hP j).fderiv_of_isOpen hW (by simp)
  exact hd.clm_apply contDiffOn_const

/- Only the test field is differentiated in this product rule. The
derivative of the operator itself is evaluated at the undifferentiated
test field, in the same direction as the principal term. -/
private theorem derivative_of_test_row (T : V → End) (ψ : V → C)
    (x e : V) (hT : DifferentiableAt ℝ T x) (hψ : DifferentiableAt ℝ ψ x) :
    fderiv ℝ (fun y => T y (ψ y)) x e =
      T x (fderiv ℝ ψ x e) + fderiv ℝ T x e (ψ x) := by
  rw [fderiv_clm_apply hT hψ]
  rfl

private theorem sum_of_test_derivatives (W : Set V) (hW : IsOpen W)
    (P : V → Fin 4 → End) (b : Fin 4 → V)
    (hP : ∀ j, ContDiffOn ℝ ∞ (fun y => P y j) W)
    (ψ : V → C) (x : V) (hx : x ∈ W) (hψ : DifferentiableAt ℝ ψ x) :
    (∑ j, fderiv ℝ (fun y => P y j (ψ y)) x (b j)) =
      (∑ j, P x j (fderiv ℝ ψ x (b j))) +
      (∑ j, fderiv ℝ (fun y => P y j) x (b j)) (ψ x) := by
  rw [_root_.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hd : DifferentiableAt ℝ (fun y => P y j) x :=
    ((hP j).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  exact derivative_of_test_row (fun y => P y j) ψ x (b j) hd hψ

/- Move the entire zero-order term onto the unknown at once. The
derivative of P already occurred in the preceding product rule. -/
private theorem test_side_pairing (W : Set V) (hW : IsOpen W)
    (P : V → Fin 4 → End) (b : Fin 4 → V)
    (hP : ∀ j, ContDiffOn ℝ ∞ (fun y => P y j) W)
    (ψ : V → C) (x : V) (hx : x ∈ W) (hψ : DifferentiableAt ℝ ψ x)
    (D : End) (v : C) :
    ⟪(∑ j, P x j (fderiv ℝ ψ x (b j))) +
      ((∑ j, fderiv ℝ (fun y => P y j) x (b j)) -
        spatialFiberFlip.comp (D.adjoint.comp spatialFiberFlip)) (ψ x),
      spatialFiberFlip v⟫_ℝ =
    (∑ j, ⟪fderiv ℝ (fun y => P y j (ψ y)) x (b j), spatialFiberFlip v⟫_ℝ) -
      ⟪spatialFiberFlip (ψ x), D v⟫_ℝ := by
  rw [_root_.sub_apply, ← add_sub_assoc,
    ← sum_of_test_derivatives W hW P b hP ψ x hx hψ,
    inner_sub_left, sum_inner, pair_flipped_adjoint]

/- Use an arbitrary tuple of vectors for the unknown's first derivatives.
This is the algebraic part of the argument and requires no regularity of
the function from which those vectors are taken. -/
private theorem principal_pairing (A P : Fin 4 → End)
    (hP : ∀ j, P j = spatialFiberFlip.comp ((A j).adjoint.comp spatialFiberFlip))
    (w : C) (d : Fin 4 → C) :
    (∑ j, ⟪P j w, spatialFiberFlip (d j)⟫_ℝ) =
      ⟪spatialFiberFlip w, ∑ j, A j (d j)⟫_ℝ := by
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hP j, pair_flipped_adjoint]

private theorem equation_pairing (A P : Fin 4 → End)
    (hP : ∀ j, P j = spatialFiberFlip.comp ((A j).adjoint.comp spatialFiberFlip))
    (D : End) (v w f : C) (d : Fin 4 → C)
    (heq : (∑ j, A j (d j)) + D v = f) :
    ⟪w, -(spatialFiberFlip f)⟫_ℝ =
      -((∑ j, ⟪P j w, spatialFiberFlip (d j)⟫_ℝ) +
        ⟪spatialFiberFlip w, D v⟫_ℝ) := by
  rw [inner_neg_right, ← fiber_flip_inner, ← heq, inner_add_right,
    principal_pairing A P hP w d]

private theorem pointwise_test_identity
    (W : Set V) (hW : IsOpen W) (b : Fin 4 → V)
    (A P : V → Fin 4 → End) (D : V → End) (F : V → C)
    (hflip : ∀ x j,
      P x j = spatialFiberFlip.comp ((A x j).adjoint.comp spatialFiberFlip))
    (hP : ∀ j, ContDiffOn ℝ ∞ (fun y => P y j) W)
    (u ψ : V → C) (x : V) (hx : x ∈ W) (hψ : DifferentiableAt ℝ ψ x)
    (heq : (∑ j, A x j (fderiv ℝ u x (b j))) + D x (u x) = F x) :
    ⟪(∑ j, P x j (fderiv ℝ ψ x (b j))) +
      ((∑ j, fderiv ℝ (fun y => P y j) x (b j)) -
        spatialFiberFlip.comp ((D x).adjoint.comp spatialFiberFlip)) (ψ x),
      spatialFiberFlip (u x)⟫_ℝ - ⟪ψ x, -(spatialFiberFlip (F x))⟫_ℝ =
    ∑ j, (⟪fderiv ℝ (fun y => P y j (ψ y)) x (b j), spatialFiberFlip (u x)⟫_ℝ +
      ⟪P x j (ψ x), spatialFiberFlip (fderiv ℝ u x (b j))⟫_ℝ) := by
  have htest := test_side_pairing W hW P b hP ψ x hx hψ (D x) (u x)
  have hsource := equation_pairing (A x) (P x) (hflip x) (D x)
    (u x) (ψ x) (F x) (fun j => fderiv ℝ u x (b j)) heq
  rw [htest, hsource, Finset.sum_add_distrib]
  abel

/-- The same involution converts either frozen orientation to its opposite.
The derivative of each conjugated row is included in the lower coefficient,
and the sign of the transformed source is fixed by the pointwise identity. -/
theorem one_fiber_flip_fixes_the_actual_adjoint_sign_and_every_lower_row :
    ∀ (s : ℝ) (_hs : s = 1 ∨ s = -1) (W : Set V) (_hW : IsOpen W) (_hz : (0 : V) ∈ W)
    (A : V → Fin 4 → End) (D : V → End) (F : V → C),
    (∀ j, A 0 j = signedPrincipal 1 s j) →
    (∀ j, ContDiffOn ℝ ∞ (fun x => A x j) W) →
    ContDiffOn ℝ ∞ D W → ContDiffOn ℝ ∞ F W →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let P := fun x j => spatialFiberFlip.comp ((A x j).adjoint.comp spatialFiberFlip)
    let Q := fun x => (∑ j, fderiv ℝ (fun y => P y j) x (b j)) -
      spatialFiberFlip.comp ((D x).adjoint.comp spatialFiberFlip)
    let H := fun x => -(spatialFiberFlip (F x))
    (∀ j, P 0 j = signedPrincipal 1 (-s) j) ∧
    (∀ j, ContDiffOn ℝ ∞ (fun x => P x j) W) ∧
    ContDiffOn ℝ ∞ Q W ∧ ContDiffOn ℝ ∞ H W ∧
    ∀ (u ψ : V → C) (x : V), x ∈ W → DifferentiableAt ℝ ψ x →
      (∑ j, A x j (fderiv ℝ u x (b j))) + D x (u x) = F x →
      (⟪(∑ j, P x j (fderiv ℝ ψ x (b j))) + Q x (ψ x), spatialFiberFlip (u x)⟫_ℝ -
        ⟪ψ x, H x⟫_ℝ) =
      ∑ j, (⟪fderiv ℝ (fun y => P y j (ψ y)) x (b j), spatialFiberFlip (u x)⟫_ℝ +
        ⟪P x j (ψ x), spatialFiberFlip (fderiv ℝ u x (b j))⟫_ℝ) := by
  intro s hs W hW _hz A D F hA₀ hA hD hF
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let P := fun x j => spatialFiberFlip.comp ((A x j).adjoint.comp spatialFiberFlip)
  let Q := fun x => (∑ j, fderiv ℝ (fun y => P y j) x (b j)) -
    spatialFiberFlip.comp ((D x).adjoint.comp spatialFiberFlip)
  let H := fun x => -(spatialFiberFlip (F x))
  have hP₀ (j : Fin 4) : P 0 j = signedPrincipal 1 (-s) j := by
    dsimp only [P]
    rw [hA₀ j]
    exact reverse_flat_sign s hs j
  have hP (j : Fin 4) : ContDiffOn ℝ ∞ (fun x => P x j) W :=
    smooth_conjugated_adjoint W (fun x => A x j) (hA j)
  have hQ : ContDiffOn ℝ ∞ Q W :=
    (smooth_divergence W hW P b hP).sub (smooth_conjugated_adjoint W D hD)
  have hH : ContDiffOn ℝ ∞ H W :=
    (spatialFiberFlip.contDiff.comp_contDiffOn hF).neg
  refine ⟨hP₀, hP, hQ, hH, ?_⟩
  intro u ψ x hx hψ heq
  exact pointwise_test_identity W hW b A P D F (fun _ _ => rfl) hP u ψ x hx hψ heq

private theorem checkedExpected :
  ∀ (s : ℝ) (_hs : s = 1 ∨ s = -1) (W : Set V) (_hW : IsOpen W) (_hz : (0 : V) ∈ W)
    (A : V → Fin 4 → End) (D : V → End) (F : V → C),
    (∀ j, A 0 j = signedPrincipal 1 s j) →
    (∀ j, ContDiffOn ℝ ∞ (fun x => A x j) W) →
    ContDiffOn ℝ ∞ D W → ContDiffOn ℝ ∞ F W →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let P := fun x j => spatialFiberFlip.comp ((A x j).adjoint.comp spatialFiberFlip)
    let Q := fun x => (∑ j, fderiv ℝ (fun y => P y j) x (b j)) -
      spatialFiberFlip.comp ((D x).adjoint.comp spatialFiberFlip)
    let H := fun x => -(spatialFiberFlip (F x))
    (∀ j, P 0 j = signedPrincipal 1 (-s) j) ∧
    (∀ j, ContDiffOn ℝ ∞ (fun x => P x j) W) ∧
    ContDiffOn ℝ ∞ Q W ∧ ContDiffOn ℝ ∞ H W ∧
    ∀ (u ψ : V → C) (x : V), x ∈ W → DifferentiableAt ℝ ψ x →
      (∑ j, A x j (fderiv ℝ u x (b j))) + D x (u x) = F x →
      (⟪(∑ j, P x j (fderiv ℝ ψ x (b j))) + Q x (ψ x), spatialFiberFlip (u x)⟫_ℝ -
        ⟪ψ x, H x⟫_ℝ) =
      ∑ j, (⟪fderiv ℝ (fun y => P y j (ψ y)) x (b j), spatialFiberFlip (u x)⟫_ℝ +
        ⟪P x j (ψ x), spatialFiberFlip (fderiv ℝ u x (b j))⟫_ℝ) := one_fiber_flip_fixes_the_actual_adjoint_sign_and_every_lower_row

end KnotHolonomy.ProofExecution20261113.OriginalOneFiberFlipFixesTheActualAdjointSignAndEveryLowerRow
