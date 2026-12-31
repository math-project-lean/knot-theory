import KnotHolonomy.ProofExecution20261113.OriginalAffineAnchorSequence

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.ProofExecution20261113.OriginalAffineAnchorSequence

namespace KnotHolonomy.ProofExecution20261113.OriginalOneExponentialPreservesTheReadRelationAndBothCauchyLevels

universe u v w z yu

theorem one_exponential_preserves_the_read_relation_and_both_cauchy_levels :
    ∀ {E : Type u} {F : Type v} {Z : Type w} {X : Type z} {Y : Type yu}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : Z →L[ℝ] X) (ι : E →L[ℝ] F)
    (K : Z →L[ℝ] E →L[ℝ] E) (K₀ : Z →L[ℝ] F →L[ℝ] F)
    (d : Z →L[ℝ] E) (G : E →L[ℝ] Z)
    (P : E →L[ℝ] E) (Γ : E →L[ℝ] Y)
    (H : Z →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z p, H z p = (K z p.1 - p.2 • d z, 0)) →
    (∀ z v, ι (K z v) = K₀ z (ι v)) →
    (∀ w, Γ (P (d (G w))) = Γ (P w)) →
    ∀ (Cg Cd Ck Cl : ℝ), 0 < Cg → 0 < Cd → 0 < Ck → 0 < Cl →
    (∀ v, ‖j (G v)‖ ≤ Cg * ‖ι v‖) →
    (∀ u, ‖ι (d u)‖ ≤ Cd * ‖j u‖) →
    (∀ u, ‖K u‖ ≤ Ck * ‖j u‖) → (∀ u, ‖K₀ u‖ ≤ Cl * ‖j u‖) →
    ∀ (Y' : Type) (read : E → Y') (R : Y' → Y' → Prop),
    (∀ z x, R (read x) (read (NormedSpace.exp (H z) (x,1)).1)) →
    ∀ (a : ℕ → E),
    (CauchySeq fun n => ι (a n)) →
    ∃ (N : ℕ) (u : ℕ → Z) (r : ℕ → E),
      (∀ n, R (read (a (n+N))) (read (r n))) ∧
      (∀ n, r n = (NormedSpace.exp (H (u n)) (a (n+N),1)).1) ∧
      (∀ n, Γ (P (r n)) = Γ (P (a N + K (u n) (a N)))) ∧
      CauchySeq (fun n => j (u n)) ∧ CauchySeq (fun n => ι (r n)) ∧
      CauchySeq (fun n => Γ (P (r n))) := by
  intro E F Z X Y _ _ _ _ _ _ _ _ _ _ _ _ _ j ι K K₀ d G P Γ H hH hK hΓ
    Cg Cd Ck Cl _ _ _ _ hg hd₀ hk hk₀ Y' read R hReal a ha
  let B := max (max Cg Cd) (max Ck Cl)
  let A := max (max 1 (max ‖G‖ ‖d‖)) B
  have hA : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hbound : max ‖G‖ ‖d‖ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hG := (le_max_left _ _).trans hbound
  have hd := (le_max_right _ _).trans hbound
  have hB : B ≤ A := le_max_right _ _
  have hgd : max Cg Cd ≤ A := (le_max_left _ _).trans hB
  have hkl : max Ck Cl ≤ A := (le_max_right _ _).trans hB
  have hg' := (le_max_left _ _).trans hgd
  have hd' := (le_max_right _ _).trans hgd
  have hk' := (le_max_left _ _).trans hkl
  have hl' := (le_max_right _ _).trans hkl
  obtain ⟨N,u,r,he,hrow,hj,hi,hc⟩ :=
    affine_anchor_sequence j ι K K₀ d G P Γ H hH hK hΓ A hA hG hd
      (fun v => (hg v).trans (mul_le_mul_of_nonneg_right hg' (norm_nonneg _)))
      (fun z => (hd₀ z).trans (mul_le_mul_of_nonneg_right hd' (norm_nonneg _)))
      (fun z => (hk z).trans (mul_le_mul_of_nonneg_right hk' (norm_nonneg _)))
      (fun z => (hk₀ z).trans (mul_le_mul_of_nonneg_right hl' (norm_nonneg _)))
      a ha
  refine ⟨N,u,r,?_,he,hrow,hj,hi,hc⟩
  intro n
  rw [he n]
  exact hReal (u n) (a (n+N))

private theorem checkedExpected :
  ∀ {E : Type u} {F : Type v} {Z : Type w} {X : Type z} {Y : Type yu}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : Z →L[ℝ] X) (ι : E →L[ℝ] F)
    (K : Z →L[ℝ] E →L[ℝ] E) (K₀ : Z →L[ℝ] F →L[ℝ] F)
    (d : Z →L[ℝ] E) (G : E →L[ℝ] Z)
    (P : E →L[ℝ] E) (Γ : E →L[ℝ] Y)
    (H : Z →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z p, H z p = (K z p.1 - p.2 • d z, 0)) →
    (∀ z v, ι (K z v) = K₀ z (ι v)) →
    (∀ w, Γ (P (d (G w))) = Γ (P w)) →
    ∀ (Cg Cd Ck Cl : ℝ), 0 < Cg → 0 < Cd → 0 < Ck → 0 < Cl →
    (∀ v, ‖j (G v)‖ ≤ Cg * ‖ι v‖) →
    (∀ u, ‖ι (d u)‖ ≤ Cd * ‖j u‖) →
    (∀ u, ‖K u‖ ≤ Ck * ‖j u‖) → (∀ u, ‖K₀ u‖ ≤ Cl * ‖j u‖) →
    ∀ (Y' : Type) (read : E → Y') (R : Y' → Y' → Prop),
    (∀ z x, R (read x) (read (NormedSpace.exp (H z) (x,1)).1)) →
    ∀ (a : ℕ → E),
    (CauchySeq fun n => ι (a n)) →
    ∃ (N : ℕ) (u : ℕ → Z) (r : ℕ → E),
      (∀ n, R (read (a (n+N))) (read (r n))) ∧
      (∀ n, r n = (NormedSpace.exp (H (u n)) (a (n+N),1)).1) ∧
      (∀ n, Γ (P (r n)) = Γ (P (a N + K (u n) (a N)))) ∧
      CauchySeq (fun n => j (u n)) ∧ CauchySeq (fun n => ι (r n)) ∧
      CauchySeq (fun n => Γ (P (r n))) := one_exponential_preserves_the_read_relation_and_both_cauchy_levels.{u,v,w,z,yu}

end KnotHolonomy.ProofExecution20261113.OriginalOneExponentialPreservesTheReadRelationAndBothCauchyLevels
