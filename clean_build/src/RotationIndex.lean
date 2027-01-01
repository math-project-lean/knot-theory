import GraphBounds
import CompactDomination

/-! The low-order excision criterion. No global Sobolev action of the
rotation, inverse multiplier, or one-order gain of its defect is an input.
Only the L² core estimates and one compact local restriction are used. -/
noncomputable section
namespace Knot036.Excision
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 490000
set_option linter.unusedSectionVars false
open ContinuousLinearMap
variable {X Y X' Y' H H' Z ι κ : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup X'] [InnerProductSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y'] [CompleteSpace Y']
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup H'] [NormedSpace ℝ H']
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem rotation_index
    (J : X →L[ℝ] H) (D : X →L[ℝ] Y)
    (I : X' →L[ℝ] H') (E : X' →L[ℝ] Y')
    (hD : D.IsFredholm)
    (a : ι → X) (b : ι → X') (ha : DenseRange a) (hb : DenseRange b)
    (hlin : ∀ i j : ι, ∀ r : ℝ, ∃ k, a k = a i + r • a j ∧ b k = b i + r • b j)
    (hg : ∀ i, ‖a i‖ ≤ ‖J (a i)‖ + ‖D (a i)‖)
    (hg' : ∀ i, ‖b i‖ ≤ ‖I (b i)‖ + ‖E (b i)‖)
    {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hv : ∀ i, ‖I (b i)‖ ≤ c * ‖J (a i)‖)
    (hv' : ∀ i, ‖J (a i)‖ ≤ c' * ‖I (b i)‖)
    (p : κ → Y) (q : κ → Y') (hp : DenseRange p) (hq : DenseRange q)
    (ht : ∀ i j : κ, ∀ r : ℝ, ∃ k, p k = p i + r • p j ∧ q k = q i + r • q j)
    {B B' : ℝ} (hf : ∀ j, ‖q j‖ ≤ B * ‖p j‖) (hf' : ∀ j, ‖p j‖ ≤ B' * ‖q j‖)
    (L : X →L[ℝ] Z) (hl : IsCompactOperator L)
    {m m' : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (hlocal : ∀ i, ‖L (a i)‖ ≤ m' * ‖J (a i)‖)
    (hd : ∀ i, ∃ j, D (a i) = p j ∧ ‖E (b i) - q j‖ ≤ m * ‖L (a i)‖) :
    E.IsFredholm ∧ E.index = D.index := by
  obtain ⟨V,hV⟩ := core_bilateral p q hp hq ht B B' hf hf'
  have hdef (i : ι) : ‖E (b i) - V (D (a i))‖ ≤ m * ‖L (a i)‖ := by
    obtain ⟨j,hj,hdef⟩ := hd i
    rw [hj,hV]
    exact hdef
  have hvd (i : ι) : ‖E (b i) - V (D (a i))‖ ≤ (m * m') * ‖J (a i)‖ := by
    rw [mul_assoc]
    exact (hdef i).trans (mul_le_mul_of_nonneg_left (hlocal i) hm)
  obtain ⟨U,hU⟩ := graph_equivalence J D I E V a b ha hb hlin hg hg'
    hc hc' (mul_nonneg hm hm') hv hv' hvd
  apply index_excision_equiv D E hD U V
  refine compact_on_core _ L hl a ha m ?_
  intro i
  change ‖E (U (a i)) - V (D (a i))‖ ≤ _
  rw [hU]
  exact hdef i

/-- For isometric rotations of values the five norm constants reduce
to one free constant, the bound on derivatives of the cutoffs. -/
theorem rotation_isometric
    (J : X →L[ℝ] H) (D : X →L[ℝ] Y)
    (I : X' →L[ℝ] H') (E : X' →L[ℝ] Y')
    (hD : D.IsFredholm)
    (a : ι → X) (b : ι → X') (ha : DenseRange a) (hb : DenseRange b)
    (hlin : ∀ i j : ι, ∀ r : ℝ, ∃ k, a k = a i + r • a j ∧ b k = b i + r • b j)
    (hg : ∀ i, ‖a i‖ ≤ ‖J (a i)‖ + ‖D (a i)‖)
    (hg' : ∀ i, ‖b i‖ ≤ ‖I (b i)‖ + ‖E (b i)‖)
    (hv : ∀ i, ‖I (b i)‖ = ‖J (a i)‖)
    (p : κ → Y) (q : κ → Y') (hp : DenseRange p) (hq : DenseRange q)
    (ht : ∀ i j : κ, ∀ r : ℝ, ∃ k, p k = p i + r • p j ∧ q k = q i + r • q j)
    (hf : ∀ j, ‖q j‖ = ‖p j‖)
    (L : X →L[ℝ] Z) (hl : IsCompactOperator L)
    {m : ℝ} (hm : 0 ≤ m) (hlocal : ∀ i, ‖L (a i)‖ ≤ ‖J (a i)‖)
    (hd : ∀ i, ∃ j, D (a i) = p j ∧ ‖E (b i) - q j‖ ≤ m * ‖L (a i)‖) :
    E.IsFredholm ∧ E.index = D.index := by
  refine rotation_index J D I E hD a b ha hb hlin hg hg' zero_le_one zero_le_one
    ?_ ?_ p q hp hq ht (B := 1) (B' := 1) ?_ ?_ L hl hm zero_le_one ?_ hd
  · intro i; rw [hv,one_mul]
  · intro i; rw [hv,one_mul]
  · intro j; rw [hf,one_mul]
  · intro j; rw [hf,one_mul]
  · intro i; rw [one_mul]; exact hlocal i

#print axioms rotation_index
#print axioms rotation_isometric
end Knot036.Excision
end
