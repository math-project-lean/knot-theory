import KnotHolonomy.Dots.Development.RepresentationDeformation.ParabolicNormalization
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthRepresentationFamily

/-! Literal C-presentation relator equations for genuine adjoint cocycles at birth.
The generator assignments are evaluated by the existing semidirect word map.
No cohomology dimension, Hodge theorem, or target peripheral bridge is assumed. -/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Handoff20261011.BirthPresentationCocycleRelation
attribute [local instance] LieRing.ofAssociativeRing

private theorem adjoint_cancel (U : SU2) (X : su2) :
    adjointLinear U (adjointLinear U⁻¹ X) = X := by
  change (adjointLinear U * adjointLinear U⁻¹) X = X
  rw [← adjointLinear_mul, mul_inv_cancel, adjointLinear_one]
  rfl

private theorem word_pow_of_image_one {α : Type} {rels : Set (FreeGroup α)}
    (ρ : PresentedGroup rels →* SU2) (v : α → su2) (w : FreeGroup α)
    (hw : ρ (PresentedGroup.mk rels w) = 1) (n : ℕ) :
    linearizedWord ρ v (w ^ n) = n • linearizedWord ρ v w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, linearizedWord_mul, ih]
    have hp : ρ (PresentedGroup.mk rels (w ^ n)) = 1 := by
      simp only [map_pow, hw, one_pow]
    rw [hp, adjointLinear_one]
    change n • linearizedWord ρ v w + linearizedWord ρ v w = _
    simp only [succ_nsmul]

/-- The literal free C-word maps to one when both generators map to U. -/
theorem equalGenerator_word_image (m : ℕ) (ρ : CPresentation.Presented m →* SU2)
    (U : SU2) (ha : ρ (CPresentation.meridian m) = U)
    (hb : ρ (CPresentation.secondGenerator m) = U) :
    ρ (CPresentation.presentedWord m) = 1 := by
  change ρ (PresentedGroup.mk _ (CPresentation.word m)) = 1
  have ha' : ρ (PresentedGroup.mk _ (FreeGroup.of CPresentation.Generator.a)) = U := ha
  have hb' : ρ (PresentedGroup.mk _ (FreeGroup.of CPresentation.Generator.b)) = U := hb
  simp only [CPresentation.word, map_mul, map_pow, map_inv, ha', hb',
    mul_inv_cancel, inv_mul_cancel, one_pow, one_mul]

/-- Literal semidirect word velocity, for every generator assignment. -/
theorem equalGenerator_linearizedWord (m : ℕ) (ρ : CPresentation.Presented m →* SU2)
    (U : SU2) (ha : ρ (CPresentation.meridian m) = U)
    (hb : ρ (CPresentation.secondGenerator m) = U) (v : CPresentation.Generator → su2) :
    linearizedWord ρ v (CPresentation.word m) =
      m • ((v .a - v .b) - adjointLinear U⁻¹ (v .a - v .b)) := by
  let a : FreeGroup CPresentation.Generator := FreeGroup.of .a
  let b : FreeGroup CPresentation.Generator := FreeGroup.of .b
  have ha' : ρ (PresentedGroup.mk _ a) = U := ha
  have hb' : ρ (PresentedGroup.mk _ b) = U := hb
  have hp : ρ (PresentedGroup.mk _ (a * b⁻¹)) = 1 := by
    simp only [map_mul, map_inv, ha', hb', mul_inv_cancel]
  have hq : ρ (PresentedGroup.mk _ (a⁻¹ * b)) = 1 := by
    simp only [map_mul, map_inv, ha', hb', inv_mul_cancel]
  have hpa : linearizedWord ρ v (a * b⁻¹) = v .a - v .b := by
    rw [linearizedWord_mul, linearizedWord_inv, ha', map_inv, hb', map_neg, adjoint_cancel]
    simp only [a, b, linearizedWord_of, sub_eq_add_neg]
  have hqa : linearizedWord ρ v (a⁻¹ * b) = -adjointLinear U⁻¹ (v .a - v .b) := by
    simp only [linearizedWord_mul, linearizedWord_inv, map_inv, ha',
      a, b, linearizedWord_of, map_sub]
    abel
  change linearizedWord ρ v ((a * b⁻¹)^m * (a⁻¹ * b)^m) = _
  rw [linearizedWord_mul, word_pow_of_image_one ρ v _ hp,
    word_pow_of_image_one ρ v _ hq]
  have hpow : ρ (PresentedGroup.mk _ ((a * b⁻¹)^m)) = 1 := by
    simp only [map_pow, hp, one_pow]
  rw [hpow, adjointLinear_one, hpa, hqa]
  change m • (v .a - v .b) + m • (-adjointLinear U⁻¹ (v .a - v .b)) = _
  rw [← nsmul_add]
  rfl

def adjointDefectOperator (U : SU2) : su2 →ₗ[ℝ] su2 :=
  (adjointLinear U - LinearMap.id) * (LinearMap.id - adjointLinear U⁻¹)

/-- The actual birth relator operator on the generator difference. Natural
scalar multiplication records the two occurrences of m in the frozen word. -/
def birthRelationOperator (m : ℕ) (U : SU2) : su2 →ₗ[ℝ] su2 :=
  LinearMap.id + (m * m) •
    adjointDefectOperator U

/-- Exact evaluation of the literal relatorLinearMap, not an imposed equation. -/
theorem equalGenerator_relatorLinearMap (m : ℕ) (ρ : CPresentation.Presented m →* SU2)
    (U : SU2) (ha : ρ (CPresentation.meridian m) = U)
    (hb : ρ (CPresentation.secondGenerator m) = U) (v : CPresentation.Generator → su2) :
    relatorLinearMap ρ (CPresentation.relator m) v =
      birthRelationOperator m U (v .a - v .b) := by
  let w := (CPresentation.word m)^m
  have hw : ρ (PresentedGroup.mk _ w) = 1 := by
    change ρ (PresentedGroup.mk _ ((CPresentation.word m)^m)) = 1
    have hword : ρ (PresentedGroup.mk _ (CPresentation.word m)) = 1 :=
      equalGenerator_word_image m ρ U ha hb
    simp only [map_pow, hword, one_pow]
  have hvel : linearizedWord ρ v w =
      (m * m) • ((v .a - v .b) - adjointLinear U⁻¹ (v .a - v .b)) := by
    rw [word_pow_of_image_one ρ v _ (equalGenerator_word_image m ρ U ha hb) m,
      equalGenerator_linearizedWord m ρ U ha hb, ← mul_nsmul]
  have ha' : ρ (PresentedGroup.mk _ (FreeGroup.of CPresentation.Generator.a)) = U := ha
  have hb' : ρ (PresentedGroup.mk _ (FreeGroup.of CPresentation.Generator.b)) = U := hb
  change linearizedWord ρ v ((FreeGroup.of .a * w) * (w * FreeGroup.of .b)⁻¹) = _
  rw [linearizedWord_mul, linearizedWord_inv, linearizedWord_mul, linearizedWord_mul]
  simp only [map_mul, map_inv, ha', hb', hw, mul_one, one_mul,
    linearizedWord_of, adjointLinear_one]
  rw [map_neg, adjoint_cancel, hvel]
  change v .a + adjointLinear U ((m * m) •
      ((v .a - v .b) - adjointLinear U⁻¹ (v .a - v .b))) -
      ((m * m) • ((v .a - v .b) - adjointLinear U⁻¹ (v .a - v .b)) + v .b) =
    (v .a - v .b) + (m * m) •
      (adjointLinear U ((v .a - v .b) - adjointLinear U⁻¹ (v .a - v .b)) -
        ((v .a - v .b) - adjointLinear U⁻¹ (v .a - v .b)))
  rw [map_nsmul]
  simp only [nsmul_sub]
  abel
/-- Every genuine Mathlib adjoint cocycle satisfies the computed equation. -/
theorem equalGenerator_cocycle_relation (m : ℕ) (ρ : CPresentation.Presented m →* SU2)
    (U : SU2) (ha : ρ (CPresentation.meridian m) = U)
    (hb : ρ (CPresentation.secondGenerator m) = U)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) :
    birthRelationOperator m U (τ (CPresentation.meridian m) -
      τ (CPresentation.secondGenerator m)) = 0 := by
  have hz := (restrictCocycle ρ τ).property (CPresentation.relator m)
    (by simp only [CPresentation.relations, Set.mem_singleton_iff])
  rw [equalGenerator_relatorLinearMap m ρ U ha hb] at hz
  exact hz

/-- Actual abelian birth representation, with no replacement cocycle carrier. -/
theorem birthAbelian_cocycle_relation (m : ℕ) (θ : ℝ)
    (τ : groupCohomology.cocycles₁ (adjointRep (birthAbelianRepresentation m θ))) :
    birthRelationOperator m (SU2Characters.meridian θ)
      (τ (CPresentation.meridian m) - τ (CPresentation.secondGenerator m)) = 0 := by
  exact equalGenerator_cocycle_relation m _ _
    (birthAbelianRepresentation_generator m θ .a)
    (birthAbelianRepresentation_generator m θ .b) τ

/-- The zero parameter of the genuine signed birth representation family. -/
theorem birth_zero_cocycle_relation (m : ℕ) (hm : 2 ≤ m)
    (τ : groupCohomology.cocycles₁
      (adjointRep (birthRepresentation m hm ⟨0, zero_mem_birthParameterInterval m hm⟩))) :
    birthRelationOperator m (SU2Characters.meridian (Real.arcsin (1 / (2 * (m : ℝ)))))
      (τ (CPresentation.meridian m) - τ (CPresentation.secondGenerator m)) = 0 := by
  have ha : birthRepresentation m hm ⟨0, zero_mem_birthParameterInterval m hm⟩
      (CPresentation.meridian m) = SU2Characters.meridian (Real.arcsin (1 / (2 * (m : ℝ)))) := by
    rw [birthRepresentation_zero]
    exact birthAbelianRepresentation_generator m _ .a
  have hb : birthRepresentation m hm ⟨0, zero_mem_birthParameterInterval m hm⟩
      (CPresentation.secondGenerator m) = SU2Characters.meridian (Real.arcsin (1 / (2 * (m : ℝ)))) := by
    rw [birthRepresentation_zero]
    exact birthAbelianRepresentation_generator m _ .b
  exact equalGenerator_cocycle_relation m _ _ ha hb τ

private theorem linearizedWord_of_cocycle {α : Type} {rels : Set (FreeGroup α)}
    (ρ : PresentedGroup rels →* SU2) (τ : groupCohomology.cocycles₁ (adjointRep ρ))
    (w : FreeGroup α) :
    linearizedWord ρ (fun gen => τ (PresentedGroup.of gen)) w = τ (PresentedGroup.mk rels w) := by
  change (freeJet ρ (fun gen => τ (PresentedGroup.of gen)) w).left.toAdd = _
  rw [freeJet_cocycleRestriction, MonoidHom.comp_apply]
  rfl

/-- The computed word equation evaluated on a genuine presented-group cocycle. -/
theorem equalGenerator_cocycle_word (m : ℕ) (ρ : CPresentation.Presented m →* SU2)
    (U : SU2) (ha : ρ (CPresentation.meridian m) = U)
    (hb : ρ (CPresentation.secondGenerator m) = U)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) :
    τ (CPresentation.presentedWord m) = m •
      ((τ (CPresentation.meridian m) - τ (CPresentation.secondGenerator m)) -
        adjointLinear U⁻¹ (τ (CPresentation.meridian m) - τ (CPresentation.secondGenerator m))) := by
  have h := equalGenerator_linearizedWord m ρ U ha hb (fun gen => τ (PresentedGroup.of gen))
  rw [linearizedWord_of_cocycle] at h
  exact h

/-- The outer m-th power is the second factor of m in the literal relator. -/
theorem equalGenerator_cocycle_word_power (m : ℕ) (ρ : CPresentation.Presented m →* SU2)
    (U : SU2) (ha : ρ (CPresentation.meridian m) = U)
    (hb : ρ (CPresentation.secondGenerator m) = U)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) :
    τ ((CPresentation.presentedWord m)^m) = (m * m) •
      ((τ (CPresentation.meridian m) - τ (CPresentation.secondGenerator m)) -
        adjointLinear U⁻¹ (τ (CPresentation.meridian m) - τ (CPresentation.secondGenerator m))) := by
  have h := word_pow_of_image_one ρ (fun gen => τ (PresentedGroup.of gen))
    (CPresentation.word m) (equalGenerator_word_image m ρ U ha hb) m
  rw [linearizedWord_of_cocycle, linearizedWord_of_cocycle, map_pow] at h
  change τ ((CPresentation.presentedWord m)^m) = m • τ (CPresentation.presentedWord m) at h
  rw [equalGenerator_cocycle_word m ρ U ha hb, ← mul_nsmul] at h
  exact h

/-- The same actual operator written with the usual real coefficient m². -/
theorem birthRelationOperator_eq_real (m : ℕ) (U : SU2) :
    birthRelationOperator m U = LinearMap.id + (m : ℝ)^2 •
      ((adjointLinear U - LinearMap.id) * (LinearMap.id - adjointLinear U⁻¹)) := by
  unfold birthRelationOperator
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [Nat.cast_mul, pow_two, adjointDefectOperator]

private theorem adjoint_defect_apply (U : SU2) (Z : su2) :
    adjointDefectOperator U Z =
      adjointLinear U Z + adjointLinear U⁻¹ Z - (2 : ℝ) • Z := by
  change adjointLinear U (Z - adjointLinear U⁻¹ Z) - (Z - adjointLinear U⁻¹ Z) = _
  rw [map_sub, adjoint_cancel, two_smul]
  abel

private theorem meridian_inv_eq_neg (θ : ℝ) :
    (SU2Characters.meridian θ)⁻¹ = SU2Characters.meridian (-θ) := by
  apply Subtype.ext
  change (SU2Characters.meridianMatrix θ)ᴴ = SU2Characters.meridianMatrix (-θ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
      simp [SU2Characters.meridianMatrix, KnotHolonomy.diagonalMeridian,
        Matrix.conjTranspose, Complex.mul_re, Complex.mul_im]

private theorem diagonal_square_sum (θ : ℝ) :
    (KnotHolonomy.diagonalMeridian θ)^2 + (KnotHolonomy.diagonalMeridian (-θ))^2 - (2 : ℂ) =
      ((-4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [KnotHolonomy.diagonalMeridian, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  all_goals nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem offdiagMatrix_add (z w : ℂ) : X (z + w) = X z + X w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X]
  all_goals ring

private theorem offdiagMatrix_real_smul (r : ℝ) (z : ℂ) : X ((r : ℂ) * z) = r • X z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Complex.real_smul]

private theorem adjoint_defect_offdiag (θ : ℝ) (z : ℂ) :
    adjointDefectOperator (SU2Characters.meridian θ) ⟨X z, X_mem_su2 z⟩ =
    (-4 * Real.sin θ ^ 2) • (⟨X z, X_mem_su2 z⟩ : su2) := by
  rw [adjoint_defect_apply]
  apply Subtype.ext
  change (adjointLinear (SU2Characters.meridian θ) ⟨X z, X_mem_su2 z⟩ : Matrix2) +
    (adjointLinear (SU2Characters.meridian θ)⁻¹ ⟨X z, X_mem_su2 z⟩ : Matrix2) -
    (2 : ℝ) • X z = (-4 * Real.sin θ ^ 2) • X z
  rw [meridian_inv_eq_neg θ, adjoint_meridian_offdiag θ z, adjoint_meridian_offdiag (-θ) z]
  rw [← offdiagMatrix_add, ← offdiagMatrix_real_smul (2 : ℝ) z, offdiagMatrix_sub,
    ← offdiagMatrix_real_smul (-4 * Real.sin θ ^ 2) z]
  congr 1
  calc
    (KnotHolonomy.diagonalMeridian θ)^2 * z + (KnotHolonomy.diagonalMeridian (-θ))^2 * z - (2 : ℂ) * z =
      ((KnotHolonomy.diagonalMeridian θ)^2 + (KnotHolonomy.diagonalMeridian (-θ))^2 - (2 : ℂ)) * z := by ring
    _ = ((-4 * Real.sin θ ^ 2 : ℝ) : ℂ) * z := by rw [diagonal_square_sum θ]

/-- Concrete offdiagonal action of the actual relator operator. -/
theorem birthRelationOperator_offdiag (m : ℕ) (θ : ℝ) (z : ℂ) :
    birthRelationOperator m (SU2Characters.meridian θ) ⟨X z, X_mem_su2 z⟩ =
      (1 - 4 * (m : ℝ)^2 * Real.sin θ ^ 2) • (⟨X z, X_mem_su2 z⟩ : su2) := by
  rw [birthRelationOperator_eq_real]
  change (⟨X z, X_mem_su2 z⟩ : su2) + (m : ℝ)^2 •
    (adjointDefectOperator (SU2Characters.meridian θ) ⟨X z, X_mem_su2 z⟩) = _
  rw [adjoint_defect_offdiag]
  calc
    (⟨X z, X_mem_su2 z⟩ : su2) + (m : ℝ)^2 •
        ((-4 * Real.sin θ ^ 2) • (⟨X z, X_mem_su2 z⟩ : su2)) =
      ((1 : ℝ) + (m : ℝ)^2 * (-4 * Real.sin θ ^ 2)) •
        (⟨X z, X_mem_su2 z⟩ : su2) := by simp only [add_smul, one_smul, mul_smul]
    _ = (1 - 4 * (m : ℝ)^2 * Real.sin θ ^ 2) •
        (⟨X z, X_mem_su2 z⟩ : su2) := by congr 1; ring

/-- The coefficient vanishes at the exact physical birth angle. -/
theorem birth_coefficient_zero (m : ℕ) (hm : 2 ≤ m) :
    1 - 4 * (m : ℝ)^2 * Real.sin (Real.arcsin (1 / (2 * (m : ℝ))))^2 = 0 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hden : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hnonneg : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by positivity
  have hlo : (-1 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by linarith
  have hhi : 1 / (2 * (m : ℝ)) ≤ (1 : ℝ) := by
    apply (div_le_iff₀ hden).mpr
    linarith
  rw [Real.sin_arcsin hlo hhi]
  field_simp [ne_of_gt hmpos]
  ring

/-- The genuine relator map therefore permits the entire physical offdiagonal plane at birth. -/
theorem birthRelationOperator_birth_offdiag_zero (m : ℕ) (hm : 2 ≤ m) (z : ℂ) :
    birthRelationOperator m (SU2Characters.meridian (Real.arcsin (1 / (2 * (m : ℝ)))))
      ⟨X z, X_mem_su2 z⟩ = 0 := by
  rw [birthRelationOperator_offdiag, birth_coefficient_zero m hm]
  exact zero_smul ℝ _

private theorem adjoint_meridian_axis (θ : ℝ) :
    adjointLinear (SU2Characters.meridian θ) ⟨H, H_mem_su2⟩ = ⟨H, H_mem_su2⟩ := by
  apply Subtype.ext
  rw [adjointLinear_apply]
  have hcomm : (SU2Characters.meridian θ : Matrix2) * H = H * (SU2Characters.meridian θ : Matrix2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SU2Characters.meridian_coe, SU2Characters.meridianMatrix, H,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hcomm, mul_assoc]
  have hinv : (SU2Characters.meridian θ : Matrix2) * ((SU2Characters.meridian θ)⁻¹ : SU2) = 1 := by
    change ((SU2Characters.meridian θ * (SU2Characters.meridian θ)⁻¹ : SU2) : Matrix2) = 1
    simp
  rw [hinv, mul_one]

/-- The axis is preserved, so the literal relator equation forces the axis difference to zero. -/
theorem birthRelationOperator_axis (m : ℕ) (θ : ℝ) :
    birthRelationOperator m (SU2Characters.meridian θ) ⟨H, H_mem_su2⟩ = ⟨H, H_mem_su2⟩ := by
  rw [birthRelationOperator_eq_real]
  change (⟨H, H_mem_su2⟩ : su2) + (m : ℝ)^2 •
    (adjointDefectOperator (SU2Characters.meridian θ) ⟨H, H_mem_su2⟩) = _
  rw [adjoint_defect_apply, meridian_inv_eq_neg, adjoint_meridian_axis, adjoint_meridian_axis,
    two_smul, sub_self, smul_zero, add_zero]

/-- For equal generator images, the computed operator equation is also sufficient
for a genuine cocycle: the pre-existing presented-group descent is used. -/
theorem equalGenerator_exists_cocycle (m : ℕ) (ρ : CPresentation.Presented m →* SU2)
    (U : SU2) (ha : ρ (CPresentation.meridian m) = U)
    (hb : ρ (CPresentation.secondGenerator m) = U) (v : CPresentation.Generator → su2)
    (hv : birthRelationOperator m U (v .a - v .b) = 0) :
    ∃ τ : groupCohomology.cocycles₁ (adjointRep ρ),
      ∀ gen, τ (PresentedGroup.of gen) = v gen := by
  have hrel : v ∈ relatorAssignments ρ := by
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    rw [equalGenerator_relatorLinearMap m ρ U ha hb]
    exact hv
  exact ⟨assignmentCocycle ρ ⟨v, hrel⟩, fun gen => assignmentCocycle_of ρ ⟨v, hrel⟩ gen⟩

/-- Concrete offdiagonal generator velocities extend to genuine cocycles at
physical birth. No nonzero H1 class or dimension is asserted by this existence. -/
theorem birth_exists_offdiagonal_cocycle (m : ℕ) (hm : 2 ≤ m) (z : ℂ) :
    ∃ τ : groupCohomology.cocycles₁ (adjointRep
      (birthAbelianRepresentation m (Real.arcsin (1 / (2 * (m : ℝ)))))),
      τ (CPresentation.meridian m) = ⟨X z, X_mem_su2 z⟩ ∧
      τ (CPresentation.secondGenerator m) = 0 := by
  let v : CPresentation.Generator → su2 := fun gen => match gen with
    | .a => ⟨X z, X_mem_su2 z⟩
    | .b => 0
  obtain ⟨τ, hτ⟩ := equalGenerator_exists_cocycle m _ _
    (birthAbelianRepresentation_generator m _ .a)
    (birthAbelianRepresentation_generator m _ .b) v
    (by simpa only [v, sub_zero] using birthRelationOperator_birth_offdiag_zero m hm z)
  exact ⟨τ, hτ .a, hτ .b⟩

end KnotHolonomy.Handoff20261011.BirthPresentationCocycleRelation