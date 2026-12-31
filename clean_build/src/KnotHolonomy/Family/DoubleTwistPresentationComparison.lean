import KnotHolonomy.Family.DoubleTwistComplementPushout
import KnotHolonomy.Family.DoubleTwistCutBoundaryWords
import KnotHolonomy.Family.Presentation
import Mathlib.Tactic.Group

/-! Exact actual cut-presentation comparison with the literal C-family presentation.
Pure arbitrary-group identities are proved before FreeGroup and actual quotient
instantiation. Both inner and outer m are retained. Longitude statements here
are model-word algebra only; actual boundary/core-degree realization is separate. -/
noncomputable section
namespace KnotHolonomy.Family.DoubleTwistPresentationComparison
open Set Function
set_option maxHeartbeats 200000

section AbstractWords
variable {G : Type*} [Group G]

/-- Literal C word evaluated in an arbitrary group. -/
def cWordEval (m : ℕ) (a b : G) : G := (a * b⁻¹)^m * (a⁻¹ * b)^m
/-- Literal C relator, including its outer m. -/
def cRelatorEval (m : ℕ) (a b : G) : G :=
  (a * (cWordEval m a b)^m) * ((cWordEval m a b)^m * b)⁻¹

def leftWordsEval (m : ℕ) (a b : G) : Fin 4 → G :=
  ![a, b, (a * b)^m * b⁻¹ * ((a * b)^m)⁻¹, (a * b)^m * a⁻¹ * ((a * b)^m)⁻¹]
def rightWordsEval (m : ℕ) (c d : G) : Fin 4 → G :=
  ![c, (c⁻¹ * d⁻¹)^m * c⁻¹ * ((c⁻¹ * d⁻¹)^m)⁻¹,
    (c⁻¹ * d⁻¹)^m * d⁻¹ * ((c⁻¹ * d⁻¹)^m)⁻¹, d]
def rawRelatorEval (m : ℕ) (a b c d : G) (j : Fin 4) : G :=
  leftWordsEval m a b j * (rightWordsEval m c d j)⁻¹

private theorem conjugate_pow (g h : G) (m : ℕ) :
    (g * h * g⁻¹)^m = g * h^m * g⁻¹ := by
  simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj g) h m).symm

theorem word_as_conjugate (m : ℕ) (a b : G) :
    cWordEval m a b = b * (b⁻¹ * a)^m * b⁻¹ * ((b⁻¹ * a)^m)⁻¹ := by
  have h1 : (a * b⁻¹)^m = b * (b⁻¹ * a)^m * b⁻¹ := by
    simpa [mul_assoc] using conjugate_pow b (b⁻¹ * a) m
  have h2 : (a⁻¹ * b)^m = ((b⁻¹ * a)^m)⁻¹ := by
    simpa only [mul_inv_rev, inv_inv] using inv_pow (b⁻¹ * a) m
  rw [cWordEval, h1, h2]

/-- The quotient word bridge used by the explicit inverse map. -/
theorem word_bridge (m : ℕ) (x d : G) :
    x * (x⁻¹ * d⁻¹)^m * x⁻¹ * ((x⁻¹ * d⁻¹)^m)⁻¹ = cWordEval m d⁻¹ x :=
  (word_as_conjugate m d⁻¹ x).symm

theorem word_conjugate_first (m : ℕ) (a b : G) :
    b⁻¹ * cWordEval m a b = (b⁻¹ * a)^m * b⁻¹ * ((b⁻¹ * a)^m)⁻¹ := by
  rw [word_as_conjugate]
  group

theorem word_conjugate_second (m : ℕ) (a b : G) :
    (b⁻¹ * a)^m * a * ((b⁻¹ * a)^m)⁻¹ = (cWordEval m a b)⁻¹ * a := by
  have hi : (cWordEval m a b)⁻¹ = (b⁻¹ * a)^m * (b * a⁻¹)^m := by
    rw [cWordEval, mul_inv_rev, ← inv_pow, ← inv_pow]
    simp only [mul_inv_rev, inv_inv]
  have hp : (b * a⁻¹)^m = a * (a⁻¹ * b)^m * a⁻¹ := by
    simpa [mul_assoc] using conjugate_pow a (a⁻¹ * b) m
  have hq : (a⁻¹ * b)^m = ((b⁻¹ * a)^m)⁻¹ := by
    simpa only [mul_inv_rev, inv_inv] using inv_pow (b⁻¹ * a) m
  rw [hi, hp, hq]
  group

/-- Exact all-m free-word witnesses for the four relators. -/
theorem rawRelator_base_images (m : ℕ) (a b : G) (j : Fin 4) :
    rawRelatorEval m b (b⁻¹ * cWordEval m a b) b a⁻¹ j =
      ![1, 1,
        (cWordEval m a b)⁻¹ * (cRelatorEval m a b)⁻¹ * cWordEval m a b,
        a⁻¹ * cRelatorEval m a b * a] j := by
  fin_cases j
  · simp [rawRelatorEval, leftWordsEval, rightWordsEval]
  · change (b⁻¹ * cWordEval m a b) *
      ((b⁻¹ * (a⁻¹)⁻¹)^m * b⁻¹ * ((b⁻¹ * (a⁻¹)⁻¹)^m)⁻¹)⁻¹ = 1
    rw [inv_inv, word_conjugate_first]
    simp
  · change (b * (b⁻¹ * cWordEval m a b))^m * (b⁻¹ * cWordEval m a b)⁻¹ *
      ((b * (b⁻¹ * cWordEval m a b))^m)⁻¹ *
        ((b⁻¹ * (a⁻¹)⁻¹)^m * (a⁻¹)⁻¹ * ((b⁻¹ * (a⁻¹)⁻¹)^m)⁻¹)⁻¹ = (cWordEval m a b)⁻¹ * (cRelatorEval m a b)⁻¹ * cWordEval m a b
    simp only [mul_inv_cancel_left, inv_inv]
    rw [word_conjugate_second]
    unfold cRelatorEval
    group
  · change (b * (b⁻¹ * cWordEval m a b))^m * b⁻¹ *
      ((b * (b⁻¹ * cWordEval m a b))^m)⁻¹ * (a⁻¹)⁻¹ = a⁻¹ * cRelatorEval m a b * a
    simp only [mul_inv_cancel_left, inv_inv]
    unfold cRelatorEval
    group

end AbstractWords

/-- Existing actual geometric values are rewritten using the frozen actual inclusion theorem. -/
theorem actualLeftWord_eq_word (m : ℕ) (j : Fin 4) :
    DoubleTwistComplementPushout.actualLeftWord m j = DoubleTwistCutBoundaryWords.originalLeftCutWord m j :=
  DoubleTwistCutBoundaryWords.originalLeftPi1EquivFree_cut_word m j

theorem actualRightWord_eq_word (m : ℕ) (j : Fin 4) :
    DoubleTwistComplementPushout.actualRightWord m j = DoubleTwistCutBoundaryWords.originalRightCutWord m j :=
  DoubleTwistCutBoundaryWords.originalRightPi1EquivFree_cut_word m j

private theorem lift_sum_left {G : Type*} [Group G]
    (f : DoubleTwistComplementPushout.CutGenerator → G) (w : FreeGroup (Fin 2)) :
    FreeGroup.lift f (FreeGroup.map Sum.inl w) = FreeGroup.lift (fun i => f (Sum.inl i)) w := by
  change ((FreeGroup.lift f).comp (FreeGroup.map Sum.inl)) w = _
  apply FreeGroup.lift_unique
  intro i
  change FreeGroup.lift f (FreeGroup.map Sum.inl (FreeGroup.of i)) = f (Sum.inl i)
  rw [FreeGroup.map.of, FreeGroup.lift_apply_of]

private theorem lift_sum_right {G : Type*} [Group G]
    (f : DoubleTwistComplementPushout.CutGenerator → G) (w : FreeGroup (Fin 2)) :
    FreeGroup.lift f (FreeGroup.map Sum.inr w) = FreeGroup.lift (fun i => f (Sum.inr i)) w := by
  change ((FreeGroup.lift f).comp (FreeGroup.map Sum.inr)) w = _
  apply FreeGroup.lift_unique
  intro i
  change FreeGroup.lift f (FreeGroup.map Sum.inr (FreeGroup.of i)) = f (Sum.inr i)
  rw [FreeGroup.map.of, FreeGroup.lift_apply_of]

private theorem lift_left_word {G : Type*} [Group G] (f : Fin 2 → G) (m : ℕ) (j : Fin 4) :
    FreeGroup.lift f (DoubleTwistCutBoundaryWords.originalLeftCutWord m j) = leftWordsEval m (f 0) (f 1) j := by
  fin_cases j <;> simp only [DoubleTwistCutBoundaryWords.originalLeftCutWord, leftWordsEval,
    Matrix.cons_val_zero', Matrix.cons_val_succ', FreeGroup.lift_apply_of, map_mul, map_inv, map_pow,
    zpow_natCast, zpow_neg]

private theorem lift_right_word {G : Type*} [Group G] (f : Fin 2 → G) (m : ℕ) (j : Fin 4) :
    FreeGroup.lift f (DoubleTwistCutBoundaryWords.originalRightCutWord m j) = rightWordsEval m (f 0) (f 1) j := by
  fin_cases j <;> simp only [DoubleTwistCutBoundaryWords.originalRightCutWord, rightWordsEval,
    Matrix.cons_val_zero', Matrix.cons_val_succ', FreeGroup.lift_apply_of, map_mul, map_inv, map_pow,
    zpow_natCast, zpow_neg]

/-- Any abstract generator assignment evaluates the actual cut relator by the exact literal four words. -/
theorem lift_cutRelator {G : Type*} [Group G] (f : DoubleTwistComplementPushout.CutGenerator → G)
    (m : ℕ) (j : Fin 4) :
    FreeGroup.lift f (DoubleTwistComplementPushout.cutRelator m j) =
      rawRelatorEval m (f (Sum.inl 0)) (f (Sum.inl 1)) (f (Sum.inr 0)) (f (Sum.inr 1)) j := by
  rw [DoubleTwistComplementPushout.cutRelator, actualLeftWord_eq_word, actualRightWord_eq_word,
    map_mul, map_inv, lift_sum_left, lift_sum_right, lift_left_word, lift_right_word]
  rfl

/-- The explicit four-to-two-generator free substitution. -/
def baseFreeImages (m : ℕ) : DoubleTwistComplementPushout.CutGenerator → FreeGroup CPresentation.Generator :=
  Sum.elim (fun i => if i = 0 then FreeGroup.of CPresentation.Generator.b else
    (FreeGroup.of CPresentation.Generator.b)⁻¹ * CPresentation.word m)
    (fun i => if i = 0 then FreeGroup.of CPresentation.Generator.b else (FreeGroup.of CPresentation.Generator.a)⁻¹)

/-- All four actual free relators have exact normal-closure witnesses in the literal C relator. -/
theorem baseFreeImages_relator (m : ℕ) (j : Fin 4) :
    FreeGroup.lift (baseFreeImages m) (DoubleTwistComplementPushout.cutRelator m j) =
      ![1, 1,
        (CPresentation.word m)⁻¹ * (CPresentation.relator m)⁻¹ * CPresentation.word m,
        (FreeGroup.of CPresentation.Generator.a)⁻¹ * CPresentation.relator m * FreeGroup.of CPresentation.Generator.a] j := by
  rw [lift_cutRelator]
  change rawRelatorEval m (FreeGroup.of CPresentation.Generator.b)
    ((FreeGroup.of CPresentation.Generator.b)⁻¹ * CPresentation.word m)
    (FreeGroup.of CPresentation.Generator.b) (FreeGroup.of CPresentation.Generator.a)⁻¹ j = _
  exact rawRelator_base_images m _ _ j



section AbstractRelations
variable {G : Type*} [Group G]

theorem word_of_cut_relations (m : ℕ) (x y c d : G)
    (h0 : x = c) (h1 : y = (c⁻¹ * d⁻¹)^m * c⁻¹ * ((c⁻¹ * d⁻¹)^m)⁻¹) :
    cWordEval m d⁻¹ x = x * y := by
  rw [← h0] at h1
  rw [h1]
  simpa only [mul_assoc] using (word_bridge m x d).symm

theorem cap_inverse_relation (m : ℕ) (x y d : G)
    (h3 : (x * y)^m * x⁻¹ * ((x * y)^m)⁻¹ = d) :
    d⁻¹ = (x * y)^m * x * ((x * y)^m)⁻¹ := by
  rw [← h3]
  group

theorem cRelator_of_cut_relations (m : ℕ) (x y c d : G)
    (h0 : x = c) (h1 : y = (c⁻¹ * d⁻¹)^m * c⁻¹ * ((c⁻¹ * d⁻¹)^m)⁻¹)
    (h3 : (x * y)^m * x⁻¹ * ((x * y)^m)⁻¹ = d) :
    cRelatorEval m d⁻¹ x = 1 := by
  rw [cRelatorEval, word_of_cut_relations m x y c d h0 h1, cap_inverse_relation m x y d h3]
  group

end AbstractRelations

private theorem lift_mk {α : Type*} (rels : Set (FreeGroup α)) (w : FreeGroup α) :
    FreeGroup.lift (PresentedGroup.of : α → PresentedGroup rels) w = PresentedGroup.mk rels w := by
  exact (FreeGroup.lift_unique (PresentedGroup.mk rels) (fun _ => rfl)).symm

private theorem lift_composition {α β G : Type*} [Group G] (f : α → FreeGroup β)
    (h : FreeGroup β →* G) (w : FreeGroup α) :
    FreeGroup.lift (fun i => h (f i)) w = h (FreeGroup.lift f w) := by
  exact (FreeGroup.lift_unique (h.comp (FreeGroup.lift f)) (fun i => by
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of])).symm

private theorem lift_cWord {G : Type*} [Group G] (f : CPresentation.Generator → G) (m : ℕ) :
    FreeGroup.lift f (CPresentation.word m) = cWordEval m (f .a) (f .b) := by
  simp only [CPresentation.word, cWordEval, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]

private theorem lift_cRelator {G : Type*} [Group G] (f : CPresentation.Generator → G) (m : ℕ) :
    FreeGroup.lift f (CPresentation.relator m) = cRelatorEval m (f .a) (f .b) := by
  simp only [CPresentation.relator, cRelatorEval, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, lift_cWord]

/-- The four literal generators of the already proved actual cut quotient. -/
def cutA (m : ℕ) : DoubleTwistComplementPushout.CutPresented m := PresentedGroup.of (Sum.inl 0)
def cutB (m : ℕ) : DoubleTwistComplementPushout.CutPresented m := PresentedGroup.of (Sum.inl 1)
def cutC (m : ℕ) : DoubleTwistComplementPushout.CutPresented m := PresentedGroup.of (Sum.inr 0)
def cutD (m : ℕ) : DoubleTwistComplementPushout.CutPresented m := PresentedGroup.of (Sum.inr 1)
def cutP (m : ℕ) : DoubleTwistComplementPushout.CutPresented m := cutA m * cutB m
def cutQ (m : ℕ) : DoubleTwistComplementPushout.CutPresented m := (cutC m)⁻¹ * (cutD m)⁻¹

/-- Actual quotient relations, deduced from its actual free relators. -/
theorem cut_relations (m : ℕ) (j : Fin 4) :
    leftWordsEval m (cutA m) (cutB m) j = rightWordsEval m (cutC m) (cutD m) j := by
  have hr : PresentedGroup.mk (DoubleTwistComplementPushout.cutRelations m)
      (DoubleTwistComplementPushout.cutRelator m j) = 1 :=
    PresentedGroup.one_of_mem ⟨j, rfl⟩
  rw [← lift_mk, lift_cutRelator] at hr
  exact eq_of_mul_inv_eq_one hr

theorem cut_relation0 (m : ℕ) : cutA m = cutC m := cut_relations m 0
theorem cut_relation1 (m : ℕ) :
    cutB m = (cutQ m)^m * (cutC m)⁻¹ * ((cutQ m)^m)⁻¹ := cut_relations m 1
theorem cut_relation2 (m : ℕ) :
    (cutP m)^m * (cutB m)⁻¹ * ((cutP m)^m)⁻¹ =
      (cutQ m)^m * (cutD m)⁻¹ * ((cutQ m)^m)⁻¹ := cut_relations m 2
theorem cut_relation3 (m : ℕ) :
    (cutP m)^m * (cutA m)⁻¹ * ((cutP m)^m)⁻¹ = cutD m := cut_relations m 3

theorem cut_word_eval (m : ℕ) : cWordEval m (cutD m)⁻¹ (cutA m) = cutP m :=
  word_of_cut_relations m _ _ _ _ (cut_relation0 m) (cut_relation1 m)

theorem cut_cRelator_eval (m : ℕ) : cRelatorEval m (cutD m)⁻¹ (cutA m) = 1 :=
  cRelator_of_cut_relations m _ _ _ _ (cut_relation0 m) (cut_relation1 m) (cut_relation3 m)

/-- The raw free substitution projected to the literal C quotient. -/
def baseCValImages (m : ℕ) (g : DoubleTwistComplementPushout.CutGenerator) : CPresentation.Presented m :=
  PresentedGroup.mk (CPresentation.relations m) (baseFreeImages m g)

theorem baseCut_relations_killed (m : ℕ) : ∀ r ∈ DoubleTwistComplementPushout.cutRelations m,
    FreeGroup.lift (baseCValImages m) r = 1 := by
  rintro r ⟨j, rfl⟩
  rw [show FreeGroup.lift (baseCValImages m) (DoubleTwistComplementPushout.cutRelator m j) =
      PresentedGroup.mk (CPresentation.relations m)
        (FreeGroup.lift (baseFreeImages m) (DoubleTwistComplementPushout.cutRelator m j)) from
      lift_composition _ _ _, baseFreeImages_relator]
  have hR : PresentedGroup.mk (CPresentation.relations m) (CPresentation.relator m) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  fin_cases j <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', map_one, map_mul, map_inv, hR,
    inv_one, mul_one, inv_mul_cancel]

/-- Forward quotient homomorphism; no relation is assumed. -/
def baseCutToC (m : ℕ) : DoubleTwistComplementPushout.CutPresented m →* CPresentation.Presented m :=
  PresentedGroup.toGroup (baseCut_relations_killed m)

/-- The explicit inverse two-generator assignment. -/
def baseCImages (m : ℕ) : CPresentation.Generator → DoubleTwistComplementPushout.CutPresented m
  | .a => (cutD m)⁻¹
  | .b => cutA m

theorem baseC_relations_killed (m : ℕ) : ∀ r ∈ CPresentation.relations m,
    FreeGroup.lift (baseCImages m) r = 1 := by
  intro r hr
  have hr' : r = CPresentation.relator m := hr
  subst r
  rw [lift_cRelator]
  exact cut_cRelator_eval m

/-- Inverse quotient homomorphism; its relator guard follows from the actual cap relations. -/
def baseCToCut (m : ℕ) : CPresentation.Presented m →* DoubleTwistComplementPushout.CutPresented m :=
  PresentedGroup.toGroup (baseC_relations_killed m)

@[simp] theorem baseCutToC_A (m : ℕ) : baseCutToC m (cutA m) = CPresentation.secondGenerator m := by
  simp only [baseCutToC, cutA, PresentedGroup.toGroup.of, baseCValImages, baseFreeImages,
    Sum.elim_inl]
  rfl
@[simp] theorem baseCutToC_B (m : ℕ) :
    baseCutToC m (cutB m) = (CPresentation.secondGenerator m)⁻¹ * CPresentation.presentedWord m := by
  simp only [baseCutToC, cutB, PresentedGroup.toGroup.of, baseCValImages, baseFreeImages,
    Sum.elim_inl, show (1 : Fin 2) ≠ 0 by decide, ite_false, map_mul, map_inv]
  rfl
@[simp] theorem baseCutToC_C (m : ℕ) : baseCutToC m (cutC m) = CPresentation.secondGenerator m := by
  simp only [baseCutToC, cutC, PresentedGroup.toGroup.of, baseCValImages, baseFreeImages,
    Sum.elim_inr]
  rfl
@[simp] theorem baseCutToC_D (m : ℕ) : baseCutToC m (cutD m) = (CPresentation.meridian m)⁻¹ := by
  simp only [baseCutToC, cutD, PresentedGroup.toGroup.of, baseCValImages, baseFreeImages,
    Sum.elim_inr, show (1 : Fin 2) ≠ 0 by decide, ite_false, map_inv]
  rfl
@[simp] theorem baseCToCut_meridian (m : ℕ) : baseCToCut m (CPresentation.meridian m) = (cutD m)⁻¹ := by
  exact PresentedGroup.toGroup.of (baseC_relations_killed m)
@[simp] theorem baseCToCut_secondGenerator (m : ℕ) : baseCToCut m (CPresentation.secondGenerator m) = cutA m := by
  exact PresentedGroup.toGroup.of (baseC_relations_killed m)

theorem baseCToCut_word (m : ℕ) : baseCToCut m (CPresentation.presentedWord m) = cutP m := by
  change FreeGroup.lift (baseCImages m) (CPresentation.word m) = _
  rw [lift_cWord]
  exact cut_word_eval m

theorem base_left_inverse (m : ℕ) :
    (baseCToCut m).comp (baseCutToC m) = MonoidHom.id (DoubleTwistComplementPushout.CutPresented m) := by
  apply PresentedGroup.ext
  intro g
  rcases g with i | i <;> fin_cases i
  · change baseCToCut m (baseCutToC m (cutA m)) = cutA m
    rw [baseCutToC_A, baseCToCut_secondGenerator]
  · change baseCToCut m (baseCutToC m (cutB m)) = cutB m
    rw [baseCutToC_B, map_mul, map_inv, baseCToCut_secondGenerator, baseCToCut_word, cutP]
    exact inv_mul_cancel_left _ _
  · change baseCToCut m (baseCutToC m (cutC m)) = cutC m
    rw [baseCutToC_C, baseCToCut_secondGenerator]
    exact cut_relation0 m
  · change baseCToCut m (baseCutToC m (cutD m)) = cutD m
    rw [baseCutToC_D, map_inv, baseCToCut_meridian, inv_inv]

theorem base_right_inverse (m : ℕ) :
    (baseCutToC m).comp (baseCToCut m) = MonoidHom.id (CPresentation.Presented m) := by
  apply PresentedGroup.ext
  intro g
  cases g
  · change baseCutToC m (baseCToCut m (CPresentation.meridian m)) = CPresentation.meridian m
    rw [baseCToCut_meridian, map_inv, baseCutToC_D, inv_inv]
  · change baseCutToC m (baseCToCut m (CPresentation.secondGenerator m)) = CPresentation.secondGenerator m
    rw [baseCToCut_secondGenerator, baseCutToC_A]

/-- Both directions are proved from the four actual relations. -/
def baseEquivCutCPresentation (m : ℕ) : DoubleTwistComplementPushout.CutPresented m ≃* CPresentation.Presented m :=
  MonoidHom.toMulEquiv (baseCutToC m) (baseCToCut m) (base_left_inverse m) (base_right_inverse m)

@[simp] theorem baseEquivCutCPresentation_apply (m : ℕ) (x : DoubleTwistComplementPushout.CutPresented m) :
    baseEquivCutCPresentation m x = baseCutToC m x := rfl
@[simp] theorem baseEquivCutCPresentation_symm_apply (m : ℕ) (x : CPresentation.Presented m) :
    (baseEquivCutCPresentation m).symm x = baseCToCut m x := rfl

section AbstractNormalization
variable {G : Type*} [Group G]

theorem conjugate_base_eq (m : ℕ) (a b w : G) (h : a * w^m = w^m * b) :
    w^m * b * (w^m)⁻¹ = a := by
  rw [← h]
  group

theorem conjugate_second_eq (m : ℕ) (a b w : G) (h : a * w^m = w^m * b) :
    w^m * (b⁻¹ * w) * (w^m)⁻¹ = a⁻¹ * w := by
  rw [← conjugate_base_eq m a b w h]
  group

theorem normalized_longitude_eval (m : ℕ) (p s : G) :
    (p^m)⁻¹ * (p^m * s^m)⁻¹ * p^m = (p^m)⁻¹ * (s^m)⁻¹ := by
  group

end AbstractNormalization

/-- Exact final inner normalization; the raw substitution sends the positive first generator to b. -/
def cutPresentedEquivCPresentation (m : ℕ) :
    DoubleTwistComplementPushout.CutPresented m ≃* CPresentation.Presented m :=
  (baseEquivCutCPresentation m).trans (MulAut.conj ((CPresentation.presentedWord m)^m))

theorem cutPresentedEquivCPresentation_apply (m : ℕ) (x : DoubleTwistComplementPushout.CutPresented m) :
    cutPresentedEquivCPresentation m x = (CPresentation.presentedWord m)^m *
      baseCutToC m x * ((CPresentation.presentedWord m)^m)⁻¹ := rfl

/-- Exact positive first-generator normalization, using the literal C relation. -/
theorem cutPresentedEquivCPresentation_firstGenerator (m : ℕ) :
    cutPresentedEquivCPresentation m (PresentedGroup.of (Sum.inl (0 : Fin 2))) = CPresentation.meridian m := by
  change cutPresentedEquivCPresentation m (cutA m) = _
  rw [cutPresentedEquivCPresentation_apply, baseCutToC_A]
  exact conjugate_base_eq m _ _ _ (CPresentation.relation m)

theorem cutPresentedEquivCPresentation_A (m : ℕ) :
    cutPresentedEquivCPresentation m (cutA m) = CPresentation.meridian m :=
  cutPresentedEquivCPresentation_firstGenerator m

theorem cutPresentedEquivCPresentation_B (m : ℕ) :
    cutPresentedEquivCPresentation m (cutB m) = (CPresentation.meridian m)⁻¹ * CPresentation.presentedWord m := by
  rw [cutPresentedEquivCPresentation_apply, baseCutToC_B]
  exact conjugate_second_eq m _ _ _ (CPresentation.relation m)

theorem cutPresentedEquivCPresentation_C (m : ℕ) :
    cutPresentedEquivCPresentation m (cutC m) = CPresentation.meridian m := by
  rw [← cut_relation0]
  exact cutPresentedEquivCPresentation_A m

theorem cutPresentedEquivCPresentation_D (m : ℕ) :
    cutPresentedEquivCPresentation m (cutD m) = (CPresentation.presentedWord m)^m *
      (CPresentation.meridian m)⁻¹ * ((CPresentation.presentedWord m)^m)⁻¹ := by
  rw [cutPresentedEquivCPresentation_apply, baseCutToC_D]

/-- Normalized inverse including the inner conjugation, at every quotient element. -/
theorem cutPresentedEquivCPresentation_symm_apply (m : ℕ) (x : CPresentation.Presented m) :
    (cutPresentedEquivCPresentation m).symm x = ((cutP m)^m)⁻¹ * baseCToCut m x * (cutP m)^m := by
  change (baseEquivCutCPresentation m).symm
    ((MulAut.conj ((CPresentation.presentedWord m)^m)).symm x) = _
  rw [baseEquivCutCPresentation_symm_apply]
  change baseCToCut m (((CPresentation.presentedWord m)^m)⁻¹ * x * (CPresentation.presentedWord m)^m) = _
  simp only [map_mul, map_inv, map_pow, baseCToCut_word]

theorem cutPresentedEquivCPresentation_symm_meridian (m : ℕ) :
    (cutPresentedEquivCPresentation m).symm (CPresentation.meridian m) = cutA m := by
  rw [← cutPresentedEquivCPresentation_A m]
  exact (cutPresentedEquivCPresentation m).symm_apply_apply (cutA m)

theorem cutPresentedEquivCPresentation_symm_secondGenerator (m : ℕ) :
    (cutPresentedEquivCPresentation m).symm (CPresentation.secondGenerator m) =
      ((cutP m)^m)⁻¹ * cutA m * (cutP m)^m := by
  rw [cutPresentedEquivCPresentation_symm_apply, baseCToCut_secondGenerator]

/-- The actual positive S3 complement group, transported through the frozen actual pushout. -/
def positiveComplementPi1EquivCPresentation (m : ℕ) :
    KnotExteriorPeripheralLoops.ComplementGroup (DoubleTwistCutMeridians.positiveRepresentative m) ≃*
      CPresentation.Presented m :=
  (DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m).trans
    (cutPresentedEquivCPresentation m)

/-- The actual canonical positive meridian maps exactly to the named a generator. -/
theorem positiveComplementPi1EquivCPresentation_meridian (m : ℕ) :
    positiveComplementPi1EquivCPresentation m
      (KnotExteriorPeripheralLoops.complementMeridian (DoubleTwistCutMeridians.positiveRepresentative m)) =
        CPresentation.meridian m := by
  change cutPresentedEquivCPresentation m
    (DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
      (KnotExteriorPeripheralLoops.complementMeridian (DoubleTwistCutMeridians.positiveRepresentative m))) = _
  rw [DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented_meridian_eq_of]
  exact cutPresentedEquivCPresentation_firstGenerator m

/-- Literal reversed C word after the base inverse; both inner powers are retained. -/
def cutS (m : ℕ) : DoubleTwistComplementPushout.CutPresented m :=
  (cutA m * cutD m)^m * ((cutA m)⁻¹ * (cutD m)⁻¹)^m

theorem baseCToCut_reverseWord (m : ℕ) :
    baseCToCut m (PresentedGroup.mk (CPresentation.relations m) (CPresentation.reverseWord m)) = cutS m := by
  change FreeGroup.lift (baseCImages m) (CPresentation.reverseWord m) = _
  simp only [CPresentation.reverseWord, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of,
    baseCImages, inv_inv, cutS]

/-- Algebra-only preimage of the model longitude under the unnormalized equivalence. -/
theorem baseCToCut_modelLongitude (m : ℕ) :
    baseCToCut m (CPresentation.longitude m) = ((cutP m)^m * (cutS m)^m)⁻¹ := by
  rw [CPresentation.longitude_eq]
  simp only [map_inv, map_mul, map_pow, baseCToCut_word, baseCToCut_reverseWord]

/-- Model-word algebra only. This does not realize a peripheral boundary loop or prove core degree +1. -/
theorem modelLongitude_preimage_word (m : ℕ) :
    (cutPresentedEquivCPresentation m).symm (CPresentation.longitude m) =
      ((cutP m)^m)⁻¹ * ((cutS m)^m)⁻¹ := by
  rw [cutPresentedEquivCPresentation_symm_apply, baseCToCut_modelLongitude]
  exact normalized_longitude_eval m _ _

end KnotHolonomy.Family.DoubleTwistPresentationComparison