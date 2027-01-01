import P040DG11Kronecker

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap SC24

abbrev qCochain (S : SSet.{0}) (k : ℕ) := (S.chainComplex coeff).X k ⟶ coeff

def qValue (S : SSet.{0}) (k : ℕ) (a : qCochain S k) (s : S _⦋k⦌) : ℚ :=
  rationalCoefficientValue (a.hom (chainGenerator S k s))

def qSelect (S : SSet.{0}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : S _⦋n⦌) : S _⦋m⦌ := S.map f.op s

theorem qSelect_comp (S : SSet.{0}) {m n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌)
    (g : ⦋n⦌ ⟶ ⦋m⦌) (s : S _⦋m⦌) : qSelect S f (qSelect S g s) = qSelect S (f ≫ g) s :=
  (ConcreteCategory.congr_hom (S.map_comp g.op f.op) s).symm

theorem qValue_boundary (S : SSet.{0}) (k : ℕ) (a : qCochain S k)
    (s : S _⦋k+1⦌) :
    qValue S (k+1) ((S.chainComplex coeff).d (k+1) k ≫ a) s =
      ∑ i : Fin (k+2), (-1:ℤ)^i.val • qValue S k a (qSelect S (SimplexCategory.δ i) s) := by
  change (rationalCoefficientValue.comp a.hom)
    (((S.chainComplex coeff).d (k+1) k).hom (chainGenerator S (k+1) s)) = _
  rw [chainGenerator_boundary,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_zsmul (rationalCoefficientValue.comp a.hom) _ _

theorem qCocycle_relation3 (S : SSet.{0}) (a : qCochain S 2)
    (closed : (S.chainComplex coeff).d 3 2 ≫ a = 0) (s : S _⦋3⦌) :
    qValue S 2 a (qSelect S (SimplexCategory.δ (0:Fin 4)) s) -
    qValue S 2 a (qSelect S (SimplexCategory.δ (1:Fin 4)) s) +
    qValue S 2 a (qSelect S (SimplexCategory.δ (2:Fin 4)) s) -
    qValue S 2 a (qSelect S (SimplexCategory.δ (3:Fin 4)) s) = 0 := by
  have h := qValue_boundary S 2 a s
  rw [closed] at h
  norm_num [Fin.sum_univ_succ,qValue] at h
  dsimp only [qValue]
  linarith

def constantOrdinal (m n : ℕ) (j : Fin (n+1)) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun _ => j, monotone_const⟩

/-- A closed degree-two cochain on the left degenerate simplex takes
exactly its value on the constant simplex at the first endpoint. -/
theorem qCocycle_degenerate_zero (S : SSet.{0}) (a : qCochain S 2)
    (closed : (S.chainComplex coeff).d 3 2 ≫ a = 0) (s : S _⦋1⦌) :
    qValue S 2 a (qSelect S (SimplexCategory.σ (0:Fin 2)) s) =
      qValue S 2 a (qSelect S (constantOrdinal 2 1 0) s) := by
  let f : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0:Fin 3) ≫ SimplexCategory.σ (0:Fin 2)
  have h := qCocycle_relation3 S a closed (qSelect S f s)
  simp only [qSelect_comp] at h
  have e0 : SimplexCategory.δ (0:Fin 4) ≫ f = SimplexCategory.σ (0:Fin 2) := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  have e1 : SimplexCategory.δ (1:Fin 4) ≫ f = SimplexCategory.σ (0:Fin 2) := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  have e2 : SimplexCategory.δ (2:Fin 4) ≫ f = SimplexCategory.σ (0:Fin 2) := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  have e3 : SimplexCategory.δ (3:Fin 4) ≫ f = constantOrdinal 2 1 0 := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  rw [e0,e1,e2,e3] at h
  linarith

theorem qCocycle_degenerate_one (S : SSet.{0}) (a : qCochain S 2)
    (closed : (S.chainComplex coeff).d 3 2 ≫ a = 0) (s : S _⦋1⦌) :
    qValue S 2 a (qSelect S (SimplexCategory.σ (1:Fin 2)) s) =
      qValue S 2 a (qSelect S (constantOrdinal 2 1 1) s) := by
  let f : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (2:Fin 3) ≫ SimplexCategory.σ (1:Fin 2)
  have h := qCocycle_relation3 S a closed (qSelect S f s)
  simp only [qSelect_comp] at h
  have e0 : SimplexCategory.δ (0:Fin 4) ≫ f = constantOrdinal 2 1 1 := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  have e1 : SimplexCategory.δ (1:Fin 4) ≫ f = SimplexCategory.σ (1:Fin 2) := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  have e2 : SimplexCategory.δ (2:Fin 4) ≫ f = SimplexCategory.σ (1:Fin 2) := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  have e3 : SimplexCategory.δ (3:Fin 4) ≫ f = SimplexCategory.σ (1:Fin 2) := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
  rw [e0,e1,e2,e3] at h
  linarith

/-- An explicit degree-one correction, evaluated on original singular
simplices. Its coboundary removes both degree-two degeneracies. -/
def normalizationPrimitive (S : SSet.{0}) (a : qCochain S 2) : qCochain S 1 :=
  operatorOfValues S 1 coeff
    (fun s => a.hom (chainGenerator S 2 (qSelect S (constantOrdinal 2 1 0) s)))

def normalizedTwo (S : SSet.{0}) (a : qCochain S 2) : qCochain S 2 :=
  a - (S.chainComplex coeff).d 2 1 ≫ normalizationPrimitive S a

theorem normalizationPrimitive_value (S : SSet.{0}) (a : qCochain S 2) (s : S _⦋1⦌) :
    qValue S 1 (normalizationPrimitive S a) s =
      qValue S 2 a (qSelect S (constantOrdinal 2 1 0) s) := by
  unfold qValue normalizationPrimitive
  rw [operatorOfValues_generator]

theorem normalizedTwo_closed (S : SSet.{0}) (a : qCochain S 2)
    (closed : (S.chainComplex coeff).d 3 2 ≫ a = 0) :
    (S.chainComplex coeff).d 3 2 ≫ normalizedTwo S a = 0 := by
  unfold normalizedTwo
  rw [Preadditive.comp_sub,←Category.assoc,HomologicalComplex.d_comp_d,zero_comp,closed,sub_zero]

theorem normalizedTwo_correction (S : SSet.{0}) (a : qCochain S 2) :
    a = normalizedTwo S a + (S.chainComplex coeff).d 2 1 ≫ normalizationPrimitive S a := by
  unfold normalizedTwo
  abel

theorem normalizedTwo_degenerate (S : SSet.{0}) (a : qCochain S 2)
    (closed : (S.chainComplex coeff).d 3 2 ≫ a = 0) (s : S _⦋1⦌) (i : Fin 2) :
    qValue S 2 (normalizedTwo S a) (qSelect S (SimplexCategory.σ i) s) = 0 := by
  have val : ∀ t : S _⦋2⦌, qValue S 2 (normalizedTwo S a) t =
      qValue S 2 a t - qValue S 2 ((S.chainComplex coeff).d 2 1 ≫ normalizationPrimitive S a) t := by
    intro t
    exact map_sub rationalCoefficientValue _ _
  rw [val,qValue_boundary]
  simp only [normalizationPrimitive_value,qSelect_comp]
  fin_cases i
  · have e0 : constantOrdinal 2 1 0 ≫ SimplexCategory.δ (0:Fin 3) ≫ SimplexCategory.σ (0:Fin 2) = constantOrdinal 2 1 0 := by
      apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
    have e1 : constantOrdinal 2 1 0 ≫ SimplexCategory.δ (1:Fin 3) ≫ SimplexCategory.σ (0:Fin 2) = constantOrdinal 2 1 0 := by
      apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
    have e2 : constantOrdinal 2 1 0 ≫ SimplexCategory.δ (2:Fin 3) ≫ SimplexCategory.σ (0:Fin 2) = constantOrdinal 2 1 0 := by
      apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
    norm_num [Fin.sum_univ_succ,e0,e1,e2]
    exact sub_eq_zero.mpr (qCocycle_degenerate_zero S a closed s)
  · have e0 : constantOrdinal 2 1 0 ≫ SimplexCategory.δ (0:Fin 3) ≫ SimplexCategory.σ (1:Fin 2) = constantOrdinal 2 1 1 := by
      apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
    have e1 : constantOrdinal 2 1 0 ≫ SimplexCategory.δ (1:Fin 3) ≫ SimplexCategory.σ (1:Fin 2) = constantOrdinal 2 1 0 := by
      apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
    have e2 : constantOrdinal 2 1 0 ≫ SimplexCategory.δ (2:Fin 3) ≫ SimplexCategory.σ (1:Fin 2) = constantOrdinal 2 1 0 := by
      apply SimplexCategory.Hom.ext; ext j; fin_cases j <;> rfl
    norm_num [Fin.sum_univ_succ,e0,e1,e2]
    exact sub_eq_zero.mpr (qCocycle_degenerate_one S a closed s)

#print axioms normalizedTwo_degenerate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
