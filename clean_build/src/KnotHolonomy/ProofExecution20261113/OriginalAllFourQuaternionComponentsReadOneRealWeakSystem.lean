import KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionTestReadsTheSignedPrincipalAndItsLowerTerm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open MeasureTheory
open scoped InnerProductSpace ContDiff Classical

open KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionTestReadsTheSignedPrincipalAndItsLowerTerm (read_scalar_test)

namespace KnotHolonomy.ProofExecution20261113.OriginalAllFourQuaternionComponentsReadOneRealWeakSystem

local notation "Q4" => Quaternion ℝ

private theorem contract_connection (b : OrthonormalBasis (Fin 4) ℝ Q4)
    (p : Fin 4 → ℝ) (v : Fin 4 → Q4) (r : Q4) :
    (∑ s, (∑ j, p j * ⟪b s, v j⟫_ℝ) * ⟪b s, r⟫_ℝ) =
      ∑ j, p j * ⟪r, v j⟫_ℝ := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (v j) r, ← b.sum_inner_mul_inner (v j) r, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc, real_inner_comm (v j) (b s)]

private theorem contract_row (b : OrthonormalBasis (Fin 4) ℝ Q4)
    (l a : Fin 4) (p : Fin 4 → ℝ) (v : Fin 4 → Q4) (r : Q4) (e : ℝ) :
    (∑ s, ((∑ j, p j * ⟪b s, v j⟫_ℝ) -
        (if a = 0 ∧ s = l then e else 0)) * ⟪b s, r⟫_ℝ) =
      (∑ j, p j * ⟪r, v j⟫_ℝ) - (if a = 0 then e * ⟪b l, r⟫_ℝ else 0) := by
  simp only [sub_mul, Finset.sum_sub_distrib, contract_connection b p v r]
  by_cases ha : a = 0 <;> simp [ha, ite_mul]

theorem read_real_system :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → ∀ (R B C : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    let ν := volume.restrict U
    (∀ i, MemLp (R i) 2 ν) → (∀ i, ContinuousOn (B i) U) → (∀ i, ContinuousOn (C i) U) →
    ∀ (g : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ) (c : Fin 3 → Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ k i j, ContDiff ℝ ∞ (c k i j)) →
    let d := fun (j : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → ℝ) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) (q : (Quaternion ℝ)) => B j x * q - q * C j x
    let D := fun (j : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j x
    (∀ φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    let P := fun (a j i : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) =>
      Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
    ∀ b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ),
    let h := fun (l s a i : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) =>
      (∑ j, P a j i x * ⟪b s, L j x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    let X := fun (l i : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) => ⟪b l, R i x⟫_ℝ
    let f := fun (l a : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) => ∑ s, ∑ i, h l s a i x * X s i x
    ∀ (l a : Fin 4) (t : (EuclideanSpace ℝ (Fin 4)) → ℝ), ContDiff ℝ ∞ t → HasCompactSupport t →
    tsupport t ⊆ U → Integrable (fun x => t x * f l a x) volume ∧
    (∀ j i : Fin 4, Integrable (fun x => d j (fun z => P a j i z * t z) x * X l i x) volume) ∧
    (∫ x, t x * f l a x) =
      -(∑ j, ∑ i, ∫ x, d j (fun z => P a j i z * t z) x * X l i x) := by
  intro U hU R B C ν hR hB hC g c hg hc d L D heq P b h X f l a t ht hK hs
  let φ := fun x => t x • b l
  have hφ : ContDiff ℝ ∞ φ := ht.smul_const (b l)
  have hφK : HasCompactSupport φ := hK.smul_right (f' := fun _ => b l)
  have hφs : tsupport φ ⊆ U := (tsupport_smul_subset_left t (fun _ => b l)).trans hs
  have test := heq φ hφ hφK hφs
  have rows (k : Fin 3) :=
    read_scalar_test U hU R B C hR hB hC g (c k) hg (hc k) (b l) t ht hK hs
  have hf : f l a = fun x =>
      ∑ i, ((∑ j, P a j i x * ⟪R i x, L j x (b l)⟫_ℝ) -
        (if a = 0 then (∑ j, d j (P a j i) x) * X l i x else 0)) := by
    funext x
    dsimp only [f]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      contract_row b l a (fun j => P a j i x) (fun j => L j x (b l)) (R i x)
        (∑ j, d j (P a j i) x)
  rw [hf]
  cases a using Fin.cases with
  | zero =>
    simp only [P, Fin.cases_zero, ↓reduceIte]
    exact (rows 0).1 test.1
  | succ k =>
    simp only [P, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
    exact (rows k).2 (test.2 k)

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → ∀ (R B C : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)),
    let ν := volume.restrict U
    (∀ i, MemLp (R i) 2 ν) → (∀ i, ContinuousOn (B i) U) → (∀ i, ContinuousOn (C i) U) →
    ∀ (g : Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ) (c : Fin 3 → Fin 4 → Fin 4 → (EuclideanSpace ℝ (Fin 4)) → ℝ),
    (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ k i j, ContDiff ℝ ∞ (c k i j)) →
    let d := fun (j : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → ℝ) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) (q : (Quaternion ℝ)) => B j x * q - q * C j x
    let D := fun (j : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j x
    (∀ φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    let P := fun (a j i : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) =>
      Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
    ∀ b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ),
    let h := fun (l s a i : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) =>
      (∑ j, P a j i x * ⟪b s, L j x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    let X := fun (l i : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) => ⟪b l, R i x⟫_ℝ
    let f := fun (l a : Fin 4) (x : (EuclideanSpace ℝ (Fin 4))) => ∑ s, ∑ i, h l s a i x * X s i x
    ∀ (l a : Fin 4) (t : (EuclideanSpace ℝ (Fin 4)) → ℝ), ContDiff ℝ ∞ t → HasCompactSupport t →
    tsupport t ⊆ U → Integrable (fun x => t x * f l a x) volume ∧
    (∀ j i : Fin 4, Integrable (fun x => d j (fun z => P a j i z * t z) x * X l i x) volume) ∧
    (∫ x, t x * f l a x) =
      -(∑ j, ∑ i, ∫ x, d j (fun z => P a j i z * t z) x * X l i x) := read_real_system

end KnotHolonomy.ProofExecution20261113.OriginalAllFourQuaternionComponentsReadOneRealWeakSystem
