import P043NativeTensorAlgebra

/-! Covariant differentiation of true scalar tensor products and arbitrary
slot reindexings.  Both connection terms and every Levi-Civita insertion are
retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeTensorAlgebra
open P026TensorAllSlots
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

def liftEquiv {p q : ℕ} (σ : Fin p ≃ Fin q) : Fin (p+1) ≃ Fin (q+1) :=
  (finSuccEquiv p).trans ((Equiv.optionCongr σ).trans (finSuccEquiv q).symm)

@[simp] theorem liftEquiv_zero {p q : ℕ} (σ : Fin p ≃ Fin q) :
    liftEquiv σ 0 = 0 := by simp [liftEquiv]

@[simp] theorem liftEquiv_succ {p q : ℕ} (σ : Fin p ≃ Fin q) (i : Fin p) :
    liftEquiv σ i.succ = (σ i).succ := by simp [liftEquiv]

theorem reindex_smoothOn {p q : ℕ} {U : Set E}
    (σ : Fin p ≃ Fin q) (T : E → Tensor p E V)
    (hT : ContDiffOn ℝ ∞ T U) :
    ContDiffOn ℝ ∞ (fun z => (T z).domDomCongr σ) U :=
  ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E V σ).toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp_contDiffOn hT

theorem derivative_reindex {p q : ℕ}
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    (σ : Fin p ≃ Fin q) (T : E → Tensor p E V) (z : E)
    (hT : DifferentiableAt ℝ T z) :
    derivative Γ A (fun y => (T y).domDomCongr σ) z =
      (derivative Γ A T z).domDomCongr (liftEquiv σ) := by
  classical
  let R : Tensor p E V →L[ℝ] Tensor q E V :=
    (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E V σ).toContinuousLinearEquiv.toContinuousLinearMap
  have hd : fderiv ℝ (fun y => (T y).domDomCongr σ) z = R.comp (fderiv ℝ T z) :=
    (R.hasFDerivAt.comp z hT.hasFDerivAt).fderiv
  ext v
  rw [derivative_apply, hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.domDomCongr_apply,
    derivative_apply, Function.comp_apply, liftEquiv_zero, liftEquiv_succ]
  change fderiv ℝ T z (v 0) (fun j => v (σ j).succ) +
      A z (v 0) (T z (fun j => v (σ j).succ)) -
      (∑ j : Fin q, T z (fun k => Function.update (Fin.tail v) j
        (Γ z (v 0) (v j.succ)) (σ k))) =
    fderiv ℝ T z (v 0) (fun j => v (σ j).succ) +
      A z (v 0) (T z (fun j => v (σ j).succ)) -
      (∑ j : Fin p, T z (Function.update (fun k => v (σ k).succ) j
        (Γ z (v 0) (v (σ j).succ))))
  congr 1
  refine (Fintype.sum_equiv σ _ _ ?_).symm
  intro j
  congr 1
  exact (Function.update_comp_eq_of_injective (Fin.tail v) σ.injective j
    (Γ z (v 0) (v (σ j).succ))).symm

def optionSumLeft (α β : Type*) : Option α ⊕ β ≃ Option (α ⊕ β) where
  toFun := fun x => match x with
    | .inl none => none
    | .inl (some a) => some (.inl a)
    | .inr b => some (.inr b)
  invFun := fun x => match x with
    | none => .inl none
    | some (.inl a) => .inl (some a)
    | some (.inr b) => .inr b
  left_inv := by intro x; rcases x with (_|a)|b <;> rfl
  right_inv := by intro x; rcases x with _|(_|_) <;> rfl

def optionSumRight (α β : Type*) : α ⊕ Option β ≃ Option (α ⊕ β) where
  toFun := fun x => match x with
    | .inl a => some (.inl a)
    | .inr none => none
    | .inr (some b) => some (.inr b)
  invFun := fun x => match x with
    | none => .inr none
    | some (.inl a) => .inl a
    | some (.inr b) => .inr (some b)
  left_inv := by intro x; rcases x with a|(_|b) <;> rfl
  right_inv := by intro x; rcases x with _|(_|_) <;> rfl

def leftInsert (p q : ℕ) : Fin ((p+1)+q) ≃ Fin ((p+q)+1) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (finSuccEquiv p) (Equiv.refl (Fin q))).trans
    ((optionSumLeft (Fin p) (Fin q)).trans
    ((Equiv.optionCongr finSumFinEquiv).trans (finSuccEquiv (p+q)).symm)))

def rightInsert (p q : ℕ) : Fin (p+(q+1)) ≃ Fin ((p+q)+1) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin p)) (finSuccEquiv q)).trans
    ((optionSumRight (Fin p) (Fin q)).trans
    ((Equiv.optionCongr finSumFinEquiv).trans (finSuccEquiv (p+q)).symm)))

@[simp] theorem leftInsert_zero (p q : ℕ) :
    leftInsert p q (Fin.castAdd q 0) = 0 := by
  simp [leftInsert, optionSumLeft]

@[simp] theorem leftInsert_left (p q : ℕ) (i : Fin p) :
    leftInsert p q (Fin.castAdd q i.succ) = (Fin.castAdd q i).succ := by
  simp [leftInsert, optionSumLeft]

@[simp] theorem leftInsert_right (p q : ℕ) (j : Fin q) :
    leftInsert p q (Fin.natAdd (p+1) j) = (Fin.natAdd p j).succ := by
  simp [leftInsert, optionSumLeft]

@[simp] theorem rightInsert_left (p q : ℕ) (i : Fin p) :
    rightInsert p q (Fin.castAdd (q+1) i) = (Fin.castAdd q i).succ := by
  simp [rightInsert, optionSumRight]

@[simp] theorem rightInsert_zero (p q : ℕ) :
    rightInsert p q (Fin.natAdd p 0) = 0 := by
  simp [rightInsert, optionSumRight]

@[simp] theorem rightInsert_right (p q : ℕ) (j : Fin q) :
    rightInsert p q (Fin.natAdd p j.succ) = (Fin.natAdd p j).succ := by
  simp [rightInsert, optionSumRight]

theorem product_update_left {p q : ℕ} (a : Tensor p E ℝ) (b : Tensor q E V)
    (v : Fin (p+q) → E) (i : Fin p) (w : E) :
    product a b (Function.update v (Fin.castAdd q i) w) =
      a (Function.update (fun k => v (Fin.castAdd q k)) i w) •
        b (fun k => v (Fin.natAdd p k)) := by
  classical
  rw [product_apply]
  congr 2
  · exact Function.update_comp_eq_of_injective v (Fin.castAdd_injective p q) i w
  · funext j
    apply Function.update_of_ne
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega

theorem product_update_right {p q : ℕ} (a : Tensor p E ℝ) (b : Tensor q E V)
    (v : Fin (p+q) → E) (j : Fin q) (w : E) :
    product a b (Function.update v (Fin.natAdd p j) w) =
      a (fun k => v (Fin.castAdd q k)) •
        b (Function.update (fun k => v (Fin.natAdd p k)) j w) := by
  classical
  rw [product_apply]
  congr 2
  · funext i
    apply Function.update_of_ne
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  · exact Function.update_comp_eq_of_injective v (Fin.natAdd_injective q p) j w

theorem derivative_product {p q : ℕ}
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    (a : E → Tensor p E ℝ) (b : E → Tensor q E V) (z : E)
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    derivative Γ A (fun y => product (a y) (b y)) z =
      (product (derivative Γ (0 : E → E →L[ℝ] ℝ →L[ℝ] ℝ) a z) (b z)).domDomCongr
        (leftInsert p q) +
      (product (a z) (derivative Γ A b z)).domDomCongr (rightInsert p q) := by
  classical
  ext v
  let va : Fin p → E := fun i => v (Fin.castAdd q i).succ
  let vb : Fin q → E := fun j => v (Fin.natAdd p j).succ
  have hla : (fun i : Fin (p+1) => v (leftInsert p q (Fin.castAdd q i))) =
      Fin.cons (v 0) va := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg v (leftInsert_zero p q)
    · exact congrArg v (leftInsert_left p q j)
  have hlb : (fun j : Fin q => v (leftInsert p q (Fin.natAdd (p+1) j))) = vb := by
    funext j
    exact congrArg v (leftInsert_right p q j)
  have hra : (fun i : Fin p => v (rightInsert p q (Fin.castAdd (q+1) i))) = va := by
    funext i
    exact congrArg v (rightInsert_left p q i)
  have hrb : (fun j : Fin (q+1) => v (rightInsert p q (Fin.natAdd p j))) =
      Fin.cons (v 0) vb := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact congrArg v (rightInsert_zero p q)
    · exact congrArg v (rightInsert_right p q i)
  have hl : ((product (derivative Γ (0 : E → E →L[ℝ] ℝ →L[ℝ] ℝ) a z) (b z)).domDomCongr
      (leftInsert p q)) v =
      derivative Γ (0 : E → E →L[ℝ] ℝ →L[ℝ] ℝ) a z (Fin.cons (v 0) va) • b z vb := by
    change derivative Γ (0 : E → E →L[ℝ] ℝ →L[ℝ] ℝ) a z
      (fun i => v (leftInsert p q (Fin.castAdd q i))) •
      b z (fun j => v (leftInsert p q (Fin.natAdd (p+1) j))) = _
    rw [hla,hlb]
  have hr : ((product (a z) (derivative Γ A b z)).domDomCongr (rightInsert p q)) v =
      a z va • derivative Γ A b z (Fin.cons (v 0) vb) := by
    change a z (fun i => v (rightInsert p q (Fin.castAdd (q+1) i))) •
      derivative Γ A b z (fun j => v (rightInsert p q (Fin.natAdd p j))) = _
    rw [hra,hrb]
  rw [ContinuousMultilinearMap.add_apply, hl, hr]
  rw [derivative_apply, (product_hasFDerivAt a b z ha hb).fderiv]
  rw [Fin.sum_univ_add]
  simp only [product_update_left, product_update_right]
  simp +unfoldPartialApp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, productL_apply, product_apply,
    Function.comp_apply, derivative_apply, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
    Fin.tail, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_add, add_zero]
  simp +unfoldPartialApp only [product_apply, Fin.tail,
    map_smul, add_smul, sub_smul, smul_add, smul_sub, Finset.sum_smul, Finset.smul_sum]
  abel

#print axioms derivative_reindex
#print axioms derivative_product
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeTensorAlgebra
end
