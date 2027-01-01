import P026TensorRules
import P026TensorSmooth
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite coefficient norms and true scalar tensor products.  The auxiliary
ℓ¹ norm is evaluated in the supplied full tangent frame.  It will only be
used as an intermediate estimate for the unchanged I02 squared coefficient
energy; it is not a replacement for that energy. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeTensorAlgebra
open P026TensorAllSlots
universe u v w w'
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type w} {κ : Type w'} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

def coefficientL1 {d : ℕ} (e : Fin d → E)
    (T : ContinuousMultilinearMap ℝ (fun _ : ι => E) V) : ℝ :=
  ∑ a : ι → Fin d, ‖T (fun j => e (a j))‖

theorem coefficientL1_nonneg {d : ℕ} (e : Fin d → E)
    (T : ContinuousMultilinearMap ℝ (fun _ : ι => E) V) :
    0 ≤ coefficientL1 e T := by
  classical
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coefficientL1_add_le {d : ℕ} (e : Fin d → E)
    (T U : ContinuousMultilinearMap ℝ (fun _ : ι => E) V) :
    coefficientL1 e (T+U) ≤ coefficientL1 e T + coefficientL1 e U := by
  classical
  unfold coefficientL1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => norm_add_le _ _

theorem coefficientL1_reindex {d : ℕ} (e : Fin d → E) (σ : ι ≃ κ)
    (T : ContinuousMultilinearMap ℝ (fun _ : ι => E) V) :
    coefficientL1 e (T.domDomCongr σ) = coefficientL1 e T := by
  classical
  unfold coefficientL1
  exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) _ _
    (fun _ => rfl)

def sumProduct
    (a : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ)
    (b : ContinuousMultilinearMap ℝ (fun _ : κ => E) V) :
    ContinuousMultilinearMap ℝ (fun _ : ι ⊕ κ => E) V :=
  (a.smulRight b).uncurrySum

@[simp] theorem sumProduct_apply
    (a : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ)
    (b : ContinuousMultilinearMap ℝ (fun _ : κ => E) V)
    (v : ι ⊕ κ → E) :
    sumProduct a b v = a (v ∘ Sum.inl) • b (v ∘ Sum.inr) := rfl

theorem coefficientL1_sumProduct {d : ℕ} (e : Fin d → E)
    (a : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ)
    (b : ContinuousMultilinearMap ℝ (fun _ : κ => E) V) :
    coefficientL1 e (sumProduct a b) = coefficientL1 e a * coefficientL1 e b := by
  classical
  unfold coefficientL1
  calc
    _ = ∑ z : (ι → Fin d) × (κ → Fin d),
        ‖a (fun j => e (z.1 j))‖ * ‖b (fun j => e (z.2 j))‖ := by
      refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (Fin d))
        (fun z : ι ⊕ κ → Fin d => ‖sumProduct a b (fun j => e (z j))‖)
        (fun z : (ι → Fin d) × (κ → Fin d) =>
          ‖a (fun j => e (z.1 j))‖ * ‖b (fun j => e (z.2 j))‖) ?_
      intro z
      simp only [sumProduct_apply, norm_smul]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum]

def product {p q : ℕ} (a : Tensor p E ℝ) (b : Tensor q E V) : Tensor (p+q) E V :=
  (sumProduct a b).domDomCongr finSumFinEquiv

@[simp] theorem product_apply {p q : ℕ} (a : Tensor p E ℝ) (b : Tensor q E V)
    (v : Fin (p+q) → E) :
    product a b v = a (fun i => v (Fin.castAdd q i)) • b (fun j => v (Fin.natAdd p j)) := rfl

theorem coefficientL1_product {d p q : ℕ} (e : Fin d → E)
    (a : Tensor p E ℝ) (b : Tensor q E V) :
    coefficientL1 e (product a b) = coefficientL1 e a * coefficientL1 e b := by
  rw [product, coefficientL1_reindex, coefficientL1_sumProduct]

def productL (p q : ℕ) : Tensor p E ℝ →L[ℝ] Tensor q E V →L[ℝ] Tensor (p+q) E V :=
  (ContinuousLinearMap.compL ℝ _ _ _
    ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E V finSumFinEquiv).toContinuousLinearEquiv
      |>.toContinuousLinearMap)).comp
    ((ContinuousLinearMap.compL ℝ _ _ _
      ((ContinuousMultilinearMap.currySumEquiv ℝ (Fin p) (Fin q) E V).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap)).comp
      (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin p => E) (Tensor q E V)))

@[simp] theorem productL_apply {p q : ℕ} (a : Tensor p E ℝ) (b : Tensor q E V) :
    productL (E := E) (V := V) p q a b = product a b := rfl

theorem product_smoothOn {p q : ℕ} {U : Set E}
    (a : E → Tensor p E ℝ) (b : E → Tensor q E V)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun z => product (a z) (b z)) U := by
  exact ((productL (E := E) (V := V) p q).contDiff.comp_contDiffOn ha).clm_apply hb

theorem product_hasFDerivAt {p q : ℕ}
    (a : E → Tensor p E ℝ) (b : E → Tensor q E V) (z : E)
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    HasFDerivAt (fun y => product (a y) (b y))
      (((productL (E := E) (V := V) p q).flip (b z)).comp (fderiv ℝ a z) +
        (productL (E := E) (V := V) p q (a z)).comp (fderiv ℝ b z)) z := by
  have hd := (productL (E := E) (V := V) p q).hasFDerivAt_of_bilinear
    ha.hasFDerivAt hb.hasFDerivAt
  change HasFDerivAt (fun y => product (a y) (b y))
    ((productL (E := E) (V := V) p q (a z)).comp (fderiv ℝ b z) +
      ((productL (E := E) (V := V) p q).flip (b z)).comp (fderiv ℝ a z)) z at hd
  simpa only [add_comm] using hd

#print axioms coefficientL1_product
#print axioms product_smoothOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeTensorAlgebra
end
