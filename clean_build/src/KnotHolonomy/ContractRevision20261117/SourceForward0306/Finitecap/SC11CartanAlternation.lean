import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11AlternatingOperators
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
open ContinuousAlternatingMap
theorem insertT_eval (a : FibreForm X (k+1)) (v : Fin k → X × ℝ) :
    insertT a v = a (Fin.cons (0,1) v) := rfl
theorem cartan_algebra (D : (X × ℝ) →L[ℝ] FibreForm X (k+1)) :
    alternatizeUncurryFin (insertT.comp D) + insertT (alternatizeUncurryFin D) = D (0,1) := by
  apply ContinuousAlternatingMap.ext; intro v
  simp only [ContinuousAlternatingMap.add_apply,insertT_eval,alternatizeUncurryFin_apply,ContinuousLinearMap.comp_apply]
  rw [Fin.sum_univ_succ (f := fun j : Fin ((k+1)+1) => _)]
  simp only [Fin.val_zero,pow_zero,one_zsmul,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,pow_succ, mul_neg_one, neg_smul]
  have h0 : (0 : Fin ((k+1)+1)).removeNth (Fin.cons ((0,1):X × ℝ) v : Fin ((k+1)+1) → X × ℝ) = v := by funext j; simp [Fin.removeNth]
  have hs (j : Fin (k+1)) : j.succ.removeNth (Fin.cons ((0,1):X × ℝ) v : Fin ((k+1)+1) → X × ℝ) = (Fin.cons (0,1) (j.removeNth v) : Fin (k+1) → X × ℝ) := by
    funext i; cases i using Fin.cases with
    | zero => simp [Fin.removeNth]
    | succ i => simp [Fin.removeNth]
  simp_rw [h0,hs]
  simp
#print axioms cartan_algebra
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
