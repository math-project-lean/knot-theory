import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08FirstHermitianTensor

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

variable {V W V' W' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup V'] [Module ℚ V'] [AddCommGroup W'] [Module ℚ W']

/-- Pullback of first-slot extension is the scalar extension of the
rational pullback. In particular a verified rational deck invariance
transfers to the literal complexified action, with no conjugation
of the deck map in the second slot. -/
theorem firstHermitianTensor_natural (B : V' →ₗ[ℚ] W' →ₗ[ℚ] ℚ)
    (D : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) (f : V →ₗ[ℚ] V') (g : W →ₗ[ℚ] W')
    (h : ∀ v w, B (f v) (g w) = D v w) (z : ℂ ⊗[ℚ] V) (w : ℂ ⊗[ℚ] W) :
    firstHermitianTensor B (f.baseChange ℂ z) (g.baseChange ℂ w) =
      firstHermitianTensor D z w := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add,LinearMap.add_apply,hz,hz']
  | tmul c v =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add,hw,hw']
    | tmul d w =>
      rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
        firstHermitianTensor_tmul,firstHermitianTensor_tmul,h]

#print axioms firstHermitianTensor_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
