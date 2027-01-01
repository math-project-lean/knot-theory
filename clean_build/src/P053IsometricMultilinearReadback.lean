import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! Exact evaluation of an isometric colour map and every multilinear
tangent slot. The arguments remain arbitrary checked original maps. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 80000
namespace P053.IsometricMultilinearReadback
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem all_slots {q : ℕ} (B : W ≃ₗᵢ[ℝ] V)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) W)
    (J : E ≃L[ℝ] E) (v : Fin q → E) :
    B.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        (T.compContinuousLinearMap (fun _ => J.toContinuousLinearMap)) v =
      B (T (fun j => J (v j))) := rfl

#print axioms all_slots
end P053.IsometricMultilinearReadback
