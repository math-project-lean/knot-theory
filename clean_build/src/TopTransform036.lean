import FormFace036

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Knot036.Chart

theorem top_transform (b : PE 4) (f : Plane →L[ℝ] Plane) (v : Fin 4 → Plane) :
    b (fun j => f (v j)) = (LinearMap.det f.toLinearMap) • b v := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hReal (A : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ) :
      A (f.toLinearMap ∘ v) = LinearMap.det f.toLinearMap * A v := by
    have hEval (w : Fin 4 → Plane) : A w = A e * e.det w := by
      simpa only [AlternatingMap.smul_apply, smul_eq_mul] using
        congrArg (fun B : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ => B w) (A.eq_smul_basis_det e)
    calc
      _ = A e * e.det (f.toLinearMap ∘ v) := hEval _
      _ = LinearMap.det f.toLinearMap * A v := by
        rw [Module.Basis.det_comp, hEval v]
        exact mul_left_comm _ _ _
  apply Complex.ext
  · simp only [Complex.smul_re, smul_eq_mul]
    exact hReal (Complex.reCLM.toLinearMap.compAlternatingMap b.toAlternatingMap)
  · simp only [Complex.smul_im, smul_eq_mul]
    exact hReal (Complex.imCLM.toLinearMap.compAlternatingMap b.toAlternatingMap)

#print axioms top_transform

end Knot036.Tail
