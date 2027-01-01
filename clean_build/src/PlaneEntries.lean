import TwistedMatrix
import PhysicalEntries

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

def planeMatrix (L : Plane →L[ℝ] Plane) : Spin :=
  Matrix.of fun i j => L (unit j) i

private def planeMatrixLinear : (Plane →L[ℝ] Plane) →ₗ[ℝ] Spin where
  toFun := planeMatrix
  map_add' L M := by
    ext i j
    rfl
  map_smul' r L := by
    ext i j
    rfl

theorem planeMatrix_add (L M : Plane →L[ℝ] Plane) :
    planeMatrix (L + M) = planeMatrix L + planeMatrix M :=
  planeMatrixLinear.map_add L M

theorem planeMatrix_sub (L M : Plane →L[ℝ] Plane) :
    planeMatrix (L - M) = planeMatrix L - planeMatrix M :=
  planeMatrixLinear.map_sub L M

theorem planeMatrix_smul (r : ℝ) (L : Plane →L[ℝ] Plane) :
    planeMatrix (r • L) = r • planeMatrix L :=
  planeMatrixLinear.map_smul r L

theorem planeMatrix_neg (L : Plane →L[ℝ] Plane) : planeMatrix (-L) = -planeMatrix L :=
  planeMatrixLinear.map_neg L

theorem planeMatrix_zero : planeMatrix (0 : Plane →L[ℝ] Plane) = (0 : Spin) :=
  planeMatrixLinear.map_zero

theorem planeMatrix_one : planeMatrix (1 : Plane →L[ℝ] Plane) = (1 : Spin) := by
  ext i j
  change EuclideanSpace.single j (1 : ℝ) i = (1 : Spin) i j
  rw [EuclideanSpace.single_apply, Matrix.one_apply]

theorem planeMatrix_sum {ι : Type*} (s : Finset ι) (L : ι → Plane →L[ℝ] Plane) :
    planeMatrix (∑ i ∈ s, L i) = ∑ i ∈ s, planeMatrix (L i) :=
  map_sum planeMatrixLinear L s

private theorem plane_basis_sum (v : Plane) : (∑ j : Fin 4, v j • unit j) = v := by
  simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

theorem planeMatrix_action (L : Plane →L[ℝ] Plane) (v : Plane) (i : Fin 4) :
    L v i = ∑ j : Fin 4, planeMatrix L i j * v j := by
  let Q : Plane →L[ℝ] ℝ := (EuclideanSpace.proj i).comp L
  change Q v = ∑ j : Fin 4, Q (unit j) * v j
  calc
    _ = Q (∑ j : Fin 4, v j • unit j) := congrArg Q (plane_basis_sum v).symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem planeMatrix_mul (L M : Plane →L[ℝ] Plane) :
    planeMatrix (L * M) = planeMatrix L * planeMatrix M := by
  ext i j
  rw [Matrix.mul_apply]
  exact planeMatrix_action L (M (unit j)) i

theorem planeMatrix_adjoint (L : Plane →L[ℝ] Plane) :
    planeMatrix L.adjoint = (planeMatrix L)ᵀ := by
  ext i j
  change (L.adjoint (unit j)) i = (L (unit i)) j
  calc
    _ = ⟪L.adjoint (unit j), unit i⟫_ℝ := by simp [unit, EuclideanSpace.inner_single_right]
    _ = ⟪unit j, L (unit i)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left L (unit i) (unit j)
    _ = _ := by simp [unit, EuclideanSpace.inner_single_left]

theorem planeMatrix_injective : Function.Injective planeMatrix := by
  intro L M h
  apply ContinuousLinearMap.ext
  intro v
  apply (WithLp.ext_iff 2).mpr
  funext i
  change L v i = M v i
  rw [planeMatrix_action L v i, planeMatrix_action M v i, h]

theorem plane_deriv (F : Plane → Plane →L[ℝ] Plane) (z v : Plane) (h : DifferentiableAt ℝ F z)
    (i j : Fin 4) :
    planeMatrix (fderiv ℝ F z v) i j = fderiv ℝ (fun y => planeMatrix (F y) i j) z v := by
  let entry : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Plane (unit j))
  have hEntry (L : Plane →L[ℝ] Plane) : entry L = planeMatrix L i j := rfl
  have hDeriv := (entry.hasFDerivAt.comp z h.hasFDerivAt).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, hEntry] using
    (congrArg (fun D : Plane →L[ℝ] ℝ => D v) hDeriv).symm

#print axioms planeMatrix
#print axioms planeMatrix_add
#print axioms planeMatrix_sub
#print axioms planeMatrix_smul
#print axioms planeMatrix_neg
#print axioms planeMatrix_mul
#print axioms planeMatrix_one
#print axioms planeMatrix_zero
#print axioms planeMatrix_adjoint
#print axioms planeMatrix_sum
#print axioms planeMatrix_injective
#print axioms planeMatrix_action
#print axioms plane_deriv

end Knot036.Chart
