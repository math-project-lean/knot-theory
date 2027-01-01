import FrameFacts036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators RealInnerProductSpace
namespace Knot036.Chart
open Gaussian
open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306

def metricDual (R : Plane → Frame4) (α : ScalarForm) (z : Plane) : Plane :=
  R z (WithLp.toLp 2 (fun i => α z (R z (unit i))))

private def dualCoordinates (R : Plane → Frame4) (α : ScalarForm) (z : Plane) : Plane :=
  WithLp.toLp 2 (fun i => α z (R z (unit i)))

private theorem dual_basis_sum (v : Plane) : (∑ j : Fin 4, v j • unit j) = v := by
  simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

variable {W : Set Plane} {R : Plane → Frame4} {Γ : TangentConn} {h : Plane → ℝ}

private theorem dual_coordinates_smooth (d : FrameFacts W R Γ h)
    (α : ScalarForm) (ha : ContDiffOn ℝ ∞ α W) :
    ContDiffOn ℝ ∞ (dualCoordinates R α) W := by
  have hColumn (j : Fin 4) : ContDiffOn ℝ ∞ (fun z => R z (unit j)) W :=
    d.fr.clm_apply contDiffOn_const
  have hRead (j : Fin 4) : ContDiffOn ℝ ∞ (fun z => α z (R z (unit j))) W :=
    ha.clm_apply (hColumn j)
  have hSum : ContDiffOn ℝ ∞ (fun z => ∑ j : Fin 4, α z (R z (unit j)) • unit j) W :=
    ContDiffOn.sum (fun j _ => (hRead j).smul contDiffOn_const)
  exact hSum.congr (fun z _ => (dual_basis_sum (dualCoordinates R α z)).symm)

theorem metricDual_smooth (d : FrameFacts W R Γ h) (α : ScalarForm)
    (ha : ContDiffOn ℝ ∞ α W) : ContDiffOn ℝ ∞ (metricDual R α) W :=
  d.fr.clm_apply (dual_coordinates_smooth d α ha)

theorem dual_derivative (d : FrameFacts W R Γ h) (α : ScalarForm)
    (ha : ContDiffOn ℝ ∞ α W) (z : Plane) (hz : z ∈ W) (u : Plane) (i : Fin 4) :
    ((R z).symm (fderiv ℝ (metricDual R α) z u + Γ z u (metricDual R α z))) i =
      fderiv ℝ α z u (R z (unit i)) - α z (Γ z u (R z (unit i))) := by
  let q := dualCoordinates R α
  let B : TangentMat := frameConn Γ R z u
  let R' : TangentMat := fderiv ℝ (frameMap R) z u
  have hzW := d.domain.mem_nhds hz
  have hr : DifferentiableAt ℝ (frameMap R) z :=
    (d.fr.contDiffAt hzW).differentiableAt (by simp)
  have hq : DifferentiableAt ℝ q z :=
    ((dual_coordinates_smooth d α ha).contDiffAt hzW).differentiableAt (by simp)
  have hα : DifferentiableAt ℝ α z := (ha.contDiffAt hzW).differentiableAt (by simp)
  have hFrame (v : Plane) : R z (B v) = R' v + Γ z u (R z v) := by
    change R z (frameConn Γ R z u v) = _
    rw [frameConn_apply]
    exact (R z).apply_symm_apply _
  have hProduct := (hr.hasFDerivAt.clm_apply hq.hasFDerivAt).fderiv
  have hDerivative :
      fderiv ℝ (metricDual R α) z u = R z (fderiv ℝ q z u) + R' (q z) :=
    congrArg (fun L : TangentMat => L u) hProduct
  have hPulled :
      (R z).symm (fderiv ℝ (metricDual R α) z u + Γ z u (metricDual R α z)) =
        fderiv ℝ q z u + B (q z) := by
    rw [hDerivative]
    change (R z).symm (R z (fderiv ℝ q z u) + R' (q z) + Γ z u (R z (q z))) = _
    rw [add_assoc, ← hFrame (q z), ← map_add, (R z).symm_apply_apply]
  let proj : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have hProj := (proj.hasFDerivAt.comp z hq.hasFDerivAt).fderiv
  have hColumn : HasFDerivAt (fun x => R x (unit i))
      ((ContinuousLinearMap.apply ℝ Plane (unit i)).comp (fderiv ℝ (frameMap R) z)) z :=
    (ContinuousLinearMap.apply ℝ Plane (unit i)).hasFDerivAt.comp z hr.hasFDerivAt
  have hRead := (hα.hasFDerivAt.clm_apply hColumn).fderiv
  have hCoordinate :
      (fderiv ℝ q z u) i = α z (R' (unit i)) + fderiv ℝ α z u (R z (unit i)) :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L u) (hProj.symm.trans hRead)
  let A : Plane →L[ℝ] ℝ := (α z).comp (frameMap R z)
  have hBasis (j : Fin 4) : inner ℝ (q z) (unit j) = A (unit j) := by
    calc
      _ = q z j := by simp [unit, EuclideanSpace.inner_single_right]
      _ = _ := rfl
  have hDual (v : Plane) : inner ℝ (q z) v = A v := by
    calc
      _ = inner ℝ (q z) (∑ j : Fin 4, v j • unit j) :=
        congrArg (fun w : Plane => inner ℝ (q z) w) (dual_basis_sum v).symm
      _ = A (∑ j : Fin 4, v j • unit j) := by
        simp only [inner_sum, real_inner_smul_right, map_sum, map_smul, smul_eq_mul, hBasis]
      _ = _ := congrArg A (dual_basis_sum v)
  have hSkew : B.adjoint = -B := d.skew z hz u
  have hCancel : B (q z) i = -(α z (R z (B (unit i)))) := by
    calc
      _ = inner ℝ (B (q z)) (unit i) := by simp [unit, EuclideanSpace.inner_single_right]
      _ = inner ℝ (q z) (B.adjoint (unit i)) :=
        (ContinuousLinearMap.adjoint_inner_right B (q z) (unit i)).symm
      _ = A (B.adjoint (unit i)) := hDual _
      _ = _ := by rw [hSkew, ContinuousLinearMap.neg_apply, map_neg] <;> rfl
  calc
    _ = (fderiv ℝ q z u) i + B (q z) i := congrArg (fun v : Plane => v i) hPulled
    _ = _ := by
      rw [hCoordinate, hCancel, hFrame, map_add]
      abel

#print axioms metricDual
#print axioms metricDual_smooth
#print axioms dual_derivative

end Knot036.Chart
end
