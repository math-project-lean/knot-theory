import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarCoordinateDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryOrientationMinor
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

theorem collarLinear4_det (w : EuclideanSpace ℝ (Fin 4)) :
    (collarLinear4 w).toLinearMap.det = w.ofLp 0 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
  let L := e.toLinearMap.comp ((collarLinear4 w).toLinearMap.comp e.symm.toLinearMap)
  let A := LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) L
  have ha (i j : Fin 4) : A i j = if j = 0 then w.ofLp i else if i = j then 1 else 0 := by
    simp [A,L,e,LinearMap.toMatrix_apply,collarLinear4,normalUnit4]
    fin_cases i <;> fin_cases j <;> simp
  have hzero (j : Fin 3) : A 0 j.succ = 0 := by rw [ha]; fin_cases j <;> simp
  have hminor : A.submatrix Fin.succ (0 : Fin 4).succAbove = 1 := by
    ext i j
    have hj : (0 : Fin 4).succAbove j = j.succ := by fin_cases j <;> rfl
    rw [Matrix.submatrix_apply,hj,ha]
    simp [Matrix.one_apply]
  have hd := normalFirstMatrix_det A hzero
  rw [hminor,Matrix.det_one,mul_one,ha] at hd
  have hm : A.det = L.det := LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4)) L
  have hc := LinearMap.det_conj (collarLinear4 w).toLinearMap e
  have hc' : L.det = (collarLinear4 w).toLinearMap.det := hc
  exact (hm.trans hc').symm.trans (by simpa using hd)

/-- The actual retained coordinate flow derivative has positive determinant
at its actual boundary initial point, using its actual inward speed. -/
theorem collarCoordinateFlow4_initial_det_positive
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hv : LipschitzWith K v) (hv1 : ContDiff ℝ 1 v)
    (q : EuclideanSpace ℝ (Fin 4)) (hq : q.ofLp 0 = 0)
    (hw : 0 < (v q).ofLp 0) :
    0 < (fderiv ℝ (collarCoordinateFlow4 v hv) q).toLinearMap.det := by
  rw [(collarCoordinateFlow4_hasFDerivAt v hv hv1 q hq).fderiv,collarLinear4_det]
  exact hw

#print axioms collarLinear4_det
#print axioms collarCoordinateFlow4_initial_det_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
