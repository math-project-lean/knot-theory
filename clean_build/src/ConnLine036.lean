import LaplaceData036
import FieldJet

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000

open Filter
open Set
open Topology
open scoped ContDiff Matrix BigOperators

namespace Knot036.Chart

open Gaussian

variable {G : MetricArray} {β : DriftArray} {C : FibreConn} {W : Set Plane}

theorem connLine_smooth (hW : IsOpen W) (h0 : (0 : Plane) ∈ W)
    (hs : smoothData G β C W) (k : Fin 4) : ContDiffAt ℝ ∞ (connLine G C k) 0 := by
  have hLine : ContDiffOn ℝ ∞ (connLine G C k) W :=
    ContDiffOn.sum (fun j _ => (hs.1 k j).smul (hs.2.2.clm_apply contDiffOn_const))
  exact hLine.contDiffAt (hW.mem_nhds h0)

theorem connLine_zero (G : MetricArray) (C : FibreConn) (hG : standardMetric G) (k : Fin 4) :
    connLine G C k 0 = C 0 (unit k) := by
  unfold connLine
  rw [Fintype.sum_eq_single k]
  · simp [hG k k]
  · intro j hj
    simp [hG k j, Ne.symm hj]

theorem connLine_deriv (hW : IsOpen W) (h0 : (0 : Plane) ∈ W)
    (hs : smoothData G β C W) (hG : standardMetric G) (k : Fin 4) (v : Plane) :
    fderiv ℝ (connLine G C k) 0 v =
      (∑ j, fderiv ℝ (G k j) 0 v • C 0 (unit j)) + fderiv ℝ C 0 v (unit k) := by
  have hNear := hW.mem_nhds h0
  have hdG (j : Fin 4) : DifferentiableAt ℝ (G k j) 0 :=
    ((hs.1 k j).contDiffAt hNear).differentiableAt (by simp)
  have hdC : DifferentiableAt ℝ C 0 := (hs.2.2.contDiffAt hNear).differentiableAt (by simp)
  have hEval (j : Fin 4) := hdC.hasFDerivAt.clm_apply (hasFDerivAt_const (unit j) (0:Plane))
  have hTerm (j : Fin 4) (_ : j ∈ (Finset.univ : Finset (Fin 4))) :
      DifferentiableAt ℝ (fun y => G k j y • C y (unit j)) 0 :=
    ((hdG j).hasFDerivAt.smul (hEval j)).differentiableAt
  have hRead (j : Fin 4) :
      fderiv ℝ (fun y => G k j y • C y (unit j)) 0 v =
        fderiv ℝ (G k j) 0 v • C 0 (unit j) + G k j 0 • fderiv ℝ C 0 v (unit j) := by
    have h := congrArg (fun L : Plane →L[ℝ] FlatOp => L v)
      ((hdG j).hasFDerivAt.smul (hEval j)).fderiv
    simp only [ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,zero_add,add_zero] at h
    change fderiv ℝ (fun y => G k j y • C y (unit j)) 0 v =
      G k j 0 • fderiv ℝ C 0 v (unit j) + fderiv ℝ (G k j) 0 v • C 0 (unit j) at h
    exact h.trans (add_comm _ _)
  have hDiag : (∑ j, G k j 0 • fderiv ℝ C 0 v (unit j)) = fderiv ℝ C 0 v (unit k) := by
    rw [Fintype.sum_eq_single k]
    · simp [hG k k]
    · intro j hj
      simp [hG k j, Ne.symm hj]
  unfold connLine
  rw [fderiv_fun_sum hTerm, ContinuousLinearMap.sum_apply]
  simp only [hRead, Finset.sum_add_distrib, hDiag]

private theorem metricJet_one (G : MetricArray) (k j : Fin 4)
    (hG : DifferentiableAt ℝ (G k j) (0 : Plane)) :
    metricJet G 1 k j = ∑ l, MvPolynomial.C (fderiv ℝ (G k j) 0 (unit l)) * MvPolynomial.X l := by
  have hG' : HasFDerivAt (G k j) (fderiv ℝ (G k j) 0) (rectPlane 0) := by
    simpa only [map_zero] using hG.hasFDerivAt
  have hd :
      fderiv ℝ (fun z : Rect => G k j (rectPlane z) - (if k = j then 1 else 0)) 0 =
        (fderiv ℝ (G k j) 0).comp rectPlane.toContinuousLinearMap :=
    ((hG'.comp 0 rectPlane.toContinuousLinearMap.hasFDerivAt).sub_const
      (if k = j then 1 else 0)).fderiv
  simp only [metricJet, homogeneous_one, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, rect_unit]

theorem connLine_first (hW : IsOpen W) (h0 : (0 : Plane) ∈ W)
    (hs : smoothData G β C W) (hG : standardMetric G) (i l : Row) (k : Fin 4) :
    fieldJet 1 (connLine G C k) i l =
      connDrift (metricJet G 1) (connMatrix C) (connDerivative C) i l k := by
  have hEntry (p : Fin 4) :
      fibreMatrix (fderiv ℝ (connLine G C k) 0 (unit p)) i l =
        (∑ j, fderiv ℝ (G k j) 0 (unit p) * connMatrix C j i l) + connDerivative C p k i l := by
    rw [connLine_deriv hW h0 hs hG k (unit p)]
    simp only [fibreMatrix_add, fibreMatrix_sum, fibreMatrix_smul, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, connMatrix, connDerivative]
  have hMetric (j : Fin 4) :
      metricJet G 1 k j = ∑ p, MvPolynomial.C (fderiv ℝ (G k j) 0 (unit p)) * MvPolynomial.X p :=
    metricJet_one G k j (((hs.1 k j).contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp))
  have hMixed :
      (∑ p, MvPolynomial.C (∑ j, fderiv ℝ (G k j) 0 (unit p) * connMatrix C j i l) *
        MvPolynomial.X p) = wmixed (metricJet G 1) (connMatrix C) i l k := by
    simp only [wmixed, hMetric, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun p _ => mul_right_comm _ _ _))
  rw [Knot036.Chart.fieldJet_one (connLine_smooth hW h0 hs k) i l]
  simp only [hEntry, map_add, add_mul, Finset.sum_add_distrib, hMixed, connDrift]

#print axioms connLine_smooth
#print axioms connLine_zero
#print axioms connLine_deriv
#print axioms connLine_first

end Knot036.Chart

end
