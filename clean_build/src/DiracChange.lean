import DiracData036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set
open Topology
open scoped BigOperators ContDiff

namespace Knot036.Chart

private theorem pull_deriv036 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {x : Plane} {shift : Plane → Plane} {M : TangentMat}
    (h : DifferentiableAt ℝ f (shift x)) (hs : HasFDerivAt shift M x) :
    HasFDerivAt (fun s => f (shift s)) ((fderiv ℝ f (shift x)).comp M) x :=
  h.hasFDerivAt.comp x hs

section PullForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pullForm_smooth (C : Connection E) (R : Frame4) (y : Plane) (U W : Set Plane)
    (hC : ContDiffOn ℝ ∞ C U) (hmap : ∀ x ∈ W, y + R x ∈ U) :
    ContDiffOn ℝ ∞ (pullForm C R y) W := by
  let shift : Plane → Plane := fun x => y + R x
  let pre := (ContinuousLinearMap.compL ℝ Plane Plane (E →L[ℝ] E)).flip R.toContinuousLinearMap
  have hshift : ContDiff ℝ ∞ shift := contDiff_const.add R.toContinuousLinearMap.contDiff
  have hInput : ContDiffOn ℝ ∞ (fun x => C (shift x)) W :=
    hC.comp hshift.contDiffOn hmap
  exact hInput.clm_comp contDiffOn_const

theorem pullForm_curvature (C : Connection E) (R : Frame4) (y : Plane) (U W : Set Plane)
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C U) (hmap : ∀ x ∈ W, y + R x ∈ U)
    (x : Plane) (hx : x ∈ W) (v w : Plane) :
    connectionField (pullForm C R y) x v w = connectionField C (y + R x) (R v) (R w) := by
  let shift : Plane → Plane := fun s => y + R s
  let pre := (ContinuousLinearMap.compL ℝ Plane Plane (E →L[ℝ] E)).flip R.toContinuousLinearMap
  have hShift : HasFDerivAt shift R.toContinuousLinearMap x :=
    R.toContinuousLinearMap.hasFDerivAt.const_add y
  have hCd : DifferentiableAt ℝ C (shift x) :=
    (hC.contDiffAt (hU.mem_nhds (hmap x hx))).differentiableAt (by simp)
  have hInput : HasFDerivAt (fun s => C (shift s))
      ((fderiv ℝ C (shift x)).comp R.toContinuousLinearMap) x :=
    pull_deriv036 (E := Plane →L[ℝ] E →L[ℝ] E) (f := C) hCd hShift
  have hd := (hInput.clm_comp (hasFDerivAt_const R.toContinuousLinearMap x)).fderiv
  have hRead (r s : Plane) :
      fderiv ℝ (pullForm C R y) x r s = fderiv ℝ C (shift x) (R r) (R s) := by
    change fderiv ℝ (fun u => (C (shift u)).comp R.toContinuousLinearMap) x r s = _
    rw [hd]
    simp
  unfold connectionField
  rw [hRead v w, hRead w v] <;> rfl

end PullForm

private theorem dirac_unit_sum (v : Plane) : (∑ j : Fin 4, v j • unit j) = v := by
  simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

theorem changeDirac (a : FirstMatrix) (C : FibreConn) (R : Frame4) (y : Plane) :
    changeB (diracTerm a C) R y = diracTerm (changeA a R y) (pullForm C R y) := by
  funext x
  let z : Plane := y + R x
  let c (i j : Fin 4) : ℝ := R.symm (unit i) j
  have hBasis (i : Fin 4) : (∑ j, c i j • R (unit j)) = unit i := by
    calc
      _ = R (∑ j, c i j • unit j) := by simp only [map_sum, map_smul]
      _ = R (R.symm (unit i)) := congrArg R (dirac_unit_sum (R.symm (unit i)))
      _ = _ := R.apply_symm_apply (unit i)
  have hRead (i : Fin 4) : C z (unit i) = ∑ j, c i j • C z (R (unit j)) := by
    calc
      _ = C z (∑ j, c i j • R (unit j)) := congrArg (C z) (hBasis i).symm
      _ = _ := by simp only [map_sum, map_smul]
  change (∑ i, a i z * C z (unit i)) =
    ∑ j, (∑ i, c i j • a i z) * C z (R (unit j))
  simp only [hRead, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  apply ContinuousLinearMap.ext
  intro v
  simp

theorem changeFrameSymbol (σ : Fin 4 → FlatOp) (r : Plane → TangentMat)
    (R : Frame4) (y : Plane) :
    changeA (frameSymbol σ r) R y = frameSymbol σ (pullFrame r R y) := by
  funext k x
  let z : Plane := y + R x
  change (∑ i : Fin 4, R.symm (unit i) k • ∑ j : Fin 4, r z (unit j) i • σ j) =
    ∑ j : Fin 4, R.symm (r z (unit j)) k • σ j
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  exact congrArg (fun d : ℝ => d • σ j)
    (planeMatrix_action R.symm.toContinuousLinearMap (r z (unit j)) k).symm

#print axioms pullForm_smooth
#print axioms pullForm_curvature
#print axioms changeDirac
#print axioms changeFrameSymbol

end Knot036.Chart
