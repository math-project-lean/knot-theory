import OperatorSquare

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1100000

open scoped ContDiff BigOperators

namespace Knot036.Chart

local notation "e" i:arg => EuclideanSpace.single i (1 : ℝ)

def localPull (R : Plane ≃L[ℝ] Plane) (y : Plane) (f : Plane → Fibre) (z : Plane) : Fibre :=
  f (R.symm (z - y))

def changeA (A : FirstMatrix) (R : Plane ≃L[ℝ] Plane) (y : Plane) : FirstMatrix :=
  fun j x => ∑ i : Fin 4, R.symm (e i) j • A i (y + R x)

def changeB (B : ZeroMatrix) (R : Plane ≃L[ℝ] Plane) (y : Plane) : ZeroMatrix :=
  fun x => B (y + R x)

private theorem basis_sum (p : Plane) : (∑ j : Fin 4, p j • e j) = p := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr p

theorem change_operate (A : FirstMatrix) (B : ZeroMatrix) (R : Plane ≃L[ℝ] Plane)
    (y : Plane) (f : Plane → Fibre) (x : Plane) (hf : DifferentiableAt ℝ f x) :
    operate A B (localPull R y f) (y + R x) =
      operate (changeA A R y) (changeB B R y) f x := by
  let q : Plane → Plane := fun z => R.symm (z - y)
  have hPoint : q (y + R x) = x := by
    change R.symm (y + R x - y) = x
    rw [show y + R x - y = R x by abel, R.symm_apply_apply]
  have hQ : HasFDerivAt q R.symm.toContinuousLinearMap (y + R x) := by
    have hLinear :
        HasFDerivAt R.symm.toContinuousLinearMap R.symm.toContinuousLinearMap (y + R x) :=
      R.symm.toContinuousLinearMap.hasFDerivAt
    simpa only [q, map_sub, ContinuousLinearEquiv.coe_coe] using hLinear.sub_const (R.symm y)
  have hf' : DifferentiableAt ℝ f (q (y + R x)) := hPoint.symm ▸ hf
  have hDeriv : fderiv ℝ (localPull R y f) (y + R x) =
      (fderiv ℝ f x).comp R.symm.toContinuousLinearMap := by
    change fderiv ℝ (f ∘ q) (y + R x) = _
    rw [fderiv_comp _ hf' hQ.differentiableAt, hQ.fderiv, hPoint]
  have hSlot (i : Fin 4) :
      slotD i (localPull R y f) (y + R x) = ∑ j : Fin 4, R.symm (e i) j • slotD j f x := by
    calc
      _ = fderiv ℝ f x (R.symm (e i)) := by rw [slotD, hDeriv] <;> rfl
      _ = fderiv ℝ f x (∑ j : Fin 4, R.symm (e i) j • e j) :=
        congrArg (fderiv ℝ f x) (basis_sum (R.symm (e i))).symm
      _ = _ := by simp only [map_sum, map_smul, slotD]
  have hValue : localPull R y f (y + R x) = f x := congrArg f hPoint
  change B (y + R x) (localPull R y f (y + R x)) +
      ∑ i : Fin 4, A i (y + R x) (slotD i (localPull R y f) (y + R x)) =
    B (y + R x) (f x) + ∑ j : Fin 4,
      (∑ i : Fin 4, R.symm (e i) j • A i (y + R x)) (slotD j f x)
  rw [hValue]
  congr 1
  simp only [hSlot, map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]
  exact Finset.sum_comm

theorem change_oppA (A : FirstMatrix) (R : Plane ≃L[ℝ] Plane) (y : Plane) :
    changeA (oppA A) R y = oppA (changeA A R y) := by
  funext j x
  let adj : (Fibre →L[ℝ] Fibre) ≃ₗᵢ[ℝ] (Fibre →L[ℝ] Fibre) := ContinuousLinearMap.adjoint
  change (∑ i : Fin 4, R.symm (e i) j • (-adj (A i (y + R x)))) =
    -adj (∑ i : Fin 4, R.symm (e i) j • A i (y + R x))
  simp only [smul_neg, Finset.sum_neg_distrib, map_sum, map_smul]

theorem change_twice (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (R : Plane ≃L[ℝ] Plane) (y : Plane) (f : Plane → Fibre) (x : Plane)
    (hf : ContDiff ℝ ∞ f) (ha : ∀ j, DifferentiableAt ℝ (a j) (y + R x))
    (hb : DifferentiableAt ℝ b (y + R x)) :
    operate A B (operate a b (localPull R y f)) (y + R x) =
      operate (changeA A R y) (changeB B R y) (operate (changeA a R y) (changeB b R y) f) x := by
  let g := operate (changeA a R y) (changeB b R y) f
  have hRead (w : Plane) : operate a b (localPull R y f) (y + R w) = g w :=
    change_operate a b R y f w (hf.differentiable (by simp) w)
  have hPull : ContDiff ℝ ∞ (localPull R y f) :=
    hf.comp (R.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))
  have hPullDeriv : ContDiff ℝ ∞ (fderiv ℝ (localPull R y f)) := hPull.fderiv_right (by simp)
  have hInner : DifferentiableAt ℝ (operate a b (localPull R y f)) (y + R x) := by
    unfold operate
    apply (hb.clm_apply (hPull.differentiable (by simp) (y + R x))).add
    apply DifferentiableAt.fun_sum
    intro j _
    exact (ha j).clm_apply ((hPullDeriv.clm_apply contDiff_const).differentiable (by simp) (y + R x))
  have hForward : DifferentiableAt ℝ (fun w : Plane => y + R w) x :=
    (differentiableAt_const y).add R.toContinuousLinearMap.differentiableAt
  have hG : DifferentiableAt ℝ g x := by
    have hg : g = (operate a b (localPull R y f)) ∘ (fun w : Plane => y + R w) :=
      funext (fun w => (hRead w).symm)
    rw [hg]
    exact hInner.comp x hForward
  have hChange : operate a b (localPull R y f) = localPull R y g := by
    funext z
    have hz : y + R (R.symm (z - y)) = z := by rw [R.apply_symm_apply]; abel
    calc
      _ = operate a b (localPull R y f) (y + R (R.symm (z - y))) :=
        congrArg (operate a b (localPull R y f)) hz.symm
      _ = _ := hRead (R.symm (z - y))
  rw [hChange]
  exact change_operate A B R y g x hG

#print axioms localPull
#print axioms changeA
#print axioms changeB
#print axioms change_operate
#print axioms change_oppA
#print axioms change_twice

end Knot036.Chart
