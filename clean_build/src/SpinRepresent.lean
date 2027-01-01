import SpinLie
import PlaneEntries

noncomputable section

open scoped ContDiff BigOperators Matrix

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

private def spinEntry (p : Fin 6) : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (diracPairSecond p)).comp
    (ContinuousLinearMap.apply ℝ Plane (unit (diracPairFirst p)))

private theorem spinEntry_apply (p : Fin 6) (M : Plane →L[ℝ] Plane) :
    spinEntry p M = planeMatrix M (diracPairSecond p) (diracPairFirst p) := rfl

private theorem planeMatrix_toEuclidean (P : Spin) :
    planeMatrix (Matrix.toEuclideanLin P).toContinuousLinearMap = P := by
  ext i j
  change (P *ᵥ (unit j).ofLp) i = P i j
  have hUnit : (unit j).ofLp = Pi.single j (1 : ℝ) := by
    funext k
    change EuclideanSpace.single j (1 : ℝ) k = (Pi.single j 1 : Fin 4 → ℝ) k
    rw [EuclideanSpace.single_apply, Pi.single_apply]
  rw [hUnit, Matrix.mulVec_single]
  simp [Matrix.col]

def spinRep : (Plane →L[ℝ] Plane) →L[ℝ] (Plane →L[ℝ] Plane) :=
  ∑ p : Fin 6, (spinEntry p).smulRight (Matrix.toEuclideanLin (T p)).toContinuousLinearMap

theorem planeMatrix_spinRep (M : Plane →L[ℝ] Plane) :
    planeMatrix (spinRep M) = spinAction (planeMatrix M) := by
  simp only [spinRep, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    planeMatrix_sum, planeMatrix_smul, planeMatrix_toEuclidean, spinEntry_apply, spinAction]

theorem spinRep_skew (M : Plane →L[ℝ] Plane) : (spinRep M).adjoint = -spinRep M := by
  apply planeMatrix_injective
  rw [planeMatrix_adjoint, planeMatrix_neg, planeMatrix_spinRep, spinAction_skew]

theorem spinRep_bracket (M N : Plane →L[ℝ] Plane) (hM : M.adjoint = -M) (hN : N.adjoint = -N) :
    spinRep (M * N - N * M) = spinRep M * spinRep N - spinRep N * spinRep M := by
  have hMt : (planeMatrix M)ᵀ = -planeMatrix M := by
    rw [← planeMatrix_adjoint, hM, planeMatrix_neg]
  have hNt : (planeMatrix N)ᵀ = -planeMatrix N := by
    rw [← planeMatrix_adjoint, hN, planeMatrix_neg]
  apply planeMatrix_injective
  simp only [planeMatrix_spinRep, planeMatrix_sub, planeMatrix_mul,
    spinAction_bracket _ _ hMt hNt]

def targetConn (B : Connection Plane) : Connection Plane :=
  fun x => spinRep.comp (B x)

theorem targetConn_smooth (B : Connection Plane) (U : Set Plane) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (targetConn B) U :=
  ContDiffOn.clm_comp (g := fun _ : Plane => spinRep) contDiffOn_const hB

theorem targetConn_curvature (B : Connection Plane) (x : Plane) (hB : DifferentiableAt ℝ B x)
    (v w : Plane) (hv : (B x v).adjoint = -B x v) (hw : (B x w).adjoint = -B x w) :
    connectionField (targetConn B) x v w = spinRep (connectionField B x v w) := by
  have hd0 : HasFDerivAt (fun _ : Plane => spinRep)
      (0 : Plane →L[ℝ] (Plane →L[ℝ] Plane) →L[ℝ] (Plane →L[ℝ] Plane)) x :=
    hasFDerivAt_const spinRep x
  have hd := (hd0.clm_comp hB.hasFDerivAt).fderiv
  simp only [ContinuousLinearMap.comp_zero, add_zero] at hd
  have hdApply (u s : Plane) :
      fderiv ℝ (targetConn B) x u s = spinRep (fderiv ℝ B x u s) := by
    unfold targetConn
    rw [hd] <;> rfl
  unfold connectionField
  rw [hdApply v w, hdApply w v]
  change (spinRep (fderiv ℝ B x v w) - spinRep (fderiv ℝ B x w v)) +
    (spinRep (B x v) * spinRep (B x w) - spinRep (B x w) * spinRep (B x v)) = _
  rw [← spinRep_bracket (B x v) (B x w) hv hw]
  simp only [map_add, map_sub]

#print axioms spinRep
#print axioms planeMatrix_spinRep
#print axioms spinRep_skew
#print axioms spinRep_bracket
#print axioms targetConn
#print axioms targetConn_smooth
#print axioms targetConn_curvature

end Knot036.Chart
