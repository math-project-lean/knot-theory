import FrameFacts036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306



private theorem density_rank_trace (l : Plane →L[ℝ] ℝ) (v : Plane) :
    (planeMatrix (l.smulRight v)).trace = l v := by
  have hb : (∑ j : Fin 4, v j • unit j) = v := by
    simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  calc
    _ = ∑ j : Fin 4, l (unit j) * v j := rfl
    _ = l (∑ j : Fin 4, v j • unit j) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    _ = _ := congrArg l hb

private theorem density_frame_trace (F : Frame4) (P : TangentMat) :
    (∑ i : Fin 4, (F.symm (P (F (unit i)))) i) = (planeMatrix P).trace := by
  let A := F.toContinuousLinearMap
  let B := F.symm.toContinuousLinearMap
  have hInv : A * B = 1 := by
    apply ContinuousLinearMap.ext
    exact F.apply_symm_apply
  change (planeMatrix (B * (P * A))).trace = _
  calc
    _ = (planeMatrix ((P * A) * B)).trace := by
      rw [planeMatrix_mul B (P * A), planeMatrix_mul (P * A) B]
      exact Matrix.trace_mul_comm _ _
    _ = _ := by rw [mul_assoc, hInv, mul_one]

theorem density_trace {W : Set Plane} {R : Plane → Frame4} {Γ : TangentConn} {h : Plane → ℝ}
    (d : FrameFacts W R Γ h) (v : Plane → Plane) (z : Plane) (hz : z ∈ W)
    (hv : DifferentiableAt ℝ v z) :
    (planeMatrix (fderiv ℝ (fun x => h x ^ 2 • v x) z)).trace =
      h z ^ 2 * ∑ i : Fin 4,
        ((R z).symm (fderiv ℝ v z (R z (unit i)) + Γ z (R z (unit i)) (v z))) i := by
  obtain ⟨c, hc, hValue⟩ := d.value
  have hNear := d.domain.mem_nhds hz
  have hEvent : ∀ᶠ y in 𝓝 z, h y ^ 2 * (planeMatrix (frameMap R y)).det = c :=
    (d.domain.eventually_mem hz).mono (fun y hy => hValue y hy)
  have hd : DifferentiableAt ℝ h z := (d.half.contDiffAt hNear).differentiableAt (by simp)
  have hR : DifferentiableAt ℝ (frameMap R) z := (d.fr.contDiffAt hNear).differentiableAt (by simp)
  have hHalf := half_trace Γ R z hR (d.skew z hz) h hd (d.pos z hz) c hc hEvent (v z)
  let l := h z • fderiv ℝ h z + h z • fderiv ℝ h z
  have hh : HasFDerivAt (fun x => h x ^ 2) l z := by
    simp only [pow_two]
    exact hd.hasFDerivAt.mul hd.hasFDerivAt
  have hProd : fderiv ℝ (fun x => h x ^ 2 • v x) z =
      h z ^ 2 • fderiv ℝ v z + l.smulRight (v z) :=
    (hh.smul hv.hasFDerivAt).fderiv
  have hl : l (v z) = h z ^ 2 * (planeMatrix (Γ z (v z))).trace := by
    calc
      _ = h z * (2 * fderiv ℝ h z (v z)) := by
        simp only [l, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [hHalf]; ring
  have hSum :
      (∑ i : Fin 4, ((R z).symm (fderiv ℝ v z (R z (unit i)) + Γ z (R z (unit i)) (v z))) i) =
        (planeMatrix (fderiv ℝ v z + Γ z (v z))).trace := by
    calc
      _ = ∑ i : Fin 4, ((R z).symm ((fderiv ℝ v z + Γ z (v z)) (R z (unit i)))) i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [d.torsion z hz (R z (unit i)) (v z)] <;> rfl
      _ = _ := density_frame_trace (R z) (fderiv ℝ v z + Γ z (v z))
  rw [hProd, planeMatrix_add, Matrix.trace_add, planeMatrix_smul, Matrix.trace_smul,
    density_rank_trace, hl, hSum, planeMatrix_add, Matrix.trace_add]
  simp only [smul_eq_mul]
  ring

#print axioms density_trace

end Knot036.Chart

end
