import SpinLift036
import DiracData036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000

open Filter
open Topology
open scoped BigOperators Matrix

namespace Knot036.Chart

theorem read_residual (f : Plane → Plane →L[ℝ] RGB) (h : Plane → ℝ)
    (R : Plane → Frame4) (Γ : TangentConn) (v : Fibre) (z : Plane)
    (hf : DifferentiableAt ℝ f z) (hd : DifferentiableAt ℝ h z) (hh : h z ≠ 0)
    (hr : DifferentiableAt ℝ (frameMap R) z)
    (hs : ∀ u, (frameConn Γ R z u).adjoint = -frameConn Γ R z u)
    (he : ∀ᶠ x in 𝓝 z, ∀ k, h x • f x (R x (unit k)) = readCol k v)
    (u : Plane) (j : Fin 4) :
    h z • (fderiv ℝ f z u (R z (unit j)) - f z (Γ z u (R z (unit j)))) =
      readCol j (spinLift (frameConn Γ R z u) v + (-(h z)⁻¹ * fderiv ℝ h z u) • v) := by
  let B : TangentMat := frameConn Γ R z u
  have hPoint (k : Fin 4) : h z • f z (R z (unit k)) = readCol k v := he.self_of_nhds k
  have hFrame (r : Plane) : R z (B r) =
      fderiv ℝ (frameMap R) z u r + Γ z u (R z r) := by
    change R z (frameConn Γ R z u r) = _
    rw [frameConn_apply]
    change R z ((R z).symm (fderiv ℝ (frameMap R) z u r + Γ z u (R z r))) = _
    exact (R z).apply_symm_apply _
  have hFrameDer : HasFDerivAt (fun x => R x (unit j))
      ((ContinuousLinearMap.apply ℝ Plane (unit j)).comp (fderiv ℝ (frameMap R) z)) z :=
    (ContinuousLinearMap.apply ℝ Plane (unit j)).hasFDerivAt.comp z hr.hasFDerivAt
  have hScaled := hd.hasFDerivAt.smul (hf.hasFDerivAt.clm_apply hFrameDer)
  have hConst : (fun x => h x • f x (R x (unit j))) =ᶠ[𝓝 z] (fun _ => readCol j v) :=
    he.mono (fun _ hx => hx j)
  have hZero : fderiv ℝ (fun x => h x • f x (R x (unit j))) z = 0 :=
    (hConst.fderiv_eq (𝕜 := ℝ)).trans (hasFDerivAt_const (readCol j v) z).fderiv
  have hDer :
      h z • (f z (fderiv ℝ (frameMap R) z u (unit j)) + fderiv ℝ f z u (R z (unit j))) +
        fderiv ℝ h z u • f z (R z (unit j)) = 0 :=
    congrArg (fun L : Plane →L[ℝ] RGB => L u) (hScaled.fderiv.symm.trans hZero)
  have hDiff : h z • fderiv ℝ f z u (R z (unit j)) =
      -(fderiv ℝ h z u • f z (R z (unit j))) - h z • f z (fderiv ℝ (frameMap R) z u (unit j)) := by
    apply eq_sub_of_add_eq
    rw [add_comm]
    simpa only [smul_add] using eq_neg_of_add_eq_zero_left hDer

  let L : Plane →L[ℝ] RGB := h z • (f z).comp (frameMap R z)
  have hSlot (k : Fin 4) : L (unit k) = readCol k v := hPoint k
  have hBasis (r : Plane) : (∑ k : Fin 4, r k • unit k) = r := by
    simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr r
  have hCol : h z • f z (R z (B (unit j))) = ∑ k, planeMatrix B k j • readCol k v := by
    change L (B (unit j)) = _
    calc
      _ = L (∑ k : Fin 4, (B (unit j)) k • unit k) :=
        congrArg L (hBasis (B (unit j))).symm
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [map_smul, hSlot] <;> rfl
  have hSkew : B.adjoint = -B := hs u
  have hTranspose : (planeMatrix B)ᵀ = -(planeMatrix B) := by
    rw [← planeMatrix_adjoint, hSkew, planeMatrix_neg]
  have hEntry (k : Fin 4) : planeMatrix B k j = -planeMatrix B j k := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrArg (fun M : Spin => M j k) hTranspose
  have hSpin : -(h z • f z (R z (B (unit j)))) = readCol j (spinLift B v) := by
    rw [hCol, readCol_spinLift, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hEntry k, neg_smul, neg_neg]
  have hScale :
      (-(h z)⁻¹ * fderiv ℝ h z u) • readCol j v = -(fderiv ℝ h z u • f z (R z (unit j))) := by
    have hScalar : (-(h z)⁻¹ * fderiv ℝ h z u) * h z = -(fderiv ℝ h z u) := by
      field_simp [hh] <;> ring
    rw [← hPoint j, smul_smul, hScalar, neg_smul]
  change _ = readCol j (spinLift B v + (-(h z)⁻¹ * fderiv ℝ h z u) • v)
  calc
    _ = -(h z • f z (R z (B (unit j)))) - fderiv ℝ h z u • f z (R z (unit j)) := by
      rw [smul_sub, hDiff, hFrame, map_add, smul_add]
      abel
    _ = _ := by
      rw [sub_eq_add_neg, hSpin, map_add, map_smul, hScale]

#print axioms read_residual

end Knot036.Chart

end
