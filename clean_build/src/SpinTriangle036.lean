import TriangleTrace036
import FrameTwin036
import TraceAtAxis036

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 13500
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false

open Set
open scoped Matrix Kronecker BigOperators ContDiff

namespace Knot036.Chart

open Gaussian

private theorem triangle_alternation (A : Plane →L[ℝ] Plane →L[ℝ] FlatOp)
    (e f : Plane) (a b u v : ℝ) :
    A (a • e + b • f) (u • e + v • f) - A (u • e + v • f) (a • e + b • f) =
      (a * v - b * u) • (A e f - A f e) := by
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_add, smul_smul, smul_sub, sub_smul]
  module

private theorem triangle_field_scale (C : FibreConn) (y e f : Plane) (a b u v : ℝ) :
    connectionField C y (a • e + b • f) (u • e + v • f) =
      (a * v - b * u) • connectionField C y e f := by
  let mult : FlatOp →L[ℝ] FlatOp →L[ℝ] FlatOp :=
    ContinuousLinearMap.compL ℝ Fibre Fibre Fibre
  let pre := (ContinuousLinearMap.compL ℝ Plane FlatOp FlatOp).flip (C y)
  let A : Plane →L[ℝ] Plane →L[ℝ] FlatOp :=
    fderiv ℝ C y + pre.comp (mult.comp (C y))
  have hAlt (x z : Plane) : connectionField C y x z = A x z - A z x := by
    change (fderiv ℝ C y x z - fderiv ℝ C y z x) + (C y x * C y z - C y z * C y x) =
      (fderiv ℝ C y x z + C y x * C y z) - (fderiv ℝ C y z x + C y z * C y x)
    abel
  simp only [hAlt]
  exact triangle_alternation A e f a b u v

private theorem triangle_trace_scale (H F : FlatOp) (t : ℝ) :
    flatTr (H * (t • F)) = t * flatTr (H * F) := by
  have h : H * (t • F) = t • (H * F) := by
    apply ContinuousLinearMap.ext
    intro z
    simp
  rw [h, map_smul, smul_eq_mul]

private theorem complete_triangle (C D : FibreConn) (H : FlatOp) (y e f : Plane)
    (a b u v t : ℝ)
    (ht : flatTr (H * connectionField C y e f) - flatTr (H * connectionField D y e f) = t) :
    flatTr (H * connectionField C y (a • e + b • f) (u • e + v • f)) -
      flatTr (H * connectionField D y (a • e + b • f) (u • e + v • f)) =
      (a * v - b * u) * t := by
  rw [triangle_field_scale C y e f,triangle_field_scale D y e f]
  rw [triangle_trace_scale,triangle_trace_scale,← mul_sub,ht]

theorem FrameFacts.triangle_value {W : Set Plane} {R : Plane → Frame4}
    {Γ : TangentConn} {h : Plane → ℝ} {K : Connection RGB}
    (d : FrameFacts W R Γ h) (hk : ContDiffOn ℝ ∞ K W) (y : Plane) (hy : y ∈ W)
    (H : FlatOp) (L : Hue) (c s : ℝ) (hH : fibreMatrix H = rot c s ⊗ₖ L)
    (a b u v : ℝ) :
    let M := curvatureSix (spinRiemann (frameConn Γ R) (R y) y)
    let p := a • R y (unit 2) + b • R y (unit 3)
    let q := u • R y (unit 2) + v • R y (unit 3)
    flatTr (H * connectionField (srcConn R Γ h K) y p q) -
      flatTr (H * connectionField (tgtConn R Γ h K) y p q) =
      (a * v - b * u) * (2 * s * M 3 0 * L.trace) := by
  let M := curvatureSix (spinRiemann (frameConn Γ R) (R y) y)
  let e : Plane := R y (unit 2)
  let f : Plane := R y (unit 3)
  let Ω : TangentMat := connectionField (frameConn Γ R) y e f
  let Z : Hue := colourMatrix (connectionField K y e f)
  let Fs : FlatOp := connectionField (srcConn R Γ h K) y e f
  let Ft : FlatOp := connectionField (tgtConn R Γ h K) y e f
  have hSkew : (planeMatrix Ω)ᵀ = -planeMatrix Ω := (d.symmetry y hy).1 2 3
  have hSource : planeMatrix Ω = ∑ q, M 3 q • Gaussian.P q := skew_expand _ hSkew
  have hTarget : spinAction (planeMatrix Ω) = ∑ q, M 3 q • Gaussian.T q := rfl
  have hFs : fibreMatrix Fs = (∑ q, M 3 q • Gaussian.P q) ⊗ₖ (1 : Hue) +
      (1 : Spin) ⊗ₖ Z := by
    change fibreMatrix (connectionField (srcConn R Γ h K) y e f) = _
    rw [d.source_field hk y hy e f, fibreMatrix_add, fibreMatrix_spinLift, fibreMatrix_spread]
    change planeMatrix Ω ⊗ₖ (1 : Hue) + (1 : Spin) ⊗ₖ Z = _
    rw [hSource]
  have hFt : fibreMatrix Ft = (∑ q, M 3 q • Gaussian.T q) ⊗ₖ (1 : Hue) +
      (1 : Spin) ⊗ₖ Z := by
    change fibreMatrix (connectionField (tgtConn R Γ h K) y e f) = _
    rw [d.target_field hk y hy e f, fibreMatrix_add, fibreMatrix_spinLift, fibreMatrix_spread,
      planeMatrix_spinRep]
    change spinAction (planeMatrix Ω) ⊗ₖ (1 : Hue) + (1 : Spin) ⊗ₖ Z = _
    rw [hTarget]
  have hTrace : flatTr (H * Fs) - flatTr (H * Ft) = 2 * s * M 3 0 * L.trace := by
    calc
      _ = flatTr (H * (Fs - Ft)) := by rw [mul_sub, map_sub]
      _ = _ := by
        rw [flatTr_apply, fibreMatrix_mul, hH, fibreMatrix_sub, hFs, hFt]
        exact absolute_triangle_trace M L Z c s
  k036_done complete_triangle (srcConn R Γ h K) (tgtConn R Γ h K) H y e f a b u v
    (2*s*M 3 0*L.trace) hTrace

#print axioms FrameFacts.triangle_value

end Knot036.Chart
