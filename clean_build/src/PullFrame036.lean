import DiracData036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Set
open Topology
open scoped ContDiff

namespace Knot036.Chart

theorem frameCompatible_pull (r : Plane → TangentMat) (B Γ : TangentConn)
    (R : Frame4) (y : Plane) (U W : Set Plane) (hU : IsOpen U)
    (hr : ContDiffOn ℝ ∞ r U) (hf : frameCompatible r B Γ U)
    (hm : ∀ x ∈ W, y + R x ∈ U) :
    frameCompatible (pullFrame r R y) (pullForm B R y) (pullChrist Γ R y) W := by
  intro x hx v
  let T := R.toContinuousLinearMap
  let I := R.symm.toContinuousLinearMap
  let shift : Plane → Plane := fun s => y + R s
  let z := shift x
  let post := ContinuousLinearMap.compL ℝ Plane Plane Plane I
  have hShift : HasFDerivAt shift T x := T.hasFDerivAt.const_add y
  have hrd : DifferentiableAt ℝ r z :=
    (hr.contDiffAt (hU.mem_nhds (hm x hx))).differentiableAt (by simp)
  have hFun : fderiv ℝ (pullFrame r R y) x = post.comp ((fderiv ℝ r z).comp T) :=
    (post.hasFDerivAt.comp x (hrd.hasFDerivAt.comp x hShift)).fderiv
  have hDeriv : fderiv ℝ (pullFrame r R y) x v = I * fderiv ℝ r z (R v) := by
    rw [hFun] <;> rfl
  have hInv : T * I = 1 := by
    apply ContinuousLinearMap.ext
    intro w
    exact R.apply_symm_apply w
  have hCancel : T * (I * r z) = r z := by
    rw [← mul_assoc, hInv, one_mul]
  have hProd : (I * (Γ z (R v) * T)) * (I * r z) = I * (Γ z (R v) * r z) := by
    rw [mul_assoc, mul_assoc, hCancel]
  change fderiv ℝ (pullFrame r R y) x v =
    (I * r z) * B z (R v) - (I * (Γ z (R v) * T)) * (I * r z)
  rw [hDeriv, hf z (hm x hx) (R v), mul_sub, hProd, mul_assoc]

theorem symmetricConn_pull (Γ : TangentConn) (R : Frame4) (y : Plane) (U W : Set Plane)
    (hs : symmetricConn Γ U) (hm : ∀ x ∈ W, y + R x ∈ U) :
    symmetricConn (pullChrist Γ R y) W := by
  intro x hx v w
  change R.symm (Γ (y + R x) (R v) (R w)) = R.symm (Γ (y + R x) (R w) (R v))
  exact congrArg R.symm (hs (y + R x) (hm x hx) (R v) (R w))

theorem pullFrame_smooth (r : Plane → TangentMat) (R : Frame4) (y : Plane) (U W : Set Plane)
    (hr : ContDiffOn ℝ ∞ r U) (hm : ∀ x ∈ W, y + R x ∈ U) :
    ContDiffOn ℝ ∞ (pullFrame r R y) W := by
  have hShift : ContDiff ℝ ∞ (fun x : Plane => y + R x) :=
    contDiff_const.add R.toContinuousLinearMap.contDiff
  have hR : ContDiffOn ℝ ∞ (fun x => r (y + R x)) W := hr.comp hShift.contDiffOn hm
  have hInv : ContDiffOn ℝ ∞ (fun _ : Plane => R.symm.toContinuousLinearMap) W := contDiffOn_const
  exact hInv.clm_comp hR

theorem pullChrist_smooth (Γ : TangentConn) (R : Frame4) (y : Plane) (U W : Set Plane)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hm : ∀ x ∈ W, y + R x ∈ U) :
    ContDiffOn ℝ ∞ (pullChrist Γ R y) W := by
  let pre := (ContinuousLinearMap.compL ℝ Plane Plane Plane).flip R.toContinuousLinearMap
  let post := ContinuousLinearMap.compL ℝ Plane Plane Plane R.symm.toContinuousLinearMap
  have hShift : ContDiff ℝ ∞ (fun x : Plane => y + R x) :=
    contDiff_const.add R.toContinuousLinearMap.contDiff
  have hG : ContDiffOn ℝ ∞ (fun x => Γ (y + R x)) W := hΓ.comp hShift.contDiffOn hm
  have hT : ContDiffOn ℝ ∞ (fun _ : Plane => R.toContinuousLinearMap) W := contDiffOn_const
  have hIn : ContDiffOn ℝ ∞ (pullForm Γ R y) W := hG.clm_comp hT
  have hPre : ContDiffOn ℝ ∞ (fun _ : Plane => pre) W := contDiffOn_const
  have hPost : ContDiffOn ℝ ∞ (fun _ : Plane => post) W := contDiffOn_const
  exact hPost.clm_comp (hPre.clm_comp hIn)

theorem spinCompatible_pull (σ : Fin 4 → FlatOp) (C D : FibreConn) (B : TangentConn)
    (R : Frame4) (y : Plane) (U W : Set Plane) (hs : spinCompatible σ C D B U)
    (hm : ∀ x ∈ W, y + R x ∈ U) :
    spinCompatible σ (pullForm C R y) (pullForm D R y) (pullForm B R y) W := by
  intro x hx v k
  exact hs (y + R x) (hm x hx) (R v) k

#print axioms frameCompatible_pull
#print axioms symmetricConn_pull
#print axioms pullFrame_smooth
#print axioms pullChrist_smooth
#print axioms spinCompatible_pull

end Knot036.Chart
