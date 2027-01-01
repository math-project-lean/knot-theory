import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ChartPulse
import NormalColour

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContDiff

namespace Knot036.Chart

local notation "End" => (Plane →L[ℝ] Plane)

def frameMap (R : Plane → Frame4) (x : Plane) : End :=
  (R x).toContinuousLinearMap

def frameInv (R : Plane → Frame4) (x : Plane) : End :=
  (R x).symm.toContinuousLinearMap

def frameConn (Γ : Connection Plane) (R : Plane → Frame4) : Connection Plane :=
  fun x => (ContinuousLinearMap.compL ℝ Plane Plane Plane (frameInv R x)).comp
    (fderiv ℝ (frameMap R) x +
      ((ContinuousLinearMap.compL ℝ Plane Plane Plane).flip (frameMap R x)).comp (Γ x))

theorem frameConn_apply (Γ : Connection Plane) (R : Plane → Frame4) (x v : Plane) :
    frameConn Γ R x v = frameInv R x * (fderiv ℝ (frameMap R) x v + Γ x v * frameMap R x) :=
  rfl

private theorem frame_map_inv (R : Plane → Frame4) (x : Plane) :
    frameMap R x * frameInv R x = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (R x).apply_symm_apply v

private theorem frame_inv_map (R : Plane → Frame4) (x : Plane) :
    frameInv R x * frameMap R x = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (R x).symm_apply_apply v

private theorem frame_compatible (Γ : Connection Plane) (R : Plane → Frame4) (x v : Plane) :
    frameMap R x * frameConn Γ R x v = fderiv ℝ (frameMap R) x v + Γ x v * frameMap R x := by
  rw [frameConn_apply, ← mul_assoc, frame_map_inv, one_mul]

private theorem smcomp036 {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U : Set Plane} {g : Plane → A} (hg : ContDiffOn ℝ ∞ g U) (L : A →L[ℝ] B) :
    ContDiffOn ℝ ∞ (fun x => L (g x)) U := L.contDiff.comp_contDiffOn hg

theorem frameConn_smooth (Γ : Connection Plane) (R : Plane → Frame4) (U : Set Plane)
    (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U) (hRi : ContDiffOn ℝ ∞ (frameInv R) U) :
    ContDiffOn ℝ ∞ (frameConn Γ R) U := by
  let mul := ContinuousLinearMap.compL ℝ Plane Plane Plane
  let comp := ContinuousLinearMap.compL ℝ Plane End End
  have hDiff : ContDiffOn ℝ ∞ (fderiv ℝ (frameMap R)) U := by
    intro x hx
    exact ((hR.contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp)).contDiffWithinAt
  have hRight : ContDiffOn ℝ ∞ (fun x => mul.flip (frameMap R x)) U :=
    smcomp036 (B := End →L[ℝ] End) hR mul.flip
  have hMix : ContDiffOn ℝ ∞ (fun x => (mul.flip (frameMap R x)).comp (Γ x)) U :=
    hRight.clm_comp hΓ
  have hLeft : ContDiffOn ℝ ∞ (fun x => mul (frameInv R x)) U :=
    smcomp036 (B := End →L[ℝ] End) hRi mul
  exact hLeft.clm_comp (hDiff.add hMix)

private theorem frame_add_deriv {f g : Plane → End} (x v : Plane)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y + g y) x v = fderiv ℝ f x v + fderiv ℝ g x v := by
  rw [fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

private theorem frame_mul_deriv {f g : Plane → End} (x v : Plane)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y) x v = f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
  rw [fderiv_fun_mul' hf hg] <;> rfl

private theorem frame_slot_deriv {f : Connection Plane} (x v w : Plane)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => f y w) x v = fderiv ℝ f x v w := by
  rw [fderiv_clm_apply hf (differentiableAt_const w)]
  simp

theorem frameConn_curvature (Γ : Connection Plane) (R : Plane → Frame4) (U : Set Plane)
    (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U) (hRi : ContDiffOn ℝ ∞ (frameInv R) U)
    (x : Plane) (hx : x ∈ U) (v w : Plane) :
    connectionField (frameConn Γ R) x v w =
      frameInv R x * connectionField Γ x v w * frameMap R x := by
  let T := frameMap R
  let B := frameConn Γ R
  have ht : ContDiffAt ℝ ∞ T x := hR.contDiffAt (hU.mem_nhds hx)
  have ht' : ContDiffAt ℝ ∞ (fderiv ℝ T) x := ht.fderiv_right (by simp)
  have hTd := ht.differentiableAt (by simp)
  have hTdd := ht'.differentiableAt (by simp)
  have hΓd := (hΓ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hBd : DifferentiableAt ℝ B x :=
    ((frameConn_smooth Γ R U hU hΓ hR hRi).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hΓslot (s : Plane) : DifferentiableAt ℝ (fun y => Γ y s) x :=
    hΓd.clm_apply (differentiableAt_const s)
  have hBslot (s : Plane) : DifferentiableAt ℝ (fun y => B y s) x :=
    hBd.clm_apply (differentiableAt_const s)
  have hTslot (s : Plane) : DifferentiableAt ℝ (fun y => fderiv ℝ T y s) x :=
    hTdd.clm_apply (differentiableAt_const s)
  have hCompat (s : Plane) :
      (fun y => T y * B y s) = fun y => fderiv ℝ T y s + Γ y s * T y :=
    funext (fun y => frame_compatible Γ R y s)
  have hSecond :
      fderiv ℝ (fun y => fderiv ℝ T y w) x v = fderiv ℝ (fun y => fderiv ℝ T y v) x w := by
    rw [frame_slot_deriv x v w hTdd, frame_slot_deriv x w v hTdd]
    exact ht.isSymmSndFDerivAt (by simp) v w
  have hDB (r s : Plane) :
      T x * fderiv ℝ B x r s =
        fderiv ℝ (fun y => fderiv ℝ T y s) x r +
          (Γ x s * fderiv ℝ T x r + fderiv ℝ Γ x r s * T x) - fderiv ℝ T x r * B x s := by
    apply eq_sub_of_add_eq
    calc
      _ = fderiv ℝ (fun y => T y * B y s) x r := by
        rw [frame_mul_deriv x r hTd (hBslot s), frame_slot_deriv x r s hBd]
      _ = fderiv ℝ (fun y => fderiv ℝ T y s + Γ y s * T y) x r :=
        congrArg (fun f : Plane → End => fderiv ℝ f x r) (hCompat s)
      _ = _ := by
        rw [frame_add_deriv x r (hTslot s) (show DifferentiableAt ℝ (fun y => Γ y s * T y) x from (hΓslot s).mul hTd),
          frame_mul_deriv x r (hΓslot s) hTd, frame_slot_deriv x r s hΓd]
  have hProd (r s : Plane) :
      T x * (B x r * B x s) =
        fderiv ℝ T x r * B x s + (Γ x r * fderiv ℝ T x s + Γ x r * (Γ x s * T x)) := by
    rw [← mul_assoc, congrFun (hCompat r) x, add_mul, mul_assoc (Γ x r),
      congrFun (hCompat s) x, mul_add]
  have hField : T x * connectionField B x v w = connectionField Γ x v w * T x := by
    simp only [connectionField, mul_add, mul_sub, add_mul, sub_mul, hDB v w, hDB w v,
      hProd v w, hProd w v, hSecond, mul_assoc]
    abel
  change connectionField B x v w = frameInv R x * connectionField Γ x v w * T x
  calc
    _ = frameInv R x * (T x * connectionField B x v w) := by
      rw [← mul_assoc, frame_inv_map R x, one_mul]
    _ = _ := by rw [hField, ← mul_assoc]

#print axioms frameMap
#print axioms frameInv
#print axioms frameConn
#print axioms frameConn_apply
#print axioms frameConn_smooth
#print axioms frameConn_curvature

end Knot036.Chart
