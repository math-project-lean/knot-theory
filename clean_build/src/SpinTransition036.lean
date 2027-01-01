import DiracData036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Set
open scoped ContDiff

namespace Knot036.Chart

def frameTransition (R S : Plane → Frame4) (φ : Plane → Plane) (x : Plane) : TangentMat :=
  frameInv S (φ x) * fderiv ℝ φ x * frameMap R x

private theorem transition_inverse (R : Plane → Frame4) (x : Plane) :
    frameInv R x * frameMap R x = 1 ∧ frameMap R x * frameInv R x = 1 := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    exact (R x).symm_apply_apply v
  · apply ContinuousLinearMap.ext
    intro v
    exact (R x).apply_symm_apply v

private theorem transition_connection (Γ : TangentConn) (R : Plane → Frame4) (x v : Plane) :
    frameMap R x * frameConn Γ R x v = fderiv ℝ (frameMap R) x v + Γ x v * frameMap R x := by
  rw [frameConn_apply, ← mul_assoc, (transition_inverse R x).2, one_mul]

private theorem transition_mul_deriv {f g : Plane → TangentMat} (x v : Plane)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y) x v = f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
  rw [fderiv_fun_mul' hf hg] <;> rfl

theorem frame_transition_law {R S : Plane → Frame4} {φ : Plane → Plane}
    (Γ Δ : TangentConn) (x : Plane) (hφ : ContDiffAt ℝ ∞ φ x)
    (hr : DifferentiableAt ℝ (frameMap R) x) (hs : DifferentiableAt ℝ (frameMap S) (φ x))
    (hi : DifferentiableAt ℝ (frameInv S) (φ x))
    (hc : ∀ v w, fderiv ℝ φ x (Γ x v w) = fderiv ℝ (fderiv ℝ φ) x v w +
      Δ (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w)) (v : Plane) :
    fderiv ℝ (frameTransition R S φ) x v +
      frameConn Δ S (φ x) (fderiv ℝ φ x v) * frameTransition R S φ x =
      frameTransition R S φ x * frameConn Γ R x v := by
  let P := fderiv ℝ φ
  let T := frameMap R
  let E := frameTransition R S φ
  let Sφ : Plane → TangentMat := fun y => frameMap S (φ y)
  let Iφ : Plane → TangentMat := fun y => frameInv S (φ y)
  let B := frameConn Γ R x v
  let C := frameConn Δ S (φ x) (P x v)
  let A := Δ (φ x) (P x v)
  have hφd := hφ.differentiableAt (by simp)
  have hPd : DifferentiableAt ℝ P x :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hSd : HasFDerivAt Sφ ((fderiv ℝ (frameMap S) (φ x)).comp (P x)) x :=
    hs.hasFDerivAt.comp x hφd.hasFDerivAt
  have hId : DifferentiableAt ℝ Iφ x := hi.comp x hφd
  have hIP : DifferentiableAt ℝ (fun y => Iφ y * P y) x := hId.mul hPd
  have hEd : DifferentiableAt ℝ E x := hIP.mul hr
  have hRead (y : Plane) : Sφ y * E y = P y * T y := by
    calc
      _ = ((Sφ y * Iφ y) * P y) * T y := by
        change Sφ y * ((Iφ y * P y) * T y) = _
        simp only [mul_assoc]
      _ = _ := by rw [(transition_inverse S (φ y)).2, one_mul]
  have hProduct :
      Sφ x * fderiv ℝ E x v + fderiv ℝ Sφ x v * E x =
        P x * fderiv ℝ T x v + fderiv ℝ P x v * T x := by
    have h := congrArg (fun V : Plane → TangentMat => fderiv ℝ V x v) (funext hRead)
    rw [transition_mul_deriv x v hSd.differentiableAt hEd, transition_mul_deriv x v hPd hr] at h
    exact h
  have hCoord : P x * Γ x v = fderiv ℝ P x v + A * P x := by
    apply ContinuousLinearMap.ext
    intro w
    exact hc v w
  have hSRead : fderiv ℝ Sφ x v = fderiv ℝ (frameMap S) (φ x) (P x v) :=
    congrArg (fun L : Plane →L[ℝ] TangentMat => L v) hSd.fderiv
  have hTarget : Sφ x * C = fderiv ℝ Sφ x v + A * Sφ x := by
    rw [hSRead]
    exact transition_connection Δ S (φ x) (P x v)
  have hSource : T x * B = fderiv ℝ T x v + Γ x v * T x :=
    transition_connection Γ R x v
  have hLeft : Sφ x * (fderiv ℝ E x v + C * E x) = Sφ x * (E x * B) := by
    calc
      _ = Sφ x * fderiv ℝ E x v + (fderiv ℝ Sφ x v + A * Sφ x) * E x := by
        rw [mul_add, ← mul_assoc (Sφ x) C, hTarget]
      _ = (Sφ x * fderiv ℝ E x v + fderiv ℝ Sφ x v * E x) + A * (Sφ x * E x) := by
        simp only [add_mul, mul_assoc, add_assoc]
      _ = (P x * fderiv ℝ T x v + fderiv ℝ P x v * T x) + A * (P x * T x) := by
        rw [hProduct, hRead x]
      _ = P x * fderiv ℝ T x v + (fderiv ℝ P x v + A * P x) * T x := by
        simp only [add_mul, mul_assoc, add_assoc]
      _ = P x * (T x * B) := by rw [← hCoord, mul_assoc, ← mul_add, ← hSource]
      _ = _ := by rw [← mul_assoc (P x), ← hRead x, mul_assoc]
  have hCancel : Iφ x * Sφ x = 1 := (transition_inverse S (φ x)).1
  simpa only [← mul_assoc, hCancel, one_mul] using congrArg (fun F : TangentMat => Iφ x * F) hLeft

theorem frame_transition_smooth {U V : Set Plane} {R S : Plane → Frame4} {φ : Plane → Plane}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hm : Set.MapsTo φ U V)
    (hr : ContDiffOn ℝ ∞ (frameMap R) U) (hi : ContDiffOn ℝ ∞ (frameInv S) V) :
    ContDiffOn ℝ ∞ (frameTransition R S φ) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by simp)
  have hI : ContDiffOn ℝ ∞ (fun x => frameInv S (φ x)) U := hi.comp hφ hm
  exact (hI.clm_comp hD).clm_comp hr

#print axioms frameTransition
#print axioms frame_transition_law
#print axioms frame_transition_smooth

end Knot036.Chart
