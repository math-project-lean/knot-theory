import DiracChange

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000

open Filter
open Topology

namespace Knot036.Chart

open Gaussian

private theorem jet_eq_of_fields {I : Type*} {J J' : Jet I}
    (h₂ : J.second = J'.second) (h₁ : J.first = J'.first) (h₀ : J.potential = J'.potential) :
    J = J' := by
  cases J with
  | mk S F P =>
    cases J' with
    | mk S' F' P' =>
      change S = S' at h₂
      change F = F' at h₁
      change P = P' at h₀
      subst S'
      subst F'
      subst P'
      rfl

theorem blockJet_congr {A a : FirstMatrix} {B b B' b' : ZeroMatrix}
    (h : B =ᶠ[𝓝 0] B') (h' : b =ᶠ[𝓝 0] b') :
    blockJet A B a b = blockJet A B' a b' := by
  have hNear : Tendsto rectPlane (𝓝 (0 : Rect)) (𝓝 (0 : Plane)) := by
    simpa only [map_zero] using rectPlane.continuous.tendsto (0 : Rect)
  have hDer := h'.fderiv (𝕜 := ℝ)
  refine jet_eq_of_fields rfl ?_ ?_
  · funext r i l k
    change homogeneous r (fun z => sqOne A B a b (pack i) (pack l) k (rectPlane z)) =
      homogeneous r (fun z => sqOne A B' a b' (pack i) (pack l) k (rectPlane z))
    apply homogeneous_congr
    filter_upwards [hNear.eventually h, hNear.eventually h'] with z hB hb
    change B (rectPlane z) = B' (rectPlane z) at hB
    change b (rectPlane z) = b' (rectPlane z) at hb
    simp only [sqOne, hB, hb]
  · funext r i l
    change homogeneous r (fun z => sqZero A B b (pack i) (pack l) (rectPlane z)) =
      homogeneous r (fun z => sqZero A B' b' (pack i) (pack l) (rectPlane z))
    apply homogeneous_congr
    filter_upwards [hNear.eventually h, hNear.eventually h', hNear.eventually hDer] with z hB hb hd
    change B (rectPlane z) = B' (rectPlane z) at hB
    change b (rectPlane z) = b' (rectPlane z) at hb
    change fderiv ℝ b (rectPlane z) = fderiv ℝ b' (rectPlane z) at hd
    simp only [sqZero, hB, hb, hd]

theorem affine_to_dirac (A a : FirstMatrix) (B b : ZeroMatrix) (D C : FibreConn)
    (R : Plane → Frame4) (y : Plane) (h : B =ᶠ[𝓝 y] diracTerm A D)
    (h' : b =ᶠ[𝓝 y] diracTerm a C) :
    (affineJet A B a b R y).rename pack =
      blockJet (changeA A (R y) y) (diracTerm (changeA A (R y) y) (pullForm D (R y) y))
        (changeA a (R y) y) (diracTerm (changeA a (R y) y) (pullForm C (R y) y)) := by
  have hShift : Tendsto (fun x : Plane => y + R y x) (𝓝 (0 : Plane)) (𝓝 y) := by
    have hc : Continuous (fun x : Plane => y + R y x) :=
      continuous_const.add (R y).continuous
    simpa only [map_zero, add_zero] using hc.tendsto (0 : Plane)
  have hLeft : changeB B (R y) y =ᶠ[𝓝 0] changeB (diracTerm A D) (R y) y :=
    hShift.eventually h
  have hRight : changeB b (R y) y =ᶠ[𝓝 0] changeB (diracTerm a C) (R y) y :=
    hShift.eventually h'
  rw [blockJet_affine, ← changeDirac A D (R y) y, ← changeDirac a C (R y) y]
  exact blockJet_congr hLeft hRight

#print axioms blockJet_congr
#print axioms affine_to_dirac

end Knot036.Chart

end
