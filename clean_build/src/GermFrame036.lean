import TravelAt036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1750000

open Filter Topology
open scoped BigOperators

namespace Knot036.Chart

open Gaussian

private theorem jet_fields_eq {I : Type*} {J J' : Jet I}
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

private theorem principal_germ {A a A' a' : FirstMatrix} {B b : ZeroMatrix}
    (hA : ∀ k, A k =ᶠ[𝓝 0] A' k) (ha : ∀ k, a k =ᶠ[𝓝 0] a' k) :
    blockJet A B a b = blockJet A' B a' b := by
  have hNear : Tendsto rectPlane (𝓝 (0 : Rect)) (𝓝 (0 : Plane)) := by
    simpa only [map_zero] using rectPlane.continuous.tendsto (0 : Rect)
  have hAall : ∀ᶠ x in 𝓝 (0 : Plane), ∀ k, A k x = A' k x :=
    Filter.eventually_all.mpr hA
  have haall : ∀ᶠ x in 𝓝 (0 : Plane), ∀ k, a k x = a' k x :=
    Filter.eventually_all.mpr ha
  have hDer : ∀ᶠ x in 𝓝 (0 : Plane), ∀ k, fderiv ℝ (a k) x = fderiv ℝ (a' k) x :=
    Filter.eventually_all.mpr (fun k => (ha k).fderiv (𝕜 := ℝ))
  refine jet_fields_eq ?_ ?_ ?_
  · funext r i l j k
    change homogeneous (r + 1) (fun z => sqTwo A a (pack i) (pack l) j k (rectPlane z)) =
      homogeneous (r + 1) (fun z => sqTwo A' a' (pack i) (pack l) j k (rectPlane z))
    apply homogeneous_congr
    filter_upwards [hNear.eventually hAall, hNear.eventually haall] with z hAz haz
    change ∀ k, A k (rectPlane z) = A' k (rectPlane z) at hAz
    change ∀ k, a k (rectPlane z) = a' k (rectPlane z) at haz
    simp only [sqTwo, hAz, haz]
  · funext r i l k
    change homogeneous r (fun z => sqOne A B a b (pack i) (pack l) k (rectPlane z)) =
      homogeneous r (fun z => sqOne A' B a' b (pack i) (pack l) k (rectPlane z))
    apply homogeneous_congr
    filter_upwards [hNear.eventually hAall, hNear.eventually haall, hNear.eventually hDer] with z hAz haz hdz
    change ∀ k, A k (rectPlane z) = A' k (rectPlane z) at hAz
    change ∀ k, a k (rectPlane z) = a' k (rectPlane z) at haz
    change ∀ k, fderiv ℝ (a k) (rectPlane z) = fderiv ℝ (a' k) (rectPlane z) at hdz
    simp only [sqOne, hAz, haz, hdz]
  · funext r i l
    change homogeneous r (fun z => sqZero A B b (pack i) (pack l) (rectPlane z)) =
      homogeneous r (fun z => sqZero A' B b (pack i) (pack l) (rectPlane z))
    apply homogeneous_congr
    filter_upwards [hNear.eventually hAall] with z hAz
    change ∀ k, A k (rectPlane z) = A' k (rectPlane z) at hAz
    simp only [sqZero, hAz]

theorem affineDiracGerm {y : Plane} {R : Plane → Frame4}
    (A a : FirstMatrix) (E b : ZeroMatrix) (D C : FibreConn) (τ σ : Fin 4 → FlatOp)
    (hA : ∀ k, A k =ᶠ[𝓝 y] frameSymbol τ (frameMap R) k)
    (ha : ∀ k, a k =ᶠ[𝓝 y] frameSymbol σ (frameMap R) k)
    (he : E =ᶠ[𝓝 y] diracTerm (frameSymbol τ (frameMap R)) D)
    (hb : b =ᶠ[𝓝 y] diracTerm (frameSymbol σ (frameMap R)) C) :
    (affineJet A E a b R y).rename pack = pulledJet R C D σ τ y := by
  let A' := frameSymbol τ (frameMap R)
  let a' := frameSymbol σ (frameMap R)
  have hShift : Tendsto (fun x : Plane => y + R y x) (𝓝 (0 : Plane)) (𝓝 y) := by
    have hc : Continuous (fun x : Plane => y + R y x) := continuous_const.add (R y).continuous
    simpa only [map_zero, add_zero] using hc.tendsto (0 : Plane)
  have hChange {F G : FirstMatrix} (hg : ∀ k, F k =ᶠ[𝓝 y] G k) :
      ∀ k, changeA F (R y) y k =ᶠ[𝓝 0] changeA G (R y) y k := by
    have hAll : ∀ᶠ x in 𝓝 y, ∀ k, F k x = G k x := Filter.eventually_all.mpr hg
    intro k
    filter_upwards [hShift.eventually hAll] with x hx
    change ∀ j, F j (y + R y x) = G j (y + R y x) at hx
    simp only [changeA, hx]
  calc
    _ = blockJet (changeA A (R y) y) (changeB E (R y) y)
        (changeA a (R y) y) (changeB b (R y) y) := blockJet_affine A E a b R y
    _ = blockJet (changeA A' (R y) y) (changeB E (R y) y)
        (changeA a' (R y) y) (changeB b (R y) y) :=
      principal_germ (hChange hA) (hChange ha)
    _ = (affineJet A' E a' b R y).rename pack := (blockJet_affine A' E a' b R y).symm
    _ = _ := pull_square a' A' b E C D σ τ rfl rfl hb he

#print axioms affineDiracGerm

end Knot036.Chart

end
