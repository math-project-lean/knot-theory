import FrameOrthogonal
import SpinBianchi036
import PlaneEntries

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Set
open Filter
open Topology
open scoped ContDiff Matrix

namespace Knot036.Chart

def spinRiemann (B : Connection Plane) (R : Frame4) (z : Plane) (i j : Fin 4) : Spin :=
  planeMatrix (connectionField B z (R (unit i)) (R (unit j)))

theorem spin_riemann (Γ : Connection Plane) (R : Plane → Frame4) (U : Set Plane)
    (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U) (hRi : ContDiffOn ℝ ∞ (frameInv R) U)
    (hT : ∀ z ∈ U, ∀ v w, Γ z v w = Γ z w v)
    (hB : ∀ z ∈ U, ∀ v, (frameConn Γ R z v).adjoint = -frameConn Γ R z v)
    (z : Plane) (hz : z ∈ U) :
    let M := spinRiemann (frameConn Γ R) (R z) z
    (∀ i j, (M i j)ᵀ = -M i j) ∧
      (∀ p q, curvatureSix M p q = curvatureSix M q p) ∧
      curvatureSix M 0 3 + curvatureSix M 1 4 + curvatureSix M 2 5 = 0 := by
  let B := frameConn Γ R
  let e (i : Fin 4) : Plane := R z (unit i)
  let M := spinRiemann B (R z) z
  have hBs : ContDiffOn ℝ ∞ B U := frameConn_smooth Γ R U hU hΓ hR hRi
  have hAlt (i j : Fin 4) : M i j = -M j i := by
    have hField : connectionField B z (e i) (e j) = -connectionField B z (e j) (e i) := by
      unfold connectionField
      abel
    exact (congrArg planeMatrix hField).trans (planeMatrix_neg _)
  have hTranspose (i j : Fin 4) : (M i j)ᵀ = -M i j := by
    change (planeMatrix (connectionField B z (e i) (e j)))ᵀ =
      -planeMatrix (connectionField B z (e i) (e j))
    rw [← planeMatrix_adjoint, connectionField_skew B U hU hBs hB z hz (e i) (e j),
      planeMatrix_neg]
  have hFrame (i j k : Fin 4) :
      connectionField B z (e i) (e j) (unit k) =
        frameInv R z (connectionField Γ z (e i) (e j) (e k)) := by
    change connectionField (frameConn Γ R) z (e i) (e j) (unit k) = _
    rw [frameConn_curvature Γ R U hU hΓ hR hRi z hz (e i) (e j)] <;> rfl
  have hΓd : DifferentiableAt ℝ Γ z :=
    (hΓ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hNearT : ∀ᶠ x in 𝓝 z, ∀ v w, Γ x v w = Γ x w v :=
    (hU.eventually_mem hz).mono fun x hx => hT x hx
  have hCycle := connectionField_bianchi Γ z hNearT hΓd
  have hBianchi (i j k l : Fin 4) : M i j l k + M j k l i + M k i l j = 0 := by
    change connectionField B z (e i) (e j) (unit k) l +
      connectionField B z (e j) (e k) (unit i) l +
      connectionField B z (e k) (e i) (unit j) l = 0
    rw [hFrame i j k, hFrame j k i, hFrame k i j]
    let L : Plane →L[ℝ] ℝ := (EuclideanSpace.proj l).comp (frameInv R z)
    have h := congrArg L (hCycle (e i) (e j) (e k))
    simp only [map_add, map_zero] at h
    exact h
  change (∀ i j, (M i j)ᵀ = -M i j) ∧
    (∀ p q, curvatureSix M p q = curvatureSix M q p) ∧
    curvatureSix M 0 3 + curvatureSix M 1 4 + curvatureSix M 2 5 = 0
  exact ⟨hTranspose, curvature_six_symm M hAlt hTranspose hBianchi,
    curvature_six_bianchi M hAlt hTranspose hBianchi⟩

#print axioms spinRiemann
#print axioms spin_riemann

end Knot036.Chart
