import AxisMoments036
import MeridianMetric036
import SpinValue036
import SpinTriangle036
import AxisPlane036
import PhysicalBoth
import TurnedRow036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Real

def axisR (R : Plane → Frame4) (Γ : TangentConn) (y : Plane) : CurvatureArray :=
  curvatureSix (spinRiemann (frameConn Γ R) (R y) y)

def axisX (M : CurvatureArray) (F : Fin 6 → Hue) (L : Hue) (c s : ℝ) :=
  2 * (1-c) * (M 0 0 + M 0 3) * L.trace + (-4*s) * Matrix.trace (L * F 0)

def axisY (M : CurvatureArray) (L : Hue) (s : ℝ) :=
  2 * s * M 3 0 * L.trace

private theorem ray_subtract (C D : FibreConn) (H : ZeroMatrix) (R : Plane → Frame4)
    (y n p : Plane) (X Y : ℝ)
    (hx : flatTr (H y * centreValue secondary primary (pullForm D (R y) y)) -
      flatTr (H y * centreValue primary secondary (pullForm C (R y) y)) = X)
    (hy : flatTr (H y * connectionField C y p n) -
      flatTr (H y * connectionField D y p n) = Y) :
    rayValue C H R primary secondary y n p - rayValue D H R secondary primary y n p =
      X + Y / 2 := by
  rw [← hx, ← hy]
  unfold rayValue
  ring

variable {U : Set Plane} {R : Plane → Frame4} {Γ : TangentConn} {b h : Plane → ℝ}
  {K : Connection RGB}

local notation "C₀" => srcConn R Γ h K
local notation "C₁" => tgtConn R Γ h K

theorem FrameFacts.ray_trace (d : FrameFacts U R Γ h) (hk : ContDiffOn ℝ ∞ K U)
    (y : Plane) (hy : y ∈ U) (a : ℝ) (ha : axisFrame (R y) a)
    (δ : TangentMat) (θ : ℝ) (hδ : planeMatrix δ = rot (cos θ) (-(sin θ)))
    (H Z : ZeroMatrix) (L : Hue) (he : Z y = H y)
    (hH : fibreMatrix (H y) = rot (cos θ) (sin θ) ⊗ₖ L) (z : Axis2) :
    let n := axisNorm z
    let p := δ n - n
    let X := axisX (axisR R Γ y) (colourSix036 K (R y) y) L (cos θ) (sin θ)
    let Y := axisY (axisR R Γ y) L (sin θ)
    rayValue (C₀) H R primary secondary y n p - rayValue (C₁) Z R secondary primary y n p =
      X + ((sin θ)/2 * Y) * planeQuadratic (a⁻¹ • z).ofLp := by
  let n := axisNorm z
  let p := δ n - n
  let w := a⁻¹ • z
  let A := (cos θ-1)*w 0 - (-sin θ)*w 1
  let B := -sin θ*w 0 + (cos θ-1)*w 1
  let X := axisX (axisR R Γ y) (colourSix036 K (R y) y) L (cos θ) (sin θ)
  let Y := axisY (axisR R Γ y) L (sin θ)
  have hcs : cos θ ^ 2 + (-sin θ)^2 = 1 := by rw [neg_sq,add_comm,Real.sin_sq_add_cos_sq]
  obtain ⟨h₀,h₂,h₃,_⟩ := ha
  obtain ⟨hn,hp,hA,_⟩ := axis_plane (R y) a h₀ h₂ h₃ δ _ _ hδ hcs z
  have hX : flatTr (H y * centreValue secondary primary (pullForm (C₁) (R y) y)) -
      flatTr (H y * centreValue primary secondary (pullForm (C₀) (R y) y)) = X := by
    k036_done d.centre_trace hk y hy (H y) L (cos θ) (sin θ) hH
  have hY : flatTr (H y * connectionField (C₀) y p n) -
      flatTr (H y * connectionField (C₁) y p n) =
        (sin θ * planeQuadratic w.ofLp) * Y := by
    have ht := d.triangle_value hk y hy (H y) L (cos θ) (sin θ) hH A B (w 0) (w 1)
    have hq : (A*w 1-B*w 0) = sin θ * planeQuadratic w.ofLp := by
      rw [← neg_neg (sin θ)]
      exact hA
    have heq : flatTr (H y * connectionField (C₀) y p n) -
        flatTr (H y * connectionField (C₁) y p n) = (A*w 1-B*w 0) * Y := by
      have h₁ : p = A • R y (unit 2) + B • R y (unit 3) := hp
      have h₂ : n = w 0 • R y (unit 2) + w 1 • R y (unit 3) := hn
      rw [h₁,h₂]
      k036_done ht
    exact heq.trans (congrArg (· * Y) hq)
  have hz : rayValue (C₁) Z R secondary primary y n p =
            rayValue (C₁) H R secondary primary y n p := by
    unfold rayValue
    rw [he]
  have ht := ray_subtract (C₀) (C₁) H R y n p X _ hX hY
  have hfin : X + (sin θ * planeQuadratic w.ofLp * Y) / 2 =
      X + ((sin θ)/2 * Y) * planeQuadratic w.ofLp := by ring
  have h₁ := (congrArg (rayValue (C₀) H R primary secondary y n p - ·) hz).trans (ht.trans hfin)
  k036_done h₁

#print axioms axisR
#print axioms axisX
#print axioms axisY
#print axioms FrameFacts.ray_trace
end Knot036.Chart
end
