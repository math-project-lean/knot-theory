import FrameJacobian036
import SpinRay036
import AxisInput036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2660000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Real
set_option maxRecDepth 12300
variable {U : Set Plane} {R : Plane → Frame4} {Γ : TangentConn} {b h : Plane → ℝ}
  {K : Connection RGB}
local notation "C₀" => srcConn R Γ h K
local notation "C₁" => tgtConn R Γ h K
local notation "mass₀" => (((4 * Real.pi)^2)⁻¹ : ℝ)

def spinAverage (θ : ℝ) (M : CurvatureArray) (F : Fin 6 → Hue) (L : Hue) : ℝ :=
  ∫ z, normalTerm θ (axisX M F L (cos θ) (sin θ)) (axisY M L (sin θ)) z

def sheetWeight (b : Plane → ℝ) (R : Plane → Frame4) (y : Plane) :=
  b y ^ 2 / axisDet (R y)

def sheetRow (b : Plane → ℝ) (R : Plane → Frame4) (Γ : TangentConn) (K : Connection RGB)
    (θ : ℝ) (L : Hue) (x : Axis2) : ℝ :=
  let y := axisBase x
  sheetWeight b R y * spinAverage θ (axisR R Γ y) (colourSix036 K (R y) y) L

private theorem integrate_normal (θ X Y a b J A : ℝ) (ha : 0 < a) (hs : sin (θ/2) ≠ 0)
    (hA : 0 < A) (hJ : J * a^2 * A = 1) (f : Axis2 → ℝ)
    (he : ∀ z, f z = b^2 * J * normalTerm θ X Y (a⁻¹ • z).ofLp) :
    (∫ z, f z) = b ^ 2 / A * ∫ z, normalTerm θ X Y z := by
  rw [funext he, integral_const_mul,(axis_moments θ X Y a ha hs).2,(normalTerm_integral θ X Y hs).2]
  have hdiv : J * a^2 = 1 / A := (eq_div_iff hA.ne').mpr hJ
  rw [mul_assoc,← mul_assoc J, hdiv]
  ring

theorem FrameFacts.off_formula (d : FrameFacts U R Γ h) (hk : ContDiffOn ℝ ∞ K U)
    (b : Plane → ℝ) (x : Axis2) (hy : axisBase x ∈ U) (a : ℝ) (ha : axisFrame (R (axisBase x)) a)
    (δ : TangentMat) (θ : ℝ) (hδ : planeMatrix δ = rot (cos θ) (-(sin θ)))
    (H Z : ZeroMatrix) (L : Hue) (he : Z (axisBase x) = H (axisBase x))
    (hH : fibreMatrix (H (axisBase x)) = rot (cos θ) (sin θ) ⊗ₖ L) (z : Axis2) :
    let y := axisBase x
    offLimit R b mass₀ δ (C₀) (C₁) H Z (x,z) =
      b y ^ 2 * volumeFactor (R y) *
        normalTerm θ (axisX (axisR R Γ y) (colourSix036 K (R y) y) L (cos θ) (sin θ))
          (axisY (axisR R Γ y) L (sin θ)) (a⁻¹ • z).ofLp := by
  have hcs : cos θ ^ 2 + (-sin θ)^2 = 1 := by rw [neg_sq,add_comm,Real.sin_sq_add_cos_sq]
  have hv := (axis_plane _ a ha.1 ha.2.1 ha.2.2.1 δ _ _ hδ hcs z).2.2.2
  have ht := d.ray_trace hk (axisBase x) hy a ha δ θ hδ H Z L he hH z
  dsimp only at ht
  dsimp only [offLimit]
  rw [ht,hv]
  unfold normalTerm
  ring

theorem FrameFacts.integrate_off (d : FrameFacts U R Γ h) (hk : ContDiffOn ℝ ∞ K U)
    (b : Plane → ℝ) (x : Axis2) (hy : axisBase x ∈ U) (a : ℝ) (ha : axisFrame (R (axisBase x)) a)
    (hp : 0 < LinearMap.det (R (axisBase x)).toLinearEquiv.toLinearMap)
    (δ : TangentMat) (θ : ℝ) (hs : sin (θ/2) ≠ 0)
    (hδ : planeMatrix δ = rot (cos θ) (-(sin θ)))
    (H Z : ZeroMatrix) (L : Hue) (he : Z (axisBase x) = H (axisBase x))
    (hH : fibreMatrix (H (axisBase x)) = rot (cos θ) (sin θ) ⊗ₖ L) :
    (∫ z, offLimit R b mass₀ δ (C₀) (C₁) H Z (x,z)) = sheetRow b R Γ K θ L x := by
  let y := axisBase x
  have hp' : 0 < (planeMatrix (R y).toContinuousLinearMap).det := by rw [frame_det_matrix]; exact hp
  obtain ⟨hdet,hw⟩ := axis_factor (R y) a ha hp'
  let M := axisR R Γ y
  let F := colourSix036 K (R y) y
  let X := axisX M F L (cos θ) (sin θ)
  let Y := axisY M L (sin θ)
  k036_bind (integrate_normal θ X Y a (b y) (volumeFactor (R y)) (axisDet (R y)) ha.1 hs hdet hw
    (fun z => offLimit R b mass₀ δ (C₀) (C₁) H Z (x,z)))
    from_slots [d.off_formula hk b x hy a ha δ θ hδ H Z L he hH]

#print axioms spinAverage
#print axioms sheetWeight
#print axioms sheetRow
#print axioms FrameFacts.off_formula
#print axioms FrameFacts.integrate_off
end Knot036.Chart
end
