import FrameCurvature036
import HalfForm036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {W : Set Plane} {r : Plane → TangentMat} {B Γ : TangentConn} {C D : FibreConn}
  {σ τ : Fin 4 → FlatOp}

theorem frame_parallel_read (R : Plane → Frame4) (Γ : TangentConn) (U : Set Plane) :
    frameCompatible (frameMap R) (frameConn Γ R) Γ U := by
  intro z _ u
  have he : frameMap R z * frameInv R z = 1 := by
    apply ContinuousLinearMap.ext
    exact (R z).apply_symm_apply
  rw [frameConn_apply,← mul_assoc, he, one_mul, add_sub_cancel_right]

theorem frame_det_matrix (R : Frame4) :
    (planeMatrix R.toContinuousLinearMap).det = LinearMap.det R.toLinearEquiv.toLinearMap := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h : planeMatrix R.toContinuousLinearMap = e.toMatrix (fun i => R (e i)) := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [e,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]
    rfl
  exact (congrArg Matrix.det h).trans (frame_det_read R)

structure FrameFacts (W : Set Plane) (R : Plane → Frame4) (Γ : TangentConn)
    (h : Plane → ℝ) : Prop where
  domain : IsOpen W
  fr : ContDiffOn ℝ ∞ (frameMap R) W
  frInv : ContDiffOn ℝ ∞ (frameInv R) W
  conn : ContDiffOn ℝ ∞ Γ W
  torsion : symmetricConn Γ W
  skew : skewOn (frameConn Γ R) W
  half : ContDiffOn ℝ ∞ h W
  pos : ∀ z ∈ W, h z ≠ 0
  value : ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ W, h z ^ 2 * (planeMatrix (frameMap R z)).det = c

variable {R : Plane → Frame4} {h : Plane → ℝ}

theorem FrameFacts.trace (d : FrameFacts W R Γ h) :
    halfCorrection Γ (logHalf h) W := by
  obtain ⟨c,hc,he⟩ := d.value
  exact frame_half Γ R h W d.domain d.fr d.skew d.half d.pos c hc he

theorem FrameFacts.smooth (d : FrameFacts W R Γ h) :
    ContDiffOn ℝ ∞ (frameConn Γ R) W :=
  frameConn_smooth Γ R W d.domain d.conn d.fr d.frInv

theorem FrameFacts.symmetry (d : FrameFacts W R Γ h) (z : Plane) (hz : z ∈ W) :
    let M := spinRiemann (frameConn Γ R) (R z) z
    (∀ i j, (M i j)ᵀ = -M i j) ∧ (∀ p q, curvatureSix M p q = curvatureSix M q p) ∧
    curvatureSix M 0 3 + curvatureSix M 1 4 + curvatureSix M 2 5 = 0 :=
  spin_riemann Γ R W d.domain d.conn d.fr d.frInv d.torsion d.skew z hz
#print axioms frame_parallel_read
#print axioms frame_det_matrix
#print axioms FrameFacts
#print axioms FrameFacts.trace
#print axioms FrameFacts.smooth
#print axioms FrameFacts.symmetry
end Knot036.Chart
end
