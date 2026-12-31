import KnotHolonomy.Family.SU2Characters
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection

/-! Exact full-SU2 diagonal exponential conventions and genuine native chain
rule. The existing meridian map is retained, including its central values. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Analysis.SU2BoundaryAngular
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The frozen meridian is the existing positive-phase transport exponential. -/
theorem meridian_eq_boundaryTransport (t : ℝ) :
    SU2Characters.meridian t = boundaryTransport 1 t := by
  apply Subtype.ext
  rw [SU2Characters.meridian_coe, SU2Characters.meridianMatrix_exponential]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boundaryTransport, boundaryTransportMatrix, transportPhase, mul_comm]

/-- The same actual exponential as the previously verified plane transport. -/
theorem meridian_eq_planeTransport (t : ℝ) :
    SU2Characters.meridian t = planeTransport 1 0 (t, 0) := by
  rw [meridian_eq_boundaryTransport]
  simp [planeTransport]

@[simp] theorem meridian_zero : SU2Characters.meridian 0 = 1 := by
  rw [meridian_eq_planeTransport]
  exact planeTransport_zero 1 0

/-- The full group product is literal addition of signed phases. -/
theorem meridian_add (s t : ℝ) :
    SU2Characters.meridian (s + t) = SU2Characters.meridian s * SU2Characters.meridian t := by
  rw [meridian_eq_planeTransport, meridian_eq_planeTransport, meridian_eq_planeTransport]
  simpa only [Prod.mk_add_mk, add_zero] using planeTransport_add 1 0 (s, 0) (t, 0)

def diagonalExponentialHom : Multiplicative ℝ →* SU2 where
  toFun t := SU2Characters.meridian t.toAdd
  map_one' := meridian_zero
  map_mul' s t := meridian_add s.toAdd t.toAdd

@[simp] theorem meridian_neg (t : ℝ) : SU2Characters.meridian (-t) = (SU2Characters.meridian t)⁻¹ :=
  map_inv diagonalExponentialHom (Multiplicative.ofAdd t)

/-- The actual matrix curve is smooth in the unchanged matrix norm. -/
theorem meridianMatrix_contDiff : ContDiff ℝ ∞ (fun t => (SU2Characters.meridian t : Matrix2)) := by
  have he : (fun t => (SU2Characters.meridian t : Matrix2)) =
      (fun t => planeTransportMatrix 1 0 (t, 0)) := by
    funext t
    rw [meridian_eq_planeTransport]
    rfl
  rw [he]
  exact ((planeTransportMatrix_contDiff 1 0).of_le (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

/-- The genuine derivative retains the positive exponential sign. -/
theorem meridianMatrix_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => (SU2Characters.meridian s : Matrix2))
      (H * (SU2Characters.meridian t : Matrix2)) t := by
  simpa only [meridian_eq_boundaryTransport, one_smul] using!
    hasDerivAt_boundaryTransportMatrix 1 t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- Literal native chain rule for the same full-SU2 exponential on a manifold. -/
theorem meridianMatrix_mvfderiv {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (v : TangentSpace I x) :
    mvfderiv I (fun y => (SU2Characters.meridian (f y) : Matrix2)) x v =
      (mvfderiv I f x v) • (H * (SU2Characters.meridian (f x) : Matrix2)) := by
  have hd := meridianMatrix_hasDerivAt (f x)
  change mvfderiv I ((fun s => (SU2Characters.meridian s : Matrix2)) ∘ f) x v = _
  rw [mvfderiv_comp_apply x hd.differentiableAt.mdifferentiableAt hf,
    mvfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
