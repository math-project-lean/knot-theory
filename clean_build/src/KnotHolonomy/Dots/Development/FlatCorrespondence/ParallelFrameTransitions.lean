import KnotHolonomy.Dots.Development.FlatCorrespondence.ManifoldLocalConstancy
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFundamentalFrame

/-!
# Full SU2 transitions of genuine native parallel frames

The transitions are the literal full-group frame changes. Their zero native
derivative is derived from the actual frame equations; local constancy follows
from the existing manifold mean-value theorem. No constant-transition certificate
is an input and no adjoint quotient loses the center.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Full SU2 change from the U frame to the V frame, acting on fiber coordinates on the left. -/
def parallelFrameChange (U V : M → SU2) (x : M) : SU2 := (V x)⁻¹ * U x

omit [TopologicalSpace M] in
@[simp] theorem parallelFrameChange_self (U : M → SU2) (x : M) :
    parallelFrameChange U U x = 1 := inv_mul_cancel _

omit [TopologicalSpace M] in
/-- Exact chronological transition cocycle law in the full group. -/
theorem parallelFrameChange_comp (U V W : M → SU2) (x : M) :
    parallelFrameChange V W x * parallelFrameChange U V x = parallelFrameChange U W x := by
  simp only [parallelFrameChange, mul_assoc, mul_inv_cancel_left]

/-- Genuine matrix differentiability of the full frame change. -/
theorem parallelFrameChange_mdifferentiableAt (U V : M → SU2) {x : M}
    (hU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)) x)
    (hV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (V y : Matrix2)) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (parallelFrameChange U V y : Matrix2)) x :=
  matrix_mdifferentiableAt_mul 𝓘(ℝ, E) (su2Inverse_mdifferentiableAt 𝓘(ℝ, E) V hV) hU

/-- Equal actual native parallel equations force the full matrix frame change to
have zero derivative. This is a differential theorem, not assumed atlas data. -/
theorem parallelFrameChange_mvfderiv_zero
    (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U V : M → SU2) {x : M}
    (hU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)) x)
    (hV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (V y : Matrix2)) x)
    (hUPDE : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (U y : Matrix2)) x v = -(A x v * (U x : Matrix2)))
    (hVPDE : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (V y : Matrix2)) x v = -(A x v * (V x : Matrix2))) :
    mvfderiv 𝓘(ℝ, E) (fun y => (parallelFrameChange U V y : Matrix2)) x = 0 := by
  have hvv : (V x : Matrix2) * (((V x)⁻¹ : SU2) : Matrix2) = 1 := by
    change ((V x * (V x)⁻¹ : SU2) : Matrix2) = 1
    simp
  apply ContinuousLinearMap.ext
  intro v
  change mvfderiv 𝓘(ℝ, E)
    (fun y => (((V y)⁻¹ : SU2) : Matrix2) * (U y : Matrix2)) x v = 0
  rw [matrix_mvfderiv_mul_apply 𝓘(ℝ, E) v
    (su2Inverse_mdifferentiableAt 𝓘(ℝ, E) V hV) hU,
    su2Inverse_mvfderiv_apply 𝓘(ℝ, E) V v hV, hUPDE, hVPDE]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [mul_assoc (((V x)⁻¹ : SU2) : Matrix2) (A x v * (V x : Matrix2))
      (((V x)⁻¹ : SU2) : Matrix2),
    mul_assoc (A x v) (V x : Matrix2) (((V x)⁻¹ : SU2) : Matrix2), hvv, mul_one]
  simp only [mul_assoc, add_neg_cancel]

/-- The full SU2 transition is genuinely locally constant on every actual open
common domain of two native parallel frames. No connected-overlap premise is needed. -/
theorem parallelFrameChange_locallyConstant [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U V : M → SU2)
    {S : Set M} (hS : IsOpen S)
    (hU : ∀ x ∈ S, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)) x)
    (hV : ∀ x ∈ S, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (V y : Matrix2)) x)
    (hUPDE : ∀ x ∈ S, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (U y : Matrix2)) x v = -(A x v * (U x : Matrix2)))
    (hVPDE : ∀ x ∈ S, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (V y : Matrix2)) x v = -(A x v * (V x : Matrix2))) :
    IsLocallyConstant (fun x : S => parallelFrameChange U V x.val) := by
  have hm := locallyConstant_on_of_mvfderiv_zero hS
    (fun y => (parallelFrameChange U V y : Matrix2))
    (fun x hx => parallelFrameChange_mdifferentiableAt U V (hU x hx) (hV x hx))
    (fun x hx => parallelFrameChange_mvfderiv_zero A U V (hU x hx) (hV x hx)
      (hUPDE x hx) (hVPDE x hx))
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [hm.eventually_eq x] with y hy
  exact Subtype.ext hy

end KnotHolonomy.Dots.Development.FlatCorrespondence
