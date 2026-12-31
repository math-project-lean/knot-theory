import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameCoverAction

/-!
# Full SU2 holonomy from the actual parallel-frame covering

Native path-class monodromy is read in the original full-group fibers, normalized
to the identity at the starting point. Chronological composition is later
transport on the left, exactly as in BoundaryTransport.PathFunctor.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))

/-- Native covering transport interpreted in the original full SU2 fibers. -/
def parallelFrameTransport {x y : M} (γ : Path.Homotopic.Quotient x y) : SU2 :=
  U (C.indexAt y) y * discreteMonodromyValue (parallelFrameCoverCore C A U hU hPDE)
    γ (U (C.indexAt x) x)⁻¹

@[simp] theorem parallelFrameTransport_refl (x : M) :
    parallelFrameTransport C A U hU hPDE (Path.Homotopic.Quotient.refl x) = 1 := by
  simp only [parallelFrameTransport, discreteMonodromyValue_refl, mul_inv_cancel]

/-- Full SU2 transport composes in the fixed chronological order. -/
theorem parallelFrameTransport_trans {x y z : M}
    (γ : Path.Homotopic.Quotient x y) (η : Path.Homotopic.Quotient y z) :
    parallelFrameTransport C A U hU hPDE (γ.trans η) =
      parallelFrameTransport C A U hU hPDE η * parallelFrameTransport C A U hU hPDE γ := by
  have hm := parallelFrameMonodromy_right C A U hU hPDE η (U (C.indexAt y) y)⁻¹
    (U (C.indexAt y) y * discreteMonodromyValue (parallelFrameCoverCore C A U hU hPDE)
      γ (U (C.indexAt x) x)⁻¹)
  simp only [inv_mul_cancel_left] at hm
  unfold parallelFrameTransport
  rw [discreteMonodromyValue_trans, hm]
  simp only [mul_assoc]

/-- Genuine reversal on actual path classes. -/
theorem parallelFrameTransport_symm {x y : M} (γ : Path.Homotopic.Quotient x y) :
    parallelFrameTransport C A U hU hPDE γ.symm = (parallelFrameTransport C A U hU hPDE γ)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← parallelFrameTransport_trans, Path.Homotopic.Quotient.trans_symm,
    parallelFrameTransport_refl]

/-- The actual based full SU2 representation of the genuine frame covering.
Mathlib's reversed loop multiplication matches the fixed chronological law. -/
def parallelFrameHolonomy (b : M) : FundamentalGroup M b →* SU2 where
  toFun := parallelFrameTransport C A U hU hPDE
  map_one' := parallelFrameTransport_refl C A U hU hPDE b
  map_mul' γ η := parallelFrameTransport_trans C A U hU hPDE η γ

@[simp] theorem parallelFrameHolonomy_apply (b : M) (γ : FundamentalGroup M b) :
    parallelFrameHolonomy C A U hU hPDE b γ = parallelFrameTransport C A U hU hPDE γ := rfl

/-- The physical identity normalization is exactly the based-fiber holonomy convention
s⁻¹·monodromy(γ,s), where s is the identity point's distinguished cover coordinate. -/
theorem parallelFrameHolonomy_baseConvention (b : M) (γ : FundamentalGroup M b) :
    parallelFrameHolonomy C A U hU hPDE b γ =
      ((U (C.indexAt b) b)⁻¹)⁻¹ *
        discreteMonodromyValue (parallelFrameCoverCore C A U hU hPDE) γ (U (C.indexAt b) b)⁻¹ := by
  simp only [parallelFrameHolonomy_apply, parallelFrameTransport, inv_inv]

end KnotHolonomy.Dots.Development.FlatCorrespondence
