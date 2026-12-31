import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameHolonomy
import KnotHolonomy.Dots.Development.FlatCorrespondence.RepresentationFrameCover

/-! Full-SU2 holonomy of compatible original frames, using the already proved
intrinsic representation frame-cover round trip with its explicit base frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x) (ρ : FundamentalGroup M b →* SU2)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (F : ι → M → SU2)
  (hD : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (F i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (F i y : Matrix2)) x v = -(A x v * (F i x : Matrix2)))
  (hF : ∀ i j x, F j x * representationTransition C p ρ i j x = F i x)

include hF in
/-- The genuine original parallel-frame cover equals the already constructed
full representation frame cover, with the same actual transition functions. -/
theorem compatibleFrame_cover_eq :
    parallelFrameCoverCore C A F hD hPDE = representationFrameCoverCore C p ρ := by
  have hc (i j : ι) (x : M) : parallelFrameChange (F i) (F j) x = representationTransition C p ρ i j x := by
    unfold parallelFrameChange
    rw [← hF i j x, inv_mul_cancel_left]
  unfold parallelFrameCoverCore representationFrameCoverCore
  congr 1
  funext i j x g
  rw [hc]

include hF in
/-- Full original frame holonomy is exactly rho conjugated by the actual
image of its specified representation base frame; no opposite or inverse is hidden. -/
theorem compatibleFrame_holonomy (γ : FundamentalGroup M b) :
    parallelFrameHolonomy C A F hD hPDE b γ =
      (F (C.indexAt b) b * (show SU2 from representationBaseFrame C p ρ)) * ρ γ *
        (F (C.indexAt b) b * (show SU2 from representationBaseFrame C p ρ))⁻¹ := by
  rw [parallelFrameHolonomy_apply, parallelFrameTransport,
    compatibleFrame_cover_eq C p ρ A F hD hPDE hF, representationFrameMonodromy]
  have hb := bundleCarry_loop_baseFrame C p ρ γ
  change representationTransport ρ (bundlePathFrame C p) γ * (show SU2 from representationBaseFrame C p ρ) =
    (show SU2 from representationBaseFrame C p ρ) * ρ γ at hb
  have ht : representationTransport ρ (bundlePathFrame C p) γ =
      (show SU2 from representationBaseFrame C p ρ) * ρ γ *
        (show SU2 from representationBaseFrame C p ρ)⁻¹ := (eq_mul_inv_iff_mul_eq).mpr hb
  rw [ht]
  group

include hF in
/-- Exact based normalization gives literal recovery of the original full
representation, retaining central holonomy throughout. -/
theorem compatibleFrame_holonomy_normalized
    (hbase : F (C.indexAt b) b * (show SU2 from representationBaseFrame C p ρ) = 1) :
    parallelFrameHolonomy C A F hD hPDE b = ρ := by
  apply MonoidHom.ext
  intro γ
  rw [compatibleFrame_holonomy C p ρ A F hD hPDE hF, hbase]
  simp

end KnotHolonomy.Dots.Development.FlatCorrespondence
