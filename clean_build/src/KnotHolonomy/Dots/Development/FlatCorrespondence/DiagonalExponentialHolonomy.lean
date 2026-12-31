import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalPrimitiveCover
import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleMonodromyClass

/-! Exact full-SU2 holonomy of genuine diagonal primitive frames. The native
covering comparison fixes the negative period sign and the actual based frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup M b →* SU2) (q : ι → M → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M))
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (diagonalPrimitiveFrame q i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (diagonalPrimitiveFrame q i y : Matrix2)) x v =
      -(A x v * (diagonalPrimitiveFrame q i x : Matrix2)))
  (hρ : ρ = 1)
include hρ

/-- The physical identity initial frame gives minus the actual primitive
monodromy phase, with no inverse/opposite convention left implicit. -/
theorem diagonalPrimitiveFrameHolonomy (γ : FundamentalGroup M b) :
    parallelFrameHolonomy C A (diagonalPrimitiveFrame q) hU hPDE b γ =
      Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection
        (primitiveMonodromy C p ρ q hshift γ 0)) := by
  have hinit : Family.SU2Characters.meridian
      (-SU2Coordinates.diagonalProjection (-q (C.indexAt b) b)) =
      (diagonalPrimitiveFrame q (C.indexAt b) b)⁻¹ := by
    simp only [diagonalPrimitiveFrame, map_neg, ← meridian_neg, neg_neg]
  rw [parallelFrameHolonomy_apply, parallelFrameTransport, ← hinit,
    ← diagonalPrimitiveCoverMap_monodromy C p ρ q hshift A hU hPDE hρ]
  have ht : representationTransport ρ (bundlePathFrame C p) γ = 1 := by
    unfold representationTransport
    rw [hρ]
    rfl
  rw [primitiveMonodromy_affine, ht, adjointLinear_one]
  change Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection (q (C.indexAt b) b)) *
    Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection
      (-q (C.indexAt b) b + primitiveMonodromy C p ρ q hshift γ 0)) = _
  rw [← meridian_add, map_add, map_neg]
  congr 1
  ring

/-- For the actual trivial action, the original base-frame normalization is
literal identity and the native cocycle is the genuine monodromy translation. -/
theorem trivialPrimitiveMonodromyCocycle_apply (γ : FundamentalGroup M b) :
    primitiveMonodromyCocycle C p ρ q hshift γ = primitiveMonodromy C p ρ q hshift γ 0 := by
  have hb : (show SU2 from representationBaseFrame C p ρ) = 1 := by
    change (ρ (bundlePathFrame C p b))⁻¹ = 1
    rw [hρ]
    exact inv_one
  rw [primitiveMonodromyCocycle_apply, framedPrimitiveMonodromy, hb, inv_one, adjointLinear_one]
  rfl

/-- Exact exponential holonomy of the supplied native primitive cocycle. Its
hypotheses retain actual frame differentiability and the genuine matrix PDE. -/
theorem diagonalPrimitiveFrameHolonomy_cocycle (γ : FundamentalGroup M b) :
    parallelFrameHolonomy C A (diagonalPrimitiveFrame q) hU hPDE b γ =
      Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection
        (primitiveMonodromyCocycle C p ρ q hshift γ)) := by
  rw [trivialPrimitiveMonodromyCocycle_apply C p ρ q hshift hρ]
  exact diagonalPrimitiveFrameHolonomy C p ρ q hshift A hU hPDE hρ γ

end KnotHolonomy.Dots.Development.FlatCorrespondence
