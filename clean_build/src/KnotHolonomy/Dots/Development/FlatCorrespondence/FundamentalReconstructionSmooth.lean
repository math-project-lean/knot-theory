import KnotHolonomy.Dots.Development.FlatCorrespondence.FundamentalReconstruction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Smooth native section equivalence for faithful reconstruction

The actual fiber equivalence carries the existing native C∞ section carrier to
and from the existing original trivial-bundle C∞ carrier. Smoothness in both
directions is proved in genuine bundle charts; global distinguished frame
coordinates are never assumed continuous.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [LocallyPathConnectedSpace M]
  {ι κ : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))
  (D : SimplyConnectedOpenCover M κ) {b : M}
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (hsmooth : ∀ j x, x ∈ C.baseSet j →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞ (fun y => (U j y : Matrix2)) x)

include hsmooth

/-- Smooth native associated sections reconstruct to actual smooth original sections. -/
theorem reconstructedFundamentalSection_contMDiffAt (σ : (x : M) → (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) {x : M}
    (hσ : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, FundamentalFiber)) ∞
      (fun y => (⟨y, σ y⟩ : (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace)) x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, FundamentalFiber) ∞
      (reconstructedFundamentalSection C A U hU hPDE D p σ) x := by
  let i := D.indexAt x
  have hcoord := (Bundle.contMDiffAt_section (IB := 𝓘(ℝ, E)) (E := (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber) x).mp hσ
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, FundamentalFiber) ∞ (sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ) x at hcoord
  have hf := transportedLocalFrame_contMDiffAt C A U hU hPDE D p hsmooth i (D.mem_baseSet_at x)
  have heq : reconstructedFundamentalSection C A U hU hPDE D p σ =
      (fun y => ((transportedLocalFrame C A U hU hPDE D p) i y : Matrix2) *ᵥ sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ y) :=
    funext (reconstructedFundamentalSection_local C A U hU hPDE D p σ i)
  rw [heq]
  exact (matrixFundamentalAction.contDiff.contDiffAt.comp_contMDiffAt hf).clm_apply hcoord

/-- Actual smooth original sections reconstruct inversely to native associated smooth sections. -/
theorem reconstructedFundamentalInverseSection_contMDiffAt (ψ : M → FundamentalFiber) {x : M}
    (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, FundamentalFiber) ∞ ψ x) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, FundamentalFiber)) ∞
      (fun y => (⟨y, reconstructedFundamentalInverseSection C A U hU hPDE D p ψ y⟩ : (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace)) x := by
  apply (Bundle.contMDiffAt_section (IB := 𝓘(ℝ, E)) (E := (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber) x).mpr
  let i := D.indexAt x
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, FundamentalFiber) ∞
    (sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i (reconstructedFundamentalInverseSection C A U hU hPDE D p ψ)) x
  have hf := transportedLocalFrame_contMDiffAt C A U hU hPDE D p hsmooth i (D.mem_baseSet_at x)
  have hfi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞
      (fun y => ((((transportedLocalFrame C A U hU hPDE D p) i y)⁻¹ : SU2) : Matrix2)) x :=
    matrix_conjTranspose_contDiff.contDiffAt.comp_contMDiffAt hf
  have heq : sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i (reconstructedFundamentalInverseSection C A U hU hPDE D p ψ) =
      (fun y => ((((transportedLocalFrame C A U hU hPDE D p) i y)⁻¹ : SU2) : Matrix2) *ᵥ ψ y) :=
    funext (reconstructedFundamentalInverseSection_local C A U hU hPDE D p ψ i)
  rw [heq]
  exact (matrixFundamentalAction.contDiff.contDiffAt.comp_contMDiffAt hfi).clm_apply hψ

/-- The exact existing native smooth section carriers are genuinely real-linearly
equivalent under the constructed full SU2 faithful reconstruction. -/
def reconstructedFundamentalSmoothEquiv :
    ContMDiffSection 𝓘(ℝ, E) FundamentalFiber ∞ (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber ≃ₗ[ℝ]
      ContMDiffSection 𝓘(ℝ, E) FundamentalFiber ∞ (Bundle.Trivial M FundamentalFiber) where
  toFun σ := ⟨reconstructedFundamentalSection C A U hU hPDE D p σ, by
    apply (contMDiff_trivial_section_iff 𝓘(ℝ, E) FundamentalFiber _).mpr
    intro x
    exact reconstructedFundamentalSection_contMDiffAt C A U hU hPDE D p hsmooth σ (σ.contMDiff x)⟩
  invFun ψ := ⟨reconstructedFundamentalInverseSection C A U hU hPDE D p ψ, by
    have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, FundamentalFiber) ∞ ψ :=
      (contMDiff_trivial_section_iff 𝓘(ℝ, E) FundamentalFiber _).mp ψ.contMDiff
    intro x
    exact reconstructedFundamentalInverseSection_contMDiffAt C A U hU hPDE D p hsmooth ψ (hc x)⟩
  left_inv σ := by
    apply ContMDiffSection.ext
    intro x
    exact reconstructedFundamental_left_inv C A U hU hPDE D p x (σ x)
  right_inv ψ := by
    apply ContMDiffSection.ext
    intro x
    exact reconstructedFundamental_right_inv C A U hU hPDE D p x (ψ x)
  map_add' σ τ := by
    apply ContMDiffSection.ext
    intro x
    exact map_add (reconstructedFundamentalMap C A U hU hPDE D p x) (σ x) (τ x)
  map_smul' r σ := by
    apply ContMDiffSection.ext
    intro x
    exact map_smul (reconstructedFundamentalMap C A U hU hPDE D p x) r (σ x)

end KnotHolonomy.Dots.Development.FlatCorrespondence
