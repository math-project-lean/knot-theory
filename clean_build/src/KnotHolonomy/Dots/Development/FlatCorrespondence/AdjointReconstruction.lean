import KnotHolonomy.Dots.Development.FlatCorrespondence.PrincipalReconstruction
import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameAdjointDerivative

/-!
# Native adjoint reconstruction on the unchanged associated bundle

The full SU2 principal reconstruction supplies the actual adjoint fiber maps.
Their inverse and native chart formulas are proved, and the original native
adjoint connection is intertwined on genuinely differentiable sections. This
uses the original real su2 carrier and norm, without a complexification double count.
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
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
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

/-- Actual bounded adjoint fiber map in the inherited real su2 norm. -/
def reconstructedAdjointMap (x : M) : (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x →L[ℝ] su2 :=
  (adjointLinear ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)).toContinuousLinearMap

/-- The full SU2 inverse supplies the actual inverse adjoint fiber map. -/
def reconstructedAdjointInverse (x : M) : su2 →L[ℝ] (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x :=
  (adjointLinear ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)⁻¹).toContinuousLinearMap

theorem reconstructedAdjoint_left_inv (x : M) (v : (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) :
    reconstructedAdjointInverse C A U hU hPDE D p x
      (reconstructedAdjointMap C A U hU hPDE D p x v) = v := by
  change (adjointLinear ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)⁻¹ * adjointLinear ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)) v = v
  rw [← adjointLinear_mul, inv_mul_cancel, adjointLinear_one]
  rfl

theorem reconstructedAdjoint_right_inv (x : M) (v : su2) :
    reconstructedAdjointMap C A U hU hPDE D p x
      (reconstructedAdjointInverse C A U hU hPDE D p x v) = v := by
  change (adjointLinear ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x) * adjointLinear ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)⁻¹) v = v
  rw [← adjointLinear_mul, mul_inv_cancel, adjointLinear_one]
  rfl

/-- Actual real continuous-linear equivalence of the unchanged adjoint fibers. -/
def reconstructedAdjointEquiv (x : M) : (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x ≃L[ℝ] su2 where
  toFun := reconstructedAdjointMap C A U hU hPDE D p x
  invFun := reconstructedAdjointInverse C A U hU hPDE D p x
  left_inv := reconstructedAdjoint_left_inv C A U hU hPDE D p x
  right_inv := reconstructedAdjoint_right_inv C A U hU hPDE D p x
  map_add' := map_add (reconstructedAdjointMap C A U hU hPDE D p x)
  map_smul' := map_smul (reconstructedAdjointMap C A U hU hPDE D p x)
  continuous_toFun := (reconstructedAdjointMap C A U hU hPDE D p x).continuous
  continuous_invFun := (reconstructedAdjointInverse C A U hU hPDE D p x).continuous

/-- Actual native adjoint section realization in the original trivial bundle. -/
def reconstructedAdjointSection (σ : (x : M) → (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) : M → su2 :=
  fun x => reconstructedAdjointMap C A U hU hPDE D p x (σ x)

/-- Actual inverse section realization on the original associated fibers. -/
def reconstructedAdjointInverseSection (ψ : M → su2) : (x : M) → (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x :=
  fun x => reconstructedAdjointInverse C A U hU hPDE D p x (ψ x)

/-- The exact native local chart formula retains the real adjoint action. -/
theorem reconstructedAdjointSection_local (σ : (x : M) → (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) (i : κ) (x : M) :
    reconstructedAdjointSection C A U hU hPDE D p σ x = adjointLinear ((transportedLocalFrame C A U hU hPDE D p) i x) (sectionCoordinate (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ x) := by
  change adjointLinear ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x) (σ x) =
    (adjointLinear ((transportedLocalFrame C A U hU hPDE D p) i x) * adjointLinear
      (representationTransition D p (parallelFrameHolonomy C A U hU hPDE b) (D.indexAt x) i x)) (σ x)
  rw [transportedLocalFrame_representationTransition, ← adjointLinear_mul, mul_inv_cancel_left]

/-- Actual inverse section coordinates are the inverse full-frame adjoint action. -/
theorem reconstructedAdjointInverseSection_local (ψ : M → su2) (i : κ) (x : M) :
    sectionCoordinate (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i (reconstructedAdjointInverseSection C A U hU hPDE D p ψ) x =
      adjointLinear ((transportedLocalFrame C A U hU hPDE D p) i x)⁻¹ (ψ x) := by
  change (adjointLinear
      (representationTransition D p (parallelFrameHolonomy C A U hU hPDE b) (D.indexAt x) i x) *
      adjointLinear ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)⁻¹) (ψ x) = _
  rw [transportedLocalFrame_representationTransition, ← adjointLinear_mul]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Genuine native section differentiability is preserved by actual reconstruction. -/
theorem reconstructedAdjointSection_mdifferentiableAt (σ : (x : M) → (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, su2))
      (fun y => (⟨y, σ y⟩ : (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace)) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, su2) (reconstructedAdjointSection C A U hU hPDE D p σ) x := by
  let i := D.indexAt x
  have hcoord := sectionCoordinate_preferred_mdifferentiable 𝓘(ℝ, E) (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) σ x hσ
  change MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, su2) (sectionCoordinate (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ) x at hcoord
  have hf := transportedLocalFrame_mdifferentiableAt C A U hU hPDE D p i (D.mem_baseSet_at x)
  have heq : reconstructedAdjointSection C A U hU hPDE D p σ =
      (fun y => adjointLinear ((transportedLocalFrame C A U hU hPDE D p) i y) (sectionCoordinate (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ y)) :=
    funext (reconstructedAdjointSection_local C A U hU hPDE D p σ i)
  rw [heq]
  exact adjointLinear_mdifferentiableAt 𝓘(ℝ, E) _ _ hf hcoord

/-- Literal identification of the original adjoint native connection with the
unchanged associated native connection, on genuinely differentiable sections. -/
theorem reconstructedAdjointSection_connection (hA : ∀ x v, A x v ∈ su2)
    (σ : (x : M) → (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, su2))
      (fun y => (⟨y, σ y⟩ : (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace)) x) (v : TangentSpace 𝓘(ℝ, E) x) :
    nativeAdjointConnection 𝓘(ℝ, E) A hA (reconstructedAdjointSection C A U hU hPDE D p σ) x v =
      reconstructedAdjointMap C A U hU hPDE D p x (coreChartConnection 𝓘(ℝ, E) (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) σ x v) := by
  let i := D.indexAt x
  have hi : x ∈ D.baseSet i := D.mem_baseSet_at x
  have hcoord := sectionCoordinate_preferred_mdifferentiable 𝓘(ℝ, E) (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) σ x hσ
  change MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, su2) (sectionCoordinate (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ) x at hcoord
  have hf := transportedLocalFrame_mdifferentiableAt C A U hU hPDE D p i hi
  have heq : reconstructedAdjointSection C A U hU hPDE D p σ =
      (fun y => adjointLinear ((transportedLocalFrame C A U hU hPDE D p) i y) (sectionCoordinate (adjointBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ y)) :=
    funext (reconstructedAdjointSection_local C A U hU hPDE D p σ i)
  rw [heq]
  exact parallelFrame_adjoint_nativeDerivative 𝓘(ℝ, E) A hA _ _ hf hcoord
    (transportedLocalFrame_mvfderiv C A U hU hPDE D p i hi) v

end KnotHolonomy.Dots.Development.FlatCorrespondence
