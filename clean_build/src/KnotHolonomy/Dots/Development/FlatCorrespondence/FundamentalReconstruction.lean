import KnotHolonomy.Dots.Development.FlatCorrespondence.PrincipalReconstruction
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFundamentalGauge

/-!
# Faithful native associated-bundle reconstruction

The fiber maps are the existing full SU2 defining action on the unchanged
FundamentalFiber. Explicit inverses and actual local chart formulas are proved.
They act on the unchanged representation-derived native bundle, not a replacement
section carrier or a globally assumed frame.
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


/-- Actual bounded fiber map from the native faithful bundle to the original defining fiber. -/
def reconstructedFundamentalMap (x : M) : (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x →L[ℝ] FundamentalFiber :=
  fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)

/-- The actual inverse fiber map is given by the full inverse SU2 action. -/
def reconstructedFundamentalInverse (x : M) : FundamentalFiber →L[ℝ] (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x :=
  fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)⁻¹

theorem reconstructedFundamental_left_inv (x : M) (v : (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) :
    reconstructedFundamentalInverse C A U hU hPDE D p x
      (reconstructedFundamentalMap C A U hU hPDE D p x v) = v := by
  change fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)⁻¹ (fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x) v) = v
  rw [← fundamentalAction_mul, inv_mul_cancel, fundamentalAction_one]

theorem reconstructedFundamental_right_inv (x : M) (v : FundamentalFiber) :
    reconstructedFundamentalMap C A U hU hPDE D p x
      (reconstructedFundamentalInverse C A U hU hPDE D p x v) = v := by
  change fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x) (fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)⁻¹ v) = v
  rw [← fundamentalAction_mul, mul_inv_cancel, fundamentalAction_one]

/-- Genuine real continuous-linear fiber equivalence in the original norms. -/
def reconstructedFundamentalEquiv (x : M) : (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x ≃L[ℝ] FundamentalFiber where
  toFun := reconstructedFundamentalMap C A U hU hPDE D p x
  invFun := reconstructedFundamentalInverse C A U hU hPDE D p x
  left_inv := reconstructedFundamental_left_inv C A U hU hPDE D p x
  right_inv := reconstructedFundamental_right_inv C A U hU hPDE D p x
  map_add' := map_add (reconstructedFundamentalMap C A U hU hPDE D p x)
  map_smul' := map_smul (reconstructedFundamentalMap C A U hU hPDE D p x)
  continuous_toFun := (reconstructedFundamentalMap C A U hU hPDE D p x).continuous
  continuous_invFun := (reconstructedFundamentalInverse C A U hU hPDE D p x).continuous

/-- Actual section realization in the original trivial defining bundle. -/
def reconstructedFundamentalSection (σ : (x : M) → (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) : M → FundamentalFiber :=
  fun x => reconstructedFundamentalMap C A U hU hPDE D p x (σ x)

/-- Actual inverse realization, valued in the unchanged native associated fibers. -/
def reconstructedFundamentalInverseSection (ψ : M → FundamentalFiber) : (x : M) → (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x :=
  fun x => reconstructedFundamentalInverse C A U hU hPDE D p x (ψ x)

/-- The native local chart formula uses a genuine original-connection parallel frame. -/
theorem reconstructedFundamentalSection_local (σ : (x : M) → (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) (i : κ) (x : M) :
    reconstructedFundamentalSection C A U hU hPDE D p σ x =
      fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) i x) (sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ x) := by
  change fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x) (σ x) =
    fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) i x) (fundamentalAction
      (representationTransition D p (parallelFrameHolonomy C A U hU hPDE b) (D.indexAt x) i x) (σ x))
  rw [transportedLocalFrame_representationTransition, ← fundamentalAction_mul, mul_inv_cancel_left]

/-- Actual local coordinates of the inverse are the genuine inverse frame action. -/
theorem reconstructedFundamentalInverseSection_local (ψ : M → FundamentalFiber) (i : κ) (x : M) :
    sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i (reconstructedFundamentalInverseSection C A U hU hPDE D p ψ) x =
      fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) i x)⁻¹ (ψ x) := by
  change fundamentalAction
      (representationTransition D p (parallelFrameHolonomy C A U hU hPDE b) (D.indexAt x) i x)
      (fundamentalAction ((transportedLocalFrame C A U hU hPDE D p) (D.indexAt x) x)⁻¹ (ψ x)) = _
  rw [transportedLocalFrame_representationTransition, ← fundamentalAction_mul]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Genuine native differentiability is carried to the original defining section. -/
theorem reconstructedFundamentalSection_mdifferentiableAt (σ : (x : M) → (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, FundamentalFiber))
      (fun y => (⟨y, σ y⟩ : (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace)) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, FundamentalFiber)
      (reconstructedFundamentalSection C A U hU hPDE D p σ) x := by
  let i := D.indexAt x
  have hcoord := sectionCoordinate_preferred_mdifferentiable 𝓘(ℝ, E) (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) σ x hσ
  change MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, FundamentalFiber)
    (sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ) x at hcoord
  have hf := transportedLocalFrame_mdifferentiableAt C A U hU hPDE D p i (D.mem_baseSet_at x)
  have heq : reconstructedFundamentalSection C A U hU hPDE D p σ =
      (fun y => ((transportedLocalFrame C A U hU hPDE D p) i y : Matrix2) *ᵥ sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ y) :=
    funext (reconstructedFundamentalSection_local C A U hU hPDE D p σ i)
  rw [heq]
  exact matrixMulVec_mdifferentiableAt 𝓘(ℝ, E) hf hcoord

/-- The original defining connection and the unchanged associated native connection
are literally intertwined on every genuinely differentiable native section. -/
theorem reconstructedFundamentalSection_connection (σ : (x : M) → (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).Fiber x) {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, FundamentalFiber))
      (fun y => (⟨y, σ y⟩ : (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)).TotalSpace)) x) (v : TangentSpace 𝓘(ℝ, E) x) :
    nativeFundamentalConnection 𝓘(ℝ, E) A
      (reconstructedFundamentalSection C A U hU hPDE D p σ) x v =
      reconstructedFundamentalMap C A U hU hPDE D p x
        (fundamentalBundleConnection D p (parallelFrameHolonomy C A U hU hPDE b) 𝓘(ℝ, E) σ x v) := by
  let i := D.indexAt x
  have hi : x ∈ D.baseSet i := D.mem_baseSet_at x
  have hcoord := sectionCoordinate_preferred_mdifferentiable 𝓘(ℝ, E) (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) σ x hσ
  change MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, FundamentalFiber)
    (sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ) x at hcoord
  have hf := transportedLocalFrame_mdifferentiableAt C A U hU hPDE D p i hi
  have heq : reconstructedFundamentalSection C A U hU hPDE D p σ =
      (fun y => ((transportedLocalFrame C A U hU hPDE D p) i y : Matrix2) *ᵥ sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ y) :=
    funext (reconstructedFundamentalSection_local C A U hU hPDE D p σ i)
  rw [nativeFundamentalConnection_apply, heq,
    matrixMulVec_mvfderiv_apply 𝓘(ℝ, E) v hf hcoord,
    transportedLocalFrame_mvfderiv C A U hU hPDE D p i hi]
  change (-(A x v * ((transportedLocalFrame C A U hU hPDE D p) i x : Matrix2))) *ᵥ sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ x +
      ((transportedLocalFrame C A U hU hPDE D p) i x : Matrix2) *ᵥ mvfderiv 𝓘(ℝ, E) (sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ) x v +
      A x v *ᵥ (((transportedLocalFrame C A U hU hPDE D p) i x : Matrix2) *ᵥ sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ x) =
      ((transportedLocalFrame C A U hU hPDE D p) i x : Matrix2) *ᵥ mvfderiv 𝓘(ℝ, E) (sectionCoordinate (fundamentalBundleCore D p (parallelFrameHolonomy C A U hU hPDE b)) i σ) x v
  rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  abel

end KnotHolonomy.Dots.Development.FlatCorrespondence
