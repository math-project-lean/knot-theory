import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameTransitions

/-! Two genuine global parallel frames on a connected native base differ
by a single full SU2 right factor. The factor is derived from the native PDE. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [PreconnectedSpace M]
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U V : M → SU2)
  (hU : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)))
  (hV : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (V y : Matrix2)))
  (hUPDE : ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
    mvfderiv 𝓘(ℝ, E) (fun y => (U y : Matrix2)) x v = -(A x v * (U x : Matrix2)))
  (hVPDE : ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
    mvfderiv 𝓘(ℝ, E) (fun y => (V y : Matrix2)) x v = -(A x v * (V x : Matrix2)))

include hU hV hUPDE hVPDE

/-- Native zero derivative and connectedness force the actual full-group
frame ratio to equal its value at the chosen point. -/
theorem parallelFrameChange_global_eq (x a : M) :
    parallelFrameChange U V x = parallelFrameChange U V a := by
  have hc : IsLocallyConstant (fun x : (univ : Set M) => parallelFrameChange U V x.val) :=
    parallelFrameChange_locallyConstant (E := E) (M := M) A U V isOpen_univ
    (fun x _ => hU x) (fun x _ => hV x) (fun x _ => hUPDE x) (fun x _ => hVPDE x)
  have hd : IsLocallyConstant (fun x : M => parallelFrameChange U V x) :=
    IsLocallyConstant.comp_continuous
      (g := fun x : (univ : Set M) => parallelFrameChange U V x.val)
      (f := fun x : M => (⟨x, mem_univ x⟩ : (univ : Set M))) hc
      ((continuous_id : Continuous (fun x : M => x)).subtype_mk (fun _ => mem_univ _))
  exact hd.apply_eq_of_preconnectedSpace x a

/-- The corresponding genuine global right-factor formula retains central
SU2 values and the original left parallel-column convention. -/
theorem globalParallelFrame_rightFactor (x a : M) : U x = V x * ((V a)⁻¹ * U a) := by
  have he := parallelFrameChange_global_eq A U V hU hV hUPDE hVPDE x a
  change (V x)⁻¹ * U x = (V a)⁻¹ * U a at he
  calc
    U x = V x * ((V x)⁻¹ * U x) := by group
    _ = V x * ((V a)⁻¹ * U a) := by rw [he]

end KnotHolonomy.Dots.Development.FlatCorrespondence
