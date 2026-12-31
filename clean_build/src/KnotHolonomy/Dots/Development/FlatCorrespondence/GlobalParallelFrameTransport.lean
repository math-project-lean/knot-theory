import KnotHolonomy.Dots.Development.FlatCorrespondence.FrameGaugeTransport

/-!
# Full transport in an actual global parallel frame

Repeating a genuine global frame on the existing open cover gives identity
coordinate transitions. A constant discrete-coordinate lift is constructed for
every continuous path. Native lift uniqueness and the already proved identity
gauge comparison identify transport in any genuine frame atlas. No smooth-path
approximation or adjoint-only interpretation is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (V : M → SU2)
  (hV : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun x => (V x : Matrix2)))
  (hVPDE : ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
    mvfderiv 𝓘(ℝ, E) (fun y => (V y : Matrix2)) x v = -(A x v * (V x : Matrix2)))

/-- In the repeated global frame, every actual continuous path lift has its
literal constant discrete coordinate. -/
theorem repeatedParallelFrameMonodromy {x y : M} (γ : Path.Homotopic.Quotient x y) (g : SU2) :
    discreteMonodromyValue
      (parallelFrameCoverCore C A (fun _ : ι => V) (fun _ z _ => hV z)
        (fun _ z _ => hVPDE z)) γ g = g := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  let Z := parallelFrameCoverCore C A (fun _ : ι => V) (fun _ z _ => hV z)
    (fun _ z _ => hVPDE z)
  let sectionMap : I → Z.TotalSpace := fun t => ⟨γ t, ⟨g⟩⟩
  have hs : Continuous sectionMap := by
    apply continuous_discreteCurve_of_local_germs Z
    · exact γ.continuous
    · intro t i ht
      filter_upwards [] with s
      apply DiscretePrimitiveFiber.ext
      change ((V (γ s))⁻¹ * V (γ s)) * g = ((V (γ t))⁻¹ * V (γ t)) * g
      simp
  have he : sectionMap = discretePathLift Z γ g := by
    apply discretePathLift_unique Z γ g sectionMap hs
    · intro t
      rfl
    · exact congrArg (fun z : M => (⟨z, ⟨g⟩⟩ : Z.TotalSpace)) γ.source
  have h := congrArg (fun f : I → Z.TotalSpace => discreteBundleValue Z (f 1)) he
  exact h.symm

/-- Full SU2 endpoint transport in a genuine global parallel frame. -/
theorem repeatedParallelFrameTransport {x y : M} (γ : Path.Homotopic.Quotient x y) :
    parallelFrameTransport C A (fun _ : ι => V) (fun _ z _ => hV z)
      (fun _ z _ => hVPDE z) γ = V y * (V x)⁻¹ := by
  unfold parallelFrameTransport
  rw [repeatedParallelFrameMonodromy]

variable (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hUPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))

include hV hVPDE in
/-- The native all-path identity-gauge comparison transfers the endpoint formula
to any actual local parallel atlas of the same original connection. -/
theorem parallelFrameTransport_of_globalFrame {x y : M} (γ : Path.Homotopic.Quotient x y) :
    parallelFrameTransport C A U hU hUPDE γ = V y * (V x)⁻¹ := by
  have h := parallelFrameTransport_gauge C A (fun _ : ι => V) (fun _ z _ => hV z)
    (fun _ z _ => hVPDE z) C A U hU hUPDE (fun _ => 1)
    (mdifferentiable_const) (manifoldGaugeTransform_one 𝓘(ℝ, E) A) γ
  simpa only [one_mul, inv_one, mul_one,
    repeatedParallelFrameTransport C A V hV hVPDE] using h

include V hV hVPDE in
/-- A true global full-SU2 parallel frame forces literal trivial full holonomy,
including the center, on the actual based fundamental group. -/
theorem parallelFrameHolonomy_eq_one_of_globalFrame (b : M) :
    parallelFrameHolonomy C A U hU hUPDE b = 1 := by
  apply MonoidHom.ext
  intro γ
  rw [parallelFrameHolonomy_apply,
    parallelFrameTransport_of_globalFrame C A V hV hVPDE U hU hUPDE]
  exact mul_inv_cancel _

end KnotHolonomy.Dots.Development.FlatCorrespondence
