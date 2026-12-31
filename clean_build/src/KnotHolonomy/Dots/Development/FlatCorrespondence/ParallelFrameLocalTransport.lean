import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameHolonomy

/-!
# Actual local transport formula for the full SU2 frame covering

The native covering lift has constant discrete coordinates along every actual
continuous path contained in one frame domain. Reading the endpoints therefore
gives exactly U_i(y) U_i(x)⁻¹ in the original full SU2 fiber. This connects actual
covering monodromy to the genuine parallel frame, not just to abstract group laws.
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

/-- Actual discrete frame coordinates remain constant throughout a genuine path
whose image lies in that frame domain. -/
theorem parallelFramePathLift_chart_eq (i : ι) {x y : M} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ C.baseSet i) (g : SU2) (s t : I) :
    ((parallelFrameCoverCore C A U hU hPDE).localTriv i
      (discretePathLift (parallelFrameCoverCore C A U hU hPDE) γ g s)).2 =
    ((parallelFrameCoverCore C A U hU hPDE).localTriv i
      (discretePathLift (parallelFrameCoverCore C A U hU hPDE) γ g t)).2 := by
  have hc : IsLocallyConstant (fun z : I =>
      ((parallelFrameCoverCore C A U hU hPDE).localTriv i
        (discretePathLift (parallelFrameCoverCore C A U hU hPDE) γ g z)).2) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    exact discreteCurve_local_germ (parallelFrameCoverCore C A U hU hPDE)
      _ (discretePathLift (parallelFrameCoverCore C A U hU hPDE) γ g).continuous z i
      (by change (discretePathLift _ γ g z).proj ∈ C.baseSet i
          rw [discretePathLift_projection]
          exact hγ z)
  exact hc.apply_eq_of_preconnectedSpace s t

/-- Native covering monodromy has the exact full-group local-coordinate endpoint law. -/
theorem parallelFrameMonodromy_local_chart (i : ι) {x y : M} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ C.baseSet i) (g : SU2) :
    parallelFrameChange (U (C.indexAt y)) (U i) y *
      discreteMonodromyValue (parallelFrameCoverCore C A U hU hPDE) ⟦γ⟧ g =
    parallelFrameChange (U (C.indexAt x)) (U i) x * g := by
  have he := congrArg DiscretePrimitiveFiber.value
    (parallelFramePathLift_chart_eq C A U hU hPDE i γ hγ g 1 0)
  rw [discretePathLift_zero] at he
  change parallelFrameChange
      (U (C.indexAt (discretePathLift (parallelFrameCoverCore C A U hU hPDE) γ g 1).proj))
      (U i) (discretePathLift (parallelFrameCoverCore C A U hU hPDE) γ g 1).proj *
      discreteBundleValue (parallelFrameCoverCore C A U hU hPDE)
        (discretePathLift (parallelFrameCoverCore C A U hU hPDE) γ g 1) =
      parallelFrameChange (U (C.indexAt x)) (U i) x * g at he
  rw [discretePathLift_projection, γ.target] at he
  exact he

/-- Actual full SU2 transport on any path inside a frame domain is precisely the
parallel-frame endpoint change, with the original central holonomy retained. -/
theorem parallelFrameTransport_local (i : ι) {x y : M} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ C.baseSet i) :
    parallelFrameTransport C A U hU hPDE ⟦γ⟧ = U i y * (U i x)⁻¹ := by
  have he := parallelFrameMonodromy_local_chart C A U hU hPDE i γ hγ (U (C.indexAt x) x)⁻¹
  have hm := congrArg (fun g : SU2 => U i y * g) he
  simpa only [parallelFrameChange, mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left, mul_inv_cancel, mul_one,
    parallelFrameTransport] using hm

end KnotHolonomy.Dots.Development.FlatCorrespondence
