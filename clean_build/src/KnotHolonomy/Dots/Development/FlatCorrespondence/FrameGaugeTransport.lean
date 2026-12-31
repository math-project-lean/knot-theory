import KnotHolonomy.Dots.Development.FlatCorrespondence.FrameGaugeCoverMap

/-!
# Full gauge covariance of actual covering transport

The actual continuous map of native full-frame coverings carries genuine
continuous path lifts to genuine path lifts. Native uniqueness proves covariance
on every continuous path class, without a smooth-path approximation or ODE claim.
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι κ : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hUPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))
  (D : SimplyConnectedOpenCover M κ)
  (B : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (V : κ → M → SU2)
  (hV : ∀ j x, x ∈ D.baseSet j →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (V j y : Matrix2)) x)
  (hVPDE : ∀ j x, x ∈ D.baseSet j → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (V j y : Matrix2)) x v = -(B x v * (V j x : Matrix2)))
  (g : M → SU2)
  (hg : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun x => (g x : Matrix2)))
  (hAB : manifoldGaugeTransform 𝓘(ℝ, E) A g = B)

include hg hAB

/-- The actual covering map induced by a genuine gauge carries every native
continuous path lift to the native target lift with its literal initial value. -/
theorem parallelFramePathLift_gauge {a z : M} (γ : Path a z) (v : SU2) :
    (fun t => parallelFrameGaugeCoverMap C A U hU hUPDE D B V hV hVPDE g
      (discretePathLift (parallelFrameCoverCore C A U hU hUPDE) γ v t)) =
      discretePathLift (parallelFrameCoverCore D B V hV hVPDE) γ
        ((V (D.indexAt a) a)⁻¹ * (g a * (U (C.indexAt a) a * v))) := by
  apply discretePathLift_unique (parallelFrameCoverCore D B V hV hVPDE) γ
  · exact (parallelFrameGaugeCoverMap_continuous C A U hU hUPDE D B V hV hVPDE g hg hAB).comp
      (discretePathLift (parallelFrameCoverCore C A U hU hUPDE) γ v).continuous
  · intro t
    exact discretePathLift_projection (parallelFrameCoverCore C A U hU hUPDE) γ v t
  · rw [discretePathLift_zero]
    rfl

/-- The native full-group monodromy coordinates obey the exact gauge relation,
proved by actual lift uniqueness on representatives and native homotopy descent. -/
theorem parallelFrameMonodromy_gauge {a z : M} (γ : Path.Homotopic.Quotient a z) (v : SU2) :
    (V (D.indexAt z) z)⁻¹ *
      (g z * (U (C.indexAt z) z * discreteMonodromyValue (parallelFrameCoverCore C A U hU hUPDE) γ v)) =
    discreteMonodromyValue (parallelFrameCoverCore D B V hV hVPDE) γ
      ((V (D.indexAt a) a)⁻¹ * (g a * (U (C.indexAt a) a * v))) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [discreteMonodromyValue_path, discreteMonodromyValue_path]
  have he := congrArg (discreteBundleValue (parallelFrameCoverCore D B V hV hVPDE))
    (congrFun (parallelFramePathLift_gauge C A U hU hUPDE D B V hV hVPDE g hg hAB γ v) 1)
  change (V (D.indexAt (discretePathLift (parallelFrameCoverCore C A U hU hUPDE) γ v 1).proj)
      (discretePathLift (parallelFrameCoverCore C A U hU hUPDE) γ v 1).proj)⁻¹ *
    (g (discretePathLift (parallelFrameCoverCore C A U hU hUPDE) γ v 1).proj *
      (U (C.indexAt (discretePathLift (parallelFrameCoverCore C A U hU hUPDE) γ v 1).proj)
        (discretePathLift (parallelFrameCoverCore C A U hU hUPDE) γ v 1).proj *
        discreteBundleValue (parallelFrameCoverCore C A U hU hUPDE)
          (discretePathLift (parallelFrameCoverCore C A U hU hUPDE) γ v 1))) = _ at he
  rw [discretePathLift_projection, γ.target] at he
  exact he

/-- Actual full-SU2 parallel transport transforms by endpoint gauge values in
the fixed chronological order, on every actual continuous path class. -/
theorem parallelFrameTransport_gauge {a z : M} (γ : Path.Homotopic.Quotient a z) :
    parallelFrameTransport D B V hV hVPDE γ =
      g z * parallelFrameTransport C A U hU hUPDE γ * (g a)⁻¹ := by
  have hm := parallelFrameMonodromy_gauge C A U hU hUPDE D B V hV hVPDE g hg hAB γ
    (U (C.indexAt a) a)⁻¹
  rw [mul_inv_cancel, mul_one,
    parallelFrameMonodromy_right D B V hV hVPDE γ (V (D.indexAt a) a)⁻¹ (g a)] at hm
  have he := congrArg (fun w : SU2 => V (D.indexAt z) z * w * (g a)⁻¹) hm
  simpa only [parallelFrameTransport, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using he.symm

/-- The recovered full holonomy is conjugated by the actual base-frame gauge
value. The central subgroup is retained throughout the covering construction. -/
theorem parallelFrameHolonomy_gauge (b : M) (γ : FundamentalGroup M b) :
    parallelFrameHolonomy D B V hV hVPDE b γ =
      g b * parallelFrameHolonomy C A U hU hUPDE b γ * (g b)⁻¹ :=
  parallelFrameTransport_gauge C A U hU hUPDE D B V hV hVPDE g hg hAB γ

/-- A genuine based gauge gives literal equality of the original full
representations, with no inverse or opposite-group ambiguity. -/
theorem parallelFrameHolonomy_basedGauge (b : M) (hb : g b = 1) :
    parallelFrameHolonomy C A U hU hUPDE b = parallelFrameHolonomy D B V hV hVPDE b := by
  apply MonoidHom.ext
  intro γ
  have h := parallelFrameHolonomy_gauge C A U hU hUPDE D B V hV hVPDE g hg hAB b γ
  simpa only [hb, one_mul, inv_one, mul_one] using h.symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
