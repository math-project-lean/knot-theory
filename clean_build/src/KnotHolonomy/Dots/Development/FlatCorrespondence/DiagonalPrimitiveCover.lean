import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalExponentialCalculus
import KnotHolonomy.Dots.Development.FlatCorrespondence.FrameGaugeTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveMonodromyCohomology

/-! The genuine map from a primitive-correction covering to a full SU2 frame
covering. Its native continuity is proved from exact chart coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup M b →* SU2) (q : ι → M → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))

/-- The actual full-SU2 candidate frame from a real diagonal local primitive. -/
def diagonalPrimitiveFrame (i : ι) (x : M) : SU2 :=
  Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection (q i x))

variable (A : TangentMatrixForm 𝓘(ℝ, E) (M := M))
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (diagonalPrimitiveFrame q i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (diagonalPrimitiveFrame q i y : Matrix2)) x v =
      -(A x v * (diagonalPrimitiveFrame q i x : Matrix2)))

/-- Apply the full diagonal exponential to the actual correction-cover fiber.
The sign is negative, as required by the parallel-column equation dU=-AU. -/
def diagonalPrimitiveCoverMap (e : (adjointPrimitiveCore C p ρ q hshift).TotalSpace) :
    (parallelFrameCoverCore C A (diagonalPrimitiveFrame q) hU hPDE).TotalSpace :=
  ⟨e.proj, ⟨Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection e.2.value)⟩⟩

variable (hρ : ρ = 1)
include hρ

/-- Exact native chart formula proves the covering map's sign and transition
compatibility; it retains full SU2 and does not pass through Ad. -/
theorem diagonalPrimitiveCoverMap_localTriv (i : ι)
    (e : (adjointPrimitiveCore C p ρ q hshift).TotalSpace) :
    ((parallelFrameCoverCore C A (diagonalPrimitiveFrame q) hU hPDE).localTriv i
      (diagonalPrimitiveCoverMap C p ρ q hshift A hU hPDE e)).2 =
    ⟨Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection
      (((adjointPrimitiveCore C p ρ q hshift).localTriv i e).2.value))⟩ := by
  apply DiscretePrimitiveFiber.ext
  change (diagonalPrimitiveFrame q i e.proj)⁻¹ *
      diagonalPrimitiveFrame q (C.indexAt e.proj) e.proj *
      Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection e.2.value) =
    Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection
      (adjointLinear (ρ _) e.2.value -
        (q i e.proj - adjointLinear (ρ _) (q (C.indexAt e.proj) e.proj))))
  have hg (g : FundamentalGroup M b) : ρ g = 1 := by rw [hρ]; rfl
  rw [hg, adjointLinear_one]
  change (diagonalPrimitiveFrame q i e.proj)⁻¹ *
      diagonalPrimitiveFrame q (C.indexAt e.proj) e.proj *
      Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection e.2.value) =
    Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection
      (e.2.value - (q i e.proj - q (C.indexAt e.proj) e.proj)))
  simp only [diagonalPrimitiveFrame, ← meridian_neg, neg_neg, map_sub]
  rw [← meridian_add, ← meridian_add]
  congr 1
  ring

/-- The map is continuous for the actual native discrete covering topologies,
proved from their locally constant chart coordinates. -/
theorem diagonalPrimitiveCoverMap_continuous :
    Continuous (diagonalPrimitiveCoverMap C p ρ q hshift A hU hPDE) := by
  apply continuous_discreteCurve_of_local_germs
    (parallelFrameCoverCore C A (diagonalPrimitiveFrame q) hU hPDE)
  · exact (adjointPrimitiveCore C p ρ q hshift).continuous_proj
  · intro e i hi
    have he := discreteCurve_local_germ (adjointPrimitiveCore C p ρ q hshift)
      (fun z => z) continuous_id e i hi
    filter_upwards [he] with z hz
    rw [diagonalPrimitiveCoverMap_localTriv C p ρ q hshift A hU hPDE hρ,
      diagonalPrimitiveCoverMap_localTriv C p ρ q hshift A hU hPDE hρ, hz]

/-- Actual native path-lift uniqueness gives the exponential relation for the
whole lifted continuous path, with its precise initial coordinate. -/
theorem diagonalPrimitiveCoverMap_pathLift {a z : M} (γ : Path a z) (v : su2) :
    (fun t => diagonalPrimitiveCoverMap C p ρ q hshift A hU hPDE
      (discretePathLift (adjointPrimitiveCore C p ρ q hshift) γ v t)) =
    discretePathLift (parallelFrameCoverCore C A (diagonalPrimitiveFrame q) hU hPDE) γ
      (Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection v)) := by
  apply discretePathLift_unique (parallelFrameCoverCore C A (diagonalPrimitiveFrame q) hU hPDE) γ
  · exact (diagonalPrimitiveCoverMap_continuous C p ρ q hshift A hU hPDE hρ).comp
      (discretePathLift (adjointPrimitiveCore C p ρ q hshift) γ v).continuous
  · intro t
    exact discretePathLift_projection (adjointPrimitiveCore C p ρ q hshift) γ v t
  · rw [discretePathLift_zero]
    rfl

/-- Full SU2 exponential monodromy, on all actual continuous path classes. -/
theorem diagonalPrimitiveCoverMap_monodromy {a z : M}
    (γ : Path.Homotopic.Quotient a z) (v : su2) :
    Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection
      (primitiveMonodromy C p ρ q hshift γ v)) =
    discreteMonodromyValue (parallelFrameCoverCore C A (diagonalPrimitiveFrame q) hU hPDE) γ
      (Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection v)) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [primitiveMonodromy, discreteMonodromyValue_path, discreteMonodromyValue_path]
  exact congrArg (discreteBundleValue (parallelFrameCoverCore C A (diagonalPrimitiveFrame q) hU hPDE))
    (congrFun (diagonalPrimitiveCoverMap_pathLift C p ρ q hshift A hU hPDE hρ γ v) 1)

end KnotHolonomy.Dots.Development.FlatCorrespondence
