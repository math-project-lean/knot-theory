import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalPrimitiveSection
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementConnection

/-!
# Actual local adjoint primitives on the fixed knot complement

The actual chart-ball geometry supplies all chart/inverse/convexity assumptions.
A closed actual native adjoint-bundle one-form in those coordinates acquires a
constructed smooth local primitive with its actual native covariant derivative.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter ChartedSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (K : Representative)

/-- The actual forward convex-ball chart, inverse to the constructed parametrization. -/
def complementFlatChart (i : Complement K) : OpenPartialHomeomorph (Complement K) ComplementCoordinates :=
  (chartBallParametrization (E := ComplementCoordinates) i).symm

@[simp] theorem complementFlatChart_source (i : Complement K) :
    (complementFlatChart K i).source = (complementSimplyConnectedOpenCover K).baseSet i := rfl

/-- Smoothness comes from the actual existing complement atlas and restriction. -/
theorem complementFlatChart_contMDiffOn (i : Complement K) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ComplementCoordinates) ∞
      (complementFlatChart K i) (complementFlatChart K i).source := by
  change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (chartAt ComplementCoordinates i)
    (complementFlatChart K i).source
  exact (contMDiffOn_chart (I := 𝓡 3) (x := i)).mono (fun _ h => h.1)

theorem complementFlatChart_symm_contMDiffOn (i : Complement K) :
    ContMDiffOn 𝓘(ℝ, ComplementCoordinates) (𝓡 3) ∞
      (complementFlatChart K i).symm (complementFlatChart K i).target := by
  change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (chartAt ComplementCoordinates i).symm
    (complementFlatChart K i).target
  exact (contMDiffOn_chart_symm (I := 𝓡 3) (x := i)).mono (fun _ h => h.1)

/-- This is an actual convex ball in the fixed Euclidean complement coordinates. -/
theorem complementFlatChart_target_convex (i : Complement K) :
    Convex ℝ (complementFlatChart K i).target := by
  change Convex ℝ (chartBallParametrization (E := ComplementCoordinates) i).source
  rw [chartBallParametrization_source]
  exact convex_ball _ _

theorem complementFlatChart_center_mem (i : Complement K) :
    chartAt ComplementCoordinates i i ∈ (complementFlatChart K i).target := by
  change chartAt ComplementCoordinates i i ∈
    (chartBallParametrization (E := ComplementCoordinates) i).source
  rw [chartBallParametrization_source]
  exact Metric.mem_ball_self (chartBallRadius_pos i)

variable (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)

local instance : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- The actual segment-integral local primitive as a section of the actual
constructed adjoint bundle on Complement K. -/
def complementPrimitiveSection (i : Complement K)
    (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b p ρ).Fiber x) :
    (x : Complement K) → (complementAdjointBundleCore K b p ρ).Fiber x :=
  localPrimitiveSection (𝓡 3) (complementAdjointBundleCore K b p ρ) i
    (complementFlatChart K i) B (chartAt ComplementCoordinates i i)

/-- Local exactness for the actual complement's native adjoint connection.
Closedness is the literal symmetric derivative of the actual coordinate form. -/
theorem complementPrimitiveSection_covariantDerivative (i : Complement K)
    (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b p ρ).Fiber x)
    (hB : DifferentiableOn ℝ
      (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) (complementFlatChart K i).target)
    (hclosed : ∀ q ∈ (complementFlatChart K i).target, ∀ u v,
      fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) q u v =
      fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) q v u)
    {x : Complement K} (hx : x ∈ (complementFlatChart K i).source) :
    complementAdjointConnection K b p ρ (complementPrimitiveSection K b p ρ i B) x = B x :=
  localPrimitiveSection_covariantDerivative (𝓡 3) (complementAdjointBundleCore K b p ρ)
    (fun j k _ hjk => adjointTransition_eventually_eq _ p ρ j k hjk)
    i (complementFlatChart K i) (complementFlatChart_contMDiffOn K i)
    (complementFlatChart_symm_contMDiffOn K i) (fun _ hx => hx)
    (complementFlatChart_target_convex K i) B hB hclosed (complementFlatChart_center_mem K i) hx

/-- Smooth coefficients give an actual smooth native primitive section on the actual chart. -/
theorem complementPrimitiveSection_contMDiffAt (i : Complement K)
    (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b p ρ).Fiber x)
    (hB : ContDiffOn ℝ ∞
      (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) (complementFlatChart K i).target)
    (hclosed : ∀ q ∈ (complementFlatChart K i).target, ∀ u v,
      fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) q u v =
      fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) q v u)
    {x : Complement K} (hx : x ∈ (complementFlatChart K i).source) :
    ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, su2)) ∞
      (fun y => (⟨y, complementPrimitiveSection K b p ρ i B y⟩ :
        (complementAdjointBundleCore K b p ρ).TotalSpace)) x :=
  localPrimitiveSection_contMDiffAt (𝓡 3) (complementAdjointBundleCore K b p ρ)
    i (complementFlatChart K i) (complementFlatChart_contMDiffOn K i) (fun _ hx => hx)
    (complementFlatChart_target_convex K i) B hB hclosed (complementFlatChart_center_mem K i) hx

end KnotHolonomy.Dots.Development.FlatCorrespondence
