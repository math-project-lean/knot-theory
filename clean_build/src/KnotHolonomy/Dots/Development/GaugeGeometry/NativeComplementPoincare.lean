import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFlatCoordinates
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPrimitive

/-!
# Actual complement local primitives from native covariant closedness

The input closedness is the actual native exterior derivative on the already
constructed associated adjoint bundle. The real chart-ball and segment primitive
are the existing ones; the coordinate symmetry obligation is derived here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set NormedSpace FiberBundle Filter ChartedSpace
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.GaugeGeometry

/-- The existing restricted chart-ball parametrization retains the literal
inverse of the actual centered chart as a function. -/
theorem complementFlatChart_inverse_eq_extChart (K : Representative) (i : Complement K) :
    ((complementFlatChart K i).symm : ComplementCoordinates → Complement K) =
      (extChartAt (𝓡 3) i).symm := rfl

/-- Its actual convex target lies in the genuine full chart target. -/
theorem complementFlatChart_target_subset_extChart (K : Representative) (i : Complement K) :
    (complementFlatChart K i).target ⊆ (extChartAt (𝓡 3) i).target := by
  intro x hx
  change x ∈ (chartBallParametrization (E := ComplementCoordinates) i).source at hx
  rw [chartBallParametrization_source] at hx
  rw [extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
  exact chartBall_subset_target i hx

variable (K : Representative) (b : Complement K)
  (paths : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)
local instance : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- Native closedness of an actual associated-bundle form implies the exact
coordinate symmetry required by the existing actual chart-ball primitive. -/
theorem complementCoordinateForm_symmetric_of_native_closed (i : Complement K)
    (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b paths ρ).Fiber x)
    (hB : MDifferentiable (𝓡 3).tangent ((𝓡 3).prod 𝓘(ℝ, su2))
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        (⟨z.proj, B z.proj z.2⟩ : (complementAdjointBundleCore K b paths ρ).TotalSpace)))
    (hC : DifferentiableOn ℝ
      (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b paths ρ) i B
        (complementFlatChart K i).symm) (complementFlatChart K i).target)
    (hclosed : ∀ p ∈ (complementFlatChart K i).source,
      nativeCovariantExteriorDerivative (complementAdjointConnection K b paths ρ) B hB p = 0)
    {x : ComplementCoordinates} (hx : x ∈ (complementFlatChart K i).target) (u w : ComplementCoordinates) :
    fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b paths ρ) i B
      (complementFlatChart K i).symm) x u w =
    fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b paths ρ) i B
      (complementFlatChart K i).symm) x w u := by
  have hp := (complementFlatChart K i).map_target hx
  have hi : (extChartAt (𝓡 3) i).symm x ∈ (complementAdjointBundleCore K b paths ρ).baseSet i := by
    exact hp
  have hd := (hC x hx).differentiableAt ((complementFlatChart K i).open_target.mem_nhds hx)
  exact coordinateBundleForm_symmetric_of_native_closed (𝓡 3)
    (complementAdjointBundleCore K b paths ρ)
    (fun j k _ hjk => adjointTransition_eventually_eq _ paths ρ j k hjk)
    i i B hB (complementFlatChart_target_subset_extChart K i hx) hi hd (hclosed _ hp) u w

/-- The previously constructed actual segment primitive solves the native
connection equation from native covariant closedness itself. -/
theorem complementPrimitiveSection_of_native_closed (i : Complement K)
    (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b paths ρ).Fiber x)
    (hB : MDifferentiable (𝓡 3).tangent ((𝓡 3).prod 𝓘(ℝ, su2))
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        (⟨z.proj, B z.proj z.2⟩ : (complementAdjointBundleCore K b paths ρ).TotalSpace)))
    (hC : DifferentiableOn ℝ
      (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b paths ρ) i B
        (complementFlatChart K i).symm) (complementFlatChart K i).target)
    (hclosed : ∀ p ∈ (complementFlatChart K i).source,
      nativeCovariantExteriorDerivative (complementAdjointConnection K b paths ρ) B hB p = 0)
    {p : Complement K} (hp : p ∈ (complementFlatChart K i).source) :
    complementAdjointConnection K b paths ρ (complementPrimitiveSection K b paths ρ i B) p = B p :=
  complementPrimitiveSection_covariantDerivative K b paths ρ i B hC
    (fun _ hx u w => complementCoordinateForm_symmetric_of_native_closed K b paths ρ i B hB hC hclosed hx u w) hp

/-- Smooth actual chart coefficients give a smooth actual local primitive
when native covariant closedness holds on the real chart-ball domain. -/
theorem complementPrimitiveSection_contMDiffAt_of_native_closed (i : Complement K)
    (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b paths ρ).Fiber x)
    (hB : MDifferentiable (𝓡 3).tangent ((𝓡 3).prod 𝓘(ℝ, su2))
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        (⟨z.proj, B z.proj z.2⟩ : (complementAdjointBundleCore K b paths ρ).TotalSpace)))
    (hC : ContDiffOn ℝ ∞
      (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b paths ρ) i B
        (complementFlatChart K i).symm) (complementFlatChart K i).target)
    (hclosed : ∀ p ∈ (complementFlatChart K i).source,
      nativeCovariantExteriorDerivative (complementAdjointConnection K b paths ρ) B hB p = 0)
    {p : Complement K} (hp : p ∈ (complementFlatChart K i).source) :
    ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, su2)) ∞
      (fun q => (⟨q, complementPrimitiveSection K b paths ρ i B q⟩ :
        (complementAdjointBundleCore K b paths ρ).TotalSpace)) p :=
  complementPrimitiveSection_contMDiffAt K b paths ρ i B hC
    (fun _ hx u w => complementCoordinateForm_symmetric_of_native_closed K b paths ρ i B hB
      (hC.differentiableOn (by simp)) hclosed hx u w) hp

end KnotHolonomy.Dots.Development.GaugeGeometry
