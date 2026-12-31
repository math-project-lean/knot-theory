import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFlatComplex

/-!
# The actual native smooth linear complex for the constructed flat bundle

The maps use the unchanged Mathlib smooth-section carriers. The proved native
square-zero theorem supplies the exact range/kernel boundary for degree-one
cohomology without introducing a replacement quotient or obstruction object.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- The two genuine native real-linear maps compose to zero for the actually
constructed constant-transition connection on its actual associated bundle. -/
theorem coreChartConnection_smoothD1_comp_smoothD0
    (hZ : ∀ (i j : ι) (p : M), p ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ q in 𝓝 p, Z.coordChange i j q = Z.coordChange i j p) :
    (nativeSmoothD1 (coreChartConnection I Z)).comp
      (nativeSmoothD0 (coreChartConnection I Z) (coreChartConnection_contMDiff I Z hZ)) = 0 := by
  apply LinearMap.ext
  intro σ
  exact coreChartConnection_exteriorSquare_eq_zero I Z hZ σ σ.contMDiff

/-- Exact native smooth one-forms are genuinely native closed, as an actual
submodule inclusion on the existing smooth Hom(TM,V) section carrier. -/
theorem coreChartConnection_smooth_range_le_ker
    (hZ : ∀ (i j : ι) (p : M), p ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ q in 𝓝 p, Z.coordChange i j q = Z.coordChange i j p) :
    LinearMap.range (nativeSmoothD0 (coreChartConnection I Z)
      (coreChartConnection_contMDiff I Z hZ)) ≤ LinearMap.ker (nativeSmoothD1 (coreChartConnection I Z)) := by
  rintro α ⟨σ, rfl⟩
  change nativeSmoothD1 (coreChartConnection I Z)
    (nativeSmoothD0 (coreChartConnection I Z) (coreChartConnection_contMDiff I Z hZ) σ) = 0
  have h := congrArg (fun f => f σ) (coreChartConnection_smoothD1_comp_smoothD0 I Z hZ)
  exact h

end KnotHolonomy.Dots.Development.GaugeGeometry
