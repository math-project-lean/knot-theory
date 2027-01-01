import KnotHolonomy.ContractRevision20261109.SourceCapMetricPhysicalReadback
import KnotHolonomy.ContractRevision20261109.SourceCapPuncturedSphereMetric

/-! Every actual locally generated full metric restricts to the same
chart-independent punctured metric. The comparison retains the actual
subtype differentials and hence the genuine tensor transformation law. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapMetricPuncturedCompatibility
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.Development.ReferenceConnection
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapIntrinsicCollar SourceActualCapFilledMetricCoordinates SourceActualCapFilledNativeMetric
open SourceActualCapFilledPhysicalMetric SourceActualCapFilledBoundaryMetric
open SourceActualCapMatchedBoundaryMetric SourceActualCapBoundaryAxisMetric SourceSphereBoundaryDifferential
open SourceCapBoundaryRootData SourceCapMetricWindow SourceCapMetricPhysicalReadback
open SourceCapBranchedCarrier SourceCapFilledTubeDiffeomorph
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapPuncturedSpherePhysical SourceCapPuncturedSphereMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capMetricWindowToTube (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capMetricPhysicalWindow x d n hn p R) : capFilledSmoothTubeImage x d n hn p := y.val.val

theorem capMetricWindowToTube_smooth (p : CapSurface x) (R : CapMetricRootData x d n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (capMetricWindowToTube x d n hn p R) := by
  letI := capFilledChartedSpace x d n hn
  exact (contMDiff_subtype_val (U := capFilledPhysicalOpen x d n hn p R.root)).comp
    (contMDiff_subtype_val (U := capMetricPhysicalWindow x d n hn p R))

theorem capMetricWindowToTube_derivative (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capMetricPhysicalWindow x d n hn p R) :
    letI := capFilledChartedSpace x d n hn
    ∀ u : TangentSpace (𝓡∂ 4) y,
    mfderiv (𝓡∂ 4) (𝓡∂ 4) (capMetricWindowToTube x d n hn p R) y u =
      mfderiv (𝓡∂ 4) (𝓡∂ 4)
        (Subtype.val : capFilledPhysicalOpen x d n hn p R.root → capFilledSmoothTubeImage x d n hn p) y.val
        (mfderiv (𝓡∂ 4) (𝓡∂ 4)
          (Subtype.val : capMetricPhysicalWindow x d n hn p R → capFilledPhysicalOpen x d n hn p R.root) y u) := by
  letI := capFilledChartedSpace x d n hn
  intro u
  exact congrArg (fun L => L u) (mfderiv_comp y
    ((contMDiff_subtype_val (n := ∞) y.val).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp)))

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions)

include hS in
theorem capMetricWindow_punctured_pullback (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capMetricPhysicalWindow x d n hn p R) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    capPuncturedSphereTensor x d n hn S (capMetricWindowToSphere x d n hn p R y)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capMetricWindowToSphere x d n hn p R) y u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capMetricWindowToSphere x d n hn p R) y v) =
    capFilledNativeTensor x d n hn p R.root (capMetricWindowToTube x d n hn p R y)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capMetricWindowToTube x d n hn p R) y u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capMetricWindowToTube x d n hn p R) y v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u v
  rw [capPuncturedSphereTensor_apply,capMetricWindow_physical_derivative,
    capMetricWindow_physical_derivative,capMetricWindow_physical_eq]
  have hr : ‖(R.root (capFilledCollarCoordinates x d n hn p y.val.val)).2‖ ≤ innerRadius d.representative := by
    rw [capRootMetricWindow_norm x d n hn p R y.val.val y.property]
    exact y.property.2.le.trans (capMatchedMetricRadius_le_inner x d)
  rw [capMetricWindowToTube_derivative,capMetricWindowToTube_derivative]
  exact capFilledPhysical_metric x d n hn S hS p R.root y.val hr _ _

theorem capActualBoundaryRoot_window_contains (k : Circle) :
    capBoundaryAxisPoint x d n hn k ∈ capRootMetricWindow x d n hn
      (capBoundaryAxisBase x d k) (capActualBoundaryRoot x d n hn k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [capBoundaryAxisPoint_positive_coordinates]
    exact (capIntrinsicCollar x d).map_source (capCollarWidth_pos x d)
  · change (capFilledCollarCoordinates x d n hn (capBoundaryAxisBase x d k)
      (capBoundaryAxisPoint x d n hn k)).1 ∈ (capActualBoundaryRoot x d n hn k).baseSet
    rw [capBoundaryAxisPoint_collar_coordinates]
    exact capActualBoundaryRoot_contains x d n hn k
  · change ‖(capFilledCollarCoordinates x d n hn (capBoundaryAxisBase x d k)
      (capBoundaryAxisPoint x d n hn k)).2‖ < capMatchedMetricRadius x d
    rw [capBoundaryAxisPoint_collar_coordinates]
    simpa only [norm_zero] using capMatchedMetricRadius_pos x d

/-- The actual SOURCE construction supplies the coupled root and full
metric at every original boundary-axis point; punctured agreement is the
preceding universal theorem applied to that literal same root. -/
theorem actualCapBoundaryRoot_metric (k : Circle) :
    capBoundaryAxisPoint x d n hn k ∈ capRootMetricWindow x d n hn
      (capBoundaryAxisBase x d k) (capActualBoundaryRoot x d n hn k) ∧
    CapFilledNativeMetricOn x d n hn (capBoundaryAxisBase x d k)
      (capActualBoundaryRoot x d n hn k).root
      (capRootMetricWindow x d n hn (capBoundaryAxisBase x d k) (capActualBoundaryRoot x d n hn k)) :=
  ⟨capActualBoundaryRoot_window_contains x d n hn k,
    capRootMetricWindow_metric x d n hn (capBoundaryAxisBase x d k) (capActualBoundaryRoot x d n hn k)⟩

#print axioms capMetricWindow_punctured_pullback
#print axioms actualCapBoundaryRoot_metric
end KnotHolonomy.ContractRevision20261109.SourceCapMetricPuncturedCompatibility
