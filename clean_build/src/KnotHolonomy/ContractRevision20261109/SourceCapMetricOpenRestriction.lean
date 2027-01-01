import KnotHolonomy.ContractRevision20261109.SourceCapAmbientMetricReadback
import KnotHolonomy.ContractRevision20261109.SourceMetricPullbackCalculus

/-! The actual maps from any open part of a metric window into its original
full chart and its punctured physical chart. Every map has the SAME ambient
value; the generic open set is instantiated by actual overlaps below. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapMetricOpenRestriction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapFilledMetricCoordinates SourceActualCapFilledNativeMetric SourceActualCapNativeRootMetric
open SourceActualCapFilledPhysicalMetric
open SourceCapBoundaryRootData SourceCapMetricWindow SourceCapMetricPhysicalReadback
open SourceCapMetricPuncturedCompatibility SourceCapPuncturedSpherePhysical
open SourceCapAmbientMetricCoordinates SourceCapAmbientNativeMetric SourceCapAmbientMetricReadback
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledTubeDiffeomorph
open SourceCapBranchedCarrier SourceMetricPullbackCalculus

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capOpenToMetricTube (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R)
    (y : U) : capFilledSmoothTubeImage x d n hn p :=
  capAmbientWindowToTube x d n hn p R ⟨y.val,hW y⟩

theorem capOpenToMetricTube_mem (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R) (y : U) :
    capOpenToMetricTube x d n hn p R U hW y ∈ capRootMetricWindow x d n hn p R :=
  capAmbientWindowToTube_mem x d n hn p R ⟨y.val,hW y⟩

theorem capOpenToMetricTube_smooth (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (capOpenToMetricTube x d n hn p R U hW) := by
  letI := capFilledChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff (capFilledSmoothTubeImage x d n hn p) _).mp
  exact contMDiff_subtype_val

def capOpenToMetricPhysical (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R)
    (hC : ∀ y : U, y.val ∈ range (capCoverInclusion x d n)) (y : U) :
    capMetricPhysicalWindow x d n hn p R := by
  let a := capOpenToMetricTube x d n hn p R U hW y
  have ha := capOpenToMetricTube_mem x d n hn p R U hW y
  have hp : a ∈ capFilledPhysicalRegion x d n hn p R.root :=
    (capRootMetricWindow_physical_iff x d n hn p R a ha).mpr
      ((capFilledCollarCoordinates_cover_iff x d n hn p a).mp (hC y))
  exact ⟨⟨a,hp⟩,ha⟩

theorem capOpenToMetricPhysical_smooth (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R)
    (hC : ∀ y : U, y.val ∈ range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (capOpenToMetricPhysical x d n hn p R U hW hC) := by
  letI := capFilledChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff (capMetricPhysicalWindow x d n hn p R) _).mp
  apply (ContMDiff.subtypeVal_comp_iff (capFilledPhysicalOpen x d n hn p R.root) _).mp
  exact capOpenToMetricTube_smooth x d n hn p R U hW

def capOpenToSphere (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R)
    (hC : ∀ y : U, y.val ∈ range (capCoverInclusion x d n)) :
    U → capPuncturedSphereOpen x d n :=
  capMetricWindowToSphere x d n hn p R ∘ capOpenToMetricPhysical x d n hn p R U hW hC

theorem capOpenToSphere_smooth (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R)
    (hC : ∀ y : U, y.val ∈ range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (capOpenToSphere x d n hn p R U hW hC) := by
  letI := capFilledChartedSpace x d n hn
  exact (capMetricWindowToSphere_smooth x d n hn p R).comp
    (capOpenToMetricPhysical_smooth x d n hn p R U hW hC)

theorem capOpenToSphere_val (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R)
    (hC : ∀ y : U, y.val ∈ range (capCoverInclusion x d n)) (y : U) :
    (capOpenToSphere x d n hn p R U hW hC y).val = y.val := rfl

theorem capAmbientNativeTensor_open_restrict (p : CapSurface x) (R : CapMetricRootData x d n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (hW : ∀ y : U, y.val ∈ capAmbientMetricWindow x d n hn p R) (y : U) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    capAmbientNativeTensor x d n hn p R y.val
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → CapFilledCarrier x d n) y u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → CapFilledCarrier x d n) y v) =
    capFilledNativeTensor x d n hn p R.root (capOpenToMetricTube x d n hn p R U hW y)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capOpenToMetricTube x d n hn p R U hW) y u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capOpenToMetricTube x d n hn p R U hW) y v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u v
  let a := capOpenToMetricTube x d n hn p R U hW y
  have ha := capOpenToMetricTube_mem x d n hn p R U hW y
  exact open_metric_square (𝓡∂ 4) CollarNormalModel U (capFilledSmoothTubeImage x d n hn p)
    (capAmbientCollarCoordinates x d n hn p) (capFilledCollarCoordinates x d n hn p)
    (fun z => (capAmbientCollarCoordinates_value x d n hn p z).symm)
    (capOpenToMetricTube x d n hn p R U hW) (fun _ => rfl)
    (capNativeRootTensor x d R.root) y
    ((capAmbientCollarCoordinates_smoothAt x d n hn p a ha.1.1).mdifferentiableAt (by simp))
    ((capFilledCollarCoordinates_smoothAt x d n hn p a ha.1.1).mdifferentiableAt (by simp))
    ((capOpenToMetricTube_smooth x d n hn p R U hW y).mdifferentiableAt (by simp)) u v

#print axioms capOpenToMetricPhysical_smooth
#print axioms capAmbientNativeTensor_open_restrict
end KnotHolonomy.ContractRevision20261109.SourceCapMetricOpenRestriction
