import KnotHolonomy.ContractRevision20261109.SourceActualCapRootPhysicalMetric
import KnotHolonomy.ContractRevision20261109.SourceActualCapFilledNativeMetric

/-! The actual filled-chart metric is the SAME original S metric pullback
on the actual punctured collar. The cone integer is the original nu of S,
and every map is between its literal original carrier and the SAME filled
cap carrier. The genuine open-subtype derivatives remain explicit. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapFilledPhysicalMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization SourceActualCapNativeRootMetric
open SourceActualCapRootPhysicalMetric SourceActualCapFilledMetricCoordinates SourceActualCapFilledNativeMetric
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledTubeDiffeomorph

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (nu : ℕ) (hnu : 0 < nu)

def capFilledPhysicalRegion (p : CapSurface x) (e : NativeCollarRoot x d) :
    Set (capFilledSmoothTubeImage x d nu hnu p) :=
  {y | (capFilledPositiveCoordinates x d nu hnu p y).1 ∈ capIntrinsicCollarRegion x d ∧
    capFilledCollarCoordinates x d nu hnu p y ∈ capRootPhysicalOpen x d e}

theorem capFilledPhysicalRegion_isOpen (p : CapSurface x) (e : NativeCollarRoot x d) :
    IsOpen (capFilledPhysicalRegion x d nu hnu p e) := by
  letI := capFilledChartedSpace x d nu hnu
  letI := capFilledIsManifold x d nu hnu
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hb : {z : capFilledSmoothTubeImage x d nu hnu p |
      (capFilledPositiveCoordinates x d nu hnu p z).1 ∈ capIntrinsicCollarRegion x d} ∈ 𝓝 y :=
    ((capFilledPositiveCoordinates_smooth x d nu hnu p).fst.continuous.continuousAt).preimage_mem_nhds
      ((capIntrinsicCollarRegion_isOpen x d).mem_nhds hy.1)
  have he : {z : capFilledSmoothTubeImage x d nu hnu p |
      capFilledCollarCoordinates x d nu hnu p z ∈ capRootPhysicalOpen x d e} ∈ 𝓝 y :=
    (capFilledCollarCoordinates_smoothAt x d nu hnu p y hy.1).continuousAt.preimage_mem_nhds
      ((capRootPhysicalOpen x d e).isOpen.mem_nhds hy.2)
  exact inter_mem hb he

def capFilledPhysicalOpen (p : CapSurface x) (e : NativeCollarRoot x d) :
    TopologicalSpace.Opens (capFilledSmoothTubeImage x d nu hnu p) :=
  ⟨capFilledPhysicalRegion x d nu hnu p e,capFilledPhysicalRegion_isOpen x d nu hnu p e⟩

def capFilledToRoot (p : CapSurface x) (e : NativeCollarRoot x d)
    (y : capFilledPhysicalOpen x d nu hnu p e) : capRootPhysicalOpen x d e :=
  ⟨capFilledCollarCoordinates x d nu hnu p y.val,y.property.2⟩

theorem capFilledToRoot_smooth (p : CapSurface x) (e : NativeCollarRoot x d) :
    letI := capFilledChartedSpace x d nu hnu
    ContMDiff (𝓡∂ 4) CollarNormalModel ∞ (capFilledToRoot x d nu hnu p e) := by
  letI := capFilledChartedSpace x d nu hnu
  letI := capFilledIsManifold x d nu hnu
  apply (ContMDiff.subtypeVal_comp_iff (capRootPhysicalOpen x d e) _).mp
  intro y
  exact (capFilledCollarCoordinates_smoothAt x d nu hnu p y.val y.property.1).comp y
    (contMDiff_subtype_val (n := ∞) y)

theorem capFilledToRoot_readout_derivative (p : CapSurface x) (e : NativeCollarRoot x d)
    (y : capFilledPhysicalOpen x d nu hnu p e) :
    letI := capFilledChartedSpace x d nu hnu
    ∀ u : TangentSpace (𝓡∂ 4) y,
    mfderiv CollarNormalModel CollarNormalModel
      (Subtype.val : capRootPhysicalOpen x d e → CollarNormalSource x d) (capFilledToRoot x d nu hnu p e y)
      (mfderiv (𝓡∂ 4) CollarNormalModel (capFilledToRoot x d nu hnu p e) y u) =
      mfderiv (𝓡∂ 4) CollarNormalModel (capFilledCollarCoordinates x d nu hnu p) y.val
        (mfderiv (𝓡∂ 4) (𝓡∂ 4)
          (Subtype.val : capFilledPhysicalOpen x d nu hnu p e → capFilledSmoothTubeImage x d nu hnu p) y u) := by
  letI := capFilledChartedSpace x d nu hnu
  letI := capFilledIsManifold x d nu hnu
  intro u
  have he : (Subtype.val : capRootPhysicalOpen x d e → CollarNormalSource x d) ∘
      capFilledToRoot x d nu hnu p e = capFilledCollarCoordinates x d nu hnu p ∘
        (Subtype.val : capFilledPhysicalOpen x d nu hnu p e → capFilledSmoothTubeImage x d nu hnu p) := rfl
  have h := congrArg (fun f : capFilledPhysicalOpen x d nu hnu p e → CollarNormalSource x d =>
    mfderiv (𝓡∂ 4) CollarNormalModel f y u) he
  rw [mfderiv_comp y
      ((contMDiff_subtype_val (n := ∞) (capFilledToRoot x d nu hnu p e y)).mdifferentiableAt (by simp))
      ((capFilledToRoot_smooth x d nu hnu p e y).mdifferentiableAt (by simp)),
    mfderiv_comp y
      ((capFilledCollarCoordinates_smoothAt x d nu hnu p y.val y.property.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp))] at h
  exact h

variable {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega) (hS : S.GeometryConditions)

def capFilledPhysical (p : CapSurface x) (e : NativeCollarRoot x d)
    (y : capFilledPhysicalOpen x d nu hnu p e) : ASDGeometry.Complement S.completion :=
  capRootPhysical x d S e (capFilledToRoot x d nu hnu p e y)

theorem capFilledPhysical_smooth (p : CapSurface x) (e : NativeCollarRoot x d) :
    letI := capFilledChartedSpace x d nu hnu
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (capFilledPhysical x d nu hnu S p e) := by
  letI := capFilledChartedSpace x d nu hnu
  letI := capFilledIsManifold x d nu hnu
  exact (capRootPhysical_smooth x d S e).comp (capFilledToRoot_smooth x d nu hnu p e)

theorem capFilledPhysical_derivative (p : CapSurface x) (e : NativeCollarRoot x d)
    (y : capFilledPhysicalOpen x d nu hnu p e) :
    letI := capFilledChartedSpace x d nu hnu
    ∀ u : TangentSpace (𝓡∂ 4) y,
    mfderiv (𝓡∂ 4) (𝓡 4) (capFilledPhysical x d nu hnu S p e) y u =
      mfderiv CollarNormalModel (𝓡 4) (capRootPhysical x d S e) (capFilledToRoot x d nu hnu p e y)
        (mfderiv (𝓡∂ 4) CollarNormalModel (capFilledToRoot x d nu hnu p e) y u) := by
  letI := capFilledChartedSpace x d nu hnu
  letI := capFilledIsManifold x d nu hnu
  intro u
  have h := mfderiv_comp y ((capRootPhysical_smooth x d S e _).mdifferentiableAt (by simp))
    ((capFilledToRoot_smooth x d nu hnu p e y).mdifferentiableAt (by simp))
  exact congrArg (fun L => L u) h

include hS in
theorem capFilledPhysical_metric (p : CapSurface x) (e : NativeCollarRoot x d)
    (y : capFilledPhysicalOpen x d nu hnu p e)
    (hy : ‖(e (capFilledCollarCoordinates x d nu hnu p y.val)).2‖ ≤ innerRadius d.representative) :
    letI := capFilledChartedSpace x d nu hnu
    ∀ u v : TangentSpace (𝓡∂ 4) y,
    S.metricData.metric.tensor (capFilledPhysical x d nu hnu S p e y)
      (mfderiv (𝓡∂ 4) (𝓡 4) (capFilledPhysical x d nu hnu S p e) y u)
      (mfderiv (𝓡∂ 4) (𝓡 4) (capFilledPhysical x d nu hnu S p e) y v) =
      capFilledNativeTensor x d nu hnu p e y.val
        (mfderiv (𝓡∂ 4) (𝓡∂ 4)
          (Subtype.val : capFilledPhysicalOpen x d nu hnu p e → capFilledSmoothTubeImage x d nu hnu p) y u)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4)
          (Subtype.val : capFilledPhysicalOpen x d nu hnu p e → capFilledSmoothTubeImage x d nu hnu p) y v) := by
  letI := capFilledChartedSpace x d nu hnu
  letI := capFilledIsManifold x d nu hnu
  intro u v
  rw [capFilledPhysical_derivative,capFilledPhysical_derivative]
  have hm := capRootPhysical_metric x d S hS e (capFilledToRoot x d nu hnu p e y) hy
    (mfderiv (𝓡∂ 4) CollarNormalModel (capFilledToRoot x d nu hnu p e) y u)
    (mfderiv (𝓡∂ 4) CollarNormalModel (capFilledToRoot x d nu hnu p e) y v)
  refine hm.trans ?_
  rw [capFilledToRoot_readout_derivative,capFilledToRoot_readout_derivative]
  rfl

#print axioms capFilledPhysical_smooth
#print axioms capFilledPhysical_metric
end KnotHolonomy.ContractRevision20261109.SourceActualCapFilledPhysicalMetric
