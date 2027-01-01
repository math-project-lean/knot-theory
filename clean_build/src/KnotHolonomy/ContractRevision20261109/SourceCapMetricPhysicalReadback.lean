import KnotHolonomy.ContractRevision20261109.SourceCapMetricWindow

/-! The physical map on each actual generated metric window equals the
single sphere-collar physical map. This is literal equality of maps, not
an identification of unrelated existential choices. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapMetricPhysicalReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapFilledMetricCoordinates SourceActualCapFilledNativeMetric SourceActualCapFilledPhysicalMetric
open SourceActualCapRootPhysicalMetric SourceActualCapHalfPhysicalMetric SourceActualCapHalfProductMetric
open SourceActualCapBoundaryTube SourceActualCapSphereCoordinates SourceActualCapSphereCollar
open SourceCapBoundaryRootData SourceCapMetricWindow SourceCapBranchedCarrier
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapPuncturedSpherePhysical

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capMetricPhysicalWindow (p : CapSurface x) (R : CapMetricRootData x d n) :
    TopologicalSpace.Opens (capFilledPhysicalOpen x d n hn p R.root) :=
  ⟨{y | y.val ∈ capRootMetricWindow x d n hn p R},
    (capRootMetricWindow_open x d n hn p R).preimage continuous_subtype_val⟩

def capMetricWindowToSphere (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capMetricPhysicalWindow x d n hn p R) : capPuncturedSphereOpen x d n :=
  ⟨y.val.val.val,capRootMetricWindow_mem_global x d n hn p R y.val y.property⟩

theorem capMetricWindowToSphere_smooth (p : CapSurface x) (R : CapMetricRootData x d n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (capMetricWindowToSphere x d n hn p R) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply (ContMDiff.subtypeVal_comp_iff (capPuncturedSphereOpen x d n) _).mp
  exact (contMDiff_subtype_val (U := capFilledSmoothTubeImage x d n hn p)).comp
    ((contMDiff_subtype_val (U := capFilledPhysicalOpen x d n hn p R.root)).comp
      (contMDiff_subtype_val (U := capMetricPhysicalWindow x d n hn p R)))

theorem capMetricWindowToSphere_coordinates (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capMetricPhysicalWindow x d n hn p R) :
    capPuncturedSphereCoordinates x d n (capMetricWindowToSphere x d n hn p R y) =
      (tubeMap d.representative
        ((capFilledCollarCoordinates x d n hn p y.val.val).1.1,
          coverMap n (R.root (capFilledCollarCoordinates x d n hn p y.val.val)).2),
        (capFilledCollarCoordinates x d n hn p y.val.val).1.2.val) := by
  change (capSphereCollar x d).symm (capBranchedProjection x d n y.val.val.val).val = _
  rw [capRootMetricWindow_projection x d n hn p R y.val.val y.property]
  exact (capSphereCollar x d).left_inv
    (capRootMetricWindow_boundaryTube_source x d n hn p R y.val.val y.property).2

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

theorem capMetricWindow_physical_eq (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capMetricPhysicalWindow x d n hn p R) :
    capPuncturedSpherePhysical x d n S (capMetricWindowToSphere x d n hn p R y) =
      capFilledPhysical x d n hn S p R.root y.val := by
  let q := capFilledCollarCoordinates x d n hn p y.val.val
  have hb : (R.root q).1 = q.1 := R.base_eq q.1 y.property.1.2 q.2
  apply congrArg (nativeProductEndPoint S.completion true)
  apply Prod.ext
  · apply Subtype.ext
    change (capPuncturedSphereCoordinates x d n (capMetricWindowToSphere x d n hn p R y)).1 =
      tubeMap d.representative ((R.root q).1.1,coverMap n (R.root q).2)
    rw [capMetricWindowToSphere_coordinates,hb]
  · apply Subtype.ext
    change 2+(capPuncturedSphereCoordinates x d n (capMetricWindowToSphere x d n hn p R y)).2 =
      2+(R.root q).1.2.val
    rw [capMetricWindowToSphere_coordinates,hb]

theorem capMetricWindow_physical_function (p : CapSurface x) (R : CapMetricRootData x d n) :
    capPuncturedSpherePhysical x d n S ∘ capMetricWindowToSphere x d n hn p R =
      capFilledPhysical x d n hn S p R.root ∘
        (Subtype.val : capMetricPhysicalWindow x d n hn p R → capFilledPhysicalOpen x d n hn p R.root) :=
  funext (capMetricWindow_physical_eq x d n hn S p R)

theorem capMetricWindow_physical_derivative (p : CapSurface x) (R : CapMetricRootData x d n)
    (y : capMetricPhysicalWindow x d n hn p R) :
    letI := capFilledChartedSpace x d n hn
    ∀ u : TangentSpace (𝓡∂ 4) y,
    mfderiv (𝓡∂ 4) (𝓡 4) (capPuncturedSpherePhysical x d n S)
      (capMetricWindowToSphere x d n hn p R y)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capMetricWindowToSphere x d n hn p R) y u) =
    mfderiv (𝓡∂ 4) (𝓡 4) (capFilledPhysical x d n hn S p R.root) y.val
      (mfderiv (𝓡∂ 4) (𝓡∂ 4)
        (Subtype.val : capMetricPhysicalWindow x d n hn p R → capFilledPhysicalOpen x d n hn p R.root) y u) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u
  have h := congrArg (fun f => mfderiv (𝓡∂ 4) (𝓡 4) f y u)
    (capMetricWindow_physical_function x d n hn S p R)
  rw [mfderiv_comp y
      ((capPuncturedSpherePhysical_smooth x d n hn S _).mdifferentiableAt (by simp))
      ((capMetricWindowToSphere_smooth x d n hn p R y).mdifferentiableAt (by simp)),
    mfderiv_comp y
      ((capFilledPhysical_smooth x d n hn S p R.root y.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp))] at h
  exact h

#print axioms capMetricWindow_physical_eq
#print axioms capMetricWindow_physical_derivative
end KnotHolonomy.ContractRevision20261109.SourceCapMetricPhysicalReadback
