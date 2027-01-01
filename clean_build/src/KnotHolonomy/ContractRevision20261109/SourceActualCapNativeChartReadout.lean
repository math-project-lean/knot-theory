import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeHalfMetric
import KnotHolonomy.ContractRevision20261109.SourceCapFilledTubeDiffeomorph

/-! Actual half-collar coordinates on the SAME positive native cap chart.
Both the original surface point and the native normal vector are retained.
The derivative is an injection on the intrinsic collar and the projection
is the literal projection of the previously constructed filled chart. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeChartReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryNormal SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization SourceActualCapNativeBoundaryGerm
open SourceActualCapNativeBoundaryProjection
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapBranchedCarrier
open SourceActualCapLocalNativeTube

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capNativeCollarChart (a : CapSurface x × NormalE2) : CollarNormalSource x d :=
  (capIntrinsicCollarInverse x d a.1,a.2)

theorem capNativeCollarChart_smooth :
    ContMDiffOn NativeCapProductModel CollarNormalModel ∞ (capNativeCollarChart x d)
      (capIntrinsicCollarRegion x d ×ˢ univ) :=
  ((capIntrinsicCollarInverse_smooth x d).comp contMDiff_fst.contMDiffOn
    (fun _ h => h.1)).prodMk contMDiff_snd.contMDiffOn

theorem capNativeCollarChart_smoothAt (a : CapSurface x × NormalE2)
    (ha : a.1 ∈ capIntrinsicCollarRegion x d) :
    ContMDiffAt NativeCapProductModel CollarNormalModel ∞ (capNativeCollarChart x d) a :=
  (capNativeCollarChart_smooth x d a ⟨ha,mem_univ _⟩).contMDiffAt
    (((capIntrinsicCollarRegion_isOpen x d).prod isOpen_univ).mem_nhds ⟨ha,mem_univ _⟩)

theorem capIntrinsicCollarInverse_derivative_bijective (p : CapSurface x)
    (hp : p ∈ capIntrinsicCollarRegion x d) :
    Bijective (mfderiv boundaryModel CapCollarModel (capIntrinsicCollarInverse x d) p) := by
  let e := (capIntrinsicCollar x d).symm.toOpenPartialHomeomorph
  have he : e.MDifferentiable boundaryModel CapCollarModel :=
    ⟨(capIntrinsicCollar x d).contMDiffOn_invFun.mdifferentiableOn (by simp),
      (capIntrinsicCollar x d).contMDiffOn_toFun.mdifferentiableOn (by simp)⟩
  exact he.mfderiv_bijective hp

theorem capNativeCollarChart_derivative_injective (a : CapSurface x × NormalE2)
    (ha : a.1 ∈ capIntrinsicCollarRegion x d) :
    Injective (mfderiv NativeCapProductModel CollarNormalModel (capNativeCollarChart x d) a) := by
  have hp : MDifferentiableAt boundaryModel CapCollarModel (capIntrinsicCollarInverse x d) a.1 :=
    ((capIntrinsicCollarInverse_smooth x d a.1 ha).contMDiffAt
      ((capIntrinsicCollarRegion_isOpen x d).mem_nhds ha)).mdifferentiableAt (by simp)
  change Injective (mfderiv NativeCapProductModel CollarNormalModel
    (Prod.map (capIntrinsicCollarInverse x d) (id : NormalE2 → NormalE2)) a)
  rw [mfderiv_prodMap hp mdifferentiableAt_id,mfderiv_id]
  intro u v huv
  change (mfderiv boundaryModel CapCollarModel (capIntrinsicCollarInverse x d) a.1 u.1,u.2) =
    (mfderiv boundaryModel CapCollarModel (capIntrinsicCollarInverse x d) a.1 v.1,v.2) at huv
  rcases Prod.mk.inj huv with ⟨hfirst,hsecond⟩
  exact Prod.ext ((capIntrinsicCollarInverse_derivative_bijective x d a.1 ha).1 hfirst) hsecond

theorem capNativeCollarChart_base (a : CapSurface x × NormalE2)
    (ha : a.1 ∈ capIntrinsicCollarRegion x d) :
    capCollarParameter x d (capNativeCollarChart x d a).1 = a.1 :=
  capIntrinsicCollarInverse_right x d a.1 ha

theorem capNativeCollarChart_depth (a : CapSurface x × NormalE2)
    (ha : a.1 ∈ capIntrinsicCollarRegion x d) :
    (capNativeCollarChart x d a).1.2.val < capCollarWidth x d :=
  (capIntrinsicCollar x d).map_target ha

/-- The actual full-chart projection, including the axis, reads the
same collar base and the unchanged native normal coordinate. -/
theorem capFilledChart_collar_projection (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) (ha : a.1.val ∈ capIntrinsicCollarRegion x d) :
    (capBranchedProjection x d n (capFullChartMap x d n p a)).val =
      capPositiveNativeProjection x d n (capIntrinsicCollarInverse x d a.1.val) a.2.val :=
  capFilledChart_boundary_projection x d n p a _
    (capIntrinsicCollarInverse_right x d a.1.val ha).symm

#print axioms capNativeCollarChart_derivative_injective
#print axioms capFilledChart_collar_projection
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeChartReadout
