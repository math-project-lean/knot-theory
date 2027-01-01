import KnotHolonomy.ContractRevision20261109.SourceActualCapTangentDynamics

/-!
A genuine open normed coordinate window in which the whole unchanged cap
is exactly {normal=0, inward>=0}.  The half-plane restriction comes from
the actual source chart, not from an assumed ambient half-space atlas.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapHalfPlaneWindow
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapTangentDynamics

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev capChartCenter (p : CapSurface x) : Plane :=
  (capSurfaceChart x d p).extend boundaryModel p

theorem capChartCenter_normal_nonneg (p : CapSurface x) : 0≤capChartCenter x d p 0 := by
  have hr : capChartCenter x d p∈range boundaryModel :=
    mem_range_self (capSurfaceChart x d p p)
  simpa only [range_modelWithCornersEuclideanHalfSpace,mem_ofPred_eq] using hr

theorem capChartCenter_boundary (p : CapSurface x) (hp : boundaryModel.IsBoundaryPoint p) :
    capChartCenter x d p 0=0 :=
  (maximalChart_boundary_iff _ (capSurfaceChart_maximal x d p)
    (capSurfaceChart_source x d p)).mp hp

theorem exists_actualCapHalfPlaneWindow (p : CapSurface x) :
    ∃ U : Set (Plane × ℂ), IsOpen U ∧ (capChartCenter x d p,0)∈U ∧
      U⊆(capAmbientChart x d p).target ∧
      MapsTo (capAmbientChart x d p).symm U (capChartWindow x d p) ∧
      (∀ z∈U, (capAmbientChart x d p).symm z∈sourceCapDivisor x d ↔
        z.2=0 ∧ 0≤z.1 0) ∧
      (∀ u : Plane, (u,0)∈U → 0≤u 0 → (capChartField x d p (u,0)).2=0) := by
  let e := capSurfaceChart x d p
  let C := capAmbientChart x d p
  have hp := capSurfaceChart_source x d p
  have hg : (e.extend boundaryModel).target =ᶠ[𝓝 (capChartCenter x d p)] range boundaryModel :=
    e.extend_target_eventuallyEqSet (I := boundaryModel) hp
  obtain ⟨W,hW,hWo,hpW⟩ := mem_nhds_iff.mp hg
  have hhalf : ∀ u∈W, u∈(e.extend boundaryModel).target ↔ 0≤u 0 := by
    intro u hu
    apply Iff.of_eq
    simpa only [range_modelWithCornersEuclideanHalfSpace,mem_ofPred_eq] using hW hu
  let V : Set (Plane × ℂ) := C.target ∩ C.symm ⁻¹' capChartWindow x d p
  have hV : IsOpen V := C.symm.isOpen_inter_preimage (capChartWindow_isOpen x d p)
  let U : Set (Plane × ℂ) := V ∩ Prod.fst ⁻¹' W
  have hU : IsOpen U := hV.inter (hWo.preimage continuous_fst)
  have hpC : C ((sourceCap x d).map p)=(capChartCenter x d p,0) :=
    capAmbientChart_cap_value x d p p hp
  have hpU : (capChartCenter x d p,0)∈U := by
    refine ⟨⟨?_,?_⟩,hpW⟩
    · rw [←hpC]
      exact C.map_source (capAmbientChart_source x d p)
    · change C.symm (capChartCenter x d p,0)∈capChartWindow x d p
      rw [←hpC,C.left_inv (capAmbientChart_source x d p)]
      exact capChartWindow_contains x d p
  refine ⟨U,hU,hpU,fun _ hz => hz.1.1,fun _ hz => hz.1.2,?_,?_⟩
  · intro z hz
    rw [capChartWindow_divisor_iff x d p _ hz.1.2,C.right_inv hz.1.1]
    constructor
    · rintro ⟨u,hu,he⟩
      have hf : z.1=u := congrArg Prod.fst he
      have ht : z.2=0 := congrArg Prod.snd he
      exact ⟨ht,(hhalf z.1 hz.2).mp (hf.symm ▸ hu)⟩
    · rintro ⟨hz0,hzpos⟩
      exact ⟨z.1,(hhalf z.1 hz.2).mpr hzpos,Prod.ext rfl hz0⟩
  · intro u hu hpos
    have hut : u∈(e.extend boundaryModel).target := (hhalf u hu.2).mpr hpos
    let q := (e.extend boundaryModel).symm u
    have hq : q∈e.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using (e.extend boundaryModel).map_target hut
    have hread : (capSurfaceChart x d p).extend boundaryModel q=u :=
      (e.extend boundaryModel).right_inv hut
    rw [←hread]
    exact capChartField_normal_zero x d p q hq

def capPlaneField (p : CapSurface x) (u : Plane) : Plane :=
  (capChartField x d p (u,0)).1

theorem capPlaneField_contDiffAt (p : CapSurface x) (u : Plane)
    (hu : (u,0)∈(capAmbientChart x d p).target) :
    ContDiffAt ℝ ∞ (capPlaneField x d p) u :=
  (((capChartField_smooth x d p).contDiffAt
    ((capAmbientChart x d p).open_target.mem_nhds hu)).comp u
      (contDiffAt_id.prodMk contDiffAt_const)).fst

theorem capPlaneField_boundary_inward (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) :
    0 < capPlaneField x d p (capChartCenter x d p) 0 :=
  capChartField_boundary_inward x d p hp

#print axioms exists_actualCapHalfPlaneWindow
#print axioms capPlaneField_contDiffAt
end KnotHolonomy.ContractRevision20261109.SourceActualCapHalfPlaneWindow
