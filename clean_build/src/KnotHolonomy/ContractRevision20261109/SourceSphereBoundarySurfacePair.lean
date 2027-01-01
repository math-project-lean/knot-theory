import KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryTube

/-!
The generated sphere collar describes the WHOLE original surface near its
boundary, not merely its parametrized positive collar. A compact-image
exclusion and a common positive width remove all other surface points.
Consequently negative time is really outside the original surface.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceSphereBoundarySurfacePair
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapBoundaryCoordinates SourceActualCapBallTube
open SourceActualCapIntrinsicCollar SourceActualCapUniformInjectivity
open SourceActualSphereBoundaryExtension SourceSphereBoundaryRibbon
open SourceSphereBoundaryUniformTube SourceSphereBoundaryTube

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem boundaryRibbonWidth_lt_collar : boundaryRibbonWidth x d<capCollarWidth x d :=
  lt_of_lt_of_le (boundaryRibbonWidth_lt_extension x d) (sphereBoundaryExtensionWidth_le x d)

def boundarySurfaceSmallRegion : Set (CapSurface x) :=
  {p | p∈capBoundaryRegion x d ∧ (capBoundaryCoordinates x d p).2<boundaryRibbonWidth x d/2}

theorem boundarySurfaceSmallRegion_isOpen : IsOpen (boundarySurfaceSmallRegion x d) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hc := (capBoundaryCoordinates_smooth x d p hp.1).contMDiffAt
    ((capBoundaryRegion_isOpen x d).mem_nhds hp.1)
  exact inter_mem ((capBoundaryRegion_isOpen x d).mem_nhds hp.1)
    (hc.snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hp.2))

theorem boundarySurfaceSmallRegion_contains_boundary (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) : p∈boundarySurfaceSmallRegion x d := by
  have hR := capBoundaryRegion_contains_boundary x d p hp
  refine ⟨hR,?_⟩
  rw [(capBoundaryCoordinates_time_zero_iff x d p hR).mpr hp]
  exact half_pos (boundaryRibbonWidth_pos x d)

theorem boundarySurfaceSmallRegion_subset_intrinsic :
    boundarySurfaceSmallRegion x d⊆capIntrinsicCollarRegion x d := by
  intro p hp
  refine ⟨hp.1,lt_trans hp.2 ?_⟩
  exact lt_trans (half_lt_self (boundaryRibbonWidth_pos x d)) (boundaryRibbonWidth_lt_collar x d)

theorem boundarySurfaceSmallRegion_parameter (p : CapSurface x)
    (hp : p∈boundarySurfaceSmallRegion x d) :
    ∃ q : CapCollarSource x d,capCollarParameter x d q=p ∧ q.2.val<boundaryRibbonWidth x d/2 := by
  let q := capIntrinsicCollarInverse x d p
  refine ⟨q,capIntrinsicCollarInverse_right x d p
    (boundarySurfaceSmallRegion_subset_intrinsic x d hp),?_⟩
  change (Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le
    (capBoundaryCoordinates x d p).2).val<boundaryRibbonWidth x d/2
  rw [Set.projIcc_of_mem (capCollarWidth_pos x d).le
    ⟨capBoundaryCoordinates_time_nonneg x d p hp.1,
      (boundarySurfaceSmallRegion_subset_intrinsic x d hp).2.le⟩]
  exact hp.2

def boundarySurfaceWindow : Set S3 :=
  (sourceCapSphereEmbedding x d '' (boundarySurfaceSmallRegion x d)ᶜ)ᶜ

theorem boundarySurfaceWindow_isOpen : IsOpen (boundarySurfaceWindow x d) :=
  (((boundarySurfaceSmallRegion_isOpen x d).isClosed_compl.isCompact.image
    (sourceCapSphereEmbedding x d).contMDiff.continuous).isClosed).isOpen_compl

theorem boundarySurfaceWindow_knot (k : Circle) : d.representative k∈boundarySurfaceWindow x d := by
  have hb : boundaryModel.IsBoundaryPoint (sourceCapBoundaryMap x d k) := by
    change sourceCapBoundaryMap x d k∈boundaryModel.boundary (CapSurface x)
    rw [←sourceCapBoundaryMap_whole_range x d]
    exact mem_range_self k
  rintro ⟨p,hp,he⟩
  have hep : p=sourceCapBoundaryMap x d k := (sourceCapSphereEmbedding x d).isEmbedding.injective
    (he.trans (sourceCapBoundaryMap_sphere_value x d k).symm)
  exact hp (hep.symm ▸ boundarySurfaceSmallRegion_contains_boundary x d _ hb)

theorem boundarySurfaceWindow_preimage (p : CapSurface x)
    (hp : sourceCapSphereEmbedding x d p∈boundarySurfaceWindow x d) : p∈boundarySurfaceSmallRegion x d := by
  by_contra h
  exact hp ⟨p,h,rfl⟩

def boundarySurfaceSafeDomain : Set SphereBoundaryRibbonSource :=
  boundaryRibbonTubeDomain x d ∩ (sphereBoundaryRibbon x d) ⁻¹' boundarySurfaceWindow x d

theorem boundarySurfaceSafeDomain_isOpen : IsOpen (boundarySurfaceSafeDomain x d) :=
  (boundaryRibbonTubeDomain_smooth x d).continuousOn.isOpen_inter_preimage
    (boundaryRibbonTubeDomain_isOpen x d) (boundarySurfaceWindow_isOpen x d)

theorem boundarySurfaceSafeDomain_zero (k : Circle) : ((k,0),0)∈boundarySurfaceSafeDomain x d := by
  refine ⟨boundaryRibbonTubeDomain_zero x d k,?_⟩
  change sphereBoundaryRibbon x d ((k,0),0)∈boundarySurfaceWindow x d
  rw [sphereBoundaryRibbon_zero,sphereBoundaryExtension_zero]
  exact boundarySurfaceWindow_knot x d k

theorem exists_boundarySurfaceSafeWidth :
    ∃ r : ℝ,0<r ∧ ∀ k : Circle,∀ v : ℝ × ℝ,‖v‖≤r→
      ((k,v.1),v.2)∈boundarySurfaceSafeDomain x d := by
  let H : Circle × (ℝ × ℝ)→SphereBoundaryRibbonSource := fun q=>((q.1,q.2.1),q.2.2)
  have hH : Continuous H := by fun_prop
  exact compact_base_uniform_closed_radius (H ⁻¹' boundarySurfaceSafeDomain x d)
    ((boundarySurfaceSafeDomain_isOpen x d).preimage hH) (fun k=>boundarySurfaceSafeDomain_zero x d k)

def boundarySurfacePairWidth : ℝ :=
  min (exists_boundarySurfaceSafeWidth x d).choose (boundaryRibbonWidth x d/2)

theorem boundarySurfacePairWidth_pos : 0<boundarySurfacePairWidth x d :=
  lt_min (exists_boundarySurfaceSafeWidth x d).choose_spec.1 (half_pos (boundaryRibbonWidth_pos x d))

theorem boundarySurfacePairWidth_lt : boundarySurfacePairWidth x d<boundaryRibbonWidth x d :=
  lt_of_le_of_lt (min_le_right _ _) (half_lt_self (boundaryRibbonWidth_pos x d))

def boundarySurfacePairDomain : Set SphereBoundaryRibbonSource :=
  {q | ‖(q.1.2,q.2)‖<boundarySurfacePairWidth x d}

theorem boundarySurfacePairDomain_safe (q : SphereBoundaryRibbonSource)
    (hq : q∈boundarySurfacePairDomain x d) : q∈boundarySurfaceSafeDomain x d := by
  change ‖(q.1.2,q.2)‖<boundarySurfacePairWidth x d at hq
  exact (exists_boundarySurfaceSafeWidth x d).choose_spec.2 q.1.1 (q.1.2,q.2)
    (hq.le.trans (min_le_left _ _))

/-- Exact whole-surface pair equality on an internally selected full product tube. -/
theorem boundarySurfacePair_whole_surface_iff (q : SphereBoundaryRibbonSource)
    (hq : q∈boundarySurfacePairDomain x d) :
    sphereBoundaryRibbon x d q∈range (sourceCapSphereEmbedding x d) ↔
      q.2=0 ∧ 0≤q.1.2 := by
  have hs := boundarySurfacePairDomain_safe x d q hq
  constructor
  · rintro ⟨p,hp⟩
    have hpW : sourceCapSphereEmbedding x d p∈boundarySurfaceWindow x d := by
      rw [hp]
      exact hs.2
    obtain ⟨s,hsp,hst⟩ := boundarySurfaceSmallRegion_parameter x d p
      (boundarySurfaceWindow_preimage x d p hpW)
    have hsD : ((s.1,s.2.val),0)∈boundaryRibbonTubeDomain x d := by
      change ‖(s.2.val,(0:ℝ))‖<boundaryRibbonWidth x d
      rw [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs,abs_of_nonneg s.2.property.1]
      exact lt_trans hst (half_lt_self (boundaryRibbonWidth_pos x d))
    have hEq : sphereBoundaryRibbon x d q=sphereBoundaryRibbon x d ((s.1,s.2.val),0) := by
      rw [sphereBoundaryRibbon_zero,sphereBoundaryExtension_positive,hsp]
      exact hp.symm
    have hqr := boundaryRibbonTubeDomain_injective x d hs.1 hsD hEq
    rw [hqr]
    exact ⟨rfl,s.2.property.1⟩
  · rintro ⟨hb,ht⟩
    have htime : q.1.2<capCollarWidth x d := by
      have hn : ‖q.1.2‖≤‖(q.1.2,q.2)‖ := by rw [Prod.norm_mk];exact le_max_left _ _
      have hl : q.1.2≤‖q.1.2‖ := Real.le_norm_self _
      exact lt_trans (lt_of_le_of_lt (hl.trans hn) hq)
        (lt_trans (boundarySurfacePairWidth_lt x d) (boundaryRibbonWidth_lt_collar x d))
    let s : CapCollarSource x d := (q.1.1,⟨q.1.2,ht,htime.le⟩)
    refine ⟨capCollarParameter x d s,?_⟩
    have hq0 : q=((s.1,s.2.val),0) := Prod.ext rfl hb
    rw [hq0,sphereBoundaryRibbon_zero,sphereBoundaryExtension_positive]

theorem sphereBoundaryExtension_negative_not_surface (k : Circle) (t : ℝ)
    (ht : ‖t‖<boundarySurfacePairWidth x d) (hneg : t<0) :
    sphereBoundaryExtension x d (k,t)∉range (sourceCapSphereEmbedding x d) := by
  intro h
  have hq : ((k,t),0)∈boundarySurfacePairDomain x d := by
    change ‖(t,(0:ℝ))‖<boundarySurfacePairWidth x d
    simpa only [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg t)] using ht
  have hv : sphereBoundaryRibbon x d ((k,t),0)∈range (sourceCapSphereEmbedding x d) := by
    rwa [sphereBoundaryRibbon_zero]
  exact (not_le_of_gt hneg) ((boundarySurfacePair_whole_surface_iff x d _ hq).mp hv).2

#print axioms boundarySurfacePair_whole_surface_iff
#print axioms sphereBoundaryExtension_negative_not_surface
end KnotHolonomy.ContractRevision20261109.SourceSphereBoundarySurfacePair
