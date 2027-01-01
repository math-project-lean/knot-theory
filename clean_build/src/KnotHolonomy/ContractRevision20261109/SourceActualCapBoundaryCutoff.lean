import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryNormal

/-!
A cutoff generated from the original compact boundary and the actual prescribed
tube target. It is one on a genuine neighborhood of every original boundary
point, and its entire closed support lies in the actual cap tube region.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryCutoff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryCoordinates SourceActualCapBoundaryNormal
open SourceActualCapSphereCoordinates

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem actualBoundary_compact : IsCompact (range (ambientKnot d.representative)) := by
  change IsCompact (range (fun z : Circle => (d.representative z : E4)))
  exact isCompact_range (continuous_subtype_val.comp (map_continuous d.representative))

theorem actualBoundary_subset_tubeTarget :
    range (ambientKnot d.representative) ⊆ (capBoundaryTube x d).target := by
  rintro y ⟨z,rfl⟩
  have hs : ((z,0),0)∈(capBoundaryTube x d).source := by
    rw [capBoundaryTube_source_iff]
    exact ⟨by simpa only [norm_zero] using KnotTubularNeighborhood.tubeRadius_pos d.representative,
      neg_neg_of_pos (actualCapSphereFlowData x d).width_pos,
      (actualCapSphereFlowData x d).width_pos⟩
  have h := (capBoundaryTube x d).map_source hs
  change (d.representative z : E4)∈(capBoundaryTube x d).target
  simpa only [capBoundaryTube_time_zero,KnotTubeMap.tubeMap_zero] using h

theorem exists_actualCapBoundaryCutoff :
    ∃ χ : CapSurface x → ℝ, ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞ χ ∧
      tsupport χ ⊆ capBoundaryRegion x d ∧ (∀ p, χ p∈Icc 0 1) ∧
      ∀ p : CapSurface x, boundaryModel.IsBoundaryPoint p →
        χ=ᶠ[𝓝 p] (fun _ : CapSurface x => (1 : ℝ)) := by
  let K := range (ambientKnot d.representative)
  have hK : IsCompact K := actualBoundary_compact x d
  obtain ⟨D,hD,hKD,hDU⟩ := exists_compact_between hK (capBoundaryTube x d).open_target
    (actualBoundary_subset_tubeTarget x d)
  obtain ⟨ψ,hψone,hψzero,hψrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,E4)
      hK.isClosed hKD (n := (⊤ : ℕ∞))
  let χ : CapSurface x → ℝ := fun p => ψ ((sourceCap x d).map p)
  have hχ : ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞ χ :=
    ψ.contMDiff.comp (sourceCap x d).map.contMDiff
  have hsupport : tsupport χ ⊆ (sourceCap x d).map ⁻¹' D := by
    apply closure_minimal _ (hD.isClosed.preimage (sourceCap x d).map.contMDiff.continuous)
    intro p hp
    by_contra hpD
    exact hp (hψzero ((sourceCap x d).map p) hpD)
  refine ⟨χ,hχ,?_,fun p => hψrange _,?_⟩
  · exact hsupport.trans (preimage_mono hDU)
  · intro p hp
    have hpK : (sourceCap x d).map p∈K := by
      change (sourceCap x d).map p∈range (ambientKnot d.representative)
      rw [←sourceCap_exact_boundary x d]
      exact ⟨p,hp,rfl⟩
    have he : (fun y : E4 => ψ y)=ᶠ[𝓝 ((sourceCap x d).map p)]
        (fun _ : E4 => (1 : ℝ)) := hψone.filter_mono (nhds_le_nhdsSet hpK)
    exact he.comp_tendsto (sourceCap x d).map.contMDiff.continuous.continuousAt

/-- Choose only after the actual relative cutoff has been constructed. -/
def actualCapBoundaryCutoff : CapSurface x → ℝ :=
  (exists_actualCapBoundaryCutoff x d).choose

theorem actualCapBoundaryCutoff_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞ (actualCapBoundaryCutoff x d) :=
  (exists_actualCapBoundaryCutoff x d).choose_spec.1

theorem actualCapBoundaryCutoff_support :
    tsupport (actualCapBoundaryCutoff x d) ⊆ capBoundaryRegion x d :=
  (exists_actualCapBoundaryCutoff x d).choose_spec.2.1

theorem actualCapBoundaryCutoff_range (p : CapSurface x) :
    actualCapBoundaryCutoff x d p∈Icc 0 1 :=
  (exists_actualCapBoundaryCutoff x d).choose_spec.2.2.1 p

theorem actualCapBoundaryCutoff_one (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) :
    actualCapBoundaryCutoff x d=ᶠ[𝓝 p] (fun _ : CapSurface x => (1 : ℝ)) :=
  (exists_actualCapBoundaryCutoff x d).choose_spec.2.2.2 p hp

#print axioms exists_actualCapBoundaryCutoff
#print axioms actualCapBoundaryCutoff_one
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryCutoff
