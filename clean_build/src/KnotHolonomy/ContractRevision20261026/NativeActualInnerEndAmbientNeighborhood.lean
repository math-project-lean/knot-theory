import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalRealizationBundle
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
Actual ambient support and closure control for the SAME original geometry.
The spatial inner tube uses the original innerRadius = tubeRadius / 4.
Its bad spatial complement is compact in the original sphere. The actual
collapse preimage makes the entire corresponding bad end closed, for EVERY
original EndTime including zero; no end-time compactness is asserted.

Remove those two actual closed sets from the already constructed SAME F_L
realization target. The resulting actual open set contains the entire
original surface. A smooth cutoff, obtained from the actual closed surface
and actual ambient manifold, has closed support in this open set and is one
on an open neighborhood of the whole surface. The closure of that smaller
neighborhood remains inside the support and hence the actual realization.
The cutoff vanishes at all original end points outside the spatial inner
tube. No metric agreement, joint cone/product/Raw, or final Euler/intersection
conclusion is inserted as a hypothesis or claimed by this source.

This is a fresh unexecuted candidate. Native SOURCE, strict all-owned/axiom
and same-source checks, external restoration, and adoption are separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeOriginalSeamMetric
open NativeOriginalSeamSurfacePreimage
open NativeActualNormalQuotientBundle NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerSpatialEndTube,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerSpatialEndTube_isOpen,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.originalKnot_subset_actualInnerSpatialEndTube,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.ActualOuterSpatialEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualOuterSpatialEnd_compactSpace,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualOuterEndBoundary,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualOuterEndBoundary_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualOuterEndRegion,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualOuterEndRegion_eq_range,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualOuterEndRegion_isClosed,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualOuterEndRegion_subset_originalClosedEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualOuterEndRegion_disjoint_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientOpen,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.originalSurface_subset_actualInnerEndAmbientOpen,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientOpen_subset_realization,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientOpen_disjoint_outerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientOpen_originalEnd_mem_innerTube,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientOpen_originalEnd_radius,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.exists_actualInnerEndAmbientCutoff,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientCutoff,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientCutoff_properties,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientCore,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.originalSurface_subset_actualInnerEndAmbientCore,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientCutoff_eq_one_on_core,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientCore_closure_subset_tsupport,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientCore_closure_subset_open,
    `KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood.actualInnerEndAmbientCutoff_eq_zero_outside_innerTube
  ] do
    if env.contains name then
      throwError "Actual inner-end ambient-neighborhood declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood

variable {K : Representative} {d : ImmersedDisk K}

/-- The literal spatial inner tube, with the original fixed inner radius. -/
def actualInnerSpatialEndTube (K : Representative) (side : Bool) : Set UnitS3 :=
  tubeMap (endKnot (K := K) side) ''
    radialDomain (innerRadius (endKnot (K := K) side))

theorem actualInnerSpatialEndTube_isOpen (K : Representative) (side : Bool) :
    IsOpen (actualInnerSpatialEndTube K side) := by
  let k := endKnot (K := K) side
  change IsOpen ((tubularHomeomorph k) '' radialDomain (innerRadius k))
  apply (tubularHomeomorph k).isOpen_image_of_subset_source
    (radialDomain_isOpen (innerRadius k))
  intro p hp
  change ‖p.2‖ < innerRadius k at hp
  change ‖p.2‖ < tubeRadius k
  exact hp.trans ((innerRadius_lt_outerRadius k).trans (outerRadius_lt_tubeRadius k))

theorem originalKnot_subset_actualInnerSpatialEndTube (K : Representative) (side : Bool) :
    range (endKnot (K := K) side) ⊆ actualInnerSpatialEndTube K side := by
  rintro _ ⟨c, rfl⟩
  refine ⟨(c, 0), ?_, tubeMap_zero _ c⟩
  change ‖(0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)‖ <
    innerRadius (endKnot (K := K) side)
  simpa only [norm_zero] using innerRadius_pos (endKnot (K := K) side)

/-- Only this ORIGINAL spatial bad set is compact. -/
abbrev ActualOuterSpatialEnd (K : Representative) (side : Bool) :=
  ↥((actualInnerSpatialEndTube K side)ᶜ)

def actualOuterSpatialEnd_compactSpace (K : Representative) (side : Bool) :
    CompactSpace (ActualOuterSpatialEnd K side) :=
  isCompact_iff_compactSpace.mp
    (actualInnerSpatialEndTube_isOpen K side).isClosed_compl.isCompact

def actualOuterEndBoundary (d : ImmersedDisk K) (side : Bool) :
    ActualOuterSpatialEnd K side → AmbientBoundary d :=
  fun p => originalEndBoundary d side p.val

theorem actualOuterEndBoundary_continuous (d : ImmersedDisk K) (side : Bool) :
    Continuous (fun p => (actualOuterEndBoundary d side p).val) :=
  (originalEndBoundary_continuous d side).comp continuous_subtype_val

/-- The actual closed outer spatial region over the WHOLE original end. -/
def actualOuterEndRegion (d : ImmersedDisk K) (side : Bool) : Set (Ambient d) :=
  attachCollapse (AmbientBoundary d) ⁻¹'
    range (fun p => (actualOuterEndBoundary d side p).val)

theorem actualOuterEndRegion_eq_range (d : ImmersedDisk K) (side : Bool) :
    actualOuterEndRegion d side =
      range (fun p : ActualOuterSpatialEnd K side × EndTime =>
        originalEndWithZero d side (p.1.val, p.2)) :=
  attachCollapse_preimage_boundary_range (AmbientBoundary d)
    (actualOuterEndBoundary d side)

theorem actualOuterEndRegion_isClosed (d : ImmersedDisk K) (side : Bool) :
    IsClosed (actualOuterEndRegion d side) := by
  letI := actualOuterSpatialEnd_compactSpace K side
  exact (isCompact_range (actualOuterEndBoundary_continuous d side)).isClosed.preimage
    (attachCollapse_continuous (AmbientBoundary d))

theorem actualOuterEndRegion_subset_originalClosedEnd (d : ImmersedDisk K) (side : Bool) :
    actualOuterEndRegion d side ⊆ originalClosedEnd d side := by
  rw [actualOuterEndRegion_eq_range, originalClosedEnd_eq_range]
  rintro x ⟨⟨p, t⟩, rfl⟩
  exact ⟨(p.val, t), rfl⟩

/-- Full actual surface-preimage control excludes every sheet, at all times. -/
theorem actualOuterEndRegion_disjoint_surface (G : Geometry d) (side : Bool) :
    Disjoint (actualOuterEndRegion d side) (range (surfaceMap d)) := by
  apply Set.disjoint_left.mpr
  intro x hx hs
  rw [actualOuterEndRegion_eq_range] at hx
  rcases hx with ⟨⟨p, t⟩, rfl⟩
  have hseam : originalSeamMap d side (p.val, seamTimeOfEndTime d t) ∈
      range (surfaceMap d) := by
    rw [originalSeamMap_nonnegative_time d side (p.val, t)]
    exact hs
  have hk : p.val ∈ range (endKnot (K := K) side) := by
    have hmem : (p.val, seamTimeOfEndTime d t) ∈
        originalSeamMap d side ⁻¹' range (surfaceMap d) := hseam
    rw [original_seam_surface_preimage G side] at hmem
    exact hmem
  exact p.property (originalKnot_subset_actualInnerSpatialEndTube K side hk)

/-- An actual G-only open set in the SAME chosen F_L target. The original
F_L, its source, and its full-radius/all-time end agreement are unchanged. -/
def actualInnerEndAmbientOpen (G : Geometry d) : TopologicalSpace.Opens (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact ⟨(actualRelativeNormalHomeomorph G).target ∩
    (actualOuterEndRegion d false ∪ actualOuterEndRegion d true)ᶜ,
    (actualRelativeNormalHomeomorph G).open_target.inter
      ((actualOuterEndRegion_isClosed d false).union
        (actualOuterEndRegion_isClosed d true)).isOpen_compl⟩

theorem originalSurface_subset_actualInnerEndAmbientOpen (G : Geometry d) :
    range (surfaceMap d) ⊆ (actualInnerEndAmbientOpen G : Set (Ambient d)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  rintro x ⟨p, rfl⟩
  change surfaceMap d p ∈ (actualRelativeNormalHomeomorph G).target ∩
    (actualOuterEndRegion d false ∪ actualOuterEndRegion d true)ᶜ
  refine ⟨?_, ?_⟩
  · obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
      actualRelativeNormalHomeomorph_properties G
    rw [← (hzero p).2]
    exact (actualRelativeNormalHomeomorph G).map_source (hzero p).1
  · intro hbad
    rcases hbad with hfalse | htrue
    · exact (Set.disjoint_left.mp (actualOuterEndRegion_disjoint_surface G false))
        hfalse ⟨p, rfl⟩
    · exact (Set.disjoint_left.mp (actualOuterEndRegion_disjoint_surface G true))
        htrue ⟨p, rfl⟩

theorem actualInnerEndAmbientOpen_subset_realization (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (actualInnerEndAmbientOpen G : Set (Ambient d)) ⊆
      (actualRelativeNormalHomeomorph G).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact fun _ hx => hx.1

theorem actualInnerEndAmbientOpen_disjoint_outerEnd (G : Geometry d) (side : Bool) :
    Disjoint (actualInnerEndAmbientOpen G : Set (Ambient d))
      (actualOuterEndRegion d side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  apply Set.disjoint_left.mpr
  intro x hx hb
  cases side with
  | false => exact hx.2 (Or.inl hb)
  | true => exact hx.2 (Or.inr hb)

/-- No time shrink: membership forces only the actual spatial inner tube. -/
theorem actualInnerEndAmbientOpen_originalEnd_mem_innerTube (G : Geometry d)
    (side : Bool) (p : UnitS3) (t : EndTime)
    (hx : originalEndWithZero d side (p, t) ∈ actualInnerEndAmbientOpen G) :
    p ∈ actualInnerSpatialEndTube K side := by
  by_contra hp
  have hb : originalEndWithZero d side (p, t) ∈ actualOuterEndRegion d side := by
    rw [actualOuterEndRegion_eq_range]
    exact ⟨(⟨p, hp⟩, t), rfl⟩
  exact (Set.disjoint_left.mp (actualInnerEndAmbientOpen_disjoint_outerEnd G side)) hx hb

/-- The literal original tube coordinate is small, without changing its map,
the original radius assumption, or the original normal vector. -/
theorem actualInnerEndAmbientOpen_originalEnd_radius (G : Geometry d)
    (side : Bool) (c : Circle) (v : KnotHolonomy.Family.KnotNormalTwoFrame.E2)
    (t : EndTime) (hv : ‖v‖ < tubeRadius (endKnot (K := K) side))
    (hx : originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
      actualInnerEndAmbientOpen G) :
    ‖v‖ < innerRadius (endKnot (K := K) side) := by
  obtain ⟨q, hq, he⟩ := actualInnerEndAmbientOpen_originalEnd_mem_innerTube G side
    (tubeMap (endKnot (K := K) side) (c, v)) t hx
  have hq' : q ∈ tubeDomainOpen (endKnot (K := K) side) := by
    exact hq.trans ((innerRadius_lt_outerRadius _).trans (outerRadius_lt_tubeRadius _))
  have hp' : (c, v) ∈ tubeDomainOpen (endKnot (K := K) side) := hv
  have hqp : q = (c, v) := tubeMap_injOn (endKnot (K := K) side) hq' hp' he
  rw [hqp] at hq
  exact hq

/-- Actual ambient smooth cutoff from the whole actual closed surface. -/
theorem exists_actualInnerEndAmbientCutoff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ χ : C^∞⟮𝓡 4, Ambient d; 𝓘(ℝ), ℝ⟯,
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ (range (surfaceMap d)), χ x = 1) ∧
      tsupport (χ : Ambient d → ℝ) ⊆ actualInnerEndAmbientOpen G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Ambient d)
  letI : SigmaCompactSpace (Ambient d) := inferInstance
  letI : NormalSpace (Ambient d) := inferInstance
  let U : Set (Ambient d) := actualInnerEndAmbientOpen G
  have hU : IsOpen U := (actualInnerEndAmbientOpen G).isOpen
  have hSU : range (surfaceMap d) ⊆ U := originalSurface_subset_actualInnerEndAmbientOpen G
  have hdisj : Disjoint Uᶜ (range (surfaceMap d)) :=
    Set.disjoint_left.mpr (fun x hx hs => hx (hSU hs))
  obtain ⟨χ, h0, h1, hχ⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl G.surfaceClosed hdisj (n := (⊤ : ℕ∞))
  refine ⟨χ, hχ, h1, ?_⟩
  intro x hx
  by_contra hn
  have hz : (χ : Ambient d → ℝ) =ᶠ[𝓝 x] 0 :=
    h0.filter_mono (nhds_le_nhdsSet hn)
  exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx

def actualInnerEndAmbientCutoff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    C^∞⟮𝓡 4, Ambient d; 𝓘(ℝ), ℝ⟯ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose (exists_actualInnerEndAmbientCutoff G)

theorem actualInnerEndAmbientCutoff_properties (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ x, actualInnerEndAmbientCutoff G x ∈ Icc (0 : ℝ) 1) ∧
    (∀ᶠ x in 𝓝ˢ (range (surfaceMap d)), actualInnerEndAmbientCutoff G x = 1) ∧
    tsupport (actualInnerEndAmbientCutoff G : Ambient d → ℝ) ⊆
      actualInnerEndAmbientOpen G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose_spec (exists_actualInnerEndAmbientCutoff G)

/-- The actual smaller whole-surface open neighborhood where the cutoff is one. -/
def actualInnerEndAmbientCore (G : Geometry d) : TopologicalSpace.Opens (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨interior {x | actualInnerEndAmbientCutoff G x = 1}, isOpen_interior⟩

theorem originalSurface_subset_actualInnerEndAmbientCore (G : Geometry d) :
    range (surfaceMap d) ⊆ (actualInnerEndAmbientCore G : Set (Ambient d)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  exact (actualInnerEndAmbientCutoff_properties G).2.1.filter_mono
    (nhds_le_nhdsSet hx)

theorem actualInnerEndAmbientCutoff_eq_one_on_core (G : Geometry d)
    (x : Ambient d) (hx : x ∈ actualInnerEndAmbientCore G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualInnerEndAmbientCutoff G x = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h : x ∈ {y : Ambient d | actualInnerEndAmbientCutoff G y = 1} :=
    (interior_subset : interior {y : Ambient d | actualInnerEndAmbientCutoff G y = 1} ⊆
      {y : Ambient d | actualInnerEndAmbientCutoff G y = 1}) hx
  exact h

/-- Genuine closure control, not merely pointwise support containment. -/
theorem actualInnerEndAmbientCore_closure_subset_tsupport (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    closure (actualInnerEndAmbientCore G : Set (Ambient d)) ⊆
      tsupport (actualInnerEndAmbientCutoff G : Ambient d → ℝ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply subset_tsupport (actualInnerEndAmbientCutoff G : Ambient d → ℝ)
  change actualInnerEndAmbientCutoff G x ≠ 0
  rw [actualInnerEndAmbientCutoff_eq_one_on_core G x hx]
  exact one_ne_zero

theorem actualInnerEndAmbientCore_closure_subset_open (G : Geometry d) :
    closure (actualInnerEndAmbientCore G : Set (Ambient d)) ⊆
      actualInnerEndAmbientOpen G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualInnerEndAmbientCore_closure_subset_tsupport G).trans
    (actualInnerEndAmbientCutoff_properties G).2.2

/-- The whole original nonnegative end outside the inner spatial tube is
unchanged by any later patch using this actual scalar cutoff. -/
theorem actualInnerEndAmbientCutoff_eq_zero_outside_innerTube (G : Geometry d)
    (side : Bool) (p : UnitS3) (t : EndTime)
    (hp : p ∉ actualInnerSpatialEndTube K side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualInnerEndAmbientCutoff G (originalEndWithZero d side (p, t)) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  by_contra hn
  have hs : originalEndWithZero d side (p, t) ∈
      tsupport (actualInnerEndAmbientCutoff G : Ambient d → ℝ) :=
    subset_tsupport _ hn
  exact hp (actualInnerEndAmbientOpen_originalEnd_mem_innerTube G side p t
    ((actualInnerEndAmbientCutoff_properties G).2.2 hs))

end KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood
end
