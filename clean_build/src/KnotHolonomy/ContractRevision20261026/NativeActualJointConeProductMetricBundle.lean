import KnotHolonomy.ContractRevision20261026.NativeActualInnerEndAmbientNeighborhood
import KnotHolonomy.ContractRevision20261026.NativeActualPreferredConeEndCompatibilityBundle
import KnotHolonomy.ContractRevision20261025.NativeGivenGeometryMetricSuppliersBundle

/- Exact original non-import body 1. -/
section

/-!
A stronger actual ambient cutoff for the same original geometry and the
already constructed SAME F_L realization. Its one-neighborhood contains the
entire actual surface AND both literal closed end tubes of radius
tubeRadius/8, for every original EndTime, including zero.

Only the original spatial source is compact. The whole nonnegative end is
closed by the original attachCollapse preimage identity. The actual original
seam embedding excludes the bad spatial region on the same side; the proved
disjoint seam ranges exclude the other side. The unchanged full-radius end
agreement supplies membership in the same F_L target. These facts place the
new closed set inside the already genuine actualInnerEndAmbientOpen.

The new cutoff and core are new proved choices. They are not identified with
the former cutoff/core, which were only required to preserve the surface.
No scalar radial cutoff, angular form, reduction, Raw, Thom/Euler comparison
or original contract completion is asserted here. In particular the later
uniform-radius and joint-reference construction still require actual proofs.

This candidate has not been run. Default SOURCE, full owned-name/axiom and
same-source strict checks, external restoration and adoption are separate.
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
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeOriginalSeamMetric
open NativeOriginalSeamSurfacePreimage
open NativeActualClosedEndTubeRegion
open NativeActualNormalQuotientBundle NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalSmoothInverse NativeActualNormalEndParameterRegularity
open NativeActualRelativeNormalEndAgreement
open NativeActualInnerEndAmbientNeighborhood


namespace KnotHolonomy.ContractRevision20261026.NativeActualStrongInnerEndAmbientNeighborhood

variable {K : Representative} {d : ImmersedDisk K}

/-- The stated literal radius; no original tube or time coordinate changes. -/
def actualStrongInnerEndRadius (K : Representative) (side : Bool) : ℝ :=
  tubeRadius (endKnot (K := K) side) / 8

theorem actualStrongInnerEndRadius_pos (K : Representative) (side : Bool) :
    0 < actualStrongInnerEndRadius K side :=
  div_pos (tubeRadius_pos (endKnot (K := K) side)) (by norm_num)

theorem actualStrongInnerEndRadius_lt_innerRadius (K : Representative) (side : Bool) :
    actualStrongInnerEndRadius K side < innerRadius (endKnot (K := K) side) := by
  dsimp only [actualStrongInnerEndRadius, innerRadius]
  linarith [tubeRadius_pos (endKnot (K := K) side)]

theorem actualStrongInnerEndRadius_lt_tubeRadius (K : Representative) (side : Bool) :
    actualStrongInnerEndRadius K side < tubeRadius (endKnot (K := K) side) :=
  (actualStrongInnerEndRadius_lt_innerRadius K side).trans
    ((innerRadius_lt_outerRadius _).trans (outerRadius_lt_tubeRadius _))

/-- A closed subset of the ORIGINAL compact closed spatial tube source. -/
def actualStrongInnerEndSourceSet (K : Representative) (side : Bool) :
    Set (ClosedTubeSource (endKnot (K := K) side)) :=
  {p | ‖(p : Source).2‖ ≤ actualStrongInnerEndRadius K side}

theorem actualStrongInnerEndSourceSet_isClosed (K : Representative) (side : Bool) :
    IsClosed (actualStrongInnerEndSourceSet K side) := by
  have h : Continuous (fun p : ClosedTubeSource (endKnot (K := K) side) =>
      ‖(p : Source).2‖) := (continuous_snd.comp continuous_subtype_val).norm
  exact isClosed_le h continuous_const

abbrev ActualStrongInnerEndSource (K : Representative) (side : Bool) :=
  ↥(actualStrongInnerEndSourceSet K side)

def actualStrongInnerEndSource_compactSpace (K : Representative) (side : Bool) :
    CompactSpace (ActualStrongInnerEndSource K side) :=
  isCompact_iff_compactSpace.mp (actualStrongInnerEndSourceSet_isClosed K side).isCompact

def actualStrongInnerEndBoundary (d : ImmersedDisk K) (side : Bool) :
    ActualStrongInnerEndSource K side → AmbientBoundary d :=
  fun p => closedEndTubeBoundary d side p.val

theorem actualStrongInnerEndBoundary_continuous (d : ImmersedDisk K) (side : Bool) :
    Continuous (fun p => (actualStrongInnerEndBoundary d side p).val) :=
  (closedEndTubeBoundary_continuous d side).comp continuous_subtype_val

/-- The original closed radius-r/8 tube over ALL nonnegative end times. -/
def actualStrongClosedEndTube (d : ImmersedDisk K) (side : Bool) : Set (Ambient d) :=
  attachCollapse (AmbientBoundary d) ⁻¹'
    range (fun p => (actualStrongInnerEndBoundary d side p).val)

theorem actualStrongClosedEndTube_eq_range (d : ImmersedDisk K) (side : Bool) :
    actualStrongClosedEndTube d side =
      range (fun p : ActualStrongInnerEndSource K side × EndTime =>
        originalEndWithZero d side
          (closedTubeMap (endKnot (K := K) side) p.1.val, p.2)) :=
  attachCollapse_preimage_boundary_range (AmbientBoundary d)
    (actualStrongInnerEndBoundary d side)

theorem actualStrongClosedEndTube_isClosed (d : ImmersedDisk K) (side : Bool) :
    IsClosed (actualStrongClosedEndTube d side) := by
  letI := actualStrongInnerEndSource_compactSpace K side
  exact (isCompact_range (actualStrongInnerEndBoundary_continuous d side)).isClosed.preimage
    (attachCollapse_continuous (AmbientBoundary d))

theorem actualStrongClosedEndTube_originalEnd_mem (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (v : KnotHolonomy.Family.KnotNormalTwoFrame.E2) (t : EndTime)
    (hv : ‖v‖ ≤ actualStrongInnerEndRadius K side) :
    originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
      actualStrongClosedEndTube d side := by
  let p : ClosedTubeSource (endKnot (K := K) side) :=
    ⟨(c, v), hv.trans (actualStrongInnerEndRadius_lt_tubeRadius K side).le⟩
  rw [actualStrongClosedEndTube_eq_range]
  exact ⟨(⟨p, hv⟩, t), rfl⟩

theorem actualStrongClosedEndTube_subset_seam (d : ImmersedDisk K) (side : Bool) :
    actualStrongClosedEndTube d side ⊆ range (originalSeamMap d side) := by
  rw [actualStrongClosedEndTube_eq_range]
  rintro x ⟨⟨p, t⟩, rfl⟩
  exact ⟨(closedTubeMap (endKnot (K := K) side) p.val, seamTimeOfEndTime d t),
    originalSeamMap_nonnegative_time d side
      (closedTubeMap (endKnot (K := K) side) p.val, t)⟩

/-- The previously proved FULL-radius, all-time equality for the same F_L
supplies this target membership; no target membership is assumed. -/
theorem actualStrongClosedEndTube_subset_realization (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    actualStrongClosedEndTube d side ⊆ (actualRelativeNormalHomeomorph G).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  rw [actualStrongClosedEndTube_eq_range]
  rintro x ⟨⟨p, t⟩, rfl⟩
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have hv : ‖(p.val : Source).2‖ < tubeRadius (endKnot (K := K) side) :=
    lt_of_le_of_lt p.property (actualStrongInnerEndRadius_lt_tubeRadius K side)
  have he := hend side (p.val : Source).1 t (p.val : Source).2 hv
  have hpoint : (actualRelativeNormalHomeomorph G)
      (originalEndQuotientParameter G side (p.val : Source).1 t (p.val : Source).2) =
      originalEndWithZero d side (closedTubeMap (endKnot (K := K) side) p.val, t) :=
    he.2
  change originalEndWithZero d side
    (closedTubeMap (endKnot (K := K) side) p.val, t) ∈
      (actualRelativeNormalHomeomorph G).target
  rw [← hpoint]
  exact (actualRelativeNormalHomeomorph G).map_source he.1

/-- Same-side exclusion uses the actual seam embedding, with the original
spatial coordinate and original nonnegative time both retained. -/
theorem actualStrongClosedEndTube_disjoint_outerEnd_same (G : Geometry d) (side : Bool) :
    Disjoint (actualStrongClosedEndTube d side) (actualOuterEndRegion d side) := by
  apply Set.disjoint_left.mpr
  intro x hx hb
  rw [actualStrongClosedEndTube_eq_range] at hx
  rcases hx with ⟨⟨p, t⟩, rfl⟩
  rw [actualOuterEndRegion_eq_range] at hb
  rcases hb with ⟨⟨q, s⟩, he⟩
  have hseam : originalSeamMap d side (q.val, seamTimeOfEndTime d s) =
      originalSeamMap d side
        (closedTubeMap (endKnot (K := K) side) p.val, seamTimeOfEndTime d t) := by
    rw [originalSeamMap_nonnegative_time d side (q.val, s),
      originalSeamMap_nonnegative_time d side
        (closedTubeMap (endKnot (K := K) side) p.val, t)]
    exact he
  have hpair := (original_seam_openEmbedding G side).injective hseam
  have hspatial : q.val = closedTubeMap (endKnot (K := K) side) p.val :=
    congrArg (fun z : UnitS3 × SeamTime d => z.1) hpair
  have hinside : closedTubeMap (endKnot (K := K) side) p.val ∈
      actualInnerSpatialEndTube K side := by
    refine ⟨(p.val : Source), ?_, rfl⟩
    change ‖(p.val : Source).2‖ < innerRadius (endKnot (K := K) side)
    exact lt_of_le_of_lt p.property (actualStrongInnerEndRadius_lt_innerRadius K side)
  apply q.property
  rw [hspatial]
  exact hinside

/-- The opposite side is excluded by the unchanged disjoint entire seams. -/
theorem actualStrongClosedEndTube_disjoint_outerEnd_opposite (G : Geometry d) (side : Bool) :
    Disjoint (actualStrongClosedEndTube d side) (actualOuterEndRegion d (!side)) := by
  apply Set.disjoint_left.mpr
  intro x hx hb
  have hs := actualStrongClosedEndTube_subset_seam d side hx
  have ho : x ∈ range (originalSeamMap d (!side)) :=
    originalClosedEnd_subset_seam G (!side)
      (actualOuterEndRegion_subset_originalClosedEnd d (!side) hb)
  cases side with
  | false => exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d) ho hs
  | true => exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d) hs ho

theorem actualStrongClosedEndTube_subset_open (G : Geometry d) (side : Bool) :
    actualStrongClosedEndTube d side ⊆ actualInnerEndAmbientOpen G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro x hx
  change x ∈ (actualRelativeNormalHomeomorph G).target ∩
    (actualOuterEndRegion d false ∪ actualOuterEndRegion d true)ᶜ
  refine ⟨actualStrongClosedEndTube_subset_realization G side hx, ?_⟩
  intro hb
  cases side with
  | false =>
      rcases hb with hb | hb
      · exact Set.disjoint_left.mp (actualStrongClosedEndTube_disjoint_outerEnd_same G false) hx hb
      · exact Set.disjoint_left.mp (actualStrongClosedEndTube_disjoint_outerEnd_opposite G false) hx hb
  | true =>
      rcases hb with hb | hb
      · exact Set.disjoint_left.mp (actualStrongClosedEndTube_disjoint_outerEnd_opposite G true) hx hb
      · exact Set.disjoint_left.mp (actualStrongClosedEndTube_disjoint_outerEnd_same G true) hx hb

/-- The actual closed set that must be retained by the new one-neighborhood. -/
def actualStrongInnerEndClosedSet (d : ImmersedDisk K) : Set (Ambient d) :=
  range (surfaceMap d) ∪ (actualStrongClosedEndTube d false ∪ actualStrongClosedEndTube d true)

theorem actualStrongInnerEndClosedSet_isClosed (G : Geometry d) :
    IsClosed (actualStrongInnerEndClosedSet d) :=
  G.surfaceClosed.union
    ((actualStrongClosedEndTube_isClosed d false).union (actualStrongClosedEndTube_isClosed d true))

theorem originalSurface_subset_actualStrongInnerEndClosedSet (d : ImmersedDisk K) :
    range (surfaceMap d) ⊆ actualStrongInnerEndClosedSet d :=
  fun _ hx => Or.inl hx

theorem actualStrongClosedEndTube_subset_closedSet (d : ImmersedDisk K) (side : Bool) :
    actualStrongClosedEndTube d side ⊆ actualStrongInnerEndClosedSet d := by
  intro x hx
  cases side with
  | false => exact Or.inr (Or.inl hx)
  | true => exact Or.inr (Or.inr hx)

theorem actualStrongInnerEndClosedSet_subset_open (G : Geometry d) :
    actualStrongInnerEndClosedSet d ⊆ actualInnerEndAmbientOpen G := by
  intro x hx
  rcases hx with hs | he
  · exact originalSurface_subset_actualInnerEndAmbientOpen G hs
  · rcases he with hf | ht
    · exact actualStrongClosedEndTube_subset_open G false hf
    · exact actualStrongClosedEndTube_subset_open G true ht

/-- The new cutoff is one near the actual closed surface-plus-tubes set,
not merely on a newly assumed neighborhood or at the zero section. -/
theorem exists_actualStrongInnerEndAmbientCutoff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ χ : C^∞⟮𝓡 4, Ambient d; 𝓘(ℝ), ℝ⟯,
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ (actualStrongInnerEndClosedSet d), χ x = 1) ∧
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
  have hAU : actualStrongInnerEndClosedSet d ⊆ U :=
    actualStrongInnerEndClosedSet_subset_open G
  have hdisj : Disjoint Uᶜ (actualStrongInnerEndClosedSet d) :=
    Set.disjoint_left.mpr (fun x hx ha => hx (hAU ha))
  obtain ⟨χ, h0, h1, hχ⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl (actualStrongInnerEndClosedSet_isClosed G) hdisj (n := (⊤ : ℕ∞))
  refine ⟨χ, hχ, h1, ?_⟩
  intro x hx
  by_contra hn
  have hz : (χ : Ambient d → ℝ) =ᶠ[𝓝 x] 0 :=
    h0.filter_mono (nhds_le_nhdsSet hn)
  exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx

def actualStrongInnerEndAmbientCutoff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    C^∞⟮𝓡 4, Ambient d; 𝓘(ℝ), ℝ⟯ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose (exists_actualStrongInnerEndAmbientCutoff G)

theorem actualStrongInnerEndAmbientCutoff_properties (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ x, actualStrongInnerEndAmbientCutoff G x ∈ Icc (0 : ℝ) 1) ∧
    (∀ᶠ x in 𝓝ˢ (actualStrongInnerEndClosedSet d), actualStrongInnerEndAmbientCutoff G x = 1) ∧
    tsupport (actualStrongInnerEndAmbientCutoff G : Ambient d → ℝ) ⊆
      actualInnerEndAmbientOpen G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose_spec (exists_actualStrongInnerEndAmbientCutoff G)

def actualStrongInnerEndAmbientCore (G : Geometry d) : TopologicalSpace.Opens (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨interior {x | actualStrongInnerEndAmbientCutoff G x = 1}, isOpen_interior⟩

theorem actualStrongInnerEndClosedSet_subset_core (G : Geometry d) :
    actualStrongInnerEndClosedSet d ⊆ (actualStrongInnerEndAmbientCore G : Set (Ambient d)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  exact (actualStrongInnerEndAmbientCutoff_properties G).2.1.filter_mono
    (nhds_le_nhdsSet hx)

theorem originalSurface_subset_actualStrongInnerEndAmbientCore (G : Geometry d) :
    range (surfaceMap d) ⊆ (actualStrongInnerEndAmbientCore G : Set (Ambient d)) :=
  (originalSurface_subset_actualStrongInnerEndClosedSet d).trans
    (actualStrongInnerEndClosedSet_subset_core G)

theorem actualStrongClosedEndTube_subset_core (G : Geometry d) (side : Bool) :
    actualStrongClosedEndTube d side ⊆ (actualStrongInnerEndAmbientCore G : Set (Ambient d)) :=
  (actualStrongClosedEndTube_subset_closedSet d side).trans
    (actualStrongInnerEndClosedSet_subset_core G)

/-- Literal closed-radius inclusion at every original angle, normal vector
and nonnegative time; no compactness or eventuality of time is used. -/
theorem actualStrongInnerEndAmbientCore_originalEnd_mem (G : Geometry d) (side : Bool)
    (c : Circle) (v : KnotHolonomy.Family.KnotNormalTwoFrame.E2) (t : EndTime)
    (hv : ‖v‖ ≤ actualStrongInnerEndRadius K side) :
    originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
      actualStrongInnerEndAmbientCore G :=
  actualStrongClosedEndTube_subset_core G side
    (actualStrongClosedEndTube_originalEnd_mem d side c v t hv)

theorem actualStrongInnerEndAmbientCutoff_eq_one_on_core (G : Geometry d)
    (x : Ambient d) (hx : x ∈ actualStrongInnerEndAmbientCore G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualStrongInnerEndAmbientCutoff G x = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h : x ∈ {y : Ambient d | actualStrongInnerEndAmbientCutoff G y = 1} :=
    (interior_subset : interior {y : Ambient d | actualStrongInnerEndAmbientCutoff G y = 1} ⊆
      {y : Ambient d | actualStrongInnerEndAmbientCutoff G y = 1}) hx
  exact h

theorem actualStrongInnerEndAmbientCore_closure_subset_tsupport (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    closure (actualStrongInnerEndAmbientCore G : Set (Ambient d)) ⊆
      tsupport (actualStrongInnerEndAmbientCutoff G : Ambient d → ℝ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply subset_tsupport (actualStrongInnerEndAmbientCutoff G : Ambient d → ℝ)
  change actualStrongInnerEndAmbientCutoff G x ≠ 0
  rw [actualStrongInnerEndAmbientCutoff_eq_one_on_core G x hx]
  exact one_ne_zero

theorem actualStrongInnerEndAmbientCore_closure_subset_open (G : Geometry d) :
    closure (actualStrongInnerEndAmbientCore G : Set (Ambient d)) ⊆
      actualInnerEndAmbientOpen G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualStrongInnerEndAmbientCore_closure_subset_tsupport G).trans
    (actualStrongInnerEndAmbientCutoff_properties G).2.2

/-- Outside the original inner spatial tube the NEW cutoff vanishes on
every original end time. The old genuine U exclusion is reused literally. -/
theorem actualStrongInnerEndAmbientCutoff_eq_zero_outside_innerTube (G : Geometry d)
    (side : Bool) (p : UnitS3) (t : EndTime)
    (hp : p ∉ actualInnerSpatialEndTube K side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualStrongInnerEndAmbientCutoff G (originalEndWithZero d side (p, t)) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  by_contra hn
  have hs : originalEndWithZero d side (p, t) ∈
      tsupport (actualStrongInnerEndAmbientCutoff G : Ambient d → ℝ) :=
    subset_tsupport _ hn
  exact hp (actualInnerEndAmbientOpen_originalEnd_mem_innerTube G side p t
    ((actualStrongInnerEndAmbientCutoff_properties G).2.2 hs))

end KnotHolonomy.ContractRevision20261026.NativeActualStrongInnerEndAmbientNeighborhood
end

end

/- Exact original non-import body 2. -/
section

/-!
Actual gluing of the concrete local cone tensors on the actual supported
inner-end neighborhood of the SAME original complement. The local tensor
is chosen from an actual covering chart, and its independence and full
point/vector smoothness follow from the actual off-axis overlap theorem.
The ambient cutoff and the actual already constructed whole positive-end
background supply a concrete global positive smooth tensor. This source
does not assume any metric overlap, end agreement or joint Raw certificate.
Product equality and the final MetricData chart restriction are separate
subsequent actual obligations, not conclusions of the definitions here.
Frozen candidate: unexecuted; no SOURCE/strict/restoration/adoption credit.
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
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeLiteralConePositiveTensor NativeOpenMetricPatch NativeOriginalProductEndMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualInnerEndAmbientNeighborhood NativeActualPreferredConeOverlap
open NativeActualStrongInnerEndAmbientNeighborhood
open NativeActualPreferredBaseRestrictedNormalCharts


namespace KnotHolonomy.ContractRevision20261026.NativeActualInnerConeMetricGluing

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual supported neighborhood as an open subset of the original complement. -/
def actualInnerConeDomain (G : Geometry d) : TopologicalSpace.Opens (Complement G) :=
  ⟨(Subtype.val : Complement G → Ambient d) ⁻¹'
      (actualInnerEndAmbientOpen G : Set (Ambient d)),
    (actualInnerEndAmbientOpen G).isOpen.preimage continuous_subtype_val⟩

def actualInnerConeInclusion (G : Geometry d) : actualInnerConeDomain G → Ambient d :=
  fun q => q.val.val

theorem actualInnerConeInclusion_contMDiff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualInnerConeInclusion G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).comp
    (contMDiff_subtype_val (I := 𝓡 4) (U := actualInnerConeDomain G) (n := ∞))

theorem actualInnerConeInclusion_mfderiv_injective (G : Geometry d)
    (q : actualInnerConeDomain G) :
    letI := G.ambientCharts
    Injective (mfderiv (𝓡 4) (𝓡 4) (actualInnerConeInclusion G) q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have houter : IsImmersion (𝓡 4) (𝓡 4) ∞
      (Subtype.val : Complement G → Ambient d) :=
    IsImmersion.of_opens G.complementOpen
  have hinner : IsImmersion (𝓡 4) (𝓡 4) ∞
      (Subtype.val : actualInnerConeDomain G → Complement G) :=
    IsImmersion.of_opens (actualInnerConeDomain G)
  have hcomp : mfderiv (𝓡 4) (𝓡 4) (actualInnerConeInclusion G) q =
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q.val).comp
        (mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : actualInnerConeDomain G → Complement G) q) :=
    mfderiv_comp q
      ((contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞) q.val).mdifferentiableAt
        (by simp))
      ((contMDiff_subtype_val (I := 𝓡 4) (U := actualInnerConeDomain G) (n := ∞) q).mdifferentiableAt
        (by simp))
  rw [hcomp]
  exact (houter.mfderiv_injective (by simp) q.val).comp
    (hinner.mfderiv_injective (by simp) q)

/-- The actual covering family supplies a chart at every point of this open set. -/
theorem exists_actualInnerConeCenter (G : Geometry d) (q : actualInnerConeDomain G) :
    ∃ s : Surface d,
      actualInnerConeInclusion G q ∈ (actualPreferredRestrictedNormalChart G s).chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact actualPreferredRestrictedNormalChart_cover_realization G _
    (actualInnerEndAmbientOpen_subset_realization G q.property)

def actualInnerConeCenter (G : Geometry d) (q : actualInnerConeDomain G) : Surface d :=
  Classical.choose (exists_actualInnerConeCenter G q)

theorem actualInnerConeCenter_mem (G : Geometry d) (q : actualInnerConeDomain G) :
    actualInnerConeInclusion G q ∈
      (actualPreferredRestrictedNormalChart G (actualInnerConeCenter G q)).chart.target :=
  Classical.choose_spec (exists_actualInnerConeCenter G q)

/-- Actual inverse-chart tensor pulled back by the unchanged two open inclusions. -/
def actualInnerConeChartTensor (G : Geometry d) (nu : ℕ) (s : Surface d)
    (q : actualInnerConeDomain G) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact finiteDimensionalBilinearPullback
    (actualPreferredConeAmbientTensor G nu s (actualInnerConeInclusion G q))
    (mfderiv (𝓡 4) (𝓡 4) (actualInnerConeInclusion G) q)

theorem actualInnerConeChartTensor_apply (G : Geometry d) (nu : ℕ) (s : Surface d)
    (q : actualInnerConeDomain G) :
    letI := G.ambientCharts
    ∀ u v : TangentSpace (𝓡 4) q,
      actualInnerConeChartTensor G nu s q u v =
        actualPreferredConeAmbientTensor G nu s (actualInnerConeInclusion G q)
          (mfderiv (𝓡 4) (𝓡 4) (actualInnerConeInclusion G) q u)
          (mfderiv (𝓡 4) (𝓡 4) (actualInnerConeInclusion G) q v) := by
  letI := G.ambientCharts
  intro u v
  rfl

theorem actualInnerConeChartTensor_symmetric (G : Geometry d) (nu : ℕ) (s : Surface d)
    (q : actualInnerConeDomain G) (u v : TangentSpace (𝓡 4) q) :
    actualInnerConeChartTensor G nu s q u v = actualInnerConeChartTensor G nu s q v u := by
  letI := G.ambientCharts
  rw [actualInnerConeChartTensor_apply, actualInnerConeChartTensor_apply]
  exact actualPreferredConeAmbientTensor_symmetric G nu s _ _ _

theorem actualInnerConeChartTensor_positive (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (s : Surface d) (q : actualInnerConeDomain G)
    (hq : actualInnerConeInclusion G q ∈ (actualPreferredRestrictedNormalChart G s).chart.target)
    (v : TangentSpace (𝓡 4) q) (hv : v ≠ 0) :
    0 < actualInnerConeChartTensor G nu s q v v := by
  letI := G.ambientCharts
  rw [actualInnerConeChartTensor_apply]
  apply actualPreferredConeAmbientTensor_positive G nu hnu s _ hq q.val.property
  intro hzero
  apply hv
  apply actualInnerConeInclusion_mfderiv_injective G q
  simpa only [map_zero] using hzero

/-- Actual joint point/vector regularity for one chart on its actual overlap. -/
theorem actualInnerConeChartTensor_quadratic_contMDiffAt (G : Geometry d)
    (nu : ℕ) (s : Surface d) (q : TangentBundle (𝓡 4) (actualInnerConeDomain G))
    (hq : actualInnerConeInclusion G q.proj ∈
      (actualPreferredRestrictedNormalChart G s).chart.target) :
    ContMDiffAt (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun v : TangentBundle (𝓡 4) (actualInnerConeDomain G) =>
        actualInnerConeChartTensor G nu s v.proj v.2 v.2) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hT := (actualInnerConeInclusion_contMDiff G).contMDiff_tangentMap
    (m := ∞) (by simp)
  have h := (actualPreferredConeAmbientTensor_quadratic_contMDiffAt G nu s
    (tangentMap (𝓡 4) (𝓡 4) (actualInnerConeInclusion G) q)
    hq q.proj.val.property).comp q hT.contMDiffAt
  exact h

/-- Actual chart-selected tensor; overlap independence is proved next. -/
def actualInnerConeTensor (G : Geometry d) (nu : ℕ) (q : actualInnerConeDomain G) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  actualInnerConeChartTensor G nu (actualInnerConeCenter G q) q

theorem actualInnerConeTensor_eq_chart (G : Geometry d) (nu : ℕ)
    (s : Surface d) (q : actualInnerConeDomain G)
    (hq : actualInnerConeInclusion G q ∈ (actualPreferredRestrictedNormalChart G s).chart.target)
    (u v : TangentSpace (𝓡 4) q) :
    actualInnerConeTensor G nu q u v = actualInnerConeChartTensor G nu s q u v := by
  letI := G.ambientCharts
  unfold actualInnerConeTensor
  rw [actualInnerConeChartTensor_apply, actualInnerConeChartTensor_apply]
  exact actualPreferredConeAmbientTensor_overlap G nu s (actualInnerConeCenter G q)
    (actualInnerConeInclusion G q) hq (actualInnerConeCenter_mem G q) q.val.property _ _

theorem actualInnerConeTensor_symmetric (G : Geometry d) (nu : ℕ)
    (q : actualInnerConeDomain G) (u v : TangentSpace (𝓡 4) q) :
    actualInnerConeTensor G nu q u v = actualInnerConeTensor G nu q v u :=
  actualInnerConeChartTensor_symmetric G nu (actualInnerConeCenter G q) q u v

theorem actualInnerConeTensor_positive (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (q : actualInnerConeDomain G) (v : TangentSpace (𝓡 4) q) (hv : v ≠ 0) :
    0 < actualInnerConeTensor G nu q v v :=
  actualInnerConeChartTensor_positive G nu hnu (actualInnerConeCenter G q) q
    (actualInnerConeCenter_mem G q) v hv

/-- Local actual overlap equality makes the selected tensor jointly smooth;
no continuity of the arbitrary chart-index choice is asserted or needed. -/
theorem actualInnerConeTensor_quadratic_contMDiff (G : Geometry d) (nu : ℕ) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun v : TangentBundle (𝓡 4) (actualInnerConeDomain G) =>
        actualInnerConeTensor G nu v.proj v.2 v.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q
  let s := actualInnerConeCenter G q.proj
  have hs : actualInnerConeInclusion G q.proj ∈
      (actualPreferredRestrictedNormalChart G s).chart.target := actualInnerConeCenter_mem G q.proj
  have hc : Continuous (fun v : TangentBundle (𝓡 4) (actualInnerConeDomain G) =>
      actualInnerConeInclusion G v.proj) :=
    (actualInnerConeInclusion_contMDiff G).continuous.comp
      (FiberBundle.continuous_proj (Model 4)
        (TangentSpace (𝓡 4) : actualInnerConeDomain G → Type _))
  have hnear := hc.continuousAt.eventually
    ((actualPreferredRestrictedNormalChart G s).chart.open_target.mem_nhds hs)
  apply (actualInnerConeChartTensor_quadratic_contMDiffAt G nu s q hs).congr_of_eventuallyEq
  filter_upwards [hnear] with v hv
  exact actualInnerConeTensor_eq_chart G nu s v.proj hv v.2 v.2

/-- Polarization of the actual symmetric continuous bilinear tensor. -/
theorem actualInnerConeTensor_polarization (G : Geometry d) (nu : ℕ)
    (q : actualInnerConeDomain G) (u v : TangentSpace (𝓡 4) q) :
    actualInnerConeTensor G nu q u v =
      (actualInnerConeTensor G nu q (u + v) (u + v) -
        actualInnerConeTensor G nu q u u - actualInnerConeTensor G nu q v v) / 2 := by
  simp only [map_add, add_apply]
  rw [actualInnerConeTensor_symmetric G nu q v u]
  ring

/-- Original chart coefficients follow from joint tangent-bundle smoothness. -/
theorem actualInnerConeTensor_coefficients_smooth (G : Geometry d) (nu : ℕ)
    (q : actualInnerConeDomain G) (i j : Fin 4) :
    ContDiffOn ℝ ∞
      (fun x : Model 4 => actualInnerConeTensor G nu ((extChartAt (𝓡 4) q).symm x)
        (chartFrame q x i) (chartFrame q x j))
      (extChartAt (𝓡 4) q).target := by
  have hc (w : Model 4) : ContDiffOn ℝ ∞
      (fun x : Model 4 => actualInnerConeTensor G nu ((extChartAt (𝓡 4) q).symm x)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) q).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) q).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))
      (extChartAt (𝓡 4) q).target :=
    ((actualInnerConeTensor_quadratic_contMDiff G nu).comp_contMDiffOn
      (BoundaryConeMetric.chartPushVector_contMDiffOn q w)).contDiffOn
  have h := (((hc (EuclideanSpace.basisFun (Fin 4) ℝ i +
    EuclideanSpace.basisFun (Fin 4) ℝ j)).sub
    (hc (EuclideanSpace.basisFun (Fin 4) ℝ i))).sub
    (hc (EuclideanSpace.basisFun (Fin 4) ℝ j))).div_const 2
  apply h.congr
  intro x _
  simpa only [chartFrame, map_add, add_apply] using
    (actualInnerConeTensor_polarization G nu _ (chartFrame q x i) (chartFrame q x j))

/-- Complete actual local SmoothMetric: all four original fields are proved. -/
def actualInnerConeLocalMetric (G : Geometry d) (nu : ℕ) (hnu : 0 < nu) :
    SmoothMetric (n := 4) (actualInnerConeDomain G) where
  tensor := actualInnerConeTensor G nu
  symmetric := actualInnerConeTensor_symmetric G nu
  positive := actualInnerConeTensor_positive G nu hnu
  coefficients_smooth := actualInnerConeTensor_coefficients_smooth G nu

/-- The previously constructed ambient cutoff restricted to the SAME complement. -/
def actualInnerConeCutoff (G : Geometry d) : Complement G → ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun q => actualStrongInnerEndAmbientCutoff G q.val

theorem actualInnerConeCutoff_contMDiff (G : Geometry d) :
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (actualInnerConeCutoff G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualStrongInnerEndAmbientCutoff G).contMDiff.comp
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞))

theorem actualInnerConeCutoff_bounds (G : Geometry d) (q : Complement G) :
    actualInnerConeCutoff G q ∈ Icc (0 : ℝ) 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualStrongInnerEndAmbientCutoff_properties G).1 q.val

/-- Closed support containment persists under the actual open inclusion. -/
theorem actualInnerConeCutoff_tsupport (G : Geometry d) :
    tsupport (actualInnerConeCutoff G) ⊆ actualInnerConeDomain G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q hq
  by_contra hn
  have hnA : q.val ∉ actualInnerEndAmbientOpen G := hn
  have hnt : q.val ∉ tsupport (actualStrongInnerEndAmbientCutoff G : Ambient d → ℝ) :=
    fun h => hnA ((actualStrongInnerEndAmbientCutoff_properties G).2.2 h)
  have hz : (actualStrongInnerEndAmbientCutoff G : Ambient d → ℝ) =ᶠ[𝓝 q.val] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hnt
  have hzero : actualInnerConeCutoff G =ᶠ[𝓝 q] 0 :=
    hz.comp_tendsto
      ((continuous_subtype_val : Continuous (Subtype.val : Complement G → Ambient d)).tendsto q)
  exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hq

theorem actualInnerConeCutoff_eq_one_on_core (G : Geometry d)
    (q : Complement G) (hq : q.val ∈ actualStrongInnerEndAmbientCore G) :
    actualInnerConeCutoff G q = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualStrongInnerEndAmbientCutoff_eq_one_on_core G q.val hq

theorem actualInnerConeCutoff_eq_zero_off_domain (G : Geometry d)
    (q : Complement G) (hq : q ∉ actualInnerConeDomain G) :
    actualInnerConeCutoff G q = 0 := by
  by_contra hne
  exact hq (actualInnerConeCutoff_tsupport G (subset_tsupport _ hne))

/-- The SAME already constructed original whole-positive-end metric. -/
def actualWholeEndBackgroundMetric (G : Geometry d) (nu : ℕ) (hnu : 0 < nu) : Metric G :=
  Classical.choose (exists_originalWholePositiveEndMetricWithOriginalVectors G nu hnu)

theorem actualWholeEndBackgroundMetric_properties (G : Geometry d) (nu : ℕ)
    (hnu : 0 < nu) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Complement G) =>
        (actualWholeEndBackgroundMetric G nu hnu).tensor z.proj z.2 z.2) ∧
    ∀ (side : Bool) (p : UnitS3 × PositiveTime)
      (hp : openEndMap (d := d) side p ∉ range (surfaceMap d))
      (u v : TangentSpace ambientEndModel p),
      (actualWholeEndBackgroundMetric G nu hnu).tensor
          (endPoint G side p hp) (endVector G side p hp u) (endVector G side p hp v) =
        u.2 * v.2 + patchedConeInner (endKnot (K := K) side) (nu : ℝ)
          (endBoundaryPoint G side p hp)
          (endSpatialVector G side p hp u) (endSpatialVector G side p hp v) :=
  Classical.choose_spec (exists_originalWholePositiveEndMetricWithOriginalVectors G nu hnu)

/-- A concrete global positive smooth metric on the SAME original complement.
All cutoff, support, local-tensor and background inputs are actual G-only suppliers. -/
def actualInnerConeGlobalMetric (G : Geometry d) (nu : ℕ) (hnu : 0 < nu) : Metric G :=
  patchedOpenSmoothMetric (actualInnerConeDomain G) (actualInnerConeLocalMetric G nu hnu)
    (actualWholeEndBackgroundMetric G nu hnu)
    (actualInnerConeTensor_quadratic_contMDiff G nu)
    (actualWholeEndBackgroundMetric_properties G nu hnu).1
    (actualInnerConeCutoff G) (actualInnerConeCutoff_contMDiff G)
    (actualInnerConeCutoff_bounds G) (actualInnerConeCutoff_tsupport G)

theorem actualInnerConeGlobalMetric_quadratic_contMDiff (G : Geometry d) (nu : ℕ)
    (hnu : 0 < nu) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Complement G) =>
        (actualInnerConeGlobalMetric G nu hnu).tensor z.proj z.2 z.2) :=
  patchedOpenMetricTensor_quadratic_contMDiff
    (actualInnerConeDomain G) (actualInnerConeLocalMetric G nu hnu)
    (actualWholeEndBackgroundMetric G nu hnu)
    (actualInnerConeTensor_quadratic_contMDiff G nu)
    (actualWholeEndBackgroundMetric_properties G nu hnu).1
    (actualInnerConeCutoff G) (actualInnerConeCutoff_contMDiff G)
    (actualInnerConeCutoff_tsupport G)

/-- Literal global tensor formula, including the original actual background. -/
theorem actualInnerConeGlobalMetric_tensor (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (q : Complement G) (u v : TangentSpace (𝓡 4) q) :
    (actualInnerConeGlobalMetric G nu hnu).tensor q u v =
      (1 - actualInnerConeCutoff G q) * (actualWholeEndBackgroundMetric G nu hnu).tensor q u v +
        actualInnerConeCutoff G q *
          openMetricExtension (actualInnerConeDomain G) (actualInnerConeLocalMetric G nu hnu) q u v :=
  patchedOpenMetricTensor_apply (actualInnerConeDomain G) (actualInnerConeLocalMetric G nu hnu)
    (actualWholeEndBackgroundMetric G nu hnu) (actualInnerConeCutoff G) q u v

/-- Actual equality on the constructed core, with the real inclusion derivative. -/
theorem actualInnerConeGlobalMetric_core_inclusion (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (q : actualInnerConeDomain G) (hq : q.val.val ∈ actualStrongInnerEndAmbientCore G)
    (u v : TangentSpace (𝓡 4) q) :
    (actualInnerConeGlobalMetric G nu hnu).tensor q.val
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : actualInnerConeDomain G → Complement G) q u)
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : actualInnerConeDomain G → Complement G) q v) =
      actualInnerConeTensor G nu q u v :=
  patchedOpenMetricTensor_inclusion_pullback
    (actualInnerConeDomain G) (actualInnerConeLocalMetric G nu hnu)
    (actualWholeEndBackgroundMetric G nu hnu) (actualInnerConeCutoff G)
    q (actualInnerConeCutoff_eq_one_on_core G q.val hq) u v

/-- Outside the actual patch domain, the global tensor is the original background. -/
theorem actualInnerConeGlobalMetric_eq_background_off_domain (G : Geometry d)
    (nu : ℕ) (hnu : 0 < nu) (q : Complement G) (hq : q ∉ actualInnerConeDomain G)
    (u v : TangentSpace (𝓡 4) q) :
    (actualInnerConeGlobalMetric G nu hnu).tensor q u v =
      (actualWholeEndBackgroundMetric G nu hnu).tensor q u v :=
  patchedOpenMetricTensor_apply_of_weight_zero
    (actualInnerConeDomain G) (actualInnerConeLocalMetric G nu hnu)
    (actualWholeEndBackgroundMetric G nu hnu) (actualInnerConeCutoff G)
    q (actualInnerConeCutoff_eq_zero_off_domain G q hq) u v

end KnotHolonomy.ContractRevision20261026.NativeActualInnerConeMetricGluing
end

end

/- Exact original non-import body 3. -/
section

/-!
Actual product-end pairing of the concrete globally patched inner-cone
metric. Every tangent conversion is the derivative of the original tube,
original positive-time inclusion or actual open complement inclusion.
The local inner pairing is applied only after the actual cutoff support
forces the original spatial radius below tubeRadius/4. The original
patched annulus is therefore retained, and the final assertion holds for
ALL original positive end times, with the literal original endVector and
endSpatialVector. No MetricData field or metric/end agreement is assumed.

Frozen unexecuted candidate. The new94 and actual global-gluing parents are
pending candidates; no SOURCE/strict/restore/adoption credit is claimed.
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
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeOriginalSeamMetric NativeOriginalProductEndMetric
open NativeCanonicalEndTube NativeCanonicalEndLocalInverse NativeCanonicalEndMetricTransport
open NativeNormalMeridianTangent NativeOriginalOpenEndMetric
open NativeOpenMetricPatch NativeLiteralConePositiveTensor
open NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalEndAgreement NativeActualPreferredModelExtension
open NativeActualPreferredBaseRestrictedNormalCharts NativeActualPreferredConeOverlap
open NativeActualPreferredInnerEndMetric NativeActualPreferredOriginalEndConnectionRate
open NativeActualInnerEndAmbientNeighborhood NativeActualInnerConeMetricGluing


namespace KnotHolonomy.ContractRevision20261026.NativeActualInnerConeGlobalProductEnd

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual open seam-time inclusion has its original real derivative. -/
theorem originalSeamTime_inclusion_mfderiv (d : ImmersedDisk K) (t : SeamTime d)
    (a : TangentSpace 𝓘(ℝ, ℝ) t) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) t.val
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : SeamTime d → ℝ) t a) = a := by
  have he : (extChartAt 𝓘(ℝ, ℝ) t : SeamTime d → ℝ) =
      (Subtype.val : SeamTime d → ℝ) := rfl
  have hd := mfderiv_extChartAt_self (I := 𝓘(ℝ, ℝ)) (x := t)
  rw [he] at hd
  exact DFunLike.congr_fun hd a

/-- The existing positive-to-seam inclusion keeps its real velocity.
This uses the two actual inclusion derivatives, not a change of time sign. -/
theorem positiveTimeIntoSeam_mfderiv (d : ImmersedDisk K) (t : PositiveTime)
    (a : TangentSpace 𝓘(ℝ, ℝ) t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (positiveTimeIntoSeam d) t a = a := by
  have hf := (positiveTimeIntoSeam_contMDiff d t).mdifferentiableAt (by simp)
  have hi := ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ))
    (U := seamTimeOpen d) (n := ∞)) (positiveTimeIntoSeam d t)).mdifferentiableAt (by simp)
  have he : (Subtype.val : SeamTime d → ℝ) ∘ positiveTimeIntoSeam d =
      (Subtype.val : PositiveTime → ℝ) := rfl
  have hc := mfderiv_comp_apply t hi hf a
  rw [he] at hc
  have ha := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) t.val) hc
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) t.val
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : PositiveTime → ℝ) t a) =
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (positiveTimeIntoSeam d t).val
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : SeamTime d → ℝ)
        (positiveTimeIntoSeam d t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (positiveTimeIntoSeam d) t a)) at ha
  rw [positiveTime_inclusion_mfderiv, originalSeamTime_inclusion_mfderiv] at ha
  exact ha.symm

/-- The same original source with its actual positive time in the whole seam. -/
def originalPositiveTubeSeamParameter (d : ImmersedDisk K) :
    Source × PositiveTime → Source × SeamTime d :=
  fun z => (z.1, positiveTimeIntoSeam d z.2)

theorem originalPositiveTubeSeamParameter_contMDiff (d : ImmersedDisk K) :
    ContMDiff wholeSeamTubeModel wholeSeamTubeModel ∞
      (originalPositiveTubeSeamParameter d) :=
  contMDiff_id.prodMap (positiveTimeIntoSeam_contMDiff d)

theorem originalPositiveTubeSeamParameter_mfderiv (d : ImmersedDisk K)
    (z : Source × PositiveTime) (u : TangentSpace wholeSeamTubeModel z) :
    mfderiv wholeSeamTubeModel wholeSeamTubeModel
      (originalPositiveTubeSeamParameter d) z u = (u.1, u.2) := by
  have ht := (positiveTimeIntoSeam_contMDiff d z.2).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt sourceModel sourceModel (id : Source → Source) z.1 :=
    mdifferentiableAt_id
  have hd := DFunLike.congr_fun (mfderiv_prodMap (p := z) hs ht) u
  change mfderiv wholeSeamTubeModel wholeSeamTubeModel
      (originalPositiveTubeSeamParameter d) z u =
    (mfderiv sourceModel sourceModel (id : Source → Source) z.1 u.1,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (positiveTimeIntoSeam d) z.2 u.2) at hd
  rw [mfderiv_id, positiveTimeIntoSeam_mfderiv] at hd
  exact hd

/-- The literal original sphere/time coordinates of the tube. -/
def originalPositiveTubeBoundary (L : Representative) :
    Source × PositiveTime → UnitS3 × PositiveTime :=
  fun z => (tubeMap L z.1, z.2)

theorem originalPositiveTubeBoundary_contMDiff (L : Representative) :
    ContMDiff wholeSeamTubeModel ambientEndModel ∞ (originalPositiveTubeBoundary L) :=
  (tubeMap_contMDiff L).prodMap contMDiff_id

theorem originalPositiveTubeBoundary_mfderiv (L : Representative)
    (z : Source × PositiveTime) (u : TangentSpace wholeSeamTubeModel z) :
    mfderiv wholeSeamTubeModel ambientEndModel (originalPositiveTubeBoundary L) z u =
      (mfderiv sourceModel (𝓡 3) (tubeMap L) z.1 u.1, u.2) := by
  have hs := (tubeMap_contMDiff L z.1).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (id : PositiveTime → PositiveTime) z.2 := mdifferentiableAt_id
  have hd := DFunLike.congr_fun (mfderiv_prodMap (p := z) hs ht) u
  change mfderiv wholeSeamTubeModel ambientEndModel (originalPositiveTubeBoundary L) z u =
    (mfderiv sourceModel (𝓡 3) (tubeMap L) z.1 u.1,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : PositiveTime → PositiveTime) z.2 u.2) at hd
  rw [mfderiv_id] at hd
  exact hd

/-- Actual equality of the two original maps on every positive time. -/
theorem wholeSeamTubeMap_positive_composition (d : ImmersedDisk K) (side : Bool) :
    wholeSeamTubeMap d side ∘ originalPositiveTubeSeamParameter d =
      openEndMap (d := d) side ∘ originalPositiveTubeBoundary (endKnot (K := K) side) := by
  funext z
  change originalSeamMap d side
      (tubeMap (endKnot (K := K) side) z.1,
        seamTimeOfEndTime d (positiveTimeToEndTime z.2)) = _
  rw [originalSeamMap_nonnegative_time d side
    (tubeMap (endKnot (K := K) side) z.1, positiveTimeToEndTime z.2)]
  cases side <;> rfl

/-- The full actual joint differential factors through the original end
map and the literal tube derivative. Its time entry remains u.2 on BOTH sides. -/
theorem wholeSeamTubeMap_positive_mfderiv (G : Geometry d) (side : Bool)
    (z : Source × PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ u : TangentSpace wholeSeamTubeModel z,
      mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
          (originalPositiveTubeSeamParameter d z) (u.1, u.2) =
        mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side)
          (originalPositiveTubeBoundary (endKnot (K := K) side) z)
          (mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side)) z.1 u.1,
            u.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro u
  have hH := (wholeSeamTubeMap_contMDiff G side
    (originalPositiveTubeSeamParameter d z)).mdifferentiableAt (by simp)
  have hP := (originalPositiveTubeSeamParameter_contMDiff d z).mdifferentiableAt (by simp)
  have ho := ((original_openEnd_immersion G side).contMDiff
    (originalPositiveTubeBoundary (endKnot (K := K) side) z)).mdifferentiableAt (by simp)
  have hB := (originalPositiveTubeBoundary_contMDiff (endKnot (K := K) side) z).mdifferentiableAt
    (by simp)
  have hc := mfderiv_comp_apply z hH hP u
  rw [wholeSeamTubeMap_positive_composition, mfderiv_comp_apply z ho hB,
    originalPositiveTubeBoundary_mfderiv, originalPositiveTubeSeamParameter_mfderiv] at hc
  exact hc.symm

/-- The same native source tangent, included into the original sphere,
is exactly the actual tube differential. -/
theorem nativeTubeWholeSourceDerivative_ambient (L : Representative)
    (x : nativeTubeSourceOpen L) (u : TangentSpace sourceModel (x : Source)) :
    mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3)
        (nativeTubeParam L x) (nativeTubeWholeSourceDerivative L x u) =
      mfderiv sourceModel (𝓡 3) (tubeMap L) (x : Source) u := by
  let w := (nativeTubeSourceDerivativeEquiv L x).symm u
  have hi := ((contMDiff_subtype_val (I := 𝓡 3)
    (U := KnotHolonomy.Family.KnotComplement.complementOpen L) (n := ∞))
      (nativeTubeParam L x)).mdifferentiableAt (by simp)
  have hn := (nativeTubeParam_contMDiff L x).mdifferentiableAt (by simp)
  have ht := (tubeMap_contMDiff L (x : Source)).mdifferentiableAt (by simp)
  have hs := ((contMDiff_subtype_val (I := sourceModel)
    (U := nativeTubeSourceOpen L) (n := ∞)) x).mdifferentiableAt (by simp)
  have he : (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3) ∘
      nativeTubeParam L = tubeMap L ∘ (Subtype.val : nativeTubeSourceOpen L → Source) := rfl
  have hc := mfderiv_comp_apply x hi hn w
  rw [he, mfderiv_comp_apply x ht hs] at hc
  change mfderiv sourceModel (𝓡 3) (tubeMap L) (x : Source)
      (nativeTubeSourceDerivativeEquiv L x w) =
    mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3)
      (nativeTubeParam L x) (nativeTubeWholeSourceDerivative L x u) at hc
  have hw : nativeTubeSourceDerivativeEquiv L x w = u :=
    (nativeTubeSourceDerivativeEquiv L x).apply_symm_apply u
  rw [hw] at hc
  exact hc.symm

/-- Original endSpatialVector is the native tube tangent whenever the
literal spatial differential gives the prescribed original velocity. -/
theorem originalTubeEndSpatialVector_eq (G : Geometry d) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : PositiveTime)
    (hp : openEndMap (d := d) side (tubeMap (endKnot (K := K) side) (x : Source), t) ∉
      range (surfaceMap d))
    (u : TangentSpace ambientEndModel (tubeMap (endKnot (K := K) side) (x : Source), t))
    (w : TangentSpace sourceModel (x : Source))
    (hw : mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side)) (x : Source) w = u.1) :
    endSpatialVector G side (tubeMap (endKnot (K := K) side) (x : Source), t) hp u =
      nativeTubeWholeSourceDerivative (endKnot (K := K) side) x w := by
  change (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) →
        UnitS3) (nativeTubeParam (endKnot (K := K) side) x)).inverse u.1 = _
  apply (knotInclusion_mfderiv_isInvertible (endKnot (K := K) side)
    (nativeTubeParam (endKnot (K := K) side) x)).inverse_apply_eq.mpr
  exact ((nativeTubeWholeSourceDerivative_ambient (endKnot (K := K) side) x w).trans hw).symm

/-- The concrete local cone tensor on the ORIGINAL end velocities, on the
actual native inner tube. The whole tube differential is used before any
coordinate simplification, and the original spatial inverse is preserved. -/
theorem actualPreferredConeAmbientTensor_originalPositiveEnd_center
    (G : Geometry d) (nu : ℕ) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : PositiveTime)
    (hx : ‖x.val.2‖ ≤ tubeRadius (endKnot (K := K) side) / 4)
    (hp : openEndMap (d := d) side (tubeMap (endKnot (K := K) side) (x : Source), t) ∉
      range (surfaceMap d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let p := (tubeMap (endKnot (K := K) side) (x : Source), t)
    let s := originalEndSurfacePoint d side x.val.1 (positiveTimeToEndTime t)
    ∀ u v : TangentSpace ambientEndModel p,
      actualPreferredConeAmbientTensor G nu s (openEndMap (d := d) side p)
        (mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p u)
        (mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p v) =
      u.2 * v.2 + patchedConeInner (endKnot (K := K) side) (nu : ℝ)
        (endBoundaryPoint G side p hp)
        (endSpatialVector G side p hp u) (endSpatialVector G side p hp v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro u v
  let L := endKnot (K := K) side
  let p := (tubeMap L (x : Source), t)
  let E := (tubeMap_isLocalDiffeomorphOn L ⟨(x : Source), x.property.1⟩).mfderivToContinuousLinearEquiv
    (by simp)
  obtain ⟨a, ha⟩ := E.surjective u.1
  obtain ⟨b, hb⟩ := E.surjective v.1
  change mfderiv sourceModel (𝓡 3) (tubeMap L) (x : Source) a = u.1 at ha
  change mfderiv sourceModel (𝓡 3) (tubeMap L) (x : Source) b = v.1 at hb
  have hu := wholeSeamTubeMap_positive_mfderiv G side ((x : Source), t) (a, u.2)
  have hv := wholeSeamTubeMap_positive_mfderiv G side ((x : Source), t) (b, v.2)
  rw [ha] at hu
  rw [hb] at hv
  change mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
      ((x : Source), seamTimeOfEndTime d (positiveTimeToEndTime t)) (a, u.2) =
    mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p u at hu
  change mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
      ((x : Source), seamTimeOfEndTime d (positiveTimeToEndTime t)) (b, v.2) =
    mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p v at hv
  have hpoint : wholeSeamTubeMap d side
      ((x : Source), seamTimeOfEndTime d (positiveTimeToEndTime t)) =
      openEndMap (d := d) side p :=
    congrFun (wholeSeamTubeMap_positive_composition d side) ((x : Source), t)
  have h := actualPreferredConeAmbientTensor_originalInnerEnd_center G nu side
    (positiveTimeToEndTime t) x hx (a, u.2) (b, v.2)
  rw [hu, hv, hpoint] at h
  rw [← originalTubeEndSpatialVector_eq G side x t hp u a ha,
    ← originalTubeEndSpatialVector_eq G side x t hp v b hb] at h
  exact h

/-- The same center chart sees the original positive-time tube point;
this retains the full original tube radius, before the metric restriction. -/
theorem actualPreferredRestrictedChart_originalPositiveTube_mem (G : Geometry d)
    (side : Bool) (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : PositiveTime) :
    openEndMap (d := d) side (tubeMap (endKnot (K := K) side) (x : Source), t) ∈
      (actualPreferredRestrictedNormalChart G
        (originalEndSurfacePoint d side x.val.1 (positiveTimeToEndTime t))).chart.target := by
  let s := originalEndSurfacePoint d side x.val.1 (positiveTimeToEndTime t)
  have h := (actualPreferredChart_originalEnd_inverse_coordinates G side s x.val.1
    (positiveTimeToEndTime t) (actualPreferredRestrictedNormalChart_cover_surface G s)
    x.val.2 x.property.1).1
  have he : originalEndWithZero d side
      (tubeMap (endKnot (K := K) side) (x : Source), positiveTimeToEndTime t) =
      openEndMap (d := d) side (tubeMap (endKnot (K := K) side) (x : Source), t) := by
    cases side <;> rfl
  rw [he] at h
  exact h

/-- The actual local open-metric extension, expressed on the original
ambient inclusion derivative. The inverse chart is the actual open-subset
inclusion inverse; its chain rule is proved on its original open target. -/
theorem actualInnerConeExtension_eq_ambient (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (q : Complement G) (hq : q ∈ actualInnerConeDomain G) (s : Surface d)
    (hs : q.val ∈ (actualPreferredRestrictedNormalChart G s).chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ u v : TangentSpace (𝓡 4) q,
      openMetricExtension (actualInnerConeDomain G) (actualInnerConeLocalMetric G nu hnu)
          q u v =
        actualPreferredConeAmbientTensor G nu s q.val
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q u)
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let U := actualInnerConeDomain G
  letI : Nonempty U := ⟨⟨q, hq⟩⟩
  let H := openInclusionHomeomorph U
  have hqT : q ∈ H.target := by
    rw [openInclusionHomeomorph_target]
    exact hq
  have hpoint : actualInnerConeInclusion G (H.symm q) = q.val := by
    exact congrArg (Subtype.val : Complement G → Ambient d) (H.right_inv hqT)
  have hs' : actualInnerConeInclusion G (H.symm q) ∈
      (actualPreferredRestrictedNormalChart G s).chart.target := by
    rw [hpoint]
    exact hs
  have hinv : MDifferentiableAt (𝓡 4) (𝓡 4) H.symm q :=
    ((openInclusionHomeomorph_symm_contMDiffOn U).contMDiffAt
      (H.open_target.mem_nhds hqT)).mdifferentiableAt (by simp)
  have hinc := (actualInnerConeInclusion_contMDiff G (H.symm q)).mdifferentiableAt
    (by simp)
  have he : actualInnerConeInclusion G ∘ H.symm =ᶠ[𝓝 q]
      (Subtype.val : Complement G → Ambient d) := by
    filter_upwards [H.open_target.mem_nhds hqT] with y hy
    exact congrArg (Subtype.val : Complement G → Ambient d) (H.right_inv hy)
  have hd (u : TangentSpace (𝓡 4) q) :
      mfderiv (𝓡 4) (𝓡 4) (actualInnerConeInclusion G) (H.symm q)
          (mfderiv (𝓡 4) (𝓡 4) H.symm q u) =
        mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q u := by
    have hc := mfderiv_comp_apply q hinc hinv u
    rw [he.mfderiv_eq] at hc
    change mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q u =
      mfderiv (𝓡 4) (𝓡 4) (actualInnerConeInclusion G) (H.symm q)
        (mfderiv (𝓡 4) (𝓡 4) H.symm q u) at hc
    exact hc.symm
  intro u v
  rw [openMetricExtension_apply U (actualInnerConeLocalMetric G nu hnu) q hq]
  change actualInnerConeTensor G nu (H.symm q)
      (mfderiv (𝓡 4) (𝓡 4) H.symm q u)
      (mfderiv (𝓡 4) (𝓡 4) H.symm q v) = _
  rw [actualInnerConeTensor_eq_chart G nu s (H.symm q) hs',
    actualInnerConeChartTensor_apply, hd u, hd v, hpoint]

/-- The derivative of the original complement inclusion cancels exactly
the inverse in the original definition of endVector. -/
theorem originalEndVector_ambient_mfderiv (G : Geometry d) (side : Bool)
    (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ u : TangentSpace ambientEndModel p,
      mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d)
          (endPoint G side p hp) (endVector G side p hp u) =
        mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro u
  let q := endPoint G side p hp
  change mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q
      ((mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q).inverse
        (mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p u)) = _
  exact (inclusion_mfderiv_invertible G q).self_apply_inverse _

/-- On a literal native inner-tube endpoint, the actual extension has the
full original product pairing on the original complement end vectors. -/
theorem actualInnerConeExtension_originalPositiveTube (G : Geometry d) (nu : ℕ)
    (hnu : 0 < nu) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : PositiveTime)
    (hx : ‖x.val.2‖ ≤ tubeRadius (endKnot (K := K) side) / 4)
    (hp : openEndMap (d := d) side (tubeMap (endKnot (K := K) side) (x : Source), t) ∉
      range (surfaceMap d))
    (hq : endPoint G side (tubeMap (endKnot (K := K) side) (x : Source), t) hp ∈
      actualInnerConeDomain G)
    (u v : TangentSpace ambientEndModel (tubeMap (endKnot (K := K) side) (x : Source), t)) :
    let p := (tubeMap (endKnot (K := K) side) (x : Source), t)
    openMetricExtension (actualInnerConeDomain G) (actualInnerConeLocalMetric G nu hnu)
        (endPoint G side p hp) (endVector G side p hp u) (endVector G side p hp v) =
      u.2 * v.2 + patchedConeInner (endKnot (K := K) side) (nu : ℝ)
        (endBoundaryPoint G side p hp)
        (endSpatialVector G side p hp u) (endSpatialVector G side p hp v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  let p := (tubeMap (endKnot (K := K) side) (x : Source), t)
  let s := originalEndSurfacePoint d side x.val.1 (positiveTimeToEndTime t)
  rw [actualInnerConeExtension_eq_ambient G nu hnu (endPoint G side p hp) hq s
    (actualPreferredRestrictedChart_originalPositiveTube_mem G side x t),
    originalEndVector_ambient_mfderiv, originalEndVector_ambient_mfderiv]
  exact actualPreferredConeAmbientTensor_originalPositiveEnd_center G nu side x t hx hp u v

/-- Actual membership in the supported patch forces the ORIGINAL inner
tube; the literal original knot-complement point supplies the puncture.
Consequently the extension has the product pairing at EVERY positive end
time in the domain. No normal-coordinate or end-equality hypothesis is added. -/
theorem actualInnerConeExtension_originalPositiveEnd (G : Geometry d) (nu : ℕ)
    (hnu : 0 < nu) (side : Bool) (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d))
    (hq : endPoint G side p hp ∈ actualInnerConeDomain G)
    (u v : TangentSpace ambientEndModel p) :
    openMetricExtension (actualInnerConeDomain G) (actualInnerConeLocalMetric G nu hnu)
        (endPoint G side p hp) (endVector G side p hp u) (endVector G side p hp v) =
      u.2 * v.2 + patchedConeInner (endKnot (K := K) side) (nu : ℝ)
        (endBoundaryPoint G side p hp)
        (endSpatialVector G side p hp u) (endSpatialVector G side p hp v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rcases p with ⟨b, t⟩
  have hA : openEndMap (d := d) side (b, t) ∈ actualInnerEndAmbientOpen G := hq
  have he : originalEndWithZero d side (b, positiveTimeToEndTime t) =
      openEndMap (d := d) side (b, t) := by cases side <;> rfl
  rw [← he] at hA
  obtain ⟨z, hz, hzb⟩ := actualInnerEndAmbientOpen_originalEnd_mem_innerTube G side
    b (positiveTimeToEndTime t) hA
  have hr : ‖z.2‖ < KnotHolonomy.Dots.Development.ReferenceConnection.innerRadius
      (endKnot (K := K) side) := hz
  have hsrc : z ∈ tubeDomainOpen (endKnot (K := K) side) :=
    hr.trans ((KnotHolonomy.Dots.Development.ReferenceConnection.innerRadius_lt_outerRadius
      (endKnot (K := K) side)).trans
        (KnotHolonomy.Dots.Development.ReferenceConnection.outerRadius_lt_tubeRadius
          (endKnot (K := K) side)))
  change tubeMap (endKnot (K := K) side) z = b at hzb
  subst b
  have hn : z.2 ≠ 0 := by
    intro hzero
    apply (endBoundaryPoint G side (tubeMap (endKnot (K := K) side) z, t) hp).property
    refine ⟨z.1, ?_⟩
    have hz0 : z = (z.1, (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)) := by
      apply Prod.ext
      · rfl
      · exact hzero
    change (endKnot (K := K) side) z.1 = tubeMap (endKnot (K := K) side) z
    rw [hz0, tubeMap_zero]
  let x : nativeTubeSourceOpen (endKnot (K := K) side) := ⟨z, hsrc, hn⟩
  have hx : ‖x.val.2‖ ≤ tubeRadius (endKnot (K := K) side) / 4 := hr.le
  exact actualInnerConeExtension_originalPositiveTube G nu hnu side x t hx hp hq u v

/-- The concrete global metric satisfies the LITERAL original product
pairing for every positive time on both ends. Outside the supported patch
it is the actual original background; inside, the actual inner comparison
makes both summands the SAME prescribed patched product tensor. -/
theorem actualInnerConeGlobalMetric_originalPositiveEnd (G : Geometry d) (nu : ℕ)
    (hnu : 0 < nu) (side : Bool) (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d))
    (u v : TangentSpace ambientEndModel p) :
    (actualInnerConeGlobalMetric G nu hnu).tensor
        (endPoint G side p hp) (endVector G side p hp u) (endVector G side p hp v) =
      u.2 * v.2 + patchedConeInner (endKnot (K := K) side) (nu : ℝ)
        (endBoundaryPoint G side p hp)
        (endSpatialVector G side p hp u) (endSpatialVector G side p hp v) := by
  let q := endPoint G side p hp
  have hbg := (actualWholeEndBackgroundMetric_properties G nu hnu).2 side p hp u v
  by_cases hz : actualInnerConeCutoff G q = 0
  · rw [actualInnerConeGlobalMetric_tensor, hz]
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using hbg
  · have hq : q ∈ actualInnerConeDomain G :=
      actualInnerConeCutoff_tsupport G (subset_tsupport (actualInnerConeCutoff G) hz)
    have hlocal := actualInnerConeExtension_originalPositiveEnd G nu hnu side p hp hq u v
    rw [actualInnerConeGlobalMetric_tensor, hbg, hlocal]
    ring

end KnotHolonomy.ContractRevision20261026.NativeActualInnerConeGlobalProductEnd
end

end

/- Exact original non-import body 4. -/
section

/-!
Actual final metric charts in the constructed cutoff-one neighborhood.
The functions of the original preferred T-charts are retained literally;
only their source/target sets are restricted to the actual ambient core.
The actual F_L realization and its original full-radius/all-time end
agreement are unchanged. The final metric charts are used only where the
same global metric has the proved literal cone value.

Every original surface point is covered, and target closures stay inside
the already constructed actual ambient open set. The proof of the cone
equation uses the actual full open-inclusion derivatives and the ORIGINAL
normalChartVector. No desired metric equality is assumed.

This candidate is unexecuted. Its gluing parent is a candidate at writing.
ProductEndNormalForm, the joint original Raw choices and all remaining
operator/support/closure/Euler/intersection obligations are separate.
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
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeAdaptedChartOrientationOperations NativeGivenGeometryChartConeMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualInnerEndAmbientNeighborhood NativeActualInnerConeMetricGluing
open NativeActualStrongInnerEndAmbientNeighborhood
open NativeActualPreferredBaseRestrictedNormalCharts NativeActualPreferredModelExtension
open NativeActualPreferredConeOverlap


namespace KnotHolonomy.ContractRevision20261026.NativeActualFinalConeMetricData

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual old source intersected with the actual cutoff-one preimage. -/
def actualFinalNormalChartSource (G : Geometry d) (s : Surface d) : Set (Model 4) :=
  (actualPreferredRestrictedNormalChart G s).chart.source ∩
    (actualPreferredRestrictedNormalChart G s).chart ⁻¹'
      (actualStrongInnerEndAmbientCore G : Set (Ambient d))

theorem actualFinalNormalChartSource_isOpen (G : Geometry d) (s : Surface d) :
    IsOpen (actualFinalNormalChartSource G s) :=
  (actualPreferredRestrictedNormalChart G s).chart.isOpen_inter_preimage
    (actualStrongInnerEndAmbientCore G).isOpen

/-- The actual metric chart. Both global chart functions remain identical. -/
def actualFinalNormalChart (G : Geometry d) (s : Surface d) : AdaptedNormalChart G :=
  restrictNormalChart G (actualPreferredRestrictedNormalChart G s)
    (actualFinalNormalChartSource G s) (actualFinalNormalChartSource_isOpen G s)

theorem actualFinalNormalChart_apply (G : Geometry d) (s : Surface d) (z : Model 4) :
    (actualFinalNormalChart G s).chart z =
      (actualPreferredRestrictedNormalChart G s).chart z := rfl

theorem actualFinalNormalChart_symm_apply (G : Geometry d) (s : Surface d) (x : Ambient d) :
    (actualFinalNormalChart G s).chart.symm x =
      (actualPreferredRestrictedNormalChart G s).chart.symm x := rfl

theorem actualFinalNormalChart_source (G : Geometry d) (s : Surface d) (z : Model 4) :
    z ∈ (actualFinalNormalChart G s).chart.source ↔
      z ∈ (actualPreferredRestrictedNormalChart G s).chart.source ∧
        (actualPreferredRestrictedNormalChart G s).chart z ∈ actualStrongInnerEndAmbientCore G := by
  change (z ∈ (actualPreferredRestrictedNormalChart G s).chart.source ∧
    z ∈ (actualPreferredRestrictedNormalChart G s).chart.source ∧
      (actualPreferredRestrictedNormalChart G s).chart z ∈ actualStrongInnerEndAmbientCore G) ↔ _
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h⟩⟩

theorem actualFinalNormalChart_target_subset_preferred (G : Geometry d) (s : Surface d) :
    (actualFinalNormalChart G s).chart.target ⊆
      (actualPreferredRestrictedNormalChart G s).chart.target :=
  inter_subset_left

theorem actualFinalNormalChart_target_subset_core (G : Geometry d) (s : Surface d) :
    (actualFinalNormalChart G s).chart.target ⊆ actualStrongInnerEndAmbientCore G := by
  intro x hx
  let C := (actualPreferredRestrictedNormalChart G s).chart
  have h : C (C.symm x) ∈ actualStrongInnerEndAmbientCore G := hx.2.2
  rwa [C.right_inv hx.1] at h

/-- Closure containment is in the actual ambient topology, without compactness of ends. -/
theorem actualFinalNormalChart_target_closure_subset_open (G : Geometry d) (s : Surface d) :
    closure (actualFinalNormalChart G s).chart.target ⊆ actualInnerEndAmbientOpen G :=
  (closure_mono (actualFinalNormalChart_target_subset_core G s)).trans
    (actualStrongInnerEndAmbientCore_closure_subset_open G)

/-- Every original surface center remains in its actual selected chart. -/
theorem actualFinalNormalChart_cover_surface (G : Geometry d) (s : Surface d) :
    surfaceMap d s ∈ (actualFinalNormalChart G s).chart.target := by
  let C := actualPreferredRestrictedNormalChart G s
  have hs := actualPreferredRestrictedNormalChart_cover_surface G s
  apply restrictNormalChart_cover G C (actualFinalNormalChartSource G s)
    (actualFinalNormalChartSource_isOpen G s) s hs
  refine ⟨C.chart.map_target hs, ?_⟩
  change C.chart (C.chart.symm (surfaceMap d s)) ∈ actualStrongInnerEndAmbientCore G
  rw [C.chart.right_inv hs]
  exact originalSurface_subset_actualStrongInnerEndAmbientCore G ⟨s, rfl⟩

/-- The family covers the entire actual core, not only its surface centers. -/
theorem actualFinalNormalChart_cover_core (G : Geometry d) (x : Ambient d)
    (hx : x ∈ actualStrongInnerEndAmbientCore G) :
    ∃ s : Surface d, x ∈ (actualFinalNormalChart G s).chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := NativeActualNormalQuotientBundle.actualNormalTotalTopology G
  letI := NativeActualNormalQuotientBundle.actualNormalFiberBundle G
  letI := NativeActualNormalQuotientBundle.actualNormalVectorBundle G
  letI := NativeActualNormalQuotientBundle.actualNormalContMDiffVectorBundle G
  have hU := actualStrongInnerEndAmbientCore_closure_subset_open G (subset_closure hx)
  obtain ⟨s, hs⟩ := actualPreferredRestrictedNormalChart_cover_realization G x
    (actualInnerEndAmbientOpen_subset_realization G hU)
  refine ⟨s, hs, ?_, ?_⟩
  · exact (actualPreferredRestrictedNormalChart G s).chart.map_target hs
  · change (actualPreferredRestrictedNormalChart G s).chart
      ((actualPreferredRestrictedNormalChart G s).chart.symm x) ∈ actualStrongInnerEndAmbientCore G
    rwa [(actualPreferredRestrictedNormalChart G s).chart.right_inv hs]

/-- The original tangent frame remains literally the same derivative. -/
theorem actualFinalNormalChart_frame (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    ∀ i : Fin 2,
      chartNormalFrame G (actualFinalNormalChart G s) p i =
        chartNormalFrame G (actualPreferredRestrictedNormalChart G s) p i := by
  letI := G.ambientCharts
  intro i
  rfl

/-- The original derivative-defined end transition function also stays identical. -/
theorem actualFinalNormalChart_endNormalTransition (G : Geometry d) (s : Surface d)
    (side : Bool) :
    endNormalTransitionInFrame G (actualFinalNormalChart G s)
        (originalEndTube (d := d)) side =
      endNormalTransitionInFrame G (actualPreferredRestrictedNormalChart G s)
        (originalEndTube (d := d)) side := rfl

/-- Surjectivity of the actual open inclusion derivative follows from its
proved immersion and the equal original tangent dimensions. -/
theorem actualInnerConeDomain_inclusion_mfderiv_surjective (G : Geometry d)
    (q : actualInnerConeDomain G) :
    Surjective (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : actualInnerConeDomain G → Complement G) q) := by
  have hi : IsImmersion (𝓡 4) (𝓡 4) ∞
      (Subtype.val : actualInnerConeDomain G → Complement G) :=
    IsImmersion.of_opens (actualInnerConeDomain G)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (TangentSpace (𝓡 4) q) =
      Module.finrank ℝ (TangentSpace (𝓡 4) q.val) from rfl)
    (f := (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : actualInnerConeDomain G → Complement G) q).toLinearMap)).mp
    (hi.mfderiv_injective (by simp) q)

/-- Actual core metric equation on arbitrary original complement tangent vectors. -/
theorem actualInnerConeGlobalMetric_core_chart (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (s : Surface d) (q : Complement G)
    (hcore : q.val ∈ actualStrongInnerEndAmbientCore G)
    (hchart : q.val ∈ (actualPreferredRestrictedNormalChart G s).chart.target) :
    letI := G.ambientCharts
    ∀ u v : TangentSpace (𝓡 4) q,
      (actualInnerConeGlobalMetric G nu hnu).tensor q u v =
        actualPreferredConeAmbientTensor G nu s q.val
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q u)
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro u v
  have hq : q ∈ actualInnerConeDomain G :=
    actualStrongInnerEndAmbientCore_closure_subset_open G (subset_closure hcore)
  let qU : actualInnerConeDomain G := ⟨q, hq⟩
  let D := mfderiv (𝓡 4) (𝓡 4)
    (Subtype.val : actualInnerConeDomain G → Complement G) qU
  obtain ⟨u', hu⟩ := actualInnerConeDomain_inclusion_mfderiv_surjective G qU u
  obtain ⟨v', hv⟩ := actualInnerConeDomain_inclusion_mfderiv_surjective G qU v
  have hcomp (w : TangentSpace (𝓡 4) qU) :
      mfderiv (𝓡 4) (𝓡 4) (actualInnerConeInclusion G) qU w =
        mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q (D w) := by
    exact mfderiv_comp_apply qU
      ((contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiableAt
        (by simp))
      ((contMDiff_subtype_val (I := 𝓡 4) (U := actualInnerConeDomain G) (n := ∞)).mdifferentiableAt
        (by simp)) w
  calc
    (actualInnerConeGlobalMetric G nu hnu).tensor q u v =
        (actualInnerConeGlobalMetric G nu hnu).tensor q (D u') (D v') := by rw [hu, hv]
    _ = actualInnerConeTensor G nu qU u' v' :=
      actualInnerConeGlobalMetric_core_inclusion G nu hnu qU hcore u' v'
    _ = actualInnerConeChartTensor G nu s qU u' v' :=
      actualInnerConeTensor_eq_chart G nu s qU hchart u' v'
    _ = actualPreferredConeAmbientTensor G nu s q.val
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q u)
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) := by
      rw [actualInnerConeChartTensor_apply, hcomp, hcomp, hu, hv]
      rfl

/-- The inverse derivative composed with the actual inclusion is the original
coordinate derivative. Both chart inverse functions are unchanged globally. -/
theorem actualFinalChart_inverseDerivative_inclusion (G : Geometry d) (s : Surface d)
    (q : Complement G) (hq : q.val ∈ (actualFinalNormalChart G s).chart.target) :
    letI := G.ambientCharts
    ∀ u : TangentSpace (𝓡 4) q,
      actualPreferredConeInverseDerivative G s q.val
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q u) =
      originalChartCoordinateDerivative G (actualFinalNormalChart G s) q u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualFinalNormalChart G s
  have hi := (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hq)).mdifferentiableAt
    (by simp)
  have hinc : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : Complement G → Ambient d) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞) q).mdifferentiableAt
      (by simp)
  intro u
  have h := mfderiv_comp_apply q hi hinc u
  have h' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm q.val)) h
  exact h'.symm

/-- Literal cone equality on the ORIGINAL normalChartVector of the actual final chart. -/
theorem actualInnerConeGlobalMetric_finalNormalChart (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (s : Surface d) (z : Model 4) (hz : z ∈ (actualFinalNormalChart G s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u v : Model 4) :
    (actualInnerConeGlobalMetric G nu hnu).tensor
      (normalChartPoint G (actualFinalNormalChart G s) z hz hn)
      (normalChartVector G (actualFinalNormalChart G s) z hz hn u)
      (normalChartVector G (actualFinalNormalChart G s) z hz hn v) =
      coneTensor nu (actualPreferredWholeModelMetric G s)
        (actualRelativeConnectionWholeModel G s) z u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualFinalNormalChart G s
  let q := normalChartPoint G C z hz hn
  have hq : q.val ∈ C.chart.target := C.chart.map_source hz
  have hcore := actualFinalNormalChart_target_subset_core G s hq
  have hchart := actualFinalNormalChart_target_subset_preferred G s hq
  rw [actualInnerConeGlobalMetric_core_chart G nu hnu s q hcore hchart,
    actualPreferredConeAmbientTensor_apply,
    actualFinalChart_inverseDerivative_inclusion G s q hq,
    actualFinalChart_inverseDerivative_inclusion G s q hq]
  change actualPreferredConeTensor G nu s (originalChartCoordinates G C q)
    (originalChartCoordinateDerivative G C q (normalChartVector G C z hz hn u))
    (originalChartCoordinateDerivative G C q (normalChartVector G C z hz hn v)) = _
  rw [originalChartCoordinateDerivative_normalChartVector,
    originalChartCoordinateDerivative_normalChartVector,
    originalChartCoordinates_normalChartPoint]
  rfl

/-- All four actual choices in the ORIGINAL MetricData structure. -/
def actualInnerConeMetricData (G : Geometry d) (nu : ℕ) (hnu : 0 < nu) : MetricData G where
  metric := actualInnerConeGlobalMetric G nu hnu
  normalCharts := actualFinalNormalChart G
  surfaceMetrics := actualPreferredWholeModelMetric G
  normalConnections := actualRelativeConnectionWholeModel G

/-- The ORIGINAL ConeNormalForm with all centers and all actual off-axis
chart points. The product-end obligation is proved separately for this same metric. -/
theorem actualInnerConeMetricData_coneNormalForm (G : Geometry d) (nu : ℕ) (hnu : 0 < nu) :
    ConeNormalForm G nu (actualInnerConeMetricData G nu hnu) := by
  refine ⟨actualFinalNormalChart_cover_surface G, actualRelativeConnectionWholeModel_contDiff G, ?_⟩
  exact actualInnerConeGlobalMetric_finalNormalChart G nu hnu

end KnotHolonomy.ContractRevision20261026.NativeActualFinalConeMetricData
end

end

/- Exact original non-import body 5. -/
section

/-!
The literal original MetricConditions on ONE actually constructed MetricData.
The global metric, final normal charts, whole-model base metrics and corrected
connection coefficients are exactly the same choices in both original forms.
The product theorem below retains the original contract's 1<t quantifier;
its concrete supplier was constructed on every positive time. No free end
metric, additional cone/product hypothesis, Raw or existence conclusion for
the remaining geometry is introduced by this small assembly.

This candidate has not been executed. Its candidate parents require actual
SOURCE, all-owned strict audit and same-source gates before qualification.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261026
open NativeActualFinalConeMetricData NativeActualInnerConeGlobalProductEnd


namespace KnotHolonomy.ContractRevision20261026.NativeActualOriginalMetricGoal

variable {K : Representative} {d : ImmersedDisk K}

/-- The original product form on the SAME metric used in the original cone form. -/
theorem actualInnerConeMetricData_productEndNormalForm
    (G : Geometry d) (nu : ℕ) (hnu : 0 < nu) :
    ProductEndNormalForm G nu (actualInnerConeMetricData G nu hnu) := by
  intro side p ht hp u v
  exact actualInnerConeGlobalMetric_originalPositiveEnd G nu hnu side p hp u v

/-- All original metric conjuncts, with the actual positive cone integer. -/
theorem actualInnerConeMetricData_metricConditions
    (G : Geometry d) (nu : ℕ) (hnu : 0 < nu) :
    MetricConditions G nu (actualInnerConeMetricData G nu hnu) :=
  ⟨hnu, actualInnerConeMetricData_coneNormalForm G nu hnu,
    actualInnerConeMetricData_productEndNormalForm G nu hnu⟩

/-- Actual existential metric supplier, without assuming either target normal form. -/
theorem actualOriginalMetricGoal (G : Geometry d) (nu : ℕ) (hnu : 0 < nu) :
    MetricGoal G nu :=
  ⟨actualInnerConeMetricData G nu hnu,
    actualInnerConeMetricData_metricConditions G nu hnu⟩

end KnotHolonomy.ContractRevision20261026.NativeActualOriginalMetricGoal
end

end
