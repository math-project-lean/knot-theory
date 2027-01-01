import KnotHolonomy.ContractRevision20261025.NativeGivenGeometryEndMetricBundle
import KnotHolonomy.Family.KnotTubeRadiusExtension
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import KnotHolonomy.ContractRevision20261025.NativeActualNormalNormalizationBundle
import KnotHolonomy.Dots.Development.FlatCorrespondence.OpenIntervalCoordinates
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
Exact70 assembly of the original SOURCE-tested relative-end prerequisites55
and the SOURCE-tested actual open-time tangent transport15. Their entire
post-import bodies, original namespaces, absence guards, options and local
scopes are retained verbatim inside separate outer anonymous sections.
The earlier55 physical candidate has never been qualified. Only this new
combined physical owner may be qualified; no separate55 or15 owner is claimed.
This assembly supplies no relative ambient transport, prescribed-end flow,
tubular map, cone-metric comparison, or joint Raw construction.
-/

/- Exact complete post-import component 1: 55 original roots. -/
section

/-!
Exact55 prerequisites for later original relative-end geometry: the actual
whole-seam tube coordinates31, actual circle tangent transport8, and exact
positive normalizer interpolation16. All three original post-import bodies,
public names, local scopes and options are retained. Each has only SOURCE
diagnostic success; this new combined physical owner is not yet executed.
No relative K, actual end quotient identification L, end-compatible normal
lift/flow, cone metric agreement or joint Raw is supplied by this assembly.
-/

/- Exact selected physical body 1: NativeActualWholeSeamTubeBundle. -/
section

/-!
Exact two-body research assembly for the actual closed original end tube and
its whole-seam coordinates. Original public names, complete post-import
bodies, signs, domains and source-local options are preserved. The first
leaf has SOURCE-only success; the second and this physical owner have not
been compiled. No relative transport, ambient normal tube or joint cone/end
construction is supplied by this assembly.
-/

-- Exact source body 1: KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion
section

/-!
Actual closed regions on the original nonnegative ends, contained in open
tube regions of the original whole seams.  The fixed closed knot-tube radius
is retained; its already proved strictly larger radius supplies room on the
spatial side, and the actual negative seam supplies room at time zero.

Closedness comes from the actual quotient collapse and the compact closed
disk source.  No compactness or properness of an infinite end is assumed.
These regions are a concrete supplier for a future relative construction.
They do not construct a relative tangent transport, a new normal lift, a
flow, a global tubular map, or cone/end-compatible joint data.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.closedEndTubeBoundary,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.closedEndTubeBoundary_continuous,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.actualClosedEndTube,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.actualClosedEndTube_eq_range,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.actualClosedEndTube_isClosed,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.actualWholeSeamTubeOpen,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.actualWholeSeamTubeOpen_subset_seam,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.actualClosedEndTube_subset_wholeSeamTube,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.actualClosedEndTube_zero_mem,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.actualClosedEndTube_positive_zero_mem,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.actualWholeSeamTubeOpen_disjoint,
    `KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion.actualClosedEndTube_disjoint
  ] do
    if env.contains name then
      throwError "Actual closed end-tube region declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion

variable {K : Representative} {d : ImmersedDisk K}

/-- The original boundary over the actual fixed closed knot tube. -/
def closedEndTubeBoundary (d : ImmersedDisk K) (side : Bool) :
    ClosedTubeSource (endKnot (K := K) side) → AmbientBoundary d :=
  fun p => originalEndBoundary d side (closedTubeMap (endKnot (K := K) side) p)

theorem closedEndTubeBoundary_continuous (d : ImmersedDisk K) (side : Bool) :
    Continuous (fun p => (closedEndTubeBoundary d side p).val) :=
  (originalEndBoundary_continuous d side).comp
    (closedTubeMap_continuous (endKnot (K := K) side))

/-- Exactly the collapse preimage of the compact, actual closed tube image
in the original boundary.  Its time coordinate is unrestricted in EndTime. -/
def actualClosedEndTube (d : ImmersedDisk K) (side : Bool) : Set (Ambient d) :=
  KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage.attachCollapse
    (AmbientBoundary d) ⁻¹'
    range (fun p => (closedEndTubeBoundary d side p).val)

theorem actualClosedEndTube_eq_range (d : ImmersedDisk K) (side : Bool) :
    actualClosedEndTube d side =
      range (fun p : ClosedTubeSource (endKnot (K := K) side) × EndTime =>
        originalEndWithZero d side (closedTubeMap (endKnot (K := K) side) p.1, p.2)) := by
  exact attachCollapse_preimage_boundary_range (AmbientBoundary d)
    (closedEndTubeBoundary d side)

/-- Compactness is used only for the closed disk times the source circle;
the nonnegative time factor is not asserted compact. -/
theorem actualClosedEndTube_isClosed (d : ImmersedDisk K) (side : Bool) :
    IsClosed (actualClosedEndTube d side) :=
  (isCompact_range (closedEndTubeBoundary_continuous d side)).isClosed.preimage
    (attachCollapse_continuous (AmbientBoundary d))

/-- Actual larger knot-tube image times the whole original seam time.
The larger radius is the existing proved extension, not a changed selected
radius or a new tubular-neighborhood premise. -/
def actualWholeSeamTubeOpen (G : Geometry d) (side : Bool) :
    TopologicalSpace.Opens (Ambient d) :=
  ⟨originalSeamMap d side ''
      ((extendedImageOpen (endKnot (K := K) side) : Set UnitS3) ×ˢ
        (univ : Set (SeamTime d))),
    (original_seam_openEmbedding G side).isOpenMap _
      ((extendedImageOpen (endKnot (K := K) side)).isOpen.prod isOpen_univ)⟩

theorem actualWholeSeamTubeOpen_subset_seam (G : Geometry d) (side : Bool) :
    (actualWholeSeamTubeOpen G side : Set (Ambient d)) ⊆ originalSeamOpen G side := by
  rintro q ⟨p, hp, rfl⟩
  exact ⟨p, rfl⟩

/-- The closed nonnegative tube has genuine open room at its radial edge
and at time zero, in the SAME seam without shifting its time coordinate. -/
theorem actualClosedEndTube_subset_wholeSeamTube (G : Geometry d) (side : Bool) :
    actualClosedEndTube d side ⊆ actualWholeSeamTubeOpen G side := by
  rw [actualClosedEndTube_eq_range]
  rintro q ⟨⟨p, t⟩, rfl⟩
  refine ⟨(closedTubeMap (endKnot (K := K) side) p, seamTimeOfEndTime d t),
    ⟨?_, mem_univ _⟩, ?_⟩
  · change tubeMap (endKnot (K := K) side) (p : Source) ∈
      tubeMap (endKnot (K := K) side) ''
        (extendedDomainOpen (endKnot (K := K) side) : Set Source)
    refine ⟨(p : Source), ?_, rfl⟩
    change ‖(p : Source).2‖ < extendedRadius (endKnot (K := K) side)
    exact lt_of_le_of_lt p.property (tubeRadius_lt_extendedRadius _)
  · exact originalSeamMap_nonnegative_time d side
      (closedTubeMap (endKnot (K := K) side) p, t)

/-- Every original axial end point is retained, including time zero. -/
theorem actualClosedEndTube_zero_mem (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : EndTime) :
    originalEndWithZero d side (endKnot (K := K) side c, t) ∈
      actualClosedEndTube d side := by
  rw [actualClosedEndTube_eq_range]
  let p : ClosedTubeSource (endKnot (K := K) side) :=
    ⟨(c, (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)), by
      change ‖(0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)‖ ≤ tubeRadius (endKnot (K := K) side)
      simpa only [norm_zero] using (tubeRadius_pos (endKnot (K := K) side)).le⟩
  refine ⟨(p, t), ?_⟩
  change originalEndWithZero d side
      (tubeMap (endKnot (K := K) side) (c, 0), t) = _
  rw [tubeMap_zero]

/-- Every strictly positive original end time is covered; no tail cutoff
or time translation occurs in this membership statement. -/
theorem actualClosedEndTube_positive_zero_mem (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : PositiveTime) :
    openEndMap (d := d) side (endKnot (K := K) side c, t) ∈
      actualClosedEndTube d side := by
  have h := actualClosedEndTube_zero_mem d side c (positiveTimeToEndTime t)
  cases side <;> exact h

theorem actualWholeSeamTubeOpen_disjoint (G : Geometry d) :
    Disjoint (actualWholeSeamTubeOpen G true : Set (Ambient d))
      (actualWholeSeamTubeOpen G false : Set (Ambient d)) := by
  apply Set.disjoint_left.mpr
  intro q ho hi
  exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d)
    (actualWholeSeamTubeOpen_subset_seam G true ho)
    (actualWholeSeamTubeOpen_subset_seam G false hi)

theorem actualClosedEndTube_disjoint (G : Geometry d) :
    Disjoint (actualClosedEndTube d true) (actualClosedEndTube d false) :=
  (actualWholeSeamTubeOpen_disjoint G).mono
    (actualClosedEndTube_subset_wholeSeamTube G true)
    (actualClosedEndTube_subset_wholeSeamTube G false)

end KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion

end
end

-- Exact source body 2: KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
section

/-!
Actual coordinates on the whole original seam around the original knot tube.
The existing extended knot-tube homeomorphism is composed with the SAME
completion's existing whole-seam homeomorphism.  The source is the actual
extended radial domain times the original SeamTime; the target is exactly
the open tube region already constructed around the closed nonnegative end.

Both inverse smoothness and the derivative equivalence are proved from the
existing actual local inverses.  This does not assume or construct a tubular
map for the global surface normal bundle.  No relative tangent transport,
end-compatible normal lift, auxiliary metric, flow or joint cone/end data is
claimed.  In particular, the compact-branch time remains the original -t
inside originalSeamMap and is never shifted or reflected here.

This source is outside the frozen Source018 selection.  Its ClosedEndRegion
dependency is a reviewed but unqualified research source, so no native or
qualification success is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTubeModel,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTubeMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTubeMap_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.extendedTubeInverse_contMDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTubeHomeomorph,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTubeHomeomorph_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTubeHomeomorph_source,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTubeHomeomorph_target,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTubeHomeomorph_symm_contMDiffOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTube_isLocalDiffeomorphAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTubeDifferentialEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTubeDifferentialEquiv_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTube_mfderiv_bijective,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTube_axis_mem_source,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTube_surface_iff,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTube_closed_end_subset_target,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTube_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTube_nonnegative_time,
    `KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates.wholeSeamTube_positive_time
  ] do
    if env.contains name then
      throwError "Actual whole-seam tube-coordinate declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates

variable {K : Representative} {d : ImmersedDisk K}

/-- The unchanged circle/normal source model with the actual real time model. -/
abbrev wholeSeamTubeModel := sourceModel.prod 𝓘(ℝ, ℝ)

/-- The literal original tube followed by the literal original whole seam. -/
def wholeSeamTubeMap (d : ImmersedDisk K) (side : Bool)
    (p : Source × SeamTime d) : Ambient d :=
  originalSeamMap d side (tubeMap (endKnot (K := K) side) p.1, p.2)

theorem wholeSeamTubeMap_contMDiff (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff wholeSeamTubeModel (𝓡 4) ∞ (wholeSeamTubeMap d side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (original_seam_immersion G side).contMDiff.comp
    ((tubeMap_contMDiff (endKnot (K := K) side)).prodMap contMDiff_id)

/-- The chosen extended tube inverse is locally the SAME already proved
local inverse of tubeMap.  No inverse-function theorem is repeated. -/
theorem extendedTubeInverse_contMDiffOn (L : Representative) :
    ContMDiffOn (𝓡 3) sourceModel ∞
      (extendedTubularHomeomorph L).symm
      (extendedTubularHomeomorph L).target := by
  intro y hy
  let E := extendedTubularHomeomorph L
  have hs : E.symm y ∈ extendedDomainOpen L := E.map_target hy
  let h := tubeMap_isLocalDiffeomorphOn_extended L ⟨E.symm y, hs⟩
  have hT : tubeMap L (E.symm y) = y := E.right_inv hy
  have hi : ContMDiffAt (𝓡 3) sourceModel ∞ h.localInverse y :=
    (congrArg (fun p : UnitS3 =>
      ContMDiffAt (𝓡 3) sourceModel ∞ h.localInverse p) hT).mp
      h.contMDiffAt_localInverse
  have hE : ContinuousAt E.symm y :=
    E.continuousOn_symm.continuousAt (E.open_target.mem_nhds hy)
  have hn : ∀ᶠ z in 𝓝 y, E.symm z ∈ h.localInverse.target :=
    hE.preimage_mem_nhds
      (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have he : E.symm =ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hn, E.open_target.mem_nhds hy] with z hz ht
    have hzT : tubeMap L (E.symm z) = z := E.right_inv ht
    have hl := h.localInverse_left_inv hz
    rw [hzT] at hl
    exact hl.symm
  exact (hi.congr_of_eventuallyEq he).contMDiffWithinAt

/-- Actual partial homeomorphism; only composition of two supplied maps. -/
def wholeSeamTubeHomeomorph (G : Geometry d) (side : Bool) :
    OpenPartialHomeomorph (Source × SeamTime d) (Ambient d) :=
  ((extendedTubularHomeomorph (endKnot (K := K) side)).prod
    (OpenPartialHomeomorph.refl (SeamTime d))).trans
      (originalSeamHomeomorph G side)

theorem wholeSeamTubeHomeomorph_apply (G : Geometry d) (side : Bool)
    (p : Source × SeamTime d) :
    wholeSeamTubeHomeomorph G side p = wholeSeamTubeMap d side p := rfl

theorem wholeSeamTubeHomeomorph_source (G : Geometry d) (side : Bool) :
    (wholeSeamTubeHomeomorph G side).source =
      (extendedDomainOpen (endKnot (K := K) side) : Set Source) ×ˢ
        (univ : Set (SeamTime d)) := by
  simp only [wholeSeamTubeHomeomorph, OpenPartialHomeomorph.trans_source,
    originalSeamHomeomorph_source, preimage_univ, inter_univ,
    OpenPartialHomeomorph.prod_source, extendedTubularHomeomorph_source,
    OpenPartialHomeomorph.refl_source]

/-- Exact target, including the negative seam and radial extension. -/
theorem wholeSeamTubeHomeomorph_target (G : Geometry d) (side : Bool) :
    (wholeSeamTubeHomeomorph G side).target = actualWholeSeamTubeOpen G side := by
  rw [wholeSeamTubeHomeomorph, OpenPartialHomeomorph.trans_target'',
    originalSeamHomeomorph_source, univ_inter, OpenPartialHomeomorph.prod_target,
    OpenPartialHomeomorph.refl_target, extendedTubularHomeomorph_target]
  rfl

/-- Both component inverses are smooth on exactly their original targets. -/
theorem wholeSeamTubeHomeomorph_symm_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) wholeSeamTubeModel ∞
      (wholeSeamTubeHomeomorph G side).symm
      (wholeSeamTubeHomeomorph G side).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let B := (extendedTubularHomeomorph (endKnot (K := K) side)).prod
    (OpenPartialHomeomorph.refl (SeamTime d))
  let H := originalSeamHomeomorph G side
  have hId : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (id : SeamTime d → SeamTime d) univ := contMDiffOn_id
  have hB : ContMDiffOn ambientEndModel wholeSeamTubeModel ∞ B.symm B.target := by
    simpa only [B, ambientEndModel, wholeSeamTubeModel, Prod.map_def,
      OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_target,
      OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_target, OpenPartialHomeomorph.prod_apply,
      OpenPartialHomeomorph.refl_apply, Function.id_def] using
      (extendedTubeInverse_contMDiffOn (endKnot (K := K) side)).prodMap hId
  change ContMDiffOn (𝓡 4) wholeSeamTubeModel ∞
    (B.symm ∘ H.symm) (H.target ∩ H.symm ⁻¹' B.target)
  exact hB.comp ((originalSeamHomeomorph_symm_contMDiffOn G side).mono
    inter_subset_left) inter_subset_right

/-- The actual composed map is a local diffeomorphism throughout the
already constructed source; no desired tubular-map assumption is used. -/
theorem wholeSeamTube_isLocalDiffeomorphAt (G : Geometry d) (side : Bool)
    (p : Source × SeamTime d)
    (hp : p.1 ∈ extendedDomainOpen (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsLocalDiffeomorphAt wholeSeamTubeModel (𝓡 4) ∞
      (wholeSeamTubeMap d side) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H := wholeSeamTubeHomeomorph G side
  let Φ : PartialDiffeomorph wholeSeamTubeModel (𝓡 4)
      (Source × SeamTime d) (Ambient d) ∞ :=
    { H.toPartialEquiv with
      open_source := H.open_source
      open_target := H.open_target
      contMDiffOn_toFun := (wholeSeamTubeMap_contMDiff G side).contMDiffOn
      contMDiffOn_invFun := wholeSeamTubeHomeomorph_symm_contMDiffOn G side }
  refine ⟨Φ, ?_, ?_⟩
  · change p ∈ (wholeSeamTubeHomeomorph G side).source
    rw [wholeSeamTubeHomeomorph_source]
    exact ⟨hp, mem_univ _⟩
  · intro q hq
    rfl

/-- The genuine derivative, with its inverse in the original tangent topology. -/
def wholeSeamTubeDifferentialEquiv (G : Geometry d) (side : Bool)
    (p : Source × SeamTime d)
    (hp : p.1 ∈ extendedDomainOpen (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentSpace wholeSeamTubeModel p ≃L[ℝ]
      TangentSpace (𝓡 4) (wholeSeamTubeMap d side p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (wholeSeamTube_isLocalDiffeomorphAt G side p hp).mfderivToContinuousLinearEquiv
    (by simp)

theorem wholeSeamTubeDifferentialEquiv_apply (G : Geometry d) (side : Bool)
    (p : Source × SeamTime d)
    (hp : p.1 ∈ extendedDomainOpen (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace wholeSeamTubeModel p,
      wholeSeamTubeDifferentialEquiv G side p hp v =
        mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side) p v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rfl

theorem wholeSeamTube_mfderiv_bijective (G : Geometry d) (side : Bool)
    (p : Source × SeamTime d)
    (hp : p.1 ∈ extendedDomainOpen (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Bijective (mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (wholeSeamTubeDifferentialEquiv G side p hp).bijective

theorem wholeSeamTube_axis_mem_source (G : Geometry d) (side : Bool)
    (c : Circle) (t : SeamTime d) :
    ((c, (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)), t) ∈ (wholeSeamTubeHomeomorph G side).source := by
  rw [wholeSeamTubeHomeomorph_source]
  refine ⟨?_, mem_univ _⟩
  change ‖(0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)‖ < extendedRadius (endKnot (K := K) side)
  simpa only [norm_zero] using extendedRadius_pos (endKnot (K := K) side)

/-- Actual full surface preimage, not just inclusion of the parametrized
surface. The original completion's full seam preimage excludes extra sheets. -/
theorem wholeSeamTube_surface_iff (G : Geometry d) (side : Bool)
    (p : Source × SeamTime d)
    (hp : p.1 ∈ extendedDomainOpen (endKnot (K := K) side)) :
    wholeSeamTubeMap d side p ∈ range (surfaceMap d) ↔ p.1.2 = 0 := by
  change (tubeMap (endKnot (K := K) side) p.1, p.2) ∈
    (originalSeamMap d side) ⁻¹' range (surfaceMap d) ↔ _
  rw [original_seam_surface_preimage G side]
  change tubeMap (endKnot (K := K) side) p.1 ∈
    range (endKnot (K := K) side) ↔ _
  constructor
  · rintro ⟨c, hc⟩
    have hz : (c, (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)) ∈ extendedDomainOpen (endKnot (K := K) side) := by
      change ‖(0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)‖ < extendedRadius (endKnot (K := K) side)
      simpa only [norm_zero] using extendedRadius_pos (endKnot (K := K) side)
    have ht : tubeMap (endKnot (K := K) side) p.1 =
        tubeMap (endKnot (K := K) side) (c, 0) :=
      hc.symm.trans (tubeMap_zero (endKnot (K := K) side) c).symm
    exact congrArg Prod.snd (tubeMap_injOn_extended (endKnot (K := K) side) hp hz ht)
  · intro hz
    have he : p.1 = (p.1.1, (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)) := Prod.ext rfl hz
    rw [he, tubeMap_zero]
    exact mem_range_self _

theorem wholeSeamTube_closed_end_subset_target (G : Geometry d) (side : Bool) :
    actualClosedEndTube d side ⊆ (wholeSeamTubeHomeomorph G side).target := by
  rw [wholeSeamTubeHomeomorph_target]
  exact actualClosedEndTube_subset_wholeSeamTube G side

theorem wholeSeamTube_zero (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : SeamTime d) :
    wholeSeamTubeMap d side ((c, (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2)), t) =
      originalSeamMap d side (endKnot (K := K) side c, t) := by
  change originalSeamMap d side (tubeMap (endKnot (K := K) side) (c, 0), t) = _
  rw [tubeMap_zero]

/-- Exact original nonnegative time, without a shift or compression. -/
theorem wholeSeamTube_nonnegative_time (d : ImmersedDisk K) (side : Bool)
    (x : Source) (t : EndTime) :
    wholeSeamTubeMap d side (x, seamTimeOfEndTime d t) =
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) x, t) :=
  originalSeamMap_nonnegative_time d side (tubeMap (endKnot (K := K) side) x, t)

/-- In particular every positive-time tube is the original open end map. -/
theorem wholeSeamTube_positive_time (d : ImmersedDisk K) (side : Bool)
    (x : Source) (t : PositiveTime) :
    wholeSeamTubeMap d side
      (x, seamTimeOfEndTime d (positiveTimeToEndTime t)) =
      openEndMap (d := d) side (tubeMap (endKnot (K := K) side) x, t) := by
  have h := wholeSeamTube_nonnegative_time d side x (positiveTimeToEndTime t)
  cases side <;> exact h

end KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates

end
end


end

/- Exact selected physical body 2: NativeActualCircleTangentTransport. -/
section

/-!
Actual transport between the tangent spaces of the original circle, using
the already proved angular vector and its actual angular-rate covector.
This supplies the circle factor of a later relative transport in the
original circle/normal/time tube source. It neither chooses a tangent norm
nor treats unrelated model-space tangent casts as geometric transport.

All identities and smooth evaluation below use existing original circle
geometry. No actual ambient K_end, relative K, flow, normal tubular map,
metric, connection or joint Raw is supplied by this small source.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.DiagramEquivalence

attribute [local instance] Complex.finrank_real_complex_fact

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport.circleTangentTransport,
    `KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport.circleTangentTransport_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport.circleTangentTransport_self,
    `KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport.circleTangentTransport_comp,
    `KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport.circleTangentTransport_angular,
    `KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport.circleTangentTransportEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport.circleTangentTransportEquiv_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport.circleTangentTransport_evaluation_contMDiff
  ] do
    if env.contains name then
      throwError "Actual circle tangent-transport declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport

/-- The actual angular rate at c is carried to the actual angular vector at d. -/
def circleTangentTransport (c d : Circle) :
    TangentSpace (𝓡 1) c →L[ℝ] TangentSpace (𝓡 1) d :=
  (tubeLongitudeForm c).smulRight (DiagramReparametrization.angularDirection d)

theorem circleTangentTransport_apply (c d : Circle) (u : TangentSpace (𝓡 1) c) :
    circleTangentTransport c d u =
      tubeLongitudeForm c u • DiagramReparametrization.angularDirection d := rfl

theorem circleTangentTransport_self (c : Circle) :
    circleTangentTransport c c = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) c) := by
  ext u
  exact tubeLongitudeForm_expansion c u

/-- The original order is c to d followed by d to e. -/
theorem circleTangentTransport_comp (c d e : Circle) :
    (circleTangentTransport d e).comp (circleTangentTransport c d) =
      circleTangentTransport c e := by
  ext u
  change tubeLongitudeForm d
      (tubeLongitudeForm c u • DiagramReparametrization.angularDirection d) •
        DiagramReparametrization.angularDirection e =
      tubeLongitudeForm c u • DiagramReparametrization.angularDirection e
  rw [map_smul, tubeLongitudeForm_angularDirection, smul_eq_mul, mul_one]

theorem circleTangentTransport_angular (c d : Circle) :
    circleTangentTransport c d (DiagramReparametrization.angularDirection c) =
      DiagramReparametrization.angularDirection d := by
  rw [circleTangentTransport_apply, tubeLongitudeForm_angularDirection, one_smul]

/-- Its inverse is the same actual transport with the two circle points reversed. -/
def circleTangentTransportEquiv (c d : Circle) :
    TangentSpace (𝓡 1) c ≃L[ℝ] TangentSpace (𝓡 1) d :=
  { toLinearEquiv :=
      { (circleTangentTransport c d).toLinearMap with
        invFun := circleTangentTransport d c
        left_inv := fun u => by
          change circleTangentTransport d c (circleTangentTransport c d u) = u
          have h := DFunLike.congr_fun (circleTangentTransport_comp c d c) u
          simpa only [ContinuousLinearMap.comp_apply, circleTangentTransport_self,
            ContinuousLinearMap.id_apply] using h
        right_inv := fun u => by
          change circleTangentTransport c d (circleTangentTransport d c u) = u
          have h := DFunLike.congr_fun (circleTangentTransport_comp d c d) u
          simpa only [ContinuousLinearMap.comp_apply, circleTangentTransport_self,
            ContinuousLinearMap.id_apply] using h }
    continuous_toFun := (circleTangentTransport c d).continuous
    continuous_invFun := (circleTangentTransport d c).continuous }

theorem circleTangentTransportEquiv_apply (c d : Circle)
    (u : TangentSpace (𝓡 1) c) :
    circleTangentTransportEquiv c d u = circleTangentTransport c d u := rfl

/-- Joint smoothness of actual tangent evaluation. The target base point is
the second circle point; the source vector retains its genuine tangent base.
No smooth Hom-section theorem is asserted without its coordinate proof. -/
theorem circleTangentTransport_evaluation_contMDiff :
    ContMDiff ((𝓡 1).tangent.prod (𝓡 1)) (𝓡 1).tangent ∞
      (fun z : TangentBundle (𝓡 1) Circle × Circle =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) z.2
          (circleTangentTransport z.1.proj z.2 z.1.2)) := by
  intro z
  let e := trivializationAt (EuclideanSpace ℝ (Fin 1))
    (TangentSpace (𝓡 1) : Circle → Type _) z.2
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  change ContMDiffAt ((𝓡 1).tangent.prod (𝓡 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (fun y : TangentBundle (𝓡 1) Circle × Circle =>
        (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) y.2
          (circleTangentTransport y.1.proj y.2 y.1.2))).2) z
  have hscalar : ContMDiffAt ((𝓡 1).tangent.prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun y : TangentBundle (𝓡 1) Circle × Circle =>
        tubeLongitudeForm y.1.proj y.1.2) z :=
    (tubeLongitudeForm_contMDiff z.1).comp z contMDiffAt_fst
  have hframe := (Bundle.contMDiffAt_totalSpace.mp
    (tubeAngularDirection_contMDiff z.2)).2
  change ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
    (fun c : Circle => (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) c
      (DiagramReparametrization.angularDirection c))).2) z.2 at hframe
  have hprod := hscalar.smul (hframe.comp z contMDiffAt_snd)
  apply hprod.congr_of_eventuallyEq
  have he : e.baseSet ∈ 𝓝 z.2 :=
    e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin 1))
        (TangentSpace (𝓡 1) : Circle → Type _) z.2)
  filter_upwards [continuous_snd.continuousAt.eventually he] with y hy
  change (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) y.2
      (tubeLongitudeForm y.1.proj y.1.2 • DiagramReparametrization.angularDirection y.2))).2 =
    tubeLongitudeForm y.1.proj y.1.2 •
      (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) y.2
        (DiagramReparametrization.angularDirection y.2))).2
  exact (e.linear ℝ hy).2 _ _

end KnotHolonomy.ContractRevision20261025.NativeActualCircleTangentTransport
end

end

/- Exact selected physical body 3: NativePositiveNormalGramInterpolation. -/
section

/-!
The actual oriented normalizer already constructed in NativePositiveNormalGram
has positive triangular diagonal. This source proves the precise interpolation
needed for a later relative normal lift: (1-t) id + t N^{-1} remains invertible
and has positive determinant for 0 <= t <= 1. A convex combination of arbitrary
invertible maps would not suffice; the calculation uses this exact N.

Conjugating the same map through a genuine continuous linear equivalence L
gives the corresponding invertible quotient automorphism. It is not asserted
to be the identity or an isometry. No existence, smoothness, or orientation of
the original-end quotient identification L is assumed as a completed supplier.
No ambient lift, relative K, flow, metric, cone/end agreement or joint Raw is
constructed here. The general quotient-carrier lemma adds no tangent norm.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped Topology InnerProductSpace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.normalizerBlend,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.normalizerBlend_apply,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.normalizerBlend_det,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.normalizerBlend_det_positive,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.normalizerBlend_injective,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.normalizerBlendEquiv,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.normalizerBlend_isInvertible,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.inverseNormalizerBlend,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.inverseNormalizerBlend_apply,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.inverseNormalizerBlend_zero,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.inverseNormalizerBlend_one,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.inverseNormalizerBlend_isInvertible,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.inverseNormalizerBlend_det_positive,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.conjugatedInverseBlend,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.conjugatedInverseBlend_apply,
    `KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation.conjugatedInverseBlend_isInvertible
  ] do
    if env.contains name then
      throwError "Positive normal Gram interpolation declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation

/-- The factored interpolation, using the exact previously constructed N. -/
def normalizerBlend (H : LinearMap.BilinForm ℝ (Model 2)) (t : ℝ) :
    Model 2 →L[ℝ] Model 2 :=
  (1 - t) • normalizer H + t • ContinuousLinearMap.id ℝ (Model 2)

theorem normalizerBlend_apply (H : LinearMap.BilinForm ℝ (Model 2)) (t : ℝ)
    (v : Model 2) :
    normalizerBlend H t v = (1 - t) • normalizer H v + t • v := rfl

/-- Only the two diagonal entries enter the determinant. No symmetry of N
or preservation of the H metric is used. -/
theorem normalizerBlend_det (H : LinearMap.BilinForm ℝ (Model 2)) (t : ℝ) :
    LinearMap.det (normalizerBlend H t).toLinearMap =
      ((1 - t) * (Real.sqrt (gramFirst H))⁻¹ + t) *
        ((1 - t) * (Real.sqrt (gramSchur H))⁻¹ + t) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  change
    (normalizerBlend H t (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 *
      (normalizerBlend H t (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 -
    (normalizerBlend H t (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 *
      (normalizerBlend H t (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 = _
  simp only [normalizerBlend_apply, normalizer_first_basis, normalizer_second_basis]
  dsimp only [normalizedFirst, normalizedSecond, orthogonalSecond]
  simp [EuclideanSpace.basisFun_apply]

theorem normalizerBlend_det_positive (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < LinearMap.det (normalizerBlend H t).toLinearMap := by
  have hpos (r : ℝ) (hr : 0 < r) : 0 < (1 - t) * r + t := by
    rcases lt_or_eq_of_le ht1 with hlt | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hr) ht0
    · norm_num
  rw [normalizerBlend_det]
  exact mul_pos
    (hpos _ (inv_pos.mpr (Real.sqrt_pos.2 (gramFirst_positive H hp))))
    (hpos _ (inv_pos.mpr (Real.sqrt_pos.2 (gramSchur_positive H hs hp))))

theorem normalizerBlend_injective (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Injective (normalizerBlend H t) := by
  have hker : LinearMap.ker (normalizerBlend H t).toLinearMap = ⊥ := by
    by_contra h
    exact (ne_of_gt (normalizerBlend_det_positive H hs hp t ht0 ht1))
      (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  exact LinearMap.ker_eq_bot.mp hker

def normalizerBlendEquiv (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Model 2 ≃L[ℝ] Model 2 :=
  (LinearEquiv.ofBijective (normalizerBlend H t).toLinearMap
    ⟨normalizerBlend_injective H hs hp t ht0 ht1,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := (normalizerBlend H t).toLinearMap)).mp
          (normalizerBlend_injective H hs hp t ht0 ht1)⟩).toContinuousLinearEquiv

theorem normalizerBlend_isInvertible (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (normalizerBlend H t).IsInvertible :=
  ⟨normalizerBlendEquiv H hs hp t ht0 ht1, rfl⟩

/-- Factoring by the genuine inverse gives exactly (1-t) id + t N^{-1}.
The factorization is useful because its first factor has the displayed
positive triangular determinant. -/
def inverseNormalizerBlend (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) (t : ℝ) :
    Model 2 →L[ℝ] Model 2 :=
  (normalizerBlend H t).comp (normalizerEquiv H hs hp).symm.toContinuousLinearMap

theorem inverseNormalizerBlend_apply (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) (t : ℝ) (v : Model 2) :
    inverseNormalizerBlend H hs hp t v =
      (1 - t) • v + t • (normalizerEquiv H hs hp).symm v := by
  change (1 - t) • normalizer H ((normalizerEquiv H hs hp).symm v) +
      t • (normalizerEquiv H hs hp).symm v = _
  have he := (normalizerEquiv H hs hp).apply_symm_apply v
  change normalizer H ((normalizerEquiv H hs hp).symm v) = v at he
  rw [he]

theorem inverseNormalizerBlend_zero (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) :
    inverseNormalizerBlend H hs hp 0 = ContinuousLinearMap.id ℝ (Model 2) := by
  ext v
  simp only [inverseNormalizerBlend_apply, sub_zero, one_smul, zero_smul,
    add_zero, ContinuousLinearMap.id_apply]

theorem inverseNormalizerBlend_one (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) :
    inverseNormalizerBlend H hs hp 1 =
      (normalizerEquiv H hs hp).symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  change inverseNormalizerBlend H hs hp 1 v = (normalizerEquiv H hs hp).symm v
  simp only [inverseNormalizerBlend_apply, sub_self, zero_smul, one_smul, zero_add]

theorem inverseNormalizerBlend_isInvertible (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (inverseNormalizerBlend H hs hp t).IsInvertible :=
  (normalizerBlend_isInvertible H hs hp t ht0 ht1).comp
    (ContinuousLinearMap.isInvertible_equiv (f := (normalizerEquiv H hs hp).symm))

theorem inverseNormalizerBlend_det_positive (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < LinearMap.det (inverseNormalizerBlend H hs hp t).toLinearMap := by
  change 0 < LinearMap.det ((normalizerBlend H t).toLinearMap.comp
    (normalizerEquiv H hs hp).toLinearEquiv.symm.toLinearMap)
  rw [LinearMap.det_comp, LinearEquiv.det_coe_symm]
  exact mul_pos (normalizerBlend_det_positive H hs hp t ht0 ht1)
    (inv_pos.mpr (normalizer_det_positive H hs hp))

section OriginalQuotientCarrier

variable {Q : Type*} [TopologicalSpace Q] [AddCommGroup Q] [Module ℝ Q]
  [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]

/-- The literal conjugate on a possibly non-normed original quotient carrier.
L is explicit data in this algebraic lemma; an original-end construction must
still build its own actual L, including its smoothness and orientation. -/
def conjugatedInverseBlend (L : Model 2 ≃L[ℝ] Q)
    (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) (t : ℝ) : Q →L[ℝ] Q :=
  L.toContinuousLinearMap.comp
    ((inverseNormalizerBlend H hs hp t).comp L.symm.toContinuousLinearMap)

theorem conjugatedInverseBlend_apply (L : Model 2 ≃L[ℝ] Q)
    (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v) (t : ℝ) (q : Q) :
    conjugatedInverseBlend L H hs hp t q =
      (1 - t) • q + t • L ((normalizerEquiv H hs hp).symm (L.symm q)) := by
  change L (inverseNormalizerBlend H hs hp t (L.symm q)) = _
  rw [inverseNormalizerBlend_apply, map_add, map_smul, map_smul, L.apply_symm_apply]

theorem conjugatedInverseBlend_isInvertible (L : Model 2 ≃L[ℝ] Q)
    (H : LinearMap.BilinForm ℝ (Model 2))
    (hs : ∀ u v : Model 2, H u v = H v u)
    (hp : ∀ v : Model 2, v ≠ 0 → 0 < H v v)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (conjugatedInverseBlend L H hs hp t).IsInvertible :=
  (ContinuousLinearMap.isInvertible_equiv (f := L)).comp
    ((inverseNormalizerBlend_isInvertible H hs hp t ht0 ht1).comp
      (ContinuousLinearMap.isInvertible_equiv (f := L.symm)))

end OriginalQuotientCarrier
end KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation
end

end

end

/- Exact complete post-import component 2: 15 original roots. -/
section

/-!
Actual tangent transport on an arbitrary original open real time domain.
The coordinate equivalence is the derivative of the actual subtype chart,
followed by the canonical conversion for the real vector space. Its inverse
unit is identified with the previously constructed derivative of the actual
inverse inclusion. No tangent norm or unrelated-point tangent cast is used.

This source supplies only the real-time factor of later transport on the
original circle/normal/time source. It does not supply an ambient relative
transport, a relative flow, a normal tubular map, an end metric comparison,
or a joint Raw construction.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.Development.FlatCorrespondence

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeCoordinateEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeCoordinateEquiv_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeRate,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeRate_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeUnit,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeRate_unit,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeUnit_eq_lift,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeUnit_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeTangentTransport,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeTangentTransport_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeTangentTransport_self,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeTangentTransport_comp,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeTangentTransportEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeTangentTransportEquiv_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport.openTimeTangentTransport_evaluation_contMDiff
  ] do
    if env.contains name then
      throwError "Actual open-time tangent transport declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport

/-- The derivative of the actual chart of the open subtype, whose forward
map is its inclusion into the same real line. -/
def openTimeCoordinateEquiv (S : TopologicalSpace.Opens ℝ) (t : S) :
    TangentSpace 𝓘(ℝ, ℝ) t ≃L[ℝ] ℝ :=
  ((mdifferentiable_chart (I := 𝓘(ℝ, ℝ)) t).mfderiv
    (mem_chart_source ℝ t)).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) t.val)

theorem openTimeCoordinateEquiv_apply (S : TopologicalSpace.Opens ℝ) (t : S)
    (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    openTimeCoordinateEquiv S t u =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) t.val
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : S → ℝ) t u) := rfl

/-- The actual differential of the original time coordinate. -/
def openTimeRate (S : TopologicalSpace.Opens ℝ) (t : S) :
    TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ :=
  (openTimeCoordinateEquiv S t).toContinuousLinearMap

/-- Smoothness follows by the tangent map of the actual inclusion and the
canonical second projection of the real model-space tangent bundle. -/
theorem openTimeRate_contMDiff (S : TopologicalSpace.Opens ℝ) :
    ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle 𝓘(ℝ, ℝ) S => openTimeRate S z.proj z.2) := by
  have hd := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := S)
    (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)
  have hp := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)
    (n := ∞)).comp hd
  change ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞
    (fun z : TangentBundle 𝓘(ℝ, ℝ) S =>
      (tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : S → ℝ) z).2)
  exact hp

/-- The unit time vector is the inverse of the actual time-coordinate derivative. -/
def openTimeUnit (S : TopologicalSpace.Opens ℝ) (t : S) :
    TangentSpace 𝓘(ℝ, ℝ) t :=
  (openTimeCoordinateEquiv S t).symm 1

theorem openTimeRate_unit (S : TopologicalSpace.Opens ℝ) (t : S) :
    openTimeRate S t (openTimeUnit S t) = 1 :=
  (openTimeCoordinateEquiv S t).apply_symm_apply 1

/-- The old inverse-inclusion derivative and the present inverse-coordinate
unit have the same actual base point and actual vector. The base equality is
the original openIntervalLift_val identity, not an unrelated tangent cast. -/
theorem openTimeUnit_eq_lift (S : TopologicalSpace.Opens ℝ) (a t : S) :
    (TotalSpace.mk' ℝ t (openTimeUnit S t) : TangentBundle 𝓘(ℝ, ℝ) S) =
      TotalSpace.mk' ℝ (openIntervalLift S a t.val)
        (openIntervalUnitTangent S a t.val) := by
  have hb : openIntervalLift S a t.val = t := openIntervalLift_val S a t
  let q : S := openIntervalLift S a t.val
  have hu : openTimeUnit S q = openIntervalUnitTangent S a t.val := by
    apply (openTimeCoordinateEquiv S q).injective
    rw [openTimeUnit, ContinuousLinearEquiv.apply_symm_apply]
    change (1 : ℝ) = NormedSpace.fromTangentSpace (𝕜 := ℝ) q.val
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : S → ℝ) q
        (openIntervalUnitTangent S a t.val))
    exact (openIntervalUnitTangent_inclusion S a t.property).symm
  have hbase := congrArg
    (fun s : S => (TotalSpace.mk' ℝ s (openTimeUnit S s) :
      TangentBundle 𝓘(ℝ, ℝ) S)) hb
  exact hbase.symm.trans (congrArg
    (fun u : TangentSpace 𝓘(ℝ, ℝ) q =>
      (TotalSpace.mk' ℝ q u : TangentBundle 𝓘(ℝ, ℝ) S)) hu)

theorem openTimeUnit_contMDiff (S : TopologicalSpace.Opens ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : S => TotalSpace.mk' ℝ t (openTimeUnit S t)) := by
  intro t
  have h := (openIntervalUnitTangent_contMDiffOn S t).comp_contMDiff
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := S) (n := ∞))
    (fun s : S => s.property)
  have he : (fun s : S =>
      (TotalSpace.mk' ℝ s (openTimeUnit S s) : TangentBundle 𝓘(ℝ, ℝ) S)) =
      (fun s : S => TotalSpace.mk' ℝ (openIntervalLift S t s.val)
        (openIntervalUnitTangent S t s.val)) :=
    funext (fun s => openTimeUnit_eq_lift S t s)
  rw [he]
  exact h t

/-- Actual forward time-coordinate differential followed by the actual
inverse time-coordinate differential at the target time. -/
def openTimeTangentTransport (S : TopologicalSpace.Opens ℝ) (s t : S) :
    TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t :=
  (openTimeCoordinateEquiv S t).symm.toContinuousLinearMap.comp (openTimeRate S s)

theorem openTimeTangentTransport_apply (S : TopologicalSpace.Opens ℝ) (s t : S)
    (u : TangentSpace 𝓘(ℝ, ℝ) s) :
    openTimeTangentTransport S s t u = openTimeRate S s u • openTimeUnit S t := by
  change (openTimeCoordinateEquiv S t).symm (openTimeRate S s u) =
    openTimeRate S s u • (openTimeCoordinateEquiv S t).symm 1
  rw [← map_smul]
  simp only [smul_eq_mul, mul_one]

theorem openTimeTangentTransport_self (S : TopologicalSpace.Opens ℝ) (t : S) :
    openTimeTangentTransport S t t =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t) := by
  apply ContinuousLinearMap.ext
  intro u
  exact (openTimeCoordinateEquiv S t).symm_apply_apply u

theorem openTimeTangentTransport_comp (S : TopologicalSpace.Opens ℝ) (s t r : S) :
    (openTimeTangentTransport S t r).comp (openTimeTangentTransport S s t) =
      openTimeTangentTransport S s r := by
  apply ContinuousLinearMap.ext
  intro u
  change (openTimeCoordinateEquiv S r).symm
      (openTimeCoordinateEquiv S t
        ((openTimeCoordinateEquiv S t).symm (openTimeCoordinateEquiv S s u))) =
    (openTimeCoordinateEquiv S r).symm (openTimeCoordinateEquiv S s u)
  rw [ContinuousLinearEquiv.apply_symm_apply]

def openTimeTangentTransportEquiv (S : TopologicalSpace.Opens ℝ) (s t : S) :
    TangentSpace 𝓘(ℝ, ℝ) s ≃L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t :=
  (openTimeCoordinateEquiv S s).trans (openTimeCoordinateEquiv S t).symm

theorem openTimeTangentTransportEquiv_apply (S : TopologicalSpace.Opens ℝ) (s t : S)
    (u : TangentSpace 𝓘(ℝ, ℝ) s) :
    openTimeTangentTransportEquiv S s t u = openTimeTangentTransport S s t u := rfl

/-- Joint smoothness with the genuine source-vector base and target-time base.
A subsequent Hom-section assertion still needs its own coordinate proof. -/
theorem openTimeTangentTransport_evaluation_contMDiff (S : TopologicalSpace.Opens ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
      (fun z : TangentBundle 𝓘(ℝ, ℝ) S × S =>
        TotalSpace.mk' ℝ z.2 (openTimeTangentTransport S z.1.proj z.2 z.1.2)) := by
  intro z
  let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : S → Type _) z.2
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  change ContMDiffAt (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
    (fun y : TangentBundle 𝓘(ℝ, ℝ) S × S =>
      (e (TotalSpace.mk' ℝ y.2 (openTimeTangentTransport S y.1.proj y.2 y.1.2))).2) z
  have hscalar : ContMDiffAt (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun y : TangentBundle 𝓘(ℝ, ℝ) S × S =>
        openTimeRate S y.1.proj y.1.2) z :=
    (openTimeRate_contMDiff S z.1).comp z contMDiffAt_fst
  have hframe := (Bundle.contMDiffAt_totalSpace.mp (openTimeUnit_contMDiff S z.2)).2
  change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
    (fun t : S => (e (TotalSpace.mk' ℝ t (openTimeUnit S t))).2) z.2 at hframe
  have hprod := hscalar.smul (hframe.comp z contMDiffAt_snd)
  apply hprod.congr_of_eventuallyEq
  have he : e.baseSet ∈ 𝓝 z.2 :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℝ
      (TangentSpace 𝓘(ℝ, ℝ) : S → Type _) z.2)
  filter_upwards [continuous_snd.continuousAt.eventually he] with y hy
  rw [openTimeTangentTransport_apply]
  exact (e.linear ℝ hy).2 _ _

end KnotHolonomy.ContractRevision20261025.NativeActualOpenTimeTangentTransport
end

end
