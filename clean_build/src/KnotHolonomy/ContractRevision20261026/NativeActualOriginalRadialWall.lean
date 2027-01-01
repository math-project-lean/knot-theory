import KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndPrerequisitesBundle

/-!
The literal original radial wall at the fixed original tubeRadius, for the
whole original nonnegative end time, including zero. The wall is obtained by
restricting the already compact ClosedTubeSource to norm = tubeRadius, then
using the existing boundary map and attachCollapse. Only the spatial boundary
source is compact; EndTime is never asserted compact.

The actual whole-seam partial homeomorphism proves injectivity of the original
closed-end coordinates. Hence the full original open-radius image is exactly
the original closed-end image minus this wall. The complete original surface
is disjoint from the wall by the actual wholeSeamTube_surface_iff theorem,
which controls the entire surface preimage, not merely one parametrized sheet.
The two sides retain their original disjointness.

This source uses only existing original geometry. It does not depend on a
candidate relative lift, flow, normal map, or end agreement. Joint continuity
of the actual normal end parameter, inverse gluing, end-point local inverses,
and the final relative injective shrinking are separate later obligations.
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
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates


namespace KnotHolonomy.ContractRevision20261026.NativeActualOriginalRadialWall

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual radial boundary inside the original compact closed tube source. -/
def originalRadialWallSourceSet (K : Representative) (side : Bool) :
    Set (ClosedTubeSource (endKnot (K := K) side)) :=
  {p | ‖(p : Source).2‖ = tubeRadius (endKnot (K := K) side)}

theorem originalRadialWallSourceSet_isClosed (K : Representative) (side : Bool) :
    IsClosed (originalRadialWallSourceSet K side) := by
  have h : Continuous (fun p : ClosedTubeSource (endKnot (K := K) side) =>
      ‖(p : Source).2‖) := (continuous_snd.comp continuous_subtype_val).norm
  exact isClosed_eq h continuous_const

abbrev OriginalRadialWallSource (K : Representative) (side : Bool) :=
  ↥(originalRadialWallSourceSet K side)

/-- This is derived from compactness of the original spatial source only. -/
def originalRadialWallSource_compactSpace (K : Representative) (side : Bool) :
    CompactSpace (OriginalRadialWallSource K side) :=
  isCompact_iff_compactSpace.mp (originalRadialWallSourceSet_isClosed K side).isCompact

def originalRadialWallBoundary (d : ImmersedDisk K) (side : Bool) :
    OriginalRadialWallSource K side → AmbientBoundary d :=
  fun p => closedEndTubeBoundary d side p.val

theorem originalRadialWallBoundary_continuous (d : ImmersedDisk K) (side : Bool) :
    Continuous (fun p => (originalRadialWallBoundary d side p).val) :=
  (closedEndTubeBoundary_continuous d side).comp continuous_subtype_val

/-- The unchanged original collapse and original wall boundary image. -/
def actualOriginalRadialWall (d : ImmersedDisk K) (side : Bool) : Set (Ambient d) :=
  attachCollapse (AmbientBoundary d) ⁻¹'
    range (fun p => (originalRadialWallBoundary d side p).val)

/-- Exact nonnegative end range; the original time is not restricted further. -/
theorem actualOriginalRadialWall_eq_range (d : ImmersedDisk K) (side : Bool) :
    actualOriginalRadialWall d side =
      range (fun p : OriginalRadialWallSource K side × EndTime =>
        originalEndWithZero d side
          (closedTubeMap (endKnot (K := K) side) p.1.val, p.2)) := by
  exact attachCollapse_preimage_boundary_range (AmbientBoundary d)
    (originalRadialWallBoundary d side)

theorem actualOriginalRadialWall_isClosed (d : ImmersedDisk K) (side : Bool) :
    IsClosed (actualOriginalRadialWall d side) := by
  letI := originalRadialWallSource_compactSpace K side
  exact (isCompact_range (originalRadialWallBoundary_continuous d side)).isClosed.preimage
    (attachCollapse_continuous (AmbientBoundary d))

theorem actualOriginalRadialWall_subset_closedEnd (d : ImmersedDisk K) (side : Bool) :
    actualOriginalRadialWall d side ⊆ actualClosedEndTube d side := by
  rw [actualOriginalRadialWall_eq_range, actualClosedEndTube_eq_range]
  rintro x ⟨⟨p, t⟩, rfl⟩
  exact ⟨(p.val, t), rfl⟩

/-- Actual original closed-radius end coordinates are injective, including
the circle and the complete original nonnegative time coordinate. -/
theorem originalClosedEndCoordinates_injective (G : Geometry d) (side : Bool) :
    Injective (fun p : ClosedTubeSource (endKnot (K := K) side) × EndTime =>
      originalEndWithZero d side (closedTubeMap (endKnot (K := K) side) p.1, p.2)) := by
  rintro ⟨p, t⟩ ⟨q, s⟩ he
  let H := wholeSeamTubeHomeomorph G side
  have hp : ((p : Source), seamTimeOfEndTime d t) ∈ H.source := by
    rw [wholeSeamTubeHomeomorph_source]
    refine ⟨?_, mem_univ _⟩
    change ‖(p : Source).2‖ < extendedRadius (endKnot (K := K) side)
    exact lt_of_le_of_lt p.property (tubeRadius_lt_extendedRadius _)
  have hq : ((q : Source), seamTimeOfEndTime d s) ∈ H.source := by
    rw [wholeSeamTubeHomeomorph_source]
    refine ⟨?_, mem_univ _⟩
    change ‖(q : Source).2‖ < extendedRadius (endKnot (K := K) side)
    exact lt_of_le_of_lt q.property (tubeRadius_lt_extendedRadius _)
  have hwhole : H ((p : Source), seamTimeOfEndTime d t) =
      H ((q : Source), seamTimeOfEndTime d s) := by
    change wholeSeamTubeMap d side ((p : Source), seamTimeOfEndTime d t) =
      wholeSeamTubeMap d side ((q : Source), seamTimeOfEndTime d s)
    rw [wholeSeamTube_nonnegative_time, wholeSeamTube_nonnegative_time]
    exact he
  have hcoord := H.toPartialEquiv.injOn hp hq hwhole
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : Source × SeamTime d => z.1) hcoord
  · apply Subtype.ext
    exact congrArg (fun z : Source × SeamTime d => (z.2 : ℝ)) hcoord

/-- Wall membership of an actual original closed end point is exactly the
original norm-equals-radius equation. No new geometric hypothesis occurs. -/
theorem originalClosedEnd_mem_wall_iff (G : Geometry d) (side : Bool)
    (p : ClosedTubeSource (endKnot (K := K) side)) (t : EndTime) :
    originalEndWithZero d side (closedTubeMap (endKnot (K := K) side) p, t) ∈
      actualOriginalRadialWall d side ↔
        ‖(p : Source).2‖ = tubeRadius (endKnot (K := K) side) := by
  rw [actualOriginalRadialWall_eq_range]
  constructor
  · rintro ⟨⟨w, s⟩, he⟩
    have hpair : (w.val, s) = (p, t) :=
      @originalClosedEndCoordinates_injective K d G side (w.val, s) (p, t) he
    have hp : w.val = p := (Prod.mk.inj hpair).1
    rw [← hp]
    exact w.property
  · intro hp
    exact ⟨(⟨p, hp⟩, t), rfl⟩

/-- The literal full original open-radius tube on the full original EndTime. -/
def actualOriginalOpenEndTube (d : ImmersedDisk K) (side : Bool) : Set (Ambient d) :=
  range (fun p : {q : Source // ‖q.2‖ < tubeRadius (endKnot (K := K) side)} × EndTime =>
    originalEndWithZero d side (tubeMap (endKnot (K := K) side) p.1.val, p.2))

theorem actualOriginalOpenEndTube_subset_closedEnd (d : ImmersedDisk K) (side : Bool) :
    actualOriginalOpenEndTube d side ⊆ actualClosedEndTube d side := by
  rintro x ⟨⟨p, t⟩, rfl⟩
  let q : ClosedTubeSource (endKnot (K := K) side) := ⟨p.val, p.property.le⟩
  rw [actualClosedEndTube_eq_range]
  exact ⟨(q, t), rfl⟩

theorem actualOriginalOpenEndTube_eq_closed_diff_wall (G : Geometry d) (side : Bool) :
    actualOriginalOpenEndTube d side = actualClosedEndTube d side \ actualOriginalRadialWall d side := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨p, t⟩, rfl⟩
    let q : ClosedTubeSource (endKnot (K := K) side) := ⟨p.val, p.property.le⟩
    refine ⟨?_, ?_⟩
    · rw [actualClosedEndTube_eq_range]
      exact ⟨(q, t), rfl⟩
    · intro hw
      have he := (originalClosedEnd_mem_wall_iff G side q t).mp hw
      exact (ne_of_lt p.property) he
  · rintro x ⟨hc, hw⟩
    rw [actualClosedEndTube_eq_range] at hc
    rcases hc with ⟨⟨p, t⟩, rfl⟩
    have hne : ‖(p : Source).2‖ ≠ tubeRadius (endKnot (K := K) side) := by
      intro he
      exact hw ((originalClosedEnd_mem_wall_iff G side p t).mpr he)
    have hp : ‖(p : Source).2‖ < tubeRadius (endKnot (K := K) side) :=
      lt_of_le_of_ne p.property hne
    exact ⟨(⟨p.val, hp⟩, t), rfl⟩

/-- The entire original surface is excluded from the actual radial wall,
using the full surface-preimage theorem of the actual whole tube. -/
theorem actualOriginalRadialWall_disjoint_surface (G : Geometry d) (side : Bool) :
    Disjoint (actualOriginalRadialWall d side) (range (surfaceMap d)) := by
  apply Set.disjoint_left.mpr
  intro x hw hs
  rw [actualOriginalRadialWall_eq_range] at hw
  rcases hw with ⟨⟨p, t⟩, rfl⟩
  have hp : (p.val : Source) ∈ extendedDomainOpen (endKnot (K := K) side) := by
    change ‖(p.val : Source).2‖ < extendedRadius (endKnot (K := K) side)
    exact lt_of_le_of_lt p.val.property (tubeRadius_lt_extendedRadius _)
  have hz : (p.val : Source).2 = 0 :=
    (wholeSeamTube_surface_iff G side ((p.val : Source), seamTimeOfEndTime d t) hp).mp
      (by
        rw [wholeSeamTube_nonnegative_time]
        change originalEndWithZero d side
          (closedTubeMap (endKnot (K := K) side) p.val, t) ∈ range (surfaceMap d)
        exact hs)
  have hnorm : ‖(p.val : Source).2‖ = tubeRadius (endKnot (K := K) side) := p.property
  rw [hz, norm_zero] at hnorm
  exact (ne_of_gt (tubeRadius_pos (endKnot (K := K) side))) hnorm.symm

/-- A wall is disjoint even from the opposite entire closed end tube. -/
theorem actualOriginalRadialWall_disjoint_oppositeClosedEnd (G : Geometry d) (side : Bool) :
    Disjoint (actualOriginalRadialWall d side) (actualClosedEndTube d (!side)) := by
  cases side with
  | false =>
      exact (actualClosedEndTube_disjoint G).symm.mono
        (actualOriginalRadialWall_subset_closedEnd d false) (Subset.refl _)
  | true =>
      exact (actualClosedEndTube_disjoint G).mono
        (actualOriginalRadialWall_subset_closedEnd d true) (Subset.refl _)

theorem actualOriginalRadialWall_disjoint (G : Geometry d) :
    Disjoint (actualOriginalRadialWall d true) (actualOriginalRadialWall d false) :=
  (actualClosedEndTube_disjoint G).mono
    (actualOriginalRadialWall_subset_closedEnd d true)
    (actualOriginalRadialWall_subset_closedEnd d false)

/-- Removing both original walls has the same exact effect on each original
closed end. This is the set identity needed in the open wall complement. -/
theorem actualOriginalOpenEndTube_eq_closed_diff_bothWalls (G : Geometry d) (side : Bool) :
    actualOriginalOpenEndTube d side = actualClosedEndTube d side \
      (actualOriginalRadialWall d false ∪ actualOriginalRadialWall d true) := by
  cases side with
  | false =>
      rw [actualOriginalOpenEndTube_eq_closed_diff_wall G false]
      ext x
      constructor
      · rintro ⟨hx, hf⟩
        refine ⟨hx, ?_⟩
        rintro (hwf | hwt)
        · exact hf hwf
        · exact Set.disjoint_left.mp (actualOriginalRadialWall_disjoint_oppositeClosedEnd G true)
            hwt hx
      · rintro ⟨hx, hw⟩
        exact ⟨hx, fun hf => hw (Or.inl hf)⟩
  | true =>
      rw [actualOriginalOpenEndTube_eq_closed_diff_wall G true]
      ext x
      constructor
      · rintro ⟨hx, ht⟩
        refine ⟨hx, ?_⟩
        rintro (hwf | hwt)
        · exact Set.disjoint_left.mp (actualOriginalRadialWall_disjoint_oppositeClosedEnd G false)
            hwf hx
        · exact ht hwt
      · rintro ⟨hx, hw⟩
        exact ⟨hx, fun ht => hw (Or.inr ht)⟩

end KnotHolonomy.ContractRevision20261026.NativeActualOriginalRadialWall
end
