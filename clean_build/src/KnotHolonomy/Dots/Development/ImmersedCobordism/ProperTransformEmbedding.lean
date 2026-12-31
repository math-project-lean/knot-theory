import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperTransformGluing

/-! # The actual proper transform separates every original double point

Injectivity is proved from actual lifted-axis separation and the full original
site preimage theorem. Compactness then proves a closed topological embedding
and properness. Genuine strong smooth immersion is a subsequent obligation.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem siteSheetCoordinate_injective {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : Injective (siteSheetCoordinate s b) := by
  intro p q hpq
  have h := Complex.orthonormalBasisOneI.repr.symm.injective hpq
  simpa only [sub_add_cancel] using congrArg (fun z : E2 => z + siteSheetCenter s b) h

theorem siteSheetLift_injective {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : Injective (siteSheetLift s b) := by
  cases b
  · exact firstAxisLift_injective
  · exact normalizedSecondAxisLift_isClosedEmbedding s |>.injective

theorem siteSourceLift_injective {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : Injective (siteSourceLift s b) :=
  (siteSheetLift_injective s b).comp (siteSheetCoordinate_injective s b)

/-- Opposite sheet labels remain separated even at the original double center. -/
theorem siteSourceLift_opposite_disjoint {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (p q : E2) : siteSourceLift s false p ≠ siteSourceLift s true q := by
  intro h
  exact Set.disjoint_left.mp (normalizedAxisLift_ranges_disjoint s)
    ⟨siteSheetCoordinate s false p, rfl⟩ ⟨siteSheetCoordinate s true q, h.symm⟩

/-- Every point over an actual double center lies in one of its two original sheet balls. -/
theorem properTransform_mem_sheet_over_center (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : PuncturedSource d) (hq : d.map q = y.val) :
    ∃ b : Bool, q ∈ properTransformSheetOpen d (y, b) := by
  have hh : (q : E2) ∈ (d.map ⁻¹' (disjointDoublePointSites d y).ambientOpen) ∩ closedD2 := by
    refine ⟨?_, q.property.1⟩
    change d.map q ∈ (disjointDoublePointSites d y).ambientOpen
    rw [hq]
    exact (disjointDoublePointSites d y).center_mem_ambientOpen
  rw [(disjointDoublePointSites d y).preimage_ambientOpen] at hh
  rcases hh with hf | hs
  · exact ⟨false, hf⟩
  · exact ⟨true, hs⟩

/-- Actual injectivity on the whole unchanged compact source, including both old boundaries. -/
theorem globalProperTransform_injective (d : ImmersedDisk K) : Injective (globalProperTransform d) := by
  intro p q hpq
  by_contra hne
  have hval : (p : E2) ≠ (q : E2) := fun h => hne (Subtype.ext h)
  have him : d.map p = d.map q := by
    have h := congrArg (fun z => (globalBlowdownToShell d z : E4)) hpq
    simpa only [globalProperTransform_blowdown, puncturedMap_val] using h
  obtain ⟨hpint, hqint⟩ := distinct_closed_preimages_interior d p.property.1 q.property.1 hval him
  let y : ActualDoublePoint d := ⟨d.map p, ⟨p, hpint, q, hqint, hval, rfl, him.symm⟩⟩
  obtain ⟨bp, hbp⟩ := properTransform_mem_sheet_over_center d y p rfl
  obtain ⟨bq, hbq⟩ := properTransform_mem_sheet_over_center d y q him.symm
  rw [globalProperTransform_on_sheet d (y, bp) ⟨p, hbp⟩,
    globalProperTransform_on_sheet d (y, bq) ⟨q, hbq⟩] at hpq
  have hl := (globalLocalSiteInclusion_isOpenEmbedding d y).injective hpq
  have hs : siteSourceLift (disjointDoublePointSites d y) bp p =
      siteSourceLift (disjointDoublePointSites d y) bq q := congrArg Subtype.val hl
  cases bp <;> cases bq
  · exact hval (siteSourceLift_injective _ false hs)
  · exact siteSourceLift_opposite_disjoint _ p q hs
  · exact siteSourceLift_opposite_disjoint _ q p hs.symm
  · exact hval (siteSourceLift_injective _ true hs)

/-- The differential is actually injective everywhere, including the retained boundary.
This follows from the actual blowdown square and the original map's proved differential. -/
theorem globalProperTransform_isDiffImmersionAt (d : ImmersedDisk K) (q : PuncturedSource d) :
    IsDiffImmersionAt (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) q := by
  have hcomp : IsDiffImmersionAt (𝓡∂ 2) (𝓡∂ 4)
      (globalBlowdownToShell d ∘ globalProperTransform d) q := by
    have heq : globalBlowdownToShell d ∘ globalProperTransform d = puncturedMap d :=
      funext (globalProperTransform_blowdown d)
    rw [heq]
    exact puncturedMap_isDiffImmersionAt d q
  exact IsDiffImmersionAt.of_comp
    ((globalProperTransform_smooth d q).mdifferentiableAt (by simp))
    ((globalBlowdownToShell_smooth d (globalProperTransform d q)).mdifferentiableAt (by simp)) hcomp

theorem globalProperTransform_isClosedEmbedding (d : ImmersedDisk K) :
    IsClosedEmbedding (globalProperTransform d) :=
  (globalProperTransform d).continuous.isClosedEmbedding (globalProperTransform_injective d)

theorem globalProperTransform_isProperMap (d : ImmersedDisk K) : IsProperMap (globalProperTransform d) :=
  (globalProperTransform d).continuous.isProperMap

end KnotHolonomy.Dots.Development.ImmersedCobordism
