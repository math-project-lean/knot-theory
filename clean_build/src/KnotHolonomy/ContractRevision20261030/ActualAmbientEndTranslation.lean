import KnotHolonomy.ContractRevision20261020.NativeEndPhysicalInverse
import KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
import KnotHolonomy.ContractRevision20261029.ActualSurfaceEndTubeDerivative
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
Only the geometry needed to extend a translated intrinsic norm bound to
the SAME physical surface axis. The original radius-preserving normal
cover is retained. At an axis point its full fibre is a singleton, so
properness and surjectivity give the required image neighbourhood. No
global openness of every normal-cover image or translated gauge lift is
required. The ambient time shift is an actual open embedding, agrees
with the already verified physical translation off the axis, and sends
the original surface end parameter to its literal shifted time.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261030.ActualAmbientEndTranslation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndTranslation NativeEndTranslationGeometry
open NativeEndPhysicalInverse NativeEndParameterGeometry NativeEndReferenceCalculus
open NativeAxisCurvatureUniqueness NativeNormalCoverSections
open KnotHolonomy.ContractRevision20261029.ActualSurfaceEndTubeDerivative

theorem actualNormalUniformizingCoordinates_isProperMap (nu : ℕ) :
    IsProperMap (normalUniformizingCoordinates nu) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  exact ⟨normalUniformizingCoordinates_continuous nu,
    fun Q hQ => actualNormalUniformizingCoordinates_preimage_isCompact nu Q hQ⟩

theorem actualNormalUniformizingCoordinates_axis_fibre (nu : ℕ) (z₀ : Model 4)
    (haxis : normalProjection z₀ = 0) (z : Model 4)
    (hz : normalUniformizingCoordinates nu z = z₀) : z = z₀ := by
  have hn : normalProjection z = 0 := by
    apply (actualNormalCover_eq_zero_iff nu (normalProjection z)).mp
    rw [← normalProjection_normalUniformizingCoordinates, hz, haxis]
  exact (normalUniformizingCoordinates_eq_self_of_axis nu z hn).symm.trans hz

/-- Only the image-neighbourhood property at an axis point is needed. -/
theorem actualNormalUniformizingCoordinates_axis_image_mem_nhds
    (nu : ℕ) (hnu : 0 < nu) (z₀ : Model 4) (haxis : normalProjection z₀ = 0)
    {U : Set (Model 4)} (hU : U ∈ 𝓝 z₀) :
    normalUniformizingCoordinates nu '' U ∈ 𝓝 z₀ := by
  have h := (actualNormalUniformizingCoordinates_isProperMap nu).isClosedMap.eventually_nhds_fiber
    (p := fun z => z ∈ U) z₀ (by
      intro z hz
      have he : z = z₀ := actualNormalUniformizingCoordinates_axis_fibre nu z₀ haxis z hz
      subst z
      exact hU)
  filter_upwards [h] with y hy
  exact ⟨actualNormalCoverSection nu y,
    hy _ (actualNormalCoverSection_covers nu hnu y),
    actualNormalCoverSection_covers nu hnu y⟩

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem actualUniformizingMap_axis_image_mem_nhds
    (nu : ℕ) (hnu : 0 < nu) (C : AdaptedNormalChart G)
    (z₀ : Model 4) (hz₀ : z₀ ∈ uniformizingSource G nu C)
    (haxis : normalProjection z₀ = 0)
    {U : Set (Model 4)} (hU : U ∈ 𝓝 z₀) :
    uniformizingMap G nu C '' U ∈ 𝓝 (uniformizingMap G nu C z₀) := by
  have hcoord := actualNormalUniformizingCoordinates_axis_image_mem_nhds nu hnu z₀ haxis hU
  have hzsource : z₀ ∈ C.chart.source := by
    simpa only [uniformizingSource, mem_preimage,
      normalUniformizingCoordinates_eq_self_of_axis nu z₀ haxis] using hz₀
  have himage := C.chart.image_mem_nhds hzsource hcoord
  change (C.chart ∘ normalUniformizingCoordinates nu) '' U ∈
    𝓝 (C.chart (normalUniformizingCoordinates nu z₀))
  rw [Set.image_comp, normalUniformizingCoordinates_eq_self_of_axis nu z₀ haxis]
  exact himage

/-- Actual full ambient translation, including the original surface. -/
def actualAmbientEndShift (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (q : actualEndOpen G side) : Completion.Ambient d :=
  openEndMap (d := d) side
    (nativeEndShift c hc ((actualEndHomeomorph G side).symm q))

theorem actualAmbientEndShift_isOpenEmbedding (side : Bool) (c : ℝ) (hc : 0 ≤ c) :
    IsOpenEmbedding (actualAmbientEndShift G side c hc) :=
  (actualOpenEnd_isOpenEmbedding G side).comp
    ((nativeEndShift_isOpenEmbedding c hc).comp
      (actualEndHomeomorph G side).symm.isOpenEmbedding)

theorem actualAmbientEndShift_offAxis_iff (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (q : actualEndOpen G side) :
    actualAmbientEndShift G side c hc q ∉ range (Completion.surfaceMap d) ↔
      q.val ∉ range (Completion.surfaceMap d) := by
  rw [actualAmbientEndShift, nativeEndShift_offAxis_iff G,
    actualEndHomeomorph_apply_symm_val G]

/-- This identifies the SAME physical translation, not a new end map. -/
theorem actualAmbientEndShift_eq_physical (side : Bool)
    (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q : Complement G) (hq : q.val ∈ actualEndOpen G side) :
    actualAmbientEndShift G side c hc ⟨q.val,hq⟩ =
      (nativePhysicalEndTranslation G side anchor c hc q).val := by
  have hp : (actualEndHomeomorph G side).symm ⟨q.val,hq⟩ =
      (nativeEndParameterLift G side anchor q).val := by
    apply (actualOpenEnd_isOpenEmbedding G side).injective
    exact (actualEndHomeomorph_apply_symm_val G side ⟨q.val,hq⟩).trans
      (endParameter_base G side (nativeEndPhysicalAnchor G side anchor) q hq).symm
  rw [nativePhysicalEndTranslation_apply,
    nativeEndBaseChart_symm_eq_parameter G side anchor q hq]
  change openEndMap (d := d) side (nativeEndShift c hc
    ((actualEndHomeomorph G side).symm ⟨q.val,hq⟩)) =
      openEndMap (d := d) side (nativeEndShift c hc
        (nativeEndParameterLift G side anchor q).val)
  rw [hp]

def actualSurfaceTimeShift (c : ℝ) (z : Model 2) : Model 2 :=
  WithLp.toLp 2 ![z 0, z 1 + c]

theorem actualSurfaceEnd_mem_end (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    Completion.surfaceMap d (surfaceEndParam d side z) ∈ actualEndOpen G side := by
  rw [original_surfaceEnd_ambient side z hz]
  exact mem_range_self _

theorem actualAmbientEndShift_surfaceEnd (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (z : Model 2) (hz : 0 < z 1) :
    actualAmbientEndShift G side c hc
      ⟨Completion.surfaceMap d (surfaceEndParam d side z), actualSurfaceEnd_mem_end G side z hz⟩ =
      Completion.surfaceMap d (surfaceEndParam d side (actualSurfaceTimeShift c z)) := by
  have hp : (actualEndHomeomorph G side).symm
      ⟨Completion.surfaceMap d (surfaceEndParam d side z), actualSurfaceEnd_mem_end G side z hz⟩ =
        (endKnot (K := K) side (Circle.exp (z 0)), ⟨z 1,hz⟩) := by
    apply (actualOpenEnd_isOpenEmbedding G side).injective
    exact (actualEndHomeomorph_apply_symm_val G side _).trans
      (original_surfaceEnd_ambient side z hz)
  have hzc : 0 < (actualSurfaceTimeShift c z) 1 := by
    change 0 < z 1 + c
    linarith
  rw [actualAmbientEndShift, hp, original_surfaceEnd_ambient side _ hzc]
  rfl

/-- The translated full normal image; all its points are the original
ambient points, with no gauge extension introduced at the axis. -/
def actualTranslatedNormalImage (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (nu : ℕ) (C : AdaptedNormalChart G) (U : Set (Model 4)) :
    Set (Completion.Ambient d) :=
  actualAmbientEndShift G side c hc ''
    {q : actualEndOpen G side | q.val ∈ uniformizingMap G nu C '' U}

theorem actualTranslatedNormalImage_axis_mem_nhds
    (side : Bool) (c : ℝ) (hc : 0 ≤ c) (nu : ℕ) (hnu : 0 < nu)
    (C : AdaptedNormalChart G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ uniformizingSource G nu C) (haxis : normalProjection z₀ = 0)
    (hend : uniformizingMap G nu C z₀ ∈ actualEndOpen G side)
    {U : Set (Model 4)} (hU : U ∈ 𝓝 z₀) :
    actualTranslatedNormalImage G side c hc nu C U ∈
      𝓝 (actualAmbientEndShift G side c hc ⟨uniformizingMap G nu C z₀,hend⟩) := by
  apply (actualAmbientEndShift_isOpenEmbedding G side c hc).isOpenMap.image_mem_nhds
  exact continuous_subtype_val.continuousAt.preimage_mem_nhds
    (actualUniformizingMap_axis_image_mem_nhds G nu hnu C z₀ hz₀ haxis hU)

/-- Every complement point in that same image has an original off-axis
cover point and agrees with the previously proved physical translation. -/
theorem actualTranslatedNormalImage_has_offAxisPreimage
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (nu : ℕ) (C : AdaptedNormalChart G) (U : Set (Model 4))
    (hsub : U ⊆ uniformizingSource G nu C) (q : Complement G)
    (hq : q.val ∈ actualTranslatedNormalImage G side c hc nu C U) :
    ∃ z : OffAxisSource (G := G) nu C, z.val ∈ U ∧
      (coverPoint nu C z).val ∈ actualEndOpen G side ∧
      nativePhysicalEndTranslation G side anchor c hc (coverPoint nu C z) = q := by
  rcases hq with ⟨p,⟨z,hz,hzp⟩,hpq⟩
  have hp : p.val ∉ range (Completion.surfaceMap d) :=
    (actualAmbientEndShift_offAxis_iff G side c hc p).mp (by rw [hpq]; exact q.property)
  have hzoff : uniformizingMap G nu C z ∉ range (Completion.surfaceMap d) := by
    rw [hzp]
    exact hp
  let zz : OffAxisSource (G := G) nu C := ⟨z,hsub hz,hzoff⟩
  have he : (coverPoint nu C zz).val = p.val := hzp
  have hzend : (coverPoint nu C zz).val ∈ actualEndOpen G side := by
    rw [he]
    exact p.property
  refine ⟨zz,hz,hzend,?_⟩
  apply Subtype.ext
  rw [← actualAmbientEndShift_eq_physical G side anchor c hc (coverPoint nu C zz) hzend]
  have hpoint : (⟨(coverPoint nu C zz).val,hzend⟩ : actualEndOpen G side) = p :=
    Subtype.ext he
  rw [hpoint]
  exact hpq

#print axioms actualNormalUniformizingCoordinates_axis_image_mem_nhds
#print axioms actualUniformizingMap_axis_image_mem_nhds
#print axioms actualAmbientEndShift_isOpenEmbedding
#print axioms actualAmbientEndShift_eq_physical
#print axioms actualAmbientEndShift_surfaceEnd
#print axioms actualTranslatedNormalImage_axis_mem_nhds
#print axioms actualTranslatedNormalImage_has_offAxisPreimage
end KnotHolonomy.ContractRevision20261030.ActualAmbientEndTranslation
