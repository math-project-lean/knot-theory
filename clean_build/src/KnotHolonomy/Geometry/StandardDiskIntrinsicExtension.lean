import KnotHolonomy.Geometry.StandardDiskChartGerm
import KnotHolonomy.Geometry.LocalDiskExtension
import KnotHolonomy.Geometry.HalfSpace2Localization
import KnotHolonomy.Geometry.HalfSpace2JetSeries

/-!
# Native C∞ maps of the actual standard disk admit global ambient extension

The carrier and named intrinsic atlas remain the literal frozen standard disk.
Native C∞ maps give actual within-C∞ coordinate functions on the true fixed
chart target and on its Euclidean halfspace patch. Genuine compact cutoff
localization produces the compact halfspace input for the actual Seeley series.

The total model inverse is used only within its true halfspace range; no
ambient C∞ regularity of the clamp is assumed. The genuine frozen reflected
jet-series theorem produces a real coordinate extension; the actual fixed-chart
pullback and finite ambient gluing then construct one global C∞ extension.
No extension witness is an input hypothesis, and no all-surface classification
or classical disk-class equality is asserted.
-/
noncomputable section
open Set hiding inclusion
open Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.StandardDiskIntrinsicExtension
open KnotHolonomy.Dots.SharedGeometry StandardDiskManifold StandardDiskAmbientSmooth
open StandardDiskChartGerm HalfSpace2CompactJets
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace

/-- The literal total coordinate function; only its actual halfspace values are smooth here. -/
def writtenCoordinates (a : AtlasIndex) (h : Disk → E4) : E2 → E4 :=
  h ∘ (actualChart a).symm ∘ (𝓡∂ 2).symm

@[simp] theorem writtenCoordinates_model_eq (a : AtlasIndex) (h : Disk → E4)
    (w : EuclideanHalfSpace 2) :
    writtenCoordinates a h ((𝓡∂ 2) w) = h ((actualChart a).symm w) := by
  simp only [writtenCoordinates, Function.comp_apply, (𝓡∂ 2).left_inv]

theorem writtenCoordinates_center (a : AtlasIndex) (h : Disk → E4)
    (p : Disk) (hp : p ∈ (actualChart a).source) :
    writtenCoordinates a h ((𝓡∂ 2) (actualChart a p)) = h p := by
  rw [writtenCoordinates_model_eq, (actualChart a).left_inv hp]

/-- Native intrinsic C∞ gives genuine within-C∞ on the actual extended fixed chart target. -/
theorem writtenCoordinates_contDiffOn_chartTarget (a : AtlasIndex) (h : Disk → E4)
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h) :
    ContDiffOn ℝ ∞ (writtenCoordinates a h) ((𝓡∂ 2) '' (actualChart a).target) := by
  have ha : actualChart a ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Disk :=
    IsManifold.subset_maximalAtlas (actualChart_mem_atlas a)
  have hs := contMDiffOn_extend_symm ha
  have hhu : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h univ := hh.contMDiffOn
  have hc : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E4) ∞
      (h ∘ ((actualChart a).extend (𝓡∂ 2)).symm) ((𝓡∂ 2) '' (actualChart a).target) :=
    hhu.comp hs (fun _ _ => mem_univ _)
  have hd := hc.contDiffOn
  change ContDiffOn ℝ ∞ (writtenCoordinates a h) ((𝓡∂ 2) '' (actualChart a).target) at hd
  exact hd

/-- The true open IFT coordinate neighborhood intersected with the actual
native halfspace carries all finite smoothness orders, including the boundary. -/
theorem writtenCoordinates_contDiffOn_patch (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (h : Disk → E4)
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h) :
    ContDiffOn ℝ ∞ (writtenCoordinates a h) (coordinateNeighborhood a p hp ∩ H) := by
  apply (writtenCoordinates_contDiffOn_chartTarget a h hh).mono
  intro u hu
  exact ⟨(𝓡∂ 2).symm u, coordinateNeighborhood_subset a p hp hu.1, (𝓡∂ 2).right_inv hu.2⟩

/-- Actual cutoff localization of the native coordinate map, with compact
relative support and exact equality on a genuine smaller half-neighborhood. -/
theorem exists_compact_written_localization (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (h : Disk → E4)
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h) :
    ∃ f₀ : E2 → E4, ContDiffOn ℝ ∞ f₀ H ∧ IsCompact (relativeSupport f₀) ∧
      ∃ V : Set E2, IsOpen V ∧ (𝓡∂ 2) (actualChart a p) ∈ V ∧
        V ⊆ coordinateNeighborhood a p hp ∧
        EqOn f₀ (writtenCoordinates a h) (V ∩ H) := by
  have hx : (𝓡∂ 2) (actualChart a p) ∈ coordinateNeighborhood a p hp ∩ H :=
    ⟨coordinateNeighborhood_center a p hp, mem_range_self _⟩
  obtain ⟨f₀, hf₀, _, hs₀, V, hV, hxV, hVW, hEq⟩ :=
    HalfSpace2Localization.exists_compact_halfspace_localization
      (writtenCoordinates a h) (coordinateNeighborhood a p hp) (coordinateNeighborhood_isOpen a p hp)
      ((𝓡∂ 2) (actualChart a p)) hx (writtenCoordinates_contDiffOn_patch a p hp h hh)
  exact ⟨f₀, hf₀, hs₀, V, hV, hxV, hVW, hEq⟩

/-- Native C∞ on the actual named disk constructs an actual ambient local C∞
germ at every point, including the boundary, via the genuine halfspace series. -/
theorem native_local_ambient_extension_at (h : Disk → E4)
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h) (p : Disk) :
    ∃ U : Set E2, IsOpen U ∧ (p : E2) ∈ U ∧ ∃ F : E2 → E4,
      ContDiffOn ℝ ∞ F U ∧ ∀ q : Disk, (q : E2) ∈ U → F (q : E2) = h q := by
  let a := selectedIndex p
  have hp : p ∈ (actualChart a).source := selectedIndex_mem_source p
  obtain ⟨f₀, hf₀, hs₀, V, hV, hxV, _, hEq₀⟩ :=
    exists_compact_written_localization a p hp h hh
  obtain ⟨G, hG, hEqG⟩ :=
    HalfSpace2JetSeries.exists_global_smooth_extension_on_halfSpace f₀ hf₀ hs₀
  have hEq : ∀ w ∈ halfspaceNeighborhood a p hp, (𝓡∂ 2) w ∈ V →
      G ((𝓡∂ 2) w) = h ((actualChart a).symm w) := by
    intro w _ hwV
    have hwH : (𝓡∂ 2) w ∈ H := mem_range_self _
    calc
      G ((𝓡∂ 2) w) = f₀ ((𝓡∂ 2) w) := hEqG hwH
      _ = writtenCoordinates a h ((𝓡∂ 2) w) := hEq₀ ⟨hwV, hwH⟩
      _ = h ((actualChart a).symm w) := writtenCoordinates_model_eq a h w
  obtain ⟨U, hU, hpU, _, hSmooth, hValues⟩ :=
    pullback_on_open_patch a p hp h V hV hxV G hG.contDiffOn hEq
  exact ⟨U, hU, hpU, G ∘ forwardGerm a p hp, hSmooth, hValues⟩

/-- One actual global ambient C∞ map extends every literal native C∞ map on
the named closed disk. No extension witness is an input hypothesis. -/
theorem exists_global_ambient_extension (h : Disk → E4)
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h) :
    ∃ F : E2 → E4, ContDiff ℝ ∞ F ∧ ∀ q : Disk, F (q : E2) = h q :=
  LocalDiskExtension.exists_global_extension_of_local h (native_local_ambient_extension_at h hh)

/-- The exact native regularity and actual ambient extension predicates agree
for this literal fixed disk, without any all-surface classification claim. -/
theorem contMDiff_iff_exists_global_ambient_extension (h : Disk → E4) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h ↔
      ∃ F : E2 → E4, ContDiff ℝ ∞ F ∧ ∀ q : Disk, F (q : E2) = h q := by
  constructor
  · exact exists_global_ambient_extension h
  · rintro ⟨F, hF, hEq⟩
    have heq : restriction F = h := funext hEq
    rw [← heq]
    exact restriction_contMDiff F univ isOpen_univ (subset_univ _) hF.contDiffOn

/-- The same actual global extension gives the canonical mfderiv formula at
every literal disk point, including boundary points. -/
theorem exists_global_ambient_extension_with_mfderiv (h : Disk → E4)
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h) :
    ∃ F : E2 → E4, ContDiff ℝ ∞ F ∧
      (∀ q : Disk, F (q : E2) = h q) ∧
      ∀ p : Disk, mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) h p =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (h p)).symm.toContinuousLinearMap.comp
          ((fderiv ℝ F (p : E2)).comp (inclusionTangent p).toContinuousLinearMap) := by
  obtain ⟨F, hF, hEq⟩ := exists_global_ambient_extension h hh
  have heq : restriction F = h := funext hEq
  refine ⟨F, hF, hEq, ?_⟩
  intro p
  rw [← heq]
  exact restriction_mfderiv_eq F univ isOpen_univ (subset_univ _) hF.contDiffOn p

end KnotHolonomy.Geometry.StandardDiskIntrinsicExtension

