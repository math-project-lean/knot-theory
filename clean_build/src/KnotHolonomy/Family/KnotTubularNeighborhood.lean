import KnotHolonomy.Family.KnotTubeMap
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A proved uniform actual tubular neighborhood of a smooth knot

The uniform radius and cross-fiber injectivity are derived from the actual
compact zero section, the actual knot embedding, and the actual local
inverse charts. No desired tube property is supplied as knot data.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.KnotTubularNeighborhood

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap

/-- The actual zero section as a subset of the actual source. -/
def zeroSection : Set Source := range (fun s : Circle => (s, (0 : E2)))

/-- The actual zero section is compact because the actual circle is compact. -/
theorem zeroSection_isCompact : IsCompact zeroSection :=
  isCompact_range (continuous_id.prodMk continuous_const)

/-- The union of sources of the proved actual local inverse charts. -/
def regularRegion (K : Representative) : Set Source :=
  ⋃ s : Circle, (zeroLocalChart K s).source

/-- The actual regular region is open. -/
theorem regularRegion_isOpen (K : Representative) : IsOpen (regularRegion K) :=
  isOpen_iUnion (fun s => (zeroLocalChart K s).open_source)

/-- The actual zero section lies in the actual regular region. -/
theorem zeroSection_subset_regularRegion (K : Representative) : zeroSection ⊆ regularRegion K := by
  rintro _ ⟨s, rfl⟩
  exact mem_iUnion.mpr ⟨s, zeroLocalChart_mem_source K s⟩

/-- At every point of the actual regular region the actual map has a smooth local inverse. -/
theorem regularRegion_isLocalDiffeomorph (K : Representative) (p : Source)
    (hp : p ∈ regularRegion K) : IsLocalDiffeomorphAt sourceModel (𝓡 3) ∞ (tubeMap K) p := by
  obtain ⟨s, hs⟩ := mem_iUnion.mp hp
  exact ⟨zeroLocalChart K s, hs, zeroLocalChart_eqOn K s⟩

/-- A pair is good when its images differ or both points lie in one proved injective chart. -/
def goodPairs (K : Representative) : Set (Source × Source) :=
  {pq | tubeMap K pq.1 ≠ tubeMap K pq.2} ∪
    ⋃ s : Circle, (zeroLocalChart K s).source ×ˢ (zeroLocalChart K s).source

/-- The set of actual good pairs is open. -/
theorem goodPairs_isOpen (K : Representative) : IsOpen (goodPairs K) :=
  (isOpen_ne_fun ((tubeMap_contMDiff K).continuous.comp continuous_fst)
    ((tubeMap_contMDiff K).continuous.comp continuous_snd)).union
      (isOpen_iUnion (fun s => (zeroLocalChart K s).open_source.prod
        (zeroLocalChart K s).open_source))

/-- Every pair of actual zero-section points is good, using the actual knot's injectivity. -/
theorem zeroSection_pairs_subset_goodPairs (K : Representative) :
    zeroSection ×ˢ zeroSection ⊆ goodPairs K := by
  rintro ⟨p, q⟩ ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩
  by_cases h : s = t
  · subst t
    exact Or.inr (mem_iUnion.mpr ⟨s, zeroLocalChart_mem_source K s, zeroLocalChart_mem_source K s⟩)
  · apply Or.inl
    intro heq
    exact h (K.isEmbedding.injective (by simpa only [tubeMap_zero] using heq))

/-- Equal images of an actual good pair force the actual source points to coincide. -/
theorem goodPairs_equal_image (K : Representative) (p q : Source)
    (hpq : (p, q) ∈ goodPairs K) (heq : tubeMap K p = tubeMap K q) : p = q := by
  rcases hpq with hne | hchart
  · exact False.elim (hne heq)
  · obtain ⟨s, hps, hqs⟩ := mem_iUnion.mp hchart
    apply (zeroLocalChart K s).toPartialEquiv.injOn hps hqs
    rw [← zeroLocalChart_eqOn K s hps, ← zeroLocalChart_eqOn K s hqs]
    exact heq

/-- The literal open radial source domain. -/
def radialDomain (r : ℝ) : Set Source := {p | ‖p.2‖ < r}

/-- The literal closed radial source domain; no manifold instance on a closed disk is used. -/
def closedRadialDomain (r : ℝ) : Set Source := {p | ‖p.2‖ ≤ r}

/-- The actual radial domain is open. -/
theorem radialDomain_isOpen (r : ℝ) : IsOpen (radialDomain r) :=
  continuous_snd.norm.isOpen_preimage (Iio r) isOpen_Iio

/-- A point whose actual normal norm is small lies in the actual zero-section thickening. -/
theorem mem_zeroSection_thickening (p : Source) (r : ℝ) (hp : ‖p.2‖ < r) :
    p ∈ Metric.thickening r zeroSection := by
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(p.1, (0 : E2)), ⟨p.1, rfl⟩, ?_⟩
  simpa [Prod.dist_eq] using hp

/-- Two points with small actual normal norms lie in the thickening of the zero-section pairs. -/
theorem mem_zeroSection_pairs_thickening (p q : Source) (r : ℝ)
    (hp : ‖p.2‖ < r) (hq : ‖q.2‖ < r) :
    (p, q) ∈ Metric.thickening r (zeroSection ×ˢ zeroSection) := by
  apply Metric.mem_thickening_iff.mpr
  refine ⟨((p.1, (0 : E2)), (q.1, (0 : E2))), ⟨⟨p.1, rfl⟩, ⟨q.1, rfl⟩⟩, ?_⟩
  simpa [Prod.dist_eq] using max_lt hp hq

/-- A positive uniform radius is proved for all fibers, with a closed-radius safety margin. -/
theorem exists_uniform_radius (K : Representative) :
    ∃ r : ℝ, 0 < r ∧ InjOn (tubeMap K) (closedRadialDomain r) ∧
      IsLocalDiffeomorphOn sourceModel (𝓡 3) ∞ (tubeMap K) (closedRadialDomain r) := by
  obtain ⟨a, ha, hgood⟩ := (zeroSection_isCompact.prod zeroSection_isCompact).exists_thickening_subset_open (goodPairs_isOpen K) (zeroSection_pairs_subset_goodPairs K)
  obtain ⟨b, hb, hregular⟩ := zeroSection_isCompact.exists_thickening_subset_open
    (regularRegion_isOpen K) (zeroSection_subset_regularRegion K)
  let r : ℝ := min a b / 2
  have hr : 0 < r := half_pos (lt_min ha hb)
  have hra : r < a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left a b)
  have hrb : r < b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right a b)
  refine ⟨r, hr, ?_, ?_⟩
  · intro p hp q hq heq
    exact goodPairs_equal_image K p q
      (hgood (mem_zeroSection_pairs_thickening p q a
        (lt_of_le_of_lt hp hra) (lt_of_le_of_lt hq hra))) heq
  · intro p
    exact regularRegion_isLocalDiffeomorph K p
      (hregular (mem_zeroSection_thickening p b (lt_of_le_of_lt p.2 hrb)))

/-- The actual uniform tube radius is selected only after proving its existence. -/
def tubeRadius (K : Representative) : ℝ := Classical.choose (exists_uniform_radius K)

/-- The actual selected uniform radius is positive. -/
theorem tubeRadius_pos (K : Representative) : 0 < tubeRadius K :=
  (Classical.choose_spec (exists_uniform_radius K)).1

/-- The actual tube map is globally injective across all fibers up to the selected closed radius. -/
theorem tubeMap_injOn_closed (K : Representative) :
    InjOn (tubeMap K) (closedRadialDomain (tubeRadius K)) :=
  (Classical.choose_spec (exists_uniform_radius K)).2.1

/-- The actual tube map is locally diffeomorphic at every point up to the selected closed radius. -/
theorem tubeMap_isLocalDiffeomorphOn_closed (K : Representative) :
    IsLocalDiffeomorphOn sourceModel (𝓡 3) ∞ (tubeMap K) (closedRadialDomain (tubeRadius K)) :=
  (Classical.choose_spec (exists_uniform_radius K)).2.2

/-- The actual open tube domain, represented by its proved openness. -/
def tubeDomainOpen (K : Representative) : TopologicalSpace.Opens Source :=
  ⟨radialDomain (tubeRadius K), radialDomain_isOpen (tubeRadius K)⟩

/-- The actual open domain lies in the selected closed domain. -/
theorem tubeDomain_subset_closed (K : Representative) :
    (tubeDomainOpen K : Set Source) ⊆ closedRadialDomain (tubeRadius K) := by
  intro p hp
  change ‖p.2‖ < tubeRadius K at hp
  change ‖p.2‖ ≤ tubeRadius K
  exact le_of_lt hp

/-- The actual open-domain map is globally injective across all fibers. -/
theorem tubeMap_injOn (K : Representative) : InjOn (tubeMap K) (tubeDomainOpen K) :=
  (tubeMap_injOn_closed K).mono (tubeDomain_subset_closed K)

/-- The actual map is locally diffeomorphic throughout the actual open tube domain. -/
theorem tubeMap_isLocalDiffeomorphOn (K : Representative) :
    IsLocalDiffeomorphOn sourceModel (𝓡 3) ∞ (tubeMap K) (tubeDomainOpen K) :=
  fun p => tubeMap_isLocalDiffeomorphOn_closed K ⟨p, tubeDomain_subset_closed K p.2⟩

/-- The actual restricted map is open because every domain point has a proved actual local inverse. -/
theorem tubeMap_isOpenMap_restrict (K : Representative) :
    IsOpenMap ((tubeDomainOpen K : Set Source).domRestrict (tubeMap K)) := by
  apply IsOpenMap.of_nhds_le
  intro p
  have hs := (tubeDomainOpen K).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p
  have ht := (tubeMap_isLocalDiffeomorphOn K).isLocalHomeomorphOn.map_nhds_eq p.2
  change 𝓝 (tubeMap K p) ≤ Filter.map ((tubeMap K) ∘ Subtype.val) (𝓝 p)
  rw [← Filter.map_map, hs, ht]

/-- The actual globally injective open tube map, with its actual inverse. -/
def tubularHomeomorph (K : Representative) : OpenPartialHomeomorph Source S3 :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((tubeMap_injOn K).toPartialEquiv (tubeMap K) (tubeDomainOpen K))
    (tubeMap_contMDiff K).continuous.continuousOn
    (tubeMap_isOpenMap_restrict K) (tubeDomainOpen K).isOpen

@[simp] theorem tubularHomeomorph_apply (K : Representative) (p : Source) :
    tubularHomeomorph K p = tubeMap K p := rfl

@[simp] theorem tubularHomeomorph_source (K : Representative) :
    (tubularHomeomorph K).source = (tubeDomainOpen K : Set Source) := rfl

@[simp] theorem tubularHomeomorph_target (K : Representative) :
    (tubularHomeomorph K).target = tubeMap K '' (tubeDomainOpen K : Set Source) := rfl

/-- The actual open tube image, with its proved openness. -/
def tubeImageOpen (K : Representative) : TopologicalSpace.Opens S3 :=
  ⟨tubeMap K '' (tubeDomainOpen K : Set Source), (tubularHomeomorph K).open_target⟩

/-- The actual open tube image contains the entire actual knot image. -/
theorem knotImage_subset_tubeImage (K : Representative) : range K ⊆ (tubeImageOpen K : Set S3) := by
  rintro _ ⟨s, rfl⟩
  refine ⟨(s, (0 : E2)), ?_, tubeMap_zero K s⟩
  change ‖(0 : E2)‖ < tubeRadius K
  simpa using tubeRadius_pos K

/-- The actual global tube inverse is smooth, as it agrees locally with the proved local inverses. -/
theorem tubularHomeomorph_contMDiffOn_symm (K : Representative) :
    ContMDiffOn (𝓡 3) sourceModel ∞ (tubularHomeomorph K).symm
      (tubularHomeomorph K).target := by
  intro y hy
  let H := tubularHomeomorph K
  have hx : H.symm y ∈ (tubeDomainOpen K : Set Source) := H.map_target hy
  let h := tubeMap_isLocalDiffeomorphOn K ⟨H.symm y, hx⟩
  have hT : tubeMap K (H.symm y) = y := H.right_inv hy
  have hInv : ContMDiffAt (𝓡 3) sourceModel ∞ h.localInverse y := by
    exact (congrArg (fun p : S3 => ContMDiffAt (𝓡 3) sourceModel ∞ h.localInverse p) hT).mp
      h.contMDiffAt_localInverse
  have hHcont : ContinuousAt H.symm y :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hy)
  have hNear : ∀ᶠ z in 𝓝 y, H.symm z ∈ h.localInverse.target :=
    hHcont.preimage_mem_nhds (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have hTarget : ∀ᶠ z in 𝓝 y, z ∈ H.target := H.open_target.mem_nhds hy
  have heq : H.symm =ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hNear, hTarget] with z hz ht
    have hzT : tubeMap K (H.symm z) = z := H.right_inv ht
    have hl := h.localInverse_left_inv hz
    rw [hzT] at hl
    exact hl.symm
  exact (hInv.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- The actual uniform tube is a partial diffeomorphism, proved from the actual global map. -/
def tubularDiffeomorph (K : Representative) : PartialDiffeomorph sourceModel (𝓡 3) Source S3 ∞ :=
  { toPartialEquiv := (tubularHomeomorph K).toPartialEquiv
    open_source := (tubularHomeomorph K).open_source
    open_target := (tubularHomeomorph K).open_target
    contMDiffOn_toFun := (tubeMap_contMDiff K).contMDiffOn
    contMDiffOn_invFun := tubularHomeomorph_contMDiffOn_symm K }

@[simp] theorem tubularDiffeomorph_apply (K : Representative) (p : Source) :
    tubularDiffeomorph K p = tubeMap K p := rfl

@[simp] theorem tubularDiffeomorph_source (K : Representative) :
    (tubularDiffeomorph K).source = (tubeDomainOpen K : Set Source) := rfl

@[simp] theorem tubularDiffeomorph_target (K : Representative) :
    (tubularDiffeomorph K).target = (tubeImageOpen K : Set S3) := rfl

/-- The actual uniform tube as a homeomorphism between its actual open domain and image. -/
def tubeHomeomorph (K : Representative) : (tubeDomainOpen K : Set Source) ≃ₜ (tubeImageOpen K : Set S3) :=
  (tubularHomeomorph K).toHomeomorphSourceTarget

@[simp] theorem tubeHomeomorph_apply (K : Representative) (p : (tubeDomainOpen K : Set Source)) :
    (tubeHomeomorph K p : S3) = tubeMap K p := rfl
end KnotHolonomy.Family.KnotTubularNeighborhood



