import KnotHolonomy.Family.KnotExterior

/-!
# Extending the actual selected tube radius

Compactness and the proved local inverses on the actual closed tube give
strictly larger closed-radius injectivity and local diffeomorphism. The
frozen selected radius and its exterior are not changed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior

/-- A proved actual local chart around each point of the selected closed tube source. -/
def closedLocalChart (K : Representative) (p : ClosedTubeSource K) :
    PartialDiffeomorph sourceModel (𝓡 3) Source S3 ∞ :=
  Classical.choose (tubeMap_isLocalDiffeomorphOn_closed K p)

theorem closedLocalChart_mem_source (K : Representative) (p : ClosedTubeSource K) :
    (p : Source) ∈ (closedLocalChart K p).source :=
  (Classical.choose_spec (tubeMap_isLocalDiffeomorphOn_closed K p)).1

theorem closedLocalChart_eqOn (K : Representative) (p : ClosedTubeSource K) :
    EqOn (tubeMap K) (closedLocalChart K p) (closedLocalChart K p).source :=
  (Classical.choose_spec (tubeMap_isLocalDiffeomorphOn_closed K p)).2

/-- The actual open region supplied by local inverses along the entire closed tube. -/
def extensionRegion (K : Representative) : Set Source :=
  ⋃ p : ClosedTubeSource K, (closedLocalChart K p).source

theorem extensionRegion_isOpen (K : Representative) : IsOpen (extensionRegion K) :=
  isOpen_iUnion (fun p => (closedLocalChart K p).open_source)

theorem closedRadialDomain_subset_extensionRegion (K : Representative) :
    closedRadialDomain (tubeRadius K) ⊆ extensionRegion K :=
  fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, closedLocalChart_mem_source K ⟨p, hp⟩⟩

theorem extensionRegion_isLocalDiffeomorph (K : Representative) (p : Source)
    (hp : p ∈ extensionRegion K) : IsLocalDiffeomorphAt sourceModel (𝓡 3) ∞ (tubeMap K) p := by
  obtain ⟨q, hq⟩ := mem_iUnion.mp hp
  exact ⟨closedLocalChart K q, hq, closedLocalChart_eqOn K q⟩

/-- Actual good pairs provided by closed-tube local inverses or unequal images. -/
def extensionGoodPairs (K : Representative) : Set (Source × Source) :=
  {pq | tubeMap K pq.1 ≠ tubeMap K pq.2} ∪
    ⋃ p : ClosedTubeSource K,
      (closedLocalChart K p).source ×ˢ (closedLocalChart K p).source

theorem extensionGoodPairs_isOpen (K : Representative) : IsOpen (extensionGoodPairs K) :=
  (isOpen_ne_fun ((tubeMap_contMDiff K).continuous.comp continuous_fst)
    ((tubeMap_contMDiff K).continuous.comp continuous_snd)).union
      (isOpen_iUnion (fun p => (closedLocalChart K p).open_source.prod
        (closedLocalChart K p).open_source))

theorem closedRadialDomain_pairs_subset_extensionGoodPairs (K : Representative) :
    closedRadialDomain (tubeRadius K) ×ˢ closedRadialDomain (tubeRadius K) ⊆
      extensionGoodPairs K := by
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  by_cases h : p = q
  · subst q
    exact Or.inr (mem_iUnion.mpr ⟨⟨p, hp⟩,
      closedLocalChart_mem_source K ⟨p, hp⟩, closedLocalChart_mem_source K ⟨p, hp⟩⟩)
  · exact Or.inl (fun heq => h (tubeMap_injOn_closed K hp hq heq))

theorem extensionGoodPairs_equal_image (K : Representative) (p q : Source)
    (hpq : (p, q) ∈ extensionGoodPairs K) (heq : tubeMap K p = tubeMap K q) : p = q := by
  rcases hpq with hne | hchart
  · exact False.elim (hne heq)
  · obtain ⟨a, hpa, hqa⟩ := mem_iUnion.mp hchart
    apply (closedLocalChart K a).toPartialEquiv.injOn hpa hqa
    rw [← closedLocalChart_eqOn K a hpa, ← closedLocalChart_eqOn K a hqa]
    exact heq

/-- Explicit radial clamping gives a nearby point of the actual selected closed domain. -/
theorem exists_near_closedRadialDomain (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (p : Source) (hp : ‖p.2‖ < r + δ) :
    ∃ q ∈ closedRadialDomain r, dist p q < δ := by
  by_cases hpr : ‖p.2‖ ≤ r
  · exact ⟨p, hpr, by simpa using hδ⟩
  · have hrn : r < ‖p.2‖ := lt_of_not_ge hpr
    have hn : 0 < ‖p.2‖ := hr.trans hrn
    let q : Source := (p.1, (r / ‖p.2‖) • p.2)
    have hqn : ‖q.2‖ = r := by
      dsimp [q]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hn), div_mul_cancel₀ _ hn.ne']
    refine ⟨q, hqn.le, ?_⟩
    have hscalar : 0 ≤ 1 - r / ‖p.2‖ :=
      sub_nonneg.mpr ((div_le_one hn).mpr hrn.le)
    have he : p.2 - (r / ‖p.2‖) • p.2 = (1 - r / ‖p.2‖) • p.2 := by
      rw [sub_smul, one_smul]
    have hd : dist p q = ‖p.2‖ - r := by
      rw [Prod.dist_eq, show dist p.1 q.1 = 0 by exact dist_self _, max_eq_right (dist_nonneg : 0 ≤ dist p.2 q.2)]
      dsimp [q]
      rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscalar]
      field_simp
    rw [hd]
    linarith

theorem mem_closedRadialDomain_thickening (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (p : Source) (hp : ‖p.2‖ < r + δ) :
    p ∈ Metric.thickening δ (closedRadialDomain r) :=
  Metric.mem_thickening_iff.mpr (exists_near_closedRadialDomain r δ hr hδ p hp)

theorem mem_closedRadialDomain_pairs_thickening (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (p q : Source) (hp : ‖p.2‖ < r + δ) (hq : ‖q.2‖ < r + δ) :
    (p, q) ∈ Metric.thickening δ (closedRadialDomain r ×ˢ closedRadialDomain r) := by
  obtain ⟨p', hp', hdp⟩ := exists_near_closedRadialDomain r δ hr hδ p hp
  obtain ⟨q', hq', hdq⟩ := exists_near_closedRadialDomain r δ hr hδ q hq
  apply Metric.mem_thickening_iff.mpr
  exact ⟨(p', q'), ⟨hp', hq'⟩, by simpa [Prod.dist_eq] using max_lt hdp hdq⟩

/-- A strictly larger actual closed tube radius is proved from the existing radius. -/
theorem exists_extended_radius (K : Representative) :
    ∃ R : ℝ, tubeRadius K < R ∧ InjOn (tubeMap K) (closedRadialDomain R) ∧
      IsLocalDiffeomorphOn sourceModel (𝓡 3) ∞ (tubeMap K) (closedRadialDomain R) := by
  obtain ⟨a, ha, hgood⟩ :=
    ((closedRadialDomain_isCompact (tubeRadius K)).prod
      (closedRadialDomain_isCompact (tubeRadius K))).exists_thickening_subset_open
        (extensionGoodPairs_isOpen K) (closedRadialDomain_pairs_subset_extensionGoodPairs K)
  obtain ⟨b, hb, hregion⟩ :=
    (closedRadialDomain_isCompact (tubeRadius K)).exists_thickening_subset_open
      (extensionRegion_isOpen K) (closedRadialDomain_subset_extensionRegion K)
  let d : ℝ := min a b / 2
  have hd : 0 < d := half_pos (lt_min ha hb)
  have hda : d < a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left a b)
  have hdb : d < b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right a b)
  refine ⟨tubeRadius K + d, by linarith, ?_, ?_⟩
  · intro p hp q hq heq
    exact extensionGoodPairs_equal_image K p q
      (hgood (mem_closedRadialDomain_pairs_thickening (tubeRadius K) a (tubeRadius_pos K) ha
        p q (by exact lt_of_le_of_lt hp (by linarith))
          (by exact lt_of_le_of_lt hq (by linarith)))) heq
  · intro p
    exact extensionRegion_isLocalDiffeomorph K p
      (hregion (mem_closedRadialDomain_thickening (tubeRadius K) b (tubeRadius_pos K) hb
        p (by exact lt_of_le_of_lt p.2 (by linarith))))

/-- A selected larger radius, chosen only after proving its actual properties. -/
def extendedRadius (K : Representative) : ℝ := Classical.choose (exists_extended_radius K)

theorem tubeRadius_lt_extendedRadius (K : Representative) : tubeRadius K < extendedRadius K :=
  (Classical.choose_spec (exists_extended_radius K)).1

theorem extendedRadius_pos (K : Representative) : 0 < extendedRadius K :=
  (tubeRadius_pos K).trans (tubeRadius_lt_extendedRadius K)

theorem tubeMap_injOn_extendedClosed (K : Representative) :
    InjOn (tubeMap K) (closedRadialDomain (extendedRadius K)) :=
  (Classical.choose_spec (exists_extended_radius K)).2.1

theorem tubeMap_isLocalDiffeomorphOn_extendedClosed (K : Representative) :
    IsLocalDiffeomorphOn sourceModel (𝓡 3) ∞ (tubeMap K)
      (closedRadialDomain (extendedRadius K)) :=
  (Classical.choose_spec (exists_extended_radius K)).2.2

/-- The actual extended open radial source. -/
def extendedDomainOpen (K : Representative) : TopologicalSpace.Opens Source :=
  ⟨radialDomain (extendedRadius K), radialDomain_isOpen (extendedRadius K)⟩

theorem extendedDomain_subset_closed (K : Representative) :
    (extendedDomainOpen K : Set Source) ⊆ closedRadialDomain (extendedRadius K) :=
  by
    intro p hp
    change ‖p.2‖ ≤ extendedRadius K
    exact le_of_lt hp

theorem tubeMap_injOn_extended (K : Representative) :
    InjOn (tubeMap K) (extendedDomainOpen K) :=
  (tubeMap_injOn_extendedClosed K).mono (extendedDomain_subset_closed K)

theorem tubeMap_isLocalDiffeomorphOn_extended (K : Representative) :
    IsLocalDiffeomorphOn sourceModel (𝓡 3) ∞ (tubeMap K) (extendedDomainOpen K) :=
  fun p => tubeMap_isLocalDiffeomorphOn_extendedClosed K ⟨p, extendedDomain_subset_closed K p.2⟩

theorem tubeMap_isOpenMap_extended_restrict (K : Representative) :
    IsOpenMap ((extendedDomainOpen K : Set Source).domRestrict (tubeMap K)) := by
  apply IsOpenMap.of_nhds_le
  intro p
  have hs := (extendedDomainOpen K).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p
  have ht := (tubeMap_isLocalDiffeomorphOn_extended K).isLocalHomeomorphOn.map_nhds_eq p.2
  change 𝓝 (tubeMap K p) ≤ Filter.map ((tubeMap K) ∘ Subtype.val) (𝓝 p)
  rw [← Filter.map_map, hs, ht]

/-- The actual extended tube homeomorphism onto its actual open image. -/
def extendedTubularHomeomorph (K : Representative) : OpenPartialHomeomorph Source S3 :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((tubeMap_injOn_extended K).toPartialEquiv (tubeMap K) (extendedDomainOpen K))
    (tubeMap_contMDiff K).continuous.continuousOn
    (tubeMap_isOpenMap_extended_restrict K) (extendedDomainOpen K).isOpen

@[simp] theorem extendedTubularHomeomorph_apply (K : Representative) (p : Source) :
    extendedTubularHomeomorph K p = tubeMap K p := rfl

@[simp] theorem extendedTubularHomeomorph_source (K : Representative) :
    (extendedTubularHomeomorph K).source = (extendedDomainOpen K : Set Source) := rfl

@[simp] theorem extendedTubularHomeomorph_target (K : Representative) :
    (extendedTubularHomeomorph K).target = tubeMap K '' (extendedDomainOpen K : Set Source) := rfl

/-- The actual extended open tube image. -/
def extendedImageOpen (K : Representative) : TopologicalSpace.Opens S3 :=
  ⟨tubeMap K '' (extendedDomainOpen K : Set Source), (extendedTubularHomeomorph K).open_target⟩

end KnotHolonomy.Family.KnotTubeRadiusExtension

