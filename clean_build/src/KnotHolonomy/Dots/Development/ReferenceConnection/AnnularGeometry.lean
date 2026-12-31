import KnotHolonomy.Dots.Development.ReferenceConnection.RadialComplement

/-!
# An actual compact closed annulus in the open complement

A positive inner normal radius removes the knot before taking the image in the
complement. The compactness is therefore in the genuine punctured manifold,
not merely in its compact ambient sphere. No compact-support claim for the
reference one-form itself is made.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotComplement

/-- The genuine closed normal annulus in the existing tube source. -/
def annularSource (K : Representative) : Set Source :=
  {q | innerRadius K ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ outerRadius K}

theorem annularSource_isCompact (K : Representative) : IsCompact (annularSource K) := by
  have hclosed : IsClosed {q : Source | innerRadius K ≤ ‖q.2‖} :=
    isClosed_le continuous_const continuous_snd.norm
  exact (closedRadialDomain_isCompact (outerRadius K)).inter_left hclosed

/-- The annulus mapped into the actual open complement; positivity proves knot avoidance. -/
def annularPoint (K : Representative) (q : annularSource K) : Complement K :=
  ⟨tubeMap K q.val, tubeMap_notMem_knotImage K q.val
    (lt_of_le_of_lt q.property.2 (outerRadius_lt_tubeRadius K))
    (by intro hz; have h := q.property.1; rw [hz, norm_zero] at h;
        exact (not_le_of_gt (innerRadius_pos K)) h)⟩

@[simp] theorem annularPoint_coe (K : Representative) (q : annularSource K) :
    (annularPoint K q : S3) = tubeMap K q.val := rfl

theorem annularPoint_continuous (K : Representative) : Continuous (annularPoint K) :=
  ((tubeMap_contMDiff K).continuous.comp continuous_subtype_val).subtype_mk _

/-- The actual closed annulus as a subset of the fixed open complement. -/
def referenceAnnulus (K : Representative) : Set (Complement K) := range (annularPoint K)

theorem referenceAnnulus_isCompact (K : Representative) : IsCompact (referenceAnnulus K) := by
  have : CompactSpace (annularSource K) := isCompact_iff_compactSpace.mp (annularSource_isCompact K)
  exact isCompact_range (annularPoint_continuous K)

theorem referenceAnnulus_isClosed (K : Representative) : IsClosed (referenceAnnulus K) :=
  (referenceAnnulus_isCompact K).isClosed

/-- Membership exposes the actual tube map and both positive-radius bounds. -/
theorem mem_referenceAnnulus_iff (K : Representative) (p : Complement K) :
    p ∈ referenceAnnulus K ↔ ∃ q : Source,
      innerRadius K ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ outerRadius K ∧ tubeMap K q = (p : S3) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.val, q.property.1, q.property.2, rfl⟩
  · rintro ⟨q, hinner, houter, hq⟩
    refine ⟨⟨q, hinner, houter⟩, ?_⟩
    exact Subtype.ext hq

/-- The annulus remains strictly inside the genuine tube domain. -/
theorem referenceAnnulus_subset_puncturedTube (K : Representative) :
    referenceAnnulus K ⊆ puncturedTube K := by
  intro p hp
  obtain ⟨q, _, ho, hq⟩ := (mem_referenceAnnulus_iff K p).mp hp
  exact ⟨q, lt_of_le_of_lt ho (outerRadius_lt_tubeRadius K), hq⟩

end KnotHolonomy.Dots.Development.ReferenceConnection
