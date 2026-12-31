import KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedDisk

/-! # Signed actual image counts and their preservation under clean puncturing -/
noncomputable section
open Set Function
open scoped Topology ContDiff
set_option maxHeartbeats 900000

namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

theorem negativeDoubleImages_subset (f : E2 → E4) :
    negativeDoubleImages f ⊆ doubleImages f := by
  rintro x ⟨a, ha, b, hb, hab, hax, hbx, _⟩
  exact ⟨a, ha, b, hb, hab, hax, hbx⟩

theorem negativeDoubleImages_finite (d : ImmersedDisk K) :
    (negativeDoubleImages d.map).Finite :=
  d.finiteDoubleImages.subset (negativeDoubleImages_subset d.map)

/-- Every transverse actual double image has one of the two determinant signs. -/
theorem signedDoubleImages_union (d : ImmersedDisk K) :
    positiveDoubleImages d.map ∪ negativeDoubleImages d.map = doubleImages d.map := by
  apply Subset.antisymm
  · exact union_subset (positiveDoubleImages_subset d.map) (negativeDoubleImages_subset d.map)
  · rintro x ⟨a, ha, b, hb, hab, hax, hbx⟩
    rcases lt_or_gt_of_ne (d.transverse a ha b hb hab (hax.trans hbx.symm)) with hn | hp
    · exact Or.inr ⟨a, ha, b, hb, hab, hax, hbx, hn⟩
    · exact Or.inl ⟨a, ha, b, hb, hab, hax, hbx, hp⟩

/-- The sign is a property of the image, independently of the ordered pair of preimages. -/
theorem signedDoubleImages_disjoint (d : ImmersedDisk K) :
    Disjoint (positiveDoubleImages d.map) (negativeDoubleImages d.map) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, ha, b, hb, hab, hax, hbx, hpos⟩
    ⟨c, hc, e, he, hce, hcx, hex, hneg⟩
  have hdet := d.determinant_eq_of_double_preimages a b c e ha hb hc he hab hce
    (hax.trans hbx.symm) (hax.trans hcx.symm) (hax.trans hex.symm)
  linarith

/-- New negative count uses the actual negative image set; frozen positive/total counts are unchanged. -/
def negativeDoublePointCount (d : ImmersedDisk K) : ℕ := (negativeDoubleImages d.map).ncard

theorem positive_add_negative_eq_total (d : ImmersedDisk K) :
    positiveDoublePointCount d + negativeDoublePointCount d = totalDoublePointCount d := by
  unfold positiveDoublePointCount negativeDoublePointCount totalDoublePointCount
  rw [← Set.ncard_union_eq (signedDoubleImages_disjoint d)
    d.positiveDoubleImages_finite (negativeDoubleImages_finite d), signedDoubleImages_union d]

theorem punctured_negative_count_eq (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hclean : ∀ q ∈ Metric.closedBall p r, d.map q ∉ doubleImages d.map) :
    (puncturedNegativeDoubleImages d p r).ncard = negativeDoublePointCount d := by
  rw [puncturedNegativeDoubleImages_eq d hclean]
  rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
