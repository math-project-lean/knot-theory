import KnotHolonomy.Dots.Development.ImmersedCobordism.LocalPatch

/-!
# Literal puncturing and preservation of the actual signed double images

The source is the actual closed unit disk minus an open Euclidean ball.
The map and derivative, and hence the fixed orientation determinant, are unchanged.
No smooth boundary atlas, ambient blow-up, oriented unknot, or energy conclusion
is asserted here.
-/
noncomputable section
open Set Function Filter
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 900000

namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The compact punctured source, retaining both boundary circles. -/
def puncturedDomain (p : E2) (r : ℝ) : Set E2 := closedD2 \ Metric.ball p r

/-- The open source between the outer and inner circles. -/
def puncturedInterior (p : E2) (r : ℝ) : Set E2 := interiorD2 \ Metric.closedBall p r

/-- The actual image of the punctured disk under the given disk map. -/
def puncturedImage (d : ImmersedDisk K) (p : E2) (r : ℝ) : Set E4 :=
  d.map '' puncturedDomain p r

/-- Actual double images with both source points in the punctured interior. -/
def puncturedDoubleImages (d : ImmersedDisk K) (p : E2) (r : ℝ) : Set E4 :=
  {x | ∃ a ∈ puncturedInterior p r, ∃ b ∈ puncturedInterior p r,
    a ≠ b ∧ d.map a = x ∧ d.map b = x}

/-- Positive images use exactly the original ordered derivative determinant. -/
def puncturedPositiveDoubleImages (d : ImmersedDisk K) (p : E2) (r : ℝ) : Set E4 :=
  {x | ∃ a ∈ puncturedInterior p r, ∃ b ∈ puncturedInterior p r,
    a ≠ b ∧ d.map a = x ∧ d.map b = x ∧ 0 < doublePointDeterminant d.map a b}

/-- Negative images likewise use the original actual ordered determinant. -/
def negativeDoubleImages (f : E2 → E4) : Set E4 :=
  {x | ∃ a ∈ interiorD2, ∃ b ∈ interiorD2,
    a ≠ b ∧ f a = x ∧ f b = x ∧ doublePointDeterminant f a b < 0}

def puncturedNegativeDoubleImages (d : ImmersedDisk K) (p : E2) (r : ℝ) : Set E4 :=
  {x | ∃ a ∈ puncturedInterior p r, ∃ b ∈ puncturedInterior p r,
    a ≠ b ∧ d.map a = x ∧ d.map b = x ∧ doublePointDeterminant d.map a b < 0}

theorem puncturedDomain_isCompact (p : E2) (r : ℝ) : IsCompact (puncturedDomain p r) :=
  (isCompact_closedBall (0 : E2) 1).diff Metric.isOpen_ball

theorem puncturedInterior_isOpen (p : E2) (r : ℝ) : IsOpen (puncturedInterior p r) :=
  Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

theorem puncturedInterior_subset_domain (p : E2) (r : ℝ) :
    puncturedInterior p r ⊆ puncturedDomain p r := by
  intro q hq
  exact ⟨interiorD2_subset_closedD2 hq.1,
    fun h => hq.2 (Metric.ball_subset_closedBall h)⟩

theorem puncturedImage_isCompact (d : ImmersedDisk K) (p : E2) (r : ℝ) :
    IsCompact (puncturedImage d p r) :=
  (puncturedDomain_isCompact p r).image d.smooth.continuous

/-- Puncturing does not change the immersion differential at remaining points. -/
theorem punctured_regular (d : ImmersedDisk K) {p q : E2} {r : ℝ}
    (hq : q ∈ puncturedDomain p r) : Injective (fderiv ℝ d.map q) :=
  d.regular q hq.1

/-- Both preimages of an actual double image survive a clean-patch deletion. -/
theorem double_preimages_survive (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hclean : ∀ q ∈ Metric.closedBall p r, d.map q ∉ doubleImages d.map)
    {a b : E2} (ha : a ∈ interiorD2) (hb : b ∈ interiorD2)
    (hab : a ≠ b) (heq : d.map a = d.map b) :
    a ∈ puncturedInterior p r ∧ b ∈ puncturedInterior p r := by
  have hdouble : d.map a ∈ doubleImages d.map := ⟨a, ha, b, hb, hab, rfl, heq.symm⟩
  exact ⟨⟨ha, fun h => hclean a h hdouble⟩,
    ⟨hb, fun h => hclean b h (heq ▸ hdouble)⟩⟩

theorem puncturedDoubleImages_eq (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hclean : ∀ q ∈ Metric.closedBall p r, d.map q ∉ doubleImages d.map) :
    puncturedDoubleImages d p r = doubleImages d.map := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, hab, hax, hbx⟩
    exact ⟨a, ha.1, b, hb.1, hab, hax, hbx⟩
  · rintro ⟨a, ha, b, hb, hab, hax, hbx⟩
    obtain ⟨ha', hb'⟩ := double_preimages_survive d hclean ha hb hab (hax.trans hbx.symm)
    exact ⟨a, ha', b, hb', hab, hax, hbx⟩

theorem puncturedPositiveDoubleImages_eq (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hclean : ∀ q ∈ Metric.closedBall p r, d.map q ∉ doubleImages d.map) :
    puncturedPositiveDoubleImages d p r = positiveDoubleImages d.map := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, hab, hax, hbx, hsign⟩
    exact ⟨a, ha.1, b, hb.1, hab, hax, hbx, hsign⟩
  · rintro ⟨a, ha, b, hb, hab, hax, hbx, hsign⟩
    obtain ⟨ha', hb'⟩ := double_preimages_survive d hclean ha hb hab (hax.trans hbx.symm)
    exact ⟨a, ha', b, hb', hab, hax, hbx, hsign⟩

theorem puncturedNegativeDoubleImages_eq (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hclean : ∀ q ∈ Metric.closedBall p r, d.map q ∉ doubleImages d.map) :
    puncturedNegativeDoubleImages d p r = negativeDoubleImages d.map := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, hab, hax, hbx, hsign⟩
    exact ⟨a, ha.1, b, hb.1, hab, hax, hbx, hsign⟩
  · rintro ⟨a, ha, b, hb, hab, hax, hbx, hsign⟩
    obtain ⟨ha', hb'⟩ := double_preimages_survive d hclean ha hb hab (hax.trans hbx.symm)
    exact ⟨a, ha', b, hb', hab, hax, hbx, hsign⟩

/-- This is equality with the frozen positive image count, not a replacement definition. -/
theorem punctured_positive_count_eq (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hclean : ∀ q ∈ Metric.closedBall p r, d.map q ∉ doubleImages d.map) :
    (puncturedPositiveDoubleImages d p r).ncard = positiveDoublePointCount d := by
  rw [puncturedPositiveDoubleImages_eq d hclean]
  rfl

theorem punctured_total_count_eq (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hclean : ∀ q ∈ Metric.closedBall p r, d.map q ∉ doubleImages d.map) :
    (puncturedDoubleImages d p r).ncard = totalDoublePointCount d := by
  rw [puncturedDoubleImages_eq d hclean]
  rfl

/-- The actual punctured image remains in the original closed unit four-ball. -/
theorem puncturedImage_norm_le_one (d : ImmersedDisk K) {p : E2} {r : ℝ}
    {x : E4} (hx : x ∈ puncturedImage d p r) : ‖x‖ ≤ 1 := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact d.map_closedD2_norm_le_one q hq.1

/-- Compact single-sheet isolation leaves a genuine ambient open ball disjoint from the
punctured image. The inner source-circle image is not asserted to be that ball's sphere. -/
theorem exists_puncturedImage_disjoint_ball (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hp : p ∈ interiorD2) (hr : 0 < r) (hsingle : d.map p ∉ doubleImages d.map) :
    ∃ ε : ℝ, 0 < ε ∧ Disjoint (puncturedImage d p r) (Metric.ball (d.map p) ε) := by
  obtain ⟨ε, hε, hiso⟩ := exists_ambient_isolation d hp hsingle
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  refine ⟨ε, hε, Set.disjoint_left.mpr ?_⟩
  rintro x ⟨q, hq, rfl⟩ hx
  exact hq.2 (hiso q hq.1 hx)

end KnotHolonomy.Dots.Development.ImmersedCobordism
