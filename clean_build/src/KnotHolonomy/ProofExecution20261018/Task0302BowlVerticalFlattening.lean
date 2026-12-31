import KnotHolonomy.ProofExecution20261018.Task0302BowlSlitBinding

/-!
# Vertical flattening of the actual negative Bowl, with the actual slit fixed

The original Bowl is the negative square-root graph over the original rounded
five-cell carrier.  Its projection is injective.  Therefore vertical scaling
remains injective on that Bowl even at scale zero.  The slit separation at
scale zero is proved from the actual planar projection gap, rather than from
the weaker unscaled three-dimensional intersection statement.

These are statements about the indicated continuous deformation and sets.
No ambient diffeomorphism at scale zero, regular annulus, or framing theorem
is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0302.BowlVerticalFlattening

open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting.DiagramEquivalence
open DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertNegativeBowl
open BowlSlitBinding

local notation "E3" => Fin 3 → ℝ

/-- The literal ambient vertical scaling used for the flattening. -/
def verticalScale (κ : ℝ) (p : E3) : E3 := ![p 0, p 1, κ * p 2]

/-- The ordinary inclusion of the actual xy plane at height zero. -/
def flatLift (p : Fin 2 → ℝ) : E3 := ![p 0, p 1, 0]

private theorem projection_triple (x y z : ℝ) :
    PlanarLift.projection ![x, y, z] = ![x, y] := by
  ext i
  fin_cases i <;> rfl

theorem verticalScale_projection (κ : ℝ) (p : E3) :
    PlanarLift.projection (verticalScale κ p) = PlanarLift.projection p := by
  ext i
  fin_cases i <;> rfl

theorem verticalScale_one (p : E3) : verticalScale 1 p = p := by
  ext i
  fin_cases i <;> simp [verticalScale]

theorem verticalScale_zero (p : E3) :
    verticalScale 0 p = flatLift (PlanarLift.projection p) := by
  ext i
  fin_cases i <;> simp [verticalScale, flatLift]

theorem verticalScale_fixed_of_height_zero (κ : ℝ) (p : E3) (hp : p 2 = 0) :
    verticalScale κ p = p := by
  ext i
  fin_cases i <;> simp [verticalScale, hp]

/-- The ambient formula depends smoothly on both the scale and the point. -/
theorem verticalScale_joint_smooth :
    ContDiff ℝ ∞ (fun q : ℝ × E3 => verticalScale q.1 q.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun q : ℝ × E3 => q.2 0)
    exact (contDiff_apply ℝ ℝ 0).comp contDiff_snd
  · change ContDiff ℝ ∞ (fun q : ℝ × E3 => q.2 1)
    exact (contDiff_apply ℝ ℝ 1).comp contDiff_snd
  · change ContDiff ℝ ∞ (fun q : ℝ × E3 => q.1 * q.2 2)
    exact contDiff_fst.mul ((contDiff_apply ℝ ℝ 2).comp contDiff_snd)

variable (m : ℕ) (hm : 0 < m)

/-- Actual graph reconstruction gives injectivity of the frozen xy projection
on the whole original Bowl, including its boundary. -/
theorem negativeBowl_projection_injOn :
    InjOn PlanarLift.projection (negativeBowlSet m hm) := by
  intro p hp q hq hpq
  calc
    p = negativeBowlLift m hm (PlanarLift.projection p) :=
      (negativeBowlLift_projection m hm p hp).symm
    _ = negativeBowlLift m hm (PlanarLift.projection q) := congrArg _ hpq
    _ = q := negativeBowlLift_projection m hm q hq

/-- This holds at every real scale, in particular throughout the closed
flattening interval and at zero.  No division by the scale is used. -/
theorem verticalScale_injOn_negativeBowl (κ : ℝ) :
    InjOn (verticalScale κ) (negativeBowlSet m hm) := by
  intro p hp q hq hpq
  apply negativeBowl_projection_injOn m hm hp hq
  have h := congrArg PlanarLift.projection hpq
  simpa only [verticalScale_projection] using h

/-- Compactness upgrades the same restricted map to a closed topological
embedding, also at scale zero. -/
theorem verticalScale_bowl_isClosedEmbedding (κ : ℝ) :
    Topology.IsClosedEmbedding (fun p : Bowl m hm => verticalScale κ (p : E3)) := by
  let : CompactSpace (Bowl m hm) := bowl_compactSpace m hm
  have hcont : Continuous (fun p : E3 => verticalScale κ p) :=
    verticalScale_joint_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  apply (hcont.comp continuous_subtype_val).isClosedEmbedding
  intro p q hpq
  exact Subtype.ext (verticalScale_injOn_negativeBowl m hm κ p.property q.property hpq)

/-- The flattened endpoint is exactly the original planar carrier at height
zero, supplied from the literal negative graph. -/
theorem verticalScale_zero_image_negativeBowl :
    verticalScale 0 '' negativeBowlSet m hm =
      flatLift '' outerPlanarCarrier m hm := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨PlanarLift.projection p, negativeBowl_projection_mem m hm p hp,
      (verticalScale_zero p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨negativeBowlLift m hm p, negativeBowlLift_mem m hm p hp, ?_⟩
    rw [verticalScale_zero, projection_negativeBowlLift]

/-- The entire original common-width flat slit stays pointwise fixed. -/
theorem verticalScale_originalZeroSlitStrip (κ t y : ℝ)
    (hy : |y| ≤ slitHalfWidth m hm) :
    verticalScale κ (originalZeroSlitStrip m hm (t, y)) =
      originalZeroSlitStrip m hm (t, y) := by
  apply verticalScale_fixed_of_height_zero
  rw [originalZeroSlitStrip_formula m hm t y hy]
  rfl

/-- The stronger planar projection gap is proved from the original five-cell
slit and the actual x-slab corner support statement. -/
theorem originalZeroSlitStrip_projection_not_mem_outerPlanarCarrier (t y : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hy : |y| ≤ slitHalfWidth m hm) :
    PlanarLift.projection (originalZeroSlitStrip m hm (t, y)) ∉
      outerPlanarCarrier m hm := by
  have hhalf : slitHalfWidth m hm ≤ (1 / 2 : ℝ) := min_le_left _ _
  have hyabs : |y| < 1 := lt_of_le_of_lt (hy.trans hhalf) (by norm_num)
  have hb := abs_lt.mp hyabs
  have hY : y - 2 ∈ Ioo (-3 : ℝ) (-1) := ⟨by linarith, by linarith⟩
  have hLR : lLeft m hm (y - 2) < lRight m hm (y - 2) :=
    sub_pos.mp (l_width_pos m hm (y - 2))
  have hx : (1 - t) * lLeft m hm (y - 2) + t * lRight m hm (y - 2) ∈
      Ioo (lLeft m hm (y - 2)) (lRight m hm (y - 2)) := by
    constructor
    · nlinarith [mul_pos ht.1 (sub_pos.mpr hLR)]
    · nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hLR)]
  rw [originalZeroSlitStrip_formula m hm t y hy, projection_triple]
  exact open_slit_not_mem_outerPlanarCarrier m hm _ (y - 2) hY hx

/-- Every interior slit point misses the whole vertically moved Bowl,
including the fully flattened endpoint. -/
theorem originalZeroSlitStrip_interior_not_mem_verticalBowl (κ t y : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hy : |y| ≤ slitHalfWidth m hm) :
    originalZeroSlitStrip m hm (t, y) ∉ verticalScale κ '' negativeBowlSet m hm := by
  rintro ⟨p, hp, he⟩
  have hproj := negativeBowl_projection_mem m hm p hp
  have heproj := congrArg PlanarLift.projection he
  rw [verticalScale_projection] at heproj
  rw [heproj] at hproj
  exact originalZeroSlitStrip_projection_not_mem_outerPlanarCarrier m hm t y ht hy hproj

/-- Both complete attaching edges lie in every scaled Bowl because the edges
are original Bowl points of height zero. -/
theorem originalZeroSlitStrip_endpoints_mem_verticalBowl (κ y : ℝ)
    (hy : |y| ≤ slitHalfWidth m hm) :
    originalZeroSlitStrip m hm (0, y) ∈ verticalScale κ '' negativeBowlSet m hm ∧
      originalZeroSlitStrip m hm (1, y) ∈ verticalScale κ '' negativeBowlSet m hm := by
  have h := originalZeroSlitStrip_endpoints_mem_negativeBowl m hm y hy
  exact ⟨⟨_, h.1, verticalScale_originalZeroSlitStrip m hm κ 0 y hy⟩,
    ⟨_, h.2, verticalScale_originalZeroSlitStrip m hm κ 1 y hy⟩⟩

/-- The actual slit meets the whole scaled Bowl precisely on its two original
attaching edges, uniformly including scale zero. -/
theorem originalZeroSlitStrip_mem_verticalBowl_iff (κ t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ slitHalfWidth m hm) :
    originalZeroSlitStrip m hm (t, y) ∈ verticalScale κ '' negativeBowlSet m hm ↔
      t = 0 ∨ t = 1 := by
  constructor
  · intro hmem
    by_cases h0 : t = 0
    · exact Or.inl h0
    by_cases h1 : t = 1
    · exact Or.inr h1
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (fun h => h0 h.symm), lt_of_le_of_ne ht.2 h1⟩
    exact (originalZeroSlitStrip_interior_not_mem_verticalBowl m hm κ t y ht' hy hmem).elim
  · rintro (rfl | rfl)
    · exact (originalZeroSlitStrip_endpoints_mem_verticalBowl m hm κ y hy).1
    · exact (originalZeroSlitStrip_endpoints_mem_verticalBowl m hm κ y hy).2

/-- Literal set equality for the entire actual slit and the scaled whole
Bowl.  The right side is exactly the two common-width attaching edges. -/
theorem originalZeroSlitStrip_inter_verticalBowl (κ : ℝ) :
    (originalZeroSlitStrip m hm ''
      {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ |q.2| ≤ slitHalfWidth m hm}) ∩
        (verticalScale κ '' negativeBowlSet m hm) =
      originalZeroSlitStrip m hm ''
        {q : ℝ × ℝ | (q.1 = 0 ∨ q.1 = 1) ∧ |q.2| ≤ slitHalfWidth m hm} := by
  ext w
  constructor
  · rintro ⟨⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩, hb⟩
    exact ⟨(t, y), ⟨(originalZeroSlitStrip_mem_verticalBowl_iff m hm κ t y ht hy).mp hb, hy⟩, rfl⟩
  · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    have htIcc : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    exact ⟨⟨(t, y), ⟨htIcc, hy⟩, rfl⟩,
      (originalZeroSlitStrip_mem_verticalBowl_iff m hm κ t y htIcc hy).mpr ht⟩

end KnotHolonomy.ProofExecution20261018.Task0302.BowlVerticalFlattening
