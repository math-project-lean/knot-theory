import KnotHolonomy.ProofExecution20261018.Task0302ActualBandParallelStrip

/-!
# The actual physical-zero Bowl connector for the original 11 entry

Physical zero attaches at cap1 and cap3.  The original K-cell contains the
entire affine row between its two boundary graphs.  That row lies in the
original first twist x-slab, so the actual corner composition fixes it.
Lifting it by the original negative square-root graph gives a continuous
family of actual Bowl paths with exactly the original port endpoints.

The physical y coordinate is the family parameter itself.  Distinct widths
therefore give disjoint complete paths, and the actual height is strictly
negative at every interior time.  No whole-Bowl translation, flattening,
normal-field comparison, or desired framing value is asserted here.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenBowlConnector

open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting.DiagramEquivalence
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex
open DoubleTwistSeifertOuterPlanarCarrier DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertGlobalPortSources (portGraph)
open ActualBandParallelStrip ActualFoldStraightening BowlSlitBinding

attribute [local irreducible] cornerComposition

local notation "P" => Fin 2 → ℝ
local notation "R3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The same already generated physical width also fits the physical-zero
first cap, because the corresponding original cap radii are equal. -/
theorem collarHalfWidth_le_first0 : collarHalfWidth m hm ≤ endRadius m hm 1 := by
  have h := collarHalfWidth_le_first m hm
  change collarHalfWidth m hm ≤ endRadius m hm (firstCapIndex (0 : Fin 2))
  rw [firstCapIndex_radius]
  simpa only [firstCapIndex_radius] using h

theorem collarHalfWidth_le_last0 : collarHalfWidth m hm ≤ endRadius m hm 3 := by
  have h := collarHalfWidth_le_last m hm
  change collarHalfWidth m hm ≤ endRadius m hm (lastCapIndex (0 : Fin 2))
  rw [lastCapIndex_radius]
  simpa only [lastCapIndex_radius] using h

private theorem width_mem_open_row (y : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    y ∈ Ioo (-1 : ℝ) 1 := by
  have hb := abs_le.mp hy
  have hδ := collarHalfWidth_le_sixteenth m hm
  constructor <;> linarith

private theorem k_row_bounds (y : ℝ) :
    1 ≤ kLeft m hm y ∧ kRight m hm y ≤ width m - 1 := by
  have hL := firstInverse_bounds (gap (firstR m hm) y)
  have hR := lastInverse_bounds m (gap (lastR m hm) y)
  dsimp [kLeft, kRight, width]
  constructor
  · linarith [hL.1]
  · linarith [hR.2]

/-- Literal first-to-last affine row in the original K-cell. -/
def planarConnector (q : ℝ × ℝ) : P :=
  ![(1 - q.1) * kLeft m hm q.2 + q.1 * kRight m hm q.2, q.2]

theorem planarConnector_continuous : Continuous (planarConnector m hm) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((continuous_const.sub continuous_fst).mul
      ((kLeft_continuous m hm).comp continuous_snd)).add
      (continuous_fst.mul ((kRight_continuous m hm).comp continuous_snd))
  · exact continuous_snd

theorem planarConnector_endpoints (y : ℝ) :
    planarConnector m hm (0, y) = ![kLeft m hm y, y] ∧
      planarConnector m hm (1, y) = ![kRight m hm y, y] := by
  simp [planarConnector]

theorem planarConnector_coordinate_one (t y : ℝ) :
    planarConnector m hm (t, y) 1 = y := rfl

theorem planarConnector_x_bounds (t y : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    planarConnector m hm (t, y) 0 ∈ Icc (kLeft m hm y) (kRight m hm y) := by
  have hw := k_width_pos m hm y
  change kLeft m hm y ≤ (1 - t) * kLeft m hm y + t * kRight m hm y ∧
    (1 - t) * kLeft m hm y + t * kRight m hm y ≤ kRight m hm y
  constructor
  · nlinarith [mul_nonneg ht.1 hw.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hw.le]

/-- Every row point is in the first original twist slab.  This invokes the
actual corner support theorem, without unfolding the eight corner maps. -/
theorem planarConnector_corner_fixed (t y : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    cornerComposition m (planarConnector m hm (t, y)) = planarConnector m hm (t, y) := by
  apply cornerComposition_fixed_twistSlabs
  have hx := planarConnector_x_bounds m hm t y ht
  have hb := k_row_bounds m hm y
  exact Or.inl ⟨by linarith [hx.1, hb.1], by linarith [hx.2, hb.2]⟩

theorem planarConnector_mem_kCell (t y : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : |y| ≤ collarHalfWidth m hm) : planarConnector m hm (t, y) ∈ kCell m hm := by
  have hy' := width_mem_open_row m hm y hy
  exact ⟨⟨hy'.1.le, hy'.2.le⟩, planarConnector_x_bounds m hm t y ht⟩

private theorem kCell_subset_unroundedCarrier : kCell m hm ⊆ unroundedCarrier m hm := by
  intro p hp
  exact Or.inl (Or.inl (Or.inl (Or.inr hp)))

theorem planarConnector_mem (t y : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : |y| ≤ collarHalfWidth m hm) :
    planarConnector m hm (t, y) ∈ outerPlanarCarrier m hm := by
  exact ⟨planarConnector m hm (t, y),
    kCell_subset_unroundedCarrier m hm (planarConnector_mem_kCell m hm t y ht hy),
    planarConnector_corner_fixed m hm t y ht⟩

/-- Interior times belong to the genuine rounded carrier interior. -/
theorem planarConnector_mem_interior (t y : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : |y| ≤ collarHalfWidth m hm) :
    planarConnector m hm (t, y) ∈ interior (outerPlanarCarrier m hm) := by
  have hK : planarConnector m hm (t, y) ∈ interior (kCell m hm) := by
    rw [kCell, graphCell_interior _ _ _ _ (kLeft_continuous m hm)
      (kRight_continuous m hm) (k_width_pos m hm)]
    change y ∈ Ioo (-1 : ℝ) 1 ∧
      kLeft m hm y < (1 - t) * kLeft m hm y + t * kRight m hm y ∧
      (1 - t) * kLeft m hm y + t * kRight m hm y < kRight m hm y
    have hw := k_width_pos m hm y
    refine ⟨width_mem_open_row m hm y hy, ?_, ?_⟩
    · nlinarith [mul_pos ht.1 hw]
    · nlinarith [mul_pos (sub_pos.mpr ht.2) hw]
  rw [outerPlanarCarrier, ← Homeomorph.image_interior]
  exact ⟨planarConnector m hm (t, y),
    interior_mono (kCell_subset_unroundedCarrier m hm) hK,
    planarConnector_corner_fixed m hm t y ⟨ht.1.le, ht.2.le⟩⟩

/-- The original defining function is strictly positive on the entire
open K-cell row, at the already generated physical width. -/
theorem definingFunction_planarConnector_pos (t y : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : |y| ≤ collarHalfWidth m hm) :
    0 < definingFunction m hm (planarConnector m hm (t, y)) :=
  (definingFunction_pos_iff m hm _).mpr (planarConnector_mem_interior m hm t y ht hy)

/-- The original physical-zero cap1 axis, with its literal physical y. -/
theorem physical0_first_portGraph (y : ℝ) (hy : |y| < 2 * endRadius m hm 1) :
    portGraph m hm 1 y = ![kLeft m hm y, y, 0] := by
  have hp := portGraph_projection_eq_localCapPoint m hm 1 y hy
  ext i
  fin_cases i
  · simpa [localCapPoint] using congrFun hp 0
  · simpa [localCapPoint] using congrFun hp 1
  · rfl

/-- The original physical-zero cap3 axis, with its literal physical y. -/
theorem physical0_last_portGraph (y : ℝ) (hy : |y| < 2 * endRadius m hm 3) :
    portGraph m hm 3 y = ![kRight m hm y, y, 0] := by
  have hp := portGraph_projection_eq_localCapPoint m hm 3 y hy
  ext i
  fin_cases i
  · simpa [localCapPoint] using congrFun hp 0
  · simpa [localCapPoint] using congrFun hp 1
  · rfl

private theorem portGraph_eq_portFoldAxis (a : Fin 4) (y : ℝ) :
    portGraph m hm a y = portFoldAmbient m hm a (y, 0) := by
  ext i
  fin_cases i <;> simp [portGraph, portFoldAmbient, DoubleTwistSeifertGlobalPortSources.frame]

private theorem portGraph_mem_negativeBowl (a : Fin 4) (y : ℝ)
    (hy : |y| ≤ endRadius m hm a) : portGraph m hm a y ∈ negativeBowlSet m hm := by
  rw [portGraph_eq_portFoldAxis]
  apply portFold_mem_bowl
  have hb := abs_le.mp hy
  have hr := endRadius_pos m hm a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change -3 * endRadius m hm a / 2 ≤ y
    linarith [hb.1]
  · change y ≤ 3 * endRadius m hm a / 2
    linarith [hb.2]
  · norm_num

/-- The actual original negative Bowl graph over the literal K-cell row. -/
def bowlConnector (q : ℝ × ℝ) : R3 :=
  negativeBowlLift m hm (planarConnector m hm q)

theorem bowlConnector_continuous : Continuous (bowlConnector m hm) :=
  (negativeBowlLift_continuous m hm).comp (planarConnector_continuous m hm)

theorem bowlConnector_projection (q : ℝ × ℝ) :
    PlanarLift.projection (bowlConnector m hm q) = planarConnector m hm q :=
  projection_negativeBowlLift m hm _

theorem bowlConnector_coordinate_zero (t y : ℝ) :
    bowlConnector m hm (t, y) 0 = (1 - t) * kLeft m hm y + t * kRight m hm y := rfl

theorem bowlConnector_coordinate_one (t y : ℝ) :
    bowlConnector m hm (t, y) 1 = y := rfl

theorem bowlConnector_mem (t y : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : |y| ≤ collarHalfWidth m hm) : bowlConnector m hm (t, y) ∈ negativeBowlSet m hm :=
  negativeBowlLift_mem m hm _ (planarConnector_mem m hm t y ht hy)

theorem bowlConnector_height_nonpos (t y : ℝ) : bowlConnector m hm (t, y) 2 ≤ 0 :=
  neg_nonpos.mpr (Real.sqrt_nonneg _)

/-- Genuine strict depth inside the original Bowl.  This excludes replacing
the K-cell return by its coincident planar band projection. -/
theorem bowlConnector_height_neg (t y : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : |y| ≤ collarHalfWidth m hm) : bowlConnector m hm (t, y) 2 < 0 := by
  change -Real.sqrt (definingFunction m hm (planarConnector m hm (t, y))) < 0
  exact neg_neg_of_pos (Real.sqrt_pos.mpr ((definingFunction_pos_iff m hm _).mpr
    (planarConnector_mem_interior m hm t y ht hy)))

/-- The exact original cap1/cap3 endpoints, in first-to-last order. -/
theorem bowlConnector_port_endpoints (y : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    bowlConnector m hm (0, y) = portGraph m hm 1 y ∧
      bowlConnector m hm (1, y) = portGraph m hm 3 y := by
  have hy0 := hy.trans (collarHalfWidth_le_first0 m hm)
  have hy1 := hy.trans (collarHalfWidth_le_last0 m hm)
  have hp0 := physical0_first_portGraph m hm y (by linarith [endRadius_pos m hm 1])
  have hp1 := physical0_last_portGraph m hm y (by linarith [endRadius_pos m hm 3])
  have hproj0 : planarConnector m hm (0, y) = PlanarLift.projection (portGraph m hm 1 y) := by
    rw [hp0, (planarConnector_endpoints m hm y).1]
    ext i
    fin_cases i <;> rfl
  have hproj1 : planarConnector m hm (1, y) = PlanarLift.projection (portGraph m hm 3 y) := by
    rw [hp1, (planarConnector_endpoints m hm y).2]
    ext i
    fin_cases i <;> rfl
  constructor
  · unfold bowlConnector
    rw [hproj0]
    exact negativeBowlLift_projection m hm _ (portGraph_mem_negativeBowl m hm 1 y hy0)
  · unfold bowlConnector
    rw [hproj1]
    exact negativeBowlLift_projection m hm _ (portGraph_mem_negativeBowl m hm 3 y hy1)

/-- The physical y parameter is recovered globally from the actual points. -/
theorem bowlConnector_parameter_eq_of_eq (t s y z : ℝ)
    (he : bowlConnector m hm (t, y) = bowlConnector m hm (s, z)) : y = z :=
  congrFun he 1

theorem bowlConnector_injective : Injective (bowlConnector m hm) := by
  rintro ⟨t, y⟩ ⟨s, z⟩ he
  have hyz := bowlConnector_parameter_eq_of_eq m hm t s y z he
  subst z
  have hx := congrFun he 0
  change (1 - t) * kLeft m hm y + t * kRight m hm y =
    (1 - s) * kLeft m hm y + s * kRight m hm y at hx
  have hw := k_width_pos m hm y
  have hts : t = s := by nlinarith
  simp [hts]

def bowlConnectorPath (y : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    Path (portGraph m hm 1 y) (portGraph m hm 3 y) where
  toFun t := bowlConnector m hm ((t : ℝ), y)
  continuous_toFun := by
    exact Continuous.comp (g := bowlConnector m hm)
      (f := fun t : unitInterval => ((t : ℝ), y))
      (bowlConnector_continuous m hm)
      (continuous_subtype_val.prodMk continuous_const)
  source' := (bowlConnector_port_endpoints m hm y hy).1
  target' := (bowlConnector_port_endpoints m hm y hy).2

theorem bowlConnectorPath_apply (y : ℝ) (hy : |y| ≤ collarHalfWidth m hm)
    (t : unitInterval) : bowlConnectorPath m hm y hy t = bowlConnector m hm ((t : ℝ), y) := rfl

theorem bowlConnectorPath_mem (y : ℝ) (hy : |y| ≤ collarHalfWidth m hm)
    (t : unitInterval) : bowlConnectorPath m hm y hy t ∈ negativeBowlSet m hm :=
  bowlConnector_mem m hm t y t.property hy

theorem bowlConnectorPath_ranges_disjoint (y z : ℝ)
    (hy : |y| ≤ collarHalfWidth m hm) (hz : |z| ≤ collarHalfWidth m hm) (hyz : y ≠ z) :
    Disjoint (range (bowlConnectorPath m hm y hy)) (range (bowlConnectorPath m hm z hz)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨t, ht⟩ ⟨s, hs⟩
  exact hyz (bowlConnector_parameter_eq_of_eq m hm t s y z (ht.trans hs.symm))

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenBowlConnector
