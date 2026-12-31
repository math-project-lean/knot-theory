import KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl

/-!
# Actual physical-one Bowl slit and its original port axes

The original diagonal index zero denotes physical band `Fin.rev 0 = 1`.
This file constructs its open horizontal slit from the actual five graph
cells, uses the actual x-slab corner support statement, and binds the slit
endpoints to the actual first/last `portGraph` at physical width zero.
No assertion about a reference framing, a Bowl contribution, or a Gauss
degree is an input or a conclusion of these lemmas.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0302.BowlSlitBinding

open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting.DiagramEquivalence
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex
open DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertGlobalPortSources (portGraph portSource)

variable (m : ℕ) (hm : 0 < m)

private theorem portGraph_eq_portFoldAxis (a : Fin 4) (y : ℝ) :
    portGraph m hm a y = portFoldAmbient m hm a (y, 0) := by
  ext i
  fin_cases i <;> simp [portGraph, portFoldAmbient, DoubleTwistSeifertGlobalPortSources.frame]

/-- The literal lower horizontal slice of the five-cell unrounded carrier. -/
theorem unrounded_lower_slice_iff (x y : ℝ) (hy : y ∈ Ioo (-3 : ℝ) (-1)) :
    ![x, y] ∈ unroundedCarrier m hm ↔
      (-2 ≤ x ∧ x ≤ lLeft m hm y) ∨
      (lRight m hm y ≤ x ∧ x ≤ 2 * width m + 7) := by
  constructor
  · intro h
    rcases h with (((hT | hK) | hR) | hLL) | hLR
    · have hb : 1 ≤ y := hT.1.1
      linarith [hy.2]
    · have hb : -1 ≤ y := hK.1.1
      linarith [hy.2]
    · have hb : -1 ≤ y := hR.1.1
      linarith [hy.2]
    · exact Or.inl hLL.2
    · exact Or.inr hLR.2
  · rintro (hLL | hLR)
    · exact Or.inl (Or.inr ⟨⟨hy.1.le, hy.2.le⟩, hLL⟩)
    · exact Or.inr ⟨⟨hy.1.le, hy.2.le⟩, hLR⟩

/-- Every point of the closed slit lies in the second actual x-slab. -/
theorem closed_slit_x_mem_twistSlab (x y : ℝ)
    (hx : x ∈ Icc (lLeft m hm y) (lRight m hm y)) :
    x ∈ Icc (width m + 4) (2 * width m + 4) := by
  have hL := firstInverse_bounds (gap (firstR m hm) (y + 2))
  have hR := lastInverse_bounds m (gap (lastR m hm) (y + 2))
  have hW : width m = 2 * (m : ℝ) + 2 := rfl
  dsimp only [lLeft, lRight] at hx
  constructor <;> linarith [hx.1, hx.2, hL.1, hR.2]

/-- All corner motions fix the entire closed slit, by the actual x-slab condition. -/
theorem cornerComposition_fixed_closed_slit (x y : ℝ)
    (hx : x ∈ Icc (lLeft m hm y) (lRight m hm y)) :
    cornerComposition m ![x, y] = ![x, y] := by
  apply cornerComposition_fixed_twistSlabs
  exact Or.inr (closed_slit_x_mem_twistSlab m hm x y hx)

private theorem fixed_point_mem_homeomorph_image
    (e : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ)) (s : Set (Fin 2 → ℝ))
    (q : Fin 2 → ℝ) (hfix : e q = q) (hq : q ∈ e '' s) : q ∈ s := by
  rcases hq with ⟨p, hp, he⟩
  have hpq : p = q := e.injective (he.trans hfix.symm)
  exact hpq ▸ hp

/-- The open slit is outside the actual rounded planar carrier. -/
theorem open_slit_not_mem_outerPlanarCarrier (x y : ℝ)
    (hy : y ∈ Ioo (-3 : ℝ) (-1))
    (hx : x ∈ Ioo (lLeft m hm y) (lRight m hm y)) :
    ![x, y] ∉ outerPlanarCarrier m hm := by
  have hfix := cornerComposition_fixed_closed_slit m hm x y ⟨hx.1.le, hx.2.le⟩
  intro hmem
  have hq : ![x, y] ∈ unroundedCarrier m hm :=
    fixed_point_mem_homeomorph_image (cornerComposition m) (unroundedCarrier m hm)
      ![x, y] hfix hmem
  rcases (unrounded_lower_slice_iff m hm x y hy).mp hq with h | h
  · exact (not_le_of_gt hx.1) h.2
  · exact (not_le_of_gt hx.2) h.1

/-- No height over an interior slit point belongs to the actual negative Bowl. -/
theorem open_slit_column_not_mem_negativeBowl (x y z : ℝ)
    (hy : y ∈ Ioo (-3 : ℝ) (-1))
    (hx : x ∈ Ioo (lLeft m hm y) (lRight m hm y)) :
    ![x, y, z] ∉ negativeBowlSet m hm := by
  intro hw
  have hp := negativeBowl_projection_mem m hm ![x, y, z] hw
  have hprojection : PlanarLift.projection ![x, y, z] = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  rw [hprojection] at hp
  exact open_slit_not_mem_outerPlanarCarrier m hm x y hy hx hp

/-- Binding through the original fold chart; the radius is supplied by the model. -/
theorem portGraph_projection_eq_localCapPoint (a : Fin 4) (y : ℝ)
    (hy : |y| < 2 * endRadius m hm a) :
    PlanarLift.projection (portGraph m hm a y) = localCapPoint m hm a y 0 := by
  rw [portGraph_eq_portFoldAxis, portFoldAmbient_projection]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]
  exact endPlaneForward_localCapPoint m hm a y 0 hy

/-- The actual first physical-one port axis, with its original physical-y parameter. -/
theorem physical1_first_portGraph (y : ℝ)
    (hy : |y| < 2 * endRadius m hm (firstCapIndex (1 : Fin 2))) :
    portGraph m hm (firstCapIndex (1 : Fin 2)) y =
      ![lLeft m hm (y - 2), y - 2, 0] := by
  have hp := portGraph_projection_eq_localCapPoint m hm (firstCapIndex (1 : Fin 2)) y hy
  ext i
  fin_cases i
  · simpa [firstCapIndex, localCapPoint] using congrFun hp 0
  · simpa [firstCapIndex, localCapPoint] using congrFun hp 1
  · rfl

/-- The actual last physical-one port axis, with its original physical-y parameter. -/
theorem physical1_last_portGraph (y : ℝ)
    (hy : |y| < 2 * endRadius m hm (lastCapIndex (1 : Fin 2))) :
    portGraph m hm (lastCapIndex (1 : Fin 2)) y =
      ![lRight m hm (y - 2), y - 2, 0] := by
  have hp := portGraph_projection_eq_localCapPoint m hm (lastCapIndex (1 : Fin 2)) y hy
  ext i
  fin_cases i
  · simpa [lastCapIndex, localCapPoint] using congrFun hp 0
  · simpa [lastCapIndex, localCapPoint] using congrFun hp 1
  · rfl

/-- The first actual fold collar uses the left slit axis and the original negative square. -/
theorem physical1_first_portFoldAmbient (y ρ : ℝ)
    (hy : |y| < 2 * endRadius m hm (firstCapIndex (1 : Fin 2))) :
    portFoldAmbient m hm (firstCapIndex (1 : Fin 2)) (y, ρ) =
      ![lLeft m hm (y - 2) - ρ ^ 2, y - 2, -ρ] := by
  have hp := endPlaneForward_localCapPoint m hm (firstCapIndex (1 : Fin 2)) y
    (insideSign (firstCapIndex (1 : Fin 2)) * ρ ^ 2) hy
  rw [←portFoldAmbient_projection m hm (firstCapIndex (1 : Fin 2)) (y, ρ)] at hp
  ext i
  fin_cases i
  · simpa [firstCapIndex, localCapPoint, insideSign, attachingSides, strandSign,
      sub_eq_add_neg] using congrFun hp 0
  · simpa [firstCapIndex, localCapPoint] using congrFun hp 1
  · rfl

/-- The last actual fold collar uses the right slit axis and the original positive square. -/
theorem physical1_last_portFoldAmbient (y ρ : ℝ)
    (hy : |y| < 2 * endRadius m hm (lastCapIndex (1 : Fin 2))) :
    portFoldAmbient m hm (lastCapIndex (1 : Fin 2)) (y, ρ) =
      ![lRight m hm (y - 2) + ρ ^ 2, y - 2, -ρ] := by
  have hp := endPlaneForward_localCapPoint m hm (lastCapIndex (1 : Fin 2)) y
    (insideSign (lastCapIndex (1 : Fin 2)) * ρ ^ 2) hy
  rw [←portFoldAmbient_projection m hm (lastCapIndex (1 : Fin 2)) (y, ρ)] at hp
  ext i
  fin_cases i
  · simpa [lastCapIndex, localCapPoint, insideSign, attachingSides, strandSign] using congrFun hp 0
  · simpa [lastCapIndex, localCapPoint] using congrFun hp 1
  · rfl

/-- The original diagonal-zero first axis is the left end of the physical-one slit. -/
theorem originalZero_first_portGraph_zero :
    portGraph m hm (firstCapIndex (Fin.rev (0 : Fin 2))) 0 =
      ![lLeft m hm (-2), -2, 0] := by
  have hr := endRadius_pos m hm (firstCapIndex (1 : Fin 2))
  simpa using physical1_first_portGraph m hm 0 (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hr)

/-- The original diagonal-zero last axis is the right end of the physical-one slit. -/
theorem originalZero_last_portGraph_zero :
    portGraph m hm (lastCapIndex (Fin.rev (0 : Fin 2))) 0 =
      ![lRight m hm (-2), -2, 0] := by
  have hr := endRadius_pos m hm (lastCapIndex (1 : Fin 2))
  simpa using physical1_last_portGraph m hm 0 (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hr)

/-- The actual original first/last axes are distinct in the first-to-last x direction. -/
theorem originalZero_port_axes_x_lt :
    portGraph m hm (firstCapIndex (Fin.rev (0 : Fin 2))) 0 0 <
      portGraph m hm (lastCapIndex (Fin.rev (0 : Fin 2))) 0 0 := by
  rw [originalZero_first_portGraph_zero, originalZero_last_portGraph_zero]
  exact sub_pos.mp (l_width_pos m hm (-2))

/-- Every interior affine point between the two actual original axes misses the Bowl. -/
theorem originalZero_open_port_segment_not_mem_negativeBowl (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) • portGraph m hm (firstCapIndex (Fin.rev (0 : Fin 2))) 0 +
      t • portGraph m hm (lastCapIndex (Fin.rev (0 : Fin 2))) 0 ∉ negativeBowlSet m hm := by
  rw [originalZero_first_portGraph_zero, originalZero_last_portGraph_zero]
  have hLR : lLeft m hm (-2) < lRight m hm (-2) := sub_pos.mp (l_width_pos m hm (-2))
  have hx : (1 - t) * lLeft m hm (-2) + t * lRight m hm (-2) ∈
      Ioo (lLeft m hm (-2)) (lRight m hm (-2)) := by
    constructor
    · nlinarith [mul_pos ht.1 (sub_pos.mpr hLR)]
    · nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hLR)]
  have he : (1 - t) • (![lLeft m hm (-2), -2, 0] : Fin 3 → ℝ) +
      t • ![lRight m hm (-2), -2, 0] =
      ![(1 - t) * lLeft m hm (-2) + t * lRight m hm (-2), -2, 0] := by
    ext i
    fin_cases i <;> simp <;> ring
  rw [he]
  exact open_slit_column_not_mem_negativeBowl m hm _ (-2) 0 (by norm_num) hx

/-- A positive common width, chosen inside both actual attaching collars. -/
def slitHalfWidth : ℝ :=
  min (1 / 2) (min (endRadius m hm (firstCapIndex (1 : Fin 2)))
    (endRadius m hm (lastCapIndex (1 : Fin 2))))

theorem slitHalfWidth_pos : 0 < slitHalfWidth m hm :=
  lt_min (by norm_num) (lt_min (endRadius_pos m hm _) (endRadius_pos m hm _))

private theorem slitHalfWidth_bounds (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) :
    |y| < 1 ∧
      |y| < 2 * endRadius m hm (firstCapIndex (1 : Fin 2)) ∧
      |y| < 2 * endRadius m hm (lastCapIndex (1 : Fin 2)) := by
  have hhalf : slitHalfWidth m hm ≤ (1 / 2 : ℝ) := min_le_left _ _
  have hfirst : slitHalfWidth m hm ≤ endRadius m hm (firstCapIndex (1 : Fin 2)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hlast : slitHalfWidth m hm ≤ endRadius m hm (lastCapIndex (1 : Fin 2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hfirstpos := endRadius_pos m hm (firstCapIndex (1 : Fin 2))
  have hlastpos := endRadius_pos m hm (lastCapIndex (1 : Fin 2))
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The planar strip uses the original diagonal-zero port axes themselves. -/
def originalZeroSlitStrip (q : ℝ × ℝ) : Fin 3 → ℝ :=
  (1 - q.1) • portGraph m hm (firstCapIndex (Fin.rev (0 : Fin 2))) q.2 +
    q.1 • portGraph m hm (lastCapIndex (Fin.rev (0 : Fin 2))) q.2

/-- Actual port graphs are smooth, so this is a smooth ambient strip map. -/
theorem originalZeroSlitStrip_smooth : ContDiff ℝ ∞ (originalZeroSlitStrip m hm) := by
  have hfirst := DoubleTwistSeifertGlobalPortSeparation.portGraph_smooth m hm
    (firstCapIndex (Fin.rev (0 : Fin 2)))
  have hlast := DoubleTwistSeifertGlobalPortSeparation.portGraph_smooth m hm
    (lastCapIndex (Fin.rev (0 : Fin 2)))
  exact ((contDiff_const.sub contDiff_fst).smul (hfirst.comp contDiff_snd)).add
    (contDiff_fst.smul (hlast.comp contDiff_snd))

/-- Both whole strip ends coincide with the corresponding actual physical port axes. -/
theorem originalZeroSlitStrip_endpoints (y : ℝ) :
    originalZeroSlitStrip m hm (0, y) =
      portGraph m hm (firstCapIndex (Fin.rev (0 : Fin 2))) y ∧
    originalZeroSlitStrip m hm (1, y) =
      portGraph m hm (lastCapIndex (Fin.rev (0 : Fin 2))) y := by
  simp [originalZeroSlitStrip]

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

/-- Both complete attaching edges, at the produced width, are inside the actual Bowl. -/
theorem originalZeroSlitStrip_endpoints_mem_negativeBowl (y : ℝ)
    (hy : |y| ≤ slitHalfWidth m hm) :
    originalZeroSlitStrip m hm (0, y) ∈ negativeBowlSet m hm ∧
    originalZeroSlitStrip m hm (1, y) ∈ negativeBowlSet m hm := by
  have hfirst : |y| ≤ endRadius m hm (firstCapIndex (1 : Fin 2)) :=
    hy.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlast : |y| ≤ endRadius m hm (lastCapIndex (1 : Fin 2)) :=
    hy.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [(originalZeroSlitStrip_endpoints m hm y).1,
    (originalZeroSlitStrip_endpoints m hm y).2]
  exact ⟨portGraph_mem_negativeBowl m hm _ y hfirst,
    portGraph_mem_negativeBowl m hm _ y hlast⟩

/-- On the internally chosen width, this strip is the literal five-cell slit strip. -/
theorem originalZeroSlitStrip_formula (t y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) :
    originalZeroSlitStrip m hm (t, y) =
      ![(1 - t) * lLeft m hm (y - 2) + t * lRight m hm (y - 2), y - 2, 0] := by
  have hb := slitHalfWidth_bounds m hm y hy
  have hfirst := physical1_first_portGraph m hm y hb.2.1
  have hlast := physical1_last_portGraph m hm y hb.2.2
  change (1 - t) • portGraph m hm (firstCapIndex (1 : Fin 2)) y +
    t • portGraph m hm (lastCapIndex (1 : Fin 2)) y = _
  rw [hfirst, hlast]
  ext i
  fin_cases i <;> simp <;> ring

/-- The actual common-width strip is injective, including both whole attaching edges. -/
theorem originalZeroSlitStrip_injOn :
    InjOn (originalZeroSlitStrip m hm) {q : ℝ × ℝ | |q.2| ≤ slitHalfWidth m hm} := by
  rintro ⟨t, y⟩ hy ⟨s, z⟩ hz he
  rw [originalZeroSlitStrip_formula m hm t y hy,
    originalZeroSlitStrip_formula m hm s z hz] at he
  have he1 := congrFun he 1
  have hyz : y = z := by simpa using he1
  subst z
  have he0 := congrFun he 0
  have hprod : (t - s) * (lRight m hm (y - 2) - lLeft m hm (y - 2)) = 0 := by
    dsimp at he0
    nlinarith [he0]
  have hts : t = s := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
    (ne_of_gt (l_width_pos m hm (y - 2))))
  exact Prod.ext hts rfl

/-- The full common-width open strip avoids the actual Bowl; no avoidance premise is used. -/
theorem originalZeroSlitStrip_interior_not_mem_negativeBowl (t y : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hy : |y| ≤ slitHalfWidth m hm) :
    originalZeroSlitStrip m hm (t, y) ∉ negativeBowlSet m hm := by
  rw [originalZeroSlitStrip_formula m hm t y hy]
  have hyabs := abs_lt.mp (slitHalfWidth_bounds m hm y hy).1
  have hY : y - 2 ∈ Ioo (-3 : ℝ) (-1) := ⟨by linarith, by linarith⟩
  have hLR : lLeft m hm (y - 2) < lRight m hm (y - 2) :=
    sub_pos.mp (l_width_pos m hm (y - 2))
  have hx : (1 - t) * lLeft m hm (y - 2) + t * lRight m hm (y - 2) ∈
      Ioo (lLeft m hm (y - 2)) (lRight m hm (y - 2)) := by
    constructor
    · nlinarith [mul_pos ht.1 (sub_pos.mpr hLR)]
    · nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hLR)]
  exact open_slit_column_not_mem_negativeBowl m hm _ (y - 2) 0 hY hx

/-- The produced actual planar band meets the Bowl exactly on its two attaching edges. -/
theorem originalZeroSlitStrip_mem_negativeBowl_iff (t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ slitHalfWidth m hm) :
    originalZeroSlitStrip m hm (t, y) ∈ negativeBowlSet m hm ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hmem
    by_cases h0 : t = 0
    · exact Or.inl h0
    by_cases h1 : t = 1
    · exact Or.inr h1
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (fun h => h0 h.symm), lt_of_le_of_ne ht.2 h1⟩
    exact (originalZeroSlitStrip_interior_not_mem_negativeBowl m hm t y ht' hy hmem).elim
  · rintro (rfl | rfl)
    · exact (originalZeroSlitStrip_endpoints_mem_negativeBowl m hm y hy).1
    · exact (originalZeroSlitStrip_endpoints_mem_negativeBowl m hm y hy).2

#check originalZero_first_portGraph_zero
#check originalZero_last_portGraph_zero
#check originalZero_open_port_segment_not_mem_negativeBowl
#check originalZeroSlitStrip_smooth
#check originalZeroSlitStrip_injOn
#check originalZeroSlitStrip_endpoints_mem_negativeBowl
#check originalZeroSlitStrip_interior_not_mem_negativeBowl
#check originalZeroSlitStrip_mem_negativeBowl_iff
#print axioms originalZero_first_portGraph_zero
#print axioms originalZero_last_portGraph_zero
#print axioms originalZero_open_port_segment_not_mem_negativeBowl
#print axioms originalZeroSlitStrip_smooth
#print axioms originalZeroSlitStrip_injOn
#print axioms originalZeroSlitStrip_endpoints_mem_negativeBowl
#print axioms originalZeroSlitStrip_interior_not_mem_negativeBowl
#print axioms originalZeroSlitStrip_mem_negativeBowl_iff

end KnotHolonomy.ProofExecution20261018.Task0302.BowlSlitBinding
