import CT01NativeOpenEdgeClock
noncomputable section
set_option autoImplicit false
open Set
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
namespace CT01NativeBandClockGap
def gap (m : ℕ) (hm : 0 < m) (w : Width) : ℝ :=
  lastWidthClock m hm w - firstWidthClock m hm w

theorem gap_ne_zero (m : ℕ) (hm : 0 < m) (w : Width) : gap m hm w ≠ 0 := by
  intro hz
  have hz' : lastWidthClock m hm w - firstWidthClock m hm w = 0 := hz
  let H := bandRectangleHomeomorph m hm
  have e : H ((0 : unitInterval),w) = H ((1 : unitInterval),w) := by
    apply Subtype.ext
    exact (bandRectangleHomeomorph_formula m hm (0,w)).trans
      (Eq.trans (congrArg (fun k : ℝ => KnotHolonomy.Family.DoubleTwistSeifertBandDomain.bandCoordinates.symm (k,w.val))
        (by simp only [hz',zero_mul,add_zero]))
        (bandRectangleHomeomorph_formula m hm (1,w)).symm)
  have e01 := congrArg (fun r : Rect => r.1.val) (H.injective e)
  exact zero_ne_one e01

theorem gap_continuous (m : ℕ) (hm : 0 < m) : Continuous (gap m hm) :=
  (lastWidthClock m hm).continuous.sub (firstWidthClock m hm).continuous
/-- The gap is nonzero on the whole actual width interval, hence has the
same sign at the two specified exposed sides. No sign convention is imposed. -/
theorem endpoint_gap_same_sign (m : ℕ) (hm : 0 < m) :
    let a : Width := ⟨-1,le_rfl,by norm_num⟩
    let b : Width := ⟨1,by norm_num,le_rfl⟩
    (0 < gap m hm a ∧ 0 < gap m hm b) ∨ (gap m hm a < 0 ∧ gap m hm b < 0) := by
  let a : Width := ⟨-1,le_rfl,by norm_num⟩
  let b : Width := ⟨1,by norm_num,le_rfl⟩
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  let g : ℝ → ℝ := fun t => gap m hm (Set.projIcc (-1) 1 hab t)
  have cg : Continuous g := (gap_continuous m hm).comp continuous_projIcc
  have gn (t : ℝ) : g t ≠ 0 := gap_ne_zero m hm _
  have ea : g (-1) = gap m hm a := by
    change gap m hm (Set.projIcc (-1) 1 hab (-1)) = gap m hm a
    rw [Set.projIcc_of_mem hab a.property]
  have eb : g 1 = gap m hm b := by
    change gap m hm (Set.projIcc (-1) 1 hab 1) = gap m hm b
    rw [Set.projIcc_of_mem hab b.property]
  change (0 < gap m hm a ∧ 0 < gap m hm b) ∨ (gap m hm a < 0 ∧ gap m hm b < 0)
  rw [← ea,← eb]
  rcases lt_or_gt_of_ne (gn (-1)) with hlo | hhi
  · right
    refine ⟨hlo,?_⟩
    by_contra! h
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc hab cg.continuousOn ⟨hlo.le,h⟩
    exact gn t ht
  · left
    refine ⟨hhi,?_⟩
    by_contra! h
    have hf : Continuous (fun t => -g t) := cg.neg
    have h₁ : -g (-1) ≤ 0 := (neg_nonpos.mpr hhi.le)
    have h₂ : 0 ≤ -g 1 := (neg_nonneg.mpr h)
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc hab hf.continuousOn ⟨h₁,h₂⟩
    exact gn t (neg_eq_zero.mp ht)

#print axioms gap_ne_zero
#print axioms gap_continuous
#print axioms endpoint_gap_same_sign
end CT01NativeBandClockGap
