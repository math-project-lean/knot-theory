import KnotHolonomy.Topology.FourPuncturedPlane
import KnotHolonomy.Topology.BasedVanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! The first genuine separated-puncture van Kampen cut of the overlap plane.
The two factors are actual open subsets of the frozen punctured plane; their
intersection is a proved contractible vertical strip. No free rank is assumed. -/

noncomputable section
open Set Function
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Topology.FourPuncturedPlaneSplit

open KnotHolonomy.Family.DoubleTwistComplementCover
open KnotHolonomy.Family.DoubleTwistOverlapRetraction
open FourPuncturedPlane

/-- The actual two-puncture left and right regions. -/
def leftRegion : Set PuncturedPlane := {p | p.val 0 < 1 / 2}
def rightRegion : Set PuncturedPlane := {p | -(1 / 2) < p.val 0}

abbrev LeftRegion := ↥leftRegion
abbrev RightRegion := ↥rightRegion
abbrev MiddleRegion := ↥(leftRegion ∩ rightRegion : Set PuncturedPlane)

theorem leftRegion_isOpen : IsOpen leftRegion :=
  isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const

theorem rightRegion_isOpen : IsOpen rightRegion :=
  isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)

theorem regions_cover : leftRegion ∪ rightRegion = univ := by
  ext p
  simp only [mem_union, mem_univ, iff_true]
  change p.val 0 < 1 / 2 ∨ -(1 / 2) < p.val 0
  by_cases hp : p.val 0 < 1 / 2
  · exact Or.inl hp
  · exact Or.inr (by linarith)

theorem basePoint_mem_middle : planeBasePoint ∈ leftRegion ∩ rightRegion := by
  constructor <;> norm_num [leftRegion, rightRegion, planeBasePoint]

def strip : Set Plane := {p | -(1 / 2) < p 0 ∧ p 0 < 1 / 2}

/-- The entire overlap of the cut is free of the actual four punctures. -/
theorem strip_avoids (p : Plane) (hp : p ∈ strip) : p ∉ range puncture := by
  rintro ⟨j, hj⟩
  have hx := congrFun hj 0
  dsimp [strip] at hp
  fin_cases j <;> norm_num [puncture, cutY] at hx <;> linarith [hp.1, hp.2]

/-- The actual intersection is homeomorphic to the ordinary open vertical strip. -/
def middleStripHomeomorph : MiddleRegion ≃ₜ strip where
  toFun p := ⟨p.val.val, ⟨p.property.2, p.property.1⟩⟩
  invFun p := ⟨⟨p.val, strip_avoids p.val p.property⟩,
    ⟨p.property.2, p.property.1⟩⟩
  left_inv p := by rfl
  right_inv p := by rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

theorem strip_convex : Convex ℝ strip := by
  exact (convex_Ioo (𝕜 := ℝ) (-(1 / 2) : ℝ) (1 / 2)).linear_preimage
    (LinearMap.proj 0 : Plane →ₗ[ℝ] ℝ)

instance stripContractible : ContractibleSpace strip :=
  strip_convex.contractibleSpace ⟨![0, 1], by norm_num [strip]⟩

instance middleContractible : ContractibleSpace MiddleRegion := middleStripHomeomorph.contractibleSpace

/-- The actual horizontal clamp to the nonpositive halfplane. -/
def clampLeft (p : PuncturedPlane) : LeftRegion :=
  ⟨⟨![min (p.val 0) 0, p.val 1], by
    rintro ⟨j, hj⟩
    have hx := congrFun hj 0
    have hy := congrFun hj 1
    by_cases hp : p.val 0 ≤ 0
    · apply p.property
      refine ⟨j, ?_⟩
      ext a
      fin_cases a
      · simpa [puncture, min_eq_left hp] using hx
      · simpa [puncture] using hy
    · have hm : min (p.val 0) 0 = 0 := min_eq_right (le_of_not_ge hp)
      fin_cases j <;> norm_num [puncture, cutY, hm] at hx⟩,
    by
      change min (p.val 0) 0 < (1 / 2 : ℝ)
      exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩

/-- The actual horizontal clamp to the nonnegative halfplane. -/
def clampRight (p : PuncturedPlane) : RightRegion :=
  ⟨⟨![max (p.val 0) 0, p.val 1], by
    rintro ⟨j, hj⟩
    have hx := congrFun hj 0
    have hy := congrFun hj 1
    by_cases hp : 0 ≤ p.val 0
    · apply p.property
      refine ⟨j, ?_⟩
      ext a
      fin_cases a
      · simpa [puncture, max_eq_left hp] using hx
      · simpa [puncture] using hy
    · have hm : max (p.val 0) 0 = 0 := max_eq_right (le_of_not_ge hp)
      fin_cases j <;> norm_num [puncture, cutY, hm] at hx⟩,
    by
      change -(1 / 2 : ℝ) < max (p.val 0) 0
      exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)⟩

theorem clampLeft_continuous : Continuous clampLeft := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  fin_cases a
  · change Continuous (fun p : PuncturedPlane => min (p.val 0) 0)
    exact ((continuous_apply 0).comp continuous_subtype_val).min continuous_const
  · change Continuous (fun p : PuncturedPlane => p.val 1)
    exact (continuous_apply 1).comp continuous_subtype_val

theorem clampRight_continuous : Continuous clampRight := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  fin_cases a
  · change Continuous (fun p : PuncturedPlane => max (p.val 0) 0)
    exact ((continuous_apply 0).comp continuous_subtype_val).max continuous_const
  · change Continuous (fun p : PuncturedPlane => p.val 1)
    exact (continuous_apply 1).comp continuous_subtype_val

private theorem leftMix_avoids (t : unitInterval) (p : LeftRegion) :
    ![(1 - (t : ℝ)) * p.val.val 0 + (t : ℝ) * min (p.val.val 0) 0,
      p.val.val 1] ∉ range puncture := by
  rintro ⟨j, hj⟩
  have hx := congrFun hj 0
  have hy := congrFun hj 1
  by_cases hp : p.val.val 0 ≤ 0
  · apply p.val.property
    refine ⟨j, ?_⟩
    ext a
    fin_cases a
    · simp [puncture] at hx ⊢
      rw [min_eq_left hp] at hx
      linarith
    · simpa [puncture] using hy
  · have hm : min (p.val.val 0) 0 = 0 := min_eq_right (le_of_not_ge hp)
    have hlo : 0 ≤ (1 - (t : ℝ)) * p.val.val 0 :=
      mul_nonneg (sub_nonneg.mpr t.property.2) (le_of_not_ge hp)
    have hhi : (1 - (t : ℝ)) * p.val.val 0 ≤ p.val.val 0 := by
      nlinarith [mul_nonneg t.property.1 (le_of_not_ge hp)]
    have hxhi : p.val.val 0 < 1 / 2 := p.property
    fin_cases j <;> norm_num [puncture, cutY, hm] at hx <;> linarith

private theorem rightMix_avoids (t : unitInterval) (p : RightRegion) :
    ![(1 - (t : ℝ)) * p.val.val 0 + (t : ℝ) * max (p.val.val 0) 0,
      p.val.val 1] ∉ range puncture := by
  rintro ⟨j, hj⟩
  have hx := congrFun hj 0
  have hy := congrFun hj 1
  by_cases hp : 0 ≤ p.val.val 0
  · apply p.val.property
    refine ⟨j, ?_⟩
    ext a
    fin_cases a
    · simp [puncture] at hx ⊢
      rw [max_eq_left hp] at hx
      linarith
    · simpa [puncture] using hy
  · have hm : max (p.val.val 0) 0 = 0 := max_eq_right (le_of_not_ge hp)
    have hhi : (1 - (t : ℝ)) * p.val.val 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) (le_of_not_ge hp)
    have hlo : p.val.val 0 ≤ (1 - (t : ℝ)) * p.val.val 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos t.property.1 (le_of_not_ge hp)]
    have hxlo : -(1 / 2) < p.val.val 0 := p.property
    fin_cases j <;> norm_num [puncture, cutY, hm] at hx <;> linarith

/-- Moving only x toward its left clamp stays in the actual left region. -/
def leftDeformation (tp : unitInterval × LeftRegion) : LeftRegion :=
  ⟨⟨![(1 - (tp.1 : ℝ)) * tp.2.val.val 0 + (tp.1 : ℝ) * min (tp.2.val.val 0) 0,
    tp.2.val.val 1], leftMix_avoids tp.1 tp.2⟩, by
    have ht := tp.1.property.1
    have hx := tp.2.property
    have hm := min_le_left (tp.2.val.val 0) 0
    change (1 - (tp.1 : ℝ)) * tp.2.val.val 0 +
      (tp.1 : ℝ) * min (tp.2.val.val 0) 0 < (1 / 2 : ℝ)
    change tp.2.val.val 0 < (1 / 2 : ℝ) at hx
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hm)]⟩

/-- Moving only x toward its right clamp stays in the actual right region. -/
def rightDeformation (tp : unitInterval × RightRegion) : RightRegion :=
  ⟨⟨![(1 - (tp.1 : ℝ)) * tp.2.val.val 0 + (tp.1 : ℝ) * max (tp.2.val.val 0) 0,
    tp.2.val.val 1], rightMix_avoids tp.1 tp.2⟩, by
    have ht := tp.1.property.1
    have hx := tp.2.property
    have hm := le_max_left (tp.2.val.val 0) 0
    change -(1 / 2 : ℝ) < (1 - (tp.1 : ℝ)) * tp.2.val.val 0 +
      (tp.1 : ℝ) * max (tp.2.val.val 0) 0
    change -(1 / 2 : ℝ) < tp.2.val.val 0 at hx
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hm)]⟩

def leftClampMap : C(PuncturedPlane, LeftRegion) := ⟨clampLeft, clampLeft_continuous⟩
def rightClampMap : C(PuncturedPlane, RightRegion) := ⟨clampRight, clampRight_continuous⟩

def leftDeformationHomotopy :
    (ContinuousMap.id LeftRegion).Homotopy
      (leftClampMap.comp (BasedVanKampen.ambientMap leftRegion)) where
  toFun := leftDeformation
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    fin_cases a
    · change Continuous (fun tp : unitInterval × LeftRegion =>
        (1 - (tp.1 : ℝ)) * tp.2.val.val 0 +
          (tp.1 : ℝ) * min (tp.2.val.val 0) 0)
      have ht : Continuous (fun tp : unitInterval × LeftRegion => (tp.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun tp : unitInterval × LeftRegion => tp.2.val.val 0) :=
        (continuous_apply 0).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub ht).mul hx).add (ht.mul (hx.min continuous_const))
    · change Continuous (fun tp : unitInterval × LeftRegion => tp.2.val.val 1)
      exact (continuous_apply 1).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [leftDeformation]
  map_one_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [leftDeformation, leftClampMap, clampLeft, BasedVanKampen.ambientMap]

def rightDeformationHomotopy :
    (ContinuousMap.id RightRegion).Homotopy
      (rightClampMap.comp (BasedVanKampen.ambientMap rightRegion)) where
  toFun := rightDeformation
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    fin_cases a
    · change Continuous (fun tp : unitInterval × RightRegion =>
        (1 - (tp.1 : ℝ)) * tp.2.val.val 0 +
          (tp.1 : ℝ) * max (tp.2.val.val 0) 0)
      have ht : Continuous (fun tp : unitInterval × RightRegion => (tp.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun tp : unitInterval × RightRegion => tp.2.val.val 0) :=
        (continuous_apply 0).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub ht).mul hx).add (ht.mul (hx.max continuous_const))
    · change Continuous (fun tp : unitInterval × RightRegion => tp.2.val.val 1)
      exact (continuous_apply 1).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [rightDeformation]
  map_one_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [rightDeformation, rightClampMap, clampRight, BasedVanKampen.ambientMap]

/-- A real path is built from clamp deformation, a clamped genuine plane path,
and reversed clamp deformation. -/
instance leftPathConnected : PathConnectedSpace LeftRegion where
  nonempty := ⟨⟨planeBasePoint, basePoint_mem_middle.1⟩⟩
  joined p q := ⟨(leftDeformationHomotopy.evalAt p).trans
    (((PathConnectedSpace.somePath p.val q.val).map clampLeft_continuous).trans
      (leftDeformationHomotopy.evalAt q).symm)⟩

instance rightPathConnected : PathConnectedSpace RightRegion where
  nonempty := ⟨⟨planeBasePoint, basePoint_mem_middle.2⟩⟩
  joined p q := ⟨(rightDeformationHomotopy.evalAt p).trans
    (((PathConnectedSpace.somePath p.val q.val).map clampRight_continuous).trans
      (rightDeformationHomotopy.evalAt q).symm)⟩

/-- The actual four-punctured plane fundamental group is the coproduct of
these two actual open-region fundamental groups. Compatibility is discharged
using the proved contractibility of the genuine overlap. -/
theorem firstCutUniversal (G : Type) [Group G]
    (fL : FundamentalGroup LeftRegion
      (⟨planeBasePoint, basePoint_mem_middle.1⟩ : LeftRegion) →* G)
    (fR : FundamentalGroup RightRegion
      (⟨planeBasePoint, basePoint_mem_middle.2⟩ : RightRegion) →* G) :
    ∃! h : FundamentalGroup PuncturedPlane planeBasePoint →* G,
      h.comp (FundamentalGroup.map (BasedVanKampen.ambientMap leftRegion)
        (⟨planeBasePoint, basePoint_mem_middle.1⟩ : LeftRegion)) = fL ∧
      h.comp (FundamentalGroup.map (BasedVanKampen.ambientMap rightRegion)
        (⟨planeBasePoint, basePoint_mem_middle.2⟩ : RightRegion)) = fR := by
  apply BasedVanKampen.basedOpenCoverUniversal leftRegion rightRegion planeBasePoint
    basePoint_mem_middle leftRegion_isOpen rightRegion_isOpen regions_cover G fL fR
  apply MonoidHom.ext
  intro p
  have hp : p = 1 := Subsingleton.elim _ _
  change (fL.comp (FundamentalGroup.map (BasedVanKampen.leftMap leftRegion rightRegion)
    (⟨planeBasePoint, basePoint_mem_middle⟩ : MiddleRegion))) p =
    (fR.comp (FundamentalGroup.map (BasedVanKampen.rightMap leftRegion rightRegion)
    (⟨planeBasePoint, basePoint_mem_middle⟩ : MiddleRegion))) p
  rw [hp, map_one, map_one]

end KnotHolonomy.Topology.FourPuncturedPlaneSplit




