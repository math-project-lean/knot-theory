import KnotHolonomy.Family.DoubleTwistComplementCover
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! Actual overlap product and strong cut-plane retraction. No group presentation
or free-group rank is supplied as an assumption or claimed here. -/

noncomputable section
open Set Function
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Family.DoubleTwistOverlapRetraction

open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistIntervals
open DoubleTwistPieceData DoubleTwistPieceEvaluations DoubleTwistPieceSeparation
open DoubleTwistComplementCover

abbrev Plane := Fin 2 → ℝ

def puncture (j : Fin 4) : Plane := ![cutY j, 0]

def transverse (p : Space) : Plane := ![p 1, p 2]

def assemble (x : ℝ) (p : Plane) : Space := ![x, p 0, p 1]

@[simp] theorem transverse_assemble (x : ℝ) (p : Plane) : transverse (assemble x p) = p := by
  ext a
  fin_cases a <;> simp [transverse, assemble]

@[simp] theorem assemble_transverse (p : Space) : assemble (p 0) (transverse p) = p := by
  ext a
  fin_cases a <;> simp [transverse, assemble]

def slabInterval (m : ℕ) : Set ℝ := Ioo (cutAxis m - 1) (cutAxis m + 1)

abbrev Slab (m : ℕ) := ↥(slabInterval m)
abbrev PuncturedPlane := ↥((range puncture)ᶜ)
abbrev Overlap (m : ℕ) := ↥(leftRegion m ∩ rightRegion m)

def stripClock (m : ℕ) (x : ℝ) : Fin 4 → ℝ :=
  ![x, 4 * width m + 14 - x, x + 4 * width m + 20, 8 * width m + 41 - x]

theorem stripClock_mem_run (m : ℕ) (x : ℝ) (hx : x ∈ slabInterval m) (j : Fin 4) :
    stripClock m x j ∈ runInterval m (cutRun j) := by
  have hw := width_ge_two m
  rcases hx with ⟨hl, hu⟩
  dsimp [slabInterval, cutAxis] at hl hu
  fin_cases j <;> norm_num [stripClock, cutRun, runInterval, runStart, runEnd,
    cornerStart, cornerEnd, cornerTime, radius] <;> constructor <;> linarith

theorem stripClock_mem_Ico (m : ℕ) (x : ℝ) (hx : x ∈ slabInterval m) (j : Fin 4) :
    stripClock m x j ∈ Ico 0 (period m) := by
  have hw := width_ge_two m
  rcases hx with ⟨hl, hu⟩
  dsimp [slabInterval, cutAxis] at hl hu
  fin_cases j <;> norm_num [stripClock, period] <;> constructor <;> linarith

/-- Uniformly on the whole overlap slab, every genuine twist correction is zero. -/
theorem runPoint_eq_affine_in_slab (m : ℕ) (r : Fin 9) (t : ℝ)
    (hx : runPoint m r t 0 ∈ slabInterval m) : runPoint m r t = runAffine m r t := by
  rw [runPoint_axial] at hx
  fin_cases r
  · have hc : correction m 0 (t - 1) = 0 := by
      apply correction_zero_collar
      right
      simp [runAffine, slabInterval, cutAxis, width] at hx
      linarith [hx.1]
    simp [runPoint, runCorrection, hc]
  · simp [runPoint, runCorrection]
  · have hc0 : correction m 0 (3 * width m + 9 - t) = 0 := by
      apply correction_zero_collar
      left
      simp [runAffine, slabInterval, cutAxis] at hx
      linarith [hx.2]
    have hc1 : correction m 1 (4 * width m + 13 - t) = 0 := by
      apply correction_zero_collar
      right
      simp [runAffine, slabInterval, cutAxis, width] at hx ⊢
      linarith [hx.1]
    simp [runPoint, runCorrection, hc0, hc1]
  · simp [runPoint, runCorrection]
  · have hc : correction m 1 (t - 5 * width m - 25) = 0 := by
      apply correction_zero_collar
      left
      simp [runAffine, slabInterval, cutAxis] at hx
      linarith [hx.2]
    simp [runPoint, runCorrection, hc]
  · simp [runPoint, runCorrection]
  · simp [runPoint, runCorrection]
  · simp [runPoint, runCorrection]
  · simp [runPoint, runCorrection]

theorem rawCurve_stripClock (m : ℕ) (x : ℝ) (hx : x ∈ slabInterval m) (j : Fin 4) :
    rawCurve m (stripClock m x j) = assemble x (puncture j) := by
  rw [rawCurve_eq_runPoint m (cutRun j) _ (stripClock_mem_run m x hx j)]
  have hax : runPoint m (cutRun j) (stripClock m x j) 0 ∈ slabInterval m := by
    rw [runPoint_axial]
    convert hx using 1
    fin_cases j <;> simp [cutRun, stripClock, runAffine]
    all_goals ring
  rw [runPoint_eq_affine_in_slab m _ _ hax]
  ext a
  fin_cases j <;> fin_cases a <;> simp [cutRun, stripClock, runAffine, assemble, puncture, cutY]
  all_goals ring

theorem cornerCurve_not_in_slab (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ cornerInterval m i) : cornerCurve m i t 0 ∉ slabInterval m := by
  have hw := width_ge_two m
  have hout := cornerCube_axial_outside m i _ (cornerCurve_mem_cornerCube m i t ht)
  rintro ⟨hl, hu⟩
  dsimp [slabInterval, cutAxis] at hl hu
  rcases hout with hout | hout <;> linarith

theorem rawCurve_in_slab (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m))
    (hx : rawCurve m t 0 ∈ slabInterval m) :
    ∃ j : Fin 4, rawCurve m t = assemble (rawCurve m t 0) (puncture j) := by
  have hw := width_ge_two m
  rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [rawCurve_eq_runPoint m r t hr] at hx ⊢
    have ha := runPoint_eq_affine_in_slab m r t hx
    rw [ha] at hx ⊢
    fin_cases r
    · exact ⟨0, by ext a; fin_cases a <;> simp [runAffine, assemble, puncture, cutY]⟩
    · simp [runAffine, slabInterval, cutAxis] at hx
      linarith [hx.2]
    · exact ⟨1, by ext a; fin_cases a <;> simp [runAffine, assemble, puncture, cutY]⟩
    · simp [runAffine, slabInterval, cutAxis] at hx
      linarith [hx.1]
    · exact ⟨2, by ext a; fin_cases a <;> simp [runAffine, assemble, puncture, cutY]⟩
    · simp [runAffine, slabInterval, cutAxis] at hx
      linarith [hx.2]
    · exact ⟨3, by ext a; fin_cases a <;> simp [runAffine, assemble, puncture, cutY]⟩
    · simp [runAffine, slabInterval, cutAxis] at hx
      linarith [hx.1]
    · simp [runAffine, slabInterval, cutAxis] at hx
      linarith [ht.2, hx.1]
  · rw [rawCurve_eq_cornerCurve m i t hi] at hx
    exact (cornerCurve_not_in_slab m i t hi hx).elim

/-- Exact actual knot-image description on the entire overlap slab. -/
theorem circle_image_in_slab_iff (m : ℕ) (p : Space) (hx : p 0 ∈ slabInterval m) :
    p ∈ range (circleCurve m) ↔ transverse p ∈ range puncture := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨t, ht⟩ := PeriodicCircleCurve.scaled_exp_surjective (period_pos m) z
    let s := toIcoMod (period_pos m) 0 t
    have hs : s ∈ Ico 0 (period m) := by
      simpa only [zero_add] using toIcoMod_mem_Ico (period_pos m) 0 t
    have he : circleCurve m z = rawCurve m s := by
      rw [← ht, circleCurve, PeriodicCircleCurve.descend_scaled_exp]
      rfl
    have hr : rawCurve m s = p := he.symm.trans hz
    obtain ⟨j, hj⟩ := rawCurve_in_slab m s hs (hr.symm ▸ hx)
    refine ⟨j, ?_⟩
    have htxy := congrArg transverse hj
    rw [hr, transverse_assemble] at htxy
    exact htxy.symm
  · rintro ⟨j, hj⟩
    refine ⟨Circle.exp (2 * Real.pi / period m * stripClock m (p 0) j), ?_⟩
    rw [circleCurve_scaled_exp m _ (stripClock_mem_Ico m (p 0) hx j), rawCurve_stripClock m (p 0) hx j]
    rw [hj]
    exact assemble_transverse p
theorem transverse_continuous : Continuous transverse := by
  apply continuous_pi
  intro a
  fin_cases a
  · exact continuous_apply 1
  · exact continuous_apply 2

theorem assemble_continuous : Continuous (fun q : ℝ × Plane => assemble q.1 q.2) := by
  apply continuous_pi
  intro a
  fin_cases a
  · exact continuous_fst
  · exact (continuous_apply 0).comp continuous_snd
  · exact (continuous_apply 1).comp continuous_snd

/-- Actual overlap points yield actual interval and punctured-plane coordinates. -/
def overlapCoordinates (m : ℕ) (p : Overlap m) : Slab m × PuncturedPlane :=
  (⟨p.1.1 0, ⟨p.2.2, p.2.1⟩⟩,
    ⟨transverse p.1.1, by
      intro hp
      exact p.1.2 ((circle_image_in_slab_iff m p.1.1 ⟨p.2.2, p.2.1⟩).mpr hp)⟩)

/-- Assemble a genuine knot-avoiding spatial point from those actual coordinates. -/
def overlapFromCoordinates (m : ℕ) (q : Slab m × PuncturedPlane) : Overlap m :=
  ⟨⟨assemble q.1.1 q.2.1, by
      intro hp
      apply q.2.2
      have hx : assemble q.1.1 q.2.1 0 ∈ slabInterval m := by simp [assemble]
      simpa using (circle_image_in_slab_iff m _ hx).mp hp⟩,
    by
      change assemble q.1.1 q.2.1 0 < cutAxis m + 1 ∧ cutAxis m - 1 < assemble q.1.1 q.2.1 0
      simpa [assemble] using And.intro q.1.2.2 q.1.2.1⟩

theorem overlapCoordinates_continuous (m : ℕ) : Continuous (overlapCoordinates m) := by
  apply Continuous.prodMk
  · exact ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  · exact (transverse_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem overlapFromCoordinates_continuous (m : ℕ) : Continuous (overlapFromCoordinates m) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact assemble_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

/-- Exact actual coordinate homeomorphism, proved from the uniform knot-image theorem. -/
def overlapProductHomeomorph (m : ℕ) : Overlap m ≃ₜ Slab m × PuncturedPlane where
  toFun := overlapCoordinates m
  invFun := overlapFromCoordinates m
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact assemble_transverse p.1.1
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      exact transverse_assemble q.1.1 q.2.1
  continuous_toFun := overlapCoordinates_continuous m
  continuous_invFun := overlapFromCoordinates_continuous m
/-- The actual center of the actual overlap interval. -/
def centerSlab (m : ℕ) : Slab m := ⟨cutAxis m, by
  change cutAxis m - 1 < cutAxis m ∧ cutAxis m < cutAxis m + 1
  constructor <;> linarith⟩

def linearX (c : ℝ) (t : unitInterval) (x : ℝ) : ℝ := (1 - (t : ℝ)) * x + (t : ℝ) * c

theorem linearX_mem_slab (m : ℕ) (t : unitInterval) (x : Slab m) :
    linearX (cutAxis m) t x ∈ slabInterval m := by
  by_cases ht : (t : ℝ) = 0
  · simp [linearX, ht]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    have hnon : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    have hlow := mul_nonneg hnon (le_of_lt (sub_pos.mpr x.2.1))
    have hupp := mul_nonneg hnon (le_of_lt (sub_pos.mpr x.2.2))
    change cutAxis m - 1 < linearX (cutAxis m) t x ∧
      linearX (cutAxis m) t x < cutAxis m + 1
    dsimp [linearX]
    constructor <;> nlinarith

/-- An explicit product deformation preserving the actual punctured-plane coordinate. -/
def productDeformation (m : ℕ) (q : unitInterval × (Slab m × PuncturedPlane)) :
    Slab m × PuncturedPlane :=
  (⟨linearX (cutAxis m) q.1 q.2.1, linearX_mem_slab m q.1 q.2.1⟩, q.2.2)

theorem productDeformation_continuous (m : ℕ) : Continuous (productDeformation m) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    change Continuous (fun q : unitInterval × (Slab m × PuncturedPlane) =>
      (1 - (q.1 : ℝ)) * q.2.1.1 + (q.1 : ℝ) * cutAxis m)
    fun_prop
  · exact continuous_snd.comp continuous_snd

/-- The actual punctured cut plane included into the actual overlap. -/
def planeInclusion (m : ℕ) : C(PuncturedPlane, Overlap m) :=
  ⟨fun p => (overlapProductHomeomorph m).symm (centerSlab m, p),
    (overlapProductHomeomorph m).symm.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- The actual projection from the overlap onto its punctured cut plane. -/
def planeRetraction (m : ℕ) : C(Overlap m, PuncturedPlane) :=
  ⟨fun p => ((overlapProductHomeomorph m) p).2,
    continuous_snd.comp (overlapProductHomeomorph m).continuous⟩

@[simp] theorem planeRetraction_inclusion (m : ℕ) (p : PuncturedPlane) :
    planeRetraction m (planeInclusion m p) = p := by
  change ((overlapProductHomeomorph m)
    ((overlapProductHomeomorph m).symm (centerSlab m, p))).2 = p
  rw [(overlapProductHomeomorph m).apply_symm_apply]

/-- Actual spatial deformation: only x changes, linearly to the cut plane. -/
def deformation (m : ℕ) (q : unitInterval × Overlap m) : Overlap m :=
  (overlapProductHomeomorph m).symm
    (productDeformation m (q.1, (overlapProductHomeomorph m) q.2))

theorem deformation_continuous (m : ℕ) : Continuous (deformation m) :=
  (overlapProductHomeomorph m).symm.continuous.comp
    ((productDeformation_continuous m).comp
      (continuous_fst.prodMk ((overlapProductHomeomorph m).continuous.comp continuous_snd)))

@[simp] theorem deformation_zero (m : ℕ) (p : Overlap m) : deformation m (0, p) = p := by
  apply (overlapProductHomeomorph m).injective
  change (overlapProductHomeomorph m) ((overlapProductHomeomorph m).symm
    (productDeformation m (0, (overlapProductHomeomorph m) p))) = (overlapProductHomeomorph m) p
  rw [(overlapProductHomeomorph m).apply_symm_apply]
  apply Prod.ext
  · apply Subtype.ext
    simp [productDeformation, linearX]
  · rfl

theorem deformation_one (m : ℕ) (p : Overlap m) :
    deformation m (1, p) = planeInclusion m (planeRetraction m p) := by
  apply (overlapProductHomeomorph m).injective
  change (overlapProductHomeomorph m) ((overlapProductHomeomorph m).symm
    (productDeformation m (1, (overlapProductHomeomorph m) p))) =
      (overlapProductHomeomorph m) ((overlapProductHomeomorph m).symm
        (centerSlab m, ((overlapProductHomeomorph m) p).2))
  simp only [(overlapProductHomeomorph m).apply_symm_apply]
  apply Prod.ext
  · apply Subtype.ext
    simp [productDeformation, linearX, centerSlab]
  · rfl

/-- All actual points on the cut plane are fixed throughout the deformation. -/
theorem deformation_cutPlane_fixed (m : ℕ) (t : unitInterval) (p : Overlap m)
    (hp : p.1.1 0 = cutAxis m) : deformation m (t, p) = p := by
  apply (overlapProductHomeomorph m).injective
  change (overlapProductHomeomorph m) ((overlapProductHomeomorph m).symm
    (productDeformation m (t, (overlapProductHomeomorph m) p))) = (overlapProductHomeomorph m) p
  rw [(overlapProductHomeomorph m).apply_symm_apply]
  apply Prod.ext
  · apply Subtype.ext
    change linearX (cutAxis m) t (p.1.1 0) = p.1.1 0
    rw [hp]
    dsimp [linearX]
    ring
  · rfl

theorem deformation_inclusion_fixed (m : ℕ) (t : unitInterval) (p : PuncturedPlane) :
    deformation m (t, planeInclusion m p) = planeInclusion m p :=
  deformation_cutPlane_fixed m t _ (by rfl)

def cutPlanePart (m : ℕ) : Set (Overlap m) := {p | p.1.1 0 = cutAxis m}

/-- The actual continuous deformation from identity to inclusion after retraction. -/
def deformationHomotopy (m : ℕ) :
    (ContinuousMap.id (Overlap m)).Homotopy ((planeInclusion m).comp (planeRetraction m)) where
  toFun := deformation m
  continuous_toFun := deformation_continuous m
  map_zero_left := deformation_zero m
  map_one_left := deformation_one m

/-- Strong deformation retraction, relative to the entire actual punctured cut plane. -/
def deformationHomotopyRel (m : ℕ) :
    (ContinuousMap.id (Overlap m)).HomotopyRel
      ((planeInclusion m).comp (planeRetraction m)) (cutPlanePart m) where
  toHomotopy := deformationHomotopy m
  prop' t p hp := deformation_cutPlane_fixed m t p hp

/-- Actual maps and proved homotopies make the punctured plane equivalent to the overlap. -/
def puncturedPlaneHomotopyEquiv (m : ℕ) :
    ContinuousMap.HomotopyEquiv PuncturedPlane (Overlap m) where
  toFun := planeInclusion m
  invFun := planeRetraction m
  left_inv := by
    have he : (planeRetraction m).comp (planeInclusion m) = ContinuousMap.id PuncturedPlane := by
      apply ContinuousMap.ext
      intro p
      exact planeRetraction_inclusion m p
    rw [he]
  right_inv := ⟨(deformationHomotopy m).symm⟩
/-- The actual punctured-plane basepoint above all four punctures. -/
def planeBasePoint : PuncturedPlane := ⟨![0, 1], by
  rintro ⟨j, hj⟩
  have hz := congrFun hj 1
  norm_num [puncture] at hz⟩

/-- The already proved common cover basepoint, in the actual overlap subtype. -/
def overlapBasePoint (m : ℕ) : Overlap m :=
  ⟨coverBasePoint m, coverBasePoint_mem_intersection m⟩

@[simp] theorem planeInclusion_basePoint (m : ℕ) :
    planeInclusion m planeBasePoint = overlapBasePoint m := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

@[simp] theorem planeRetraction_basePoint (m : ℕ) :
    planeRetraction m (overlapBasePoint m) = planeBasePoint := by
  apply Subtype.ext
  rfl

theorem deformation_basePoint_fixed (m : ℕ) (t : unitInterval) :
    deformation m (t, overlapBasePoint m) = overlapBasePoint m :=
  deformation_cutPlane_fixed m t _ (by rfl)

/-- The proved actual inclusion and homotopy inverses induce a real based-group equivalence.
This makes no claim about the free-group rank of the punctured plane. -/
def overlapGroupEquiv (m : ℕ) :
    FundamentalGroup PuncturedPlane planeBasePoint ≃*
      FundamentalGroup (Overlap m) (overlapBasePoint m) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv (puncturedPlaneHomotopyEquiv m)).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk planeBasePoint)

/-- The equivalence's forward map is exactly the actual inclusion-induced map. -/
theorem overlapGroupEquiv_apply (m : ℕ) (γ : FundamentalGroup PuncturedPlane planeBasePoint) :
    overlapGroupEquiv m γ = FundamentalGroup.map (planeInclusion m) planeBasePoint γ := rfl

end KnotHolonomy.Family.DoubleTwistOverlapRetraction

