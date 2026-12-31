import KnotHolonomy.Topology.FourPuncturedPlane
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Actual upper half of the frozen four-punctured plane. The contraction
raises actual boundary points into the strict upper plane, then contracts
the height-one line. No word, group universal property or classification is input. -/
noncomputable section
open Set Function Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace KnotHolonomy.Topology.CollinearPuncturesUpperHalfPlane
open KnotHolonomy.Family.DoubleTwistOverlapRetraction FourPuncturedPlane

def upperSet : Set PuncturedPlane := {p | 0 ≤ p.val 1}
abbrev Upper := ↥upperSet

def basePoint : Upper := ⟨planeBasePoint, by norm_num [upperSet, planeBasePoint]⟩
def inclusion : C(Upper, PuncturedPlane) := ⟨Subtype.val, continuous_subtype_val⟩
@[simp] theorem inclusion_basePoint : inclusion basePoint = planeBasePoint := rfl

private def verticalRaw (t : unitInterval) (p : Upper) : Plane :=
  ![p.val.val 0, (1 - (t : ℝ)) * p.val.val 1 + (t : ℝ)]

/-- At time0 this is the actual old point; at positive time its height is strictly positive. -/
def verticalPoint (t : unitInterval) (p : Upper) : Upper :=
  ⟨⟨verticalRaw t p, by
    by_cases ht : t = 0
    · have he : verticalRaw t p = p.val.val := by
        subst t
        funext k
        fin_cases k <;> simp [verticalRaw]
      rw [he]
      exact p.val.property
    · have htne : (t : ℝ) ≠ 0 := by
        intro he
        apply ht
        apply Subtype.ext
        exact he
      have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 htne.symm
      exact offAxis_avoids _ _ (ne_of_gt (lt_of_lt_of_le htp
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr t.property.2) p.property))))⟩, by
    change 0 ≤ (1 - (t : ℝ)) * p.val.val 1 + (t : ℝ)
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) p.property) t.property.1⟩

/-- Actual height-one projection, still in the actual puncture complement. -/
def heightOnePoint (p : Upper) : Upper :=
  ⟨⟨![p.val.val 0, 1], offAxis_avoids _ _ one_ne_zero⟩, by norm_num [upperSet]⟩

def heightOneMap : C(Upper, Upper) := ⟨heightOnePoint, by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  fin_cases k
  · change Continuous (fun p : Upper => p.val.val 0)
    exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)
  · exact continuous_const⟩

/-- Jointly continuous actual vertical homotopy to height1. -/
def verticalHomotopy : (ContinuousMap.id Upper).Homotopy heightOneMap where
  toFun tp := verticalPoint tp.1 tp.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k
    · change Continuous (fun tp : unitInterval × Upper => tp.2.val.val 0)
      exact (continuous_apply 0).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))
    · change Continuous (fun tp : unitInterval × Upper => (1 - (tp.1 : ℝ)) * tp.2.val.val 1 + (tp.1 : ℝ))
      have ht : Continuous (fun tp : unitInterval × Upper => (tp.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hy : Continuous (fun tp : unitInterval × Upper => tp.2.val.val 1) :=
        (continuous_apply 1).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub ht).mul hy).add ht
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    fin_cases k <;> simp [verticalPoint, verticalRaw]
  map_one_left p := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    fin_cases k <;> simp [verticalPoint, verticalRaw, heightOneMap, heightOnePoint]

/-- Horizontal contraction on the actual height-one line. -/
def horizontalPoint (t : unitInterval) (p : Upper) : Upper :=
  ⟨⟨![(1 - (t : ℝ)) * p.val.val 0, 1], offAxis_avoids _ _ one_ne_zero⟩, by norm_num [upperSet]⟩

def horizontalHomotopy : heightOneMap.Homotopy (ContinuousMap.const Upper basePoint) where
  toFun tp := horizontalPoint tp.1 tp.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k
    · change Continuous (fun tp : unitInterval × Upper => (1 - (tp.1 : ℝ)) * tp.2.val.val 0)
      have ht : Continuous (fun tp : unitInterval × Upper => (tp.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun tp : unitInterval × Upper => tp.2.val.val 0) :=
        (continuous_apply 0).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      exact (continuous_const.sub ht).mul hx
    · exact continuous_const
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    fin_cases k <;> simp [horizontalPoint, heightOneMap, heightOnePoint]
  map_one_left p := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    fin_cases k <;> simp [horizontalPoint, basePoint, planeBasePoint]

theorem vertical_fixed (t : unitInterval) : verticalHomotopy (t, basePoint) = basePoint := by
  change verticalPoint t basePoint = basePoint
  apply Subtype.ext
  apply Subtype.ext
  funext k
  fin_cases k
  · simp [verticalPoint, verticalRaw, basePoint, planeBasePoint]
  · change (1 - (t : ℝ)) * 1 + (t : ℝ) = 1
    ring

theorem horizontal_fixed (t : unitInterval) : horizontalHomotopy (t, basePoint) = basePoint := by
  change horizontalPoint t basePoint = basePoint
  apply Subtype.ext
  apply Subtype.ext
  funext k
  fin_cases k <;> simp [horizontalPoint, basePoint, planeBasePoint]

/-- Actual contraction obtained in the required vertical-then-horizontal order. -/
def contractionHomotopy : (ContinuousMap.id Upper).Homotopy (ContinuousMap.const Upper basePoint) :=
  verticalHomotopy.trans horizontalHomotopy

theorem contraction_fixed (t : unitInterval) : contractionHomotopy (t, basePoint) = basePoint := by
  change (verticalHomotopy.trans horizontalHomotopy) (t, basePoint) = basePoint
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact vertical_fixed _
  · exact horizontal_fixed _

instance upperContractible : ContractibleSpace Upper :=
  (contractible_iff_id_nullhomotopic Upper).mpr ⟨basePoint, ⟨contractionHomotopy⟩⟩

/-- Actual lift of a path known pointwise to stay in the closed upper half. -/
def liftPath {a b : PuncturedPlane} (ha : 0 ≤ a.val 1) (hb : 0 ≤ b.val 1)
    (p : Path a b) (hp : ∀ t, 0 ≤ (p t).val 1) : Path (⟨a, ha⟩ : Upper) ⟨b, hb⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := by apply Subtype.ext; exact p.source
  target' := by apply Subtype.ext; exact p.target

@[simp] theorem liftPath_map {a b : PuncturedPlane} (ha : 0 ≤ a.val 1) (hb : 0 ≤ b.val 1)
    (p : Path a b) (hp : ∀ t, 0 ≤ (p t).val 1) : (liftPath ha hb p hp).map inclusion.continuous = p := by
  apply Path.ext
  funext t
  rfl

/-- Any two actual upper paths with the same actual endpoints have the same relative class. -/
theorem upperPaths_class_eq {a b : PuncturedPlane} (p q : Path a b)
    (hp : ∀ t, 0 ≤ (p t).val 1) (hq : ∀ t, 0 ≤ (q t).val 1) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  have ha : 0 ≤ a.val 1 := by simpa only [p.source] using hp 0
  have hb : 0 ≤ b.val 1 := by simpa only [p.target] using hp 1
  have h : Path.Homotopic.Quotient.mk (liftPath ha hb p hp) =
      Path.Homotopic.Quotient.mk (liftPath ha hb q hq) := Subsingleton.elim _ _
  have hm := congrArg (fun r : Path.Homotopic.Quotient (⟨a, ha⟩ : Upper) ⟨b, hb⟩ => r.map inclusion) h
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map, liftPath_map, liftPath_map] at hm
  exact hm

theorem upperPaths_homotopic {a b : PuncturedPlane} (p q : Path a b)
    (hp : ∀ t, 0 ≤ (p t).val 1) (hq : ∀ t, 0 ≤ (q t).val 1) : p.Homotopic q :=
  Path.Homotopic.Quotient.eq.mp (upperPaths_class_eq p q hp hq)

/-- Only genuinely upper based loops can use the actual contraction. -/
theorem upperLoop_class_one (p : Path planeBasePoint planeBasePoint) (hp : ∀ t, 0 ≤ (p t).val 1) :
    FundamentalGroup.fromPath ⟦p⟧ = 1 := by
  change Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk (Path.refl planeBasePoint)
  exact upperPaths_class_eq p (Path.refl planeBasePoint) hp (by intro t; norm_num [planeBasePoint])


@[simp] theorem basePoint_val : basePoint.val.val = ![(0 : ℝ), 1] := rfl

theorem verticalPoint_val (t : unitInterval) (p : Upper) :
    (verticalPoint t p).val.val = ![p.val.val 0, (1 - (t : ℝ)) * p.val.val 1 + (t : ℝ)] := rfl

/-- Strictly positive time puts every original actual upper point strictly above all punctures. -/
theorem verticalPoint_positive (t : unitInterval) (ht : 0 < (t : ℝ)) (p : Upper) :
    0 < (verticalPoint t p).val.val 1 := by
  change 0 < (1 - (t : ℝ)) * p.val.val 1 + (t : ℝ)
  exact lt_of_lt_of_le ht (le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr t.property.2) p.property))

theorem heightOneMap_val (p : Upper) : (heightOneMap p).val.val = ![p.val.val 0, 1] := rfl

theorem horizontalPoint_val (t : unitInterval) (p : Upper) :
    (horizontalPoint t p).val.val = ![(1 - (t : ℝ)) * p.val.val 0, 1] := rfl


end KnotHolonomy.Topology.CollinearPuncturesUpperHalfPlane


