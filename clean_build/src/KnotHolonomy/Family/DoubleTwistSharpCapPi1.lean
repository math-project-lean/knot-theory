import KnotHolonomy.Topology.DisconnectedVanKampen
import KnotHolonomy.Topology.FiniteGeneratorUniversal
import KnotHolonomy.Family.DoubleTwistSharpCapOpenCover
import KnotHolonomy.Topology.FourPuncturedPlane

/-! Actual whole sharp-cap fundamental groups from the frozen actual3D cover.
All generic cover fields below are supplied by frozen actualgeometry proofs.
Cut-word and originalannular-action obligations are kept distinct. -/
noncomputable section
open Set CategoryTheory
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
universe v
namespace KnotHolonomy.Family.DoubleTwistSharpCapPi1
open KnotHolonomy.Topology
/-- Every generic input is instantiated by the frozen actual whole 3D sharp factors. -/
abbrev coverData (m : ℕ) (s : Fin 2) : DisconnectedVanKampen.CoverData (DoubleTwistSharpCapOpenCover.CapFactor m s) where
  upper := DoubleTwistSharpCapOpenCover.upperSet m s
  lower := DoubleTwistSharpCapOpenCover.lowerSet m s
  upper_open := DoubleTwistSharpCapOpenCover.upperSet_isOpen m s
  lower_open := DoubleTwistSharpCapOpenCover.lowerSet_isOpen m s
  cover := DoubleTwistSharpCapOpenCover.upper_lower_cover m s
  upper_contractible := DoubleTwistSharpCapOpenCover.upper_contractible m s
  lower_contractible := DoubleTwistSharpCapOpenCover.lower_contractible m s
  base := DoubleTwistSharpCapOpenCover.basePoint m s
  base_mem := DoubleTwistSharpCapOpenCover.basePoint_mem_upper m s
  component := DoubleTwistSharpCapOpenCover.intersectionComponent m s
  component_clopen := DoubleTwistSharpCapOpenCover.intersectionComponent_isClopen m s
  component_partition := DoubleTwistSharpCapOpenCover.intersectionComponent_unique m s
  component_pathConnected _j := inferInstance
  anchor j := ⟨DoubleTwistSharpCapOpenCover.intersectionAnchor m s j, DoubleTwistSharpCapOpenCover.intersectionAnchor_mem m s j⟩
  master := DoubleTwistSharpCapOpenCover.masterIndex s
  upperPath j := (DoubleTwistSharpCapOpenCover.contractionPath m s 0 (DoubleTwistSharpCapOpenCover.anchorInSector m s 0 j)).symm
  lowerPath j := (DoubleTwistSharpCapOpenCover.contractionPath m s 1 (DoubleTwistSharpCapOpenCover.anchorInSector m s 1 j)).trans
    (DoubleTwistSharpCapOpenCover.contractionPath m s 1 (DoubleTwistSharpCapOpenCover.anchorInSector m s 1 (DoubleTwistSharpCapOpenCover.masterIndex s))).symm

abbrev SharpGroup (m : ℕ) (s : Fin 2) := FundamentalGroup (DoubleTwistSharpCapOpenCover.CapFactor m s) (DoubleTwistSharpCapOpenCover.basePoint m s)

/-- Literal frozen actual component loop class, based at (c,0,1). -/
def componentClass (m : ℕ) (s : Fin 2) (j : Fin 3) : SharpGroup m s :=
  FundamentalGroup.fromPath ⟦DoubleTwistSharpCapOpenCover.componentLoop m s j⟧

theorem coverGenerator_eq (m : ℕ) (s : Fin 2) (j : Fin 3) :
    DisconnectedVanKampen.generator (coverData m s) j = componentClass m s j := by
  unfold DisconnectedVanKampen.generator
  rw [← Groupoid.inv_eq_inv]
  rfl

theorem componentClass_master (m : ℕ) (s : Fin 2) : componentClass m s (DoubleTwistSharpCapOpenCover.masterIndex s) = 1 := by
  rw [← coverGenerator_eq]
  exact DisconnectedVanKampen.generator_master (coverData m s)

/-- Independent order is actual left lower/upper and actual right between/exterior. -/
def independentIndex (s : Fin 2) : Fin 2 → Fin 3 :=
  if s = 0 then ![0, 1] else ![1, 2]

/-- Pure finite-index exhaustion, avoiding transport of group instances through a case split. -/
theorem independentIndex_exhaustive (s : Fin 2) (j : Fin 3) :
    j = DoubleTwistSharpCapOpenCover.masterIndex s ∨ ∃ i : Fin 2, independentIndex s i = j := by
  fin_cases s <;> fin_cases j
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
def factorGenerator (m : ℕ) (s : Fin 2) (i : Fin 2) : SharpGroup m s :=
  componentClass m s (independentIndex s i)

def extensionValues {G : Type} [Group G] (s : Fin 2) (g : Fin 2 → G) : Fin 3 → G :=
  if s = 0 then ![g 0, g 1, 1] else ![1, g 0, g 1]

theorem extensionValues_master {G : Type} [Group G] (s : Fin 2) (g : Fin 2 → G) :
    extensionValues s g (DoubleTwistSharpCapOpenCover.masterIndex s) = 1 := by
  fin_cases s <;> simp [extensionValues, DoubleTwistSharpCapOpenCover.masterIndex]

theorem extensionValues_independent {G : Type} [Group G] (s : Fin 2) (g : Fin 2 → G) (i : Fin 2) :
    extensionValues s g (independentIndex s i) = g i := by
  fin_cases s <;> fin_cases i <;> simp [extensionValues, independentIndex]

/-- Actual two-generator UIP of the literal whole sharp cap factor, derived from actual Catpushout. -/
theorem factorUniversal (m : ℕ) (s : Fin 2) (G : Type) [Group G] (g : Fin 2 → G) :
    ∃! h : SharpGroup m s →* G, ∀ i, h (factorGenerator m s i) = g i := by
  obtain ⟨h, hh, huniq⟩ := DisconnectedVanKampen.threeComponentUniversal (coverData m s) G
    (extensionValues s g) (extensionValues_master s g)
  have hvalues : ∀ i, h (factorGenerator m s i) = g i := by
    intro i
    rw [factorGenerator, ← coverGenerator_eq]
    exact (hh (independentIndex s i)).trans (extensionValues_independent s g i)
  refine ⟨h, hvalues, ?_⟩
  intro k hk
  apply huniq
  intro j
  rw [coverGenerator_eq]
  rcases independentIndex_exhaustive s j with hj | ⟨i, hi⟩
  · rw [hj, componentClass_master, k.map_one, extensionValues_master]
  · rw [← hi]
    change k (factorGenerator m s i) = extensionValues s g (independentIndex s i)
    rw [hk i, extensionValues_independent]
/-- Exact actual whole-factor free-group equivalence, after proving its actual generator UIP. -/
def sharpPi1EquivFree (m : ℕ) (s : Fin 2) : SharpGroup m s ≃* FreeGroup (Fin 2) :=
  FiniteGeneratorUniversal.equivOfUniversal (Fin 2) (factorGenerator m s) (factorUniversal m s)

@[simp] theorem sharpPi1EquivFree_generator (m : ℕ) (s : Fin 2) (i : Fin 2) :
    sharpPi1EquivFree m s (factorGenerator m s i) = FreeGroup.of i :=
  FiniteGeneratorUniversal.equivOfUniversal_generator _ _ _ i

theorem sharpPi1EquivFree_symm_apply (m : ℕ) (s : Fin 2) (w : FreeGroup (Fin 2)) :
    (sharpPi1EquivFree m s).symm w = FreeGroup.lift (factorGenerator m s) w :=
  FiniteGeneratorUniversal.equivOfUniversal_symm_apply _ _ _ w

/-- The proved actual UIP extends to arbitrary target universes via the established actual equivalence. -/
theorem factorUniversalAnyUniverse (m : ℕ) (s : Fin 2) (G : Type v) [Group G] (g : Fin 2 → G) :
    ∃! h : SharpGroup m s →* G, ∀ i, h (factorGenerator m s i) = g i :=
  FiniteGeneratorUniversal.universalAnyUniverse _ _ (factorUniversal m s) G g






open SmoothTwistBox DoubleTwistComplementCover DoubleTwistCapCornerStraightening DoubleTwistSharpCapComponents
open DoubleTwistOverlapRetraction KnotHolonomy.Topology.FourPuncturedPlane
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- Literal straight cut inclusion into each existing actual whole sharp factor. -/
def cutMap (m : ℕ) (s : Fin 2) : C(PuncturedPlane, DoubleTwistSharpCapOpenCover.CapFactor m s) where
  toFun p := DoubleTwistSharpCapOpenCover.capPoint m s ![cutAxis m, p.val 0] (p.val 1)
    (by
      by_cases hs : s = 0 <;> simp [DoubleTwistSharpCapOpenCover.halfspace, hs]) (by
      intro hk
      have hcut : DoubleTwistSharpCapOpenCover.stack ![cutAxis m, p.val 0] (p.val 1) ∈
          sharpImage m ∩ cutPlane m := ⟨hk, rfl⟩
      rw [sharpImage_cut] at hcut
      obtain ⟨j, hj⟩ := hcut
      apply p.property
      refine ⟨j, ?_⟩
      ext i
      fin_cases i
      · have hh := congrFun hj 1
        simpa [puncture, cutPoint, DoubleTwistSharpCapOpenCover.stack] using hh
      · have hh := congrFun hj 2
        simpa [puncture, cutPoint, DoubleTwistSharpCapOpenCover.stack] using hh)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hp : Continuous (fun p : PuncturedPlane => p.val) := continuous_subtype_val
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_const
    · exact (continuous_apply 0).comp hp
    · exact (continuous_apply 1).comp hp

@[simp] theorem cutMap_base (m : ℕ) (s : Fin 2) : cutMap m s planeBasePoint = DoubleTwistSharpCapOpenCover.basePoint m s := rfl

def cutHom (m : ℕ) (s : Fin 2) : FundamentalGroup PuncturedPlane planeBasePoint →* SharpGroup m s :=
  FundamentalGroup.mapOfEq (cutMap m s) (cutMap_base m s)

def cutMeridianClass (m : ℕ) (s : Fin 2) (j : Fin 4) : SharpGroup m s :=
  cutHom m s (meridianClass j)

/-- Every actual zero-height complement point has positive actual buffer. -/
theorem buffer_pos_at_zero (m : ℕ) (s : Fin 2) (p : DoubleTwistSharpCapOpenCover.CapFactor m s)
    (hz : p.val.val 2 = 0) : 0 < DoubleTwistSharpCapOpenCover.heightBuffer m (DoubleTwistSharpCapOpenCover.xy p.val.val) := by
  apply (DoubleTwistSharpCapOpenCover.heightBuffer_pos_iff m _).mpr
  intro hk
  have hs := (DoubleTwistSharpCapOpenCover.stack_mem_sharpImage_iff m _ _).mpr ⟨hz, hk⟩
  rw [DoubleTwistSharpCapOpenCover.stack_xy] at hs
  exact p.val.property hs

theorem nonnegative_mem_upper (m : ℕ) (s : Fin 2) (p : DoubleTwistSharpCapOpenCover.CapFactor m s)
    (hz : 0 ≤ p.val.val 2) : p ∈ DoubleTwistSharpCapOpenCover.upperSet m s := by
  change -DoubleTwistSharpCapOpenCover.heightBuffer m (DoubleTwistSharpCapOpenCover.xy p.val.val) < p.val.val 2
  rcases hz.eq_or_lt with hz0 | hzpos
  · have hp := buffer_pos_at_zero m s p hz0.symm
    linarith
  · linarith [DoubleTwistSharpCapOpenCover.heightBuffer_nonneg m (DoubleTwistSharpCapOpenCover.xy p.val.val)]

theorem nonpositive_mem_lower (m : ℕ) (s : Fin 2) (p : DoubleTwistSharpCapOpenCover.CapFactor m s)
    (hz : p.val.val 2 ≤ 0) : p ∈ DoubleTwistSharpCapOpenCover.lowerSet m s := by
  change p.val.val 2 < DoubleTwistSharpCapOpenCover.heightBuffer m (DoubleTwistSharpCapOpenCover.xy p.val.val)
  rcases hz.eq_or_lt with hz0 | hzneg
  · have hp := buffer_pos_at_zero m s p hz0
    linarith
  · linarith [DoubleTwistSharpCapOpenCover.heightBuffer_nonneg m (DoubleTwistSharpCapOpenCover.xy p.val.val)]

/-- Actual height0 point in the disconnected intersection. -/
def zeroIntersection (m : ℕ) (s : Fin 2) (p : DoubleTwistSharpCapOpenCover.CapFactor m s)
    (hz : p.val.val 2 = 0) : DoubleTwistSharpCapOpenCover.Intersection m s :=
  ⟨p, nonnegative_mem_upper m s p (by linarith), nonpositive_mem_lower m s p (by linarith)⟩

/-- Literal minus-side radius-quarter endpoint. -/
def minusPoint (j : Fin 4) : PuncturedPlane := circleAround j (-1)

@[simp] theorem minusPoint_val (j : Fin 4) : (minusPoint j).val = ![cutY j - meridianRadius, 0] := by
  simp [minusPoint, circleAround, sub_eq_add_neg]

theorem smallCircleLoop_half (j : Fin 4) :
    smallCircleLoop j (⟨1 / 2, by norm_num⟩ : unitInterval) = minusPoint j := by
  change circleAround j (Circle.exp (2 * Real.pi * (1 / 2))) = circleAround j (-1)
  congr 1
  apply Subtype.ext
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
  rfl

def halfTime (t : unitInterval) : unitInterval := ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
def secondHalfTime (t : unitInterval) : unitInterval := ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

@[simp] theorem halfTime_zero : halfTime 0 = 0 := by
  apply Subtype.ext
  norm_num [halfTime]
@[simp] theorem halfTime_one : halfTime 1 = (⟨1 / 2, by norm_num⟩ : unitInterval) := by
  apply Subtype.ext
  norm_num [halfTime]
@[simp] theorem secondHalfTime_zero : secondHalfTime 0 = (⟨1 / 2, by norm_num⟩ : unitInterval) := by
  apply Subtype.ext
  norm_num [secondHalfTime]
@[simp] theorem secondHalfTime_one : secondHalfTime 1 = 1 := by
  apply Subtype.ext
  norm_num [secondHalfTime]
theorem halfTime_continuous : Continuous halfTime := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.div_const 2

theorem secondHalfTime_continuous : Continuous secondHalfTime := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.add continuous_const).div_const 2

/-- The actual first half of the frozen positive loop, with no replacement generator. -/
def upperHalf (j : Fin 4) : Path (meridianPoint j) (minusPoint j) where
  toFun t := smallCircleLoop j (halfTime t)
  continuous_toFun := (smallCircleLoop j).continuous.comp halfTime_continuous
  source' := by
    rw [halfTime_zero]
    exact (smallCircleLoop j).source
  target' := by
    rw [halfTime_one]
    exact smallCircleLoop_half j

/-- The actual second half, in chronological counterclockwise order. -/
def lowerHalf (j : Fin 4) : Path (minusPoint j) (meridianPoint j) where
  toFun t := smallCircleLoop j (secondHalfTime t)
  continuous_toFun := (smallCircleLoop j).continuous.comp secondHalfTime_continuous
  source' := by
    rw [secondHalfTime_zero]
    exact smallCircleLoop_half j
  target' := by
    rw [secondHalfTime_one]
    exact (smallCircleLoop j).target

/-- The two literal half paths concatenate to the original frozen circle pointwise. -/
theorem upper_lower_half_eq (j : Fin 4) : (upperHalf j).trans (lowerHalf j) = smallCircleLoop j := by
  apply Path.ext
  funext t
  rw [Path.trans_apply]
  split_ifs
  · change smallCircleLoop j (halfTime _) = smallCircleLoop j t
    congr 1
    apply Subtype.ext
    simp [halfTime]
  · change smallCircleLoop j (secondHalfTime _) = smallCircleLoop j t
    congr 1
    apply Subtype.ext
    simp [secondHalfTime]

theorem upperHalf_nonnegative (j : Fin 4) (t : unitInterval) : 0 ≤ (upperHalf j t).val 1 := by
  have hp := Real.pi_pos
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ Real.pi * (t : ℝ) by nlinarith [t.property.1])
    (show Real.pi * (t : ℝ) ≤ Real.pi by nlinarith [t.property.2])
  change 0 ≤ meridianRadius * (Circle.exp (2 * Real.pi * ((t : ℝ) / 2)) : ℂ).im
  rw [show 2 * Real.pi * ((t : ℝ) / 2) = Real.pi * (t : ℝ) by ring]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg (by norm_num [meridianRadius]) hs

theorem lowerHalf_nonpositive (j : Fin 4) (t : unitInterval) : (lowerHalf j t).val 1 ≤ 0 := by
  have hp := Real.pi_pos
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ Real.pi * (t : ℝ) by nlinarith [t.property.1])
    (show Real.pi * (t : ℝ) ≤ Real.pi by nlinarith [t.property.2])
  change meridianRadius * (Circle.exp (2 * Real.pi * (((t : ℝ) + 1) / 2)) : ℂ).im ≤ 0
  rw [show 2 * Real.pi * (((t : ℝ) + 1) / 2) = Real.pi * (t : ℝ) + Real.pi by ring]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_add_pi]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num [meridianRadius]) (neg_nonpos.mpr hs)



/-- Literal plus/minus crossing points of the actual original quarter circles. -/
def plusIntersection (m : ℕ) (s : Fin 2) (j : Fin 4) : DoubleTwistSharpCapOpenCover.Intersection m s :=
  zeroIntersection m s (cutMap m s (meridianPoint j)) (by
    change (meridianPoint j).val 1 = 0
    simp [meridianPoint_val])

def minusIntersection (m : ℕ) (s : Fin 2) (j : Fin 4) : DoubleTwistSharpCapOpenCover.Intersection m s :=
  zeroIntersection m s (cutMap m s (minusPoint j)) (by
    change (minusPoint j).val 1 = 0
    simp [minusPoint_val])

theorem plusIntersection_coordinates (m : ℕ) (s : Fin 2) (j : Fin 4) :
    (plusIntersection m s j).val.val.val = ![cutAxis m, cutY j + meridianRadius, 0] := by
  change ![cutAxis m, (meridianPoint j).val 0, (meridianPoint j).val 1] = _
  rw [meridianPoint_val]
  rfl

theorem minusIntersection_coordinates (m : ℕ) (s : Fin 2) (j : Fin 4) :
    (minusIntersection m s j).val.val.val = ![cutAxis m, cutY j - meridianRadius, 0] := by
  change ![cutAxis m, (minusPoint j).val 0, (minusPoint j).val 1] = _
  rw [minusPoint_val]
  rfl

/-- Original puncture order [1,-1,-3,4], literal actual cap component labels. -/
def plusLabel (s : Fin 2) : Fin 4 → Fin 3 := if s = 0 then ![1, 2, 0, 2] else ![1, 0, 1, 2]
def minusLabel (s : Fin 2) : Fin 4 → Fin 3 := if s = 0 then ![2, 0, 2, 1] else ![0, 1, 2, 1]

theorem plusIntersection_component (m : ℕ) (s : Fin 2) (j : Fin 4) :
    plusIntersection m s j ∈ DoubleTwistSharpCapOpenCover.intersectionComponent m s (plusLabel s j) := by
  change DoubleTwistSharpCapOpenCover.xy (plusIntersection m s j).val.val.val ∈
    if s = 0 then leftComponentRegion m (plusLabel s j) else rightComponentRegion m (plusLabel s j)
  rw [plusIntersection_coordinates]
  fin_cases s <;> fin_cases j <;>
    norm_num [plusLabel, leftComponentRegion, rightComponentRegion, DoubleTwistSharpCapOpenCover.xy,
      cutY, meridianRadius, cutAxis]
  all_goals linarith [DoubleTwistLayout.width_ge_two m]

theorem minusIntersection_component (m : ℕ) (s : Fin 2) (j : Fin 4) :
    minusIntersection m s j ∈ DoubleTwistSharpCapOpenCover.intersectionComponent m s (minusLabel s j) := by
  change DoubleTwistSharpCapOpenCover.xy (minusIntersection m s j).val.val.val ∈
    if s = 0 then leftComponentRegion m (minusLabel s j) else rightComponentRegion m (minusLabel s j)
  rw [minusIntersection_coordinates]
  fin_cases s <;> fin_cases j <;>
    norm_num [minusLabel, leftComponentRegion, rightComponentRegion, DoubleTwistSharpCapOpenCover.xy,
      cutY, meridianRadius, cutAxis]
  all_goals linarith [DoubleTwistLayout.width_ge_two m]

theorem plusIntersection_label (m : ℕ) (s : Fin 2) (j : Fin 4) :
    DisconnectedVanKampen.label (coverData m s) (plusIntersection m s j) = plusLabel s j :=
  DisconnectedVanKampen.label_eq_of_mem _ _ _ (plusIntersection_component m s j)

theorem minusIntersection_label (m : ℕ) (s : Fin 2) (j : Fin 4) :
    DisconnectedVanKampen.label (coverData m s) (minusIntersection m s j) = minusLabel s j :=
  DisconnectedVanKampen.label_eq_of_mem _ _ _ (minusIntersection_component m s j)



theorem baseWhisker_nonnegative (j : Fin 4) (t : unitInterval) : 0 ≤ (baseWhisker j t).val 1 := by
  rw [baseWhisker, Path.trans_apply]
  split_ifs
  · norm_num [FourPuncturedPlane.upperWhisker]
  · change 0 ≤ 1 - (2 * (t : ℝ) - 1)
    linarith [t.property.2]

/-- Original horizontal/down access lifted into the actual upper open. -/
def upperAccess (m : ℕ) (s : Fin 2) (j : Fin 4) :
    Path (⟨DoubleTwistSharpCapOpenCover.basePoint m s, DoubleTwistSharpCapOpenCover.basePoint_mem_upper m s⟩ :
      DoubleTwistSharpCapOpenCover.upperSet m s)
      (BasedVanKampen.leftMap (DoubleTwistSharpCapOpenCover.upperSet m s)
        (DoubleTwistSharpCapOpenCover.lowerSet m s) (plusIntersection m s j)) where
  toFun t := ⟨cutMap m s (baseWhisker j t), nonnegative_mem_upper m s _ (baseWhisker_nonnegative j t)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (cutMap m s).continuous.comp (baseWhisker j).continuous
  source' := by
    apply Subtype.ext
    simpa only [cutMap_base] using congrArg (cutMap m s) (baseWhisker j).source
  target' := by
    apply Subtype.ext
    exact congrArg (cutMap m s) (baseWhisker j).target

/-- Original first-half path lifted into the actual upper open, plus→minus. -/
def upperHalfInOpen (m : ℕ) (s : Fin 2) (j : Fin 4) :
    Path (BasedVanKampen.leftMap (DoubleTwistSharpCapOpenCover.upperSet m s)
      (DoubleTwistSharpCapOpenCover.lowerSet m s) (plusIntersection m s j))
      (BasedVanKampen.leftMap (DoubleTwistSharpCapOpenCover.upperSet m s)
      (DoubleTwistSharpCapOpenCover.lowerSet m s) (minusIntersection m s j)) where
  toFun t := ⟨cutMap m s (upperHalf j t), nonnegative_mem_upper m s _ (upperHalf_nonnegative j t)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (cutMap m s).continuous.comp (upperHalf j).continuous
  source' := by
    apply Subtype.ext
    exact congrArg (cutMap m s) (upperHalf j).source
  target' := by
    apply Subtype.ext
    exact congrArg (cutMap m s) (upperHalf j).target

/-- Original second-half path lifted into the actual lower open, minus→plus. -/
def lowerHalfInOpen (m : ℕ) (s : Fin 2) (j : Fin 4) :
    Path (BasedVanKampen.rightMap (DoubleTwistSharpCapOpenCover.upperSet m s)
      (DoubleTwistSharpCapOpenCover.lowerSet m s) (minusIntersection m s j))
      (BasedVanKampen.rightMap (DoubleTwistSharpCapOpenCover.upperSet m s)
      (DoubleTwistSharpCapOpenCover.lowerSet m s) (plusIntersection m s j)) where
  toFun t := ⟨cutMap m s (lowerHalf j t), nonpositive_mem_lower m s _ (lowerHalf_nonpositive j t)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (cutMap m s).continuous.comp (lowerHalf j).continuous
  source' := by
    apply Subtype.ext
    exact congrArg (cutMap m s) (lowerHalf j).source
  target' := by
    apply Subtype.ext
    exact congrArg (cutMap m s) (lowerHalf j).target

/-- Literal chronological upper-access/upper-half, lower-half, upper-access-return class. -/
def mixedCutClass (m : ℕ) (s : Fin 2) (j : Fin 4) : SharpGroup m s :=
  DisconnectedVanKampen.mappedPath (BasedVanKampen.ambientMap (DoubleTwistSharpCapOpenCover.upperSet m s))
    ((upperAccess m s j).trans (upperHalfInOpen m s j)) ≫
  DisconnectedVanKampen.mappedPath (BasedVanKampen.ambientMap (DoubleTwistSharpCapOpenCover.lowerSet m s))
    (lowerHalfInOpen m s j) ≫
  DisconnectedVanKampen.mappedPath (BasedVanKampen.ambientMap (DoubleTwistSharpCapOpenCover.upperSet m s))
    (upperAccess m s j).symm

/-- The frozen actual cut meridian equals that actual mixed-cover loop class. -/
theorem cutMeridianClass_eq_mixed (m : ℕ) (s : Fin 2) (j : Fin 4) :
    cutMeridianClass m s j = mixedCutClass m s j := by
  unfold cutMeridianClass cutHom
  rw [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk ((meridianLoop j).map (cutMap m s).continuous) = _
  rw [meridianLoop, ← upper_lower_half_eq j]
  change _ = DisconnectedVanKampen.pathArrow
      (((upperAccess m s j).trans (upperHalfInOpen m s j)).map
        (BasedVanKampen.ambientMap (DoubleTwistSharpCapOpenCover.upperSet m s)).continuous) ≫
    DisconnectedVanKampen.pathArrow ((lowerHalfInOpen m s j).map
      (BasedVanKampen.ambientMap (DoubleTwistSharpCapOpenCover.lowerSet m s)).continuous) ≫
    DisconnectedVanKampen.pathArrow ((upperAccess m s j).symm.map
      (BasedVanKampen.ambientMap (DoubleTwistSharpCapOpenCover.upperSet m s)).continuous)
  simp only [Path.map_trans, DisconnectedVanKampen.pathArrow, Path.Homotopic.Quotient.mk_trans]
  change (DisconnectedVanKampen.mappedPath (cutMap m s) (baseWhisker j) ≫
    ((DisconnectedVanKampen.mappedPath (cutMap m s) (upperHalf j) ≫
      DisconnectedVanKampen.mappedPath (cutMap m s) (lowerHalf j)) ≫
      DisconnectedVanKampen.mappedPath (cutMap m s) (baseWhisker j).symm)) =
    (DisconnectedVanKampen.mappedPath (cutMap m s) (baseWhisker j) ≫
      DisconnectedVanKampen.mappedPath (cutMap m s) (upperHalf j)) ≫
      DisconnectedVanKampen.mappedPath (cutMap m s) (lowerHalf j) ≫
      DisconnectedVanKampen.mappedPath (cutMap m s) (baseWhisker j).symm
  simp only [Category.assoc]

/-- Actual component-word calculation for each original radius-quarter CCW cut loop. -/
theorem cutMeridianClass_component_word (m : ℕ) (s : Fin 2) (j : Fin 4) :
    cutMeridianClass m s j =
      (componentClass m s (plusLabel s j))⁻¹ * componentClass m s (minusLabel s j) := by
  rw [cutMeridianClass_eq_mixed]
  have hw := DisconnectedVanKampen.mixed_loop_word (coverData m s)
    (minusIntersection m s j) (plusIntersection m s j)
    ((upperAccess m s j).trans (upperHalfInOpen m s j))
    (lowerHalfInOpen m s j) (upperAccess m s j).symm
  rw [plusIntersection_label, minusIntersection_label, coverGenerator_eq, coverGenerator_eq] at hw
  exact hw



/-- The actual component basis in the proved whole sharp factor free group. -/
def componentFreeWord (s : Fin 2) : Fin 3 → FreeGroup (Fin 2) :=
  if s = 0 then ![FreeGroup.of 0, FreeGroup.of 1, 1] else ![1, FreeGroup.of 0, FreeGroup.of 1]

theorem componentFreeWord_master (s : Fin 2) :
    componentFreeWord s (DoubleTwistSharpCapOpenCover.masterIndex s) = 1 := by
  fin_cases s <;> simp [componentFreeWord, DoubleTwistSharpCapOpenCover.masterIndex]

theorem componentFreeWord_independent (s : Fin 2) (i : Fin 2) :
    componentFreeWord s (independentIndex s i) = FreeGroup.of i := by
  fin_cases s <;> fin_cases i <;> simp [componentFreeWord, independentIndex]

theorem sharpPi1EquivFree_component (m : ℕ) (s : Fin 2) (j : Fin 3) :
    sharpPi1EquivFree m s (componentClass m s j) = componentFreeWord s j := by
  rcases independentIndex_exhaustive s j with hj | ⟨i, hi⟩
  · rw [hj, componentClass_master, map_one, componentFreeWord_master]
  · rw [← hi]
    change sharpPi1EquivFree m s (factorGenerator m s i) = componentFreeWord s (independentIndex s i)
    rw [sharpPi1EquivFree_generator, componentFreeWord_independent]

/-- Literal original cut order [1,-1,-3,4], in the actual lower/upper or between/exterior basis. -/
def factorCutWord (s : Fin 2) : Fin 4 → FreeGroup (Fin 2) :=
  if s = 0 then ![(FreeGroup.of 1)⁻¹, FreeGroup.of 0, (FreeGroup.of 0)⁻¹, FreeGroup.of 1]
  else ![(FreeGroup.of 0)⁻¹, FreeGroup.of 0, (FreeGroup.of 0)⁻¹ * FreeGroup.of 1,
    (FreeGroup.of 1)⁻¹ * FreeGroup.of 0]

/-- Four exact generator images of the actual straight cut inclusion into the whole sharp factor. -/
theorem sharpPi1EquivFree_cutMeridian (m : ℕ) (s : Fin 2) (j : Fin 4) :
    sharpPi1EquivFree m s (cutMeridianClass m s j) = factorCutWord s j := by
  rw [cutMeridianClass_component_word, map_mul, map_inv, sharpPi1EquivFree_component,
    sharpPi1EquivFree_component]
  fin_cases s <;> fin_cases j <;> simp [componentFreeWord, plusLabel, minusLabel, factorCutWord]





/-- Literal cut bases: left punctures0/1, right punctures0/3, all at frozen (0,1). -/
def cutBasisIndex (s : Fin 2) : Fin 2 → Fin 4 := if s = 0 then ![0, 1] else ![0, 3]
def cutFactorGenerator (m : ℕ) (s : Fin 2) (i : Fin 2) : SharpGroup m s :=
  cutMeridianClass m s (cutBasisIndex s i)

/-- Explicit change from literal cut basis values to the actual component basis values. -/
def normalizedFactorValues {G : Type*} [Group G] (s : Fin 2) (g : Fin 2 → G) : Fin 2 → G :=
  if s = 0 then ![g 1, (g 0)⁻¹] else ![(g 0)⁻¹, (g 0)⁻¹ * (g 1)⁻¹]

theorem normalizedFactorValues_map {G H : Type*} [Group G] [Group H]
    (h : G →* H) (s : Fin 2) (g : Fin 2 → G) (i : Fin 2) :
    h (normalizedFactorValues s g i) = normalizedFactorValues s (fun j => h (g j)) i := by
  fin_cases s <;> fin_cases i <;> simp [normalizedFactorValues]

/-- The actual component generators are explicit words in the two literal cut meridians. -/
theorem factorGenerator_cut_basis_word (m : ℕ) (s : Fin 2) (i : Fin 2) :
    factorGenerator m s i = normalizedFactorValues s (cutFactorGenerator m s) i := by
  apply (sharpPi1EquivFree m s).injective
  rw [sharpPi1EquivFree_generator]
  change FreeGroup.of i = (sharpPi1EquivFree m s).toMonoidHom (normalizedFactorValues s (cutFactorGenerator m s) i)
  rw [normalizedFactorValues_map (sharpPi1EquivFree m s).toMonoidHom]
  have hcut : ∀ j, (sharpPi1EquivFree m s).toMonoidHom (cutFactorGenerator m s j) =
      factorCutWord s (cutBasisIndex s j) := fun j => sharpPi1EquivFree_cutMeridian m s (cutBasisIndex s j)
  simp_rw [hcut]
  fin_cases s <;> fin_cases i <;> simp [normalizedFactorValues, factorCutWord, cutBasisIndex]

/-- Exact algebraic assignment, after the actual geometric cut images were proved. -/
theorem normalizedFactorValues_cut_word {G : Type*} [Group G] (s : Fin 2) (g : Fin 2 → G) (i : Fin 2) :
    FreeGroup.lift (normalizedFactorValues s g) (factorCutWord s (cutBasisIndex s i)) = g i := by
  fin_cases s <;> fin_cases i <;> simp [factorCutWord, cutBasisIndex, normalizedFactorValues]

/-- Actual sharp-factor UIP on two literal radius-quarter CCW cut meridians. -/
theorem cutFactorUniversal (m : ℕ) (s : Fin 2) (G : Type) [Group G] (g : Fin 2 → G) :
    ∃! h : SharpGroup m s →* G, ∀ i, h (cutFactorGenerator m s i) = g i := by
  let k : SharpGroup m s →* G :=
    (FreeGroup.lift (normalizedFactorValues s g)).comp (sharpPi1EquivFree m s).toMonoidHom
  have hkcut : ∀ i, k (cutFactorGenerator m s i) = g i := by
    intro i
    change FreeGroup.lift (normalizedFactorValues s g)
      (sharpPi1EquivFree m s (cutMeridianClass m s (cutBasisIndex s i))) = g i
    rw [sharpPi1EquivFree_cutMeridian]
    exact normalizedFactorValues_cut_word s g i
  have hkfactor : ∀ i, k (factorGenerator m s i) = normalizedFactorValues s g i := by
    intro i
    change FreeGroup.lift (normalizedFactorValues s g) (sharpPi1EquivFree m s (factorGenerator m s i)) = _
    rw [sharpPi1EquivFree_generator]
    exact FreeGroup.lift_apply_of
  obtain ⟨h0, hh0, huniq⟩ := factorUniversal m s G (normalizedFactorValues s g)
  refine ⟨k, hkcut, ?_⟩
  intro h hh
  have hhfactor : ∀ i, h (factorGenerator m s i) = normalizedFactorValues s g i := by
    intro i
    rw [factorGenerator_cut_basis_word, normalizedFactorValues_map]
    have he : (fun j => h (cutFactorGenerator m s j)) = g := funext hh
    rw [he]
  exact (huniq h hhfactor).trans (huniq k hkfactor).symm

/-- Proved actual whole-factor equivalence normalized on the literal cut meridians. -/
def cutPi1EquivFree (m : ℕ) (s : Fin 2) : SharpGroup m s ≃* FreeGroup (Fin 2) :=
  FiniteGeneratorUniversal.equivOfUniversal (Fin 2) (cutFactorGenerator m s) (cutFactorUniversal m s)

@[simp] theorem cutPi1EquivFree_generator (m : ℕ) (s : Fin 2) (i : Fin 2) :
    cutPi1EquivFree m s (cutFactorGenerator m s i) = FreeGroup.of i :=
  FiniteGeneratorUniversal.equivOfUniversal_generator _ _ _ i

theorem cutPi1EquivFree_symm_apply (m : ℕ) (s : Fin 2) (w : FreeGroup (Fin 2)) :
    (cutPi1EquivFree m s).symm w = FreeGroup.lift (cutFactorGenerator m s) w :=
  FiniteGeneratorUniversal.equivOfUniversal_symm_apply _ _ _ w

/-- All four actual sharp cut images in the literal chosen-meridian basis. -/
def normalizedCutWord (s : Fin 2) : Fin 4 → FreeGroup (Fin 2) :=
  if s = 0 then ![FreeGroup.of 0, FreeGroup.of 1, (FreeGroup.of 1)⁻¹, (FreeGroup.of 0)⁻¹]
  else ![FreeGroup.of 0, (FreeGroup.of 0)⁻¹, (FreeGroup.of 1)⁻¹, FreeGroup.of 1]

theorem normalizedFactorValues_all_cut_words (s : Fin 2) (j : Fin 4) :
    FreeGroup.lift (normalizedFactorValues s (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))
      (factorCutWord s j) = normalizedCutWord s j := by
  fin_cases s <;> fin_cases j <;> simp [normalizedFactorValues, factorCutWord, normalizedCutWord]

theorem cutPi1EquivFree_component_generator (m : ℕ) (s : Fin 2) (i : Fin 2) :
    cutPi1EquivFree m s (factorGenerator m s i) =
      normalizedFactorValues s (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) i := by
  rw [factorGenerator_cut_basis_word]
  change (cutPi1EquivFree m s).toMonoidHom (normalizedFactorValues s (cutFactorGenerator m s) i) = _
  rw [normalizedFactorValues_map (cutPi1EquivFree m s).toMonoidHom]
  have he : (fun j => (cutPi1EquivFree m s).toMonoidHom (cutFactorGenerator m s j)) = FreeGroup.of :=
    funext (cutPi1EquivFree_generator m s)
  rw [he]

/-- Equality of actual homomorphisms, determined by the proved actual component-generator UIP. -/
theorem cutPi1EquivFree_as_lift (m : ℕ) (s : Fin 2) :
    (cutPi1EquivFree m s).toMonoidHom =
      (FreeGroup.lift (normalizedFactorValues s (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))).comp
        (sharpPi1EquivFree m s).toMonoidHom := by
  obtain ⟨h0, hh0, huniq⟩ := factorUniversal m s (FreeGroup (Fin 2))
    (normalizedFactorValues s (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))
  apply (huniq _ (cutPi1EquivFree_component_generator m s)).trans
  symm
  apply huniq
  intro i
  change FreeGroup.lift _ (sharpPi1EquivFree m s (factorGenerator m s i)) = _
  rw [sharpPi1EquivFree_generator]
  exact FreeGroup.lift_apply_of

/-- Four exact literal CCW cut images of actual sharp cap factors: left [a,b,b^-1,a^-1], right [a,a^-1,b^-1,b]. -/
theorem cutPi1EquivFree_cutMeridian (m : ℕ) (s : Fin 2) (j : Fin 4) :
    cutPi1EquivFree m s (cutMeridianClass m s j) = normalizedCutWord s j := by
  change (cutPi1EquivFree m s).toMonoidHom (cutMeridianClass m s j) = _
  rw [cutPi1EquivFree_as_lift, MonoidHom.comp_apply]
  change FreeGroup.lift (normalizedFactorValues s (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))
    (sharpPi1EquivFree m s (cutMeridianClass m s j)) = _
  rw [sharpPi1EquivFree_cutMeridian]
  exact normalizedFactorValues_all_cut_words s j





def leftSharpFrozenBasePi1EquivFree (m : ℕ) :
    FundamentalGroup (LeftSharpFactor m) (leftSharpBasePoint m) ≃* FreeGroup (Fin 2) := by
  rw [← DoubleTwistSharpCapOpenCover.basePoint_left m]
  exact cutPi1EquivFree m 0

def rightSharpFrozenBasePi1EquivFree (m : ℕ) :
    FundamentalGroup (RightSharpFactor m) (rightSharpBasePoint m) ≃* FreeGroup (Fin 2) := by
  rw [← DoubleTwistSharpCapOpenCover.basePoint_right m]
  exact cutPi1EquivFree m 1

/-- Actual original spatial left open-factor group, transported through the actual full untwist and corner homeomorphism. -/
def originalLeftPi1EquivFree (m : ℕ) :
    FundamentalGroup (DoubleTwistUntwistedFactorGeometry.LeftFactor m)
      (DoubleTwistUntwistedFactorGeometry.leftBasePoint m) ≃* FreeGroup (Fin 2) :=
  (leftSharpGroupEquiv m).trans (leftSharpFrozenBasePi1EquivFree m)

/-- Actual original spatial right open-factor group, with the completed original L phase retained. -/
def originalRightPi1EquivFree (m : ℕ) :
    FundamentalGroup (DoubleTwistUntwistedFactorGeometry.RightFactor m)
      (DoubleTwistUntwistedFactorGeometry.rightBasePoint m) ≃* FreeGroup (Fin 2) :=
  (rightSharpGroupEquiv m).trans (rightSharpFrozenBasePi1EquivFree m)

/-- Original left cut inclusion equals the genuinely transported annular cut map; no annulus-identity simplification. -/
theorem originalLeftPi1EquivFree_cut_naturality (m : ℕ) (j : Fin 4) :
    originalLeftPi1EquivFree m
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint m) (meridianClass j)) =
      leftSharpFrozenBasePi1EquivFree m
        (FundamentalGroup.mapOfEq (leftSharpCutMap m) (leftSharpCutMap_basePoint m) (meridianClass j)) := by
  change leftSharpFrozenBasePi1EquivFree m
    (leftSharpGroupEquiv m (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
      (DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint m) (meridianClass j))) = _
  have hp : leftSharpGroupEquiv m
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint m) (meridianClass j)) =
      FundamentalGroup.mapOfEq (leftSharpCutMap m) (leftSharpCutMap_basePoint m) (meridianClass j) := by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using
      congrArg (fun h => h (meridianClass j)) (leftSharpBasedCutMap_naturality m)
  exact congrArg (leftSharpFrozenBasePi1EquivFree m) hp

/-- Original right cut inclusion equals the genuinely transported annular cut map; remaining boundary action must still be computed. -/
theorem originalRightPi1EquivFree_cut_naturality (m : ℕ) (j : Fin 4) :
    originalRightPi1EquivFree m
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint m) (meridianClass j)) =
      rightSharpFrozenBasePi1EquivFree m
        (FundamentalGroup.mapOfEq (rightSharpCutMap m) (rightSharpCutMap_basePoint m) (meridianClass j)) := by
  change rightSharpFrozenBasePi1EquivFree m
    (rightSharpGroupEquiv m (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)
      (DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint m) (meridianClass j))) = _
  have hp : rightSharpGroupEquiv m
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint m) (meridianClass j)) =
      FundamentalGroup.mapOfEq (rightSharpCutMap m) (rightSharpCutMap_basePoint m) (meridianClass j) := by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using
      congrArg (fun h => h (meridianClass j)) (rightSharpBasedCutMap_naturality m)
  exact congrArg (rightSharpFrozenBasePi1EquivFree m) hp







/-- Every actual whole sharp-factor point is joined to the actual frozen basepoint. -/
theorem sharpFactor_joined_base (m : ℕ) (s : Fin 2) (p : DoubleTwistSharpCapOpenCover.CapFactor m s) :
    Joined (DoubleTwistSharpCapOpenCover.basePoint m s) p := by
  let f : FundamentalGroupoid.mk (DoubleTwistSharpCapOpenCover.basePoint m s) ⟶ FundamentalGroupoid.mk p :=
    DisconnectedVanKampen.ambientWhisker (coverData m s) (FundamentalGroupoid.mk p)
  obtain ⟨q, _hq⟩ := Quotient.exists_rep f
  exact ⟨q⟩

theorem sharpFactor_pathConnected (m : ℕ) (s : Fin 2) :
    PathConnectedSpace (DoubleTwistSharpCapOpenCover.CapFactor m s) :=
  ⟨⟨DoubleTwistSharpCapOpenCover.basePoint m s⟩,
    fun p q => (sharpFactor_joined_base m s p).symm.trans (sharpFactor_joined_base m s q)⟩

theorem originalLeft_pathConnected (m : ℕ) :
    PathConnectedSpace (DoubleTwistUntwistedFactorGeometry.LeftFactor m) := by
  let : PathConnectedSpace (LeftSharpFactor m) := sharpFactor_pathConnected m 0
  exact (leftSharpHomeomorph m).symm.pathConnectedSpace

theorem originalRight_pathConnected (m : ℕ) :
    PathConnectedSpace (DoubleTwistUntwistedFactorGeometry.RightFactor m) := by
  let : PathConnectedSpace (RightSharpFactor m) := sharpFactor_pathConnected m 1
  exact (rightSharpHomeomorph m).symm.pathConnectedSpace



end KnotHolonomy.Family.DoubleTwistSharpCapPi1


