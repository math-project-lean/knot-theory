import KnotHolonomy.Topology.FourPuncturedPlanePair
import KnotHolonomy.Topology.FourPuncturedPlaneFactors
import KnotHolonomy.Topology.FiniteGeneratorUniversal

/-! Actual four-punctured-plane generator universal property, derived from
actual two-puncture annex covers and the frozen actual first-cut cover.
The named generators are the original paths based at (0,1). No compactified
sphere, positive knot-meridian orientation, peripheral framing, or exterior
presentation is claimed here. -/

noncomputable section
open Set Function
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Topology.FourPuncturedPlaneFree

open KnotHolonomy.Family.DoubleTwistComplementCover
open KnotHolonomy.Family.DoubleTwistOverlapRetraction
open FourPuncturedPlane FourPuncturedPlaneSinglePoint FourPuncturedPlaneBasedMaps




/-- Coordinate-identity homeomorphism with the actual left two-point plane. -/
def leftPairHomeomorph : FourPuncturedPlaneFactors.LeftPlane ≃ₜ FourPuncturedPlanePair.PairPlane (-3) (-1) where
  toFun p := ⟨p.val, by
    rintro ⟨j, hj⟩
    exact p.property ⟨j, by
      fin_cases j <;> simpa [FourPuncturedPlaneFactors.leftPuncture, FourPuncturedPlaneFactors.leftIndex, puncture, cutY,
        FourPuncturedPlanePair.pairPuncture, singlePuncture] using hj⟩⟩
  invFun p := ⟨p.val, by
    rintro ⟨j, hj⟩
    exact p.property ⟨j, by
      fin_cases j <;> simpa [FourPuncturedPlaneFactors.leftPuncture, FourPuncturedPlaneFactors.leftIndex, puncture, cutY,
        FourPuncturedPlanePair.pairPuncture, singlePuncture] using hj⟩⟩
  left_inv p := rfl
  right_inv p := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- Coordinate-identity homeomorphism with the actual right two-point plane. -/
def rightPairHomeomorph : FourPuncturedPlaneFactors.RightPlane ≃ₜ FourPuncturedPlanePair.PairPlane 1 4 where
  toFun p := ⟨p.val, by
    rintro ⟨j, hj⟩
    exact p.property ⟨j, by
      fin_cases j <;> simpa [FourPuncturedPlaneFactors.rightPuncture, FourPuncturedPlaneFactors.rightIndex, puncture, cutY,
        FourPuncturedPlanePair.pairPuncture, singlePuncture] using hj⟩⟩
  invFun p := ⟨p.val, by
    rintro ⟨j, hj⟩
    exact p.property ⟨j, by
      fin_cases j <;> simpa [FourPuncturedPlaneFactors.rightPuncture, FourPuncturedPlaneFactors.rightIndex, puncture, cutY,
        FourPuncturedPlanePair.pairPuncture, singlePuncture] using hj⟩⟩
  left_inv p := rfl
  right_inv p := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val

@[simp] theorem leftPairHomeomorph_basePoint :
    leftPairHomeomorph FourPuncturedPlaneFactors.leftBasePoint = FourPuncturedPlanePair.pairBasePoint (-3) (-1) := rfl
@[simp] theorem rightPairHomeomorph_basePoint :
    rightPairHomeomorph FourPuncturedPlaneFactors.rightBasePoint = FourPuncturedPlanePair.pairBasePoint 1 4 := rfl

/-- Both directions are induced by the exact coordinate homeomorphism. -/
def leftPairGroupEquiv : FundamentalGroup FourPuncturedPlaneFactors.LeftPlane FourPuncturedPlaneFactors.leftBasePoint ≃*
    FundamentalGroup (FourPuncturedPlanePair.PairPlane (-3) (-1)) (FourPuncturedPlanePair.pairBasePoint (-3) (-1)) :=
  basedGroupEquiv FourPuncturedPlaneFactors.leftBasePoint (FourPuncturedPlanePair.pairBasePoint (-3) (-1))
    (leftPairHomeomorph : C(FourPuncturedPlaneFactors.LeftPlane, FourPuncturedPlanePair.PairPlane (-3) (-1))) rfl
    (leftPairHomeomorph.symm : C(FourPuncturedPlanePair.PairPlane (-3) (-1), FourPuncturedPlaneFactors.LeftPlane)) rfl
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _))
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _)) (fun _ => rfl) (fun _ => rfl)

def rightPairGroupEquiv : FundamentalGroup FourPuncturedPlaneFactors.RightPlane FourPuncturedPlaneFactors.rightBasePoint ≃*
    FundamentalGroup (FourPuncturedPlanePair.PairPlane 1 4) (FourPuncturedPlanePair.pairBasePoint 1 4) :=
  basedGroupEquiv FourPuncturedPlaneFactors.rightBasePoint (FourPuncturedPlanePair.pairBasePoint 1 4)
    (rightPairHomeomorph : C(FourPuncturedPlaneFactors.RightPlane, FourPuncturedPlanePair.PairPlane 1 4)) rfl
    (rightPairHomeomorph.symm : C(FourPuncturedPlanePair.PairPlane 1 4, FourPuncturedPlaneFactors.RightPlane)) rfl
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _))
    (ContinuousMap.Homotopy.refl (ContinuousMap.id _)) (fun _ => rfl) (fun _ => rfl)

@[simp] theorem leftFactorClamp_basePoint : FourPuncturedPlaneFactors.leftFactorClampMap FourPuncturedPlaneFactors.leftBasePoint =
    (⟨planeBasePoint, FourPuncturedPlaneSplit.basePoint_mem_middle.1⟩ : FourPuncturedPlaneSplit.LeftRegion) := by
  apply Subtype.ext
  apply Subtype.ext
  ext k
  fin_cases k <;> norm_num [FourPuncturedPlaneFactors.leftFactorClampMap, FourPuncturedPlaneFactors.leftFactorClamp, FourPuncturedPlaneFactors.leftBasePoint,
    FourPuncturedPlaneFactors.leftForget, planeBasePoint]

@[simp] theorem rightFactorClamp_basePoint : FourPuncturedPlaneFactors.rightFactorClampMap FourPuncturedPlaneFactors.rightBasePoint =
    (⟨planeBasePoint, FourPuncturedPlaneSplit.basePoint_mem_middle.2⟩ : FourPuncturedPlaneSplit.RightRegion) := by
  apply Subtype.ext
  apply Subtype.ext
  ext k
  fin_cases k <;> norm_num [FourPuncturedPlaneFactors.rightFactorClampMap, FourPuncturedPlaneFactors.rightFactorClamp, FourPuncturedPlaneFactors.rightBasePoint,
    FourPuncturedPlaneFactors.rightForget, planeBasePoint]

theorem leftPlaneDeformation_base_fixed (t : unitInterval) :
    FourPuncturedPlaneFactors.leftPlaneDeformationHomotopy (t, FourPuncturedPlaneFactors.leftBasePoint) = FourPuncturedPlaneFactors.leftBasePoint := by
  apply Subtype.ext
  change ![(1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * min (0 : ℝ) 0, (1 : ℝ)] = ![0, 1]
  simp

theorem rightPlaneDeformation_base_fixed (t : unitInterval) :
    FourPuncturedPlaneFactors.rightPlaneDeformationHomotopy (t, FourPuncturedPlaneFactors.rightBasePoint) = FourPuncturedPlaneFactors.rightBasePoint := by
  apply Subtype.ext
  change ![(1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * max (0 : ℝ) 0, (1 : ℝ)] = ![0, 1]
  simp

/-- The frozen homotopy-equivalence inverse agrees with the actual clamp map,
by its proved based homotopy, not by choosing an abstract inverse. -/
theorem leftFactorGroupEquiv_symm_apply (p : FundamentalGroup FourPuncturedPlaneFactors.LeftPlane FourPuncturedPlaneFactors.leftBasePoint) :
    FourPuncturedPlaneFactors.leftFactorGroupEquiv.symm p =
      FundamentalGroup.mapOfEq FourPuncturedPlaneFactors.leftFactorClampMap leftFactorClamp_basePoint p := by
  apply FourPuncturedPlaneFactors.leftFactorGroupEquiv.injective
  rw [MulEquiv.apply_symm_apply, FourPuncturedPlaneFactors.leftFactorGroupEquiv_apply]
  have hi := mapOfEq_leftInverse FourPuncturedPlaneFactors.leftBasePoint
    (⟨planeBasePoint, FourPuncturedPlaneSplit.basePoint_mem_middle.1⟩ : FourPuncturedPlaneSplit.LeftRegion)
    FourPuncturedPlaneFactors.leftFactorClampMap leftFactorClamp_basePoint FourPuncturedPlaneFactors.leftForgetMap rfl
    FourPuncturedPlaneFactors.leftPlaneDeformationHomotopy.symm
    (fun t => leftPlaneDeformation_base_fixed (unitInterval.symm t))
  rw [mapOfEq_rfl] at hi
  exact (hi p).symm

theorem rightFactorGroupEquiv_symm_apply (p : FundamentalGroup FourPuncturedPlaneFactors.RightPlane FourPuncturedPlaneFactors.rightBasePoint) :
    FourPuncturedPlaneFactors.rightFactorGroupEquiv.symm p =
      FundamentalGroup.mapOfEq FourPuncturedPlaneFactors.rightFactorClampMap rightFactorClamp_basePoint p := by
  apply FourPuncturedPlaneFactors.rightFactorGroupEquiv.injective
  rw [MulEquiv.apply_symm_apply, FourPuncturedPlaneFactors.rightFactorGroupEquiv_apply]
  have hi := mapOfEq_leftInverse FourPuncturedPlaneFactors.rightBasePoint
    (⟨planeBasePoint, FourPuncturedPlaneSplit.basePoint_mem_middle.2⟩ : FourPuncturedPlaneSplit.RightRegion)
    FourPuncturedPlaneFactors.rightFactorClampMap rightFactorClamp_basePoint FourPuncturedPlaneFactors.rightForgetMap rfl
    FourPuncturedPlaneFactors.rightPlaneDeformationHomotopy.symm
    (fun t => rightPlaneDeformation_base_fixed (unitInterval.symm t))
  rw [mapOfEq_rfl] at hi
  exact (hi p).symm

/-- Actual factor maps into the original four-punctured plane. -/
def leftFactorAmbientMap : C(FourPuncturedPlaneFactors.LeftPlane, PuncturedPlane) :=
  (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.leftRegion).comp FourPuncturedPlaneFactors.leftFactorClampMap

def rightFactorAmbientMap : C(FourPuncturedPlaneFactors.RightPlane, PuncturedPlane) :=
  (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.rightRegion).comp FourPuncturedPlaneFactors.rightFactorClampMap

@[simp] theorem leftFactorAmbient_basePoint :
    leftFactorAmbientMap FourPuncturedPlaneFactors.leftBasePoint = planeBasePoint := by
  change (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.leftRegion) (FourPuncturedPlaneFactors.leftFactorClampMap FourPuncturedPlaneFactors.leftBasePoint) = _
  rw [leftFactorClamp_basePoint]
  rfl
@[simp] theorem rightFactorAmbient_basePoint :
    rightFactorAmbientMap FourPuncturedPlaneFactors.rightBasePoint = planeBasePoint := by
  change (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.rightRegion) (FourPuncturedPlaneFactors.rightFactorClampMap FourPuncturedPlaneFactors.rightBasePoint) = _
  rw [rightFactorClamp_basePoint]
  rfl

theorem leftFactorInjection_map : FourPuncturedPlaneFactors.leftFactorInjection =
    FundamentalGroup.mapOfEq leftFactorAmbientMap leftFactorAmbient_basePoint := by
  unfold leftFactorAmbientMap
  rw [mapOfEq_comp FourPuncturedPlaneFactors.leftBasePoint
    (⟨planeBasePoint, FourPuncturedPlaneSplit.basePoint_mem_middle.1⟩ : FourPuncturedPlaneSplit.LeftRegion)
    FourPuncturedPlaneFactors.leftFactorClampMap leftFactorClamp_basePoint planeBasePoint
    (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.leftRegion) rfl, mapOfEq_rfl]
  apply MonoidHom.ext
  intro p
  change FundamentalGroup.map (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.leftRegion)
    (⟨planeBasePoint, FourPuncturedPlaneSplit.basePoint_mem_middle.1⟩ : FourPuncturedPlaneSplit.LeftRegion)
    (FourPuncturedPlaneFactors.leftFactorGroupEquiv.symm p) = _
  rw [leftFactorGroupEquiv_symm_apply, MonoidHom.comp_apply]
  rfl

theorem rightFactorInjection_map : FourPuncturedPlaneFactors.rightFactorInjection =
    FundamentalGroup.mapOfEq rightFactorAmbientMap rightFactorAmbient_basePoint := by
  unfold rightFactorAmbientMap
  rw [mapOfEq_comp FourPuncturedPlaneFactors.rightBasePoint
    (⟨planeBasePoint, FourPuncturedPlaneSplit.basePoint_mem_middle.2⟩ : FourPuncturedPlaneSplit.RightRegion)
    FourPuncturedPlaneFactors.rightFactorClampMap rightFactorClamp_basePoint planeBasePoint
    (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.rightRegion) rfl, mapOfEq_rfl]
  apply MonoidHom.ext
  intro p
  change FundamentalGroup.map (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.rightRegion)
    (⟨planeBasePoint, FourPuncturedPlaneSplit.basePoint_mem_middle.2⟩ : FourPuncturedPlaneSplit.RightRegion)
    (FourPuncturedPlaneFactors.rightFactorGroupEquiv.symm p) = _
  rw [rightFactorGroupEquiv_symm_apply, MonoidHom.comp_apply]
  rfl


/-- Pointwise coordinate agreement is preserved by actual path concatenation,
even when the paths lie in different actual subspaces. -/
theorem coordinateProperty_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Plane) (g : Y → Plane) {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y}
    (p : Path x₀ x₁) (q : Path x₁ x₂) (r : Path y₀ y₁) (s : Path y₁ y₂)
    (hp : ∀ t, f (p t) = g (r t)) (hq : ∀ t, f (q t) = g (s t)) :
    ∀ t, f (p.trans q t) = g (r.trans s t) := by
  intro t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- Original four-puncture and single-puncture meridian paths have exactly
identical coordinates and identical concatenation schedules. -/
theorem meridianLoop_single_val (j : Fin 4) (t : unitInterval) :
    (meridianLoop j t : Plane) = (singleAboveMeridianLoop (cutY j) t : Plane) := by
  let f : PuncturedPlane → Plane := Subtype.val
  let g : SinglePlane (cutY j) → Plane := Subtype.val
  have hu : ∀ s, f (upperWhisker j s) = g (singleUpperWhisker (cutY j) s) := fun _ => rfl
  have hd : ∀ s, f (downWhisker j s) = g (singleDownWhisker (cutY j) s) := fun _ => rfl
  have ha : ∀ s, f (baseWhisker j s) = g (singleAccessWhisker (cutY j) s) :=
    coordinateProperty_trans f g (upperWhisker j) (downWhisker j)
      (singleUpperWhisker (cutY j)) (singleDownWhisker (cutY j)) hu hd
  have hl : ∀ s, f (smallCircleLoop j s) = g (singlePositiveLoop (cutY j) s) := by
    intro s
    change (circleAround j (CircleFundamentalGroup.positiveLoop s) : Plane) =
      (singleCircleMap (cutY j) (CircleFundamentalGroup.positiveLoop s) : Plane)
    rw [singleCircleMap_val]
    rfl
  have har : ∀ s, f ((baseWhisker j).symm s) = g ((singleAccessWhisker (cutY j)).symm s) :=
    fun s => ha (unitInterval.symm s)
  exact coordinateProperty_trans f g (baseWhisker j)
    ((smallCircleLoop j).trans (baseWhisker j).symm) (singleAccessWhisker (cutY j))
    ((singlePositiveLoop (cutY j)).trans (singleAccessWhisker (cutY j)).symm) ha
    (coordinateProperty_trans f g (smallCircleLoop j) (baseWhisker j).symm
      (singlePositiveLoop (cutY j)) (singleAccessWhisker (cutY j)).symm hl har) t

/-- All of the negative-puncture access and circle path stays nonpositive,
including its horizontal access segment. -/
theorem singleMeridian_nonpos (a : ℝ) (ha : a + meridianRadius ≤ 0) :
    ∀ t, (singleAboveMeridianLoop a t).val 0 ≤ 0 := by
  let Q : SinglePlane a → Prop := fun p => p.val 0 ≤ 0
  have hu : ∀ t, Q (singleUpperWhisker a t) := by
    intro t
    exact mul_nonpos_of_nonneg_of_nonpos t.property.1 ha
  have hd : ∀ t, Q (singleDownWhisker a t) := fun _ => ha
  have hacc : ∀ t, Q (singleAccessWhisker a t) :=
    pathProperty_trans Q (singleUpperWhisker a) (singleDownWhisker a) hu hd
  have hl : ∀ t, Q (singlePositiveLoop a t) :=
    fun t => le_trans (FourPuncturedPlanePair.singlePositiveLoop_x_bounds a t).2 ha
  exact pathProperty_trans Q (singleAccessWhisker a)
    ((singlePositiveLoop a).trans (singleAccessWhisker a).symm) hacc
    (pathProperty_trans Q (singlePositiveLoop a) (singleAccessWhisker a).symm hl
      (pathProperty_symm Q (singleAccessWhisker a) hacc))

/-- The positive-puncture access and circle path stays nonnegative. -/
theorem singleMeridian_nonneg (a : ℝ) (ha : 0 ≤ a - meridianRadius) :
    ∀ t, 0 ≤ (singleAboveMeridianLoop a t).val 0 := by
  let Q : SinglePlane a → Prop := fun p => 0 ≤ p.val 0
  have hedge : 0 ≤ a + meridianRadius := by
    dsimp [meridianRadius] at ha ⊢
    linarith
  have hu : ∀ t, Q (singleUpperWhisker a t) := by
    intro t
    exact mul_nonneg t.property.1 hedge
  have hd : ∀ t, Q (singleDownWhisker a t) := fun _ => hedge
  have hacc : ∀ t, Q (singleAccessWhisker a t) :=
    pathProperty_trans Q (singleUpperWhisker a) (singleDownWhisker a) hu hd
  have hl : ∀ t, Q (singlePositiveLoop a t) :=
    fun t => le_trans ha (FourPuncturedPlanePair.singlePositiveLoop_x_bounds a t).1
  exact pathProperty_trans Q (singleAccessWhisker a)
    ((singlePositiveLoop a).trans (singleAccessWhisker a).symm) hacc
    (pathProperty_trans Q (singlePositiveLoop a) (singleAccessWhisker a).symm hl
      (pathProperty_symm Q (singleAccessWhisker a) hacc))

theorem leftGap : (-3 : ℝ) + 1 / 2 < -1 := by norm_num
theorem rightGap : (1 : ℝ) + 1 / 2 < 4 := by norm_num

theorem leftPairMeridianLoop_val (j : Fin 2) (t : unitInterval) :
    (FourPuncturedPlanePair.pairMeridianLoop (-3) (-1) leftGap j t : Plane) =
      (singleAboveMeridianLoop (cutY (FourPuncturedPlaneFactors.leftIndex j)) t : Plane) := by
  fin_cases j
  · simpa [FourPuncturedPlanePair.pairMeridianLoop, FourPuncturedPlaneFactors.leftIndex, cutY] using
      FourPuncturedPlanePair.pairLeftMeridianLoop_val (-3) (-1) leftGap t
  · simpa [FourPuncturedPlanePair.pairMeridianLoop, FourPuncturedPlaneFactors.leftIndex, cutY] using
      FourPuncturedPlanePair.pairRightMeridianLoop_val (-3) (-1) leftGap t

theorem rightPairMeridianLoop_val (j : Fin 2) (t : unitInterval) :
    (FourPuncturedPlanePair.pairMeridianLoop 1 4 rightGap j t : Plane) =
      (singleAboveMeridianLoop (cutY (FourPuncturedPlaneFactors.rightIndex j)) t : Plane) := by
  fin_cases j
  · simpa [FourPuncturedPlanePair.pairMeridianLoop, FourPuncturedPlaneFactors.rightIndex, cutY] using
      FourPuncturedPlanePair.pairLeftMeridianLoop_val 1 4 rightGap t
  · simpa [FourPuncturedPlanePair.pairMeridianLoop, FourPuncturedPlaneFactors.rightIndex, cutY] using
      FourPuncturedPlanePair.pairRightMeridianLoop_val 1 4 rightGap t

/-- Exact actual pair-to-four-puncture maps. -/
def leftPairAmbientMap : C(FourPuncturedPlanePair.PairPlane (-3) (-1), PuncturedPlane) :=
  leftFactorAmbientMap.comp (leftPairHomeomorph.symm :
    C(FourPuncturedPlanePair.PairPlane (-3) (-1), FourPuncturedPlaneFactors.LeftPlane))

def rightPairAmbientMap : C(FourPuncturedPlanePair.PairPlane 1 4, PuncturedPlane) :=
  rightFactorAmbientMap.comp (rightPairHomeomorph.symm :
    C(FourPuncturedPlanePair.PairPlane 1 4, FourPuncturedPlaneFactors.RightPlane))

@[simp] theorem leftPairAmbient_basePoint :
    leftPairAmbientMap (FourPuncturedPlanePair.pairBasePoint (-3) (-1)) = planeBasePoint :=
  leftFactorAmbient_basePoint
@[simp] theorem rightPairAmbient_basePoint :
    rightPairAmbientMap (FourPuncturedPlanePair.pairBasePoint 1 4) = planeBasePoint :=
  rightFactorAmbient_basePoint

def leftPairInjection : FundamentalGroup (FourPuncturedPlanePair.PairPlane (-3) (-1))
    (FourPuncturedPlanePair.pairBasePoint (-3) (-1)) →* FundamentalGroup PuncturedPlane planeBasePoint :=
  FourPuncturedPlaneFactors.leftFactorInjection.comp leftPairGroupEquiv.symm.toMonoidHom

def rightPairInjection : FundamentalGroup (FourPuncturedPlanePair.PairPlane 1 4)
    (FourPuncturedPlanePair.pairBasePoint 1 4) →* FundamentalGroup PuncturedPlane planeBasePoint :=
  FourPuncturedPlaneFactors.rightFactorInjection.comp rightPairGroupEquiv.symm.toMonoidHom

theorem leftPairInjection_map : leftPairInjection =
    FundamentalGroup.mapOfEq leftPairAmbientMap leftPairAmbient_basePoint := by
  have he := mapOfEq_comp (FourPuncturedPlanePair.pairBasePoint (-3) (-1))
    FourPuncturedPlaneFactors.leftBasePoint (leftPairHomeomorph.symm :
      C(FourPuncturedPlanePair.PairPlane (-3) (-1), FourPuncturedPlaneFactors.LeftPlane))
    rfl planeBasePoint leftFactorAmbientMap leftFactorAmbient_basePoint
  rw [← leftFactorInjection_map] at he
  exact he.symm

theorem rightPairInjection_map : rightPairInjection =
    FundamentalGroup.mapOfEq rightPairAmbientMap rightPairAmbient_basePoint := by
  have he := mapOfEq_comp (FourPuncturedPlanePair.pairBasePoint 1 4)
    FourPuncturedPlaneFactors.rightBasePoint (rightPairHomeomorph.symm :
      C(FourPuncturedPlanePair.PairPlane 1 4, FourPuncturedPlaneFactors.RightPlane))
    rfl planeBasePoint rightFactorAmbientMap rightFactorAmbient_basePoint
  rw [← rightFactorInjection_map] at he
  exact he.symm

/-- Each actual left-factor generator is precisely the original named loop. -/
theorem leftPairInjection_meridian (j : Fin 2) :
    leftPairInjection (FourPuncturedPlanePair.pairMeridianClass (-3) (-1) leftGap j) =
      meridianClass (FourPuncturedPlaneFactors.leftIndex j) := by
  rw [leftPairInjection_map, FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk
    (((FourPuncturedPlanePair.pairMeridianLoop (-3) (-1) leftGap j).map leftPairAmbientMap.continuous).cast
      leftPairAmbient_basePoint.symm leftPairAmbient_basePoint.symm) =
    Path.Homotopic.Quotient.mk (meridianLoop (FourPuncturedPlaneFactors.leftIndex j))
  congr 1
  apply Path.ext
  funext t
  apply Subtype.ext
  change ![min ((FourPuncturedPlanePair.pairMeridianLoop (-3) (-1) leftGap j t : Plane) 0) 0,
    (FourPuncturedPlanePair.pairMeridianLoop (-3) (-1) leftGap j t : Plane) 1] = _
  rw [leftPairMeridianLoop_val]
  have hbound : cutY (FourPuncturedPlaneFactors.leftIndex j) + meridianRadius ≤ 0 := by
    fin_cases j <;> norm_num [cutY, FourPuncturedPlaneFactors.leftIndex, meridianRadius]
  have hn := singleMeridian_nonpos _ hbound t
  calc
    _ = (singleAboveMeridianLoop (cutY (FourPuncturedPlaneFactors.leftIndex j)) t : Plane) := by
      ext k
      fin_cases k <;> simp [min_eq_left hn]
    _ = _ := (meridianLoop_single_val (FourPuncturedPlaneFactors.leftIndex j) t).symm

theorem rightPairInjection_meridian (j : Fin 2) :
    rightPairInjection (FourPuncturedPlanePair.pairMeridianClass 1 4 rightGap j) =
      meridianClass (FourPuncturedPlaneFactors.rightIndex j) := by
  rw [rightPairInjection_map, FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk
    (((FourPuncturedPlanePair.pairMeridianLoop 1 4 rightGap j).map rightPairAmbientMap.continuous).cast
      rightPairAmbient_basePoint.symm rightPairAmbient_basePoint.symm) =
    Path.Homotopic.Quotient.mk (meridianLoop (FourPuncturedPlaneFactors.rightIndex j))
  congr 1
  apply Path.ext
  funext t
  apply Subtype.ext
  change ![max ((FourPuncturedPlanePair.pairMeridianLoop 1 4 rightGap j t : Plane) 0) 0,
    (FourPuncturedPlanePair.pairMeridianLoop 1 4 rightGap j t : Plane) 1] = _
  rw [rightPairMeridianLoop_val]
  have hbound : 0 ≤ cutY (FourPuncturedPlaneFactors.rightIndex j) - meridianRadius := by
    fin_cases j <;> norm_num [cutY, FourPuncturedPlaneFactors.rightIndex, meridianRadius]
  have hn := singleMeridian_nonneg _ hbound t
  calc
    _ = (singleAboveMeridianLoop (cutY (FourPuncturedPlaneFactors.rightIndex j)) t : Plane) := by
      ext k
      fin_cases k <;> simp [max_eq_left hn]
    _ = _ := (meridianLoop_single_val (FourPuncturedPlaneFactors.rightIndex j) t).symm

/-- The actual four-punctured plane is the based-group coproduct of the two
actual two-punctured planes under their exact geometric maps. -/
theorem fourPairsUniversal (G : Type) [Group G]
    (fL : FundamentalGroup (FourPuncturedPlanePair.PairPlane (-3) (-1))
      (FourPuncturedPlanePair.pairBasePoint (-3) (-1)) →* G)
    (fR : FundamentalGroup (FourPuncturedPlanePair.PairPlane 1 4)
      (FourPuncturedPlanePair.pairBasePoint 1 4) →* G) :
    ∃! h : FundamentalGroup PuncturedPlane planeBasePoint →* G,
      h.comp leftPairInjection = fL ∧ h.comp rightPairInjection = fR := by
  obtain ⟨h, ⟨hL, hR⟩, hu⟩ := FourPuncturedPlaneFactors.twoPunctureFactorsUniversal G
    (fL.comp leftPairGroupEquiv.toMonoidHom) (fR.comp rightPairGroupEquiv.toMonoidHom)
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · apply MonoidHom.ext
    intro p
    have he := congrArg (fun f => f (leftPairGroupEquiv.symm p)) hL
    change h (FourPuncturedPlaneFactors.leftFactorInjection (leftPairGroupEquiv.symm p)) = fL p
    change h (FourPuncturedPlaneFactors.leftFactorInjection (leftPairGroupEquiv.symm p)) =
      fL (leftPairGroupEquiv (leftPairGroupEquiv.symm p)) at he
    simpa only [MulEquiv.apply_symm_apply] using he
  · apply MonoidHom.ext
    intro p
    have he := congrArg (fun f => f (rightPairGroupEquiv.symm p)) hR
    change h (FourPuncturedPlaneFactors.rightFactorInjection (rightPairGroupEquiv.symm p)) = fR p
    change h (FourPuncturedPlaneFactors.rightFactorInjection (rightPairGroupEquiv.symm p)) =
      fR (rightPairGroupEquiv (rightPairGroupEquiv.symm p)) at he
    simpa only [MulEquiv.apply_symm_apply] using he
  · intro k hk
    apply hu k
    constructor
    · apply MonoidHom.ext
      intro p
      have he := congrArg (fun f => f (leftPairGroupEquiv p)) hk.1
      change k (FourPuncturedPlaneFactors.leftFactorInjection p) = fL (leftPairGroupEquiv p)
      change k (FourPuncturedPlaneFactors.leftFactorInjection
        (leftPairGroupEquiv.symm (leftPairGroupEquiv p))) = fL (leftPairGroupEquiv p) at he
      simpa only [MulEquiv.symm_apply_apply] using he
    · apply MonoidHom.ext
      intro p
      have he := congrArg (fun f => f (rightPairGroupEquiv p)) hk.2
      change k (FourPuncturedPlaneFactors.rightFactorInjection p) = fR (rightPairGroupEquiv p)
      change k (FourPuncturedPlaneFactors.rightFactorInjection
        (rightPairGroupEquiv.symm (rightPairGroupEquiv p))) = fR (rightPairGroupEquiv p) at he
      simpa only [MulEquiv.symm_apply_apply] using he

/-- The four original named, radius-quarter, planar counterclockwise meridians
based at (0,1) have the actual generator universal property. -/
theorem fourMeridianUniversal (G : Type) [Group G] (g : Fin 4 → G) :
    ∃! h : FundamentalGroup PuncturedPlane planeBasePoint →* G,
      ∀ j, h (meridianClass j) = g j := by
  obtain ⟨fL, hL, uL⟩ := FourPuncturedPlanePair.pairMeridianUniversal (-3) (-1) leftGap G
    (g ∘ FourPuncturedPlaneFactors.leftIndex)
  obtain ⟨fR, hR, uR⟩ := FourPuncturedPlanePair.pairMeridianUniversal 1 4 rightGap G
    (g ∘ FourPuncturedPlaneFactors.rightIndex)
  obtain ⟨h, ⟨hleft, hright⟩, hu⟩ := fourPairsUniversal G fL fR
  have hl : ∀ j, h (meridianClass (FourPuncturedPlaneFactors.leftIndex j)) =
      g (FourPuncturedPlaneFactors.leftIndex j) := by
    intro j
    have he := congrArg (fun f => f (FourPuncturedPlanePair.pairMeridianClass (-3) (-1) leftGap j)) hleft
    change h (leftPairInjection (FourPuncturedPlanePair.pairMeridianClass (-3) (-1) leftGap j)) = fL _ at he
    rw [leftPairInjection_meridian, hL] at he
    exact he
  have hr : ∀ j, h (meridianClass (FourPuncturedPlaneFactors.rightIndex j)) =
      g (FourPuncturedPlaneFactors.rightIndex j) := by
    intro j
    have he := congrArg (fun f => f (FourPuncturedPlanePair.pairMeridianClass 1 4 rightGap j)) hright
    change h (rightPairInjection (FourPuncturedPlanePair.pairMeridianClass 1 4 rightGap j)) = fR _ at he
    rw [rightPairInjection_meridian, hR] at he
    exact he
  have hh : ∀ j, h (meridianClass j) = g j := by
    intro j
    fin_cases j
    · simpa [FourPuncturedPlaneFactors.rightIndex] using hr 0
    · simpa [FourPuncturedPlaneFactors.leftIndex] using hl 1
    · simpa [FourPuncturedPlaneFactors.leftIndex] using hl 0
    · simpa [FourPuncturedPlaneFactors.rightIndex] using hr 1
  refine ⟨h, hh, ?_⟩
  intro k hk
  apply hu k
  constructor
  · apply uL
    intro j
    change k (leftPairInjection (FourPuncturedPlanePair.pairMeridianClass (-3) (-1) leftGap j)) =
      g (FourPuncturedPlaneFactors.leftIndex j)
    rw [leftPairInjection_meridian]
    exact hk _
  · apply uR
    intro j
    change k (rightPairInjection (FourPuncturedPlanePair.pairMeridianClass 1 4 rightGap j)) =
      g (FourPuncturedPlaneFactors.rightIndex j)
    rw [rightPairInjection_meridian]
    exact hk _

/-- Actual fundamental group classification, after the actual topology and
original generator paths establish their universal property. -/
def puncturedPlanePi1EquivFree :
    FundamentalGroup PuncturedPlane planeBasePoint ≃* FreeGroup (Fin 4) :=
  FiniteGeneratorUniversal.equivOfUniversal (Fin 4) meridianClass fourMeridianUniversal

@[simp] theorem puncturedPlanePi1EquivFree_meridian (j : Fin 4) :
    puncturedPlanePi1EquivFree (meridianClass j) = FreeGroup.of j :=
  FiniteGeneratorUniversal.equivOfUniversal_generator (Fin 4) meridianClass fourMeridianUniversal j

theorem puncturedPlanePi1EquivFree_symm_apply (w : FreeGroup (Fin 4)) :
    puncturedPlanePi1EquivFree.symm w = FreeGroup.lift meridianClass w :=
  FiniteGeneratorUniversal.equivOfUniversal_symm_apply (Fin 4) meridianClass fourMeridianUniversal w

/-- The genuine generator property also holds in every target group universe. -/
theorem fourMeridianUniversalAnyUniverse (G : Type*) [Group G] (g : Fin 4 → G) :
    ∃! h : FundamentalGroup PuncturedPlane planeBasePoint →* G,
      ∀ j, h (meridianClass j) = g j :=
  FiniteGeneratorUniversal.universalAnyUniverse (Fin 4) meridianClass fourMeridianUniversal G g

/-- Actual spatial slab-overlap classification via the previously proved
product homeomorphism and actual cut-plane strong retraction. -/
def overlapPi1EquivFree (m : ℕ) :
    FundamentalGroup (Overlap m) (overlapBasePoint m) ≃* FreeGroup (Fin 4) :=
  (overlapGroupEquiv m).symm.trans puncturedPlanePi1EquivFree

/-- These classes are induced by the actual cut-plane inclusion; they are still
planar CCW classes, with no oriented-knot-meridian identification asserted. -/
def overlapPlanarMeridianClass (m : ℕ) (j : Fin 4) :
    FundamentalGroup (Overlap m) (overlapBasePoint m) :=
  overlapGroupEquiv m (meridianClass j)

@[simp] theorem overlapPi1EquivFree_planarMeridian (m : ℕ) (j : Fin 4) :
    overlapPi1EquivFree m (overlapPlanarMeridianClass m j) = FreeGroup.of j := by
  simp [overlapPi1EquivFree, overlapPlanarMeridianClass]

/-- The planar class in the spatial overlap is the actual inclusion-induced map. -/
theorem overlapPlanarMeridianClass_map (m : ℕ) (j : Fin 4) :
    overlapPlanarMeridianClass m j =
      FundamentalGroup.map (planeInclusion m) planeBasePoint (meridianClass j) :=
  overlapGroupEquiv_apply m (meridianClass j)

/-- A fully specified actual path in the spatial overlap. -/
def overlapPlanarMeridianLoop (m : ℕ) (j : Fin 4) :
    Path (overlapBasePoint m) (overlapBasePoint m) :=
  ((meridianLoop j).map (planeInclusion m).continuous).cast
    (planeInclusion_basePoint m).symm (planeInclusion_basePoint m).symm

theorem overlapPlanarMeridianClass_fromPath (m : ℕ) (j : Fin 4) :
    overlapPlanarMeridianClass m j = FundamentalGroup.fromPath ⟦overlapPlanarMeridianLoop m j⟧ := by
  rw [overlapPlanarMeridianClass_map]
  rfl

theorem overlapPi1EquivFree_symm_apply (m : ℕ) (w : FreeGroup (Fin 4)) :
    (overlapPi1EquivFree m).symm w = overlapGroupEquiv m (FreeGroup.lift meridianClass w) := by
  change overlapGroupEquiv m (puncturedPlanePi1EquivFree.symm w) = _
  rw [puncturedPlanePi1EquivFree_symm_apply]

/-- The actual spatial-overlap meridians also satisfy the unique-lift property
in any target-group universe. -/
theorem overlapFourMeridianUniversal (m : ℕ) (G : Type*) [Group G] (g : Fin 4 → G) :
    ∃! h : FundamentalGroup (Overlap m) (overlapBasePoint m) →* G,
      ∀ j, h (overlapPlanarMeridianClass m j) = g j := by
  obtain ⟨f, hf, uf⟩ := fourMeridianUniversalAnyUniverse G g
  let h := f.comp (overlapGroupEquiv m).symm.toMonoidHom
  have hh : ∀ j, h (overlapPlanarMeridianClass m j) = g j := by
    intro j
    change f ((overlapGroupEquiv m).symm (overlapGroupEquiv m (meridianClass j))) = g j
    simpa only [MulEquiv.symm_apply_apply] using hf j
  refine ⟨h, hh, ?_⟩
  intro k hk
  have he : k.comp (overlapGroupEquiv m).toMonoidHom = f := by
    apply uf
    intro j
    exact hk j
  apply MonoidHom.ext
  intro p
  have hp := congrArg (fun q => q ((overlapGroupEquiv m).symm p)) he
  change k (overlapGroupEquiv m ((overlapGroupEquiv m).symm p)) =
    f ((overlapGroupEquiv m).symm p) at hp
  change k p = f ((overlapGroupEquiv m).symm p)
  simpa only [MulEquiv.apply_symm_apply] using hp
end KnotHolonomy.Topology.FourPuncturedPlaneFree