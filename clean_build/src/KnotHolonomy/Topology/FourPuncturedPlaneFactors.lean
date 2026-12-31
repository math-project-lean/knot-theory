import KnotHolonomy.Topology.FourPuncturedPlaneSplit

/-! Actual two-puncture-plane identifications for the first van Kampen factors.
The maps are geometric inclusions and horizontal clamps with proved homotopies.
No factor rank or free-group presentation is an input. -/

noncomputable section
open Set Function
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Topology.FourPuncturedPlaneFactors

open KnotHolonomy.Family.DoubleTwistComplementCover
open KnotHolonomy.Family.DoubleTwistOverlapRetraction
open FourPuncturedPlane FourPuncturedPlaneSplit

def leftIndex : Fin 2 → Fin 4 := ![2, 1]
def rightIndex : Fin 2 → Fin 4 := ![0, 3]
def leftPuncture (j : Fin 2) : Plane := puncture (leftIndex j)
def rightPuncture (j : Fin 2) : Plane := puncture (rightIndex j)

abbrev LeftPlane := ↥((range leftPuncture)ᶜ)
abbrev RightPlane := ↥((range rightPuncture)ᶜ)

/-- The actual left-region inclusion forgets the two excluded right punctures. -/
def leftForget (p : LeftRegion) : LeftPlane := ⟨p.val.val, by
  rintro ⟨j, hj⟩
  exact p.val.property ⟨leftIndex j, hj⟩⟩

def rightForget (p : RightRegion) : RightPlane := ⟨p.val.val, by
  rintro ⟨j, hj⟩
  exact p.val.property ⟨rightIndex j, hj⟩⟩

def leftForgetMap : C(LeftRegion, LeftPlane) :=
  ⟨leftForget, Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _⟩

def rightForgetMap : C(RightRegion, RightPlane) :=
  ⟨rightForget, Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _⟩

private theorem left_nonpositive_avoids_all (p : LeftPlane) (hp : p.val 0 ≤ 0) :
    p.val ∉ range puncture := by
  rintro ⟨j, hj⟩
  have hx := congrFun hj 0
  fin_cases j
  · norm_num [puncture, cutY] at hx
    linarith
  · exact p.property ⟨1, by simpa [leftPuncture, leftIndex] using hj⟩
  · exact p.property ⟨0, by simpa [leftPuncture, leftIndex] using hj⟩
  · norm_num [puncture, cutY] at hx
    linarith

private theorem right_nonnegative_avoids_all (p : RightPlane) (hp : 0 ≤ p.val 0) :
    p.val ∉ range puncture := by
  rintro ⟨j, hj⟩
  have hx := congrFun hj 0
  fin_cases j
  · exact p.property ⟨0, by simpa [rightPuncture, rightIndex] using hj⟩
  · norm_num [puncture, cutY] at hx
    linarith
  · norm_num [puncture, cutY] at hx
    linarith
  · exact p.property ⟨1, by simpa [rightPuncture, rightIndex] using hj⟩

/-- The entire actual left two-puncture plane clamps into the left open factor. -/
def leftFactorClamp (p : LeftPlane) : LeftRegion :=
  ⟨⟨![min (p.val 0) 0, p.val 1], by
    by_cases hp : p.val 0 ≤ 0
    · have he : ![min (p.val 0) 0, p.val 1] = p.val := by
        ext a
        fin_cases a <;> simp [min_eq_left hp]
      rw [he]
      exact left_nonpositive_avoids_all p hp
    · simpa [min_eq_right (le_of_not_ge hp)] using
        strip_avoids (![0, p.val 1] : Plane) (by norm_num [strip])⟩, by
    change min (p.val 0) 0 < (1 / 2 : ℝ)
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩

def rightFactorClamp (p : RightPlane) : RightRegion :=
  ⟨⟨![max (p.val 0) 0, p.val 1], by
    by_cases hp : 0 ≤ p.val 0
    · have he : ![max (p.val 0) 0, p.val 1] = p.val := by
        ext a
        fin_cases a <;> simp [max_eq_left hp]
      rw [he]
      exact right_nonnegative_avoids_all p hp
    · simpa [max_eq_right (le_of_not_ge hp)] using
        strip_avoids (![0, p.val 1] : Plane) (by norm_num [strip])⟩, by
    change -(1 / 2 : ℝ) < max (p.val 0) 0
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)⟩

theorem leftFactorClamp_continuous : Continuous leftFactorClamp := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  fin_cases a
  · change Continuous (fun p : LeftPlane => min (p.val 0) 0)
    exact ((continuous_apply 0).comp continuous_subtype_val).min continuous_const
  · change Continuous (fun p : LeftPlane => p.val 1)
    exact (continuous_apply 1).comp continuous_subtype_val

theorem rightFactorClamp_continuous : Continuous rightFactorClamp := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  fin_cases a
  · change Continuous (fun p : RightPlane => max (p.val 0) 0)
    exact ((continuous_apply 0).comp continuous_subtype_val).max continuous_const
  · change Continuous (fun p : RightPlane => p.val 1)
    exact (continuous_apply 1).comp continuous_subtype_val

def leftFactorClampMap : C(LeftPlane, LeftRegion) :=
  ⟨leftFactorClamp, leftFactorClamp_continuous⟩
def rightFactorClampMap : C(RightPlane, RightRegion) :=
  ⟨rightFactorClamp, rightFactorClamp_continuous⟩

/-- On the actual two-puncture plane, the whole clamp homotopy avoids its punctures. -/
def leftPlaneDeformation (tp : unitInterval × LeftPlane) : LeftPlane :=
  ⟨![(1 - (tp.1 : ℝ)) * tp.2.val 0 + (tp.1 : ℝ) * min (tp.2.val 0) 0,
    tp.2.val 1], by
    by_cases hp : tp.2.val 0 ≤ 0
    · have he : ![(1 - (tp.1 : ℝ)) * tp.2.val 0 +
          (tp.1 : ℝ) * min (tp.2.val 0) 0, tp.2.val 1] = tp.2.val := by
        ext a
        fin_cases a
        · simp [min_eq_left hp]
          ring
        · simp
      rw [he]
      exact tp.2.property
    · rintro ⟨j, hj⟩
      have hx := congrFun hj 0
      have hm : min (tp.2.val 0) 0 = 0 := min_eq_right (le_of_not_ge hp)
      have hlo : 0 ≤ (1 - (tp.1 : ℝ)) * tp.2.val 0 :=
        mul_nonneg (sub_nonneg.mpr tp.1.property.2) (le_of_not_ge hp)
      fin_cases j <;> norm_num [leftPuncture, leftIndex, puncture, cutY, hm] at hx <;>
        linarith⟩

def rightPlaneDeformation (tp : unitInterval × RightPlane) : RightPlane :=
  ⟨![(1 - (tp.1 : ℝ)) * tp.2.val 0 + (tp.1 : ℝ) * max (tp.2.val 0) 0,
    tp.2.val 1], by
    by_cases hp : 0 ≤ tp.2.val 0
    · have he : ![(1 - (tp.1 : ℝ)) * tp.2.val 0 +
          (tp.1 : ℝ) * max (tp.2.val 0) 0, tp.2.val 1] = tp.2.val := by
        ext a
        fin_cases a
        · simp [max_eq_left hp]
          ring
        · simp
      rw [he]
      exact tp.2.property
    · rintro ⟨j, hj⟩
      have hx := congrFun hj 0
      have hm : max (tp.2.val 0) 0 = 0 := max_eq_right (le_of_not_ge hp)
      have hhi : (1 - (tp.1 : ℝ)) * tp.2.val 0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr tp.1.property.2) (le_of_not_ge hp)
      fin_cases j <;> norm_num [rightPuncture, rightIndex, puncture, cutY, hm] at hx <;>
        linarith⟩

def leftPlaneDeformationHomotopy :
    (ContinuousMap.id LeftPlane).Homotopy (leftForgetMap.comp leftFactorClampMap) where
  toFun := leftPlaneDeformation
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    fin_cases a
    · change Continuous (fun tp : unitInterval × LeftPlane =>
        (1 - (tp.1 : ℝ)) * tp.2.val 0 + (tp.1 : ℝ) * min (tp.2.val 0) 0)
      have ht : Continuous (fun tp : unitInterval × LeftPlane => (tp.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun tp : unitInterval × LeftPlane => tp.2.val 0) :=
        (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub ht).mul hx).add (ht.mul (hx.min continuous_const))
    · change Continuous (fun tp : unitInterval × LeftPlane => tp.2.val 1)
      exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
  map_zero_left p := by
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [leftPlaneDeformation]
  map_one_left p := by
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [leftPlaneDeformation, leftForgetMap, leftForget,
      leftFactorClampMap, leftFactorClamp]

def rightPlaneDeformationHomotopy :
    (ContinuousMap.id RightPlane).Homotopy (rightForgetMap.comp rightFactorClampMap) where
  toFun := rightPlaneDeformation
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    fin_cases a
    · change Continuous (fun tp : unitInterval × RightPlane =>
        (1 - (tp.1 : ℝ)) * tp.2.val 0 + (tp.1 : ℝ) * max (tp.2.val 0) 0)
      have ht : Continuous (fun tp : unitInterval × RightPlane => (tp.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun tp : unitInterval × RightPlane => tp.2.val 0) :=
        (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub ht).mul hx).add (ht.mul (hx.max continuous_const))
    · change Continuous (fun tp : unitInterval × RightPlane => tp.2.val 1)
      exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
  map_zero_left p := by
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [rightPlaneDeformation]
  map_one_left p := by
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [rightPlaneDeformation, rightForgetMap, rightForget,
      rightFactorClampMap, rightFactorClamp]

/-- The first left factor is genuinely the full two-punctured plane up to homotopy. -/
def leftFactorHomotopyEquiv : ContinuousMap.HomotopyEquiv LeftRegion LeftPlane where
  toFun := leftForgetMap
  invFun := leftFactorClampMap
  left_inv := ⟨leftDeformationHomotopy.symm⟩
  right_inv := ⟨leftPlaneDeformationHomotopy.symm⟩

def rightFactorHomotopyEquiv : ContinuousMap.HomotopyEquiv RightRegion RightPlane where
  toFun := rightForgetMap
  invFun := rightFactorClampMap
  left_inv := ⟨rightDeformationHomotopy.symm⟩
  right_inv := ⟨rightPlaneDeformationHomotopy.symm⟩

def leftBasePoint : LeftPlane :=
  leftForget ⟨planeBasePoint, basePoint_mem_middle.1⟩
def rightBasePoint : RightPlane :=
  rightForget ⟨planeBasePoint, basePoint_mem_middle.2⟩

/-- The actual based groups are equivalent via the actual factor inclusion. -/
def leftFactorGroupEquiv :
    FundamentalGroup LeftRegion (⟨planeBasePoint, basePoint_mem_middle.1⟩ : LeftRegion) ≃*
      FundamentalGroup LeftPlane leftBasePoint :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv leftFactorHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk (⟨planeBasePoint, basePoint_mem_middle.1⟩ : LeftRegion))

def rightFactorGroupEquiv :
    FundamentalGroup RightRegion (⟨planeBasePoint, basePoint_mem_middle.2⟩ : RightRegion) ≃*
      FundamentalGroup RightPlane rightBasePoint :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv rightFactorHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk (⟨planeBasePoint, basePoint_mem_middle.2⟩ : RightRegion))

theorem leftFactorGroupEquiv_apply (p :
    FundamentalGroup LeftRegion (⟨planeBasePoint, basePoint_mem_middle.1⟩ : LeftRegion)) :
    leftFactorGroupEquiv p = FundamentalGroup.map leftForgetMap
      (⟨planeBasePoint, basePoint_mem_middle.1⟩ : LeftRegion) p := rfl

theorem rightFactorGroupEquiv_apply (p :
    FundamentalGroup RightRegion (⟨planeBasePoint, basePoint_mem_middle.2⟩ : RightRegion)) :
    rightFactorGroupEquiv p = FundamentalGroup.map rightForgetMap
      (⟨planeBasePoint, basePoint_mem_middle.2⟩ : RightRegion) p := rfl


/-- The left two-puncture based group enters the actual plane via the proved
factor equivalence and the actual open-subset inclusion. -/
def leftFactorInjection : FundamentalGroup LeftPlane leftBasePoint →*
    FundamentalGroup PuncturedPlane planeBasePoint :=
  (FundamentalGroup.map (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.leftRegion)
    (⟨planeBasePoint, basePoint_mem_middle.1⟩ : LeftRegion)).comp
    leftFactorGroupEquiv.symm.toMonoidHom

def rightFactorInjection : FundamentalGroup RightPlane rightBasePoint →*
    FundamentalGroup PuncturedPlane planeBasePoint :=
  (FundamentalGroup.map (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.rightRegion)
    (⟨planeBasePoint, basePoint_mem_middle.2⟩ : RightRegion)).comp
    rightFactorGroupEquiv.symm.toMonoidHom

/-- The actual four-punctured plane group is the coproduct of the two actual
full two-puncture-plane groups, via maps obtained from proved geometry.
This does not yet identify either two-puncture factor with a free group. -/
theorem twoPunctureFactorsUniversal (G : Type) [Group G]
    (fL : FundamentalGroup LeftPlane leftBasePoint →* G)
    (fR : FundamentalGroup RightPlane rightBasePoint →* G) :
    ∃! h : FundamentalGroup PuncturedPlane planeBasePoint →* G,
      h.comp leftFactorInjection = fL ∧ h.comp rightFactorInjection = fR := by
  let iL := FundamentalGroup.map
    (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.leftRegion)
    (⟨planeBasePoint, basePoint_mem_middle.1⟩ : LeftRegion)
  let iR := FundamentalGroup.map
    (BasedVanKampen.ambientMap FourPuncturedPlaneSplit.rightRegion)
    (⟨planeBasePoint, basePoint_mem_middle.2⟩ : RightRegion)
  obtain ⟨h, ⟨hL, hR⟩, hu⟩ := firstCutUniversal G
    (fL.comp leftFactorGroupEquiv.toMonoidHom)
    (fR.comp rightFactorGroupEquiv.toMonoidHom)
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · apply MonoidHom.ext
    intro p
    have he := congrArg (fun f => f (leftFactorGroupEquiv.symm p)) hL
    change h (iL (leftFactorGroupEquiv.symm p)) = fL p
    change h (iL (leftFactorGroupEquiv.symm p)) =
      fL (leftFactorGroupEquiv (leftFactorGroupEquiv.symm p)) at he
    simpa only [MulEquiv.apply_symm_apply] using he
  · apply MonoidHom.ext
    intro p
    have he := congrArg (fun f => f (rightFactorGroupEquiv.symm p)) hR
    change h (iR (rightFactorGroupEquiv.symm p)) = fR p
    change h (iR (rightFactorGroupEquiv.symm p)) =
      fR (rightFactorGroupEquiv (rightFactorGroupEquiv.symm p)) at he
    simpa only [MulEquiv.apply_symm_apply] using he
  · intro k hk
    apply hu k
    constructor
    · apply MonoidHom.ext
      intro p
      have he := congrArg (fun f => f (leftFactorGroupEquiv p)) hk.1
      change k (iL p) = fL (leftFactorGroupEquiv p)
      change k (iL (leftFactorGroupEquiv.symm (leftFactorGroupEquiv p))) =
        fL (leftFactorGroupEquiv p) at he
      simpa only [MulEquiv.symm_apply_apply] using he
    · apply MonoidHom.ext
      intro p
      have he := congrArg (fun f => f (rightFactorGroupEquiv p)) hk.2
      change k (iR p) = fR (rightFactorGroupEquiv p)
      change k (iR (rightFactorGroupEquiv.symm (rightFactorGroupEquiv p))) =
        fR (rightFactorGroupEquiv p) at he
      simpa only [MulEquiv.symm_apply_apply] using he


/-- Each genuinely identified factor embeds in the actual ambient based group. -/
theorem leftFactorInjection_injective : Injective leftFactorInjection := by
  obtain ⟨h, ⟨hL, _⟩, _⟩ := twoPunctureFactorsUniversal
    (FundamentalGroup LeftPlane leftBasePoint) (MonoidHom.id _) 1
  have hs : Function.LeftInverse h leftFactorInjection := by
    intro p
    exact congrArg (fun f => f p) hL
  exact hs.injective

theorem rightFactorInjection_injective : Injective rightFactorInjection := by
  obtain ⟨h, ⟨_, hR⟩, _⟩ := twoPunctureFactorsUniversal
    (FundamentalGroup RightPlane rightBasePoint) 1 (MonoidHom.id _)
  have hs : Function.LeftInverse h rightFactorInjection := by
    intro p
    exact congrArg (fun f => f p) hR
  exact hs.injective

end KnotHolonomy.Topology.FourPuncturedPlaneFactors



