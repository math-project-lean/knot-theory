import KnotHolonomy.Family.DoubleTwistSharpCapPi1

/-! Actual annular cut homeomorphisms. The full frozen K/L cutoff angles remain
literal; no boundary words or conjugators are supplied or classified here. -/
noncomputable section
open Set Function
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace KnotHolonomy.Family.DoubleTwistCutBoundaryAction
open SmoothTwistBox DoubleTwistComplementCover DoubleTwistOverlapRetraction
open DoubleTwistOriginalUntwist DoubleTwistCapCornerStraightening
open KnotHolonomy.Topology.FourPuncturedPlane
open KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps
open TwistCancellationMotion (radiusSquared rotate)

/-- Explicit negative K annular angle, at exactly the frozen radial cutoff. -/
def kBoundaryInverse (m : ℕ) (p : Plane) : Plane :=
  let θ := -fullTurn m * kRadialCutoff (p 0 ^ 2 + p 1 ^ 2)
  ![p 0 * Real.cos θ - p 1 * Real.sin θ, p 0 * Real.sin θ + p 1 * Real.cos θ]

/-- Explicit positive L inverse angle around the frozen center(-2,0). -/
def lBoundaryInverse (m : ℕ) (p : Plane) : Plane :=
  let θ := fullTurn m * lRadialCutoff ((p 0 + 2) ^ 2 + p 1 ^ 2)
  ![(p 0 + 2) * Real.cos θ - p 1 * Real.sin θ - 2,
    (p 0 + 2) * Real.sin θ + p 1 * Real.cos θ]

private def cutProjection (p : Space) : Plane := ![p 1, p 2]
private theorem cutProjection_continuous : Continuous cutProjection := by
  unfold cutProjection
  fun_prop
private theorem cutSpace_continuous (m : ℕ) : Continuous (cutSpace m) := by
  unfold cutSpace
  fun_prop
private theorem cutProjection_cutSpace (m : ℕ) (p : Plane) : cutProjection (cutSpace m p) = p := by
  ext i
  fin_cases i <;> rfl
private theorem cutSpace_injective (m : ℕ) : Injective (cutSpace m) := by
  intro p q h
  simpa only [cutProjection_cutSpace] using congrArg cutProjection h

theorem kInverse_cut_formula (m : ℕ) (p : Plane) :
    kInverse m (cutSpace m p) = cutSpace m (kBoundaryInverse m p) := by
  ext j
  fin_cases j <;> simp [kInverse, fiberInverse, kAngleMap, cutSpace, radiusSquared,
    rotate, kBoundaryInverse, fullPhase_k_cut]

theorem lInverse_cut_formula (m : ℕ) (p : Plane) :
    lInverse m (cutSpace m p) = cutSpace m (lBoundaryInverse m p) := by
  ext j
  fin_cases j <;> simp [lInverse, fiberInverse, lAngleMap, lAxisShift, cutSpace,
    radiusSquared, rotate, lBoundaryInverse, fullPhase_l_cut]

theorem kBoundary_inverse (m : ℕ) (p : Plane) : kBoundaryInverse m (kBoundary m p) = p := by
  apply cutSpace_injective m
  rw [← kInverse_cut_formula, ← kForward_cut_formula, kInverse_forward]

theorem kBoundary_forward (m : ℕ) (p : Plane) : kBoundary m (kBoundaryInverse m p) = p := by
  apply cutSpace_injective m
  rw [← kForward_cut_formula, ← kInverse_cut_formula, kForward_inverse]

theorem lBoundary_inverse (m : ℕ) (p : Plane) : lBoundaryInverse m (lBoundary m p) = p := by
  apply cutSpace_injective m
  rw [← lInverse_cut_formula, ← lForward_cut_formula, lInverse_forward]

theorem lBoundary_forward (m : ℕ) (p : Plane) : lBoundary m (lBoundaryInverse m p) = p := by
  apply cutSpace_injective m
  rw [← lForward_cut_formula, ← lInverse_cut_formula, lForward_inverse]

private theorem projected_cut_map_continuous (m : ℕ) (e : Space ≃ₜ Space)
    (f : Plane → Plane) (hf : ∀ p, e (cutSpace m p) = cutSpace m (f p)) : Continuous f := by
  have he : f = cutProjection ∘ e ∘ cutSpace m := by
    funext p
    rw [Function.comp_apply, Function.comp_apply, hf, cutProjection_cutSpace]
  rw [he]
  exact cutProjection_continuous.comp (e.continuous.comp (cutSpace_continuous m))

def kRawPlaneUntwist (m : ℕ) : Plane ≃ₜ Plane where
  toFun := kBoundary m
  invFun := kBoundaryInverse m
  left_inv := kBoundary_inverse m
  right_inv := kBoundary_forward m
  continuous_toFun := projected_cut_map_continuous m (kUntwist m) _ (kForward_cut_formula m)
  continuous_invFun := projected_cut_map_continuous m (kUntwist m).symm _ (kInverse_cut_formula m)

def lRawPlaneUntwist (m : ℕ) : Plane ≃ₜ Plane where
  toFun := lBoundary m
  invFun := lBoundaryInverse m
  left_inv := lBoundary_inverse m
  right_inv := lBoundary_forward m
  continuous_toFun := projected_cut_map_continuous m (lUntwist m) _ (lForward_cut_formula m)
  continuous_invFun := projected_cut_map_continuous m (lUntwist m).symm _ (lInverse_cut_formula m)

/-- All four literal deleted points are fixed by the actual radial cut rotation. -/
theorem kBoundary_puncture (m : ℕ) (j : Fin 4) : kBoundary m (puncture j) = puncture j := by
  apply cutSpace_injective m
  rw [← kForward_cut_formula]
  exact kForward_cutPoint m j

theorem lBoundary_puncture (m : ℕ) (j : Fin 4) : lBoundary m (puncture j) = puncture j := by
  apply cutSpace_injective m
  rw [← lForward_cut_formula]
  exact lForward_cutPoint m j

private theorem fixed_punctures_avoids_iff (e : Plane ≃ₜ Plane)
    (he : ∀ j, e (puncture j) = puncture j) (p : Plane) :
    p ∉ range puncture ↔ e p ∉ range puncture := by
  constructor
  · intro hp hbad
    obtain ⟨j, hj⟩ := hbad
    apply hp
    refine ⟨j, e.injective ?_⟩
    exact (he j).trans hj
  · intro hp hbad
    obtain ⟨j, rfl⟩ := hbad
    apply hp
    exact ⟨j, (he j).symm⟩

theorem kBoundary_avoids_iff (m : ℕ) (p : Plane) :
    p ∉ range puncture ↔ kBoundary m p ∉ range puncture :=
  fixed_punctures_avoids_iff (kRawPlaneUntwist m) (kBoundary_puncture m) p

theorem lBoundary_avoids_iff (m : ℕ) (p : Plane) :
    p ∉ range puncture ↔ lBoundary m p ∉ range puncture :=
  fixed_punctures_avoids_iff (lRawPlaneUntwist m) (lBoundary_puncture m) p

/-- The actual punctured-plane K homeomorphism retains its genuine support annulus. -/
def kPlaneUntwist (m : ℕ) : PuncturedPlane ≃ₜ PuncturedPlane :=
  (kRawPlaneUntwist m).subtype (kBoundary_avoids_iff m)

def lPlaneUntwist (m : ℕ) : PuncturedPlane ≃ₜ PuncturedPlane :=
  (lRawPlaneUntwist m).subtype (lBoundary_avoids_iff m)

@[simp] theorem kPlaneUntwist_val (m : ℕ) (p : PuncturedPlane) :
    (kPlaneUntwist m p).val = kBoundary m p.val := rfl
@[simp] theorem lPlaneUntwist_val (m : ℕ) (p : PuncturedPlane) :
    (lPlaneUntwist m p).val = lBoundary m p.val := rfl
@[simp] theorem kPlaneUntwist_symm_val (m : ℕ) (p : PuncturedPlane) :
    ((kPlaneUntwist m).symm p).val = kBoundaryInverse m p.val := rfl
@[simp] theorem lPlaneUntwist_symm_val (m : ℕ) (p : PuncturedPlane) :
    ((lPlaneUntwist m).symm p).val = lBoundaryInverse m p.val := rfl

@[simp] theorem kPlaneUntwist_basePoint (m : ℕ) : kPlaneUntwist m planeBasePoint = planeBasePoint := by
  apply Subtype.ext
  apply cutSpace_injective m
  rw [kPlaneUntwist_val, ← kForward_cut_formula]
  exact kForward_cutBaseSpace m

@[simp] theorem lPlaneUntwist_basePoint (m : ℕ) : lPlaneUntwist m planeBasePoint = planeBasePoint := by
  apply Subtype.ext
  apply cutSpace_injective m
  rw [lPlaneUntwist_val, ← lForward_cut_formula]
  exact lForward_cutBaseSpace m

/-- Fixed K inner loops are the exact original radius-quarter circles AND frozen access. -/
theorem kPlaneUntwist_meridianLoop (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 1) (t : unitInterval) :
    kPlaneUntwist m (meridianLoop j t) = meridianLoop j t := by
  apply Subtype.ext
  apply cutSpace_injective m
  rw [kPlaneUntwist_val, ← kForward_cut_formula]
  exact kForward_cutMeridianLoop m j hj t

theorem lPlaneUntwist_meridianLoop (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 3) (t : unitInterval) :
    lPlaneUntwist m (meridianLoop j t) = meridianLoop j t := by
  apply Subtype.ext
  apply cutSpace_injective m
  rw [lPlaneUntwist_val, ← lForward_cut_formula]
  exact lForward_cutMeridianLoop m j hj t

abbrev PlaneGroup := FundamentalGroup PuncturedPlane planeBasePoint

private def basedHomeomorphGroupEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (b : X) (c : Y) (hb : e b = c) : FundamentalGroup X b ≃* FundamentalGroup Y c := by
  let f : C(X, Y) := e
  let k : C(Y, X) := e.symm
  have hk : k c = b := by
    change e.symm c = b
    rw [← hb, Homeomorph.symm_apply_apply]
  refine basedGroupEquiv b c f hb k hk ?_ ?_ ?_ ?_
  · exact { toFun := fun tp => tp.2, continuous_toFun := continuous_snd,
            map_zero_left := fun p => (e.symm_apply_apply p).symm, map_one_left := fun _ => rfl }
  · exact { toFun := fun tp => tp.2, continuous_toFun := continuous_snd,
            map_zero_left := fun p => (e.apply_symm_apply p).symm, map_one_left := fun _ => rfl }
  · intro t; rfl
  · intro t; rfl

def kPlaneGroupEquiv (m : ℕ) : PlaneGroup ≃* PlaneGroup :=
  basedHomeomorphGroupEquiv (kPlaneUntwist m) planeBasePoint planeBasePoint (kPlaneUntwist_basePoint m)
def lPlaneGroupEquiv (m : ℕ) : PlaneGroup ≃* PlaneGroup :=
  basedHomeomorphGroupEquiv (lPlaneUntwist m) planeBasePoint planeBasePoint (lPlaneUntwist_basePoint m)

theorem kPlaneGroupEquiv_apply (m : ℕ) (p : PlaneGroup) :
    kPlaneGroupEquiv m p = FundamentalGroup.mapOfEq (kPlaneUntwist m : C(_, _)) (kPlaneUntwist_basePoint m) p := rfl
theorem lPlaneGroupEquiv_apply (m : ℕ) (p : PlaneGroup) :
    lPlaneGroupEquiv m p = FundamentalGroup.mapOfEq (lPlaneUntwist m : C(_, _)) (lPlaneUntwist_basePoint m) p := rfl

theorem kPlaneGroupEquiv_meridianClass (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 1) :
    kPlaneGroupEquiv m (meridianClass j) = meridianClass j := by
  rw [kPlaneGroupEquiv_apply, FundamentalGroup.mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk (meridianLoop j)).map (kPlaneUntwist m : C(_, _))).cast _ _ =
    Path.Homotopic.Quotient.mk (meridianLoop j)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact kPlaneUntwist_meridianLoop m j hj t

theorem lPlaneGroupEquiv_meridianClass (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 3) :
    lPlaneGroupEquiv m (meridianClass j) = meridianClass j := by
  rw [lPlaneGroupEquiv_apply, FundamentalGroup.mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk (meridianLoop j)).map (lPlaneUntwist m : C(_, _))).cast _ _ =
    Path.Homotopic.Quotient.mk (meridianLoop j)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact lPlaneUntwist_meridianLoop m j hj t

/-- Frozen straight sharp cut map, with its actual frozen sharp basepoint. -/
def straightLeftCutMap (m : ℕ) : C(PuncturedPlane, LeftSharpFactor m) := DoubleTwistSharpCapPi1.cutMap m 0
def straightRightCutMap (m : ℕ) : C(PuncturedPlane, RightSharpFactor m) := DoubleTwistSharpCapPi1.cutMap m 1

theorem straightLeftCutMap_basePoint (m : ℕ) : straightLeftCutMap m planeBasePoint = leftSharpBasePoint m :=
  (DoubleTwistSharpCapPi1.cutMap_base m 0).trans (DoubleTwistSharpCapOpenCover.basePoint_left m)
theorem straightRightCutMap_basePoint (m : ℕ) : straightRightCutMap m planeBasePoint = rightSharpBasePoint m :=
  (DoubleTwistSharpCapPi1.cutMap_base m 1).trans (DoubleTwistSharpCapOpenCover.basePoint_right m)

/-- Actual original-to-sharp cut includes the genuine K annular rotation. -/
theorem leftSharpCutMap_eq_annular (m : ℕ) :
    leftSharpCutMap m = (straightLeftCutMap m).comp (kPlaneUntwist m : C(_, _)) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  apply Subtype.ext
  rw [leftSharpCutMap_coordinates]
  rfl

theorem rightSharpCutMap_eq_annular (m : ℕ) :
    rightSharpCutMap m = (straightRightCutMap m).comp (lPlaneUntwist m : C(_, _)) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  apply Subtype.ext
  rw [rightSharpCutMap_coordinates]
  rfl

def straightLeftCutHom (m : ℕ) : PlaneGroup →* FundamentalGroup (LeftSharpFactor m) (leftSharpBasePoint m) :=
  FundamentalGroup.mapOfEq (straightLeftCutMap m) (straightLeftCutMap_basePoint m)
def straightRightCutHom (m : ℕ) : PlaneGroup →* FundamentalGroup (RightSharpFactor m) (rightSharpBasePoint m) :=
  FundamentalGroup.mapOfEq (straightRightCutMap m) (straightRightCutMap_basePoint m)

theorem leftSharpCutHom_eq_annular (m : ℕ) :
    FundamentalGroup.mapOfEq (leftSharpCutMap m) (leftSharpCutMap_basePoint m) =
      (straightLeftCutHom m).comp (kPlaneGroupEquiv m).toMonoidHom := by
  have h := mapOfEq_comp planeBasePoint planeBasePoint (kPlaneUntwist m : C(_, _))
    (kPlaneUntwist_basePoint m) (leftSharpBasePoint m) (straightLeftCutMap m) (straightLeftCutMap_basePoint m)
  apply MonoidHom.ext
  intro q
  change FundamentalGroup.mapOfEq (leftSharpCutMap m) (leftSharpCutMap_basePoint m) q =
    straightLeftCutHom m (kPlaneGroupEquiv m q)
  rw [kPlaneGroupEquiv_apply]
  simpa only [← leftSharpCutMap_eq_annular, straightLeftCutHom, MonoidHom.comp_apply] using DFunLike.congr_fun h q

theorem rightSharpCutHom_eq_annular (m : ℕ) :
    FundamentalGroup.mapOfEq (rightSharpCutMap m) (rightSharpCutMap_basePoint m) =
      (straightRightCutHom m).comp (lPlaneGroupEquiv m).toMonoidHom := by
  have h := mapOfEq_comp planeBasePoint planeBasePoint (lPlaneUntwist m : C(_, _))
    (lPlaneUntwist_basePoint m) (rightSharpBasePoint m) (straightRightCutMap m) (straightRightCutMap_basePoint m)
  apply MonoidHom.ext
  intro q
  change FundamentalGroup.mapOfEq (rightSharpCutMap m) (rightSharpCutMap_basePoint m) q =
    straightRightCutHom m (lPlaneGroupEquiv m q)
  rw [lPlaneGroupEquiv_apply]
  simpa only [← rightSharpCutMap_eq_annular, straightRightCutHom, MonoidHom.comp_apply] using DFunLike.congr_fun h q

/-- Genuine original cut inclusion, actual factor homeomorphism, and actual annular action compose. -/
theorem originalLeftCutHom_naturality (m : ℕ) :
    (leftSharpGroupEquiv m).toMonoidHom.comp
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint m)) =
      (straightLeftCutHom m).comp (kPlaneGroupEquiv m).toMonoidHom :=
  (leftSharpBasedCutMap_naturality m).trans (leftSharpCutHom_eq_annular m)

theorem originalRightCutHom_naturality (m : ℕ) :
    (rightSharpGroupEquiv m).toMonoidHom.comp
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint m)) =
      (straightRightCutHom m).comp (lPlaneGroupEquiv m).toMonoidHom :=
  (rightSharpBasedCutMap_naturality m).trans (rightSharpCutHom_eq_annular m)


/-- Actual K centered squared radius is preserved, even on its genuine support annulus. -/
theorem kBoundary_radiusSquared (m : ℕ) (p : Plane) :
    (kBoundary m p 0) ^ 2 + (kBoundary m p 1) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  have h := kForward_radius m (cutSpace m p)
  rw [kForward_cut_formula] at h
  simpa [radiusSquared, cutSpace] using h

/-- Actual L centered squared radius is preserved around the literal center(-2,0). -/
theorem lBoundary_radiusSquared (m : ℕ) (p : Plane) :
    (lBoundary m p 0 + 2) ^ 2 + (lBoundary m p 1) ^ 2 = (p 0 + 2) ^ 2 + p 1 ^ 2 := by
  have h := lForward_radius m (cutSpace m p)
  rw [lForward_cut_formula] at h
  simpa [radiusSquared, lAxisShift, cutSpace] using h

/-- Inner K radius2 is fixed by the proved integer phase, not by an annulus simplification. -/
theorem kBoundary_inner_fixed (m : ℕ) (p : Plane) (hr : p 0 ^ 2 + p 1 ^ 2 ≤ 4) : kBoundary m p = p := by
  apply cutSpace_injective m
  rw [← kForward_cut_formula]
  exact kForward_cut_inner_fixed m _ rfl (by simpa [radiusSquared, cutSpace] using hr)

/-- Outside K radius5/2 the actual cutoff vanishes. -/
theorem kBoundary_outer_fixed (m : ℕ) (p : Plane) (hr : 25 / 4 ≤ p 0 ^ 2 + p 1 ^ 2) : kBoundary m p = p := by
  apply cutSpace_injective m
  rw [← kForward_cut_formula]
  exact kForward_outer_fixed m _ (by simpa [radiusSquared, cutSpace] using hr)

theorem lBoundary_inner_fixed (m : ℕ) (p : Plane) (hr : (p 0 + 2) ^ 2 + p 1 ^ 2 ≤ 9 / 4) : lBoundary m p = p := by
  apply cutSpace_injective m
  rw [← lForward_cut_formula]
  exact lForward_cut_inner_fixed m _ rfl (by simpa [radiusSquared, lAxisShift, cutSpace] using hr)

theorem lBoundary_outer_fixed (m : ℕ) (p : Plane) (hr : 4 ≤ (p 0 + 2) ^ 2 + p 1 ^ 2) : lBoundary m p = p := by
  apply cutSpace_injective m
  rw [← lForward_cut_formula]
  exact lForward_outer_fixed m _ (by simpa [radiusSquared, lAxisShift, cutSpace] using hr)

theorem kBoundaryInverse_puncture (m : ℕ) (j : Fin 4) : kBoundaryInverse m (puncture j) = puncture j := by
  have h := kBoundary_inverse m (puncture j)
  rwa [kBoundary_puncture] at h

theorem lBoundaryInverse_puncture (m : ℕ) (j : Fin 4) : lBoundaryInverse m (puncture j) = puncture j := by
  have h := lBoundary_inverse m (puncture j)
  rwa [lBoundary_puncture] at h

@[simp] theorem kPlaneUntwist_symm_basePoint (m : ℕ) : (kPlaneUntwist m).symm planeBasePoint = planeBasePoint := by
  simpa only [kPlaneUntwist_basePoint] using (kPlaneUntwist m).symm_apply_apply planeBasePoint
@[simp] theorem lPlaneUntwist_symm_basePoint (m : ℕ) : (lPlaneUntwist m).symm planeBasePoint = planeBasePoint := by
  simpa only [lPlaneUntwist_basePoint] using (lPlaneUntwist m).symm_apply_apply planeBasePoint

theorem kPlaneGroupEquiv_symm_apply (m : ℕ) (p : PlaneGroup) :
    (kPlaneGroupEquiv m).symm p =
      FundamentalGroup.mapOfEq ((kPlaneUntwist m).symm : C(_, _)) (kPlaneUntwist_symm_basePoint m) p := rfl
theorem lPlaneGroupEquiv_symm_apply (m : ℕ) (p : PlaneGroup) :
    (lPlaneGroupEquiv m).symm p =
      FundamentalGroup.mapOfEq ((lPlaneUntwist m).symm : C(_, _)) (lPlaneUntwist_symm_basePoint m) p := rfl

/-- Actual original left-factor group image factors through the actual K annular action. -/
theorem originalLeftPi1EquivFree_annular (m : ℕ) (p : PlaneGroup) :
    DoubleTwistSharpCapPi1.originalLeftPi1EquivFree m
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint m) p) =
      DoubleTwistSharpCapPi1.leftSharpFrozenBasePi1EquivFree m (straightLeftCutHom m (kPlaneGroupEquiv m p)) := by
  change DoubleTwistSharpCapPi1.leftSharpFrozenBasePi1EquivFree m
    (leftSharpGroupEquiv m (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
      (DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint m) p)) = _
  exact congrArg (DoubleTwistSharpCapPi1.leftSharpFrozenBasePi1EquivFree m) (DFunLike.congr_fun (originalLeftCutHom_naturality m) p)

theorem originalRightPi1EquivFree_annular (m : ℕ) (p : PlaneGroup) :
    DoubleTwistSharpCapPi1.originalRightPi1EquivFree m
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint m) p) =
      DoubleTwistSharpCapPi1.rightSharpFrozenBasePi1EquivFree m (straightRightCutHom m (lPlaneGroupEquiv m p)) := by
  change DoubleTwistSharpCapPi1.rightSharpFrozenBasePi1EquivFree m
    (rightSharpGroupEquiv m (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)
      (DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint m) p)) = _
  exact congrArg (DoubleTwistSharpCapPi1.rightSharpFrozenBasePi1EquivFree m) (DFunLike.congr_fun (originalRightCutHom_naturality m) p)

/-- All four literal quarter circles avoid K support; only some original access paths cross it. -/
theorem kPlaneUntwist_circleAround (m : ℕ) (j : Fin 4) (z : Circle) :
    kPlaneUntwist m (circleAround j z) = circleAround j z := by
  have hu := Circle.normSq_coe z
  simp only [Complex.normSq_apply] at hu
  have hre : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (z : ℂ).im, sq_nonneg ((z : ℂ).re - 1), sq_nonneg ((z : ℂ).re + 1)]
  apply Subtype.ext
  rw [kPlaneUntwist_val]
  fin_cases j
  · apply kBoundary_inner_fixed
    norm_num [circleAround, cutY, meridianRadius]
    nlinarith [hu]
  · apply kBoundary_inner_fixed
    norm_num [circleAround, cutY, meridianRadius]
    nlinarith [hu]
  · apply kBoundary_outer_fixed
    norm_num [circleAround, cutY, meridianRadius]
    nlinarith [hu]
  · apply kBoundary_outer_fixed
    norm_num [circleAround, cutY, meridianRadius]
    nlinarith [hu]

/-- All four literal quarter circles avoid L support; this says nothing about the annular access segments. -/
theorem lPlaneUntwist_circleAround (m : ℕ) (j : Fin 4) (z : Circle) :
    lPlaneUntwist m (circleAround j z) = circleAround j z := by
  have hu := Circle.normSq_coe z
  simp only [Complex.normSq_apply] at hu
  have hre : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (z : ℂ).im, sq_nonneg ((z : ℂ).re - 1), sq_nonneg ((z : ℂ).re + 1)]
  apply Subtype.ext
  rw [lPlaneUntwist_val]
  fin_cases j
  · apply lBoundary_outer_fixed
    norm_num [circleAround, cutY, meridianRadius]
    nlinarith [hu]
  · apply lBoundary_inner_fixed
    norm_num [circleAround, cutY, meridianRadius]
    nlinarith [hu]
  · apply lBoundary_inner_fixed
    norm_num [circleAround, cutY, meridianRadius]
    nlinarith [hu]
  · apply lBoundary_outer_fixed
    norm_num [circleAround, cutY, meridianRadius]
    nlinarith [hu]
end KnotHolonomy.Family.DoubleTwistCutBoundaryAction


