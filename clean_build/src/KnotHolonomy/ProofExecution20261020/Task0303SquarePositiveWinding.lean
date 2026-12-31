import KnotHolonomy.ProofExecution20261020.Task0303ActualPairing

/-!
# The literal punctured-square radial boundary has positive winding

The three edges avoiding the negative real axis use the actual complex
argument. The downward left edge uses arg(-z)+pi; its positive real part
makes this a continuous real lift across the negative real axis. The four
lifted paths concatenate with net endpoint increment +2*pi. Rotation and
an actual based lift homotopy compare this to the existing positive generator.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Set Topology

namespace KnotHolonomy.ProofExecution20261020.Task0303SquarePositiveWinding

open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralHurewiczCircle
open IntegralHurewiczTorusLocalCycle IntegralHurewiczTorusBoundaryLoop
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ProofExecution20261020.Task0303ActualPairing

/-- Loop homology depends on the actual pointwise path, including when basepoints
are presented by different expressions. -/
theorem loopClassZ_eq_of_pointwise {X : Type} [TopologicalSpace X] {x y : X}
    (γ : Path x x) (δ : Path y y) (h : ∀ t, γ t = δ t) : loopClassZ γ = loopClassZ δ := by
  have hxy : x = y := by simpa only [Path.source] using h 0
  subst y
  have hp : γ = δ := Path.ext (funext h)
  rw [hp]

/-- Literal rotation by an actual real angle. -/
def circleRotation (θ : ℝ) : C(Circle, Circle) :=
  ⟨fun z => Circle.exp θ * z, continuous_const.mul continuous_id⟩

def circleRotationHomotopy (θ : ℝ) :
    (ContinuousMap.id Circle).Homotopy (circleRotation θ) where
  toFun q := Circle.exp ((q.1 : ℝ) * θ) * q.2
  continuous_toFun :=
    (Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul continuous_snd
  map_zero_left z := by simp
  map_one_left z := by
    change Circle.exp ((1 : ℝ) * θ) * z = Circle.exp θ * z
    rw [one_mul]

theorem circleRotation_H1 (θ : ℝ) (h : H1Z Circle) :
    ((HnFunctorZ 1).map (TopCat.ofHom (circleRotation θ))).hom h = h := by
  rw [← Hn_map_eq_of_homotopy 1 (circleRotationHomotopy θ)]
  change ((HnFunctorZ 1).map (𝟙 (TopCat.of Circle))).hom h = h
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Any actual exponential lift making one positive turn gives the existing +1
coordinate. The real lift and its endpoints are geometric data, not a degree input. -/
theorem circle_loop_coordinate_of_lift {a : Circle} (γ : Path a a)
    (L : C(unitInterval, ℝ)) (hL : ∀ t, Circle.exp (L t) = γ t)
    (hEnd : L 1 = L 0 + 2 * Real.pi) :
    circleH1CoordinatesZ (loopClassZ γ) = 1 := by
  let η : Path a a :=
    { toFun := fun t => Circle.exp (L 0 + 2 * Real.pi * (t : ℝ))
      continuous_toFun := Circle.exp.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_subtype_val))
      source' := by simpa only [Set.Icc.coe_zero, mul_zero, add_zero] using (hL 0).trans γ.source
      target' := by
        simpa only [Set.Icc.coe_one, mul_one, Circle.exp_add_two_pi] using (hL 0).trans γ.source }
  let H : γ.Homotopy η :=
    { toFun := fun q => Circle.exp ((1 - (q.1 : ℝ)) * L q.2 +
        (q.1 : ℝ) * (L 0 + 2 * Real.pi * (q.2 : ℝ)))
      continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
      map_zero_left := by intro t; simpa using hL t
      map_one_left := by intro t; simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]; rfl
      prop' := by
        intro s t ht
        rcases ht with rfl | ht
        · change Circle.exp ((1 - (s : ℝ)) * L 0 + (s : ℝ) * (L 0 + 2 * Real.pi * 0)) = γ 0
          have he : (1 - (s : ℝ)) * L 0 + (s : ℝ) * (L 0 + 2 * Real.pi * 0) = L 0 := by ring
          rw [he]
          exact hL 0
        · have ht1 : t = 1 := ht
          subst t
          change Circle.exp ((1 - (s : ℝ)) * L 1 + (s : ℝ) * (L 0 + 2 * Real.pi * 1)) = γ 1
          rw [hEnd]
          have he : (1 - (s : ℝ)) * (L 0 + 2 * Real.pi) +
              (s : ℝ) * (L 0 + 2 * Real.pi * 1) = L 0 + 2 * Real.pi := by ring
          rw [he, Circle.exp_add_two_pi]
          exact (hL 0).trans (γ.source.trans γ.target.symm) }
  rw [loopClassZ_homotopy H]
  have hη : loopClassZ η =
      loopClassZ (positiveLoop.map (circleRotation (L 0)).continuous) := by
    apply loopClassZ_eq_of_pointwise
    intro t
    change Circle.exp (L 0 + 2 * Real.pi * (t : ℝ)) =
      Circle.exp (L 0) * Circle.exp (2 * Real.pi * (t : ℝ))
    exact Circle.exp_add _ _
  rw [hη, ← loopClassZ_map, circleRotation_H1, circleH1CoordinatesZ_positive]

/-- The exponential of the actual complex argument is literal radial normalization. -/
theorem exp_arg_normalized (z : ℂ) (hz : z ≠ 0) :
    (Circle.exp (Complex.arg z) : ℂ) = ‖z‖⁻¹ • z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have h := congrArg (fun w : ℂ => (‖z‖ : ℂ)⁻¹ * w) (Complex.norm_mul_exp_arg_mul_I z)
  simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul, Circle.coe_exp,
    Complex.real_smul, Complex.ofReal_inv] using h

private theorem exp_pi_coe : (Circle.exp Real.pi : ℂ) = -1 := by
  simp [Circle.coe_exp, Complex.exp_mul_I]

private theorem exp_neg_arg_plus_pi (z : ℂ) (hz : z ≠ 0) :
    (Circle.exp (Complex.arg (-z) + Real.pi) : ℂ) = ‖z‖⁻¹ • z := by
  rw [Circle.exp_add, Circle.coe_mul, exp_arg_normalized (-z) (neg_ne_zero.mpr hz), exp_pi_coe]
  simp only [norm_neg, smul_neg, mul_neg, mul_one, neg_neg]

private theorem arg_comp_continuous {Y : Type} [TopologicalSpace Y]
    (F : C(Y, ℂ)) (hF : ∀ y, F y ∈ Complex.slitPlane) :
    Continuous (fun y => Complex.arg (F y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (Complex.continuousAt_arg (hF y)).comp F.continuous.continuousAt

variable (p : SquareZ) (hp : squareInteriorZ p)

/-- Actual angle at the selected original corner. -/
def cornerAngle (right top : Bool) : ℝ :=
  Complex.arg (squareRadialVector p (squareCornerZ p hp right top))

private def edgeVector {a b : ({p}ᶜ : Set SquareZ)} (γ : Path a b) : C(unitInterval, ℂ) :=
  ⟨fun t => squareRadialVector p (γ t), (squareRadialVector_continuous p).comp γ.continuous⟩

private theorem lowerVector_im (t : unitInterval) :
    (edgeVector p (squareHorizontalPathZ p hp false) t).im = -(p.2 : ℝ) := by
  simp [edgeVector, squareRadialVector, squareHorizontalPathZ]

private theorem rightVector_re (t : unitInterval) :
    (edgeVector p (squareVerticalPathZ p hp true) t).re = 1 - (p.1 : ℝ) := by
  simp [edgeVector, squareRadialVector, squareVerticalPathZ]

private theorem upperVector_im (t : unitInterval) :
    (edgeVector p (squareHorizontalPathZ p hp true).symm t).im = 1 - (p.2 : ℝ) := by
  simp [edgeVector, squareRadialVector, squareHorizontalPathZ, Path.symm_apply]

private theorem neg_leftVector_re (t : unitInterval) :
    (-(edgeVector p (squareVerticalPathZ p hp false).symm t)).re = (p.1 : ℝ) := by
  simp [edgeVector, squareRadialVector, squareVerticalPathZ, Path.symm_apply]

/-- The literal lower edge uses the continuous lower-half-plane argument. -/
def lowerArgPath : Path (cornerAngle p hp false false) (cornerAngle p hp true false) where
  toFun t := Complex.arg (edgeVector p (squareHorizontalPathZ p hp false) t)
  continuous_toFun := arg_comp_continuous _ (fun t => Or.inr (by
    rw [lowerVector_im]; exact neg_ne_zero.mpr (ne_of_gt hp.2.1)))
  source' := by change Complex.arg (squareRadialVector p ((squareHorizontalPathZ p hp false) 0)) = _; rw [Path.source]; rfl
  target' := by change Complex.arg (squareRadialVector p ((squareHorizontalPathZ p hp false) 1)) = _; rw [Path.target]; rfl

/-- The literal right edge stays in the positive-real-part half-plane. -/
def rightArgPath : Path (cornerAngle p hp true false) (cornerAngle p hp true true) where
  toFun t := Complex.arg (edgeVector p (squareVerticalPathZ p hp true) t)
  continuous_toFun := arg_comp_continuous _ (fun t => Or.inl (by
    rw [rightVector_re]; exact sub_pos.mpr hp.1.2))
  source' := by change Complex.arg (squareRadialVector p ((squareVerticalPathZ p hp true) 0)) = _; rw [Path.source]; rfl
  target' := by change Complex.arg (squareRadialVector p ((squareVerticalPathZ p hp true) 1)) = _; rw [Path.target]; rfl

/-- The literal reversed upper edge uses the upper-half-plane argument. -/
def upperArgPath : Path (cornerAngle p hp true true) (cornerAngle p hp false true) where
  toFun t := Complex.arg (edgeVector p (squareHorizontalPathZ p hp true).symm t)
  continuous_toFun := arg_comp_continuous _ (fun t => Or.inr (by
    rw [upperVector_im]; exact (sub_pos.mpr hp.2.2).ne'))
  source' := by change Complex.arg (squareRadialVector p ((squareHorizontalPathZ p hp true).symm 0)) = _; rw [Path.source]; rfl
  target' := by change Complex.arg (squareRadialVector p ((squareHorizontalPathZ p hp true).symm 1)) = _; rw [Path.target]; rfl

/-- The downward left edge crosses the negative real axis. Its continuous
lift is arg(-z)+pi, not the discontinuous principal argument of z. -/
def leftArgPath : Path (cornerAngle p hp false true) (cornerAngle p hp false false + 2 * Real.pi) where
  toFun t := Complex.arg (-(edgeVector p (squareVerticalPathZ p hp false).symm t)) + Real.pi
  continuous_toFun := (arg_comp_continuous
    (-(edgeVector p (squareVerticalPathZ p hp false).symm)) (fun t => Or.inl (by
      change 0 < (-(edgeVector p (squareVerticalPathZ p hp false).symm t)).re
      rw [neg_leftVector_re]; exact hp.1.1))).add continuous_const
  source' := by
    change Complex.arg (-(squareRadialVector p ((squareVerticalPathZ p hp false).symm 0))) + Real.pi = _
    rw [Path.source]
    have hi : 0 < (squareRadialVector p (squareCornerZ p hp false true)).im := by
      simpa [squareRadialVector, squareCornerZ] using sub_pos.mpr hp.2.2
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi]
    change Complex.arg (squareRadialVector p (squareCornerZ p hp false true)) - Real.pi + Real.pi =
      Complex.arg (squareRadialVector p (squareCornerZ p hp false true))
    ring
  target' := by
    change Complex.arg (-(squareRadialVector p ((squareVerticalPathZ p hp false).symm 1))) + Real.pi = _
    rw [Path.target]
    have hi : (squareRadialVector p (squareCornerZ p hp false false)).im < 0 := by
      simpa [squareRadialVector, squareCornerZ] using neg_neg_of_pos hp.2.1
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi]
    change Complex.arg (squareRadialVector p (squareCornerZ p hp false false)) + Real.pi + Real.pi =
      Complex.arg (squareRadialVector p (squareCornerZ p hp false false)) + 2 * Real.pi
    ring

/-- The original nested concatenation clocks are used without reparametrization. -/
def squareBoundaryArgLift :
    Path (cornerAngle p hp false false) (cornerAngle p hp false false + 2 * Real.pi) :=
  (lowerArgPath p hp).trans ((rightArgPath p hp).trans ((upperArgPath p hp).trans (leftArgPath p hp)))

private theorem trans_pointwise {a b c : ℝ} {X : Type} [TopologicalSpace X] {x y z : X}
    (L₁ : Path a b) (L₂ : Path b c) (γ₁ : Path x y) (γ₂ : Path y z) (f : ℝ → X)
    (h₁ : ∀ t, f (L₁ t) = γ₁ t) (h₂ : ∀ t, f (L₂ t) = γ₂ t) :
    ∀ t, f ((L₁.trans L₂) t) = (γ₁.trans γ₂) t := by
  intro t
  simp only [Path.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂ _

/-- The actual real lift exponentiates to precisely the prescribed radial map
of the lower/right/upper/left loop at every original clock. -/
theorem squareBoundaryArgLift_exp (t : unitInterval) :
    Circle.exp (squareBoundaryArgLift p hp t) =
      ((squareBoundaryLoopZ p hp).map (squareRadialMap p).continuous) t := by
  let ρ := squareRadialMap p
  have he {a b : ({p}ᶜ : Set SquareZ)} (γ : Path a b) (t : unitInterval) :
      Circle.exp (Complex.arg (edgeVector p γ t)) = ρ (γ t) := by
    apply Circle.ext
    exact exp_arg_normalized _ (squareRadialVector_ne_zero p (γ t))
  have hl (t : unitInterval) :
      Circle.exp (leftArgPath p hp t) = ρ ((squareVerticalPathZ p hp false).symm t) := by
    apply Circle.ext
    exact exp_neg_arg_plus_pi _ (squareRadialVector_ne_zero p _)
  change Circle.exp (((lowerArgPath p hp).trans
    ((rightArgPath p hp).trans ((upperArgPath p hp).trans (leftArgPath p hp)))) t) = _
  rw [squareBoundaryLoopZ, Path.map_trans, Path.map_trans, Path.map_trans]
  exact trans_pointwise _ _ _ _ Circle.exp (he _) (trans_pointwise _ _ _ _ Circle.exp
    (he _) (trans_pointwise _ _ _ _ Circle.exp (he _) hl)) t

/-- Exact first conjunct of the original 03.03 contract. -/
theorem squareBoundaryPositiveWinding : SquareBoundaryPositiveWindingGoal := by
  intro p hp
  refine ⟨squareRadialMap p, squareRadialMap_coe p, ?_⟩
  apply circle_loop_coordinate_of_lift
    ((squareBoundaryLoopZ p hp).map (squareRadialMap p).continuous)
    (squareBoundaryArgLift p hp).toContinuousMap (squareBoundaryArgLift_exp p hp)
  change squareBoundaryArgLift p hp 1 = squareBoundaryArgLift p hp 0 + 2 * Real.pi
  rw [Path.source, Path.target]

end KnotHolonomy.ProofExecution20261020.Task0303SquarePositiveWinding
