import KnotHolonomy.ProofExecution20261018.Task0302StemRemoval
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The literal centered original B triangle in the punctured complex plane.
The ordered affine boundary is compared with exp(2πit) by an actual angle lift
and a positive-radius family of closed loops. No degree number is assigned. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Set Topology CategoryTheory

namespace KnotHolonomy.ProofExecution20261018.Task0302.PolygonCircle

open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczGaussParameter
open TargetLinkingGaussMap
open KnotHolonomy.Topology.SingularLoopClass

abbrev v0 : ℂ := -(3 / 4 : ℝ) - (1 / 4 : ℝ) * Complex.I
abbrev v1 : ℂ := (1 / 4 : ℝ) - (1 / 4 : ℝ) * Complex.I
abbrev v2 : ℂ := (1 / 4 : ℝ) + (3 / 4 : ℝ) * Complex.I
abbrev PuncturedComplex : Type := ({0}ᶜ : Set ℂ)

private def affineEdge (a b : ℂ) : Path a b where
  toFun t := (1 - (t : ℝ)) • a + (t : ℝ) • b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The original order v0→v1→v2→v0, with fixed right-associated Path.trans clocks. -/
def polygonLoop : Path v0 v0 :=
  (affineEdge v0 v1).trans ((affineEdge v1 v2).trans (affineEdge v2 v0))

private theorem edge01_im (t : unitInterval) :
    (affineEdge v0 v1 t).im = -(1 / 4 : ℝ) := by
  norm_num [affineEdge, v0, v1, RCLike.smul_im] <;> ring

private theorem edge12_re (t : unitInterval) :
    (affineEdge v1 v2 t).re = (1 / 4 : ℝ) := by
  norm_num [affineEdge, v1, v2, RCLike.smul_re] <;> ring

private theorem edge20_im_sub_re (t : unitInterval) :
    (affineEdge v2 v0 t).im - (affineEdge v2 v0 t).re = (1 / 2 : ℝ) := by
  norm_num [affineEdge, v0, v2, RCLike.smul_re, RCLike.smul_im] <;> ring

private theorem edge01_slit (t : unitInterval) :
    affineEdge v0 v1 t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  rw [edge01_im]
  norm_num

private theorem edge12_slit (t : unitInterval) :
    affineEdge v1 v2 t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [edge12_re]
  norm_num

private theorem edge20_neg_slit (t : unitInterval) :
    -(affineEdge v2 v0 t) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : (affineEdge v2 v0 t).im = 0
  · left
    simp only [Complex.neg_re]
    have h := edge20_im_sub_re t
    rw [hi] at h
    linarith
  · right
    simpa only [Complex.neg_im, neg_ne_zero] using hi

private def angle01 : Path (Complex.arg v0) (Complex.arg v1) where
  toFun t := Complex.arg (affineEdge v0 v1 t)
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg (edge01_slit t)).comp
      (affineEdge v0 v1).continuous.continuousAt
  source' := by simp
  target' := by simp

private def angle12 : Path (Complex.arg v1) (Complex.arg v2) where
  toFun t := Complex.arg (affineEdge v1 v2 t)
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg (edge12_slit t)).comp
      (affineEdge v1 v2).continuous.continuousAt
  source' := by simp
  target' := by simp

private theorem branch20_start : Complex.arg (-v2) + Real.pi = Complex.arg v2 := by
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by norm_num [v2])]
  ring

private theorem branch20_end :
    Complex.arg (-v0) + Real.pi = Complex.arg v0 + 2 * Real.pi := by
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by norm_num [v0])]
  ring

private def angle20 : Path (Complex.arg v2) (Complex.arg v0 + 2 * Real.pi) where
  toFun t := Complex.arg (-(affineEdge v2 v0 t)) + Real.pi
  continuous_toFun :=
    (continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_arg (edge20_neg_slit t)).comp (x := t)
        (f := fun s : unitInterval => -(affineEdge v2 v0 s))
        (show ContinuousAt (fun s : unitInterval => -(affineEdge v2 v0 s)) t from
          (affineEdge v2 v0).continuous.neg.continuousAt)).add continuous_const
  source' := by simpa using branch20_start
  target' := by simpa using branch20_end

/-- The continuous angle lift has the same original concatenation clock and net +2π. -/
def polygonAnglePath : Path (Complex.arg v0) (Complex.arg v0 + 2 * Real.pi) :=
  angle01.trans (angle12.trans angle20)

private theorem trans_pair_property
    {a b c : ℂ} {α β γ : ℝ} (p : Path a b) (q : Path b c)
    (u : Path α β) (v : Path β γ) (P : ℂ → ℝ → Prop)
    (hp : ∀ t, P (p t) (u t)) (hq : ∀ t, P (q t) (v t)) :
    ∀ t, P ((p.trans q) t) ((u.trans v) t) := by
  intro t
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · simpa only [Path.trans_apply, dif_pos ht] using
      hp ⟨2 * (t : ℝ), by constructor <;> nlinarith [t.property.1, t.property.2]⟩
  · simpa only [Path.trans_apply, dif_neg ht] using
      hq ⟨2 * (t : ℝ) - 1, by constructor <;> nlinarith [t.property.1, t.property.2]⟩

private theorem polar_arg_neg (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (((Complex.arg (-z) + Real.pi : ℝ) : ℂ) * Complex.I) = z := by
  have hexp :
      Complex.exp (((Complex.arg (-z) + Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((Complex.arg (-z) : ℂ) * Complex.I) := by
    have hcast : ((Complex.arg (-z) + Real.pi : ℝ) : ℂ) =
        (Complex.arg (-z) : ℂ) + (Real.pi : ℂ) := by push_cast; rfl
    rw [hcast, add_mul, Complex.exp_add_pi_mul_I]
  calc
    _ = -((‖-z‖ : ℂ) * Complex.exp ((Complex.arg (-z) : ℂ) * Complex.I)) := by
      rw [hexp, norm_neg]
      ring
    _ = z := by rw [Complex.norm_mul_exp_arg_mul_I, neg_neg]

private theorem angle01_polar (t : unitInterval) :
    (‖affineEdge v0 v1 t‖ : ℂ) * Complex.exp ((angle01 t : ℂ) * Complex.I) =
      affineEdge v0 v1 t :=
  Complex.norm_mul_exp_arg_mul_I _

private theorem angle12_polar (t : unitInterval) :
    (‖affineEdge v1 v2 t‖ : ℂ) * Complex.exp ((angle12 t : ℂ) * Complex.I) =
      affineEdge v1 v2 t :=
  Complex.norm_mul_exp_arg_mul_I _

private theorem angle20_polar (t : unitInterval) :
    (‖affineEdge v2 v0 t‖ : ℂ) * Complex.exp ((angle20 t : ℂ) * Complex.I) =
      affineEdge v2 v0 t :=
  polar_arg_neg _

/-- Pointwise polar reconstruction of the actual polygon by its actual lifted angle. -/
theorem polygonAngle_polar (t : unitInterval) :
    (‖polygonLoop t‖ : ℂ) * Complex.exp ((polygonAnglePath t : ℂ) * Complex.I) =
      polygonLoop t := by
  exact trans_pair_property (affineEdge v0 v1)
    ((affineEdge v1 v2).trans (affineEdge v2 v0)) angle01 (angle12.trans angle20)
    (fun z θ => (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z)
    angle01_polar
    (trans_pair_property (affineEdge v1 v2) (affineEdge v2 v0) angle12 angle20
      (fun z θ => (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z)
      angle12_polar angle20_polar) t

private theorem polygonLoop_ne_zero (t : unitInterval) : polygonLoop t ≠ 0 := by
  exact trans_pair_property (affineEdge v0 v1)
    ((affineEdge v1 v2).trans (affineEdge v2 v0)) angle01 (angle12.trans angle20)
    (fun z _ => z ≠ 0)
    (fun s => Complex.slitPlane_ne_zero (edge01_slit s))
    (trans_pair_property (affineEdge v1 v2) (affineEdge v2 v0) angle12 angle20
      (fun z _ => z ≠ 0)
      (fun s => Complex.slitPlane_ne_zero (edge12_slit s))
      (fun s => neg_ne_zero.mp (Complex.slitPlane_ne_zero (edge20_neg_slit s)))) t

private theorem v0_ne_zero : v0 ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [v0] at hi

/-- The same polygon in the actual complement of zero, not a replacement circle. -/
def polygonPuncturedLoop :
    Path (⟨v0, v0_ne_zero⟩ : PuncturedComplex) (⟨v0, v0_ne_zero⟩ : PuncturedComplex) where
  toFun t := ⟨polygonLoop t, polygonLoop_ne_zero t⟩
  continuous_toFun := polygonLoop.continuous.subtype_mk _
  source' := by apply Subtype.ext; exact polygonLoop.source
  target' := by apply Subtype.ext; exact polygonLoop.target

/-- The literal positively traversed complex circle exp((2πt)I), based at 1. -/
def positiveCircleLoop : Path (⟨1, by simp⟩ : PuncturedComplex) (⟨1, by simp⟩ : PuncturedComplex) where
  toFun t := ⟨Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I),
    Complex.exp_ne_zero _⟩
  continuous_toFun := (by fun_prop : Continuous (fun t : unitInterval =>
    Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I))).subtype_mk _
  source' := by apply Subtype.ext; simp
  target' := by
    apply Subtype.ext
    convert Complex.exp_two_pi_mul_I using 1 <;> push_cast <;> ring

private def radius (u t : unitInterval) : ℝ :=
  (1 - (u : ℝ)) * ‖polygonLoop t‖ + (u : ℝ)

private def phase (u t : unitInterval) : ℝ :=
  (1 - (u : ℝ)) * polygonAnglePath t + (u : ℝ) * (2 * Real.pi * (t : ℝ))

private theorem radius_pos (u t : unitInterval) : 0 < radius u t := by
  have hn : 0 < ‖polygonLoop t‖ := norm_pos_iff.mpr (polygonLoop_ne_zero t)
  by_cases hu : (u : ℝ) = 1
  · simp [radius, hu]
  · have hlt : 0 < 1 - (u : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne u.property.2 hu)
    exact add_pos_of_pos_of_nonneg (mul_pos hlt hn) u.property.1

/-- An explicit positive-radius homotopy of closed paths, with moving basepoint. -/
def polygonCircleFamily : C(unitInterval × unitInterval, PuncturedComplex) where
  toFun z := ⟨(radius z.1 z.2 : ℂ) * Complex.exp ((phase z.1 z.2 : ℂ) * Complex.I),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (radius_pos z.1 z.2)))
      (Complex.exp_ne_zero _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    dsimp [radius, phase]
    have hp : Continuous (fun z : unitInterval × unitInterval => polygonLoop z.2) :=
      polygonLoop.continuous.comp continuous_snd
    have hθ : Continuous (fun z : unitInterval × unitInterval => polygonAnglePath z.2) :=
      polygonAnglePath.continuous.comp continuous_snd
    fun_prop

private theorem polygonCircleFamily_zero (t : unitInterval) :
    polygonCircleFamily (0, t) = polygonPuncturedLoop t := by
  apply Subtype.ext
  change (radius 0 t : ℂ) * Complex.exp ((phase 0 t : ℂ) * Complex.I) = polygonLoop t
  simpa [radius, phase] using polygonAngle_polar t

private theorem polygonCircleFamily_one (t : unitInterval) :
    polygonCircleFamily (1, t) = positiveCircleLoop t := by
  apply Subtype.ext
  change (radius 1 t : ℂ) * Complex.exp ((phase 1 t : ℂ) * Complex.I) = _
  simp [radius, phase, positiveCircleLoop]

private theorem polygonCircleFamily_closed (u : unitInterval) :
    polygonCircleFamily (u, 0) = polygonCircleFamily (u, 1) := by
  apply Subtype.ext
  change (radius u 0 : ℂ) * Complex.exp ((phase u 0 : ℂ) * Complex.I) =
    (radius u 1 : ℂ) * Complex.exp ((phase u 1 : ℂ) * Complex.I)
  have hr : radius u 1 = radius u 0 := by simp [radius]
  have hθ : phase u 1 = phase u 0 + 2 * Real.pi := by
    simp [phase]
    ring
  rw [hr, hθ]
  apply congrArg (fun z : ℂ => (radius u 0 : ℂ) * z)
  symm
  have hcast : ((phase u 0 + 2 * Real.pi : ℝ) : ℂ) =
      (phase u 0 : ℂ) + 2 * (Real.pi : ℂ) := by push_cast <;> ring
  rw [hcast]
  exact Complex.exp_mul_I_periodic _

/-- Descend the actual closed family through the original period-one circle clock. -/
def polygonCircleHomotopy :
    (closedLoopMap polygonPuncturedLoop).Homotopy (closedLoopMap positiveCircleLoop) :=
  StemRemoval.closedLoopFamilyHomotopy polygonPuncturedLoop positiveCircleLoop
    polygonCircleFamily polygonCircleFamily_zero polygonCircleFamily_one polygonCircleFamily_closed

private def originalCircleClockLoop : Path (0 : TargetLinkingGaussMap.LoopCircle) 0 where
  toContinuousMap := circleClock
  source' := circleClock_zero
  target' := circleClock_one

private theorem sameParamClassMap {a b : PuncturedComplex}
    (α : Path a a) (β : Path b b) (h : ∀ t, α t = β t) :
    loopClassMapZ α = loopClassMapZ β := by
  have hs : pathSimplex α = pathSimplex β := by
    unfold pathSimplex
    apply congrArg singularSimplex
    apply ContinuousMap.ext
    intro t
    exact h (oneSimplexHomeomorph t)
  have hc : pathChainZ α = pathChainZ β := by simp only [pathChainZ, hs]
  have hcy : loopCycleZ α = loopCycleZ β := by
    apply (cancel_mono ((chainComplexZ PuncturedComplex).iCycles 1)).1
    simpa only [loopCycleZ_iCycles] using hc
  change loopCycleZ α ≫ (chainComplexZ PuncturedComplex).homologyπ 1 =
    loopCycleZ β ≫ (chainComplexZ PuncturedComplex).homologyπ 1
  exact congrArg (fun f : integerCoefficient.{0} ⟶ (chainComplexZ PuncturedComplex).cycles 1 =>
    f ≫ (chainComplexZ PuncturedComplex).homologyπ 1) hcy

private theorem originalCircleClass_recovers {a : PuncturedComplex} (γ : Path a a) :
    loopClassMapZ originalCircleClockLoop ≫
        (HnFunctorZ 1).map (TopCat.ofHom (closedLoopMap γ)) = loopClassMapZ γ := by
  rw [loopClassMapZ_map]
  apply sameParamClassMap
  intro t
  change closedLoopMap γ (((t : ℝ) : TargetLinkingGaussMap.LoopCircle)) = γ t
  exact closedLoopMap_apply γ t

/-- Equality of the actual integral H1 class maps, proved by the explicit free homotopy. -/
theorem polygonClassMapZ_eq_positiveCircle :
    loopClassMapZ polygonPuncturedLoop = loopClassMapZ positiveCircleLoop := by
  calc
    _ = loopClassMapZ originalCircleClockLoop ≫
        (HnFunctorZ 1).map (TopCat.ofHom (closedLoopMap polygonPuncturedLoop)) :=
      (originalCircleClass_recovers polygonPuncturedLoop).symm
    _ = loopClassMapZ originalCircleClockLoop ≫
        (HnFunctorZ 1).map (TopCat.ofHom (closedLoopMap positiveCircleLoop)) :=
      congrArg (fun f => loopClassMapZ originalCircleClockLoop ≫ f)
        (Hn_map_eq_of_homotopy 1 polygonCircleHomotopy)
    _ = _ := originalCircleClass_recovers positiveCircleLoop

/-- Evaluate the same actual H1 equality on the original literal integer coefficient 1. -/
theorem polygonClassZ_eq_positiveCircle :
    loopClassZ polygonPuncturedLoop = loopClassZ positiveCircleLoop := by
  exact congrArg (fun f : integerCoefficient.{0} ⟶ H1ZObject PuncturedComplex =>
    f.hom (ULift.up (1 : ℤ))) polygonClassMapZ_eq_positiveCircle

set_option pp.universes true
set_option pp.proofs true

#check v0
#check v1
#check v2
#check PuncturedComplex
#check polygonLoop
#check polygonAnglePath
#check polygonAngle_polar
#check polygonPuncturedLoop
#check positiveCircleLoop
#check polygonCircleFamily
#check polygonCircleHomotopy
#check polygonClassMapZ_eq_positiveCircle
#check polygonClassZ_eq_positiveCircle
#print axioms v0
#print axioms v1
#print axioms v2
#print axioms PuncturedComplex
#print axioms polygonLoop
#print axioms polygonAnglePath
#print axioms polygonAngle_polar
#print axioms polygonPuncturedLoop
#print axioms positiveCircleLoop
#print axioms polygonCircleFamily
#print axioms polygonCircleHomotopy
#print axioms polygonClassMapZ_eq_positiveCircle
#print axioms polygonClassZ_eq_positiveCircle

#print angle20
#print polygonClassMapZ_eq_positiveCircle

end KnotHolonomy.ProofExecution20261018.Task0302.PolygonCircle
