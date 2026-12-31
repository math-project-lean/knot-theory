import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramHeight
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramRealization
import KnotHolonomy.Unknotting.Crossing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

/-!
# One independent diagram switch is an actual geometric crossing event

The planar curve is fixed. Linear interpolation between the two already
constructed smooth heights changes the selected crossing's height difference
linearly through zero, while every other double pair stays separated.
The event frame consists of actual derivatives and is transported by the
injective derivative of the same stereographic chart at the same event point.
-/

noncomputable section
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence
namespace DiagramSwitch

attribute [local instance] Classical.propDecidable

abbrev Space := PlanarLift.Space

/-- Interpolate the concrete height functions, with endpoints at -1 and +1. -/
def heightFamily (D : Diagram) (c : OrderedDouble D.curve) (t : ℝ) (z : Circle) : ℝ :=
  ((1 - t) / 2) * D.diagramHeight z + ((1 + t) / 2) * (D.flip c).diagramHeight z

/-- The planar curve stays fixed throughout the crossing event. -/
def modelFamily (D : Diagram) (c : OrderedDouble D.curve) (t : ℝ) : Circle → Space :=
  PlanarLift.lift D.curve (heightFamily D c t)

@[simp] theorem heightFamily_neg_one (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) :
    heightFamily D c (-1) z = D.diagramHeight z := by
  simp [heightFamily]

@[simp] theorem heightFamily_one (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) :
    heightFamily D c 1 z = (D.flip c).diagramHeight z := by
  simp [heightFamily]

@[simp] theorem modelFamily_neg_one (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) :
    modelFamily D c (-1) z = D.spaceCurve z := by
  simp [modelFamily, PlanarLift.lift, Diagram.spaceCurve]

@[simp] theorem modelFamily_one (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) :
    modelFamily D c 1 z = (D.flip c).spaceCurve z := by
  simp [modelFamily, PlanarLift.lift, Diagram.spaceCurve]

@[simp] theorem projection_modelFamily (D : Diagram) (c : OrderedDouble D.curve)
    (t : ℝ) (z : Circle) : PlanarLift.projection (modelFamily D c t z) = D.curve z :=
  PlanarLift.projection_lift _ _ _

/-- Smoothness is joint in time and source position. -/
theorem heightFamily_contMDiff (D : Diagram) (c : OrderedDouble D.curve) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Circle => heightFamily D c p.1 p.2) := by
  exact (((contMDiff_const.sub contMDiff_fst).div_const 2).mul
    (D.diagramHeight_contMDiff.comp contMDiff_snd)).add
      (((contMDiff_const.add contMDiff_fst).div_const 2).mul
        ((D.flip c).diagramHeight_contMDiff.comp contMDiff_snd))

theorem heightFamily_slice_contMDiff (D : Diagram) (c : OrderedDouble D.curve) (t : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (heightFamily D c t) :=
  (heightFamily_contMDiff D c).comp (contMDiff_const.prodMk contMDiff_id)

theorem modelFamily_contMDiff (D : Diagram) (c : OrderedDouble D.curve) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun p : ℝ × Circle => modelFamily D c p.1 p.2) := by
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact ((contMDiff_pi_space.mp D.smooth) 0).comp contMDiff_snd
  · exact ((contMDiff_pi_space.mp D.smooth) 1).comp contMDiff_snd
  · exact heightFamily_contMDiff D c

theorem modelFamily_slice_contMDiff (D : Diagram) (c : OrderedDouble D.curve) (t : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (modelFamily D c t) :=
  PlanarLift.lift_contMDiff D.smooth (heightFamily_slice_contMDiff D c t)

/-- All slices retain the actual planar immersion, including the event slice. -/
theorem modelFamily_regular (D : Diagram) (c : OrderedDouble D.curve) (t : ℝ) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (modelFamily D c t) z :=
  PlanarLift.lift_isDiffImmersionAt D.smooth (heightFamily_slice_contMDiff D c t) D.regular z

/-- The selected pair has heights ±t; every other pair keeps heights ±1. -/
theorem heightFamily_at_first (D : Diagram) (c d : OrderedDouble D.curve) (t : ℝ) :
    heightFamily D c t d.val.1 =
      if D.SameCrossing c d then (if D.over d then -t else t)
      else (if D.over d then 1 else -1) := by
  classical
  rw [heightFamily, D.diagramHeight_at_first d, (D.flip c).diagramHeight_at_first d]
  by_cases h : D.SameCrossing c d
  · cases ho : D.over d <;> simp [Diagram.flip, h, ho] <;> ring
  · rw [D.flip_over_of_not_sameCrossing c d h]
    cases D.over d <;> simp [h] <;> ring

theorem heightFamily_at_second (D : Diagram) (c d : OrderedDouble D.curve) (t : ℝ) :
    heightFamily D c t d.val.2 =
      if D.SameCrossing c d then (if D.over d then t else -t)
      else (if D.over d then -1 else 1) := by
  have h := heightFamily_at_first D c (swapDouble d) t
  rw [D.over_swap] at h
  cases ho : D.over d <;> simpa [ho] using h

/-- Equality of heights occurs precisely at time zero and at the selected crossing. -/
theorem heightFamily_pair_eq_iff (D : Diagram) (c d : OrderedDouble D.curve) (t : ℝ) :
    heightFamily D c t d.val.1 = heightFamily D c t d.val.2 ↔
      t = 0 ∧ D.SameCrossing c d := by
  rw [heightFamily_at_first, heightFamily_at_second]
  by_cases h : D.SameCrossing c d
  · cases D.over d <;> simp [h] <;> constructor <;> intro he <;> linarith
  · cases D.over d <;> norm_num [h]

/-- Every nonzero-time slice is injective. -/
theorem modelFamily_injective (D : Diagram) (c : OrderedDouble D.curve)
    {t : ℝ} (ht : t ≠ 0) : Function.Injective (modelFamily D c t) := by
  apply PlanarLift.lift_injective
  intro x y hxy hcurve heq
  let d : OrderedDouble D.curve := ⟨(x, y), hxy, hcurve⟩
  exact ht ((heightFamily_pair_eq_iff D c d t).mp heq).1

/-- The two chosen branches meet at the event time. -/
theorem modelFamily_double_point (D : Diagram) (c : OrderedDouble D.curve) :
    modelFamily D c 0 c.val.1 = modelFamily D c 0 c.val.2 := by
  have hh := (heightFamily_pair_eq_iff D c c 0).mpr ⟨rfl, D.sameCrossing_self c⟩
  ext i
  fin_cases i
  · exact congrFun c.property.2 0
  · exact congrFun c.property.2 1
  · exact hh

/-- No other double pair can occur at the event time. -/
theorem modelFamily_only_double_pair (D : Diagram) (c : OrderedDouble D.curve)
    (x y : Circle) (hxy : x ≠ y) (heq : modelFamily D c 0 x = modelFamily D c 0 y) :
    (x = c.val.1 ∧ y = c.val.2) ∨ (x = c.val.2 ∧ y = c.val.1) := by
  have hp : D.curve x = D.curve y := by
    simpa using congrArg PlanarLift.projection heq
  let d : OrderedDouble D.curve := ⟨(x, y), hxy, hp⟩
  have hs := ((heightFamily_pair_eq_iff D c d 0).mp (congrFun heq 2)).2
  rcases hs with hs | hs
  · exact Or.inl ⟨congrArg (fun e : OrderedDouble D.curve => e.val.1) hs,
      congrArg (fun e : OrderedDouble D.curve => e.val.2) hs⟩
  · exact Or.inr ⟨congrArg (fun e : OrderedDouble D.curve => e.val.1) hs,
      congrArg (fun e : OrderedDouble D.curve => e.val.2) hs⟩

/-- A global smooth source curve through a specified point of the circle. -/
def sourceCurve (z : Circle) (s : ℝ) : Circle := z * Circle.exp s

@[simp] theorem sourceCurve_zero (z : Circle) : sourceCurve z 0 = z := by
  simp [sourceCurve]

theorem sourceCurve_contMDiff (z : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (sourceCurve z) :=
  contMDiff_const.mul contMDiff_circleExp

/-- The branch vector is defined by the derivative of the actual spatial family. -/
def branchTangent (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) : Space :=
  deriv (fun s : ℝ => modelFamily D c 0 (sourceCurve z s)) 0

theorem branchTangent_hasDerivAt (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) :
    HasDerivAt (fun s : ℝ => modelFamily D c 0 (sourceCurve z s))
      (branchTangent D c z) 0 := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => modelFamily D c 0 (sourceCurve z s)) :=
    ((modelFamily_slice_contMDiff D c 0).comp (sourceCurve_contMDiff z)).contDiff
  exact (h.differentiable (by simp) 0).hasDerivAt

/-- Its first two components are exactly the diagram's actual angular tangent. -/
theorem projection_branchTangent (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) :
    PlanarLift.projection (branchTangent D c z) = angularTangent D.curve z := by
  have h := PlanarLift.projection.hasFDerivAt.comp_hasDerivAt 0
    (branchTangent_hasDerivAt D c z)
  simpa only [Function.comp_def, projection_modelFamily, sourceCurve, angularTangent]
    using h.deriv.symm

/-- The actual velocity in the time direction; only its vertical coordinate changes. -/
def timeVelocity (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) : Space :=
  ![0, 0, ((D.flip c).diagramHeight z - D.diagramHeight z) / 2]

theorem heightFamily_time_hasDerivAt (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) :
    HasDerivAt (fun t : ℝ => heightFamily D c t z)
      (((D.flip c).diagramHeight z - D.diagramHeight z) / 2) 0 := by
  rw [show (fun t : ℝ => heightFamily D c t z) =
      fun t => (D.diagramHeight z + (D.flip c).diagramHeight z) / 2 +
        t * (((D.flip c).diagramHeight z - D.diagramHeight z) / 2) by
    funext t
    dsimp [heightFamily]
    ring]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (((D.flip c).diagramHeight z - D.diagramHeight z) / 2)).const_add
      ((D.diagramHeight z + (D.flip c).diagramHeight z) / 2)

theorem timeVelocity_hasDerivAt (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) :
    HasDerivAt (fun t : ℝ => modelFamily D c t z) (timeVelocity D c z) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact heightFamily_time_hasDerivAt D c z

@[simp] theorem projection_timeVelocity (D : Diagram) (c : OrderedDouble D.curve) (z : Circle) :
    PlanarLift.projection (timeVelocity D c z) = 0 := by
  ext i
  fin_cases i <;> rfl

theorem timeVelocity_first_height (D : Diagram) (c : OrderedDouble D.curve) :
    timeVelocity D c c.val.1 2 = if D.over c then -1 else 1 := by
  change ((D.flip c).diagramHeight c.val.1 - D.diagramHeight c.val.1) / 2 = _
  rw [(D.flip c).diagramHeight_at_first c, D.diagramHeight_at_first c, D.flip_over_self c]
  cases D.over c <;> norm_num

theorem timeVelocity_second_height (D : Diagram) (c : OrderedDouble D.curve) :
    timeVelocity D c c.val.2 2 = if D.over c then 1 else -1 := by
  change ((D.flip c).diagramHeight c.val.2 - D.diagramHeight c.val.2) / 2 = _
  rw [(D.flip c).diagramHeight_at_second c, D.diagramHeight_at_second c, D.flip_over_self c]
  cases D.over c <;> norm_num

/-- Independent planar projections together with a nonzero vertical vector give
an independent three-dimensional frame. -/
theorem linearIndependent_of_projection {a b v : Space}
    (hab : LinearIndependent ℝ ![PlanarLift.projection a, PlanarLift.projection b])
    (hv : PlanarLift.projection v = 0) (hv2 : v 2 ≠ 0) :
    LinearIndependent ℝ ![a, b, v] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hg' : g 0 • a + g 1 • b + g 2 • v = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hg
  have hp : g 0 • PlanarLift.projection a + g 1 • PlanarLift.projection b = 0 := by
    simpa [hv] using congrArg PlanarLift.projection hg'
  have hsmall : ∑ j : Fin 2, (![g 0, g 1] : Fin 2 → ℝ) j •
      ![PlanarLift.projection a, PlanarLift.projection b] j = 0 := by
    simpa [Fin.sum_univ_succ] using hp
  have hzero := Fintype.linearIndependent_iff.mp hab (![g 0, g 1] : Fin 2 → ℝ) hsmall
  have hg0 : g 0 = 0 := hzero 0
  have hg1 : g 1 = 0 := hzero 1
  have hvcoeff : g 2 * v 2 = 0 := by
    simpa [hg0, hg1] using congrFun hg' 2
  have hg2 : g 2 = 0 := (mul_eq_zero.mp hvcoeff).resolve_right hv2
  fin_cases i <;> assumption

/-- The two actual source derivatives and the actual relative time velocity
satisfy the event transversality condition in coordinate three-space. -/
theorem modelFrame_linearIndependent (D : Diagram) (c : OrderedDouble D.curve) :
    LinearIndependent ℝ
      ![branchTangent D c c.val.1, branchTangent D c c.val.2,
        timeVelocity D c c.val.1 - timeVelocity D c c.val.2] := by
  apply linearIndependent_of_projection
  · simpa only [projection_branchTangent] using D.transverse c
  · simp only [map_sub, projection_timeVelocity, sub_self]
  · change timeVelocity D c c.val.1 2 - timeVelocity D c c.val.2 2 ≠ 0
    rw [timeVelocity_first_height, timeVelocity_second_height]
    cases D.over c <;> norm_num

/-- The family lies in the actual standard three-sphere. -/
def family (D : Diagram) (c : OrderedDouble D.curve) (t : ℝ) (z : Circle) : KnotType.S3 :=
  SphereChart.embedding (modelFamily D c t z)

theorem family_contMDiff (D : Diagram) (c : OrderedDouble D.curve) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) (𝓡 3) ∞
      (fun p : ℝ × Circle => family D c p.1 p.2) :=
  SphereChart.embedding.contMDiff.comp (modelFamily_contMDiff D c)

theorem family_regular (D : Diagram) (c : OrderedDouble D.curve) (t : ℝ) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) (𝓡 3) (family D c t) z :=
  (SphereChart.embedding.isImmersion.isDiffImmersionAt (by simp) _).comp
    (modelFamily_regular D c t z)

theorem family_injective (D : Diagram) (c : OrderedDouble D.curve) {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (family D c t) :=
  SphereChart.embedding.isEmbedding.injective.comp (modelFamily_injective D c ht)

theorem family_double_point (D : Diagram) (c : OrderedDouble D.curve) :
    family D c 0 c.val.1 = family D c 0 c.val.2 :=
  congrArg SphereChart.embedding (modelFamily_double_point D c)

theorem family_only_double_pair (D : Diagram) (c : OrderedDouble D.curve)
    (x y : Circle) (hxy : x ≠ y) (heq : family D c 0 x = family D c 0 y) :
    (x = c.val.1 ∧ y = c.val.2) ∨ (x = c.val.2 ∧ y = c.val.1) :=
  modelFamily_only_double_pair D c x y hxy (SphereChart.embedding.isEmbedding.injective heq)

/-- Both branches use the derivative of the same chart at the same event point. -/
def tangentTransport (D : Diagram) (c : OrderedDouble D.curve) : Space →L[ℝ] AmbientFour :=
  fderiv ℝ (SphereChart.ambientMap SphereChart.northPole) (modelFamily D c 0 c.val.1)

private theorem ambientChart_hasFDerivAt (D : Diagram) (c : OrderedDouble D.curve) :
    HasFDerivAt (SphereChart.ambientMap SphereChart.northPole) (tangentTransport D c)
      (modelFamily D c 0 c.val.1) :=
  ((SphereChart.ambientMap_contDiff SphereChart.northPole).differentiable (by simp) _).hasFDerivAt

theorem firstTangent_hasDerivAt (D : Diagram) (c : OrderedDouble D.curve) :
    HasDerivAt (fun s : ℝ => (family D c 0 (sourceCurve c.val.1 s) : AmbientFour))
      (tangentTransport D c (branchTangent D c c.val.1)) 0 := by
  exact (ambientChart_hasFDerivAt D c).comp_hasDerivAt_of_eq 0
    (branchTangent_hasDerivAt D c c.val.1) (by simp)

theorem secondTangent_hasDerivAt (D : Diagram) (c : OrderedDouble D.curve) :
    HasDerivAt (fun s : ℝ => (family D c 0 (sourceCurve c.val.2 s) : AmbientFour))
      (tangentTransport D c (branchTangent D c c.val.2)) 0 := by
  exact (ambientChart_hasFDerivAt D c).comp_hasDerivAt_of_eq 0
    (branchTangent_hasDerivAt D c c.val.2)
      (by simpa only [sourceCurve_zero] using modelFamily_double_point D c)

theorem firstVelocity_hasDerivAt (D : Diagram) (c : OrderedDouble D.curve) :
    HasDerivAt (fun t : ℝ => (family D c t c.val.1 : AmbientFour))
      (tangentTransport D c (timeVelocity D c c.val.1)) 0 :=
  (ambientChart_hasFDerivAt D c).comp_hasDerivAt_of_eq 0
    (timeVelocity_hasDerivAt D c c.val.1) rfl

theorem secondVelocity_hasDerivAt (D : Diagram) (c : OrderedDouble D.curve) :
    HasDerivAt (fun t : ℝ => (family D c t c.val.2 : AmbientFour))
      (tangentTransport D c (timeVelocity D c c.val.2)) 0 :=
  (ambientChart_hasFDerivAt D c).comp_hasDerivAt_of_eq 0
    (timeVelocity_hasDerivAt D c c.val.2) (modelFamily_double_point D c)

theorem transportedFrame_linearIndependent (D : Diagram) (c : OrderedDouble D.curve) :
    LinearIndependent ℝ
      ![tangentTransport D c (branchTangent D c c.val.1),
        tangentTransport D c (branchTangent D c c.val.2),
        tangentTransport D c (timeVelocity D c c.val.1) -
          tangentTransport D c (timeVelocity D c c.val.2)] := by
  have h := SphereChart.ambientMap_fderiv_linearIndependent SphereChart.northPole
    (modelFamily D c 0 c.val.1) (modelFrame_linearIndependent D c)
  have heq : (fun i => fderiv ℝ (SphereChart.ambientMap SphereChart.northPole)
      (modelFamily D c 0 c.val.1)
      (![branchTangent D c c.val.1, branchTangent D c c.val.2,
        timeVelocity D c c.val.1 - timeVelocity D c c.val.2] i)) =
      ![tangentTransport D c (branchTangent D c c.val.1),
        tangentTransport D c (branchTangent D c c.val.2),
        tangentTransport D c (timeVelocity D c c.val.1) -
          tangentTransport D c (timeVelocity D c c.val.2)] := by
    funext i
    fin_cases i <;> simp [tangentTransport, map_sub]
  rwa [heq] at h

end DiagramSwitch
open DiagramSwitch

/-- Switching one independently specified planar crossing gives a fully
constructed generic regular self-intersection between actual smooth S³ knots. -/
def diagram_flip_homotopy (D : Diagram) (c : OrderedDouble D.curve) :
    CrossingHomotopy D.realization (D.flip c).realization where
  family := family D c
  smooth := family_contMDiff D c
  source z := by
    rw [Diagram.realization_apply]
    exact congrArg SphereChart.embedding (modelFamily_neg_one D c z)
  target z := by
    rw [Diagram.realization_apply]
    exact congrArg SphereChart.embedding (modelFamily_one D c z)
  regular t _ z := family_regular D c t z
  injective_off_event t _ ht := family_injective D c ht
  first := c.val.1
  second := c.val.2
  distinct := c.property.1
  double_point := family_double_point D c
  only_double_pair := family_only_double_pair D c
  firstCurve := sourceCurve c.val.1
  secondCurve := sourceCurve c.val.2
  firstCurve_smooth := sourceCurve_contMDiff c.val.1
  secondCurve_smooth := sourceCurve_contMDiff c.val.2
  firstCurve_zero := sourceCurve_zero c.val.1
  secondCurve_zero := sourceCurve_zero c.val.2
  firstTangent := tangentTransport D c (branchTangent D c c.val.1)
  secondTangent := tangentTransport D c (branchTangent D c c.val.2)
  firstVelocity := tangentTransport D c (timeVelocity D c c.val.1)
  secondVelocity := tangentTransport D c (timeVelocity D c c.val.2)
  firstTangent_deriv := firstTangent_hasDerivAt D c
  secondTangent_deriv := secondTangent_hasDerivAt D c
  firstVelocity_deriv := firstVelocity_hasDerivAt D c
  secondVelocity_deriv := secondVelocity_hasDerivAt D c
  transverse := transportedFrame_linearIndependent D c

/-- A single diagram flip is one edge of the previously defined geometric
crossing relation on actual smooth knot types. -/
theorem diagram_flip_crossing (D : Diagram) (c : OrderedDouble D.curve) :
    Crossing (KnotType.mk D.realization) (KnotType.mk (D.flip c).realization) :=
  Crossing.of_homotopy (diagram_flip_homotopy D c)

end KnotHolonomy.Unknotting.DiagramEquivalence



