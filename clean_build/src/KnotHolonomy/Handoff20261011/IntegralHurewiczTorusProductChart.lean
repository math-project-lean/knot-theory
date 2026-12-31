import KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.LinearAlgebra.Determinant

/-!
# The literal ordered product-chart atlas of the original torus

The charts use the original two period-one quotient clocks in their original
order. The inverse is exactly the quotient map on each coordinate. Every point
is covered, and every actual transition has identity derivative and positive
determinant. These statements establish the concrete positive product-chart
geometry; comparison of the native local image of the fixed `B - A` homology
class with the independently positive plane class remains a separate proof.

-/
noncomputable section
open AddCommGroup Filter Set
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczTorusProductChart
open TargetLinkingGaussMap (LoopCircle Torus)
open IntegralTorusGaussCycle
open KnotHolonomy.Topology.SingularLoopClass

/-- The actual inverse quotient-coordinate charts, preserving both clock orders. -/
def torusProductChartZ (a b : ℝ) : OpenPartialHomeomorph Torus (ℝ × ℝ) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm.prod
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) b).symm

theorem torusProductChartZ_source (a b : ℝ) :
    (torusProductChartZ a b).source =
      {q : Torus | q.1 ≠ (a : LoopCircle) ∧ q.2 ≠ (b : LoopCircle)} := rfl

theorem torusProductChartZ_target (a b : ℝ) :
    (torusProductChartZ a b).target = Ioo a (a + 1) ×ˢ Ioo b (b + 1) := rfl

/-- This is the original ordered product quotient, including outside the target. -/
theorem torusProductChartZ_symm_apply (a b : ℝ) (z : ℝ × ℝ) :
    (torusProductChartZ a b).symm z = ((z.1 : LoopCircle), (z.2 : LoopCircle)) := rfl

theorem torusProductChartZ_apply_quotient (a b s t : ℝ)
    (hs : s ∈ Ioo a (a + 1)) (ht : t ∈ Ioo b (b + 1)) :
    torusProductChartZ a b ((s : LoopCircle), (t : LoopCircle)) = (s, t) := by
  have hst : (s, t) ∈ (torusProductChartZ a b).target := ⟨hs, ht⟩
  exact (torusProductChartZ a b).right_inv hst

/-- Every original torus point admits these same actual quotient charts. -/
theorem torusProductChartZ_covers (q : Torus) :
    ∃ a b : ℝ, q ∈ (torusProductChartZ a b).source := by
  let s : ℝ := AddCircle.equivIco (1 : ℝ) 0 q.1
  let t : ℝ := AddCircle.equivIco (1 : ℝ) 0 q.2
  have hs : (s : LoopCircle) = q.1 := AddCircle.coe_equivIco
  have ht : (t : LoopCircle) = q.2 := AddCircle.coe_equivIco
  refine ⟨s - 1 / 2, t - 1 / 2, ?_⟩
  change q.1 ≠ ((s - 1 / 2 : ℝ) : LoopCircle) ∧
    q.2 ≠ ((t - 1 / 2 : ℝ) : LoopCircle)
  constructor
  · have hmem : s ∈ Ioo (s - 1 / 2) (s - 1 / 2 + 1) := by
      constructor <;> linarith
    have h := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (s - 1 / 2)).map_source hmem
    change (s : LoopCircle) ≠ ((s - 1 / 2 : ℝ) : LoopCircle) at h
    simpa only [hs] using h
  · have hmem : t ∈ Ioo (t - 1 / 2) (t - 1 / 2 + 1) := by
      constructor <;> linarith
    have h := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (t - 1 / 2)).map_source hmem
    change (t : LoopCircle) ≠ ((t - 1 / 2 : ℝ) : LoopCircle) at h
    simpa only [ht] using h

/-- The real lift appearing in the actual chart transition. -/
def quotientCoordinateZ (a x : ℝ) : ℝ :=
  AddCircle.equivIco (1 : ℝ) a (x : LoopCircle)

/-- Its derivative is produced by the locally constant integer quotient. -/
theorem quotientCoordinateZ_hasFDerivAt (a x : ℝ)
    (hx : (x : LoopCircle) ≠ (a : LoopCircle)) :
    HasFDerivAt (quotientCoordinateZ a) (ContinuousLinearMap.id ℝ ℝ) x := by
  have hmod : ¬x ≡ a [PMOD (1 : ℝ)] := not_modEq_iff_ne_mod_zmultiples.mpr hx
  have he := eventuallyEq_toIcoDiv_nhds (show (0 : ℝ) < 1 by norm_num) a hmod
  apply (hasFDerivAt_sub_const
    ((toIcoDiv (show (0 : ℝ) < 1 by norm_num) a x) • (1 : ℝ))).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  change y - toIcoDiv (show (0 : ℝ) < 1 by norm_num) a y • (1 : ℝ) =
    y - toIcoDiv (show (0 : ℝ) < 1 by norm_num) a x • (1 : ℝ)
  rw [hy]

/-- Literal composition of two original product charts, before any homology map. -/
theorem torusProductChartZ_transition_apply (a b c d : ℝ) (z : ℝ × ℝ) :
    torusProductChartZ c d ((torusProductChartZ a b).symm z) =
      (quotientCoordinateZ c z.1, quotientCoordinateZ d z.2) := rfl

theorem torusProductChartZ_transition_hasFDerivAt (a b c d : ℝ) (q : Torus)
    (hab : q ∈ (torusProductChartZ a b).source)
    (hcd : q ∈ (torusProductChartZ c d).source) :
    HasFDerivAt (fun z => torusProductChartZ c d ((torusProductChartZ a b).symm z))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (torusProductChartZ a b q) := by
  let z := torusProductChartZ a b q
  have hi := (torusProductChartZ a b).left_inv hab
  have hz : ((z.1 : LoopCircle), (z.2 : LoopCircle)) = q := hi
  have hc : (z.1 : LoopCircle) ≠ (c : LoopCircle) := by
    have hz1 : (z.1 : LoopCircle) = q.1 := congrArg Prod.fst hz
    rw [hz1]
    exact hcd.1
  have hd : (z.2 : LoopCircle) ≠ (d : LoopCircle) := by
    have hz2 : (z.2 : LoopCircle) = q.2 := congrArg Prod.snd hz
    rw [hz2]
    exact hcd.2
  have h := HasFDerivAt.prodMap z (quotientCoordinateZ_hasFDerivAt c z.1 hc)
    (quotientCoordinateZ_hasFDerivAt d z.2 hd)
  convert h using 1
  · funext w
    exact torusProductChartZ_transition_apply a b c d w
  · apply ContinuousLinearMap.ext
    intro w
    rfl

/-- The determinant of the actual transition derivative is positive one. -/
theorem torusProductChartZ_transition_det (a b c d : ℝ) (q : Torus)
    (hab : q ∈ (torusProductChartZ a b).source)
    (hcd : q ∈ (torusProductChartZ c d).source) :
    LinearMap.det (fderiv ℝ
      (fun z => torusProductChartZ c d ((torusProductChartZ a b).symm z))
      (torusProductChartZ a b q)).toLinearMap = 1 := by
  rw [(torusProductChartZ_transition_hasFDerivAt a b c d q hab hcd).fderiv]
  exact LinearMap.det_id

/-- The fixed A triangle still has exactly its original two ordered clocks. -/
theorem torusSimplexA_quotient_coordinates (p : Convexity.StdSimplex ℝ (Fin 3)) :
    torusSquare (triangleSquareA p) =
      ((p.weights 2 : LoopCircle), ((p.weights 1 + p.weights 2 : ℝ) : LoopCircle)) := rfl

/-- The fixed B triangle retains the ordered lower/right square parametrization. -/
theorem torusSimplexB_quotient_coordinates (p : Convexity.StdSimplex ℝ (Fin 3)) :
    torusSquare (triangleSquareB p) =
      (((p.weights 1 + p.weights 2 : ℝ) : LoopCircle), (p.weights 2 : LoopCircle)) := rfl

end KnotHolonomy.Handoff20261011.IntegralHurewiczTorusProductChart
