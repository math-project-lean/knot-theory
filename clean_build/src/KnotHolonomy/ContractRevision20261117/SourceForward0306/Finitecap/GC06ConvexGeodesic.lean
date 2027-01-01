import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06UniformHessian
import Mathlib.Analysis.Convex.Deriv
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m}
theorem hessian_geodesic_convex (F : Phase m → ℝ) (p : Coord m) (Y : ℝ → Phase m)
    (a b : ℝ) (eq : ∀ t ∈ Icc a b, HasDerivAt Y (spray g (Y t)) t)
    (reg : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ F (p,(Y t).1))
    (pos : ∀ t ∈ Icc a b, 0 ≤ geodesicHessian g F (p,(Y t).1) (Y t).2) :
    ConvexOn ℝ (Icc a b) (fun t => F (p,(Y t).1)) := by
  let P := fun t => (p,(Y t).1)
  let V := fun t => ((0:Coord m),(Y t).2)
  let f' := fun t => fderiv ℝ F (P t) (V t)
  let f'' := fun t => geodesicHessian g F (P t) (Y t).2
  have dP (t) (ht : t ∈ Icc a b) : HasDerivAt P (V t) t := (hasDerivAt_const t p).prodMk (eq t ht).fst
  have df (t) (ht : t ∈ Icc a b) : HasDerivAt (fun u => F (P u)) (f' t) t :=
    ((reg t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dP t ht)
  have ddf (t) (ht : t ∈ Icc a b) : HasDerivAt f' (f'' t) t := by
    have vd : HasDerivAt V ((0:Coord m),acceleration g (Y t).1 (Y t).2) t :=
      (hasDerivAt_const t (0:Coord m)).prodMk (eq t ht).snd
    have d := (((reg t ht).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dP t ht)
    exact d.clm_apply vd
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Icc a b)
  · exact fun t ht => (df t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (df t (interior_subset ht)).hasDerivWithinAt
  · exact fun t ht => (ddf t (interior_subset ht)).hasDerivWithinAt
  · exact fun t ht => pos t (interior_subset ht)
#print axioms hessian_geodesic_convex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
