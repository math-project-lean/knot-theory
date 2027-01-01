import KnotHolonomy.ProofPlan.W03_06.Contract

/-! Intrinsic trace estimates for the same actual su(2)-valued curvature F.
These estimates preserve the original normalized Frobenius norm and the
original six-shuffle trace. No matrix carrier or assigned energy is used. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.FullContracts20261013
open ASDAdjoint

universe u
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

def realTraceProduct (A B : AdjointFiber V) : ℝ :=
  (LinearMap.trace ℂ V
    ((AdjointFiber.toEnd V A).toLinearMap.comp (AdjointFiber.toEnd V B).toLinearMap)).re

/-- The original su(2) normalization is negative one-half of the trace. -/
theorem realTraceProduct_eq (A B : AdjointFiber V) :
    realTraceProduct V A B = -2 * ⟪A, B⟫_ℝ := by
  have hskew : (AdjointFiber.toEnd V A).adjoint = -(AdjointFiber.toEnd V A) := by
    have h := (skewAdjoint.mem_iff).mp A.property.1
    exact h
  have hcomp :
      (((AdjointFiber.toEnd V A).adjoint.comp (AdjointFiber.toEnd V B)).toLinearMap) =
        -((AdjointFiber.toEnd V A).toLinearMap.comp (AdjointFiber.toEnd V B).toLinearMap) := by
    rw [hskew]
    rfl
  have hinner := FrobeniusEnd.inner_eq_trace V A.val B.val
  change inner ℂ A.val B.val = (1 / 2 : ℂ) *
    LinearMap.trace ℂ V
      (((AdjointFiber.toEnd V A).adjoint.comp (AdjointFiber.toEnd V B)).toLinearMap) at hinner
  rw [hcomp, map_neg] at hinner
  have hreal : ⟪A, B⟫_ℝ = (-1 / 2 : ℝ) * realTraceProduct V A B := by
    change (inner ℂ A.val B.val).re = _
    rw [hinner]
    norm_num [realTraceProduct, Complex.mul_re]
  linarith

theorem abs_realTraceProduct_le (A B : AdjointFiber V) :
    |realTraceProduct V A B| ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  calc
    _ = 2 * |⟪A, B⟫_ℝ| := by rw [realTraceProduct_eq, abs_mul]; norm_num
    _ ≤ 2 * (‖A‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm A B) (by norm_num)
    _ ≤ _ := by nlinarith [sq_nonneg (‖A‖ - ‖B‖)]

theorem complementary_norm_sum (A : Fin 6 → AdjointFiber V) :
    (∑ i : Fin 6, ‖A (ASDGeometry.complementaryPair i)‖ ^ 2) =
      ∑ i : Fin 6, ‖A i‖ ^ 2 := by
  simp [ASDGeometry.complementaryPair, Fin.sum_univ_succ]
  ring

theorem abs_sixTrace_le (A : Fin 6 → AdjointFiber V) :
    |∑ i : Fin 6, realTraceProduct V (A i) (A (ASDGeometry.complementaryPair i))| ≤
      2 * ∑ i : Fin 6, ‖A i‖ ^ 2 := by
  calc
    _ ≤ ∑ i : Fin 6, |realTraceProduct V (A i) (A (ASDGeometry.complementaryPair i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 6, (‖A i‖ ^ 2 + ‖A (ASDGeometry.complementaryPair i)‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => abs_realTraceProduct_le V _ _)
    _ = _ := by rw [Finset.sum_add_distrib, complementary_norm_sum]; ring

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

/-- Each value is evaluated on the original preferred tangent frame of F. -/
def actualCurvatureSix (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    Fin 6 → ASDAdjoint.Fiber E q :=
  fun i => F q ![ASDGeometry.tangentFrame G q (ASDGeometry.pairFirst i),
    ASDGeometry.tangentFrame G q (ASDGeometry.pairSecond i)]

theorem traceWedgeCoefficient_eq_six (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    ASDClosedGraph.traceWedgeCoefficient E F q =
      ∑ i : Fin 6, realTraceProduct (E.Fiber q) (actualCurvatureSix E F q i)
        (actualCurvatureSix E F q (ASDGeometry.complementaryPair i)) := by
  simp only [ASDClosedGraph.traceWedgeCoefficient, actualCurvatureSix, realTraceProduct,
    Fin.sum_univ_succ, Complex.add_re, Complex.zero_re] <;> rfl

/-- A pointwise bound on the literal physical trace used by kappa. -/
theorem abs_traceWedgeCoefficient_le (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    |ASDClosedGraph.traceWedgeCoefficient E F q| ≤
      2 * ∑ i : Fin 6, ‖actualCurvatureSix E F q i‖ ^ 2 := by
  rw [traceWedgeCoefficient_eq_six]
  exact abs_sixTrace_le (E.Fiber q) (actualCurvatureSix E F q)

#print axioms realTraceProduct_eq
#print axioms abs_traceWedgeCoefficient_le

end KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
