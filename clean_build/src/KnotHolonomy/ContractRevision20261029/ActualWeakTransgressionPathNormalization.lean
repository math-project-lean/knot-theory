import KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionThreeForm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Exact coefficient normalization against the original native weak-curvature
polynomial.  Its commutator two-form evaluates to [a(X),a(Y)] without an
extra factor of two.  Consequently the genuine path F_t of that original
polynomial is Fref + t Alt(Da) + t^2 Q(a), and the three-form constructed
here is exactly 2 integral_0^1 tr(a wedge F_t) dt.

This is a path-integral identity for the actual tensors.  The weak exterior
derivative identity and global Stokes theorem are still separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionPathNormalization
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionThreeForm

universe u v
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

theorem actualCommutator_smul_both (t : ℝ) (A B : AdjointFiber V) :
    actualCommutator V (t • A) (t • B) = t ^ 2 • actualCommutator V A B := by
  calc
    _ = t • (t • actualCommutator V A B) := by
      change (commutatorContinuous V (t • A)) (t • B) = _
      simp only [map_smul, ContinuousLinearMap.smul_apply]
      rfl
    _ = _ := by rw [smul_smul, pow_two]

theorem traceOneTwoWedge_add
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (B C : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) :
    traceOneTwoWedge V a (B + C) = traceOneTwoWedge V a B + traceOneTwoWedge V a C := by
  ext w
  simp only [traceOneTwoWedge_apply, ContinuousAlternatingMap.add_apply,
    realTraceProduct_eq, inner_add_right]
  ring

theorem traceOneTwoWedge_smul
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (B : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) (t : ℝ) :
    traceOneTwoWedge V a (t • B) = t • traceOneTwoWedge V a B := by
  ext w
  simp only [traceOneTwoWedge_apply, ContinuousAlternatingMap.smul_apply,
    realTraceProduct_eq, real_inner_smul_right, smul_eq_mul]
  ring

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)

/-- Scaling the literal original weak-curvature polynomial gives the
quadratic path used in relative Chern--Weil transgression. -/
theorem actualWeakCurvature_parameter
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) (t : ℝ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    actualWeakCurvature E (t • a) (t • da) Fref q =
      Fref q + t • antisymmetricDerivative (E.Fiber q) (da q) +
        t ^ 2 • connectionCommutator (E.Fiber q) (a q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  ext w
  have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [hw]
  simp only [actualWeakCurvature, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, antisymmetricDerivative_apply,
    connectionCommutator_apply, Pi.smul_apply, ContinuousMultilinearMap.smul_apply,
    actualCommutator_smul_both, smul_sub]

/-- The same three-form can be written using the actual total curvature,
with no separate continuity requirement on the first-jet representative.
This equality is of genuine alternating forms, before any regularization
or almost-everywhere replacement of the same curvature class. -/
theorem relativeTransgressionThreeForm_eq_actualCurvature
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
      inferInstanceAs (NormedAddCommGroup (Model 4))
    letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
      inferInstanceAs (NormedSpace ℝ (Model 4))
    relativeTransgressionThreeForm E a da Fref q =
      traceOneTwoWedge (E.Fiber q) (a q)
        (actualWeakCurvature E a da Fref q + Fref q) -
      (1 / 3 : ℝ) • traceOneTwoWedge (E.Fiber q) (a q)
        (connectionCommutator (E.Fiber q) (a q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  ext w
  simp only [relativeTransgressionThreeForm, actualWeakCurvature, traceOneTwoWedge_add,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- The coefficient 2/3 is forced by integration of the actual quadratic
native curvature path, rather than chosen by a naming convention. -/
theorem relativeTransgressionThreeForm_eq_pathIntegral
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
      inferInstanceAs (NormedAddCommGroup (Model 4))
    letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
      inferInstanceAs (NormedSpace ℝ (Model 4))
    ∀ w : Fin 3 → TangentSpace (𝓡 4) q,
    relativeTransgressionThreeForm E a da Fref q w =
      2 * ∫ t in (0 : ℝ)..1, traceOneTwoWedge (E.Fiber q) (a q)
        (actualWeakCurvature E (t • a) (t • da) Fref q) w := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  intro w
  let R := traceOneTwoWedge (E.Fiber q) (a q) (Fref q) w
  let D := traceOneTwoWedge (E.Fiber q) (a q)
    (antisymmetricDerivative (E.Fiber q) (da q)) w
  let Q := traceOneTwoWedge (E.Fiber q) (a q)
    (connectionCommutator (E.Fiber q) (a q)) w
  have hpath (t : ℝ) : traceOneTwoWedge (E.Fiber q) (a q)
      (actualWeakCurvature E (t • a) (t • da) Fref q) w = R + t * D + t ^ 2 * Q := by
    rw [actualWeakCurvature_parameter, traceOneTwoWedge_add, traceOneTwoWedge_add,
      traceOneTwoWedge_smul, traceOneTwoWedge_smul]
    rfl
  have hR : IntervalIntegrable (fun _ : ℝ => R) volume 0 1 :=
    intervalIntegrable_const
  have hD : IntervalIntegrable (fun t : ℝ => t * D) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hQ : IntervalIntegrable (fun t : ℝ => t ^ 2 * Q) volume 0 1 :=
    ((continuous_id.pow 2).mul continuous_const).intervalIntegrable _ _
  calc
    _ = 2 * R + D + (2 / 3 : ℝ) * Q := rfl
    _ = 2 * ∫ t in (0 : ℝ)..1, R + t * D + t ^ 2 * Q := by
      rw [intervalIntegral.integral_add (hR.add hD) hQ,
        intervalIntegral.integral_add hR hD]
      simp only [intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
        integral_id, integral_pow]
      norm_num
      ring
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      exact (hpath t).symm

#print axioms actualCommutator_smul_both
#print axioms actualWeakCurvature_parameter
#print axioms relativeTransgressionThreeForm_eq_actualCurvature
#print axioms relativeTransgressionThreeForm_eq_pathIntegral
end KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionPathNormalization
end
