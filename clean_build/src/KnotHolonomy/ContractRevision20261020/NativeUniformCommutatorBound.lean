import KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry
import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

/-! Uniform nonlinear curvature control in the original rank-two adjoint
fibers.  The constant is the norm of the actual model commutator; it is
transported through the prescribed unitary frames.  The final estimate is
for the single actualWeakCurvature built from a, da and Fref. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeUniformCommutatorBound
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeWeakCurvatureConstruction NativeAdjointChartIsometry

universe u v
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
variable (W : Type v) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]

local instance adjointNormedGroup : NormedAddCommGroup (AdjointFiber V) := inferInstance
local instance adjointNormedSpace : NormedSpace ℝ (AdjointFiber V) := inferInstance
local instance adjointEndNormedGroup :
    NormedAddCommGroup (AdjointFiber V →L[ℝ] AdjointFiber V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance adjointEndNormedSpace :
    NormedSpace ℝ (AdjointFiber V →L[ℝ] AdjointFiber V) :=
  ContinuousLinearMap.toNormedSpace
local instance adjointBilinearNormedGroup :
    NormedAddCommGroup (AdjointFiber V →L[ℝ] AdjointFiber V →L[ℝ] AdjointFiber V) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem norm_actualCommutator_le (A B : AdjointFiber V) :
    ‖actualCommutator V A B‖ ≤ ‖commutatorContinuous V‖ * ‖A‖ * ‖B‖ := by
  change ‖commutatorContinuous V A B‖ ≤ _
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg B))

/-- Actual composition commutes with the same frame conjugation in both slots. -/
theorem commutator_conjugation (U : V ≃ₗ[ℂ] W)
    (A B : AdjointFiber V) (A' B' : AdjointFiber W)
    (hA : (AdjointFiber.toEnd W A').toLinearMap =
      U.conj (AdjointFiber.toEnd V A).toLinearMap)
    (hB : (AdjointFiber.toEnd W B').toLinearMap =
      U.conj (AdjointFiber.toEnd V B).toLinearMap) :
    (AdjointFiber.toEnd W (actualCommutator W A' B')).toLinearMap =
      U.conj (AdjointFiber.toEnd V (actualCommutator V A B)).toLinearMap := by
  change (AdjointFiber.toEnd W A').toLinearMap.comp (AdjointFiber.toEnd W B').toLinearMap -
      (AdjointFiber.toEnd W B').toLinearMap.comp (AdjointFiber.toEnd W A').toLinearMap =
    U.conj ((AdjointFiber.toEnd V A).toLinearMap.comp (AdjointFiber.toEnd V B).toLinearMap -
      (AdjointFiber.toEnd V B).toLinearMap.comp (AdjointFiber.toEnd V A).toLinearMap)
  rw [hA, hB]
  ext x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, map_sub]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

def modelCommutatorBound : ℝ := ‖commutatorContinuous SU2Model‖

theorem modelCommutatorBound_nonneg : 0 ≤ modelCommutatorBound := by
  unfold modelCommutatorBound
  exact norm_nonneg _

theorem chart_actualCommutator (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet)
      (A B : Fiber E q),
    (trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq
        (actualCommutator (E.Fiber q) A B) =
      actualCommutator SU2Model
        ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq A)
        ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq B) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro hq A B
  have h := commutator_conjugation (E.Fiber q) SU2Model
    (J.unitaryFrame a q hq).toLinearEquiv A B _ _
    (chart_toEnd_eq_conjugation E J a q hq A)
    (chart_toEnd_eq_conjugation E J a q hq B)
  have ht := chart_toEnd_eq_conjugation E J a q hq
    (actualCommutator (E.Fiber q) A B)
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : SU2Model →ₗ[ℂ] SU2Model => L x) (ht.trans h.symm)

include J in
/-- A single finite constant works in every original fiber and every point. -/
theorem norm_actualCommutator_fiber_le (q : ASDGeometry.Complement G)
    (A B : Fiber E q) :
    ‖actualCommutator (E.Fiber q) A B‖ ≤ modelCommutatorBound * ‖A‖ * ‖B‖ := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  let hq := mem_baseSet_trivializationAt AdjointModel (Fiber E) q
  calc
    _ = ‖(trivializationAt AdjointModel (Fiber E) q).continuousLinearEquivAt ℝ q hq
        (actualCommutator (E.Fiber q) A B)‖ :=
      (continuousLinearEquivAt_norm E J q q hq _).symm
    _ = ‖actualCommutator SU2Model
        ((trivializationAt AdjointModel (Fiber E) q).continuousLinearEquivAt ℝ q hq A)
        ((trivializationAt AdjointModel (Fiber E) q).continuousLinearEquivAt ℝ q hq B)‖ := by
      rw [chart_actualCommutator]
    _ ≤ modelCommutatorBound *
        ‖(trivializationAt AdjointModel (Fiber E) q).continuousLinearEquivAt ℝ q hq A‖ *
        ‖(trivializationAt AdjointModel (Fiber E) q).continuousLinearEquivAt ℝ q hq B‖ :=
      norm_actualCommutator_le SU2Model _ _
    _ = _ := by rw [continuousLinearEquivAt_norm, continuousLinearEquivAt_norm]

include J in
/-- The actual physical curvature has its linear derivative terms and the
quadratic connection term, with one constant independent of the base point. -/
theorem actualWeakCurvature_norm_bound
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (X Y : TangentSpace (𝓡 4) q),
    ‖actualWeakCurvature E a da Fref q ![X, Y]‖ ≤
      ‖Fref q ![X, Y]‖ + ‖da q ![X, Y]‖ + ‖da q ![Y, X]‖ +
        modelCommutatorBound * ‖a q ![X]‖ * ‖a q ![Y]‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X Y
  simp only [actualWeakCurvature, ContinuousAlternatingMap.add_apply,
    antisymmetricDerivative_apply, connectionCommutator_apply]
  have hlin : ‖Fref q ![X, Y] + (da q ![X, Y] - da q ![Y, X])‖ ≤
      ‖Fref q ![X, Y]‖ + ‖da q ![X, Y]‖ + ‖da q ![Y, X]‖ := by
    exact (norm_add_le _ _).trans (by
      have hsub := norm_sub_le (da q ![X, Y]) (da q ![Y, X])
      linarith)
  exact (norm_add_le _ _).trans (add_le_add hlin
    (norm_actualCommutator_fiber_le E J q (a q ![X]) (a q ![Y])))

#print axioms norm_actualCommutator_fiber_le
#print axioms actualWeakCurvature_norm_bound

end KnotHolonomy.ContractRevision20261020.NativeUniformCommutatorBound
