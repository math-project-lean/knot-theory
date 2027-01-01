import KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds

/-! Every original adjoint bundle chart is an isometry for the actual
normalized Frobenius norm.  This follows from its required unitary-frame
conjugation formula, not from any extra bundle metric or regularity axiom. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry
open KnotHolonomy.FullContracts20261013
open ASDAdjoint NativeCurvatureTraceBounds

universe u v
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
variable (W : Type v) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]

/-- The trace product of the same actual endomorphisms is unchanged by
simultaneous conjugation.  Both arguments use the same equivalence. -/
theorem realTraceProduct_conjugation (U : V ≃ₗ[ℂ] W)
    (A B : AdjointFiber V) (A' B' : AdjointFiber W)
    (hA : (AdjointFiber.toEnd W A').toLinearMap =
      U.conj (AdjointFiber.toEnd V A).toLinearMap)
    (hB : (AdjointFiber.toEnd W B').toLinearMap =
      U.conj (AdjointFiber.toEnd V B).toLinearMap) :
    realTraceProduct W A' B' = realTraceProduct V A B := by
  have hc : (AdjointFiber.toEnd W A').toLinearMap.comp
      (AdjointFiber.toEnd W B').toLinearMap =
      U.conj ((AdjointFiber.toEnd V A).toLinearMap.comp
        (AdjointFiber.toEnd V B).toLinearMap) := by
    rw [hA, hB]
    ext x
    simp only [LinearEquiv.conj_apply_apply, LinearMap.comp_apply,
      LinearEquiv.symm_apply_apply]
  unfold realTraceProduct
  rw [hc, LinearMap.trace_conj']

theorem inner_eq_of_conjugation (U : V ≃ₗ[ℂ] W)
    (A B : AdjointFiber V) (A' B' : AdjointFiber W)
    (hA : (AdjointFiber.toEnd W A').toLinearMap =
      U.conj (AdjointFiber.toEnd V A).toLinearMap)
    (hB : (AdjointFiber.toEnd W B').toLinearMap =
      U.conj (AdjointFiber.toEnd V B).toLinearMap) :
    ⟪A', B'⟫_ℝ = ⟪A, B⟫_ℝ := by
  have h := realTraceProduct_conjugation V W U A B A' B' hA hB
  rw [realTraceProduct_eq, realTraceProduct_eq] at h
  linarith

theorem norm_eq_of_conjugation (U : V ≃ₗ[ℂ] W)
    (A : AdjointFiber V) (A' : AdjointFiber W)
    (hA : (AdjointFiber.toEnd W A').toLinearMap =
      U.conj (AdjointFiber.toEnd V A).toLinearMap) :
    ‖A'‖ = ‖A‖ := by
  have h := inner_eq_of_conjugation V W U A A A' A' hA hA
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg A, norm_nonneg A']

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

theorem chart_toEnd_eq_conjugation (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet)
      (T : Fiber E q),
    (AdjointFiber.toEnd SU2Model
      ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T)).toLinearMap =
      (J.unitaryFrame a q hq).toLinearEquiv.conj
        (AdjointFiber.toEnd (E.Fiber q) T).toLinearMap := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro hq T
  rw [J.frame_conjugation]
  ext x
  rfl

/-- The prescribed adjoint chart preserves the original real fiber pairing. -/
theorem continuousLinearEquivAt_inner (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet)
      (T S : Fiber E q),
    ⟪(trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T,
      (trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq S⟫_ℝ =
      ⟪T, S⟫_ℝ := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro hq T S
  exact inner_eq_of_conjugation (E.Fiber q) SU2Model (J.unitaryFrame a q hq).toLinearEquiv
    T S _ _ (chart_toEnd_eq_conjugation E J a q hq T)
      (chart_toEnd_eq_conjugation E J a q hq S)

/-- Exact norm preservation in every fixed original chart, throughout its base set. -/
theorem continuousLinearEquivAt_norm (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet)
      (T : Fiber E q),
    ‖(trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T‖ = ‖T‖ := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro hq T
  exact norm_eq_of_conjugation (E.Fiber q) SU2Model (J.unitaryFrame a q hq).toLinearEquiv
    T _ (chart_toEnd_eq_conjugation E J a q hq T)

/-- The same chart map, bundled without altering its value or fiber metric. -/
def chartIsometry (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (_hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet),
      Fiber E q ≃ₗᵢ[ℝ] AdjointModel := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro hq
  exact {
    toLinearEquiv :=
      ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq).toLinearEquiv
    norm_map' := continuousLinearEquivAt_norm E J a q hq }

@[simp] theorem chartIsometry_apply (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet)
      (T : Fiber E q),
    chartIsometry E J a q hq T =
      (trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro hq T
  rfl

#print axioms realTraceProduct_conjugation
#print axioms continuousLinearEquivAt_norm
#print axioms chartIsometry

end KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry
