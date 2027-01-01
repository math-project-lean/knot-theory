import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

/-!
Exact moving-slot calculus for the original I02 ordered covariant tensor.
Every old covector slot contributes its genuine derivative and Christoffel
term. Their cancellation leaves the derivative-slot-first I02 expression.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedMovingSlots
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

universe u v
variable {d q : ℕ} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fderiv_movingEvaluation
    (T : NativeE d → NativeOrdered d q V) (Y : Fin q → NativeE d → NativeE d)
    (x v : NativeE d) (hT : DifferentiableAt ℝ T x)
    (hY : ∀ j, DifferentiableAt ℝ (Y j) x) :
    fderiv ℝ (fun y => T y (fun j => Y j y)) x v =
      (fderiv ℝ T x v) (fun j => Y j x) +
        ∑ j, T x (Function.update (fun i => Y i x) j (fderiv ℝ (Y j) x v)) := by
  have h := (hT.hasFDerivAt.continuousMultilinearMap_apply
    (fun j => (hY j).hasFDerivAt)).fderiv
  have hv := congrArg (fun D : NativeE d →L[ℝ] V => D v) h
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    sum_apply, ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply] using hv

variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {F : A.Chart → Type v} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

/-- The coefficient connection on the moving contraction, minus the full
LC derivative of each moving old slot, is exactly the original I02 tensor.
No differentiability of a covariant jet is assumed beyond its proved local
tensor smoothness, and no tangent slot is silently omitted. -/
theorem orderedCovariantTensor_moving_slots
    (C : LocalConnectionCoefficients A F) (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension q (F i))
    (Y : Fin q → A.Model → A.Model) (x v : A.Model)
    (hT : DifferentiableAt ℝ T x) (hY : ∀ j, DifferentiableAt ℝ (Y j) x) :
    orderedCovariantTensor C i T x (Fin.cons v (fun j => Y j x)) =
      fderiv ℝ (fun y => T y (fun j => Y j y)) x v +
        C.coefficient i x v (T x (fun j => Y j x)) -
        ∑ j : Fin q, T x (Function.update (fun k => Y k x) j
          (fderiv ℝ (Y j) x v + C.christoffel i x v (Y j x))) := by
  have h := orderedCovariantTensor_eq_readout C i T x hT (Fin.cons v (fun j => Y j x))
  change orderedCovariantTensor C i T x (Fin.cons v (fun j => Y j x)) =
    fderiv ℝ (fun y => T y (fun j => Y j x)) x v +
      C.coefficient i x v (T x (fun j => Y j x)) -
      ∑ j : Fin q, T x (Function.update (fun k => Y k x) j
        (C.christoffel i x v (Y j x))) at h
  rw [h, fderiv_movingEvaluation T Y x v hT hY,
    fderiv_orderedEvaluation T x (fun j => Y j x) hT]
  simp only [ContinuousLinearMap.comp_apply, orderedEvaluation_apply,
    ContinuousMultilinearMap.map_update_add, Finset.sum_add_distrib]
  abel

#print axioms fderiv_movingEvaluation
#print axioms orderedCovariantTensor_moving_slots

end KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedMovingSlots
