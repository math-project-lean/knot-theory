import KnotHolonomy.ContractRevision20261020.NativeTensorSlotCancellation
import KnotHolonomy.ContractRevision20261020.NativeTensorialContinuousMultilinear

/-! The SAME original covariantStep is an actual continuous multilinear
tensor. Every field slot is tensorial and the constructed tensor agrees with
the original expression on every genuinely differentiable actual field family,
including the literal preferred native extensions defining jetAt. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

theorem nativeCovariantStep_eq_action {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (Z : Fin (p + 1) → VectorField (n := n) (M := M)) (q : M) :
    covariantStep F g A p (fun Y x => a x (fun j => Y j x)) Z q =
      nativeTensorStepAction F g A a (Z 0) (fun j => Z j.succ) q := by
  simp only [covariantStep, nativeTensorStepAction, nativeFieldEvaluation_update]

/-- Tensoriality of every field slot of the original covariantStep. -/
theorem nativeCovariantStep_tensorialAt_slots {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (q : M)
    (Z : Fin (p + 1) → VectorField (n := n) (M := M))
    (hZ : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Z j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (slot : Fin (p + 1)) :
    TensorialAt (𝓡 n) (Model n)
      (fun X => covariantStep F g A p (fun Y x => a x (fun j => Y j x))
        (Function.update Z slot X) q) q := by
  classical
  refine Fin.cases ?_ (fun i => ?_) slot
  · have heq : (fun X => covariantStep F g A p (fun Y x => a x (fun j => Y j x))
        (Function.update Z 0 X) q) =
        (fun X => nativeTensorStepAction F g A a X (fun j => Z j.succ) q) := by
      funext X
      have htail : (fun j : Fin p => Function.update Z 0 X j.succ) = (fun j => Z j.succ) := by
        funext j
        exact Function.update_of_ne (Fin.succ_ne_zero j) X Z
      rw [nativeCovariantStep_eq_action, Function.update_self, htail]
    rw [heq]
    exact nativeTensorStepAction_tensorial_direction F g A a (fun j => Z j.succ) q
  · have heq : (fun X => covariantStep F g A p (fun Y x => a x (fun j => Y j x))
        (Function.update Z i.succ X) q) =
        (fun X => nativeTensorStepAction F g A a (Z 0)
          (Function.update (fun j => Z j.succ) i X) q) := by
      funext X
      have htail : (fun j : Fin p => Function.update Z i.succ X j.succ) =
          Function.update (fun j => Z j.succ) i X := by
        funext j
        by_cases hj : j = i
        · subst j
          simp only [Function.update_self]
        · have hs : j.succ ≠ i.succ := fun h => hj (Fin.succ_injective p h)
          simp only [Function.update_of_ne hs, Function.update_of_ne hj]
      rw [nativeCovariantStep_eq_action, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)), htail]
    rw [heq]
    exact nativeTensorStepAction_tensorial_oldSlot F g A a ha (Z 0)
      (fun j => Z j.succ) i q (fun j => hZ j.succ)

/-- The actual continuous multilinear tensor of the original covariantStep.
Its values are defined by the SAME native tangent extensions as jetAt. -/
def nativeCovariantTensor {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) :
    Tensor (n := n) (V := V) (p + 1) := fun q =>
  nativeTensorialContinuousMultilinearMap q
    (fun Z => covariantStep F g A p (fun Y x => a x (fun j => Y j x)) Z q)
    (nativeCovariantStep_tensorialAt_slots F g A a ha q)

theorem nativeCovariantTensor_on_differentiable_fields {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (X : Fin (p + 1) → VectorField (n := n) (M := M)) (q : M)
    (hX : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, X j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    nativeCovariantTensor F g A a ha q (fun j => X j q) =
      covariantStep F g A p (fun Y x => a x (fun j => Y j x)) X q :=
  nativeTensorialContinuousMultilinearMap_apply q _
    (nativeCovariantStep_tensorialAt_slots F g A a ha q) X hX

/-- Agreement with the original first jet holds on the identical actual
tangent values and identical preferred native extensions. -/
theorem nativeCovariantTensor_eq_jetAt_one {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (q : M) (v : Fin (p + 1) → TangentSpace (𝓡 n) q) :
    nativeCovariantTensor F g A a ha q v = jetAt F g A a 1 q v := rfl

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
