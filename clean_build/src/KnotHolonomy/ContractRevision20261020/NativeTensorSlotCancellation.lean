import KnotHolonomy.ContractRevision20261020.NativeTensorSlotConnection
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeLeviCivitaRules

/-! The old field slots of the SAME original tensor covariantStep are
tensorial. The derivative of a varying scalar cancels between the actual
native A term and exactly one actual LC correction, with the same tensor
and same field family throughout. -/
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
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

/-- The literal LC correction sum in the original covariantStep. -/
def nativeTensorLCCorrection {p : ℕ} (g : SmoothMetric (n := n) M)
    (a : Tensor (n := n) (V := V) p) (X : VectorField (n := n) (M := M))
    (Y : Fin p → VectorField (n := n) (M := M)) (q : M) : V q :=
  ∑ j : Fin p, a q (Function.update (fun l => Y l q) j (leviCivitaFormula g (Y j) X q))

theorem nativeTensorLCCorrection_slot_add {p : ℕ} (g : SmoothMetric (n := n) M)
    (a : Tensor (n := n) (V := V) p) (X : VectorField (n := n) (M := M))
    (Y : Fin p → VectorField (n := n) (M := M)) (slot : Fin p)
    (Z W : VectorField (n := n) (M := M)) (q : M)
    (hZ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hW : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, W x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    nativeTensorLCCorrection g a X (Function.update Y slot (Z + W)) q =
      nativeTensorLCCorrection g a X (Function.update Y slot Z) q +
        nativeTensorLCCorrection g a X (Function.update Y slot W) q := by
  classical
  unfold nativeTensorLCCorrection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [nativeFieldEvaluation_update]
  by_cases hjs : j = slot
  · subst j
    simp only [Function.update_self, Function.update_idem,
      nativeLeviCivita_section_add g Z W X q hZ hW, ContinuousMultilinearMap.map_update_add]
  · simp only [Function.update_of_ne hjs, Pi.add_apply]
    simp_rw [Function.update_comm (Ne.symm hjs)]
    exact (a q).map_update_add
      (Function.update (fun l => Y l q) j (leviCivitaFormula g (Y j) X q)) slot (Z q) (W q)

theorem nativeTensorLCCorrection_slot_smul {p : ℕ} (g : SmoothMetric (n := n) M)
    (a : Tensor (n := n) (V := V) p) (X : VectorField (n := n) (M := M))
    (Y : Fin p → VectorField (n := n) (M := M)) (slot : Fin p)
    (Z : VectorField (n := n) (M := M)) (phi : M → ℝ) (q : M)
    (hZ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi q) :
    nativeTensorLCCorrection g a X (Function.update Y slot (phi • Z)) q =
      phi q • nativeTensorLCCorrection g a X (Function.update Y slot Z) q +
        mvfderiv (𝓡 n) phi q (X q) •
          a q (Function.update (fun l => Y l q) slot (Z q)) := by
  classical
  have hterm (j : Fin p) :
      a q (Function.update (fun l => Function.update Y slot (phi • Z) l q) j
        (leviCivitaFormula g (Function.update Y slot (phi • Z) j) X q)) =
      phi q • a q (Function.update (fun l => Function.update Y slot Z l q) j
        (leviCivitaFormula g (Function.update Y slot Z j) X q)) +
      if j = slot then mvfderiv (𝓡 n) phi q (X q) •
        a q (Function.update (fun l => Y l q) slot (Z q)) else 0 := by
    simp only [nativeFieldEvaluation_update]
    by_cases hjs : j = slot
    · subst j
      simp only [Function.update_self, Function.update_idem, if_true,
        nativeLeviCivita_section_leibniz g Z X phi q hZ hphi,
        ContinuousMultilinearMap.map_update_add, ContinuousMultilinearMap.map_update_smul]
    · simp only [Function.update_of_ne hjs, Pi.smul_apply', if_neg hjs, add_zero]
      simp_rw [Function.update_comm (Ne.symm hjs)]
      exact (a q).map_update_smul
        (Function.update (fun l => Y l q) j (leviCivitaFormula g (Y j) X q)) slot (phi q) (Z q)
  unfold nativeTensorLCCorrection
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- Scalar derivatives cancel in precisely the replaced old slot of the
original tensor covariantStep, proving actual field-slot tensoriality. -/
theorem nativeTensorStepAction_tensorial_oldSlot {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (X : VectorField (n := n) (M := M))
    (Y : Fin p → VectorField (n := n) (M := M)) (slot : Fin p) (q : M)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    TensorialAt (𝓡 n) (Model n)
      (fun Z => nativeTensorStepAction F g A a X (Function.update Y slot Z) q) q := by
  constructor
  · intro phi Z hphi hZ
    change A (fun x => a x (fun j => Function.update Y slot (phi • Z) j x)) q (X q) -
      nativeTensorLCCorrection g a X (Function.update Y slot (phi • Z)) q =
      phi q • (A (fun x => a x (fun j => Function.update Y slot Z j x)) q (X q) -
        nativeTensorLCCorrection g a X (Function.update Y slot Z) q)
    simp only [nativeFieldEvaluation_update]
    rw [nativeConnection_tensorSlot_smul F A a ha Y slot Z phi q (X q) hY hZ hphi,
      nativeTensorLCCorrection_slot_smul g a X Y slot Z phi q hZ hphi]
    module
  · intro Z W hZ hW
    change A (fun x => a x (fun j => Function.update Y slot (Z + W) j x)) q (X q) -
      nativeTensorLCCorrection g a X (Function.update Y slot (Z + W)) q =
      (A (fun x => a x (fun j => Function.update Y slot Z j x)) q (X q) -
        nativeTensorLCCorrection g a X (Function.update Y slot Z) q) +
      (A (fun x => a x (fun j => Function.update Y slot W j x)) q (X q) -
        nativeTensorLCCorrection g a X (Function.update Y slot W) q)
    simp only [nativeFieldEvaluation_update]
    rw [nativeConnection_tensorSlot_add F A a ha Y slot Z W q (X q) hY hZ hW,
      nativeTensorLCCorrection_slot_add g a X Y slot Z W q hZ hW]
    abel

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
