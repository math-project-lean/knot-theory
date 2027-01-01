import KnotHolonomy.ContractRevision20261020.NativeLeviCivitaDirectionAlgebra
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeDifferentiableContractions
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

/-! The literal original tensor covariantStep, with its first field and
old fields written separately. The action is proved equal to the original
definition and tensorial in its direction slot; locality uses actual native
connection locality on genuine differentiable tensor contractions. -/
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

theorem nativeFieldEvaluation_update {p : ℕ}
    (Y : Fin p → VectorField (n := n) (M := M)) (slot : Fin p)
    (Z : VectorField (n := n) (M := M)) (q : M) :
    (fun j => Function.update Y slot Z j q) = Function.update (fun j => Y j q) slot (Z q) := by
  classical
  funext j
  by_cases h : j = slot
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- The original covariantStep on a genuine tensor, with its derivative
slot separated from its old tensor slots. -/
def nativeTensorStepAction {p : ℕ} (a : Tensor (n := n) (V := V) p)
    (X : VectorField (n := n) (M := M))
    (Y : Fin p → VectorField (n := n) (M := M)) (q : M) : V q :=
  A (fun x => a x (fun j => Y j x)) q (X q) -
    ∑ slot : Fin p, a q (Function.update (fun j => Y j q) slot
      (leviCivitaFormula g (Y slot) X q))

theorem nativeTensorStepAction_eq_covariantStep {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (X : VectorField (n := n) (M := M))
    (Y : Fin p → VectorField (n := n) (M := M)) (q : M) :
    nativeTensorStepAction F g A a X Y q =
      covariantStep F g A p (fun Z x => a x (fun j => Z j x)) (Fin.cases X Y) q := by
  simp only [nativeTensorStepAction, covariantStep, Fin.cases_zero, Fin.cases_succ,
    nativeFieldEvaluation_update]

/-- The first field slot of the SAME original step is tensorial. Its
derivative and LC terms are both pointwise linear in that direction. -/
theorem nativeTensorStepAction_tensorial_direction {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (Y : Fin p → VectorField (n := n) (M := M)) (q : M) :
    TensorialAt (𝓡 n) (Model n) (fun X => nativeTensorStepAction F g A a X Y q) q := by
  constructor
  · intro phi X hphi hX
    simp only [nativeTensorStepAction, Pi.smul_apply', nativeLeviCivita_direction_smul,
      map_smul, ContinuousMultilinearMap.map_update_smul, smul_sub, Finset.smul_sum]
  · intro X Z hX hZ
    simp only [nativeTensorStepAction, Pi.add_apply, nativeLeviCivita_direction_add,
      map_add, ContinuousMultilinearMap.map_update_add, Finset.sum_add_distrib]
    abel

/-- The SAME original tensor step is local in every input field. The only
connection-locality use is on the actual differentiable contractions. -/
theorem nativeTensorStepAction_germ_congr {p : ℕ} [T2Space M]
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (X X' : VectorField (n := n) (M := M))
    (Y Y' : Fin p → VectorField (n := n) (M := M)) (q : M)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hY' : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y' j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hXeq : ∀ᶠ x in 𝓝 q, X x = X' x)
    (hYeq : ∀ j, ∀ᶠ x in 𝓝 q, Y j x = Y' j x) :
    nativeTensorStepAction F g A a X Y q = nativeTensorStepAction F g A a X' Y' q := by
  have hsection : ∀ᶠ x in 𝓝 q, a x (fun j => Y j x) = a x (fun j => Y' j x) := by
    filter_upwards [Filter.eventually_all.mpr hYeq] with x hx
    exact congrArg (a x) (funext hx)
  have hconnection := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (smoothTensor_contraction_mdifferentiableAt F a ha q Y hY)
    (smoothTensor_contraction_mdifferentiableAt F a ha q Y' hY') (by simp) hsection
  have hpoint : (fun j => Y j q) = (fun j => Y' j q) :=
    funext (fun j => (hYeq j).self_of_nhds)
  unfold nativeTensorStepAction
  rw [hconnection, hXeq.self_of_nhds, hpoint]
  congr 1
  apply Finset.sum_congr rfl
  intro slot hslot
  rw [nativeLeviCivita_germ_congr g (Y slot) (Y' slot) X X' q (hYeq slot) hXeq]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
