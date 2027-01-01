import KnotHolonomy.ContractRevision20261020.NativeGlobalBundleConstants
import KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields

/-! One family of genuine global smooth vector fields realizes all
prescribed actual tangent values at a common point. It supplies the
actual smooth tests needed by the original cover connection condition. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

theorem exists_globalSmoothTangentValues {ι : Type*} (q : M)
    (v : ι → TangentSpace (𝓡 n) q) :
    ∃ X : ι → VectorField (n := n) (M := M),
      (∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
        (fun x => (⟨x,X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))) ∧
      ∀ i, X i q = v i := by
  letI : ∀ x : M, NormedAddCommGroup (TangentSpace (𝓡 n) x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup (Model n))
  letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace (𝓡 n) x) :=
    fun _ => inferInstanceAs (InnerProductSpace ℝ (Model n))
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  obtain ⟨X,hX,hvals⟩ := exists_globalBundleConstants (n := n) (M := M) (Model n)
    (V := TangentSpace (𝓡 n)) q (fun i => (e ⟨q,v i⟩).2)
  refine ⟨X,hX,?_⟩
  intro i
  apply (e.continuousLinearEquivAt ℝ q hq).injective
  change (e ⟨q,X i q⟩).2 = (e ⟨q,v i⟩).2
  exact hvals.self_of_nhds.2 i

#print axioms exists_globalSmoothTangentValues

end KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues
